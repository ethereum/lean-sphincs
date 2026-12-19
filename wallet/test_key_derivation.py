"""Tests of how key_derivation.py reads section 6 of key-derivation.md, without key generation (--check runs the same
edits after it computes the vectors): `python3 -m unittest discover -s wallet`."""
import contextlib
import io
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

import key_derivation as kd

sys.path.insert(0, os.path.join(kd.HERE, "..", "evm"))
import sphincs

with open(os.path.join(kd.HERE, "key-derivation.md"), encoding="utf-8", newline="\n") as f:
    TEXT = f.read()


class SectionSixTests(unittest.TestCase):
    def setUp(self):
        self.document = kd.document_vectors(TEXT)

    def check(self, text):
        """main() --check on text, written to key-derivation.md without translating its line endings, with key
        generation replaced by the document's public keys: the message it exits with, or None when it passes."""
        keys = {bytes.fromhex(self.document[v, "S"]): bytes.fromhex(self.document[v, "public key"]) for v in "123"}
        with tempfile.TemporaryDirectory() as here:
            with open(os.path.join(here, "key-derivation.md"), "w", encoding="utf-8", newline="") as f:
                f.write(text)
            with (patch.object(kd, "reference", return_value=(keys.__getitem__, sphincs.STANDARD, "the document")),
                  patch.object(kd, "HERE", here), patch.object(sys, "argv", ["key_derivation.py", "--check"]),
                  contextlib.redirect_stdout(io.StringIO())):
                try:
                    kd.main()
                except SystemExit as exit:
                    return str(exit.code)
        return None

    def test_headings_and_lines_above_vector_1(self):
        held = kd.inputs(sphincs.STANDARD)
        self.assertEqual({key: self.document.get(key) for key in held}, held)

    def test_each_edit_is_reported_or_refused(self):
        for what, edited, touched in kd.edits(TEXT, self.document):
            with self.subTest(what):
                if touched is None:
                    with self.assertRaises(ValueError):
                        kd.document_vectors(edited)
                else:
                    reported = [key for key, _ in kd.differences(self.document, kd.document_vectors(edited))]
                    self.assertEqual(sorted(reported), sorted(touched))

    def test_self_test_passes_when_a_value_is_quoted_elsewhere_or_wrapped(self):
        for what, edited, touched in kd.edits(TEXT, self.document):
            if touched == set():
                with self.subTest(what):
                    kd.check_rejects_edits(edited, kd.document_vectors(edited))

    def test_another_section_6_or_block_is_refused(self):
        lines, first, end = kd.section_6(TEXT)
        block, at = lines[first - 1:end + 1], lines.index(kd.SECTION)
        other = [line.replace(self.document["2", "S"], self.document["3", "S"]) for line in block]   # another S
        self.assertNotEqual(other, block)
        for what, edited in (
            ("a malformed block, then a valid one",
             lines[:first - 1] + ["```", "   S  00", "```", ""] + lines[first - 1:]),
            ("a block opened by ```text", lines[:first - 1] + ["```text"] + lines[first:]),
            ("a section 6 with another S above it", lines[:at] + [kd.SECTION, "", *other, ""] + lines[at:]),
            ("a section 6 with another S below it", lines + ["", kd.SECTION, "", *other]),
            ("a section 6 headed ## ... ## with another S below it", lines + ["", kd.SECTION + " ##", "", *other]),
            ("a section 6 headed after a tab with another S below it", lines + ["", "##\t6. Test vectors", "", *other]),
            ("a section 6 of level 1 with another S below it", lines + ["", "# 6. Test vectors", "", *other]),
            ("a section 6 indented by two spaces and headed ## ... ## with another S above it",
             lines[:at] + ["  " + kd.SECTION + " ##", "", *other, ""] + lines[at:]),
            ("a section 6 of level 1 indented by three spaces with another S above it",
             lines[:at] + ["   # 6. Test vectors", "", *other, ""] + lines[at:]),
            ("a fence above section 6 that a shorter run does not close",
             lines[:at] + ["````", "```", ""] + lines[at:]),
            ("a ~~~ fence above section 6 that ``` does not close", lines[:at] + ["~~~", "```", ""] + lines[at:]),
            ("a block opened by ```text above the valid one",
             lines[:first - 1] + ["```text", *other[1:-1], "```", ""] + lines[first - 1:]),
            ("a block indented by two spaces below the valid one", lines + ["", *["  " + line for line in other]]),
            ("a block quoted below the valid one", lines + ["", *["> " + line for line in other]]),
        ):
            with self.subTest(what), self.assertRaises(ValueError):
                kd.document_vectors("\n".join(edited))

    def test_another_mnemonic_or_path_is_reported(self):
        lines, first, end = kd.section_6(TEXT)
        for old, new in (("abandon (23 times) art", "abandon (22 times) art"), ("/0'/0'/0' ", "/1'/0'/0' ")):
            with self.subTest(new):
                edited = lines[:first] + [line.replace(old, new) for line in lines[first:end]] + lines[end:]
                self.assertNotEqual(edited, lines)
                reported = [key for key, _ in kd.differences(self.document, kd.document_vectors("\n".join(edited)))]
                self.assertEqual(reported, [("", kd.ABOVE)])

    def test_check_fails_on_swapped_passphrases(self):
        """main() --check exits naming both headings when the headings of vectors 1 and 2 are swapped."""
        swapped = [edited for what, edited, _ in kd.edits(TEXT, self.document) if what.startswith("the headings")]
        message = self.check(swapped[0])
        self.assertIsNotNone(message)
        self.assertIn("vector 1, heading: the document holds 'passphrase TREZOR', computed 'no passphrase'", message)
        self.assertIn("vector 2, heading: the document holds 'no passphrase', computed 'passphrase TREZOR'", message)

    def test_check_fails_on_a_bare_carriage_return(self):
        """main() --check reads the document's line endings as they are: a bare "\\r" that a renderer takes for a
        line break makes the check exit, whether it joins root k and root c or opens a second section 6."""
        self.assertIsNone(self.check(TEXT))
        lines, first, end = kd.section_6(TEXT)
        at = kd.parse_block(lines, first, end)[1]["1", "root k"][0]
        other = [line.replace(self.document["2", "S"], self.document["3", "S"]) for line in lines[first - 1:end + 1]]
        for what, edited in (
            ("root k and root c apart by a carriage return",
             "\n".join(lines[:at + 1]) + "\r" + "\n".join(lines[at + 1:])),
            ("a section 6 with another S below it, its lines ended by carriage returns",
             TEXT + "\r".join([kd.SECTION, "", *other, ""])),
            ("the same, after a carriage return", TEXT + "\r".join(["", kd.SECTION, "", *other, ""])),
        ):
            with self.subTest(what):
                message = self.check(edited)
                self.assertIsNotNone(message)
                self.assertIn('section 6 of wallet/key-derivation.md: the document holds "\\r"', message)

    def test_a_sentence_that_quotes_a_fence_changes_nothing(self):
        """Backticks inside a sentence below the block open no block: main() --check passes."""
        lines, first, end = kd.section_6(TEXT)
        for sentence in ("Write ``` above and below the rows.", "```code``` opens no block, nor does ~~~ here."):
            with self.subTest(sentence):
                edited = lines[:end + 1] + ["", sentence] + lines[end + 1:]
                self.assertEqual(kd.document_vectors("\n".join(edited)), self.document)
                self.assertIsNone(self.check("\n".join(edited)))

    def test_a_heading_in_a_fenced_block_changes_nothing(self):
        """A line ## 6. Test vectors inside a fenced block above section 6 is code, not a heading: main() --check
        passes."""
        lines = TEXT.split("\n")
        at = lines.index(kd.SECTION)
        for example in (["```", kd.SECTION, "```"],
                        ["~~~ markdown", "  " + kd.SECTION + " ##", "~~~"],
                        ["   ````", "```", kd.SECTION, "```", "`````  "]):
            with self.subTest(example[0]):
                edited = "\n".join(lines[:at] + example + [""] + lines[at:])
                self.assertEqual(kd.document_vectors(edited), self.document)
                self.assertIsNone(self.check(edited))


if __name__ == "__main__":
    unittest.main()
