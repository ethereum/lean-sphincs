#!/usr/bin/env python3
"""The derivation of wallet/key-derivation.md and its test vectors: from a BIP-39 recovery phrase to the seed S.

    python3 wallet/key_derivation.py            checks itself on SLIP-0010's and BIP-39's published vectors, then
                                                prints the seeds of the document
    python3 wallet/key_derivation.py --pk       also the public keys, by evm/sphincs.py: seconds with pycryptodome
                                                (as evm/gen.py runs it), minutes with --pure (its own sponges)
    python3 wallet/key_derivation.py --check    --pk, and exits 1 unless section 6 of the document holds exactly
                                                these values, each under its own vector and label, with the
                                                phrases, passphrases, path and profile they come from

The derivation needs Python's standard library only and shares no code with evm/sphincs.py.
"""
import hashlib
import hmac
import os
import re
import struct
import sys
import unicodedata
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
LABEL = b"leanSPHINCS seed"                 # the master key string: 16 ASCII bytes
PURPOSE = 44
SCHEME = zlib.crc32(b"leanSPHINCS")          # 1272979177 = 0x4BE01EE9
FIXED = 0                                    # the fourth level: always 0
HARDENED = 1 << 31


def bip39_seed(words, passphrase=""):
    """The BIP-39 seed B of a phrase of 24 words (rule 5 of the document: a phrase of another length is refused).
    The words are not checked against a wordlist or for BIP-39's checksum."""
    if len(words.split()) != 24:
        raise ValueError("the recovery phrase must have 24 words")
    password = unicodedata.normalize("NFKD", words).encode("utf-8")
    salt = unicodedata.normalize("NFKD", "mnemonic" + passphrase).encode("utf-8")
    return hashlib.pbkdf2_hmac("sha512", password, salt, 2048, 64)


def root(B, label=LABEL):
    i = hmac.new(label, B, hashlib.sha512).digest()
    return i[:32], i[32:]


def child(k, c, index):
    if not 0 <= index < HARDENED:
        raise ValueError("a level's index is below 2^31: the hardening bit is added here")
    i = hmac.new(c, b"\x00" + k + struct.pack(">I", HARDENED + index), hashlib.sha512).digest()
    return i[:32], i[32:]


def derive(B, path, label=LABEL):
    """The (k, c) of the root and of every level of path (a list of indices without the hardening bit)."""
    nodes = [root(B, label)]
    for index in path:
        nodes.append(child(*nodes[-1], index))
    return nodes


def path_of(account=0, index=0):
    return [PURPOSE, SCHEME, account, FIXED, index]


def seed(B, account=0, index=0):
    """The scheme's 32-byte key-generation seed S of an account's key number index."""
    return derive(B, path_of(account, index))[-1][0]


SECTION = "## 6. Test vectors"
SECTION_HEADING = r" {0,3}#{1,2}[ \t]+6\.[ \t]+Test[ \t]+vectors(?:[ \t]+#+)?[ \t]*"   # SECTION's title, level 1 or 2
BOUNDARY = r" {0,3}#{1,2}[ \t]"                     # a heading of level 1 or 2: the end of a section
FENCE = r"[ \t>*+.)0-9-]*(?:`{3,}[^`]*|~{3,}.*)"   # after indentation or quote and list markers, so not in prose
OPENING_FENCE = r" {0,3}(`{3,}(?=[^`]*$)|~{3,})"   # CommonMark's: the info string after ``` holds no backtick
ABOVE = "the lines above vector 1"                  # the label under which section 6's block holds them
LABEL_TEXT = r"[0-9A-Za-z',]+(?: [0-9A-Za-z',]+)*"   # a label: ASCII words one space apart


def section_6(text):
    """The lines of the document, split at "\\n" alone, and the range [first, end) of the lines inside the fenced
    block of section 6. The document must hold no "\\r", which a renderer reads as a line break too, and one
    section 6 outside fenced blocks, and the section one fenced block."""
    if "\r" in text:
        raise ValueError('the document holds "\\r": its lines must end in "\\n" alone')
    lines = text.split("\n")
    sections, fence = [], None          # fence: the opening fence's run of ` or ~ while a fenced block is open
    for i, line in enumerate(lines):
        if fence:                       # closed by a run of the same character, as long or longer, then spaces or tabs
            if re.fullmatch(rf" {{0,3}}{fence[0]}{{{len(fence)},}}[ \t]*", line):
                fence = None
        elif opening := re.match(OPENING_FENCE, line):
            fence = opening.group(1)
        elif re.fullmatch(SECTION_HEADING, line):
            sections.append(i)
    if len(sections) != 1:
        raise ValueError(f"the document has {len(sections)} headings {SECTION!r}, not 1")
    start = sections[0] + 1
    end = next((i for i in range(start, len(lines)) if re.match(BOUNDARY, lines[i])), len(lines))
    fences = [i for i in range(start, end) if re.fullmatch(FENCE, lines[i])]
    if len(fences) != 2 or any(lines[i] != "```" for i in fences):
        raise ValueError("section 6 must hold one fenced block, between two lines ```")
    return lines, fences[0] + 1, fences[1]


def parse_block(lines, first, end):
    """The test vectors of the block lines[first:end] as {(vector, label): text}, and the lines of each as
    {(vector, label): (first, end, prefix)}, prefix being the text of its first line before the value.

    A vector starts at a line "N. heading", held under the label "heading", which runs on over the lines below up
    to its first label. A label's line holds the label, two spaces or more and hex; the lines below it that hold
    hex alone continue its value, as B's second half does. The lines above vector 1 are held under ("", ABOVE). A
    vector without values, a vector or a label that appears twice, and any other line are refused."""
    values, spans, above, seen_vectors, filled = {}, {}, [], set(), set()
    vector = key = None                             # key: the value that the next line may continue
    for i in range(first, end):
        line = lines[i]
        heading = re.fullmatch(r"([0-9]+)\. (.*)", line)
        entry = re.fullmatch(rf" +({LABEL_TEXT}) {{2,}}([0-9a-f]+)", line)
        more = re.fullmatch(r" +([0-9a-f]+)", line)
        if heading:
            vector, key = heading.group(1), (heading.group(1), "heading")
            if vector in seen_vectors:
                raise ValueError(f"vector {vector} appears twice")
            if not seen_vectors:
                spans["", ABOVE] = (first, i, "")
            seen_vectors.add(vector)
            values[key], spans[key] = heading.group(2), (i, i + 1, line[:heading.start(2)])
        elif not seen_vectors:
            if line:
                above.append(line)
        elif not line:
            key = None
        elif entry:
            key = vector, entry.group(1)
            if key in values:
                raise ValueError(f"vector {vector} has {key[1]} twice")
            filled.add(vector)
            values[key], spans[key] = entry.group(2), (i, i + 1, line[:entry.start(2)])
        elif key is not None and (key[1] == "heading" or more):
            values[key] += (" " + line.lstrip(" ")) if key[1] == "heading" else more.group(1)
            spans[key] = (spans[key][0], i + 1, spans[key][2])
        else:
            raise ValueError(f"vector {vector} has a line that is neither a label and its hex nor hex: {line!r}")
    if seen_vectors - filled:
        raise ValueError(f"vector {min(seen_vectors - filled)} has no values")
    values["", ABOVE] = "\n".join(above)
    return values, spans


def document_vectors(text):
    """The test vectors of section 6 of the document, as {(vector, label): text}: see parse_block."""
    return parse_block(*section_6(text))[0]


def inputs(profile):
    """What section 6 says about the inputs of its vectors, as {(vector, label): text}: the lines above vector 1
    give the phrase of vectors 1 and 2, and the path and profile of their keys; the heading of each vector gives
    its passphrase, and its phrase when it is another."""
    words = ABANDON.split(" ")
    path = "m/" + "/".join(f"{index}'" for index in path_of())
    held = {("", ABOVE): f"mnemonic     {words[0]} ({len(words) - 1} times) {words[-1]}\n"
                         f"path         {path}       profile {profile}"}
    for name, phrase, passphrase, _ in VECTORS:
        held[name, "heading"] = (("" if phrase == ABANDON else f"another phrase ({phrase}), ") +
                                 (f"passphrase {passphrase}" if passphrase else "no passphrase"))
    return held


def differences(computed, document):
    """The (vector, label) pairs of either dict that the other lacks or holds with another value, each with what
    is wrong."""
    return [(key, "missing from the document" if key not in document else
             "not computed by this script" if key not in computed else
             f"the document holds {document[key]!r}, computed {computed[key]!r}")
            for key in list(computed) + [key for key in document if key not in computed]
            if computed.get(key) != document.get(key)]


ABANDON = " ".join(["abandon"] * 23 + ["art"])
GLORY = ("glory promote mansion idle axis finger extra february uncover one trip resource lawn turtle enact "
         "monster seven myth punch hobby comfort wild raise skin")
VECTORS = (("1", ABANDON, "", True), ("2", ABANDON, "TREZOR", False), ("3", GLORY, "", False))  # full: every level


def self_checks():
    def eq(got, want, what):
        got = got.hex() if isinstance(got, bytes) else got
        if got != want:
            sys.exit(f"SELF-CHECK FAILED: {what}\n  got  {got}\n  want {want}")

    # SLIP-0010's published test vectors 1 and 2 for this hardened derivation. SLIP-0010 computes them under a
    # master key string of its own, which is used for these two checks and nowhere else.
    n = derive(bytes.fromhex("000102030405060708090a0b0c0d0e0f"), [0], b"ed25519 seed")
    eq(n[0][0], "2b4be7f19ee27bbf30c667b642d5f4aa69fd169872f8fc3059c08ebae2eb19e7", "SLIP-0010 vector 1, m, key")
    eq(n[0][1], "90046a93de5380a72b5e45010748567d5ea02bbf6522f979e05c0d8d8ca9fffb", "SLIP-0010 vector 1, m, chain code")
    eq(n[1][0], "68e0fe46dfb67e368c75379acec591dad19df3cde26e63b93a8e704f1dade7a3", "SLIP-0010 vector 1, m/0', key")
    eq(n[1][1], "8b59aa11380b624e81507a27fedda59fea6d0b779a778918a2fd3590e16e9c69", "SLIP-0010 vector 1, m/0', chain code")
    n = derive(bytes.fromhex("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e"
                             "7b7875726f6c696663605d5a5754514e4b484542"), [0, 2147483647], b"ed25519 seed")
    eq(n[0][0], "171cb88b1b3c1db25add599712e36245d75bc65a1a5c9e18d76f9f2b1eab4012", "SLIP-0010 vector 2, m, key")
    eq(n[1][0], "1559eb2bbec5790b0c65d8693e4d0875b1747f4970ae8b650486ed7470845635", "SLIP-0010 vector 2, m/0', key")
    eq(n[2][0], "ea4f5bfe8694d8bb74b7b59404632fd5968b774ed545e810de9c32a4fb4192f4", "SLIP-0010 vector 2, m/0'/2147483647', key")
    eq(n[2][1], "138f0b2551bcafeca6ff2aa88ba8ed0ed8de070841f0c4ef0165df8181eaad7f", "SLIP-0010 vector 2, its chain code")
    # BIP-39: this mnemonic's seed without a passphrase, and its published vector with the passphrase TREZOR
    eq(bip39_seed(ABANDON), "408b285c123836004f4b8842c89324c1f01382450c0d439af345ba7fc49acf70"
                            "5489c6fc77dbd4e3dc1dd8cc6bc9f043db8ada1e243c4a0eafb290d399480840", "BIP-39 seed, no passphrase")
    eq(bip39_seed(ABANDON, "TREZOR"), "bda85446c68413707090a52022edd26a1c9462295029f2e60cd7c4f2bbd30971"
                                      "70af7a4d73245cafa9c3cca8d561a7c3de6f5d4a10be8ed2a5e608d68f92fcc8", "BIP-39 seed, TREZOR")
    for short in (12, 15, 18, 21, 23, 25):            # rule 5: 24 words, nothing else
        try:
            bip39_seed(" ".join(["abandon"] * short))
        except ValueError:
            continue
        sys.exit(f"SELF-CHECK FAILED: a phrase of {short} words was not refused")
    eq(SCHEME, 1272979177, "CRC-32 of leanSPHINCS")
    eq(" ".join(f"{HARDENED + w:08X}" for w in path_of()), "8000002C CBE01EE9 80000000 80000000 80000000", "the path's words")


def edits(text, vectors):
    """Edits of the verified document, each as (what, edited text, the pairs --check must report on it), or with
    None when --check must refuse it. Each edit changes lines of section 6's block or adds lines to the document."""
    lines, first, end = section_6(text)
    spans = parse_block(lines, first, end)[1]
    block = lines[first - 1:end + 1]                # its fences included

    def edited(*changes):
        """The document with lines[a:b] replaced by new for each (a, b, new) of changes."""
        out = list(lines)
        for a, b, new in sorted(changes, reverse=True):
            out[a:b] = new
        return "\n".join(out)

    def put(key, *value):
        """The change that writes key's value on the lines given, the first after key's label."""
        a, b, prefix = spans[key]
        return a, b, [prefix + value[0]] + [" " * len(prefix) + more for more in value[1:]]

    def swap(x, y):
        return edited(put(x, vectors[y]), put(y, vectors[x]))

    def insert(i, *new):
        return edited((i, i, list(new)))

    def remove(key):
        return edited(spans[key][:2] + ([],))

    k, c, b = spans["1", "root k"], spans["1", "root c"], spans["1", "B"]
    root_k, s2, s01 = vectors["1", "root k"], vectors["2", "S"], ("1", "S of account 0, index 1")
    other = [line.replace(s2, vectors["3", "S"]) for line in block]   # the block with another S for vector 2
    return (
        ("root k and root c swapped", swap(("1", "root k"), ("1", "root c")), {("1", "root k"), ("1", "root c")}),
        ("the S of vectors 2 and 3 swapped", swap(("2", "S"), ("3", "S")), {("2", "S"), ("3", "S")}),
        ("a line removed", remove(s01), {s01}),
        ("the headings of vectors 1 and 2 swapped", swap(("1", "heading"), ("2", "heading")),
         {("1", "heading"), ("2", "heading")}),
        ("another profile", edited(put(("", ABOVE), vectors["", ABOVE].replace(" profile 10", " profile 20"))),
         {("", ABOVE)}),
        ("hex in capitals below the heading of vector 2", insert(spans["2", "heading"][1], "   " + s2.upper()),
         {("2", "heading")}),
        ("root k quoted above section 6", insert(0, f"The root key of vector 1 is {root_k}.", ""), set()),
        ("the S of vector 2 wrapped", edited(put(("2", "S"), s2[:40], s2[40:])), set()),
        ("``` in a sentence below the block", insert(end + 1, "", "Write ``` above and below the rows."), set()),
        ("the line ## 6. Test vectors in a fenced block above section 6", insert(0, "```", SECTION, "```", ""), set()),
        ("a second section 6", insert(len(lines), "", SECTION, "", *block), None),
        ("a second section 6 headed ## ... ##", insert(len(lines), "", SECTION + " ##", "", *block), None),
        ("a section 6 with another S above section 6, indented by two spaces and headed ## ... ##",
         insert(0, "  " + SECTION + " ##", "", *other, ""), None),
        ("a second block in section 6", insert(end + 1, "", *block), None),
        ("an empty vector 1 above vector 1", insert(spans["1", "heading"][0], "1. no passphrase", ""), None),
        ("an empty vector 4", insert(end, "", "4. no passphrase"), None),
        ("hex in capitals below B", insert(b[1], " " * len(b[2]) + root_k.upper()), None),
        ("root k and root c on one line, apart by a vertical tab",
         edited((k[0], c[1], [lines[k[0]] + "\v" + lines[c[0]]])), None),
    )


def check_rejects_edits(text, vectors):
    """--check binds every value, the heading of every vector and the lines above vector 1 to their place in
    section 6's block, and reads no other part of the document. Requires --check on each of edits(text, vectors)
    to report exactly the pairs the edit touches, or to refuse the edited document."""
    for what, edited, touched in edits(text, vectors):
        try:
            reported = sorted(key for key, _ in differences(vectors, document_vectors(edited)))
        except ValueError:
            reported = None
        if reported != (None if touched is None else sorted(touched)):
            sys.exit(f"SELF-CHECK FAILED: --check on the document with {what} "
                     f"{'refuses it' if reported is None else f'reports {reported}'}")


def reference(pure):
    """keygen of evm/sphincs.py for the standard profile, with the hashes evm/gen.py gives it unless pure."""
    sys.path.insert(0, os.path.join(HERE, "..", "evm"))
    import sphincs
    how = "its own sponges"
    if not pure:
        try:
            from Crypto.Hash import keccak
            sphincs.keccak256 = lambda data: keccak.new(digest_bits=256, data=data).digest()
            sphincs.shake256 = lambda data, length: hashlib.shake_256(data).digest(length)
            how = "pycryptodome's Keccak-256 and hashlib's SHAKE256"
        except ImportError:
            pass
    return (lambda S: sphincs.keygen(S, sphincs.STANDARD)[0]), sphincs.STANDARD, how


def main():
    self_checks()
    print("self-checks pass: SLIP-0010's vectors 1 and 2 for the hardened derivation, BIP-39 (2), 24 words only, "
          "the scheme's number, the path's words")
    check = "--check" in sys.argv
    keygen = None
    if check or "--pk" in sys.argv:
        keygen, profile, how = reference("--pure" in sys.argv)
        print(f"public keys: evm/sphincs.py with {how}, profile {profile}")
    values = {}         # {(vector, label): hex}: what section 6 of the document holds

    def show(what, *lines):
        values[name, what] = "".join(lines)
        for i, line in enumerate(lines):
            print(f"  {what if i == 0 else '':<34}{line}")

    print(f"\npath m/{PURPOSE}'/{SCHEME}'/account'/{FIXED}'/index'; label bytes {LABEL.hex(' ')}")
    for name, phrase, passphrase, full in VECTORS:
        B = bip39_seed(phrase, passphrase)
        nodes = derive(B, path_of())
        print(f"\nvector {name}: {phrase.split()[0]} ... {phrase.split()[-1]}, passphrase {passphrase!r}")
        if name != "3":
            show("B", B[:32].hex(), B[32:].hex())
        if full:
            show("root k", nodes[0][0].hex())
            show("root c", nodes[0][1].hex())
            for depth, level in enumerate(("44'", "scheme", "account", "fixed"), 1):
                show(f"k, {level}", nodes[depth][0].hex())
        show("S", nodes[-1][0].hex())
        if keygen:
            show("public key", keygen(nodes[-1][0]).hex())
        if full:
            show("S of account 1, index 0", seed(B, 1, 0).hex())
            show("S of account 0, index 1", seed(B, 0, 1).hex())
    if check:
        with open(os.path.join(HERE, "key-derivation.md"), encoding="utf-8", newline="\n") as f:
            text = f.read()             # its line endings as they are: "\r" is not read as "\n"
        try:
            document = document_vectors(text)
        except ValueError as e:
            sys.exit(f"section 6 of wallet/key-derivation.md: {e}")
        wrong = differences({**values, **inputs(profile)}, document)
        if wrong:
            sys.exit("section 6 of wallet/key-derivation.md differs:\n" + "\n".join(
                f"  {f'vector {vector}, ' if vector else ''}{label}: {what}" for (vector, label), what in wrong))
        check_rejects_edits(text, document)
        print(f"\nok: section 6 of wallet/key-derivation.md holds exactly the {len(values)} values above, each under "
              "its vector and label, with the phrases, passphrases, path and profile they come from, and this check "
              f"reports or refuses each of {len(edits(text, document))} edits of the document as it should")


if __name__ == "__main__":
    main()
