# Binary proof encoding

The earlier format nested Mathlib's natural-number pairing for long
lists of syntax tokens. In the previous run, generating the
Extensionality axiom number stalled. Formula-token lists and proof
nodes now use the reversible binary format in `BitFrames.lean`.
The format stores each payload bit after a marker bit, ends each
payload with a delimiter, and retains trailing zeroes using a
sentinel. The kernel theorem `encode_length` gives the exact size
of a code for a list of numbers: one sentinel bit plus twice the
sum of payload bit lengths plus one delimiter per payload.

The proof rules and checker statements are preserved with the new
encoding. Numerical codes made with the earlier version of
`ProofCodes.lean` must be regenerated. The earlier proof exports,
manifests and independent checker logs record the old numeric
encoding and remain historical evidence.

The positive runtime audit now generates the canonical ZFC
Extensionality axiom as a 461-bit number, decodes it, and accepts
the corresponding one-step axiom proof. The build, axiom and
paranoid replay logs are in `verification-feferman-bit-frames/`.
The changed proof-code module and the canonical axiom generators
are included. The previously checked consolidated model endpoint
has the same theorem statement and source.

`BitFramesPrimrec.lean` proves primitive recursiveness of the
binary encoder and decoder and of the proof-node constructor and
reader. These are metatheorems in Lean. The full axiom-number
generator and proof checker still require an object-language
representation, and the finite-stage construction still requires
an internal ZFC derivation. This addition does not establish the
formal relative-consistency implication.
