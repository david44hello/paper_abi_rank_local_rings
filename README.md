# The Avramov–Buchweitz–Iyengar (2007) Rank Conjecture Holds in Characteristic 2, Even over Singular Local Rings

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/DCZDQ.NBDBR  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771707  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771706

## Abstract

Over every commutative Noetherian local ring of characteristic two and dimension d, a differential module admitting a finite free flag with nonzero finite-length homology has rank at least 2ᵈ. This proves the Avramov–Buchweitz–Iyengar (2007) rank conjecture (Conjecture 5.3) in characteristic two without a regularity assumption, including over singular local rings. At an odd prime p, we prove the exponential lower bound p^(d/(p−1)) for two-periodic complexes with a finite free flag and nonzero finite-length homology over every d-dimensional commutative Noetherian local ring of characteristic p. Both bounds apply to bounded complexes of finite free modules of arbitrary length, with d replaced by the least height of a prime in the homology support. We build on VandeBogert's one-parameter deformation of the Tate differential and on normalized Frobenius-pullback length estimates, comparing the cyclic Tate construction on iterated Frobenius pullbacks with free modules of generic Frobenius rank via an exact spectral functor and two-scale Koszul complexes.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_abi_rank_local_rings/tree/main/lean (checked with `lake comparator` and `nanoda`). Both headline results of version 1 of the paper (Theorem 1.1 and Corollary 1.2) are proved directly for rings in Lean's `Type` using only Lean's three standard axioms, with no custom axioms, no external literature results, and no computer checks assumed. The algebraic proof of the comparison estimate in Proposition 4.2 bypasses the spectral statements in Lemmas 3.1 and 4.1 (outside the formalization). See `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md` for details and reproduction instructions.

## Contents

- `paper/abi_rank_local_rings_v1.pdf`: the paper (v1, 7 pages).
- `paper/abi_rank_local_rings_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: license for the Lean 4 files and repository documentation.
- `NOTICE`: third-party dependency notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_abi_rank_local_rings/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_abi_rank_local_rings/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:18:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982235** (`2026-12-30 01:46:13 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_abi_rank_local_rings/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_abi_rank_local_rings/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (139 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 01:46:53 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 01:46 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
