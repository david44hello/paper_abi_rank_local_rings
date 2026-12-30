<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked both proofs independently. Statements compared with Comparator.**

Theorem 1.1 and Corollary 1.2 are proved for rings in Lean's `Type` using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checks the proof terms of both results. | passed |
| nanoda | An independent proof checker agrees with Lean on the exported proofs. | passed |
| Comparator | The proved theorems match their stated Lean declarations. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_abi_rank_local_rings/
<!-- LIVE-LINKS-END -->

# The Avramov–Buchweitz–Iyengar (2007) Rank Conjecture Holds in Characteristic 2, Even over Singular Local Rings

Dave Goel

Theorem numbers as in version 1 of the paper.

See the [front page of this repository](../README.md).

Lean proves Theorem 1.1 and Corollary 1.2 directly. The algebraic proof of the comparison estimate in Proposition 4.2 uses a Koszul bound and a Frobenius rank calculation proved separately in the library. It bypasses the spectral representation in Lemma 3.1 and the general module-spectrum estimate in Lemma 4.1. These two spectral statements are outside the formalization.

## What is proved

Let R be a commutative Noetherian local ring of prime characteristic p. Both results appear in [Main.lean](FreeFlags/Main.lean).

- **Theorem 1.1** (`FreeFlags.total_rank`). Suppose R has dimension d. Let P be a periodic complex with a finite free flag, with differential of degree −1 and square zero. The period is one for p = 2 and two for odd p. If the homology in one period has positive finite total length and the total free rank is b, then **b^(p−1) ≥ p^d**. In characteristic two this gives **b ≥ 2^d**, including over singular rings.
- **Corollary 1.2** (`FreeFlags.bounded_rank`). Let U be a bounded complex of finite free R-modules with nonzero homology. Let c be the least height of a prime in its homology support and b the sum of the free ranks in all degrees. Then **b^(p−1) ≥ p^c**. Finite-length homology over R is not required.

The formal statements use rings in Lean's `Type` and matrices in homogeneous bases. A flag orders the cells so that every image involves only earlier cells. The bounded version orders the cells by integer degree. The [claim map](CLAIM_MAP.tsv) gives the two compared declarations.

## Proof and scope

The two proofs have no additional theorem hypotheses, no custom axioms and no assumed computational results. The only assumptions are the mathematical conditions stated above. The [guide](WHAT_TO_READ.md) explains how the proof uses the cyclic tensor power, compares homology on single cells and controls the error uniformly over all rescalings by units.

The library also proves that the folded Koszul complex on any system of parameters attains equality in characteristic two. See [SharpTwo.lean](FreeFlags/SharpTwo.lean). This example is separate from the two compared inequalities. Historical comparisons and the topological announcement discussed in the paper are outside the scope of these proofs.

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan) and have Git, Bash, GNU coreutils, find and grep available. The parallel comparison can require substantial memory. From this directory run

```sh
./scripts/verify.sh
```

The project pins Lean and Mathlib. The initial Lake build needs access to fetch dependencies. The script checks the proof library and prints both theorem types and their axiom lists. Expect only Lean’s three standard axioms, listed in the [verification notes](WHAT_TO_READ.md#verification). There are zero cited axiom declarations.

The script then builds the separate [statement file](RegistryChallenge.lean) and runs Comparator. Its two intentionally open bodies specify the targets. The proof library has no open bodies and never imports that file. A successful comparison ends with `Your solution is okay!` and exit status zero. The script runs the standard comparison. The additional checker runs are described in the verification notes.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved.

The [license](../LICENSE) covers the new Lean files, documentation and verification scripts. Lean, Mathlib and their dependencies retain their own licenses. See [NOTICE](../NOTICE).
