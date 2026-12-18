# A Lean 4 Formalization of the Geometric Quasiplanar Graph Theorem

> To the best of our knowledge as of December 18, 2026, this is the **first publicly available Lean 4 formalization** of the 8kn edge bound for geometric quasiplanar graphs for arbitrary k (Theorem 1.2 of Milojević et al.).

**Contribution and AI disclosure**

洪浩淼 (Hong Haomiao) (GitHub: dumbjack) helped design the automation workflow and serves as project maintainer. AI agents generated the new mathematical reasoning and Lean proofs for this project. The maintainer claims no personal authorship of the mathematical arguments or proof code. Credit for prior results and formalizations belongs to the cited authors. Verification used automated tools. No independent human mathematical review is claimed.


The original mathematical theorem is due to Milojević et al.

We formalize Theorem 1.2 of Aleksa Milojević, Patryk Morawski, János Pach, Ankan Sadhu, Benny Sudakov, Gábor Tardos, István Tomon and Ji Zeng, *Quadratic and linear bounds for quasiplanar graphs*, [arXiv:2611.21416v4](https://arxiv.org/abs/2611.21416v4). A finite straight-line geometric graph with n vertices and no k pairwise crossing edges has at most 8kn edges, under the paper's standard nondegeneracy conventions.

## Frozen development (Round 21, 2026-12-12)
* 63 original Round 19 Lean modules; two additional Round 21 compatibility modules.
* `PSS.Final.theorem_1_2_simpleGraph` is the original theorem.
* `Round21Bridges.mathlib_theorem_1_2` uses Mathlib's Euclidean plane, segment, and openSegment with no general-position restriction.
* `Round21Bridges.DeepMindCompat.ncard_edgeSet_le_eight_mul_k_mul_card_of_no_k_dmEdgesCross` and its k=3 corollary provide compatibility with the cited DeepMind definitions. The stronger general-position premise is confined to this adapter.
* The frozen source archive SHA-256 is `eb429929b73065f8660373a02d3a06c0350514e803b8337d73c14a5922059739`. The 65 individual Lean source hashes are listed in `evidence/frozen-lean-sha256.txt`.

The Round 20 project-independent Linux CI audit rebuilt and replayed all 63 source modules; the final theorem and independent paper-facing statement depended only on propext, Classical.choice and Quot.sound. All four negative tests passed. Round 21's two bridges were subsequently compiled and kernel-replayed; their saved log is included. These are project-commissioned verification records, not third-party academic endorsements. No Palomar certification is claimed here.

## Reproduction

Lean 4.36.0, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Install elan and use:

```sh
lake exe cache get
lake build
```

The original 65 files are reproduced byte-for-byte at this frozen-source commit, except where a subsequent v1.1 module-system adaptation is explicitly labelled. No generated project proof artifacts are committed.

## Attribution and AI disclosure

No human peer review or endorsement from the original mathematical authors is claimed. The project name PSS reflects the historical conjecture and is not a citation to the authors of the 2026 paper.

This project covers the straight-line geometric theorem, not the more general topological quasiplanarity bound. The DeepMind definition adapter credits the upstream work in NOTICE. Apache-2.0 applies to the contributed sources; third-party works and dependencies retain their own licences.

## Palomar-compatible module-system port

The new snapshot adapts the frozen development for the current Palomar intake
rules. Each source now has a module header, public imports and exposed public
section. The original source proof bodies are retained. The tag
`v1.0-round21` preserves the original byte-for-byte source.
`Challenge.lean` declares the theorem and its independently readable crossing
definition using only Mathlib. `Solution.lean` proves exactly the same declarations
using the Round 21 Mathlib bridge; it does not import Challenge. Comparator
checks both the definition and the theorem. Challenge's deliberate `sorry`
is not used in the proof. See [verification notes](docs/verification.md).
