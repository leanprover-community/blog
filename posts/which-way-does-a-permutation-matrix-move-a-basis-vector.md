---
author: 'Resonance Null'
category: 'Design patterns'
date: 2026-12-28 07:43:00 UTC+02:00
description: 'Read off the direction of a permutation matrix by applying it to one basis vector in mathlib.'
has_math: false
slug: which-way-does-a-permutation-matrix-move-a-basis-vector
tags: 'mathlib, linear algebra'
title: 'Which way does a permutation matrix move a basis vector?'
type: text
---

🤖 OpenAI Codex wrote this article and checked the Lean examples for Resonance Null.

Suppose σ sends 0 to 1, 1 to 2 and 2 to 0.
In mathlib, where does multiplying a column vector by `σ.permMatrix ℤ` send
the first basis vector?

A transposition makes a poor example for answering this question.
It agrees with its inverse. The three-cycle above can tell the two conventions apart.

<!-- TEASER_END -->

## Start with the output coordinate

Here is all the setup. The code blocks in this post form a single file, checked with
Lean 4.33.0 and [this revision of mathlib](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/Matrix/Permutation.lean#L74-L77).

```lean
import Mathlib.LinearAlgebra.Matrix.Permutation

open Matrix
open scoped Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (σ : Equiv.Perm ι)
```

We might try to build the permutation matrix by relabelling the identity.
What happens if we use the same permutation for both indices?

```lean
example : reindex σ σ (1 : Matrix ι ι R) = 1 :=
  submatrix_one_equiv σ.symm
```

An entry of the identity asks whether its two indices are equal.
Applying the same bijection to both preserves the answer.
This gives a quick way to recognise a change of coordinates that has no effect on the identity.

Now ask what value appears at position `i` after multiplying by the permutation matrix.

```lean
example (v : ι → R) : σ.permMatrix R *ᵥ v = v ∘ σ :=
  permMatrix_mulVec σ
```

The value at output `i` is the input at `σ i`. For the three-cycle,
the vector with entries `(a, b, c)` therefore becomes `(b, c, a)`.
In particular, `(1, 0, 0)` becomes `(0, 0, 1)`. The first basis vector goes to position **2**.

## Turn that convention into a specification

Suppose a construction gives us a matrix `M`.
Depending on the construction, we might know its entries, or we might know its action on vectors.
Here is a way to move between the two descriptions.

```lean
theorem action_iff_entries (M : Matrix ι ι R) :
    (∀ v, M *ᵥ v = v ∘ σ) ↔
    ∀ i j, M i j = if σ i = j then 1 else 0 := by
  constructor
  · intro h i j
    have hij := congrFun (h (Pi.single j 1)) i
    simpa [mulVec_single, Function.comp_apply, Pi.single_apply] using hij
  · intro h v
    have p : M = σ.permMatrix R := by
      ext i j
      rw [h]
      simp
    rw [p, permMatrix_mulVec]
```

The useful step in the forward direction is just one line.

`congrFun (h (Pi.single j 1)) i`

First choose a vector supported at `j`. This picks out column `j` of `M`.
Then evaluate the resulting equality of functions at `i`. This picks out one entry of that column.
The right hand side reads the same basis vector at `σ i`, which is why the test is
`σ i = j`. In the reverse direction, matrix extensionality lets us reuse
`permMatrix_mulVec` without doing a sum.

We can also say where the basis vector goes without writing an inverse.
Start it at `σ i`.

```lean
example (i : ι) :
    σ.permMatrix R *ᵥ Pi.single (σ i) 1 = Pi.single i 1 := by
  rw [permMatrix_mulVec]
  ext j
  simp [Pi.single_apply]
```

## Can we leave one label unchecked?

For a permutation of a finite nonempty set, the last image is forced by the others.
One might reach for cardinalities. Try the following argument instead.

Suppose two permutations agree away from `k`. By surjectivity of τ,
some `j` satisfies `τ j = σ k`. If `j ≠ k`, then `σ j = τ j = σ k`,
contradicting injectivity of σ. So `j = k` and the images at `k` agree too.

```lean
omit [Fintype ι] in
theorem last_label (τ : Equiv.Perm ι) (k : ι)
    (h : ∀ i, i ≠ k → σ i = τ i) : σ = τ := by
  ext i
  by_cases hik : i = k
  · subst i
    obtain ⟨j, hj⟩ := τ.surjective (σ k)
    by_cases hjk : j = k
    · exact (hjk ▸ hj : τ k = σ k).symm
    · exact (hjk (σ.injective ((h j hjk).trans hj))).elim
  · exact h i hik
```

The `omit` is a small reward for choosing this argument.
The theorem works for permutations of infinite types as well.
Leave **two** distinct labels unchecked and one can exchange their images.

This shortcut assumes that the maps being compared are already known to be permutations.
A general matrix can have a wrong final column even when all other columns are correct.
In that setting, a specification of the action on every vector gives a reusable way to
recover any entry, including the one a quick example missed.
