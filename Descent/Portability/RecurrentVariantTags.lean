/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Core.Ratios
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

assert_below Descent.Decision Descent.Program

/-!
# Tagging a variant that arose more than once

Many structural variants recur: the same deletion or duplication arises on several
haplotypes.  Each origin has its own branch of the genealogy and its own tags, so a tag of one
origin says nothing about the copies that descend from another.

A haplotype carries the variant from origin `o` with frequency `f o`, or does not carry it.
The tags see the origins in `T` perfectly and cannot tell the others from haplotypes without
the variant.  A score of the tags is then any choice of one value for each tagged origin and
one common value for all remaining haplotypes.

* `untaggedByOrigins_isLeast`: the least mean squared error over **all** such scores, linear
  or not, is `R (1 - F) / (1 - A)`, with `F` the frequency of the variant, `A` the part from
  tagged origins and `R` the rest.
* `untaggedShare_eq`: as a share of the variant's variance `F (1 - F)` this is
  `(R / F) / (1 - A)`.
* `share_le_untaggedShare`: it is at least `R / F`, the share of the copies that descend from
  untagged origins, and close to it when the variant is rare.
* `single_origin_r2`: one tagged origin of frequency `a` gives
  `R² = a (1 - F) / (F (1 - a))`.

For a recurrent variant the frequency of each origin therefore replaces the total frequency.
A common variant made of many rare origins is tagged only as well as rare variants are typed.

The last formula is the largest `r²` that two biallelic sites of frequencies `a ≤ F` can have
(VanLiere and Rosenberg 2008, Theoretical Population Biology 74:130-137).

Scope.  Tagged origins are tagged perfectly here; `FlankingTags` treats how recombination
erodes the tags of one origin.  The two are not combined.  The statements are for haplotypes;
under random mating both the variance and the least error of a genotype are twice those of a
haplotype, and the shares are the same.

## Empirical status

None. The bodies are finite sums and one completed square.
-/

namespace Descent.Portability.RecurrentVariantTags

noncomputable section

variable {O : Type*} [Fintype O] [DecidableEq O]

/-- What a score of the tags says about a haplotype that carries the variant from origin `o`:
its own value for a tagged origin, the common value `c` otherwise. -/
def seen (T : Finset O) (t : O → ℝ) (c : ℝ) (o : O) : ℝ := if o ∈ T then t o else c

/-- Mean squared error of a score of the tags.  Carriers have value one; haplotypes without
the variant have value zero and the common score `c`. -/
def originRisk (f : O → ℝ) (T : Finset O) (t : O → ℝ) (c : ℝ) : ℝ :=
  ∑ o, f o * (1 - seen T t c o) ^ 2 + (1 - ∑ o, f o) * c ^ 2

/-- The variance of the variant that tags of the origins in `T` leave untagged. -/
def untaggedByOrigins (f : O → ℝ) (T : Finset O) : ℝ :=
  (∑ o ∈ Tᶜ, f o) * (1 - ∑ o, f o) / (1 - ∑ o ∈ T, f o)

variable {f : O → ℝ} {T : Finset O}

/-- The error splits into tagged origins, untagged origins and haplotypes without the
variant. -/
theorem originRisk_eq (f : O → ℝ) (T : Finset O) (t : O → ℝ) (c : ℝ) :
    originRisk f T t c = ∑ o ∈ T, f o * (1 - t o) ^ 2
      + (∑ o ∈ Tᶜ, f o) * (1 - c) ^ 2 + (1 - ∑ o, f o) * c ^ 2 := by
  have htagged : ∑ o ∈ T, f o * (1 - seen T t c o) ^ 2 = ∑ o ∈ T, f o * (1 - t o) ^ 2 :=
    Finset.sum_congr rfl fun o ho ↦ by rw [seen, if_pos ho]
  have hrest : ∑ o ∈ Tᶜ, f o * (1 - seen T t c o) ^ 2 = (∑ o ∈ Tᶜ, f o) * (1 - c) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun o ho ↦ by rw [seen, if_neg (Finset.mem_compl.mp ho)]
  unfold originRisk
  rw [← Finset.sum_add_sum_compl T fun o ↦ f o * (1 - seen T t c o) ^ 2, htagged, hrest]

/-- **What tags of some origins can do for a recurrent variant.**  No score of the tags has a
smaller mean squared error than `R (1 - F) / (1 - A)`, and one score attains it. -/
theorem untaggedByOrigins_isLeast (hf : ∀ o, 0 ≤ f o) (hF : ∑ o, f o ≤ 1)
    (hT : ∑ o ∈ T, f o < 1) :
    IsLeast (Set.range fun s : (O → ℝ) × ℝ ↦ originRisk f T s.1 s.2)
      (untaggedByOrigins f T) := by
  have hsum := Finset.sum_add_sum_compl T f
  have hd : 0 < 1 - ∑ o ∈ T, f o := by linarith
  constructor
  · refine ⟨(fun _ ↦ 1, (∑ o ∈ Tᶜ, f o) / (1 - ∑ o ∈ T, f o)), ?_⟩
    show originRisk f T (fun _ ↦ 1) ((∑ o ∈ Tᶜ, f o) / (1 - ∑ o ∈ T, f o))
      = untaggedByOrigins f T
    rw [originRisk_eq, untaggedByOrigins, ← hsum]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, zero_add]
    generalize ∑ o ∈ Tᶜ, f o = r
    generalize ∑ o ∈ T, f o = a at hd ⊢
    have hd' : 1 - a ≠ 0 := hd.ne'
    have hcompl : 1 - r / (1 - a) = (1 - (a + r)) / (1 - a) := by
      rw [eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
      ring
    rw [hcompl, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_div_iff (pow_ne_zero 2 hd') hd']
    ring
  · rintro _ ⟨⟨t, c⟩, rfl⟩
    show untaggedByOrigins f T ≤ originRisk f T t c
    have htagged : 0 ≤ ∑ o ∈ T, f o * (1 - t o) ^ 2 :=
      Finset.sum_nonneg fun o _ ↦ mul_nonneg (hf o) (sq_nonneg _)
    rw [originRisk_eq, untaggedByOrigins, ← hsum]
    generalize ∑ o ∈ T, f o * (1 - t o) ^ 2 = e at htagged ⊢
    generalize ∑ o ∈ Tᶜ, f o = r
    generalize ∑ o ∈ T, f o = a at hd ⊢
    rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg (r * (1 - c) - (1 - (a + r)) * c), mul_nonneg htagged hd.le]

/-- **The untagged share of a recurrent variant** is the share of its copies that descend
from untagged origins, divided by one minus the frequency of the tagged ones. -/
theorem untaggedShare_eq (hF₀ : ∑ o, f o ≠ 0) (hF₁ : ∑ o, f o ≠ 1)
    (hT : ∑ o ∈ T, f o ≠ 1) :
    untaggedByOrigins f T / ((∑ o, f o) * (1 - ∑ o, f o))
      = Core.share (∑ o ∈ Tᶜ, f o) (∑ o ∈ T, f o) / (1 - ∑ o ∈ T, f o) := by
  have hsum : ∑ o ∈ Tᶜ, f o + ∑ o ∈ T, f o = ∑ o, f o := by
    rw [add_comm, Finset.sum_add_sum_compl]
  have h₁ : 1 - ∑ o, f o ≠ 0 := sub_ne_zero.mpr hF₁.symm
  have h₂ : 1 - ∑ o ∈ T, f o ≠ 0 := sub_ne_zero.mpr hT.symm
  unfold untaggedByOrigins Core.share
  rw [hsum, div_div, div_div,
    div_eq_div_iff (mul_ne_zero h₂ (mul_ne_zero hF₀ h₁)) (mul_ne_zero hF₀ h₂)]
  ring

/-- At least the copies from untagged origins stay untagged. -/
theorem share_le_untaggedShare (hf : ∀ o, 0 ≤ f o) (hF₀ : ∑ o, f o ≠ 0)
    (hF₁ : ∑ o, f o ≠ 1) (hT : ∑ o ∈ T, f o < 1) :
    Core.share (∑ o ∈ Tᶜ, f o) (∑ o ∈ T, f o)
      ≤ untaggedByOrigins f T / ((∑ o, f o) * (1 - ∑ o, f o)) := by
  have hr : 0 ≤ ∑ o ∈ Tᶜ, f o := Finset.sum_nonneg fun o _ ↦ hf o
  have ha : 0 ≤ ∑ o ∈ T, f o := Finset.sum_nonneg fun o _ ↦ hf o
  rw [untaggedShare_eq hF₀ hF₁ hT.ne]
  exact le_div_self (div_nonneg hr (add_nonneg hr ha)) (by linarith) (by linarith)

/-- **One tagged origin.**  A tag of an origin of frequency `f o` reaches
`R² = f o (1 - F) / (F (1 - f o))` with a variant of total frequency `F`. -/
theorem single_origin_r2 (o : O) (hF₀ : ∑ i, f i ≠ 0) (hF₁ : ∑ i, f i ≠ 1) (ho : f o ≠ 1) :
    1 - untaggedByOrigins f {o} / ((∑ i, f i) * (1 - ∑ i, f i))
      = f o * (1 - ∑ i, f i) / ((∑ i, f i) * (1 - f o)) := by
  have hone : ∑ i ∈ ({o} : Finset O), f i = f o := Finset.sum_singleton f o
  have hsum : f o + ∑ i ∈ ({o} : Finset O)ᶜ, f i = ∑ i, f i := by
    rw [← hone, Finset.sum_add_sum_compl]
  have hrest : ∑ i ∈ ({o} : Finset O)ᶜ, f i = ∑ i, f i - f o := by linarith
  have hd : (∑ i, f i) * (1 - f o) ≠ 0 := mul_ne_zero hF₀ (sub_ne_zero.mpr ho.symm)
  rw [untaggedShare_eq (T := {o}) hF₀ hF₁ (by rwa [hone])]
  unfold Core.share
  rw [hone, hrest, sub_add_cancel, div_div, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  ring

end

end Descent.Portability.RecurrentVariantTags
