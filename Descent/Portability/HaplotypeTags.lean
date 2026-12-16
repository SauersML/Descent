/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Core.Ratios
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

assert_below Descent.Decision Descent.Program

/-!
# What all typed sites together say about one more variant

`FlankingTags` follows the mutations that share a branch with a variant.  Sites on other
branches tag it as well, in combination: the carriers of a branch are those of its parent
without those of its sibling.  This module says exactly how much all typed sites can do.

Chromosomes are the points of `Ω`, and site `j` is the set `c j` of its carriers.  Two sites
are `Compatible` if not all four combinations of their alleles occur, the condition of the
four-gamete test (Hudson and Kaplan 1985, Genetics 111:147-164).  Sites that mutated once on
one genealogy without recombination are compatible.  Recombination and repeated mutation
both break the condition.

## Results

* `linearReads_eq_haplotypeReads`: if the typed sites are pairwise compatible, a linear score
  of the sites can be **any** function of the haplotype.  Haplotype scores then add nothing
  to additive ones.
* `mixedVariance_isLeast`: the least mean squared error with which any function of the typed
  haplotype predicts a variant is `∑ₕ aₕ bₕ / (aₕ + bₕ)`, where `aₕ` and `bₕ` are the
  frequencies of haplotype `h` with and without the variant.  No compatibility is needed, so
  this is a floor for every score of typed sites: `mixedVariance_le_linear`.
* `mixedVariance_isLeast_linear`: with compatible sites a linear score attains it.
* `mixed_haplotype_unique`: a variant that is compatible with every typed site is mixed in at
  most **one** haplotype.  Its untagged variance is then `a b / (a + b)` for that haplotype
  alone (`exists_single_mixed_haplotype`), at most the smaller of the two frequencies
  (`mixed_le_min`).

A site on another branch therefore helps exactly when it splits that one haplotype.  A
variant on the same branch splits it completely, and so do its parent and sibling branches
together.

Scope.  The frequencies are those of the population that is scored and trained on; with few
people the weights of rare haplotypes are not learned, and the error is larger.  Chromosomes
are scored one by one.  A genotype is the sum of two of them, so for compatible sites and
random mating both the variance and the least error double.

## Empirical status

None. The bodies are linear algebra on indicator functions and finite sums.
-/

namespace Descent.Portability.HaplotypeTags

open scoped Classical

noncomputable section

variable {Ω J : Type*}

/-! ### Linear reads and haplotype reads -/

/-- The allele count of site `j` on each chromosome. -/
def carries (c : J → Set Ω) (j : J) : Ω → ℝ := (c j).indicator 1

/-- The typed haplotype of a chromosome. -/
def haplotype (c : J → Set Ω) (ω : Ω) : J → Bool := fun j ↦ decide (ω ∈ c j)

/-- Not all four combinations of the alleles of two sites occur. -/
def Compatible (a b : Set Ω) : Prop :=
  ¬((∃ ω, ω ∈ a ∧ ω ∈ b) ∧ (∃ ω, ω ∈ a ∧ ω ∉ b) ∧ (∃ ω, ω ∉ a ∧ ω ∈ b)
    ∧ ∃ ω, ω ∉ a ∧ ω ∉ b)

/-- Linear scores of the typed sites, with an intercept. -/
def linearReads (c : J → Set Ω) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (insert 1 (Set.range (carries c)))

/-- Scores that are any function of the typed haplotype. -/
def haplotypeReads (c : J → Set Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := Set.range fun (s : (J → Bool) → ℝ) ω ↦ s (haplotype c ω)
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, rfl⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by
    rintro r _ ⟨s, rfl⟩
    exact ⟨r • s, rfl⟩

variable {c : J → Set Ω}

theorem one_mem_linearReads : (1 : Ω → ℝ) ∈ linearReads c :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem carries_mem_linearReads (j : J) : carries c j ∈ linearReads c :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

/-- A linear score is a function of the haplotype. -/
theorem linearReads_le_haplotypeReads : linearReads c ≤ haplotypeReads c := by
  refine Submodule.span_le.mpr ?_
  rintro f (rfl | ⟨j, rfl⟩)
  · exact ⟨1, rfl⟩
  · refine ⟨fun h ↦ if h j then 1 else 0, ?_⟩
    funext ω
    by_cases hj : ω ∈ c j <;> simp [haplotype, carries, hj]

/-- The product of two compatible sites is a linear score. -/
theorem carries_mul_mem {i j : J} (hc : Compatible (c i) (c j)) :
    carries c i * carries c j ∈ linearReads c := by
  have hi := carries_mem_linearReads (c := c) i
  have hj := carries_mem_linearReads (c := c) j
  simp only [Compatible, not_and_or] at hc
  rcases hc with habs | habs | habs | habs
  · have hprod : carries c i * carries c j = 0 := by
      funext ω
      by_cases mi : ω ∈ c i
      · have mj : ω ∉ c j := fun mj ↦ habs ⟨ω, mi, mj⟩
        simp [carries, mi, mj]
      · simp [carries, mi]
    rw [hprod]
    exact Submodule.zero_mem _
  · have hprod : carries c i * carries c j = carries c i := by
      funext ω
      by_cases mi : ω ∈ c i
      · have mj : ω ∈ c j := Classical.byContradiction fun mj ↦ habs ⟨ω, mi, mj⟩
        simp [carries, mi, mj]
      · simp [carries, mi]
    rwa [hprod]
  · have hprod : carries c i * carries c j = carries c j := by
      funext ω
      by_cases mj : ω ∈ c j
      · have mi : ω ∈ c i := Classical.byContradiction fun mi ↦ habs ⟨ω, mi, mj⟩
        simp [carries, mi, mj]
      · simp [carries, mj]
    rwa [hprod]
  · have hprod : carries c i * carries c j = carries c i + carries c j - 1 := by
      funext ω
      by_cases mi : ω ∈ c i
      · simp [carries, mi]
      · have mj : ω ∈ c j := Classical.byContradiction fun mj ↦ habs ⟨ω, mi, mj⟩
        simp [carries, mi, mj]
    rw [hprod]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hi hj) one_mem_linearReads

/-- Linear scores of pairwise compatible sites are closed under multiplication. -/
theorem mul_mem_linearReads (hc : ∀ i j, Compatible (c i) (c j)) {f g : Ω → ℝ}
    (hf : f ∈ linearReads c) (hg : g ∈ linearReads c) : f * g ∈ linearReads c := by
  have hle : Submodule.span ℝ (insert 1 (Set.range (carries c)))
      * Submodule.span ℝ (insert 1 (Set.range (carries c))) ≤ linearReads c := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    show f * g ∈ linearReads c
    rcases hf with rfl | ⟨i, rfl⟩
    · rw [one_mul]
      exact Submodule.subset_span hg
    · rcases hg with rfl | ⟨j, rfl⟩
      · rw [mul_one]
        exact carries_mem_linearReads i
      · exact carries_mul_mem (hc i j)
  exact hle (Submodule.mul_mem_mul hf hg)

section Finite

variable [Fintype J]

/-- The indicator of one typed haplotype, as a product over the sites. -/
def cell (c : J → Set Ω) (h : J → Bool) : Ω → ℝ :=
  ∏ j, if h j then carries c j else 1 - carries c j

theorem cell_apply (h : J → Bool) (ω : Ω) :
    cell c h ω = if haplotype c ω = h then 1 else 0 := by
  unfold cell
  rw [Finset.prod_apply]
  split_ifs with heq
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    subst heq
    by_cases hj : ω ∈ c j <;> simp [haplotype, carries, hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp heq
    clear heq
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hb : h j <;> by_cases hmem : ω ∈ c j <;> simp_all [haplotype, carries]

theorem cell_mem_linearReads (hc : ∀ i j, Compatible (c i) (c j)) (h : J → Bool) :
    cell c h ∈ linearReads c := by
  unfold cell
  refine Finset.prod_induction _ (fun f ↦ f ∈ linearReads c)
    (fun _ _ hf hg ↦ mul_mem_linearReads hc hf hg) one_mem_linearReads fun j _ ↦ ?_
  split_ifs
  · exact carries_mem_linearReads j
  · exact Submodule.sub_mem _ one_mem_linearReads (carries_mem_linearReads j)

/-- **Additive scores can do what haplotype scores can.**  If no two typed sites show all
four gametes, every function of the typed haplotype is a linear score of the sites. -/
theorem linearReads_eq_haplotypeReads (hc : ∀ i j, Compatible (c i) (c j)) :
    linearReads c = haplotypeReads c := by
  refine le_antisymm linearReads_le_haplotypeReads ?_
  rintro _ ⟨s, rfl⟩
  have hsum : (fun ω ↦ s (haplotype c ω)) = ∑ h, s h • cell c h := by
    funext ω
    simp [Finset.sum_apply, cell_apply]
  show (fun ω ↦ s (haplotype c ω)) ∈ linearReads c
  rw [hsum]
  exact Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (cell_mem_linearReads hc h)

end Finite

/-! ### The least error -/

/-- Least error within one haplotype: `a (1 - x)² + b x²` is at least `a b / (a + b)`. -/
theorem mixed_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    a * b / (a + b) ≤ a * (1 - x) ^ 2 + b * x ^ 2 := by
  rcases (add_nonneg ha hb).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    positivity
  · rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (a * (1 - x) - b * x)]

/-- The share of carriers attains the least error within one haplotype. -/
theorem mixed_attained {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (1 - a / (a + b)) ^ 2 + b * (a / (a + b)) ^ 2 = a * b / (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with hzero | hpos
  · have ha₀ : a = 0 := by linarith
    have hb₀ : b = 0 := by linarith
    simp [ha₀, hb₀]
  · have hne := hpos.ne'
    rw [one_sub_div hne, add_sub_cancel_left, div_pow, div_pow, ← mul_div_assoc,
      ← mul_div_assoc, ← add_div, div_eq_div_iff (pow_ne_zero 2 hne) hne]
    ring

/-- One haplotype leaves at most the smaller of its two frequencies untagged. -/
theorem mixed_le_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b / (a + b) ≤ min a b := by
  rcases (add_nonneg ha hb).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact le_min ha hb
  · refine le_min ?_ ?_ <;> rw [div_le_iff₀ hpos]
    · nlinarith [mul_nonneg ha ha]
    · nlinarith [mul_nonneg hb hb]

section Risk

variable [Fintype Ω] {ν : Ω → ℝ} {V : Set Ω}

/-- Mean squared error of a score `f` for the variant with carriers `V`, over chromosomes
with frequencies `ν`. -/
def readRisk (ν : Ω → ℝ) (V : Set Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, ν ω * (V.indicator (1 : Ω → ℝ) ω - f ω) ^ 2

/-- Frequency of haplotype `h` with the variant. -/
def withVariant (ν : Ω → ℝ) (c : J → Set Ω) (V : Set Ω) (h : J → Bool) : ℝ :=
  ∑ ω with haplotype c ω = h, ν ω * V.indicator (1 : Ω → ℝ) ω

/-- Frequency of haplotype `h` without the variant. -/
def withoutVariant (ν : Ω → ℝ) (c : J → Set Ω) (V : Set Ω) (h : J → Bool) : ℝ :=
  ∑ ω with haplotype c ω = h, ν ω * (1 - V.indicator (1 : Ω → ℝ) ω)

theorem indicator_mem_unit (V : Set Ω) (ω : Ω) :
    V.indicator (1 : Ω → ℝ) ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hV : ω ∈ V <;> simp [hV]

theorem withVariant_nonneg (hν : ∀ ω, 0 ≤ ν ω) (h : J → Bool) : 0 ≤ withVariant ν c V h :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hν ω) (indicator_mem_unit V ω).1

theorem withoutVariant_nonneg (hν : ∀ ω, 0 ≤ ν ω) (h : J → Bool) :
    0 ≤ withoutVariant ν c V h :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hν ω) (sub_nonneg.mpr (indicator_mem_unit V ω).2)

variable [Fintype J]

/-- The variance of the variant that remains within typed haplotypes. -/
def mixedVariance (ν : Ω → ℝ) (c : J → Set Ω) (V : Set Ω) : ℝ :=
  ∑ h, withVariant ν c V h * withoutVariant ν c V h
    / (withVariant ν c V h + withoutVariant ν c V h)

/-- The error of a haplotype score is a sum over haplotypes. -/
theorem readRisk_haplotype (s : (J → Bool) → ℝ) :
    readRisk ν V (fun ω ↦ s (haplotype c ω))
      = ∑ h, (withVariant ν c V h * (1 - s h) ^ 2 + withoutVariant ν c V h * s h ^ 2) := by
  unfold readRisk
  rw [← Finset.sum_fiberwise Finset.univ (haplotype c)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  unfold withVariant withoutVariant
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (by ext ω; simp only [Finset.mem_filter]) fun ω hω ↦ ?_
  have hh : haplotype c ω = h := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hω
  beta_reduce
  rw [hh]
  by_cases hV : ω ∈ V <;>
    simp only [Set.indicator_apply, hV, if_true, if_false, Pi.one_apply] <;> ring

/-- Predicting the variant by the share of carriers among chromosomes of the same typed
haplotype leaves exactly the variance within haplotypes. -/
theorem readRisk_share (hν : ∀ ω, 0 ≤ ν ω) :
    readRisk ν V (fun ω ↦ withVariant ν c V (haplotype c ω)
        / (withVariant ν c V (haplotype c ω) + withoutVariant ν c V (haplotype c ω)))
      = mixedVariance ν c V := by
  unfold mixedVariance
  refine (readRisk_haplotype (ν := ν) (V := V) (c := c) fun h ↦
    withVariant ν c V h / (withVariant ν c V h + withoutVariant ν c V h)).trans ?_
  exact Finset.sum_congr rfl fun h _ ↦
    mixed_attained (withVariant_nonneg hν h) (withoutVariant_nonneg hν h)

/-- **The least error of any score of typed sites.**  No function of the typed haplotype,
linear or not, predicts the variant better than `∑ₕ aₕ bₕ / (aₕ + bₕ)`, and one attains it. -/
theorem mixedVariance_isLeast (hν : ∀ ω, 0 ≤ ν ω) :
    IsLeast (Set.range fun s : (J → Bool) → ℝ ↦ readRisk ν V fun ω ↦ s (haplotype c ω))
      (mixedVariance ν c V) := by
  constructor
  · exact ⟨fun h ↦ withVariant ν c V h / (withVariant ν c V h + withoutVariant ν c V h),
      readRisk_share hν⟩
  · rintro _ ⟨s, rfl⟩
    show mixedVariance ν c V ≤ readRisk ν V fun ω ↦ s (haplotype c ω)
    rw [readRisk_haplotype s]
    unfold mixedVariance
    exact Finset.sum_le_sum fun h _ ↦
      mixed_le (withVariant_nonneg hν h) (withoutVariant_nonneg hν h) (s h)

/-- A floor for every linear score, with or without recombination. -/
theorem mixedVariance_le_linear (hν : ∀ ω, 0 ≤ ν ω) {f : Ω → ℝ} (hf : f ∈ linearReads c) :
    mixedVariance ν c V ≤ readRisk ν V f := by
  obtain ⟨s, rfl⟩ := linearReads_le_haplotypeReads hf
  exact (mixedVariance_isLeast hν).2 ⟨s, rfl⟩

/-- **Linear scores of compatible sites attain the least error of haplotype scores.** -/
theorem mixedVariance_isLeast_linear (hc : ∀ i j, Compatible (c i) (c j))
    (hν : ∀ ω, 0 ≤ ν ω) :
    IsLeast (readRisk ν V '' (linearReads c : Set (Ω → ℝ))) (mixedVariance ν c V) := by
  constructor
  · obtain ⟨s, hs⟩ := (mixedVariance_isLeast (c := c) (V := V) hν).1
    refine ⟨fun ω ↦ s (haplotype c ω), ?_, hs⟩
    rw [SetLike.mem_coe, linearReads_eq_haplotypeReads hc]
    exact ⟨s, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact mixedVariance_le_linear hν hf

end Risk

/-! ### A variant that fits the typed genealogy -/

/-- **At most one mixed haplotype.**  If the variant is compatible with every typed site, two
haplotypes that both occur with and without it are the same haplotype. -/
theorem mixed_haplotype_unique {V : Set Ω} (hV : ∀ j, Compatible V (c j))
    {ω₁ ω₁' ω₂ ω₂' : Ω} (h₁ : ω₁ ∈ V) (h₁' : ω₁' ∉ V) (h₂ : ω₂ ∈ V) (h₂' : ω₂' ∉ V)
    (hs₁ : haplotype c ω₁ = haplotype c ω₁') (hs₂ : haplotype c ω₂ = haplotype c ω₂') :
    haplotype c ω₁ = haplotype c ω₂ := by
  funext j
  by_contra hne
  have e₁ : ω₁ ∈ c j ↔ ω₁' ∈ c j := by simpa [haplotype] using congrFun hs₁ j
  have e₂ : ω₂ ∈ c j ↔ ω₂' ∈ c j := by simpa [haplotype] using congrFun hs₂ j
  have hne' : ¬(ω₁ ∈ c j ↔ ω₂ ∈ c j) := by simpa [haplotype] using hne
  by_cases m₁ : ω₁ ∈ c j
  · have m₂ : ω₂ ∉ c j := fun m ↦ hne' ⟨fun _ ↦ m, fun _ ↦ m₁⟩
    exact hV j ⟨⟨ω₁, h₁, m₁⟩, ⟨ω₂, h₂, m₂⟩, ⟨ω₁', h₁', e₁.mp m₁⟩,
      ⟨ω₂', h₂', fun m ↦ m₂ (e₂.mpr m)⟩⟩
  · have m₂ : ω₂ ∈ c j := by
      by_contra m
      exact hne' ⟨fun x ↦ absurd x m₁, fun x ↦ absurd x m⟩
    exact hV j ⟨⟨ω₂, h₂, m₂⟩, ⟨ω₁, h₁, m₁⟩, ⟨ω₂', h₂', e₂.mp m₂⟩,
      ⟨ω₁', h₁', fun m ↦ m₁ (e₁.mpr m)⟩⟩

section Single

variable [Fintype Ω] {ν : Ω → ℝ} {V : Set Ω}

theorem exists_carrier {h : J → Bool} (ha : withVariant ν c V h ≠ 0) :
    ∃ ω ∈ V, haplotype c ω = h := by
  obtain ⟨ω, hω, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨ω, ?_, (Finset.mem_filter.mp hω).2⟩
  by_contra hV
  exact hne (by simp [hV])

theorem exists_noncarrier {h : J → Bool} (hb : withoutVariant ν c V h ≠ 0) :
    ∃ ω, ω ∉ V ∧ haplotype c ω = h := by
  obtain ⟨ω, hω, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨ω, fun hV ↦ hne (by simp [hV]), (Finset.mem_filter.mp hω).2⟩

/-- **The untagged variance of a variant that fits the typed genealogy** comes from one
haplotype: it is `a b / (a + b)`, with `a` and `b` the frequencies of that haplotype with and
without the variant. -/
theorem exists_single_mixed_haplotype [Fintype J] (hV : ∀ j, Compatible V (c j)) :
    ∃ h, mixedVariance ν c V = withVariant ν c V h * withoutVariant ν c V h
      / (withVariant ν c V h + withoutVariant ν c V h) := by
  by_cases hex : ∃ h, withVariant ν c V h * withoutVariant ν c V h ≠ 0
  · obtain ⟨h₀, hne₀⟩ := hex
    refine ⟨h₀, ?_⟩
    unfold mixedVariance
    refine Finset.sum_eq_single h₀ (fun h _ hh ↦ ?_)
      fun hout ↦ absurd (Finset.mem_univ h₀) hout
    by_contra hterm
    have hne : withVariant ν c V h * withoutVariant ν c V h ≠ 0 := by
      intro hzero
      exact hterm (by rw [hzero, zero_div])
    obtain ⟨ω₁, h₁, e₁⟩ := exists_carrier (left_ne_zero_of_mul hne)
    obtain ⟨ω₁', h₁', e₁'⟩ := exists_noncarrier (right_ne_zero_of_mul hne)
    obtain ⟨ω₂, h₂, e₂⟩ := exists_carrier (left_ne_zero_of_mul hne₀)
    obtain ⟨ω₂', h₂', e₂'⟩ := exists_noncarrier (right_ne_zero_of_mul hne₀)
    exact hh (e₁.symm.trans ((mixed_haplotype_unique hV h₁ h₁' h₂ h₂' (e₁.trans e₁'.symm)
      (e₂.trans e₂'.symm)).trans e₂))
  · push_neg at hex
    refine ⟨fun _ ↦ false, ?_⟩
    unfold mixedVariance
    rw [hex, zero_div]
    exact Finset.sum_eq_zero fun h _ ↦ by rw [hex h, zero_div]

end Single

end

end Descent.Portability.HaplotypeTags
