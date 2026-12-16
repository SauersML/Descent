/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Core.Ratios
import Descent.Foundations.TransportIdentities

assert_below Descent.Decision Descent.Program

/-!
# Variants that break the same gene: what they share, and what each has of its own

Many rare variants can take away a working copy of the same gene.  Write the effect of variant
`j` as `γ + δⱼ`: a part `γ` of variance `a` that all of them share through the gene, and a part
`δⱼ` of variance `b` of its own.  Unlinked variants are measured one by one, `yⱼ = γ + δⱼ + εⱼ`
with error variance `eⱼ` (residual variance over people times genotype variance).  A score of
single effects reads each `yⱼ` alone, a burden score reads one number for the gene, and the
linear score that knows `a` and `b` reads all of them for every variant.

* `expected_read_error`: the mean squared error of a linear read of `t γ + δⱼ` or of `t γ`
  from the measurements, from second moments alone.
* `sharedRisk_isLeast`: for the shared part the best read leaves `t² a / (1 + a P)`, where
  `P = ∑ₖ 1 / (b + eₖ)` is all that the carried variants say about the gene.
* `measured_isLeast`: a measured variant keeps `b eⱼ / (b + eⱼ)` of its own part and
  `(eⱼ / (b + eⱼ))² a / (1 + a P)` of the shared one.  Any frequencies are allowed.
* `unseen_isLeast`: a variant that **nobody in training carries** still has the share
  `a / (a + b) · L(a P)` of its variance recovered, `L x = x / (1 + x)`.  A score of single
  effects recovers nothing of it.
* `single_read_blind`: the error of reading a variant's own measurement alone depends on
  `a + b` only.  Such a score cannot notice that effects are shared.
* `mixedShare_eq`: for `m` equally frequent variants the recovered share of the gene's variance
  is that of the burden score **plus** `(1 - 1/m) (1 - ρ)² ℓ / (1 + (1 - ρ) ℓ)`, with
  `ρ = a / (a + b)` and `ℓ` the strength of one variant.  So the score that reads both beats
  either end (`burdenShare_le_mixedShare`, `singleShare_le_mixedShare`).
* `singleShare_lt_burdenShare_iff`: the burden score beats single effects exactly while
  `m ℓ κ (1 - κ) < m κ² - 1`, `κ = ρ + (1 - ρ) / m`; for a weak gene, once `ρ` exceeds
  `1 / (1 + √m)` (`weak_gene_threshold`).

The covariance `a + b [j = k]` is the exchangeable one of the tests that combine burden and
variance components (Lee, Wu and Lin 2012, Biostatistics 13:762-775).

## Empirical status

None. The bodies are moment identities, a completed square and elementary inequalities.
-/

namespace Descent.Portability.SharedGeneEffect

open Foundations

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {a b t : ℝ} (e : J → ℝ)

/-! ### The error of a linear read -/

/-- The error of reading `t γ` by `∑ₖ wₖ yₖ`, when `yₖ = γ + δₖ + εₖ`. -/
def sharedRisk (a b t : ℝ) (e : J → ℝ) (w : J → ℝ) : ℝ :=
  a * (t - ∑ k, w k) ^ 2 + ∑ k, (b + e k) * w k ^ 2

/-- The error of reading the whole effect `γ + δⱼ` of a measured variant by `∑ₖ wₖ yₖ`. -/
def measuredRisk (a b : ℝ) (e : J → ℝ) (j : J) (w : J → ℝ) : ℝ :=
  a * (1 - ∑ k, w k) ^ 2 + b * ∑ k, ((if k = j then 1 else 0) - w k) ^ 2 + ∑ k, e k * w k ^ 2

/-- **The errors are expected squares.**  Let `γ`, the `δₖ` and the `εₖ` be uncorrelated with
variances `a`, `b` and `eₖ`.  Reading `s γ + ∑ₖ cₖ δₖ` by `∑ₖ wₖ (γ + δₖ + εₖ)` misses it by
`a (s - ∑ₖ wₖ)² + b ∑ₖ (cₖ - wₖ)² + ∑ₖ eₖ wₖ²` in mean square. -/
theorem expected_read_error {Ω : Type*} (E : ExpFunctional Ω) (γ : Ω → ℝ) (δ ε : Ω → J → ℝ)
    (hγ : E (fun ω ↦ γ ω * γ ω) = a) (hγδ : ∀ k, E (fun ω ↦ γ ω * δ ω k) = 0)
    (hγε : ∀ k, E (fun ω ↦ γ ω * ε ω k) = 0)
    (hδ : ∀ k l, E (fun ω ↦ δ ω k * δ ω l) = if k = l then b else 0)
    (hδε : ∀ k l, E (fun ω ↦ δ ω k * ε ω l) = 0)
    (hε : ∀ k l, E (fun ω ↦ ε ω k * ε ω l) = if k = l then e k else 0)
    (s : ℝ) (c w : J → ℝ) :
    E (fun ω ↦ (s * γ ω + ∑ k, c k * δ ω k - ∑ k, w k * (γ ω + δ ω k + ε ω k)) ^ 2)
      = a * (s - ∑ k, w k) ^ 2 + b * ∑ k, (c k - w k) ^ 2 + ∑ k, e k * w k ^ 2 := by
  have hexpand : (fun ω ↦ (s * γ ω + ∑ k, c k * δ ω k
        - ∑ k, w k * (γ ω + δ ω k + ε ω k)) ^ 2)
      = (s - ∑ k, w k) ^ 2 • (fun ω ↦ γ ω * γ ω)
        + (∑ k, (2 * (s - ∑ l, w l) * (c k - w k)) • (fun ω ↦ γ ω * δ ω k))
        + (∑ k, (-(2 * (s - ∑ l, w l) * w k)) • (fun ω ↦ γ ω * ε ω k))
        + (∑ k, ∑ l, ((c k - w k) * (c l - w l)) • (fun ω ↦ δ ω k * δ ω l))
        + (∑ k, ∑ l, (-(2 * (c k - w k) * w l)) • (fun ω ↦ δ ω k * ε ω l))
        + (∑ k, ∑ l, (w k * w l) • (fun ω ↦ ε ω k * ε ω l)) := by
    funext ω
    have hinner : s * γ ω + ∑ k, c k * δ ω k - ∑ k, w k * (γ ω + δ ω k + ε ω k)
        = (s - ∑ k, w k) * γ ω + ∑ k, (c k - w k) * δ ω k - ∑ k, w k * ε ω k := by
      simp only [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      ring
    have hsq : ∀ x y z : ℝ, (x * γ ω + y - z) ^ 2
        = x ^ 2 * (γ ω * γ ω) + 2 * x * γ ω * y - 2 * x * γ ω * z + y * y - 2 * (y * z)
          + z * z := by
      intro x y z
      ring
    rw [hinner, hsq]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul_sum]
    have h₁ : 2 * (s - ∑ k, w k) * γ ω * ∑ k, (c k - w k) * δ ω k
        = ∑ k, 2 * (s - ∑ l, w l) * (c k - w k) * (γ ω * δ ω k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h₂ : 2 * (s - ∑ k, w k) * γ ω * ∑ k, w k * ε ω k
        = -∑ k, -(2 * (s - ∑ l, w l) * w k) * (γ ω * ε ω k) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h₃ : ∑ k, ∑ l, (c k - w k) * δ ω k * ((c l - w l) * δ ω l)
        = ∑ k, ∑ l, (c k - w k) * (c l - w l) * (δ ω k * δ ω l) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have h₄ : 2 * ∑ k, ∑ l, (c k - w k) * δ ω k * (w l * ε ω l)
        = -∑ k, ∑ l, -(2 * (c k - w k) * w l) * (δ ω k * ε ω l) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h₅ : ∑ k, ∑ l, w k * ε ω k * (w l * ε ω l)
        = ∑ k, ∑ l, w k * w l * (ε ω k * ε ω l) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h₁, h₂, h₃, h₄, h₅]
    ring
  rw [hexpand]
  simp only [E.add_eval, ExpFunctional.eval_sum, E.smul_eval, hγ, hγδ, hγε, hδ, hδε, hε,
    mul_zero, Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.mul_sum]
  have hb : ∀ k, (c k - w k) * (c k - w k) * b = b * (c k - w k) ^ 2 := fun k ↦ by ring
  have he : ∀ k, w k * w k * e k = e k * w k ^ 2 := fun k ↦ by ring
  simp only [hb, he]
  ring

omit [DecidableEq J] in
/-- An unmeasured variant: its own part is out of reach, the shared part is read as before. -/
theorem unseen_read_error (w : J → ℝ) :
    a * (1 - ∑ k, w k) ^ 2 + b * (1 + ∑ k, w k ^ 2) + ∑ k, e k * w k ^ 2
      = b + sharedRisk a b 1 e w := by
  unfold sharedRisk
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ### The best reads -/

/-- What the carried variants say about the gene: `∑ₖ 1 / (b + eₖ)`. -/
def geneEvidence (b : ℝ) (e : J → ℝ) : ℝ := ∑ k, 1 / (b + e k)

/-- Weights of the best read of `t γ`. -/
def sharedWeights (a b t : ℝ) (e : J → ℝ) (k : J) : ℝ :=
  t * a / (1 + a * geneEvidence b e) * (1 / (b + e k))

omit [DecidableEq J] in
theorem geneEvidence_nonneg (hb : 0 ≤ b) (he : ∀ k, 0 < e k) : 0 ≤ geneEvidence b e :=
  Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one (add_nonneg hb (he k).le)

omit [DecidableEq J] in
/-- The error of any read of `t γ` is the least one plus a positive form in the distance from
the best weights. -/
theorem sharedRisk_law (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ∀ k, 0 < e k) (w : J → ℝ) :
    sharedRisk a b t e w = t ^ 2 * a / (1 + a * geneEvidence b e)
      + sharedRisk a b 0 e (fun k ↦ w k - sharedWeights a b t e k) := by
  have hP := geneEvidence_nonneg e hb he
  have hD : 1 + a * geneEvidence b e ≠ 0 := by positivity
  have hg : ∀ k, b + e k ≠ 0 := fun k ↦ (add_pos_of_nonneg_of_pos hb (he k)).ne'
  have hsum : ∑ k, sharedWeights a b t e k
      = t * a / (1 + a * geneEvidence b e) * geneEvidence b e := by
    unfold sharedWeights geneEvidence
    rw [Finset.mul_sum]
  have hterm : ∀ k, (b + e k) * w k ^ 2
      = (b + e k) * (w k - sharedWeights a b t e k) ^ 2
        + (2 * (t * a / (1 + a * geneEvidence b e)) * w k
          - (t * a / (1 + a * geneEvidence b e)) ^ 2 * (1 / (b + e k))) := by
    intro k
    unfold sharedWeights
    generalize t * a / (1 + a * geneEvidence b e) = r
    have := hg k
    field_simp
    ring
  have hquad : ∑ k, (b + e k) * w k ^ 2
      = ∑ k, (b + e k) * (w k - sharedWeights a b t e k) ^ 2
        + (2 * (t * a / (1 + a * geneEvidence b e)) * ∑ k, w k
          - (t * a / (1 + a * geneEvidence b e)) ^ 2 * geneEvidence b e) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  simp only [sharedRisk]
  rw [hquad, Finset.sum_sub_distrib, hsum]
  generalize ∑ k, (b + e k) * (w k - sharedWeights a b t e k) ^ 2 = q
  generalize ∑ k, w k = s
  generalize geneEvidence b e = P at hD ⊢
  field_simp
  ring

omit [DecidableEq J] in
/-- **The shared part.**  No linear read of `t γ` leaves less than `t² a / (1 + a P)`, and one
leaves exactly that. -/
theorem sharedRisk_isLeast (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ∀ k, 0 < e k) :
    IsLeast (Set.range (sharedRisk a b t e)) (t ^ 2 * a / (1 + a * geneEvidence b e)) := by
  constructor
  · refine ⟨sharedWeights a b t e, ?_⟩
    rw [sharedRisk_law e ha hb he]
    simp [sharedRisk]
  · rintro _ ⟨w, rfl⟩
    rw [sharedRisk_law e ha hb he w]
    have hq : 0 ≤ sharedRisk a b 0 e (fun k ↦ w k - sharedWeights a b t e k) :=
      add_nonneg (mul_nonneg ha (sq_nonneg _)) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (add_nonneg hb (he k).le) (sq_nonneg _))
    linarith

/-- A read of a measured variant splits into its own estimate, shrunk as if nothing were
shared, and a read of the shared part that this estimate leaves over. -/
theorem measuredRisk_split (hb : 0 ≤ b) (he : ∀ k, 0 < e k) (j : J) (w : J → ℝ) :
    measuredRisk a b e j w = b * e j / (b + e j)
      + sharedRisk a b (e j / (b + e j)) e
          (fun k ↦ w k - if k = j then b / (b + e j) else 0) := by
  have hg : b + e j ≠ 0 := (add_pos_of_nonneg_of_pos hb (he j)).ne'
  have hterm : ∀ k, b * ((if k = j then (1 : ℝ) else 0) - w k) ^ 2 + e k * w k ^ 2
      = (b + e k) * (w k - if k = j then b / (b + e j) else 0) ^ 2
        + if k = j then b * e j / (b + e j) else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp only [eq_self, if_true]
      field_simp
      ring
    · simp only [if_neg hk]
      ring
  have hshare : e j / (b + e j) - ∑ k, (w k - if k = j then b / (b + e j) else 0)
      = 1 - ∑ k, w k := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    field_simp
    ring
  simp only [measuredRisk, sharedRisk]
  rw [hshare, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
  ring

/-- **A measured variant, any frequencies.**  The best linear read of its effect leaves
`b eⱼ / (b + eⱼ)` of the own part and `(eⱼ / (b + eⱼ))² a / (1 + a P)` of the shared one. -/
theorem measured_isLeast (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ∀ k, 0 < e k) (j : J) :
    IsLeast (Set.range (measuredRisk a b e j))
      (b * e j / (b + e j) + (e j / (b + e j)) ^ 2 * a / (1 + a * geneEvidence b e)) := by
  obtain ⟨⟨w, hw⟩, hleast⟩ := sharedRisk_isLeast (t := e j / (b + e j)) e ha hb he
  constructor
  · refine ⟨fun k ↦ w k + if k = j then b / (b + e j) else 0, ?_⟩
    rw [measuredRisk_split e hb he, ← hw]
    simp
  · rintro _ ⟨v, rfl⟩
    rw [measuredRisk_split e hb he]
    have := hleast ⟨fun k ↦ v k - if k = j then b / (b + e j) else 0, rfl⟩
    linarith

omit [DecidableEq J] in
/-- **A variant nobody in training carries.**  Through its gene the best linear read still
recovers `a L(a P)` of its variance `a + b`: the shared share times what the carried variants
say about the gene. -/
theorem unseen_isLeast (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ∀ k, 0 < e k) :
    IsLeast (Set.range fun w : J → ℝ ↦ b + sharedRisk a b 1 e w)
      (a + b - a * Core.saturation (a * geneEvidence b e)) := by
  have hD : 1 + a * geneEvidence b e ≠ 0 := by
    have := geneEvidence_nonneg e hb he
    positivity
  have hvalue : a + b - a * Core.saturation (a * geneEvidence b e)
      = b + 1 ^ 2 * a / (1 + a * geneEvidence b e) := by
    unfold Core.saturation
    field_simp
    ring
  rw [hvalue]
  obtain ⟨⟨w, hw⟩, hleast⟩ := sharedRisk_isLeast (t := 1) e ha hb he
  constructor
  · exact ⟨w, by simp only [hw]⟩
  · rintro _ ⟨v, rfl⟩
    have hv : 1 ^ 2 * a / (1 + a * geneEvidence b e) ≤ sharedRisk a b 1 e v := hleast ⟨v, rfl⟩
    change b + 1 ^ 2 * a / (1 + a * geneEvidence b e) ≤ b + sharedRisk a b 1 e v
    linarith

/-- **A score of single effects cannot notice sharing.**  Reading variant `j` by `c yⱼ` alone
misses its effect by `(a + b) (1 - c)² + eⱼ c²`: only the sum of the two variances counts. -/
theorem single_read_blind (j : J) (c : ℝ) :
    measuredRisk a b e j (fun k ↦ if k = j then c else 0)
      = (a + b) * (1 - c) ^ 2 + e j * c ^ 2 := by
  have hown : ∑ k, ((if k = j then (1 : ℝ) else 0) - if k = j then c else 0) ^ 2
      = (1 - c) ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have hnoise : ∑ k, e k * (if k = j then c else 0) ^ 2 = e j * c ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  unfold measuredRisk
  rw [hown, hnoise, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
  ring

/-! ### Equally frequent variants -/

/-- The share of a gene's variance that one burden number can hold: `ρ + (1 - ρ) / m`. -/
def burdenPart (m ρ : ℝ) : ℝ := ρ + (1 - ρ) / m

/-- The recovered share under single effects; `ℓ` is people times the variance one variant
explains, over the residual variance. -/
def singleShare (ℓ : ℝ) : ℝ := Core.saturation ℓ

/-- The recovered share under a burden score: its reach times what is learned of it. -/
def burdenShare (m ρ ℓ : ℝ) : ℝ :=
  burdenPart m ρ * Core.saturation (burdenPart m ρ * (m * ℓ))

/-- The recovered share when both parts are read: one minus the error of `measured_isLeast`
over the variance `a + b`, with `a = ρ`, `b = 1 - ρ`, `m` variants and `eₖ = 1 / ℓ`. -/
def mixedShare (m ρ ℓ : ℝ) : ℝ :=
  1 - ((1 - ρ) * ℓ⁻¹ / (1 - ρ + ℓ⁻¹)
    + (ℓ⁻¹ / (1 - ρ + ℓ⁻¹)) ^ 2 * ρ / (1 + ρ * (m * (1 / (1 - ρ + ℓ⁻¹)))))

/-- `mixedShare` is what the best linear read recovers of each of `|J|` equally frequent
variants. -/
theorem mixedShare_isLeast {ρ ℓ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hℓ : 0 < ℓ) (j : J) :
    IsLeast (Set.range (measuredRisk ρ (1 - ρ) (fun _ : J ↦ ℓ⁻¹) j))
      (1 - mixedShare (Fintype.card J) ρ ℓ) := by
  have h : IsLeast (Set.range (measuredRisk ρ (1 - ρ) (fun _ : J ↦ ℓ⁻¹) j))
      ((1 - ρ) * ℓ⁻¹ / (1 - ρ + ℓ⁻¹) + (ℓ⁻¹ / (1 - ρ + ℓ⁻¹)) ^ 2 * ρ
        / (1 + ρ * geneEvidence (1 - ρ) (fun _ : J ↦ ℓ⁻¹))) :=
    measured_isLeast (fun _ ↦ ℓ⁻¹) hρ.1 (sub_nonneg.mpr hρ.2) (fun _ ↦ inv_pos.mpr hℓ) j
  have hP : geneEvidence (1 - ρ) (fun _ : J ↦ ℓ⁻¹)
      = Fintype.card J * (1 / (1 - ρ + ℓ⁻¹)) := by
    unfold geneEvidence
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hP] at h
  unfold mixedShare
  rwa [sub_sub_cancel]

variable {m ρ ℓ : ℝ}

theorem one_add_burdenPart_mul (hm : m ≠ 0) :
    1 + burdenPart m ρ * (m * ℓ) = 1 + (1 - ρ) * ℓ + ρ * (m * ℓ) := by
  have hdiv : (1 - ρ) / m * (m * ℓ) = (1 - ρ) * ℓ := by
    rw [← mul_assoc, div_mul_cancel₀ _ hm]
  unfold burdenPart
  rw [add_mul, hdiv]
  ring

theorem burdenPart_mem_Icc (hm : 1 ≤ m) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    burdenPart m ρ ∈ Set.Icc (1 / m) 1 := by
  have hm₀ : 0 < m := by linarith
  have hinv : 1 / m ≤ 1 := (div_le_one hm₀).mpr hm
  have hform : burdenPart m ρ = 1 / m + ρ * (1 - 1 / m) := by
    unfold burdenPart
    ring
  rw [hform]
  constructor
  · have := mul_nonneg hρ.1 (sub_nonneg.mpr hinv)
    linarith
  · have := mul_le_mul_of_nonneg_right hρ.2 (sub_nonneg.mpr hinv)
    linarith

/-- **The mix is the burden score plus what each variant has of its own.** -/
theorem mixedShare_eq (hm : 1 ≤ m) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hℓ : 0 < ℓ) :
    mixedShare m ρ ℓ = burdenShare m ρ ℓ
      + (1 - 1 / m) * ((1 - ρ) * Core.saturation ((1 - ρ) * ℓ)) := by
  have hm₀ : 0 < m := by linarith
  have hb : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hρ₀ : 0 ≤ ρ := hρ.1
  have h₁ : 1 + (1 - ρ) * ℓ ≠ 0 := by positivity
  have h₂ : 1 + (1 - ρ) * ℓ + ρ * (m * ℓ) ≠ 0 := by positivity
  have hg : 1 - ρ + ℓ⁻¹ = (1 + (1 - ρ) * ℓ) / ℓ := by
    rw [eq_div_iff hℓ.ne', add_mul, inv_mul_cancel₀ hℓ.ne']
    ring
  have hD : 1 + ρ * (m * (1 / (1 - ρ + ℓ⁻¹)))
      = (1 + (1 - ρ) * ℓ + ρ * (m * ℓ)) / (1 + (1 - ρ) * ℓ) := by
    rw [hg, one_div_div, eq_div_iff h₁, add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  have hκ := one_add_burdenPart_mul (ρ := ρ) (ℓ := ℓ) hm₀.ne'
  unfold mixedShare burdenShare Core.saturation
  rw [hD, hκ, hg]
  unfold burdenPart
  field_simp
  ring

theorem saturation_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Core.saturation x := by
  unfold Core.saturation
  positivity

/-- The mix is never worse than the burden score. -/
theorem burdenShare_le_mixedShare (hm : 1 ≤ m) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hℓ : 0 < ℓ) :
    burdenShare m ρ ℓ ≤ mixedShare m ρ ℓ := by
  have hm₀ : 0 < m := by linarith
  have hb : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hinv : 0 ≤ 1 - 1 / m := sub_nonneg.mpr ((div_le_one hm₀).mpr hm)
  rw [mixedShare_eq hm hρ hℓ]
  have := mul_nonneg hinv (mul_nonneg hb (saturation_nonneg (mul_nonneg hb hℓ.le)))
  linarith

/-- What the mix gains over single effects, in closed form: `(m - 1) ρ² ℓ` over the product of
the three denominators.  It is zero for one variant or nothing shared, and positive otherwise. -/
theorem mixedShare_sub_singleShare (hm : 1 ≤ m) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hℓ : 0 < ℓ) :
    mixedShare m ρ ℓ - singleShare ℓ
      = (m - 1) * ρ ^ 2 * ℓ
        / ((1 + ℓ) * (1 + (1 - ρ) * ℓ) * (1 + (1 - ρ) * ℓ + ρ * (m * ℓ))) := by
  have hm₀ : 0 < m := by linarith
  have hb : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hρ₀ : 0 ≤ ρ := hρ.1
  have h₀ : 1 + ℓ ≠ 0 := by positivity
  have h₁ : 1 + (1 - ρ) * ℓ ≠ 0 := by positivity
  have h₂ : 1 + (1 - ρ) * ℓ + ρ * (m * ℓ) ≠ 0 := by positivity
  have hκ := one_add_burdenPart_mul (ρ := ρ) (ℓ := ℓ) hm₀.ne'
  rw [mixedShare_eq hm hρ hℓ]
  unfold burdenShare singleShare Core.saturation
  rw [hκ]
  unfold burdenPart
  field_simp
  ring

/-- The mix is never worse than single effects. -/
theorem singleShare_le_mixedShare (hm : 1 ≤ m) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hℓ : 0 < ℓ) :
    singleShare ℓ ≤ mixedShare m ρ ℓ := by
  have hm₀ : 0 ≤ m - 1 := sub_nonneg.mpr hm
  have hm₁ : 0 ≤ m := by linarith
  have hb : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hρ₀ : 0 ≤ ρ := hρ.1
  rw [← sub_nonneg, mixedShare_sub_singleShare hm hρ hℓ]
  positivity

/-- **When a burden score beats single effects.**  Exactly while the gene is weak enough:
`m ℓ κ (1 - κ) < m κ² - 1`, with `κ` the burden's reach. -/
theorem singleShare_lt_burdenShare_iff (hm : 1 ≤ m) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hℓ : 0 < ℓ) :
    singleShare ℓ < burdenShare m ρ ℓ
      ↔ m * ℓ * (burdenPart m ρ * (1 - burdenPart m ρ)) < m * burdenPart m ρ ^ 2 - 1 := by
  have hm₀ : 0 < m := by linarith
  have hκ : 0 < burdenPart m ρ :=
    lt_of_lt_of_le (by positivity) (burdenPart_mem_Icc hm hρ).1
  unfold singleShare burdenShare Core.saturation
  generalize burdenPart m ρ = κ at hκ ⊢
  have h₁ : 0 < 1 + ℓ := by linarith
  have h₂ : 0 < 1 + κ * (m * ℓ) := by positivity
  have hkey : κ * (κ * (m * ℓ)) * (1 + ℓ) - ℓ * (1 + κ * (m * ℓ))
      = ℓ * ((m * κ ^ 2 - 1) - m * ℓ * (κ * (1 - κ))) := by ring
  rw [← mul_div_assoc, div_lt_div_iff₀ h₁ h₂, ← sub_pos, hkey, mul_pos_iff_of_pos_left hℓ,
    sub_pos]

/-- For a weak gene the burden score wins once `ρ` exceeds `1 / (1 + √m)`. -/
theorem weak_gene_threshold (hm : 1 < m) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    0 < m * burdenPart m ρ ^ 2 - 1 ↔ 1 / (1 + Real.sqrt m) < ρ := by
  have hm₀ : 0 < m := by linarith
  have hκ : 0 < burdenPart m ρ :=
    lt_of_lt_of_le (by positivity) (burdenPart_mem_Icc hm.le hρ).1
  have hr : 1 < Real.sqrt m := Real.lt_sqrt_of_sq_lt (by simpa using hm)
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm₀.le
  generalize Real.sqrt m = r at hr hsq ⊢
  have hr₀ : 0 < r := by linarith
  have hfactor : m * burdenPart m ρ ^ 2 - 1
      = (r * burdenPart m ρ - 1) * (r * burdenPart m ρ + 1) := by
    rw [← hsq]
    ring
  have hform : (r * burdenPart m ρ - 1) * r = (r - 1) * (ρ * (1 + r) - 1) := by
    have hdiv : (1 - ρ) / m * (r * r) = 1 - ρ := by
      rw [← hsq, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hr₀.ne')]
    have hopen : (r * burdenPart m ρ - 1) * r = ρ * (r * r) + (1 - ρ) / m * (r * r) - r := by
      unfold burdenPart
      ring
    rw [hopen, hdiv]
    ring
  rw [hfactor, mul_pos_iff_of_pos_right (by positivity : 0 < r * burdenPart m ρ + 1),
    ← mul_pos_iff_of_pos_right hr₀, hform, mul_pos_iff_of_pos_left (sub_pos.mpr hr), sub_pos,
    div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + r)]

end

end Descent.Portability.SharedGeneEffect
