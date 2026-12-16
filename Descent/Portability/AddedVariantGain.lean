/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Foundations.TransportIdentities
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef

assert_below Descent.Decision Descent.Program

/-!
# What one more causal variant adds to a polygenic score

A score is trained on the variants of a region.  One further causal variant -- a structural
variant, say -- can be left out, in which case its neighbours tag part of it, or be typed
and entered.  This module gives the exact difference in mean squared error between the best
linear score with the variant and the best linear score without it, for any linkage
disequilibrium and any effect variances of the neighbours.

## Setting

`ι` indexes an orthonormal basis of the span of all genotypes in the region.  A variant is a
vector: its squared length is its genotypic variance and the inner product of two variants
is their covariance.  The genetic value is a random vector `g` with covariance `K`, and
training on `n` people with residual variance `σ²` whose linkage disequilibrium is that of
the population leaves the statistic `y = g + ε`, where `ε` has covariance `τ · 1` and
`τ = σ² / n`.  `AddedVariantEffect.expected_score_error` derives `scoreRisk` from these
moments.

* `B` is the covariance contributed by the neighbours, `B = ∑ⱼ vⱼ xⱼ xⱼᵀ` with `vⱼ` the
  effect variance of neighbour `j`.
* The added variant is `z = u + w`.  `u` is its regression on the typed variants and `w` the
  part no typed variant carries, so `u ⬝ w = 0` and `B w = 0`.  For a variant of unit
  variance, `u ⬝ u` is the tagging `R²` and `w ⬝ w = 1 - R²`.
* `h` is the variance of its effect, and `S = h / τ` is the strength of the evidence on it.

## Results

* `scoreErrorCovariance_eq`: the error covariance of any linear score is that of the best
  one plus a positive semidefinite excess.
* `addedVariantGain_isLeast`: `addedVariantGain` is the best risk of a score that uses
  typed variants only, less the best risk of a score that also uses `z`.
* `addedVariantGain_eq`: the gain is a closed expression in two numbers besides `R²`, `S`
  and `h`.  With `v = (1 + B / τ)⁻¹ u` they are `α = u ⬝ v` and `β = v ⬝ v`.
* `addedVariantGain_mem_Icc`: whatever the neighbours,
  `h (1 - R²) L(S (1 - R²)) ≤ gain ≤ h L(S) - h R² L(S R²)` with `L x = x / (1 + x)`.
* `addedVariantGain_no_neighbour_effect` attains the upper end, when no neighbour has an
  effect.  `addedVariantGain_tendsto_free` approaches the lower end, when the effect along
  the tagged direction is free.

The best linear score is the best score of any kind when effects and noise are Gaussian.
For other effect laws the statements here are about linear scores.

## Empirical status

None. The bodies are linear algebra: the least mean squared error of a linear read of a
statistic whose first two moments are given.  Whether a cohort's statistic has those moments
is a property of data this module does not see.
-/

namespace Descent.Portability.AddedVariantGain

open Matrix Filter Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The error of a linear score -/

/-- The part of the genetic value that the data leave unlearned, `(1 + K / τ)⁻¹`: the
operator that is `1` where there is no signal and tends to `0` where the signal is strong. -/
def unlearned (K : Matrix ι ι ℝ) (τ : ℝ) : Matrix ι ι ℝ := (1 + τ⁻¹ • K)⁻¹

/-- Error covariance of the linear score with weights `W`: what shrinkage loses of the
genetic value plus the noise that the weights let through. -/
def scoreErrorCovariance (K : Matrix ι ι ℝ) (τ : ℝ) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - W) * K * (1 - W)ᵀ + τ • (W * Wᵀ)

/-- Mean squared error of the linear score with weights `W` in the training population. -/
def scoreRisk (K : Matrix ι ι ℝ) (τ : ℝ) (W : Matrix ι ι ℝ) : ℝ :=
  trace (scoreErrorCovariance K τ W)

/-- Mean squared error of the best linear score. -/
def bestRisk (K : Matrix ι ι ℝ) (τ : ℝ) : ℝ := trace (τ • (1 - unlearned K τ))

variable {K B : Matrix ι ι ℝ} {τ h : ℝ}

theorem posDef_one_add_smul (hK : K.PosSemidef) (hτ : 0 < τ) :
    (1 + τ⁻¹ • K : Matrix ι ι ℝ).PosDef :=
  PosDef.one.add_posSemidef (hK.smul (inv_nonneg.mpr hτ.le))

theorem isUnit_det_one_add_smul (hK : K.PosSemidef) (hτ : 0 < τ) :
    IsUnit (1 + τ⁻¹ • K : Matrix ι ι ℝ).det :=
  (isUnit_iff_isUnit_det _).mp (posDef_one_add_smul hK hτ).isUnit

/-- The unlearned part is a symmetric operator. -/
theorem unlearned_transpose (hK : K.PosSemidef) (hτ : 0 < τ) :
    (unlearned K τ)ᵀ = unlearned K τ := by
  have hsymm : (unlearned K τ)ᴴ = unlearned K τ :=
    (posDef_one_add_smul hK hτ).inv.isHermitian
  rwa [conjTranspose_eq_transpose_of_trivial] at hsymm

/-- `K (1 + K / τ)⁻¹ = τ (1 - (1 + K / τ)⁻¹)`. -/
theorem mul_unlearned (hK : K.PosSemidef) (hτ : 0 < τ) :
    K * unlearned K τ = τ • (1 - unlearned K τ) := by
  have hinv : (1 + τ⁻¹ • K) * unlearned K τ = 1 :=
    mul_nonsing_inv _ (isUnit_det_one_add_smul hK hτ)
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at hinv
  have hsub : 1 - unlearned K τ = τ⁻¹ • (K * unlearned K τ) :=
    (eq_sub_of_add_eq' hinv).symm
  rw [hsub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]

/-- `(1 + K / τ)⁻¹ K = τ (1 - (1 + K / τ)⁻¹)`. -/
theorem unlearned_mul (hK : K.PosSemidef) (hτ : 0 < τ) :
    unlearned K τ * K = τ • (1 - unlearned K τ) := by
  have hsymm : Kᵀ = K := by
    have hherm : Kᴴ = K := hK.isHermitian
    rwa [conjTranspose_eq_transpose_of_trivial] at hherm
  have hcomm := congrArg transpose (mul_unlearned hK hτ)
  rw [transpose_mul, unlearned_transpose hK hτ, hsymm, transpose_smul, transpose_sub,
    transpose_one, unlearned_transpose hK hτ] at hcomm
  exact hcomm

/-- **The error covariance law.**  A linear score with weights `W` has the error covariance
of the best one, `τ (1 - (1 + K / τ)⁻¹)`, plus the excess `N (K + τ) Nᵀ`, where `N` is the
distance of `W` from the best weights `1 - (1 + K / τ)⁻¹`. -/
theorem scoreErrorCovariance_eq (hK : K.PosSemidef) (hτ : 0 < τ) (W : Matrix ι ι ℝ) :
    scoreErrorCovariance K τ W = τ • (1 - unlearned K τ)
      + (W - (1 - unlearned K τ)) * (K + τ • (1 : Matrix ι ι ℝ))
        * (W - (1 - unlearned K τ))ᵀ := by
  have hsymm := unlearned_transpose hK hτ
  have hright := mul_unlearned hK hτ
  have hleft := unlearned_mul hK hτ
  generalize unlearned K τ = U at hsymm hright hleft ⊢
  obtain ⟨N, rfl⟩ : ∃ N, W = N + (1 - U) := ⟨W - (1 - U), (sub_add_cancel _ _).symm⟩
  have herr : (1 : Matrix ι ι ℝ) - (N + (1 - U)) = U - N := by abel
  have hdist : N + (1 - U) - (1 - U) = N := by abel
  have hexpand : (U - N) * K * (U - Nᵀ)
      = U * K * (U - Nᵀ) - N * (K * U) + N * K * Nᵀ := by noncomm_ring
  unfold scoreErrorCovariance
  rw [herr, hdist]
  simp only [transpose_sub, transpose_add, transpose_one, hsymm]
  rw [hexpand, hleft, hright]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_add]
  abel

/-- No linear score has a smaller mean squared error than `bestRisk`. -/
theorem bestRisk_le_scoreRisk (hK : K.PosSemidef) (hτ : 0 < τ) (W : Matrix ι ι ℝ) :
    bestRisk K τ ≤ scoreRisk K τ W := by
  have hdata : (K + τ • (1 : Matrix ι ι ℝ)).PosSemidef :=
    hK.add (PosSemidef.one.smul hτ.le)
  have hexcess := (hdata.mul_mul_conjTranspose_same (W - (1 - unlearned K τ))).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial] at hexcess
  unfold scoreRisk bestRisk
  rw [scoreErrorCovariance_eq hK hτ W, trace_add]
  linarith

/-- The weights `1 - (1 + K / τ)⁻¹` attain `bestRisk`. -/
theorem scoreRisk_best (hK : K.PosSemidef) (hτ : 0 < τ) :
    scoreRisk K τ (1 - unlearned K τ) = bestRisk K τ := by
  unfold scoreRisk bestRisk
  rw [scoreErrorCovariance_eq hK hτ]
  simp

/-- `bestRisk` is the least mean squared error among linear scores. -/
theorem bestRisk_isLeast (hK : K.PosSemidef) (hτ : 0 < τ) :
    IsLeast (Set.range (scoreRisk K τ)) (bestRisk K τ) :=
  ⟨⟨_, scoreRisk_best hK hτ⟩, by
    rintro _ ⟨W, rfl⟩
    exact bestRisk_le_scoreRisk hK hτ W⟩

/-! ### Adding a variant is a rank-one change -/

/-- Covariance of the genetic value once a variant `z` with effect variance `h` joins the
neighbours. -/
def withVariant (B : Matrix ι ι ℝ) (h : ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  B + h • vecMulVec z z

omit [DecidableEq ι] in
theorem withVariant_posSemidef (hB : B.PosSemidef) (hh : 0 ≤ h) (z : ι → ℝ) :
    (withVariant B h z).PosSemidef := by
  have hz : (vecMulVec z z).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star z
  exact hB.add (hz.smul hh)

/-- The multiplication behind the rank-one update, for any `M` with right inverse `U`. -/
theorem rankOne_mul_eq (M U : Matrix ι ι ℝ) (z v : ι → ℝ) (s c : ℝ) (hMU : M * U = 1)
    (hMv : M *ᵥ v = z) (hzU : z ᵥ* U = v) :
    (M + s • vecMulVec z z) * (U - c • vecMulVec v v)
      = 1 + (s - c * (1 + s * (z ⬝ᵥ v))) • vecMulVec z v := by
  have h₁ : M * vecMulVec v v = vecMulVec z v := by rw [mul_vecMulVec, hMv]
  have h₂ : vecMulVec z z * U = vecMulVec z v := by rw [vecMulVec_mul, hzU]
  have h₃ : vecMulVec z z * vecMulVec v v = (z ⬝ᵥ v) • vecMulVec z v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, hMU, h₁, h₂, h₃]
  module

/-- The evidence on a variant is nonnegative: `0 ≤ z ⬝ (1 + B / τ)⁻¹ z`. -/
theorem dot_unlearned_nonneg (hB : B.PosSemidef) (hτ : 0 < τ) (z : ι → ℝ) :
    0 ≤ z ⬝ᵥ (unlearned B τ *ᵥ z) := by
  have hpos := (posDef_one_add_smul hB hτ).inv.posSemidef.2 z
  simpa [unlearned] using hpos

/-- **The rank-one update.**  A further variant `z` lowers what is left unlearned along
`(1 + B / τ)⁻¹ z`, and nowhere else. -/
theorem unlearned_withVariant (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) (z : ι → ℝ) :
    unlearned (withVariant B h z) τ
      = unlearned B τ - (h / τ / (1 + h / τ * (z ⬝ᵥ (unlearned B τ *ᵥ z))))
          • vecMulVec (unlearned B τ *ᵥ z) (unlearned B τ *ᵥ z) := by
  have hq := dot_unlearned_nonneg hB hτ z
  have hMU : (1 + τ⁻¹ • B) * unlearned B τ = 1 :=
    mul_nonsing_inv _ (isUnit_det_one_add_smul hB hτ)
  have hMv : (1 + τ⁻¹ • B) *ᵥ (unlearned B τ *ᵥ z) = z := by
    rw [mulVec_mulVec, hMU, one_mulVec]
  have hzU : z ᵥ* unlearned B τ = unlearned B τ *ᵥ z := by
    rw [← mulVec_transpose, unlearned_transpose hB hτ]
  have hsplit : (1 + τ⁻¹ • withVariant B h z : Matrix ι ι ℝ)
      = (1 + τ⁻¹ • B) + (h / τ) • vecMulVec z z := by
    unfold withVariant
    rw [smul_add, smul_smul, ← add_assoc, div_eq_inv_mul]
  have hden : 1 + h / τ * (z ⬝ᵥ (unlearned B τ *ᵥ z)) ≠ 0 := by positivity
  change (1 + τ⁻¹ • withVariant B h z)⁻¹ = _
  apply inv_eq_right_inv
  rw [hsplit, rankOne_mul_eq _ _ z _ _ _ hMU hMv hzU, div_mul_cancel₀ _ hden, sub_self,
    zero_smul, add_zero]

/-- **The risk of a further variant.**  Its effect adds
`h |v|² / (1 + S z ⬝ v)` to the least mean squared error, with `v = (1 + B / τ)⁻¹ z`. -/
theorem bestRisk_withVariant (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) (z : ι → ℝ) :
    bestRisk (withVariant B h z) τ
      = bestRisk B τ + h * ((unlearned B τ *ᵥ z) ⬝ᵥ (unlearned B τ *ᵥ z))
          / (1 + h / τ * (z ⬝ᵥ (unlearned B τ *ᵥ z))) := by
  unfold bestRisk
  rw [unlearned_withVariant hB hτ hh z]
  simp only [trace_smul, trace_sub, trace_vecMulVec, smul_eq_mul]
  have hcancel : τ * (h / τ) = h := by field_simp
  generalize trace (1 : Matrix ι ι ℝ) = a
  generalize trace (unlearned B τ) = b
  generalize (unlearned B τ *ᵥ z) ⬝ᵥ (unlearned B τ *ᵥ z) = c
  generalize 1 + h / τ * (z ⬝ᵥ (unlearned B τ *ᵥ z)) = d
  calc τ * (a - (b - h / τ / d * c)) = τ * (a - b) + τ * (h / τ) * c / d := by ring
    _ = τ * (a - b) + h * c / d := by rw [hcancel]

/-! ### The arm that sees typed variants only -/

/-- What no neighbour carries stays wholly unlearned: `(1 + B / τ)⁻¹ w = w` if `B w = 0`. -/
theorem unlearned_mulVec_of_null (hB : B.PosSemidef) (hτ : 0 < τ) {w : ι → ℝ}
    (hw : B *ᵥ w = 0) : unlearned B τ *ᵥ w = w := by
  have hfix : (1 + τ⁻¹ • B) *ᵥ w = w := by
    rw [add_mulVec, one_mulVec, smul_mulVec, hw, smul_zero, add_zero]
  have hinv : unlearned B τ * (1 + τ⁻¹ • B) = 1 :=
    nonsing_inv_mul _ (isUnit_det_one_add_smul hB hτ)
  calc unlearned B τ *ᵥ w = unlearned B τ *ᵥ ((1 + τ⁻¹ • B) *ᵥ w) := by rw [hfix]
    _ = w := by rw [mulVec_mulVec, hinv, one_mulVec]

omit [DecidableEq ι] in
theorem withVariant_mulVec_of_null {u w : ι → ℝ} (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) :
    withVariant B h u *ᵥ w = 0 := by
  unfold withVariant
  rw [add_mulVec, hw, smul_mulVec, vecMulVec_mulVec, huw]
  simp

/-- Weights that use typed variants only: they read nothing from the part `w` of the added
variant that no typed variant carries, and they predict nothing along it. -/
def TypedOnly (w : ι → ℝ) (W : Matrix ι ι ℝ) : Prop := W *ᵥ w = 0 ∧ w ᵥ* W = 0

/-- The risk of any linear score once the variant has an effect: the neighbours' part plus
`h |(1 - W) z|²`. -/
theorem scoreRisk_withVariant (B : Matrix ι ι ℝ) (τ h : ℝ) (z : ι → ℝ) (W : Matrix ι ι ℝ) :
    scoreRisk (withVariant B h z) τ W
      = scoreRisk B τ W + h * (((1 - W) *ᵥ z) ⬝ᵥ ((1 - W) *ᵥ z)) := by
  have hrank : (1 - W) * vecMulVec z z * (1 - W)ᵀ
      = vecMulVec ((1 - W) *ᵥ z) ((1 - W) *ᵥ z) := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  unfold scoreRisk scoreErrorCovariance withVariant
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hrank]
  simp only [trace_add, trace_smul, trace_vecMulVec, smul_eq_mul]
  ring

/-- **What typed variants cannot reach.**  A score on typed variants pays the whole effect
along `w`, and otherwise behaves as if the added variant were its tagged part `u`. -/
theorem scoreRisk_typedOnly {u w : ι → ℝ} (huw : u ⬝ᵥ w = 0) {W : Matrix ι ι ℝ}
    (hW : TypedOnly w W) :
    scoreRisk (withVariant B h (u + w)) τ W
      = h * (w ⬝ᵥ w) + scoreRisk (withVariant B h u) τ W := by
  obtain ⟨hread, hpredict⟩ := hW
  have hsplit : (1 - W) *ᵥ (u + w) = (1 - W) *ᵥ u + w := by
    rw [mulVec_add, sub_mulVec 1 W w, one_mulVec, hread, sub_zero]
  have hcross : w ⬝ᵥ ((1 - W) *ᵥ u) = 0 := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_mulVec, hpredict, zero_dotProduct,
      dotProduct_comm, huw, sub_zero]
  rw [scoreRisk_withVariant, scoreRisk_withVariant, hsplit, add_dotProduct, dotProduct_add,
    dotProduct_add, hcross, dotProduct_comm ((1 - W) *ᵥ u) w, hcross]
  ring

/-- The least mean squared error among scores on typed variants only. -/
theorem typedOnly_isLeast (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) {u w : ι → ℝ}
    (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) :
    IsLeast {r | ∃ W, TypedOnly w W ∧ scoreRisk (withVariant B h (u + w)) τ W = r}
      (h * (w ⬝ᵥ w) + bestRisk (withVariant B h u) τ) := by
  have hK := withVariant_posSemidef hB hh u
  have hfix : unlearned (withVariant B h u) τ *ᵥ w = w :=
    unlearned_mulVec_of_null hK hτ (withVariant_mulVec_of_null hw huw)
  have hfix' : w ᵥ* unlearned (withVariant B h u) τ = w := by
    rw [← mulVec_transpose, unlearned_transpose hK hτ, hfix]
  constructor
  · refine ⟨1 - unlearned (withVariant B h u) τ, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_mulVec, one_mulVec, hfix, sub_self]
    · rw [vecMul_sub, vecMul_one, hfix', sub_self]
    · rw [scoreRisk_typedOnly huw ⟨by rw [sub_mulVec, one_mulVec, hfix, sub_self],
        by rw [vecMul_sub, vecMul_one, hfix', sub_self]⟩, scoreRisk_best hK hτ]
  · rintro _ ⟨W, hW, rfl⟩
    rw [scoreRisk_typedOnly huw hW]
    linarith [bestRisk_le_scoreRisk hK hτ W]

/-! ### The gain -/

/-- **The gain of typing the variant**: least mean squared error without it, less least mean
squared error with it. -/
def addedVariantGain (B : Matrix ι ι ℝ) (τ h : ℝ) (u w : ι → ℝ) : ℝ :=
  h * (w ⬝ᵥ w) + bestRisk (withVariant B h u) τ - bestRisk (withVariant B h (u + w)) τ

/-- `addedVariantGain` is the difference of the two least risks, whatever numbers are shown
to be those least risks. -/
theorem addedVariantGain_isLeast (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) {u w : ι → ℝ}
    (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) {without withIt : ℝ}
    (hwithout : IsLeast
      {r | ∃ W, TypedOnly w W ∧ scoreRisk (withVariant B h (u + w)) τ W = r} without)
    (hwith : IsLeast (Set.range (scoreRisk (withVariant B h (u + w)) τ)) withIt) :
    addedVariantGain B τ h u w = without - withIt := by
  rw [hwithout.unique (typedOnly_isLeast hB hτ hh hw huw),
    hwith.unique (bestRisk_isLeast (withVariant_posSemidef hB hh (u + w)) hτ)]
  rfl

/-- **The exact gain with causal neighbours.**  With `v = (1 + B / τ)⁻¹ u`, `α = u ⬝ v`,
`β = v ⬝ v`, `p = w ⬝ w` and `S = h / τ`,
`gain = h (p - (β + p) / (1 + S (α + p)) + β / (1 + S α))`. -/
theorem addedVariantGain_eq (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) {u w : ι → ℝ}
    (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) :
    addedVariantGain B τ h u w
      = h * (w ⬝ᵥ w
        - ((unlearned B τ *ᵥ u) ⬝ᵥ (unlearned B τ *ᵥ u) + w ⬝ᵥ w)
            / (1 + h / τ * (u ⬝ᵥ (unlearned B τ *ᵥ u) + w ⬝ᵥ w))
        + (unlearned B τ *ᵥ u) ⬝ᵥ (unlearned B τ *ᵥ u)
            / (1 + h / τ * (u ⬝ᵥ (unlearned B τ *ᵥ u)))) := by
  have hfix := unlearned_mulVec_of_null hB hτ hw
  have hcross : w ⬝ᵥ (unlearned B τ *ᵥ u) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, unlearned_transpose hB hτ, hfix,
      dotProduct_comm, huw]
  have hread : unlearned B τ *ᵥ (u + w) = unlearned B τ *ᵥ u + w := by
    rw [mulVec_add, hfix]
  unfold addedVariantGain
  rw [bestRisk_withVariant hB hτ hh u, bestRisk_withVariant hB hτ hh (u + w), hread]
  simp only [add_dotProduct, dotProduct_add, hcross, huw,
    dotProduct_comm (unlearned B τ *ᵥ u) w, add_zero, zero_add]
  ring

/-! ### Two-sided bounds -/

/-- The two spectral numbers of the neighbours are ordered: `0 ≤ β ≤ α ≤ R²`. -/
theorem spectral_numbers_le (hB : B.PosSemidef) (hτ : 0 < τ) (u : ι → ℝ) :
    (unlearned B τ *ᵥ u) ⬝ᵥ (unlearned B τ *ᵥ u) ≤ u ⬝ᵥ (unlearned B τ *ᵥ u) ∧
      u ⬝ᵥ (unlearned B τ *ᵥ u) ≤ u ⬝ᵥ u := by
  have hMU : (1 + τ⁻¹ • B) * unlearned B τ = 1 :=
    mul_nonsing_inv _ (isUnit_det_one_add_smul hB hτ)
  have hu : u = unlearned B τ *ᵥ u + τ⁻¹ • (B *ᵥ (unlearned B τ *ᵥ u)) := by
    have hcancel : (1 + τ⁻¹ • B) *ᵥ (unlearned B τ *ᵥ u) = u := by
      rw [mulVec_mulVec, hMU, one_mulVec]
    rw [add_mulVec, one_mulVec, smul_mulVec] at hcancel
    exact hcancel.symm
  generalize unlearned B τ *ᵥ u = v at hu ⊢
  have hquad : 0 ≤ v ⬝ᵥ (B *ᵥ v) := by simpa using hB.2 v
  have hinv : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  have hsq : 0 ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hα : u ⬝ᵥ v = v ⬝ᵥ v + τ⁻¹ * (v ⬝ᵥ (B *ᵥ v)) := by
    rw [hu, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (B *ᵥ v) v]
  have hR : u ⬝ᵥ u = v ⬝ᵥ v + 2 * τ⁻¹ * (v ⬝ᵥ (B *ᵥ v))
      + τ⁻¹ ^ 2 * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) := by
    rw [hu]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (B *ᵥ v) v]
    ring
  constructor
  · rw [hα]
    nlinarith [mul_nonneg hinv hquad]
  · rw [hα, hR]
    nlinarith [mul_nonneg hinv hquad, mul_nonneg (sq_nonneg τ⁻¹) hsq]

/-- What a read of strength `S x` recovers of `x`: all of it but `x / (1 + S x)`. -/
theorem mul_saturation_eq {S x : ℝ} (hne : 1 + S * x ≠ 0) :
    x * Core.saturation (S * x) = x - x / (1 + S * x) := by
  unfold Core.saturation
  rw [eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_eq_iff hne]
  ring

/-- The lower end as a statement about real numbers. -/
theorem gain_lower {S p α β : ℝ} (hS : 0 ≤ S) (hp : 0 ≤ p) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    p * Core.saturation (S * p)
      ≤ p - (β + p) / (1 + S * (α + p)) + β / (1 + S * α) := by
  have hSp := mul_nonneg hS hp
  have hSα := mul_nonneg hS hα
  have hβterm : β / (1 + S * (α + p)) ≤ β / (1 + S * α) :=
    div_le_div_of_nonneg_left hβ (by linarith) (by nlinarith)
  have hpterm : p / (1 + S * (α + p)) ≤ p / (1 + S * p) :=
    div_le_div_of_nonneg_left hp (by linarith) (by nlinarith)
  rw [mul_saturation_eq (by linarith), add_div]
  linarith

/-- The upper end as a statement about real numbers. -/
theorem gain_upper {S p r α β : ℝ} (hS : 0 ≤ S) (hp : 0 ≤ p) (hα : 0 ≤ α) (hβα : β ≤ α)
    (hαr : α ≤ r) :
    p - (β + p) / (1 + S * (α + p)) + β / (1 + S * α)
      ≤ (r + p) * Core.saturation (S * (r + p)) - r * Core.saturation (S * r) := by
  have hr := hα.trans hαr
  have hSp := mul_nonneg hS hp
  have hSα := mul_nonneg hS hα
  have hSr := mul_nonneg hS hr
  have hd₁ : 0 < 1 + S * α := by linarith
  have hd₂ : 0 < 1 + S * (α + p) := by nlinarith
  have he₁ : 0 < 1 + S * r := by linarith
  have he₂ : 0 < 1 + S * (r + p) := by nlinarith
  have hstep : β * (1 / (1 + S * α) - 1 / (1 + S * (α + p)))
      ≤ α * (1 / (1 + S * α) - 1 / (1 + S * (α + p))) := by
    have hmono : 1 / (1 + S * (α + p)) ≤ 1 / (1 + S * α) :=
      one_div_le_one_div_of_le hd₁ (by nlinarith)
    exact mul_le_mul_of_nonneg_right hβα (by linarith)
  have hleft : p - (α + p) / (1 + S * (α + p)) + α / (1 + S * α)
      = p - p / ((1 + S * α) * (1 + S * (α + p))) := by
    field_simp
    ring
  have hright : (r + p) * Core.saturation (S * (r + p)) - r * Core.saturation (S * r)
      = p - p / ((1 + S * r) * (1 + S * (r + p))) := by
    unfold Core.saturation
    field_simp
    ring
  have hprod : (1 + S * α) * (1 + S * (α + p)) ≤ (1 + S * r) * (1 + S * (r + p)) := by
    have h₁ : S * α ≤ S * r := mul_le_mul_of_nonneg_left hαr hS
    exact mul_le_mul (by linarith) (by nlinarith) hd₂.le he₁.le
  have hfrac : p / ((1 + S * r) * (1 + S * (r + p))) ≤ p / ((1 + S * α) * (1 + S * (α + p))) :=
    div_le_div_of_nonneg_left hp (mul_pos hd₁ hd₂) hprod
  calc p - (β + p) / (1 + S * (α + p)) + β / (1 + S * α)
      = p - p / (1 + S * (α + p)) + β * (1 / (1 + S * α) - 1 / (1 + S * (α + p))) := by ring
    _ ≤ p - p / (1 + S * (α + p)) + α * (1 / (1 + S * α) - 1 / (1 + S * (α + p))) := by
        linarith
    _ = p - (α + p) / (1 + S * (α + p)) + α / (1 + S * α) := by ring
    _ ≤ (r + p) * Core.saturation (S * (r + p)) - r * Core.saturation (S * r) := by
        rw [hleft, hright]
        linarith

/-- **The gain lies between two closed forms, whatever the neighbours.**  Both need only the
tagging `R² = u ⬝ u`, the untagged part `w ⬝ w`, the effect variance and `S = h / τ`; the
neighbours' effects and all linkage disequilibrium among them drop out. -/
theorem addedVariantGain_mem_Icc (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) {u w : ι → ℝ}
    (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) :
    addedVariantGain B τ h u w ∈ Set.Icc
      (h * (w ⬝ᵥ w * Core.saturation (h / τ * (w ⬝ᵥ w))))
      (h * ((u ⬝ᵥ u + w ⬝ᵥ w) * Core.saturation (h / τ * (u ⬝ᵥ u + w ⬝ᵥ w))
        - u ⬝ᵥ u * Core.saturation (h / τ * (u ⬝ᵥ u)))) := by
  have hS : 0 ≤ h / τ := div_nonneg hh hτ.le
  have hp : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hβ : 0 ≤ (unlearned B τ *ᵥ u) ⬝ᵥ (unlearned B τ *ᵥ u) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  obtain ⟨hβα, hαr⟩ := spectral_numbers_le hB hτ u
  rw [addedVariantGain_eq hB hτ hh hw huw]
  exact ⟨mul_le_mul_of_nonneg_left (gain_lower hS hp (hβ.trans hβα) hβ) hh,
    mul_le_mul_of_nonneg_left (gain_upper hS hp (hβ.trans hβα) hβα hαr) hh⟩

/-- **The upper end is attained** when no neighbour has an effect. -/
theorem addedVariantGain_no_neighbour_effect (hτ : 0 < τ) (hh : 0 ≤ h) {u w : ι → ℝ}
    (huw : u ⬝ᵥ w = 0) :
    addedVariantGain 0 τ h u w
      = h * ((u ⬝ᵥ u + w ⬝ᵥ w) * Core.saturation (h / τ * (u ⬝ᵥ u + w ⬝ᵥ w))
        - u ⬝ᵥ u * Core.saturation (h / τ * (u ⬝ᵥ u))) := by
  have hone : unlearned (0 : Matrix ι ι ℝ) τ = 1 := by simp [unlearned]
  have hS : 0 ≤ h / τ := div_nonneg hh hτ.le
  have hp : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hr : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have he₁ : 1 + h / τ * (u ⬝ᵥ u) ≠ 0 := by positivity
  have he₂ : 1 + h / τ * (u ⬝ᵥ u + w ⬝ᵥ w) ≠ 0 := by positivity
  rw [addedVariantGain_eq PosSemidef.zero hτ hh (zero_mulVec w) huw, hone, one_mulVec,
    mul_saturation_eq he₁, mul_saturation_eq he₂]
  ring

/-- **The lower end is approached** when the effect along the tagged direction is free: its
variance `c` grows without bound. -/
theorem addedVariantGain_tendsto_free (hτ : 0 < τ) (hh : 0 ≤ h) {u w : ι → ℝ}
    (huw : u ⬝ᵥ w = 0) (hu : 0 < u ⬝ᵥ u) :
    Tendsto (fun c : ℝ ↦ addedVariantGain (withVariant 0 c u) τ h u w) atTop
      (𝓝 (h * (w ⬝ᵥ w * Core.saturation (h / τ * (w ⬝ᵥ w))))) := by
  have hS : 0 ≤ h / τ := div_nonneg hh hτ.le
  have hp : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hone : unlearned (0 : Matrix ι ι ℝ) τ = 1 := by simp [unlearned]
  set r := u ⬝ᵥ u with hr
  set p := w ⬝ᵥ w with hpdef
  have hread : ∀ c : ℝ, 0 ≤ c →
      unlearned (withVariant 0 c u) τ *ᵥ u = (1 / (1 + c / τ * r)) • u := by
    intro c hc
    have hd : 1 + c / τ * r ≠ 0 := by positivity
    rw [unlearned_withVariant PosSemidef.zero hτ hc u, hone, one_mulVec, sub_mulVec,
      one_mulVec, smul_mulVec]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← hr]
    field_simp
    ring
  have hform : ∀ᶠ c : ℝ in atTop, addedVariantGain (withVariant 0 c u) τ h u w
      = h * (p - (r * (1 / (1 + c / τ * r)) ^ 2 + p)
            / (1 + h / τ * (r * (1 / (1 + c / τ * r)) + p))
          + r * (1 / (1 + c / τ * r)) ^ 2 / (1 + h / τ * (r * (1 / (1 + c / τ * r))))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    rw [addedVariantGain_eq (withVariant_posSemidef PosSemidef.zero hc u) hτ hh
      (withVariant_mulVec_of_null (zero_mulVec w) huw) huw, hread c hc]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hr, ← hpdef]
    ring_nf
  have hdecay : Tendsto (fun c : ℝ ↦ 1 / (1 + c / τ * r)) atTop (𝓝 0) := by
    have hgrow : Tendsto (fun c : ℝ ↦ 1 + c / τ * r) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_id.atTop_div_const hτ).atTop_mul_const hu)
    simpa [one_div] using hgrow.inv_tendsto_atTop
  have hcont : ContinuousAt (fun x : ℝ ↦ h * (p - (r * x ^ 2 + p) / (1 + h / τ * (r * x + p))
      + r * x ^ 2 / (1 + h / τ * (r * x)))) 0 := by
    have hd₁ : 1 + h / τ * (r * 0 + p) ≠ 0 := by
      have := mul_nonneg hS hp
      simp only [mul_zero, zero_add]
      linarith
    have hd₂ : 1 + h / τ * (r * 0) ≠ 0 := by simp
    fun_prop (disch := assumption)
  have hlimit := hcont.tendsto.comp hdecay
  have hvalue : h * (p - (r * 0 ^ 2 + p) / (1 + h / τ * (r * 0 + p))
      + r * 0 ^ 2 / (1 + h / τ * (r * 0))) = h * (p * Core.saturation (h / τ * p)) := by
    have hd : 1 + h / τ * p ≠ 0 := by positivity
    rw [mul_saturation_eq hd]
    simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero]
  rw [hvalue] at hlimit
  exact hlimit.congr' (hform.mono fun c hc ↦ hc.symm)

end

end Descent.Portability.AddedVariantGain
