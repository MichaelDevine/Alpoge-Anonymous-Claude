module

public import Proofs.CoreArithmetic.EZmodEq158
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic862
public import Proofs.MatrixLinear.EDiscrLt

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

section Sums

variable {R : Type*} [CommRing R] {φ : R →+* ℂ} {x y v w : ℂ} {S T : MvPowerSeries (Fin 2) R}

private def MatrixLinearSumsNs (φ : R →+* ℂ) (x y : ℂ) (S : MvPowerSeries (Fin 2) R) (v : ℂ) : Prop :=
  HasSum (fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e S) * x ^ e 0 * y ^ e 1) v

private lemma has_sum_sum_mem_lem_20 {K : Type*} [RCLike K] {f g : (Fin 2 →₀ ℕ) → K} {a b : K}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun e => ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) (a * b) := by
  have hf' : Summable fun e => ‖f e‖ := summable_norm_iff.mpr hf.summable
  have hg' : Summable fun e => ‖g e‖ := summable_norm_iff.mpr hg.summable
  have h : Summable fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => f z.1 * g z.2 :=
    summable_mul_of_summable_norm hf' hg'
  have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := Fin 2 →₀ ℕ)).hasSum_iff.mpr
    (HasSum.mul hf hg h)
  exact h1.sigma fun e =>
    Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) (fun z => f z.1 * g z.2)

private lemma MatrixLinearSumsNs.mvpoly_poly_supp_le_lem (d : Fin 2 →₀ ℕ) (r : R) :
    MatrixLinearSumsNs φ x y (MvPowerSeries.monomial d r) (φ r * x ^ d 0 * y ^ d 1) := by
  have h := hasSum_single (f := fun e : Fin 2 →₀ ℕ =>
    φ (MvPowerSeries.coeff e (MvPowerSeries.monomial d r)) * x ^ e 0 * y ^ e 1) d
    (fun e he => by simp [MvPowerSeries.coeff_monomial_ne he])
  simpa [MatrixLinearSumsNs] using h

private lemma MatrixLinearSumsNs.const (r : R) : MatrixLinearSumsNs φ x y (MvPowerSeries.C r) (φ r) := by
  simpa using MatrixLinearSumsNs.mvpoly_poly_supp_le_lem (φ := φ) (x := x) (y := y) 0 r

private lemma MatrixLinearSumsNs.mvpoly_poly_eq_lem : MatrixLinearSumsNs φ x y 1 1 := by
  simpa using MatrixLinearSumsNs.const (φ := φ) (x := x) (y := y) 1

private lemma MatrixLinearSumsNs.matrix_linear_eq_lem_3288 : MatrixLinearSumsNs φ x y (MvPowerSeries.X 0) x := by
  simpa [← MvPowerSeries.X_def] using
    MatrixLinearSumsNs.mvpoly_poly_supp_le_lem (φ := φ) (x := x) (y := y) (Finsupp.single 0 1) 1

private lemma MatrixLinearSumsNs.matrix_linear_eq_lem_10278 : MatrixLinearSumsNs φ x y (MvPowerSeries.X 1) y := by
  simpa [← MvPowerSeries.X_def] using
    MatrixLinearSumsNs.mvpoly_poly_supp_le_lem (φ := φ) (x := x) (y := y) (Finsupp.single 1 1) 1

private lemma MatrixLinearSumsNs.core_arithmetic_prop_lem_12 (hS : MatrixLinearSumsNs φ x y S v) (hT : MatrixLinearSumsNs φ x y T w) :
    MatrixLinearSumsNs φ x y (S - T) (v - w) := by
  simpa [MatrixLinearSumsNs, sub_mul] using HasSum.sub hS hT

private lemma MatrixLinearSumsNs.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, MatrixLinearSumsNs φ x y (S i) (v i)) : MatrixLinearSumsNs φ x y (∑ i ∈ s, S i) (∑ i ∈ s, v i) := by
  simpa [MatrixLinearSumsNs, Finset.sum_mul] using hasSum_sum h

private lemma MatrixLinearSumsNs.mul (hS : MatrixLinearSumsNs φ x y S v) (hT : MatrixLinearSumsNs φ x y T w) :
    MatrixLinearSumsNs φ x y (S * T) (v * w) := by
  convert has_sum_sum_mem_lem_20 hS hT using 1
  unfold MatrixLinearSumsNs
  congr! 2 with e
  rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  rw [← hz, map_mul]
  simp only [Finsupp.add_apply]
  ring

private lemma MatrixLinearSumsNs.pow (hS : MatrixLinearSumsNs φ x y S v) (n : ℕ) : MatrixLinearSumsNs φ x y (S ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using MatrixLinearSumsNs.mvpoly_poly_eq_lem
  | succ n ih => simpa only [pow_succ] using ih.mul hS

private lemma MatrixLinearSumsNs.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, MatrixLinearSumsNs φ x y (S i) (v i)) : MatrixLinearSumsNs φ x y (∏ i ∈ s, S i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MatrixLinearSumsNs.mvpoly_poly_eq_lem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma MatrixLinearSumsNs.combinatorics_graph_eq_lem_22 {S : MvPowerSeries (Fin 2) ℤ}
    (h : MatrixLinearSumsNs (Int.castRingHom ℂ) x y S v) :
    MatrixLinearSumsNs φ x y (MvPowerSeries.map (Int.castRingHom R) S) v := by
  simpa [MatrixLinearSumsNs] using h

private noncomputable def matrixLinearDef_1182 {ι : Type*} (g : ι → (Fin 2 →₀ ℕ)) (a : ι → R) :
    MvPowerSeries (Fin 2) R :=
  Function.extend g a 0

private lemma MatrixLinearSumsNs.norm_iff_lem {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    {a : ι → R} (h : HasSum (fun i => φ (a i) * x ^ g i 0 * y ^ g i 1) v) :
    MatrixLinearSumsNs φ x y (matrixLinearDef_1182 g a) v := by
  refine (hg.hasSum_iff fun e he => ?_).mp ?_
  · have h0 : MvPowerSeries.coeff e (matrixLinearDef_1182 g a) = 0 :=
      Function.extend_apply' _ _ _ fun h' => he h'
    simp [h0]
  · convert h using 2 with i
    have h0 : MvPowerSeries.coeff (g i) (matrixLinearDef_1182 g a) = a i := hg.extend_apply _ _ _
    simp [h0]

private lemma matrix_linear_eq_of_inj_lem_46 {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    (a : ι → R) (σ : R →+* R) :
    MvPowerSeries.map σ (matrixLinearDef_1182 g a) = matrixLinearDef_1182 g fun i => σ (a i) := by
  ext e
  rw [MvPowerSeries.coeff_map]
  by_cases he : ∃ i, g i = e
  · obtain ⟨i, rfl⟩ := he
    exact (congrArg σ (hg.extend_apply _ _ _)).trans
      (hg.extend_apply (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) i).symm
  · exact ((congrArg σ (Function.extend_apply' _ _ _ he)).trans (map_zero σ)).trans
      (Function.extend_apply' (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) _ he).symm

private lemma matrix_linear_prop_of_has_sum_sum_lem {f g : (Fin 2 →₀ ℕ) → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) {M : ℝ} (hM : M ≤ 1 / 2) (hS : HasSum f M)
    (hrec : ∀ e, g e ≤ (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) : Summable g := by
  classical
  have prod_prop_lem : ∀ d : Fin 2 →₀ ℕ, ∑ e ∈ Finset.Iic d, g e ≤ 2 := by
    intro d
    obtain ⟨g', hg'⟩ : ∃ g' : (Fin 2 →₀ ℕ) → ℝ, ∀ e, g' e = if e ≤ d then g e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hg0 : ∀ e, 0 ≤ g' e := fun e => by
      rw [hg']
      split_ifs
      exacts [hg e, le_rfl]
    have hs : HasSum g' (∑ e ∈ Finset.Iic d, g' e) :=
      hasSum_sum_of_ne_finset_zero fun e he => by simp [hg', Finset.mem_Iic.not.mp he]
    rw [Finset.sum_congr rfl fun e he => show g' e = g e by simp [hg', Finset.mem_Iic.mp he]] at hs
    have hc := sum_le_hasSum (Finset.Iic d) (fun e _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hf z.1) (hg0 z.2)) (has_sum_sum_mem_lem_20 hS hs)
    have hc' : ∑ e ∈ Finset.Iic d, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2 ≤
        M * ∑ e ∈ Finset.Iic d, g e := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun e he =>
        Finset.sum_congr rfl fun z hz => ?_) hc
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      have hz2 : z.2 ≤ d := le_trans (hz ▸ le_add_self) (Finset.mem_Iic.mp he)
      simp [hg', hz2]
    have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.Iic d) => hrec e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
    simp only [Finset.mem_Iic, zero_le, ite_true] at h2
    have h3 : 0 ≤ ∑ e ∈ Finset.Iic d, g e := Finset.sum_nonneg fun e _ => hg e
    nlinarith
  refine summable_of_sum_le hg (c := 2) fun s => ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    fun e _ _ => hg e) (prod_prop_lem (s.sup id))
  exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) he)

private lemma coeff_eq_of_has_sum_lem (hST : S * T = 1) {M : ℝ} (hM : M ≤ 1 / 2)
    (hS : HasSum (fun e : Fin 2 →₀ ℕ =>
      ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖) M) :
    Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  classical
  have hT : T = 1 + (1 - S) * T := by rw [sub_mul, hST]; ring
  refine Summable.of_norm (matrix_linear_prop_of_has_sum_sum_lem (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hM hS fun e => ?_)
  have he : φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 = (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e,
        (φ (MvPowerSeries.coeff z.1 (1 - S)) * x ^ z.1 0 * y ^ z.1 1) *
          (φ (MvPowerSeries.coeff z.2 T) * x ^ z.2 0 * y ^ z.2 1) := by
    conv_lhs => rw [hT, map_add, map_add, add_mul, add_mul, MvPowerSeries.coeff_mul, map_sum,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · rw [MvPowerSeries.coeff_one]
      split_ifs with h0 <;> simp [h0]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [← hz, map_mul]
      simp only [Finsupp.add_apply]
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (le_of_eq ?_)))
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun z _ => norm_mul _ _

private lemma coeff_eq_of_norm_lem_2 (hST : S * T = 1) (h1 : MvPowerSeries.constantCoeff S = 1)
    {z : ℂ} (hz : z ≠ 0) (hS : MatrixLinearSumsNs φ z z S v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw := (summable_norm_iff.mpr (MatrixLinearSumsNs.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 hS).summable).hasSum
  set M := ∑' e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  set ε : ℝ := 1 / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have prop_fld_734 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  refine ⟨ε * ‖z‖, by positivity, fun x y hx hy => ?_⟩
  have hle : ∀ e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖ ≤
      ε * ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖ := by
    intro e
    by_cases he : e = 0
    · simp [he, h1]
    have hn : e 0 + e 1 ≠ 0 := fun h => he (by
      ext i
      fin_cases i <;> simp <;> omega)
    have deriv_coeff_nat_deg_le_lem_6 : ε ^ (e 0 + e 1) ≤ ε := pow_le_of_le_one hε0.le prop_fld_734 hn
    simp only [norm_mul, norm_pow]
    calc _ ≤ ‖φ (MvPowerSeries.coeff e (1 - S))‖ * (ε * ‖z‖) ^ e 0 * (ε * ‖z‖) ^ e 1 := by gcongr
      _ = ε ^ (e 0 + e 1) * (‖φ (MvPowerSeries.coeff e (1 - S))‖ * ‖z‖ ^ e 0 * ‖z‖ ^ e 1) := by
        ring
      _ ≤ _ := by gcongr
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hw.mul_left ε).summable
  refine coeff_eq_of_has_sum_lem hST ?_ hs.hasSum
  refine (hasSum_le hle hs.hasSum (hw.mul_left ε)).trans ?_
  rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Sums

private lemma combinatorics_graph_eq_lem_5192 (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma norm_le_lem_144 {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → ‖qParam 1 (τ : ℂ)‖ ≤ δ := by
  refine ⟨-Real.log δ / (2 * π), fun τ hτ => ?_⟩
  rw [norm_qParam, ← Real.exp_log hδ, Real.exp_le_exp, div_one]
  rw [div_lt_iff₀ (by positivity)] at hτ
  simp only [UpperHalfPlane.coe_im]
  linarith

private lemma matrix_linear_ne_of_prime_lem_2 (p : ℕ) [Fact p.Prime] :
    ∃ (B : ℕ → MvPowerSeries (Fin 2) ℤ) (Y : ℝ), ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ → ∀ a, p ∣ a → MatrixLinearSumsNs (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
        ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (discrMatrixDef τ₁ - discrMatrixDef τ₂))) := by
  obtain ⟨u, hu1, hu⟩ := has_sum_coeff_eq_lem_4
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinv : u * MvPowerSeries.invOfUnit u 1 = 1 := MvPowerSeries.mul_invOfUnit u 1 hu1
  obtain ⟨v₀, hv₀, -⟩ := hu I I
  obtain ⟨δ, hδ, hsum⟩ := coeff_eq_of_norm_lem_2 (φ := Int.castRingHom ℂ) hinv hu1
    (Complex.exp_ne_zero _) hv₀
  obtain ⟨Y, hY⟩ := norm_le_lem_144 hδ
  refine ⟨fun a => (∑ i ∈ Finset.range (a / p),
      (MvPowerSeries.X 1 ^ p) ^ i * (MvPowerSeries.X 0 ^ p) ^ (a / p - 1 - i)) *
    matrixLinearDef_1182 (fun e : Fin 2 →₀ ℕ => p • e)
      (fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1)), Y,
    fun τ₁ τ₂ h₁ h₂ hj a ha => ?_⟩
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_ne_hyp_74⟩ := hu τ₁ τ₂
  obtain ⟨w, hw⟩ := hsum _ _ (hY τ₁ h₁) (hY τ₂ h₂)
  have hvw : v * w = 1 := by
    have h := MatrixLinearSumsNs.mul (φ := Int.castRingHom ℂ) core_arithmetic_eq_lem_15176 hw
    rw [hinv] at h
    exact HasSum.unique h MatrixLinearSumsNs.mvpoly_poly_eq_lem
  rw [combinatorics_graph_eq_lem_5192 (p := p), combinatorics_graph_eq_lem_5192 (p := p)] at hw h_ne_hyp_74
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  generalize qParam p (τ₁ : ℂ) = x at *
  generalize qParam p (τ₂ : ℂ) = y at *
  have hW := MatrixLinearSumsNs.norm_iff_lem (φ := Int.castRingHom ℂ) (x := x) (y := y) (v := w)
    (g := fun e : Fin 2 →₀ ℕ => p • e) (smul_right_injective _ hp)
    (a := fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1))
    (by simpa [pow_mul] using hw)
  have hG := MatrixLinearSumsNs.core_arithmetic_prop_lem_8 (φ := Int.castRingHom ℂ) (x := x) (y := y) (Finset.range k)
    fun i _ => ((MatrixLinearSumsNs.matrix_linear_eq_lem_10278.pow p).pow i).mul ((MatrixLinearSumsNs.matrix_linear_eq_lem_3288.pow p).pow (k - 1 - i))
  simp only [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)]
  convert hG.mul hW using 1
  have coeff_ne_zero_of_val_lem : (x * y) ^ p * (discrMatrixDef τ₁ - discrMatrixDef τ₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hT₁ hT₂)) (sub_ne_zero.mpr hj)
  rw [div_eq_iff coeff_ne_zero_of_val_lem, mul_pow, h_ne_hyp_74, pow_mul, pow_mul, ← geom_sum₂_mul]
  linear_combination
    -(∑ i ∈ Finset.range k, (y ^ p) ^ i * (x ^ p) ^ (k - 1 - i)) * (y ^ p - x ^ p) * hvw

private lemma CoreArithmeticNs3226.matrix_linear_le_of_det_zmod_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ZMod p) : 0 ≤ injDegDef c ψ a b d := by
  obtain ⟨-, -, core_arithmetic_eq_lem_7230⟩ := H
  obtain ⟨-, -, -, polynomial_rings_le_of_mvpoly_poly_lem_152, -, -, mvpoly_poly_log_height_exists_lem_14, -⟩ := core_arithmetic_eq_lem_7230 ψ hψ
  unfold injDegDef
  rw [← Nat.cast_mul]
  rcases le_or_gt (a * d) m₀ with h | h
  · have h1 := (mvpoly_poly_log_height_exists_lem_14 (a * d) (zmodZmodDef_224 a b d) (Nat.mul_pos ha hd) h
      (by simp [zmodZmodDef_224, Matrix.det_fin_two])).1
    have h2 : 0 ≤ wt t.1 t.2 ψ (zmodZmodDef_224 a b d) (a * d : ℕ) := by
      unfold wt
      positivity
    have h3 : (0 : ℝ) ≤ c ψ (-((a * d : ℕ) : ℤ)) (zmodZmodDef_224 a b d) := le_trans (by positivity) h1
    exact_mod_cast h3
  · exact (polynomial_rings_le_of_mvpoly_poly_lem_152 _ _ (by omega)).ge

private lemma CoreArithmeticNs3226.sum_mem_of_det_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) :
    sumDef_356 c ψ m₀ = ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * injDegDef c ψ a b d else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨-, -, core_arithmetic_eq_lem_7230⟩ := H
  obtain ⟨-, -, -, polynomial_rings_le_of_mvpoly_poly_lem_152, -⟩ := core_arithmetic_eq_lem_7230 ψ hψ
  have h1 : ∀ a ∈ Finset.Icc 1 m₀, (∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * injDegDef c ψ a b d else 0) =
      if p ∣ a then 24 * c ψ (-(a : ℤ) ^ 2) 0 else 0 := by
    intro a ha
    rw [Finset.sum_eq_single_of_mem a ha fun d _ hd => by simp [hd.symm]]
    split_ifs with hpa
    · have h0 : zmodZmodDef_224 (a : ℤ) (0 : ZMod p) a = 0 := by
        have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
        ext i j
        fin_cases i <;> fin_cases j <;> simp [zmodZmodDef_224, this]
      simp [hpa, injDegDef, h0, sq]
    · simp [hpa]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, sumDef_356, Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => a / p) (fun a ha _ => ?_)
    (fun a ha _ a' ha' _ h => ?_) (fun k hk core_arithmetic_exists_lem_758 => ?_) (fun a ha _ => ?_)
  · obtain ⟨ha, k, rfl⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_Icc] at ha ⊢
    rw [Nat.mul_div_cancel_left k hp]
    refine ⟨Nat.pos_of_mul_pos_left ha.1, le_trans (Nat.le_mul_of_pos_left k hp) ha.2⟩
  · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2, h,
      Nat.mul_div_cancel' (Finset.mem_filter.mp ha').2]
  · rw [Finset.mem_Icc] at hk
    refine ⟨p * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp hk.1, ?_⟩,
      dvd_mul_right _ _⟩, core_arithmetic_exists_lem_758, Nat.mul_div_cancel_left k hp⟩
    by_contra hlt
    refine core_arithmetic_exists_lem_758 ?_
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152 _ _ ?_, mul_zero]
    have h2 : (m₀ : ℤ) < (p * k : ℕ) := by exact_mod_cast not_le.mp hlt
    nlinarith [Int.natCast_nonneg m₀]
  · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

private lemma CoreArithmeticNs3226.matrix_linear_eq_of_det_zmod_lem_8 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    {s : ZMod p} (hs : s ≠ 0) (a d : ℤ) (b : ZMod p) :
    injDegDef c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (b * s) d =
      injDegDef c ψ a b d := by
  obtain ⟨-, -, core_arithmetic_eq_lem_7230⟩ := H
  obtain ⟨-, -, -, -, -, -, -, -, -, hconj⟩ := core_arithmetic_eq_lem_7230 ψ hψ
  have h1 : (!![1, 0; 0, s⁻¹] : matrixZmodDef_32 p) * !![1, 0; 0, s] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h2 : (!![1, 0; 0, s] : matrixZmodDef_32 p) * !![1, 0; 0, s⁻¹] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h := hconj ⟨_, _, h1, h2⟩ (-(a * d)) (zmodZmodDef_224 a b d)
  have h3 : (!![1, 0; 0, s⁻¹] : matrixZmodDef_32 p) * zmodZmodDef_224 a b d * !![1, 0; 0, s] = zmodZmodDef_224 a (b * s) d := by
    simp [zmodZmodDef_224, mul_comm (s⁻¹), hs]
  unfold injDegDef
  rw [← h, ← h3]
  rfl

private lemma CoreArithmeticNs3226.matrix_linear_eq_of_zmod_lem_2 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    (IsAbelianHeightsLePred24 k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) + ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)
      (Option.map (· * s) l) = (IsAbelianHeightsLePred24 k c ψ + ext k ψ N₀) l := congrArg₂ (· + ·) (H.matrix_linear_eq_of_zmod_lem_192 hψ hs k l) (matrix_linear_eq_of_zmod_lem_144 hs k l)

private lemma CoreArithmeticNs3226.matrix_linear_eq_of_det_zmod_lem_4 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) :
    combinatoricsGraphDef_288 k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀ = combinatoricsGraphDef_288 k c ψ m₀ N₀ := by
  have diff_det_eq_of_matrix_lem_6 := hψ.conj hs
  have h1 : sumZmodDef k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ =
      sumZmodDef k c ψ m₀ := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (H.matrix_linear_eq_of_det_zmod_lem_8 hψ hs a d b)
  have h2 : sumDef_356 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = sumDef_356 c ψ m₀ := by
    rw [H.sum_mem_of_det_lem diff_det_eq_of_matrix_lem_6, H.sum_mem_of_det_lem hψ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.mulRight₀_apply, H.matrix_linear_eq_of_det_zmod_lem_8 hψ hs, mul_eq_zero, hs, or_false]
  have h3 := matrix_linear_eq_of_zmod_lem_122 hs (H.matrix_linear_eq_of_zmod_lem_2 hψ hs k)
  rw [combinatoricsGraphDef_288, combinatoricsGraphDef_288, h1, h2, h3]

private noncomputable def matrixLinearDef_1022 (B : ℕ → MvPowerSeries (Fin 2) ℤ) (c : primeDef_196 p)
    (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) : MvPowerSeries (Fin 2) ℤ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then B a ^ (24 * injDegDef c ψ a b d).toNat else 1

private lemma CoreArithmeticNs3226.matrix_linear_eq_of_det_zmod_lem_2 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    {s : ZMod p} (hs : s ≠ 0) (B : ℕ → MvPowerSeries (Fin 2) ℤ) :
    matrixLinearDef_1022 B c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = matrixLinearDef_1022 B c ψ m₀ := by
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  rw [← Equiv.prod_comp (Equiv.mulRight₀ s hs)]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.mulRight₀_apply, H.matrix_linear_eq_of_det_zmod_lem_8 hψ hs, mul_eq_zero, hs, or_false]

private lemma sum_prod_mem_lem_16 {ι : Type*} (s : Finset ι) {J : ℂ} (matrix_eq_zero_lem_168 : J ≠ 0) (n : ι → ℤ) :
    J ^ (∑ i ∈ s, n i) = ∏ i ∈ s, J ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ matrix_eq_zero_lem_168, ih]

private lemma CoreArithmeticNs3226.matrix_linear_prop_of_det_lem_4 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t)
    {B : ℕ → MvPowerSeries (Fin 2) ℤ} {τ₁ τ₂ : ℍ} {J : ℂ} (matrix_eq_zero_lem_168 : J ≠ 0)
    (hB : ∀ a, p ∣ a → MatrixLinearSumsNs (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
      ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) / J)) :
    MatrixLinearSumsNs (matrixZmodPrimeDef p).subtype (qParam p τ₁) (qParam p τ₂)
      (combinatoricsGraphDef_574 c ψ m₀ * MvPowerSeries.map (Int.castRingHom _) (matrixLinearDef_1022 B c ψ m₀))
      (prodZmodDef c ψ m₀ τ₁ τ₂ ^ 24 / J ^ sumDef_356 c ψ m₀) := by
  rw [H.sum_mem_of_det_lem hψ, prodZmodDef, combinatoricsGraphDef_574, matrixLinearDef_1022]
  simp only [sum_prod_mem_lem_16 _ matrix_eq_zero_lem_168, map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  refine MatrixLinearSumsNs.sum_prod_mem_of_mvpoly_poly_lem _ fun a ha => MatrixLinearSumsNs.sum_prod_mem_of_mvpoly_poly_lem _ fun d hd => MatrixLinearSumsNs.sum_prod_mem_of_mvpoly_poly_lem _ fun b _ => ?_
  have h0 := H.matrix_linear_le_of_det_zmod_lem hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 b
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hn' : (24 * (n : ℤ)).toNat = n * 24 := by omega
  rw [hn, hn', zpow_natCast, ← pow_mul]
  split_ifs with h
  · obtain ⟨rfl, hpa, rfl⟩ := h
    have h1 : J ^ (24 * (n : ℤ)) = J ^ (n * 24) := by
      rw [← zpow_natCast]
      congr 1
      push_cast
      ring
    rw [one_mul, h1, ← div_pow, AddChar.map_zero_eq_one, one_mul]
    exact ((hB a hpa).pow _).combinatorics_graph_eq_lem_22
  · have h1 : (matrixZmodPrimeDef p).subtype (zmodPrimeDef_14 p ^ b.val) = ZMod.stdAddChar b := by
      rw [map_pow]
      change ZMod.stdAddChar (1 : ZMod p) ^ b.val = _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [map_one, mul_one, zpow_zero, div_one, ← h1]
    exact ((MatrixLinearSumsNs.matrix_linear_eq_lem_10278.pow d).core_arithmetic_prop_lem_12 ((MatrixLinearSumsNs.const _).mul (MatrixLinearSumsNs.matrix_linear_eq_lem_3288.pow a))).pow _

omit [Fact p.Prime] in
private lemma matrix_linear_eq_lem_4408 {T : ℂ} (hT : T ≠ 0) {A : ℕ} {α e o : ℤ}
    (h : 24 * α - o - p * e ≤ A) :
    T ^ (A - (24 * α - o - p * e)).toNat * T ^ (-o) =
      T ^ A * (T ^ (-α)) ^ 24 * (T ^ p) ^ e := by
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  congr 1
  push_cast
  ring

private lemma matrix_linear_eq_zero_lem_602 {A : ℕ} (hA : ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A) (τ₁ τ₂ : ℍ) :
    (qParam p τ₁ * qParam p τ₂) ^ A * discrDef_4 c ψ m₀ N₀ τ₁ τ₂ =
      prodZmodDef c ψ m₀ τ₁ τ₂ ^ 24 /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (discrMatrixDef τ₁ - discrMatrixDef τ₂)) ^ sumDef_356 c ψ m₀ *
        ((p : ℂ) ^ (12 * IsAbelianHeightsLePred24 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
          qParam p τ₁ ^ (A - combinatoricsGraphDef_288 0 c ψ m₀ N₀).toNat *
          qParam p τ₂ ^ (A - combinatoricsGraphDef_288 1 c ψ m₀ N₀).toNat) *
        Complex.exp (24 * sumZmodDef_16 c ψ τ₁ τ₂) *
        (qParam p τ₁ ^ (-sumZmodDef_12 (IsAbelianHeightsLePred24 0 c ψ + ext 0 ψ N₀)) * prodZmodZmodDef (IsAbelianHeightsLePred24 0 c ψ + ext 0 ψ N₀) τ₁ *
          (qParam p τ₂ ^ (-sumZmodDef_12 (IsAbelianHeightsLePred24 1 c ψ + ext 1 ψ N₀)) * prodZmodZmodDef (IsAbelianHeightsLePred24 1 c ψ + ext 1 ψ N₀) τ₂)) := by
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have k₁ := eq_div_of_mul_eq (zpow_ne_zero (sumDef_356 c ψ m₀) (pow_ne_zero p hT₁))
    (matrix_linear_eq_lem_4408 hT₁ (hA 0)).symm
  have k₂ := eq_div_of_mul_eq (zpow_ne_zero (sumDef_356 c ψ m₀) (pow_ne_zero p hT₂))
    (matrix_linear_eq_lem_4408 hT₂ (hA 1)).symm
  have matrix_linear_eq_lem_5150 : Complex.exp (24 * sumZmodDef_16 c ψ τ₁ τ₂) = Complex.exp (sumZmodDef_16 c ψ τ₁ τ₂) ^ 24 := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat]
  rw [discrDef_4, combinatoricsGraphDef_172, matrix_linear_eq_lem_5150, combinatoricsGraphDef_288, combinatoricsGraphDef_288, mul_pow (qParam p (τ₁ : ℂ)) _ p, mul_zpow,
    mul_zpow, matrixLinearDef_374, matrixLinearDef_374]
  simp only [mul_div_assoc, mul_pow]
  generalize (qParam p (τ₁ : ℂ) ^ p) ^ sumDef_356 c ψ m₀ = a₁ at *
  generalize (qParam p (τ₂ : ℂ) ^ p) ^ sumDef_356 c ψ m₀ = a₂ at *
  generalize (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀ = a₃
  generalize prodZmodZmodDef (IsAbelianHeightsLePred24 0 c ψ + ext 0 ψ N₀) τ₁ = b₁
  generalize prodZmodZmodDef (IsAbelianHeightsLePred24 1 c ψ + ext 1 ψ N₀) τ₂ = b₂
  linear_combination ((p : ℂ) ^ (12 * IsAbelianHeightsLePred24 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
    prodZmodDef c ψ m₀ τ₁ τ₂ ^ 24 * Complex.exp (sumZmodDef_16 c ψ τ₁ τ₂) ^ 24 * b₁ * b₂ / a₃) *
    congr($k₁ * $k₂)

theorem CoreArithmeticNs3226.det_eq_of_zmod_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (_ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A) :
    ∃ G : CoreArithmeticNs30 p → MvPowerSeries (Fin 2) (matrixZmodPrimeDef p),
      (∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → CoreArithmeticNs978 A (discrDef_4 c ψ m₀ N₀) (combinatoricsGraphDef_574 c ψ m₀ * G ψ)) ∧
      ∀ (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) (s : ZMod p), s ≠ 0 →
        σ (zmodPrimeDef_14 p) = zmodPrimeDef_14 p ^ s.val → ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t →
          MvPowerSeries.map σ.toRingHom (G ψ) = G (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  obtain ⟨P, hP, h_step_hyp_23300⟩ := H.det_has_sum_coeff_exists_lem
  obtain ⟨V, hV, h_step_hyp_39046⟩ := has_sum_coeff_zmod_ne_zero_lem (p := p)
  obtain ⟨B, Y, hB⟩ := matrix_linear_ne_of_prime_lem_2 p
  refine ⟨fun ψ => MvPowerSeries.map (Int.castRingHom _) (matrixLinearDef_1022 B c ψ m₀) *
      MvPowerSeries.map (Int.castRingHom _)
        (MvPowerSeries.C ((p : ℤ) ^ (12 * IsAbelianHeightsLePred24 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none)) *
          MvPowerSeries.X 0 ^ (A - combinatoricsGraphDef_288 0 c ψ m₀ N₀).toNat *
          MvPowerSeries.X 1 ^ (A - combinatoricsGraphDef_288 1 c ψ m₀ N₀).toNat) * P ψ *
      (matrixLinearDef_1182 (Finsupp.single 0) (fun n => PowerSeries.coeff n (V (IsAbelianHeightsLePred24 0 c ψ + ext 0 ψ N₀))) *
        matrixLinearDef_1182 (Finsupp.single 1) (fun n => PowerSeries.coeff n (V (IsAbelianHeightsLePred24 1 c ψ + ext 1 ψ N₀)))),
    fun ψ hψ => ?_, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨-, Y', hY'⟩ := hP ψ hψ
    refine ⟨max Y Y', fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    rw [max_lt_iff] at h₁ h₂
    have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hj' : discrMatrixDef τ₁ - discrMatrixDef τ₂ ≠ 0 := sub_ne_zero.mpr hj
    have e₁ := H.matrix_linear_prop_of_det_lem_4 hψ (mul_ne_zero (pow_ne_zero p (mul_ne_zero hT₁ hT₂)) hj')
      (hB τ₁ τ₂ h₁.1 h₂.1 hj)
    have e₂ := (((MatrixLinearSumsNs.const (x := qParam p τ₁) (y := qParam p τ₂)
      ((p : ℤ) ^ (12 * IsAbelianHeightsLePred24 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none))).mul
      (MatrixLinearSumsNs.matrix_linear_eq_lem_3288.pow (A - combinatoricsGraphDef_288 0 c ψ m₀ N₀).toNat)).mul
      (MatrixLinearSumsNs.matrix_linear_eq_lem_10278.pow (A - combinatoricsGraphDef_288 1 c ψ m₀ N₀).toNat)).combinatorics_graph_eq_lem_22
      (φ := (matrixZmodPrimeDef p).subtype)
    have e₃ : MatrixLinearSumsNs (matrixZmodPrimeDef p).subtype _ _ (P ψ) _ := hY' τ₁ τ₂ h₁.2 h₂.2
    have e₄ := MatrixLinearSumsNs.norm_iff_lem (φ := (matrixZmodPrimeDef p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (0 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (IsAbelianHeightsLePred24 0 c ψ + ext 0 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₁)
    have e₅ := MatrixLinearSumsNs.norm_iff_lem (φ := (matrixZmodPrimeDef p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (1 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (IsAbelianHeightsLePred24 1 c ψ + ext 1 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₂)
    have e := ((e₁.mul e₂).mul e₃).mul (e₄.mul e₅)
    simp only [mul_assoc (combinatoricsGraphDef_574 c ψ m₀)] at e
    rw [matrix_linear_eq_zero_lem_602 (hA ψ hψ)]
    rw [map_pow (Int.castRingHom ℂ), map_natCast] at e
    exact e
  · have hint : ∀ S : MvPowerSeries (Fin 2) ℤ, MvPowerSeries.map σ.toRingHom
        (MvPowerSeries.map (Int.castRingHom (matrixZmodPrimeDef p)) S) =
        MvPowerSeries.map (Int.castRingHom (matrixZmodPrimeDef p)) S := fun S => by
      ext e
      simp
    have hVc : ∀ k, (fun n => σ.toRingHom (PowerSeries.coeff n (V (IsAbelianHeightsLePred24 k c ψ + ext k ψ N₀)))) =
        fun n => PowerSeries.coeff n (V (IsAbelianHeightsLePred24 k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) +
          ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)) := fun k => by
      funext n
      rw [← h_step_hyp_39046 σ s hs hσ _ _ (H.matrix_linear_eq_of_zmod_lem_2 hψ hs k), PowerSeries.coeff_map]
    rw [map_mul, map_mul, map_mul, hint, hint, h_step_hyp_23300 σ s hs hσ ψ hψ,
      map_mul (MvPowerSeries.map σ.toRingHom),
      matrix_linear_eq_of_inj_lem_46 (Finsupp.single_injective _), matrix_linear_eq_of_inj_lem_46 (Finsupp.single_injective _),
      hVc, hVc]
    simp only [H.matrix_linear_eq_of_det_zmod_lem_4 hψ hs, H.matrix_linear_eq_of_det_zmod_lem_2 hψ hs, show IsAbelianHeightsLePred24 0 c _ none = _ from H.matrix_linear_eq_of_zmod_lem_192 hψ hs 0 none,
      fun k => show ext k _ N₀ none = _ from matrix_linear_eq_of_zmod_lem_144 (ψ := ψ) hs k none]

end AbelianHeightsNs304.E
