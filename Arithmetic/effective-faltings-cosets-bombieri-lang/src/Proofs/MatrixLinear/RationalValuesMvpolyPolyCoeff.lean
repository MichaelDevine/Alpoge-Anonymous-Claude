module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.RationalValues

open Polynomial

namespace MatrixLinearNs1750

variable {K : Type} [Field K]

theorem mvpoly_poly_coeff_le_lem_138 (x : K) (q : K[X]) :
    aeval (PowerSeries.C x + PowerSeries.X) q = ((q.comp (X + C x) : K[X]) : PowerSeries K) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial k a => simp [add_comm]

theorem coeff_eq_lem_474 (x : K) (q : K[X]) :
    PowerSeries.coeff 0 (aeval (PowerSeries.C x + PowerSeries.X) q) = q.eval x := by
  rw [mvpoly_poly_coeff_le_lem_138, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem matrix_linear_dvd_lem_80 {x : K} {q : K[X]} {m : ℕ}
    (h : PowerSeries.X ^ m ∣ aeval (PowerSeries.C x + PowerSeries.X) q) : (X - C x) ^ m ∣ q := by
  rw [mvpoly_poly_coeff_le_lem_138, PowerSeries.X_pow_dvd_iff] at h
  obtain ⟨s, hs⟩ : X ^ m ∣ q.comp (X + C x) :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => by simpa [Polynomial.coeff_coe] using h d hd
  refine ⟨s.comp (X - C x), ?_⟩
  have hq : q = (q.comp (X + C x)).comp (X - C x) := by simp [comp_assoc]
  rw [hq, hs, mul_comp, X_pow_comp]

theorem matrix_linear_dvd_lem_6 (η : PowerSeries K) (m : ℕ) :
    PowerSeries.X ^ m ∣ η - (PowerSeries.trunc m η : PowerSeries K) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hd]

theorem matrix_linear_exists_lem_800 (p : K[X][X]) (g : K[X]) : ∃ A, p = C (p.eval g) + (X - C g) * A := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := g)
  exact ⟨A, by rw [← hA]; ring⟩

theorem matrix_linear_eq_lem_592 {Q : Type*} [CommRing Q] [Algebra K Q] (π : K[X][X] →ₐ[K] Q)
    (w : Q) (x' y' : K) (hx : π (C X) * w = algebraMap K Q x' * w)
    (hy : π X * w = algebraMap K Q y' * w) (p : K[X][X]) :
    π p * w = algebraMap K Q (p.evalEval x' y') * w := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C y')
  obtain ⟨B, hB⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C y')) (a := x')
  have hp : p = (X - C (C y')) * A + C ((X - C x') * B) + C (C (p.evalEval x' y')) := by
    rw [← hA, ← hB]
    simp only [evalEval, map_sub]
    ring
  have hcc : ∀ c : K, π (C (C c)) = algebraMap K Q c := fun c => π.commutes c
  conv_lhs => rw [hp]
  simp only [map_add, map_mul, map_sub, hcc]
  linear_combination π A * hy + π (C B) * hx

end MatrixLinearNs1750

open MatrixLinearNs1750 in
theorem matrix_linear_eq_lem_10254 : MatrixLinearNs1750 := by
  intro K _ F Φ x η n hF h_step_hyp_46402 hΦ hdim
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  set y₀ := PowerSeries.constantCoeff η with hy₀
  set ψ : K[X][X] →ₐ[K] PowerSeries K := aevalAeval (PowerSeries.C x + PowerSeries.X) η
  set I : Ideal K[X][X] := Ideal.span {F, Φ} with hI
  set π : K[X][X] →ₐ[K] K[X][X] ⧸ I := Ideal.Quotient.mkₐ K I
  have h_step_hyp_14316 : ∀ q : K[X], ψ (C q) = aeval (PowerSeries.C x + PowerSeries.X) q :=
    fun q => aevalAeval_C _ _ q
  have h_step_hyp_36232 : ψ X = η := aevalAeval_Y _ _
  have h_integrable_hyp_66 : ψ (C (X - C x)) = PowerSeries.X := by
    rw [h_step_hyp_14316, mvpoly_poly_coeff_le_lem_138]
    simp
  have h_step_hyp_56906 : PowerSeries.X ^ n ∣ ψ Φ := by
    have h := PowerSeries.X_pow_order_dvd (φ := ψ Φ)
    rwa [hΦ, ENat.toNat_natCast] at h
  let T : K[X][X] →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => (PowerSeries.coeff (R := K) (i : ℕ)) ∘ₗ ψ.toLinearMap
  have hT : ∀ p, T p = 0 ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [PowerSeries.X_pow_dvd_iff, funext_iff]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h i => h i i.2⟩
  have h_subset_hyp_46 : I.restrictScalars K ≤ LinearMap.ker T := by
    intro p hp
    rw [Submodule.restrictScalars_mem, hI, Ideal.mem_span_pair] at hp
    obtain ⟨a, b, rfl⟩ := hp
    rw [LinearMap.mem_ker, hT, map_add, map_mul, map_mul, hF, mul_zero, zero_add]
    exact dvd_mul_of_dvd_right h_step_hyp_56906 _
  let IdealIdealStruct : (K[X][X] ⧸ I) →ₗ[K] (Fin n → K) :=
    ((I.restrictScalars K).liftQ T h_subset_hyp_46).comp
      (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
  have hmem : ∀ p, π p ∈ LinearMap.ker IdealIdealStruct ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [LinearMap.mem_ker, ← hT]
    rfl
  have hsurj : Function.Surjective IdealIdealStruct := by
    intro v
    refine ⟨π (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ)), funext fun j => ?_⟩
    change PowerSeries.coeff (j : ℕ) (ψ (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ))) = v j
    simp only [map_sum, map_smul, map_pow, h_integrable_hyp_66, smul_eq_mul, PowerSeries.coeff_X_pow]
    simp [Fin.val_inj]
  have det_exists_lem_30 : Module.finrank K (LinearMap.ker IdealIdealStruct) = 1 := by
    have : FiniteDimensional K (K[X][X] ⧸ I) := Module.finite_of_finrank_pos (by omega)
    have h := LinearMap.finrank_range_add_finrank_ker IdealIdealStruct
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hdim] at h
    omega
  obtain ⟨⟨w, hw⟩, hw0, h_mem_hyp_2074⟩ := finrank_eq_one_iff'.mp det_exists_lem_30
  have h_weighted_homog_hyp_8 : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have h_step_hyp_45128 : ∀ q ∈ LinearMap.ker IdealIdealStruct, ∃ c : K, q = algebraMap K _ c * w := fun q hq => by
    obtain ⟨c, hc⟩ := h_mem_hyp_2074 ⟨q, hq⟩
    exact ⟨c, by rw [← Algebra.smul_def]; exact (congrArg Subtype.val hc).symm⟩
  have h_ideal_norm_ideal_le_hyp_10 : ∀ a, a * w ∈ LinearMap.ker IdealIdealStruct := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I w
    rw [← map_mul, hmem, map_mul]
    exact dvd_mul_of_dvd_right ((hmem b).mp hw) _
  have h_step_hyp_41612 : ∀ c : K, algebraMap K _ c * w = 0 → c = 0 := fun c h => by
    rw [← Algebra.smul_def, smul_eq_zero] at h
    exact h.resolve_right h_weighted_homog_hyp_8
  obtain ⟨x', hx'⟩ := h_step_hyp_45128 _ (h_ideal_norm_ideal_le_hyp_10 (π (C X)))
  obtain ⟨y', hy'⟩ := h_step_hyp_45128 _ (h_ideal_norm_ideal_le_hyp_10 (π X))
  have hact := matrix_linear_eq_lem_592 π w x' y' hx' hy'
  have h_mem_hyp_1174 : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h_step_hyp_8580 : π Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h_ne_zero_hyp_1302 : F.evalEval x' y' = 0 := h_step_hyp_41612 _ (by rw [← hact, h_mem_hyp_1174, zero_mul])
  obtain ⟨hxx, h_step_hyp_19990⟩ := Prod.mk.inj (coeff_ne_zero_of_val_lem x' y' h_ne_zero_hyp_1302)
  subst x' y'
  have huw : π (C (X - C x)) * w = 0 := by
    rw [hact, evalEval_C]
    simp
  obtain ⟨d, hd⟩ := h_step_hyp_45128 _ ((hmem (C (X - C x) ^ n)).mpr (by rw [map_pow, h_integrable_hyp_66]))
  have h_step_hyp_44886 : π (C (X - C x) ^ (n + 1)) = 0 := by
    rw [pow_succ, map_mul, hd, mul_assoc, mul_comm w, huw, mul_zero]
  have h_step_hyp_14332 : ∀ (q : K[X]) (m : ℕ), PowerSeries.X ^ m ∣ ψ (C q) →
      ∃ s, π (C q) = π (C (X - C x) ^ m) * π (C s) := fun q m h => by
    obtain ⟨s, rfl⟩ := matrix_linear_dvd_lem_80 (by rwa [← h_step_hyp_14316])
    exact ⟨s, by rw [C_mul, map_mul, C_pow]⟩
  set G : K[X] := (PowerSeries.trunc (n + 1) η).comp (X - C x) with hG
  have h_step_hyp_52948 : PowerSeries.X ^ (n + 1) ∣ ψ (X - C G) := by
    have h_step_hyp_43956 : ψ (C G) = (PowerSeries.trunc (n + 1) η : PowerSeries K) := by
      rw [h_step_hyp_14316, mvpoly_poly_coeff_le_lem_138, hG, comp_assoc]
      simp
    rw [map_sub, h_step_hyp_43956, h_step_hyp_36232]
    exact matrix_linear_dvd_lem_6 η (n + 1)
  have h_dvd_hyp_184 : PowerSeries.X ^ n ∣ ψ (X - C G) := (pow_dvd_pow _ n.le_succ).trans h_step_hyp_52948
  have h_ne_zero_hyp_1812 : G.eval x = y₀ := by
    rw [hG, eval_comp, eval_sub, eval_X, eval_C, sub_self, ← coeff_zero_eq_eval_zero]
    simp [PowerSeries.coeff_trunc, hy₀]
  obtain ⟨c, hc⟩ := h_step_hyp_45128 _ ((hmem (X - C G)).mpr h_dvd_hyp_184)
  obtain ⟨A, hA⟩ := matrix_linear_exists_lem_800 F G
  have hAx : A.evalEval x y₀ ≠ 0 := by
    rw [hA] at h_step_hyp_46402
    simpa [derivative_mul, evalEval_C, h_ne_zero_hyp_1812] using h_step_hyp_46402
  have core_arithmetic_eq_zero_lem_46 : π (C (F.eval G)) = 0 := by
    have h : ψ (C (F.eval G)) = ψ F - ψ (X - C G) * ψ A := by
      conv_rhs => rw [hA]
      rw [map_add, map_mul]
      ring
    obtain ⟨s, hs⟩ := h_step_hyp_14332 _ (n + 1) (by
      rw [h, hF, zero_sub]
      exact (dvd_mul_of_dvd_left h_step_hyp_52948 _).neg_right)
    rw [hs, h_step_hyp_44886, zero_mul]
  have hc0 : c = 0 := by
    have h := congrArg π hA
    rw [h_mem_hyp_1174, map_add, core_arithmetic_eq_zero_lem_46, zero_add, map_mul, hc, mul_assoc, mul_comm w, hact, ← mul_assoc,
      ← map_mul] at h
    exact (mul_eq_zero.mp (h_step_hyp_41612 _ h.symm)).resolve_right hAx
  rw [hc0, map_zero, zero_mul] at hc
  obtain ⟨B, hB⟩ := matrix_linear_exists_lem_800 Φ G
  have hφ : ψ (C (Φ.eval G)) = ψ Φ - ψ (X - C G) * ψ B := by
    conv_rhs => rw [hB]
    rw [map_add, map_mul]
    ring
  obtain ⟨r, hr⟩ : (X - C x) ^ n ∣ Φ.eval G := matrix_linear_dvd_lem_80 (by
    rw [← h_step_hyp_14316, hφ]
    exact dvd_sub h_step_hyp_56906 (dvd_mul_of_dvd_left h_dvd_hyp_184 _))
  have hrx : r.eval x ≠ 0 := by
    have h_step_hyp_11710 : ψ Φ ≠ 0 := fun h => by
      rw [h, PowerSeries.order_zero] at hΦ
      exact ENat.top_ne_natCast n hΦ
    have h1 := PowerSeries.coeff_order h_step_hyp_11710
    rw [hΦ, ENat.toNat_natCast] at h1
    have h2 : PowerSeries.coeff n (ψ (X - C G) * ψ B) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left h_step_hyp_52948 _) n n.lt_succ_self
    have h3 := congrArg (PowerSeries.coeff n) hφ
    rw [map_sub, h2, sub_zero, hr, C_mul, map_mul, C_pow, map_pow, h_integrable_hyp_66,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, h_step_hyp_14316,
      coeff_eq_lem_474] at h3
    rw [h3]
    exact h1
  have core_arithmetic_exists_lem_828 : d = 0 := by
    have h := congrArg π hB
    rw [h_step_hyp_8580, map_add, map_mul, hc, zero_mul, add_zero, hr, C_mul, map_mul, C_pow, hd, mul_assoc,
      mul_comm w, hact, evalEval_C, ← mul_assoc, ← map_mul] at h
    exact (mul_eq_zero.mp (h_step_hyp_41612 _ h.symm)).resolve_right hrx
  rw [core_arithmetic_exists_lem_828, map_zero, zero_mul] at hd
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective K I w
  obtain ⟨A', hA'⟩ := matrix_linear_exists_lem_800 p G
  have hpn : PowerSeries.X ^ n ∣ ψ p := (hmem p).mp (by rw [hp]; exact hw)
  have hq : ψ (C (p.eval G)) = ψ p - ψ (X - C G) * ψ A' := by
    conv_rhs => rw [hA']
    rw [map_add, map_mul]
    ring
  obtain ⟨s, hs⟩ := h_step_hyp_14332 _ n (by rw [hq]; exact dvd_sub hpn (dvd_mul_of_dvd_left h_dvd_hyp_184 _))
  apply h_weighted_homog_hyp_8
  rw [← hp, hA', map_add, map_mul, hc, zero_mul, add_zero, hs, hd, zero_mul]

end Arithmetic2.Deduction.RationalValues
