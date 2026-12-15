module
public import Proofs.CoreArithmetic.CoreArithmeticNs3744ConvexMeasureEq
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart3

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.CoreArithmeticNs3744
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def MatrixLinearNs62 : Subgroup (matrixZmodDef_32 p ≃ₗ[ZMod p] matrixZmodDef_32 p) where
  carrier := {κ | ∀ X, (κ X).det = X.det}
  mul_mem' := fun {a b} ha hb X => (ha (b X)).trans (hb X)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha X => by
    have := ha (a.symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

instance : Fintype (MatrixLinearNs62 p) :=
  haveI : Finite (matrixZmodDef_32 p ≃ₗ[ZMod p] matrixZmodDef_32 p) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _

def IsSubmoduleAbsExistsPred2 (κ : MatrixLinearNs62 p) (U : Sub p) : Sub p := U.map (κ.1 : matrixZmodDef_32 p →ₗ[ZMod p] matrixZmodDef_32 p)

theorem det_eq_lem_250 (κ : MatrixLinearNs62 p) (X : matrixZmodDef_32 p) : (κ.1 X).det = X.det := κ.2 X

theorem combinatorics_graph_iff_lem_320 (κ : MatrixLinearNs62 p) (X Y : matrixZmodDef_32 p) : matrixZmodMatrixDef_16 (κ.1 X) (κ.1 Y) = matrixZmodMatrixDef_16 X Y := by
  rw [convex_measure_eq_of_prime_lem_54, convex_measure_eq_of_prime_lem_54, ← map_add, det_eq_lem_250, det_eq_lem_250, det_eq_lem_250]

theorem artin_galois_iff_lem_76 (κ : MatrixLinearNs62 p) (U : Sub p) (X : matrixZmodDef_32 p) : κ.1 X ∈ IsSubmoduleAbsExistsPred2 κ U ↔ X ∈ U := by
  simp [IsSubmoduleAbsExistsPred2]

theorem combinatorics_graph_iff_lem_16 (κ : MatrixLinearNs62 p) (U : Sub p) (X : matrixZmodDef_32 p) : ConvexMeasureNs724 (IsSubmoduleAbsExistsPred2 κ U) (κ.1 X) ↔ ConvexMeasureNs724 U X := by
  refine ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · rw [← combinatorics_graph_iff_lem_320 κ]
    exact h _ ((artin_galois_iff_lem_76 κ U Y).2 hY)
  · obtain ⟨Z, rfl⟩ := κ.1.surjective Y
    rw [combinatorics_graph_iff_lem_320]
    exact h _ ((artin_galois_iff_lem_76 κ U Z).1 hY)

theorem finrank_zmod_eq_lem_2 (κ : MatrixLinearNs62 p) (U : Sub p) : finrank (ZMod p) (IsSubmoduleAbsExistsPred2 κ U) = finrank (ZMod p) U :=
  LinearEquiv.finrank_map_eq _ _

theorem convex_measure_le_lem_2714 (κ σ : MatrixLinearNs62 p) (U : Sub p) : IsSubmoduleAbsExistsPred2 (κ * σ) U = IsSubmoduleAbsExistsPred2 κ (IsSubmoduleAbsExistsPred2 σ U) := by
  ext X
  obtain ⟨Z, rfl⟩ := (κ * σ).1.surjective X
  rw [artin_galois_iff_lem_76]
  change _ ↔ κ.1 (σ.1 Z) ∈ _
  rw [artin_galois_iff_lem_76, artin_galois_iff_lem_76]

theorem combinatorics_graph_prop_of_sum_lem_78 {R : Type*} [AddCommMonoid R] (σ : MatrixLinearNs62 p) (f : Sub p → matrixZmodDef_32 p → R) (U : Sub p) (X : matrixZmodDef_32 p) :
    ∑ κ : MatrixLinearNs62 p, f (IsSubmoduleAbsExistsPred2 κ (IsSubmoduleAbsExistsPred2 σ U)) (κ.1 (σ.1 X)) = ∑ κ : MatrixLinearNs62 p, f (IsSubmoduleAbsExistsPred2 κ U) (κ.1 X) := by
  rw [← Equiv.sum_comp (Equiv.mulRight σ) fun κ : MatrixLinearNs62 p => f (IsSubmoduleAbsExistsPred2 κ U) (κ.1 X)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← convex_measure_le_lem_2714]
  rfl

theorem schemes_curves_eq_lem_1428 (f : matrixZmodDef_32 p →ₗ[ZMod p] matrixZmodDef_32 p) (hinj : Function.Injective f)
    (hf : ∀ X, (f X).det = X.det) : ∃ σ : MatrixLinearNs62 p, (∀ X, σ.1 X = f X) ∧ ∀ U, IsSubmoduleAbsExistsPred2 σ U = U.map f :=
  ⟨⟨LinearEquiv.ofInjectiveEndo f hinj, hf⟩, fun _ => rfl, fun _ => rfl⟩

theorem combinatorics_graph_eq_of_det_lem_4 {g h : matrixZmodDef_32 p} (hgh : g.det * h.det = 1) :
    ∃ σ : MatrixLinearNs62 p, (∀ X, σ.1 X = g * X * h) ∧ ∀ U, IsSubmoduleAbsExistsPred2 σ U = matrix_linear_eq_lem_120 g h U := by
  have hg : IsUnit g := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ hgh)
  have hh : IsUnit h := (isUnit_iff_isUnit_det h).2 (IsUnit.of_mul_eq_one_right _ hgh)
  refine schemes_curves_eq_lem_1428 (LinearMap.mulLeftRight (ZMod p) (g, h))
    (fun X Y e => hg.mul_left_cancel (hh.mul_right_cancel e)) fun X => ?_
  rw [LinearMap.mulLeftRight_apply, det_mul, det_mul]
  linear_combination X.det * hgh

theorem combinatorics_graph_eq_lem_2482 : ∃ σ : MatrixLinearNs62 p, ∀ X, σ.1 X = X.adjugate := by
  have hinv : Function.Involutive fun X : matrixZmodDef_32 p => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  obtain ⟨σ, h, -⟩ := schemes_curves_eq_lem_1428 (p := p) ⟨⟨fun X => X.adjugate, fun X Y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]⟩, fun k X => by simp [adjugate_smul]⟩
    hinv.injective fun X => by simp [det_adjugate]
  exact ⟨σ, h⟩

theorem has_sum_iff_lem_2 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

theorem combinatorics_graph_prop_of_matrix_zmod_lem_2 {F : matrixZmodDef_32 p → ℍ → ℂ} {A M : ℕ} {c : ℤ → matrixZmodDef_32 p → ℂ} (h : CoreArithmeticNs320 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : CoreArithmeticNs320 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, polynomial_rings_le_of_mvpoly_poly_lem_152, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (has_sum_iff_lem_2 (a := fun m => c m X) hq M polynomial_rings_le_of_mvpoly_poly_lem_152).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (has_sum_iff_lem_2 (a := fun m => c m X) hq A fun m => hM m X).1 h1

theorem CoreArithmeticStruct82 {i M : ℕ} {a b : ℕ → ℚ} (h0 : ∀ m, M < m → a m = 0 ∧ b m = 0)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det →
        P (m, X) = (if X ∈ U then a m else 0) + if ConvexMeasureNs724 U X then b m else 0) :
    ∃ (d : ℕ) (F : Sub p → matrixZmodDef_32 p → ℍ → ℂ) (z : Sub p → ℤ → matrixZmodDef_32 p → ℤ), 0 < d ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → CoreArithmeticNs320 (F U) M (fun m X => z U m X / d) ∧
        (∀ X τ, F U X (ModularGroup.S • τ) = matrixZmodDef_8 (fun Y => F U Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if ConvexMeasureNs724 U X then (b m : ℝ) else 0) := by
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Sub p) := Fintype.ofFinite _
  have h' : ∀ U : Sub p, ∃ (d : ℕ) (F : matrixZmodDef_32 p → ℍ → ℂ) (z : ℤ → matrixZmodDef_32 p → ℤ), 0 < d ∧
      (finrank (ZMod p) U = i → CoreArithmeticNs320 F M (fun m X => z m X / d) ∧
        (∀ X τ, F X (ModularGroup.S • τ) = matrixZmodDef_8 (fun Y => F Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if ConvexMeasureNs724 U X then (b m : ℝ) else 0)) := fun U => by
    by_cases hU : finrank (ZMod p) U = i
    swap
    · exact ⟨1, 0, 0, one_pos, fun h => absurd h hU⟩
    obtain ⟨F, P, ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩, ⟨A', c', hc', h_step_hyp_54798⟩, hP⟩ := h U hU
    obtain rfl := hc.coeff_eq_of_mvpoly_poly_lem_10 hc'
    choose z hz using hq
    obtain rfl : c = fun m X => (z m X : ℂ) / d := by funext m X; exact hz m X
    refine ⟨d, F, z, hd, fun _ => ⟨combinatorics_graph_prop_of_matrix_zmod_lem_2 hc fun m X hm => ?_, hS, fun m X hX => ?_⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      by_cases hX : (n : ZMod p) = X.det
      · have := h_step_hyp_54798 n X
        rw [hP n X hX, (h0 n (by omega)).1, (h0 n (by omega)).2] at this
        simpa using this
      · exact (hc X).2.2 _ (by simpa using hX)
    · have h1 := h_step_hyp_54798 m X
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [hP m X hX, div_eq_iff hd', mul_comm] at h1
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast, h1]
      split_ifs <;> simp
  choose d F z hd hF using h'
  refine ⟨∏ U, d U, F, fun U m X => (∏ V ∈ Finset.univ.erase U, d V : ℕ) * z U m X,
    Finset.prod_pos fun U _ => hd U, fun U hU => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF U hU
  have hpos : 0 < ∏ V ∈ Finset.univ.erase U, d V := Finset.prod_pos fun V _ => hd V
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ U)]
  beta_reduce
  generalize ∏ V ∈ Finset.univ.erase U, d V = e at hpos ⊢
  refine ⟨?_, h2, fun m X hX => ?_⟩
  · convert h1 using 3 with m X
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hpos.ne')
  · push_cast
    rw [h3 m X hX, mul_assoc]

theorem combinatorics_graph_prop_of_finrank_zmod_lem {i y M d : ℕ} {a b : ℕ → ℚ} (ha : a 0 = 1) (hb : b 0 = y / p ^ (4 - i))
    (hab : ∀ m, 0 < m → m ≤ M → (coreArithmeticDef_1110 y m / 2 ≤ a m ∧ a m ≤ 2 * coreArithmeticDef_1110 y m) ∧
      IsFinrankHasSumSumExistsPred p i y m / 2 ≤ b m ∧ b m ≤ 2 * IsFinrankHasSumSumExistsPred p i y m)
    {F : Sub p → matrixZmodDef_32 p → ℍ → ℂ} {z : Sub p → ℤ → matrixZmodDef_32 p → ℤ} (hd : 0 < d)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → CoreArithmeticNs320 (F U) M (fun m X => z U m X / d) ∧
      (∀ X τ, F U X (ModularGroup.S • τ) = matrixZmodDef_8 (fun Y => F U Y τ) X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
        d * ((if X ∈ U then (a m : ℝ) else 0) + if ConvexMeasureNs724 U X then (b m : ℝ) else 0))
    {U : Sub p} (hU : finrank (ZMod p) U = i) :
    DetSumStruct i y (2 * p * d * Fintype.card (MatrixLinearNs62 p)) M
      (fun U m X => (2 * p : ℤ) * ∑ κ : MatrixLinearNs62 p, z (IsSubmoduleAbsExistsPred2 κ U) m (κ.1 X))
      (fun U X τ => 2 * p * d * ∑ κ : MatrixLinearNs62 p, F (IsSubmoduleAbsExistsPred2 κ U) (κ.1 X) τ) U := by
  have hκ := fun κ : MatrixLinearNs62 p => h (IsSubmoduleAbsExistsPred2 κ U) ((finrank_zmod_eq_lem_2 κ U).trans hU)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h_step_hyp_21172 : ∀ n : ℤ, (n : ℂ) / d = 0 → n = 0 := fun n hn => by simpa [hd.ne'] using hn
  have zmodDef_48 : ∀ (m : ℕ) X, (m : ZMod p) = X.det →
      (((2 * p : ℤ) * ∑ κ : MatrixLinearNs62 p, z (IsSubmoduleAbsExistsPred2 κ U) (-(m : ℤ)) (κ.1 X) : ℤ) : ℝ) =
        (2 * p * d * Fintype.card (MatrixLinearNs62 p) : ℕ) *
          ((if X ∈ U then (a m : ℝ) else 0) + if ConvexMeasureNs724 U X then (b m : ℝ) else 0) := fun m X hX => by
    push_cast
    rw [Finset.sum_congr rfl fun κ _ => (hκ κ).2.2 m (κ.1 X) (by rwa [det_eq_lem_250])]
    simp only [artin_galois_iff_lem_76, combinatorics_graph_iff_lem_16, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX h_step_hyp_61424 => ?_, fun m X hm hmM hX => ?_,
    fun g h hgh m X => ?_, fun U' hU' m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.2 τ).mul_left (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [← Finset.sum_mul, ← Finset.sum_div]
      field_simp
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ : MatrixLinearNs62 p, F (IsSubmoduleAbsExistsPred2 κ U) (κ.1 X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * F (IsSubmoduleAbsExistsPred2 κ U) (κ.1 Y) τ) := fun κ => by
      rw [(hκ κ).2.1, matrixZmodDef_8, ← Equiv.sum_comp κ.1.toEquiv, Finset.mul_sum]
      simp only [LinearEquiv.coe_toEquiv, combinatorics_graph_iff_lem_320]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · rw [Finset.sum_eq_zero fun κ _ => h_step_hyp_21172 _ (((hκ κ).1 (κ.1 X)).2.1 m hm), mul_zero]
  · rw [Finset.sum_eq_zero fun κ _ => h_step_hyp_21172 _ (((hκ κ).1 (κ.1 X)).2.2 m (by rwa [det_eq_lem_250])), mul_zero]
  · have := zmodDef_48 0 X (by simp [hX])
    rw [Nat.cast_zero, neg_zero] at this
    rw [this, ha, hb]
    simp [wt]
  · rw [zmodDef_48 m X hX]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab m hm hmM
    generalize (2 * p * d * Fintype.card (MatrixLinearNs62 p) : ℕ) = N
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have e : wt i y U X m = (if X ∈ U then coreArithmeticDef_1110 y m else 0) + if ConvexMeasureNs724 U X then IsFinrankHasSumSumExistsPred p i y m else 0 := rfl
    rw [e, mul_div_assoc, mul_comm (2 : ℝ), mul_assoc]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ hN <;> split_ifs <;> linarith
  · obtain ⟨σ, h1, h2⟩ := combinatorics_graph_eq_of_det_lem_4 hgh
    rw [← h1, ← h2, combinatorics_graph_prop_of_sum_lem_78 σ fun V Y => z V m Y]
  · obtain ⟨σ, h1⟩ := combinatorics_graph_eq_lem_2482 (p := p)
    obtain rfl : U' = IsSubmoduleAbsExistsPred2 σ U := by
      ext Y
      obtain ⟨Z, rfl⟩ := σ.1.surjective Y
      rw [artin_galois_iff_lem_76, h1, hU']
    rw [← h1, combinatorics_graph_prop_of_sum_lem_78 σ fun V Y => z V m Y]

end
end AbelianHeightsNs304.CoreArithmeticNs3744
