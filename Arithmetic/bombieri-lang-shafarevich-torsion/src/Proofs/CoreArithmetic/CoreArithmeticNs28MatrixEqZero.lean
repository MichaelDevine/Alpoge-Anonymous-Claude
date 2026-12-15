import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs28
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem matrix_eq_zero_lem_264 (R : Type) [Ring R] : IsAbsPropPred2 R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem core_arithmetic_iff_of_matrix_lem_10 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ IsAbsPropPred2 ℝ a * L.j = L'.j * IsAbsPropPred2 ℝ a ∧ ∀ s ∈ Δ, IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s = L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a := Iff.rfl

theorem core_arithmetic_mem_of_matrix_lem {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {L'' : WittSubspaceNs1120 Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [core_arithmetic_iff_of_matrix_lem_10] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [matrix_eq_lem_372, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [matrix_eq_lem_372, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem convex_measure_eq_lem_3114 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := core_arithmetic_iff_of_matrix_lem_10.2 ⟨(core_arithmetic_iff_of_matrix_lem_10.1 ha).1, fun s _ => (core_arithmetic_iff_of_matrix_lem_10.1 ha).2 s (Subgroup.mem_top s)⟩

def matrixDef_710 (L : WittSubspaceNs1120 Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := core_arithmetic_mem_of_matrix_lem (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := core_arithmetic_iff_of_matrix_lem_10.2 ⟨by rw [matrix_eq_zero_lem_264, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [matrix_eq_zero_lem_264, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem matrix_iff_lem_60 {L : WittSubspaceNs1120 Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ matrixDef_710 L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem core_arithmetic_le_lem_6308 {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : ConvexMeasurePermNs X S) (hXY : X ≤ Y) : ConvexMeasurePermNs Y S := by
  unfold ConvexMeasurePermNs at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem core_arithmetic_eq_of_matrix_lem_694 {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨core_arithmetic_le_lem_6308 h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem core_arithmetic_le_lem_1370 {R n : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (hn : n ≤ R) : (n + 1).factorial ≤ CoreArithmeticNs1418.E 1 R :=
  CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR ((CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 (CoreArithmeticNs1418.Le.add (CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := 0) hn) CoreArithmeticNs1418.Le.abelian_heights_le_lem_14)).mono)

theorem ideal_exists_of_prime_lem (h1 : AbelianHeightsNs446) (h2 : IsMatrixLinearEqZeroPred12) (h3 : IsArtinGaloisExistsPred504) (h4 : MatrixStruct104) (h5 : IsMatrixLinearEqPred1560) (core_arithmetic_eq_lem_23628 : CoreArithmeticNs938) : IsContNormAbsExistsPred := by
  intro Γ ι _ _ _ L R X χ Δ hR hn mvpoly_poly_log_height_exists_lem_14 h_step_hyp_31388
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ mvpoly_poly_log_height_exists_lem_14
  have hiso : CoreArithmeticNs2436 L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := h_step_hyp_31388 L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (CoreArithmeticNs1418.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (core_arithmetic_le_lem_1370 hR hn)
  have hS := h4 ι (CoreArithmeticNs1418.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hn)
    hc hc' hw hadj hP
  rw [(core_arithmetic_eq_lem_23628.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (matrixDef_710 L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, matrixDef_710 L₁ Δ, core_arithmetic_eq_of_matrix_lem_694 hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine core_arithmetic_eq_lem_23628.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold tensorPower
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact core_arithmetic_mem_of_matrix_lem (convex_measure_eq_lem_3114 hγ') (core_arithmetic_mem_of_matrix_lem (matrix_iff_lem_60.1 ha) (convex_measure_eq_lem_3114 hγ))
  · have h := core_arithmetic_mem_of_matrix_lem (convex_measure_eq_lem_3114 hγ) (core_arithmetic_mem_of_matrix_lem ha (convex_measure_eq_lem_3114 hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact matrix_iff_lem_60.2 h

end TorsionPoints.P.CoreArithmeticNs28

theorem TorsionPoints.P.nat_deg_exists_lem (h1 : TorsionPoints.AbelianHeightsNs446) (h2 : TorsionPoints.IsMatrixLinearEqZeroPred12) (h3 : TorsionPoints.IsArtinGaloisExistsPred504) (h4 : TorsionPoints.MatrixStruct104) (h5 : TorsionPoints.IsMatrixLinearEqPred1560) (core_arithmetic_eq_lem_23628 : TorsionPoints.CoreArithmeticNs938) : TorsionPoints.IsContNormAbsExistsPred :=
  TorsionPoints.P.CoreArithmeticNs28.ideal_exists_of_prime_lem h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
