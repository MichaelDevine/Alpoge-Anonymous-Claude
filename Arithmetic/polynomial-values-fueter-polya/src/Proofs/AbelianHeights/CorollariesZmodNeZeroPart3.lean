module
public import Proofs.CombinatoricsGraph.CorollariesAbelianHeightsPrimePart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma zmod_ne_zero_lem_64 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma zmod_eq_lem_838 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private def zmodDef_84 (p : ℕ) (g : SL(2, ℤ)) : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0} where
  toFun b := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, zmod_ne_zero_lem_64 g b.2⟩
  invFun b := ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, zmod_ne_zero_lem_64 g⁻¹ b.2⟩
  left_inv b := Subtype.ext (by simp only [← zmod_eq_lem_838, inv_mul_cancel]; simp)
  right_inv b := Subtype.ext (by simp only [← zmod_eq_lem_838, mul_inv_cancel]; simp)

theorem abelian_heights_prop_of_prime_zmod_lem_6 (hT : AbelianHeightsStruct128) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {τ₀ : ℍ} (hj : IsIntegral ℤ (discrMatrixDef τ₀)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    IsIntegral ℤ ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p v τ₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  classical
  let F : {b : Fin 2 → ZMod p // b ≠ 0} → ℍ → ℂ :=
    fun b τ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p b.1 τ
  have hE := fun b : {b : Fin 2 → ZMod p // b ≠ 0} => hT.val_fld_4086 k p b.1 b.2
  have h_step_hyp_4030 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0},
      ∀ i τ, F i (γ • τ) = F (e i) τ := by
    intro γ
    refine ⟨(zmodDef_84 p γ).symm, fun i τ => ?_⟩
    have hi : (γ.1.map ((↑) : ℤ → ZMod p)).mulVec (((zmodDef_84 p γ).symm i).1) = i.1 :=
      congrArg Subtype.val ((zmodDef_84 p γ).apply_symm_apply i)
    simp only [F]
    rw [← hT.val_fld_6510 k p γ ((zmodDef_84 p γ).symm i).1 τ, hi]
  exact combinatorics_graph_prop_of_prime_lem_14 hT.val_fld_5564 F p (fun b => (hE b).choose) h_step_hyp_4030
    (fun b => (hE b).choose_spec.1) (fun b => (hE b).choose_spec.2) hj ⟨v, core_arithmetic_eq_lem_15176⟩

theorem val_le_of_prime_spectrum_matrix_lem (hT : AbelianHeightsStruct128) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) {l : ℕ} (hl : l.Prime)
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀) (k : Fin 3)
    (v : Fin 2 → ZMod p) (core_arithmetic_eq_lem_15176 : v ≠ 0) (x : M) (hx : ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀) :
    w'.valuation M x ≤ 1 := by
  have hC : IsIntegral ℤ (ιM.toIntAlgHom x) := by
    rw [RingHom.toIntAlgHom_apply, hx]
    exact abelian_heights_prop_of_prime_zmod_lem_6 hT k p (combinatorics_graph_prop_of_matrix_det_lem_2 hT hl hA h_mem_hyp_3518) core_arithmetic_eq_lem_15176
  have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff _ ιM.injective).1 hC
  exact w'.valuation_le_one (K := M) (⟨x, hxi⟩ : 𝓞 M)

end Corollaries
