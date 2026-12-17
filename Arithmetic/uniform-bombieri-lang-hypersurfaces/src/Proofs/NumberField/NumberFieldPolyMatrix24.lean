module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2
import Proofs.General.AuxLemmas1051
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero12

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev zmodDef_138 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0}

private theorem zmod_ne_zero_lem_19 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply aux_sym_6589
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, aux_sym_6395, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance zmodDef_138.h_step_6728 (p : ℕ) :
    MulAction SL(2, ℤ) (zmodDef_138 p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1, zmod_ne_zero_lem_19 g a.2⟩
  one_smul a := by
    refine Subtype.ext ?_
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 = a.1
    simp
  mul_smul g h a := by
    refine Subtype.ext ?_
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem of_poly_complex_lem_21 {z : ℂ} {P : Polynomial ℂ} (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ (algebraicClosure ℚ ℂ).toSubfield) (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hi : IsIntegral (algebraicClosure ℚ ℂ) z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩
  exact (isIntegral_trans _ hi).isAlgebraic

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_26700 : IsAlgebraic ℚ (zmodComplexDef_20 p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private theorem complex_mem_lem_82 {x : ℂ} (hx : x ∈ aux_sym_540 p) :
    x ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have hle : aux_sym_540 p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [aux_sym_540, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 (aux_lem_26700 (p := p))
  exact hle hx

theorem of_zmod_lem_249 (k : Fin 3) (v : Fin 2 → ZMod p) {τ : ℍ}
    (h : IsAlgebraic ℚ (aux_sym_10519 τ)) : IsAlgebraic ℚ (zmodComplexDef_17 k p v τ) := by
  classical
  by_cases aux_sym_6589 : v = 0
  · rw [aux_sym_6589, aux_eq_zero_lem_2038]
    exact isAlgebraic_zero
  let f : zmodDef_138 p → ℍ → ℂ := fun w σ => (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p w.1 σ
  have aux_sym_4200 : ∀ w : zmodDef_138 p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧
      AuxNs6266 p p (f w) β := fun w => aux_lem_16417.2.2.1 k p w.1 w.2
  have hinv : ∀ (g : SL(2, ℤ)) w σ, f (g • w) (g • σ) = f w σ := by
    intro g w σ
    change (aux_sym_3180 k p : ℂ) *
      zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec w.1) (g • σ) = _
    rw [aux_lem_16417.2.1 k p g w.1 σ]
  obtain ⟨P, h_step_1237, hPc, hPe⟩ := poly_complex_eq_zero_of_subfield_lem aux_lem_5317 f p aux_sym_4200 hinv
    (algebraicClosure ℚ ℂ).toSubfield (fun x hx => complex_mem_lem_82 hx) τ
    (mem_algebraicClosure_iff.2 h) ⟨v, aux_sym_6589⟩
  have hm : (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p v τ ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (of_poly_complex_lem_21 h_step_1237 hPc hPe)
  have aux_sym_8036 : (aux_sym_3180 k p : ℂ) ≠ 0 := by
    simp [aux_sym_3180, (Fact.out : p.Prime).ne_zero]
  rw [← inv_mul_cancel_left₀ aux_sym_8036 (zmodComplexDef_17 k p v τ)]
  exact mem_algebraicClosure_iff.1 (mul_mem (inv_mem (natCast_mem _ _)) hm)

end AuxNs3019.AuxNs273
