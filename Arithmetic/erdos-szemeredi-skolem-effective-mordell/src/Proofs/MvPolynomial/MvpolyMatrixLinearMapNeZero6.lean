import Proofs.Measure.MeasureMatrixComplexEq2
import Proofs.MvPolynomial.MvpolyMatrixLinearMap4
import Proofs.MvPolynomial.MvpolyMatrixDetIff
import Proofs.General.AuxModule3

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

variable {g : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem AuxNs1173.shift (h : AuxNs1173 f Λ) (v : Fin g → ℂ) : AuxNs1173 (fun z => f (z + v)) Λ := by
  obtain ⟨K, hK, cover⟩ := h.compact
  refine ⟨h.differentiable.comp (differentiable_id.add_const v), fun _ => h.ne_zero _, fun z t c e => ?_,
    fun z w => by rw [h.fibre, add_sub_add_right_eq_sub], K, hK, cover⟩
  rw [fderiv_comp_add_right] at e
  exact h.complex_fld_17 _ _ _ e

private theorem complex_ne_zero_lem_83 (h : aux_sym_4990 Ω) (w : Fin g → ℂ) : ∃ d : ℂ, d ≠ 0 ∧ ∀ b : aux_sym_6119 (Fin g) 2,
    matrixComplexDef_77 2 Ω ((2 : ℂ) • w) b = d * complexDef_561 b * aux_sym_7047 2 Ω w b := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective w
  obtain ⟨c, c₀, hc⟩ := complex_ne_zero_lem_67 h a
  obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_57 (M := 2) h ((2 : ℝ) • a)
  refine ⟨d * c, mul_ne_zero d₀ c₀, fun b => ?_⟩
  have e := hd b
  rw [complex_eq_lem_304, Complex.ofReal_ofNat, hc, Pi.smul_apply, smul_eq_mul] at e
  rw [hP, matrixComplexDef_77, e]
  ring

private theorem complex_iff_lem_45 (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') (w w' : Fin g → ℂ) :
    matrixComplexDef_174 2 Ω Ω' ((2 : ℂ) • w) ((2 : ℂ) • w') ↔ ∃ a : ℂ, aux_sym_7047 2 Ω w = a • aux_sym_7047 2 Ω' w' := by
  obtain ⟨d, d₀, hd⟩ := complex_ne_zero_lem_83 h w
  obtain ⟨d', d₁, hd'⟩ := complex_ne_zero_lem_83 h' w'
  constructor
  · rintro ⟨κ, aux_sym_6518, e⟩
    refine ⟨d' / (κ * d), funext fun b => ?_⟩
    have e₁ := congrFun e b
    have n : complexDef_561 b ≠ 0 := ne_zero_of_complex_lem_37 _
    rw [Pi.smul_apply, hd, hd', smul_eq_mul] at e₁
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero aux_sym_6518 d₀)]
    exact mul_left_cancel₀ n (by linear_combination -e₁)
  · rintro ⟨a, e⟩
    have a₀ : a ≠ 0 := fun o => (aux_lem_6342 h).ne_zero w (by rw [e, o, zero_smul])
    refine ⟨d' / (d * a), div_ne_zero d₁ (mul_ne_zero d₀ a₀), funext fun b => ?_⟩
    rw [Pi.smul_apply, hd, hd', e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem aux_lem_14818 : matrixComplexDef_5 := by
  intro g Ω Ω' h h' k
  have aux_sym_8482 (z : Fin g → ℂ) : (2 : ℂ) • (2 : ℂ)⁻¹ • z = z := smul_inv_smul₀ two_ne_zero z
  have k₁ (w) : ∃ w', ∃ a : ℂ, aux_sym_7047 2 Ω w = a • aux_sym_7047 2 Ω' w' := by
    obtain ⟨z', e⟩ := k ((2 : ℂ) • w)
    exact ⟨_, (complex_iff_lem_45 h h' w _).1 (aux_sym_8482 z' ▸ e)⟩
  obtain ⟨v, aux_sym_6589⟩ := k₁ 0
  obtain ⟨T, -, hT⟩ := (aux_lem_6342 h).aux_lem_8023 ((aux_lem_6342 h').shift v)
    (fun w => by
      obtain ⟨w', e⟩ := k₁ w
      exact ⟨w' - v, by rwa [sub_add_cancel]⟩) (by rwa [zero_add])
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • v, fun z => ?_⟩
  have e := (complex_iff_lem_45 h h' _ _).2 (hT ((2 : ℂ)⁻¹ • z))
  rwa [smul_add, map_smul, aux_sym_8482, aux_sym_8482, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at e

end AuxNs4304
