module
public import Proofs.ArtinGalois.CurveReductionArtinGalois1148

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

theorem ArtinGaloisNs388.artin_galois_eq_lem_4118 (hs : s.MatrixLinearNs220) (V : ArtinGaloisNs388 hT s d Ω) {U prop_fld_1488 q abs_eq_lem_636 : V.PolynomialRingsNs28}
    (hU : U * prop_fld_1488 = 1) (hq : q * abs_eq_lem_636 = 1) :
    ∃ b : CoreArithmeticNs1012 s V.PolynomialRingsNs28, b.U = U ∧ b.prop_fld_1488 = prop_fld_1488 ∧ b.q = q ∧ b.abs_eq_lem_636 = abs_eq_lem_636 ∧
      ∀ o, (V.C o).ArtinGaloisNs766 (V.f o) (b.schemesCurvesDef_528 (V.value_2 o)) := by
  classical
  obtain ⟨x, y, SchemesCurvesNs922, t, W, h_norm_lt_hyp_26, h_step_hyp_3848, h_step_hyp_39566, hG, hπ, zmodDef_48, matrix_linear_exists_lem_1318, h_step_hyp_44912, h_cont_hyp_88, h_step_hyp_57336⟩ := V.artin_galois_exists_lem_78 hs
  let b₀ : CoreArithmeticNs1012 s V.PolynomialRingsNs28 := ⟨x, y, SchemesCurvesNs922, U, prop_fld_1488, q, abs_eq_lem_636, 0, 0, 0, 0⟩
  choose Uc D hD hUc using V.poly_deriv_exists_lem_2 b₀ hG hπ h_step_hyp_3848
  choose l hl using fun η => PolynomialRingsNs822.nat_deg_prop_lem_24 (D η) (hD η)
  have key : ∀ η, b₀.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η) ∣
      (Polynomial.C (Polynomial.C (b₀.finrankExpDef η)) * b₀.derivAbsDef_16 η * Uc η) *
        (derivative (b₀.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * Polynomial.C (derivative (b₀.coreArithmeticDef_1302 η))) -
      Polynomial.C (Polynomial.C (b₀.finrankExpDef η)) * b₀.derivAbsDef_16 η * Polynomial.C ((D η).comp (b₀.mvpolyPolyDef_630 η)) :=
    fun η => by
      have := (hUc η).mul_left (Polynomial.C (Polynomial.C (b₀.finrankExpDef η)) * b₀.derivAbsDef_16 η)
      convert this using 1
      ring
  let b : CoreArithmeticNs1012 s V.PolynomialRingsNs28 := ⟨x, y, SchemesCurvesNs922, U, prop_fld_1488, q, abs_eq_lem_636,
    fun η => Polynomial.C (Polynomial.C (b₀.finrankExpDef η)) * b₀.derivAbsDef_16 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_eq_hyp_6184 : b.ArtinGaloisNs2492 := ⟨h_norm_lt_hyp_26, h_step_hyp_3848, h_step_hyp_39566, hU, hq, hl, key⟩
  refine ⟨b, rfl, rfl, rfl, rfl, fun o => ⟨h_eq_hyp_6184.map (V.value_2 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨t o, matrix_linear_exists_lem_1318 o, fun c c' j => ?_⟩⟩⟩
  · exact (CoreArithmeticNs1012.core_arithmetic_eq_lem_1166 _ _ c).trans (hG c o)
  · exact (CoreArithmeticNs2576.polynomial_rings_eq_lem_6918 _ _).trans (hπ o)
  · exact funext fun i => zmodDef_48 o i
  · have h := h_step_hyp_57336 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.prop_fld_62, h_step_hyp_44912] at h
    rw [CoreArithmeticNs1012.core_arithmetic_eq_lem_10068]
    exact h
  · have h := h_step_hyp_57336 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.core_arithmetic_eq_lem_5888.ne c' j l hl
    rw [s.σ.prop_fld_1860, h_cont_hyp_88] at h
    rw [CoreArithmeticNs1012.core_arithmetic_eq_lem_10068]
    exact h

end Arithmetic2.CurveReduction
