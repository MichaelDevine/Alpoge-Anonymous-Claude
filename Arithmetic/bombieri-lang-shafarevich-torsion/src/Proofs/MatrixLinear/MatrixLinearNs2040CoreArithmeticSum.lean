import Proofs.SchemesCurves.TorsionPointsIntegralExists
import Proofs.MatrixLinear.MatrixLinearNs2040CardLe14
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart5
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart8

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearNs2040
open Matrix CoreArithmeticNs2522

theorem core_arithmetic_prop_of_sum_lem_62 {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* ℂ} {g : ℕ} (F : SchemesCurvesNs684 A e g) :
    ∃ E, MatrixLinearNs780 F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : SchemesCurvesNs36.SchemesCurvesStruct78 (X := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) F.parameter F.exp := ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  obtain ⟨H, h1, h2⟩ := SchemesCurvesNs286.T.schemes_curves_prop_lem_330 (B := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) x (SchemesCurvesNs36.schemes_curves_eq_lem_1756 K (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := sum_eq_lem_32 h1 F.val_fld_1082.1 F.val_fld_1082.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem convex_measure_mem_lem_12 {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} {χ : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K →* MatrixLinearNs726} (h : MatrixLinearNs316 χ) (s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) : χ s ∈ CoreArithmeticNs2548 := by
  simp only [CoreArithmeticNs2548, Subring.mem_iInf]
  exact fun N N' d => core_arithmetic_ne_zero_lem_468 s.1 (χ s) (h s) N N' d

theorem core_arithmetic_eq_lem_90 {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} [NumberField K] {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* ℂ} {g : ℕ}
    (F : SchemesCurvesNs684 A e g) {χ : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K →* MatrixLinearNs726} (h : MatrixLinearNs316 χ) :
    ∃ E, IsMatrixMatrixEqPred F.complex E ∧ ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := core_arithmetic_prop_of_sum_lem_62 F
  obtain ⟨c1, c2⟩ := matrix_linear_eq_lem_11408 K A e g F χ h E 0 hE
  let v : MatrixLinearNs726 →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine card_le_lem_14 F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (IsMatrixMatrixEqPred F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (matrix_eq_lem_586 (R := ℝ) a b)).mpr this

end TorsionPoints.P.MatrixLinearNs2040

open TorsionPoints.P.MatrixLinearNs2040 Matrix in
theorem TorsionPoints.P.matrix_linear_eq_of_mvpoly_poly_lem_274 (_ : TorsionPoints.IsPolynomialRingsExistsPred32) : TorsionPoints.IsMvpolyPolyDerivIffPred2 := by
  intro K _
  obtain ⟨χ, h⟩ := CoreArithmeticNs2522.matrix_linear_eq_lem_14072 K
  refine ⟨fun s => ⟨χ (TorsionPoints.galois_mem_lem_4 s), convex_measure_mem_lem_12 h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := core_arithmetic_eq_lem_90 F h
  refine ⟨E, by rw [hj]; exact cont_measurable_norm_eq_lem F.val_fld_1082.1 F.val_fld_1082.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (TorsionPoints.galois_mem_lem_4 s))ᵀ * E.map (↑) * F.law (TorsionPoints.galois_mem_lem_4 s) = χ (TorsionPoints.galois_mem_lem_4 s) • E.map (↑) := c (TorsionPoints.galois_mem_lem_4 s)
  rw [← hl] at k
  have z : (TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 E).map TorsionPoints.CoreArithmeticNs2548.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast TorsionPoints.CoreArithmeticNs2548.subtype (E i l)
  apply Matrix.map_injective (f := TorsionPoints.CoreArithmeticNs2548.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
