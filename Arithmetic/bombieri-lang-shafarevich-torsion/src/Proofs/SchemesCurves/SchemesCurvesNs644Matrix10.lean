import Proofs.SchemesCurves.TorsionPointsMatrixLinearNs1942
import Proofs.CoreArithmetic.SchemesCurvesNs644MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SchemesCurvesNs644
open Matrix CoreArithmeticNs2522 CategoryTheory AlgebraicGeometry

theorem matrixDef_10 {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* ℂ} (F : SchemesCurvesNs684 A e (SchemesCurvesGaloisNs4.dim A))
    {U : A.X.left.Opens} {t : Fin (SchemesCurvesGaloisNs4.dim A) → Γ(A.X.left, U)}
    {u : (Fin (SchemesCurvesGaloisNs4.dim A) → ℂ) →+ SchemesCurvesGaloisNs4.ArtinGaloisNs1088 A (e.comp (algebraMap K _))} (x : SchemesCurvesGaloisNs4.SchemesCurvesStruct78 t u) :
    ∃ P, LinearRecurrenceNs4 u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : SchemesCurvesNs36.SchemesCurvesStruct78 (X := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : SchemesCurvesNs36.SchemesCurvesStruct78 (X := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) F.parameter F.exp := ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  obtain ⟨T, h⟩ := schemes_curves_prop_lem_700 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (e := e) a b
  obtain ⟨T', h'⟩ := schemes_curves_prop_lem_700 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (e := e) b a
  exact ⟨_, matrix_linear_eq_of_mvpoly_poly_lem u F.exp h h' ⟨F.val_fld_1082.2, F.kernel, F.val_fld_1082.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem schemes_curves_eq_lem_2 {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* ℂ} {g : ℕ} (F : SchemesCurvesNs684 A e g)
    (s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : ConvexMeasureNs60 g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).artinGaloisDef_16 =
      SchemesCurvesGaloisNs4.specMap τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).artinGaloisDef_16) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : ConvexMeasureNs60 g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map A (i := algebraMap K SchemesCurvesGaloisNs4.AlgebraicNumbers) e rfl) :=
    SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e rfl
  refine (F.prop_fld_370 s n m q).1 (inj (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* SchemesCurvesGaloisNs4.AlgebraicNumbers) = τ.comp e := RingHom.ext h
  show SchemesCurvesGaloisNs4.specMap e ≫ SchemesCurvesGaloisNs4.specMap (s.1 : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* SchemesCurvesGaloisNs4.AlgebraicNumbers) ≫ P.artinGaloisDef_16 =
    SchemesCurvesGaloisNs4.specMap τ ≫ SchemesCurvesGaloisNs4.specMap e ≫ P.artinGaloisDef_16
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end TorsionPoints.P.SchemesCurvesNs644

open TorsionPoints.P.SchemesCurvesNs644 Matrix in
theorem TorsionPoints.P.schemes_curves_eq_lem_2448 (res : TorsionPoints.CoreArithmeticNs1856) : TorsionPoints.IsSchemesCurvesExistsPred72 := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := matrixDef_10 F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ TorsionPoints.SchemesCurvesNs450 (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine matrix_linear_exists_of_poly_lem e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (mvpoly_poly_eq_lem_28 (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := schemes_curves_eq_lem_2 F (TorsionPoints.galois_mem_lem_4 (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
