module
public import Proofs.WittSubspace.CompleteVarietiesWittSubspace994
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory Arithmetic2.V.SchemeSetting

namespace SchemesCurvesNs132
variable {k : Type} [Field k] {V : SchemesCurvesNs610 k} {F : Type} [Field F] [Algebra k F]

private theorem schemes_curves_eq_lem_804 (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial]
  rfl

private def toCoreArithmeticNs62 (P : V.CoreArithmeticNs62 F) : (wittSubspaceDef_994 V).CoreArithmeticNs62 F where
  pt := P.pt
  eval := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  isLocalHom := ⟨fun a ha => by
    have h : IsLocalRing.residue (V.X.presheaf.stalk P.pt) a ≠ 0 := fun h₀ => by
      have h₁ : (V.X.residue P.pt).hom a = 0 := h₀
      exact ha.ne_zero (show P.iso ((V.X.residue P.pt).hom a) = 0 by rw [h₁, map_zero])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h⟩
  eval_const c a h := by
    obtain rfl : a = V.X.presheaf.germ ⊤ P.pt trivial (V.const c) :=
      inj_eq_lem_484 (X := V.X) P.pt (h.trans (schemes_curves_eq_lem_804 P.pt c).symm)
    exact P.prop_fld_294 c

private theorem schemes_curves_prop_lem_1248 (P : V.CoreArithmeticNs62 F) {ι E : Type} [AddCommGroup E] [Module V.K E]
    {e : E} {f : ι → V.K} (he : e ≠ 0)
    (hf : ∀ i, f i = 0 ∨ SchemesCurvesPointsNs.IsUnitAt (V := wittSubspaceDef_994 V) P.pt (f i)) {w : E}
    {a : ι → V.X.presheaf.stalk P.pt} (hw : w ≠ 0)
    (matrix_eq_lem_2288 : ∀ i, f i • e = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w)
    (ha : ∃ i, IsUnit (a i)) :
    ∃ v : V.K, SchemesCurvesPointsNs.IsUnitAt (V := wittSubspaceDef_994 V) P.pt v ∧
      ∀ i, algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) = f i * v := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hα : SchemesCurvesPointsNs.IsUnitAt (V := wittSubspaceDef_994 V) P.pt
      (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀)) :=
    (SchemesCurvesPointsNs.schemes_curves_iff_lem_42 (V := wittSubspaceDef_994 V) (x := P.pt)).2 hi₀
  set u := (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀))⁻¹ * f i₀ with h_step_hyp_27284
  have hwu : w = u • e := by
    rw [h_step_hyp_27284, mul_smul, matrix_eq_lem_2288 i₀, smul_smul, inv_mul_cancel₀ hα.1, one_smul]
  have hu : u ≠ 0 := fun h => hw (by rw [hwu, h, zero_smul])
  have hf₀ : f i₀ ≠ 0 := fun h => hu (by rw [h_step_hyp_27284, h, mul_zero])
  have hunit : SchemesCurvesPointsNs.IsUnitAt (V := wittSubspaceDef_994 V) P.pt (f i₀) := (hf i₀).resolve_left hf₀
  refine ⟨u⁻¹, ?_, fun i => ?_⟩
  · rw [h_step_hyp_27284, mul_inv, inv_inv]
    exact hα.mul hunit.core_arithmetic_eq_lem_90
  · have h : f i • e = (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) * u) • e := by
      rw [matrix_eq_lem_2288 i, hwu, smul_smul]
    rw [smul_left_injective V.K he h, mul_inv_cancel_right₀ hu]

end SchemesCurvesNs132

open SchemesCurvesNs132 in
theorem schemes_curves_eq_lem_1044 : SchemesCurvesNs132 := by
  intro k _ V F _ _ P
  refine ⟨toCoreArithmeticNs62 P, rfl, ?_⟩
  intro ι E _ _ e f z he hf ⟨w, a, hw, matrix_eq_lem_2288, ha, hz⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, hav⟩ := schemes_curves_prop_lem_1248 P he hf hw matrix_eq_lem_2288 ha
  refine ⟨(toCoreArithmeticNs62 P).value_2 v, ((toCoreArithmeticNs62 P).schemes_curves_iff_lem_154).2 core_arithmetic_eq_lem_15176, funext fun i => ?_⟩
  have hreg : PolynomialRingsNs314 P.pt (f i) :=
    (hf i).elim (fun h => h ▸ ⟨0, map_zero _⟩) (fun h => h.2.1)
  have zmodDef_48 : (toCoreArithmeticNs62 P).value_2 (f i * v) = (toCoreArithmeticNs62 P).eval (a i) := by
    rw [← hav i]
    exact (toCoreArithmeticNs62 P).artin_galois_eq_lem_1346 (a i)
  calc z i = (toCoreArithmeticNs62 P).eval (a i) := hz i
    _ = (toCoreArithmeticNs62 P).value_2 (f i * v) := zmodDef_48.symm
    _ = (toCoreArithmeticNs62 P).value_2 (f i) * (toCoreArithmeticNs62 P).value_2 v := SchemesCurvesPointsNs.CoreArithmeticNs62.core_arithmetic_ne_zero_lem_250 _ hreg core_arithmetic_eq_lem_15176.2.1
    _ = ((toCoreArithmeticNs62 P).value_2 v • ((toCoreArithmeticNs62 P).value_2 ∘ f)) i := mul_comm _ _

end Arithmetic2.CompleteVarieties
