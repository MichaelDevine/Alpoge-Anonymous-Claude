module
public import Proofs.Sheaf.SheafNumberFieldPlace
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory aux_sym_5167.V.aux_sym_956

namespace AuxNs1086
variable {k : Type} [Field k] {V : AuxNs4306 k} {F : Type} [Field F] [Algebra k F]

private theorem alg_hom_lem_51 (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial]
  rfl

private def toAuxStruct13 (P : V.AuxStruct13 F) : (auxDef_13438 V).AuxStruct13 F where
  pt := P.pt
  eval := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  isLocalHom := ⟨fun a ha => by
    have h : IsLocalRing.residue (V.X.presheaf.stalk P.pt) a ≠ 0 := fun h₀ => by
      have h₁ : (V.X.residue P.pt).hom a = 0 := h₀
      exact ha.ne_zero (show P.iso ((V.X.residue P.pt).hom a) = 0 by rw [h₁, map_zero])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h⟩
  eval_const c a h := by
    obtain rfl : a = V.X.presheaf.germ ⊤ P.pt trivial (V.const c) :=
      alg_hom_injective_lem_6 (X := V.X) P.pt (h.trans (alg_hom_lem_51 P.pt c).symm)
    exact P.fld_394 c

private theorem alg_hom_eq_lem_309 (P : V.AuxStruct13 F) {ι E : Type} [AddCommGroup E] [Module V.K E]
    {e : E} {f : ι → V.K} (he : e ≠ 0)
    (hf : ∀ i, f i = 0 ∨ AuxNs4790.AuxNs5534 (V := auxDef_13438 V) P.pt (f i)) {w : E}
    {a : ι → V.X.presheaf.stalk P.pt} (hw : w ≠ 0)
    (aux_sym_8343 : ∀ i, f i • e = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w)
    (ha : ∃ i, IsUnit (a i)) :
    ∃ v : V.K, AuxNs4790.AuxNs5534 (V := auxDef_13438 V) P.pt v ∧
      ∀ i, algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) = f i * v := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hα : AuxNs4790.AuxNs5534 (V := auxDef_13438 V) P.pt
      (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀)) :=
    (AuxNs4790.alg_hom_iff_lem_8 (V := auxDef_13438 V) (x := P.pt)).2 hi₀
  set u := (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀))⁻¹ * f i₀ with h_step_24134
  have hwu : w = u • e := by
    rw [h_step_24134, mul_smul, aux_sym_8343 i₀, smul_smul, inv_mul_cancel₀ hα.1, one_smul]
  have hu : u ≠ 0 := fun h => hw (by rw [hwu, h, zero_smul])
  have hf₀ : f i₀ ≠ 0 := fun h => hu (by rw [h_step_24134, h, mul_zero])
  have hunit : AuxNs4790.AuxNs5534 (V := auxDef_13438 V) P.pt (f i₀) := (hf i₀).resolve_left hf₀
  refine ⟨u⁻¹, ?_, fun i => ?_⟩
  · rw [h_step_24134, mul_inv, inv_inv]
    exact hα.mul hunit.aux_decl_130
  · have h : f i • e = (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) * u) • e := by
      rw [aux_sym_8343 i, hwu, smul_smul]
    rw [smul_left_injective V.K he h, mul_inv_cancel_right₀ hu]

end AuxNs1086

open AuxNs1086 in
theorem aux_lem_8581 : AuxNs1086 := by
  intro k _ V F _ _ P
  refine ⟨toAuxStruct13 P, rfl, ?_⟩
  intro ι E _ _ e f z he hf ⟨w, a, hw, aux_sym_8343, ha, hz⟩
  obtain ⟨v, aux_sym_6589, hav⟩ := alg_hom_eq_lem_309 P he hf hw aux_sym_8343 ha
  refine ⟨(toAuxStruct13 P).aux_sym_42 v, ((toAuxStruct13 P).aux_sym_6882).2 aux_sym_6589, funext fun i => ?_⟩
  have hreg : AuxNs1037 P.pt (f i) :=
    (hf i).elim (fun h => h ▸ ⟨0, map_zero _⟩) (fun h => h.2.1)
  have aux_sym_1515 : (toAuxStruct13 P).aux_sym_42 (f i * v) = (toAuxStruct13 P).eval (a i) := by
    rw [← hav i]
    exact (toAuxStruct13 P).aux_sym_1622 (a i)
  calc z i = (toAuxStruct13 P).eval (a i) := hz i
    _ = (toAuxStruct13 P).aux_sym_42 (f i * v) := aux_sym_1515.symm
    _ = (toAuxStruct13 P).aux_sym_42 (f i) * (toAuxStruct13 P).aux_sym_42 v := AuxNs4790.AuxStruct13.aux_lem_10141 _ hreg aux_sym_6589.2.1
    _ = ((toAuxStruct13 P).aux_sym_42 v • ((toAuxStruct13 P).aux_sym_42 ∘ f)) i := mul_comm _ _

end aux_sym_5167.AuxNs416
