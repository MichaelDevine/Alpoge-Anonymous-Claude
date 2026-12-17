import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.Scheme.SchemeSheafNumberField2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open AlgebraicGeometry aux_sym_5167.AuxNs416 aux_sym_5167.V.aux_sym_956

namespace AuxNs2760
variable {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F] [Algebra k F]

def ringHomEvalDef_2 (P : V.AuxStruct13 F) : aux_sym_5398 P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (alg_hom_injective_lem_6 P.pt))).symm.toRingHom

theorem eval_eq_of_alg_hom_lem_3 (P : V.AuxStruct13 F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ aux_sym_5398 P.pt) : ringHomEvalDef_2 P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (alg_hom_injective_lem_6 P.pt) a]

def auxDef_10231 (P : V.AuxStruct13 F) : aux_sym_5167.V.AuxStruct13 V.K F := ⟨aux_sym_5398 P.pt, ringHomEvalDef_2 P⟩

theorem aux_eq_lem_11227 (P : V.AuxStruct13 F) : (auxDef_10231 P).val = P.aux_sym_42 := by
  funext y
  rw [aux_sym_5167.V.AuxStruct13.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [AuxNs4790.AuxStruct13.aux_sym_1622]
    exact eval_eq_of_alg_hom_lem_3 P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm

theorem aux_lem_31801 (P : V.AuxStruct13 F) : AuxNs1934.AuxNs245 (auxDef_10231 P) := by
  intro f _ hf
  rw [aux_eq_lem_11227] at hf
  exact (P.aux_sym_6882.1 hf).2.2

theorem subfield_eq_lem (x : V.X) : Subfield.closure (aux_sym_5398 x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

end AuxNs2760

theorem aux_sym_4338 : AuxNs2760 := by
  intro k _ _ V F _ _ P
  exact ⟨AuxNs2760.auxDef_10231 P, AuxNs2760.aux_eq_lem_11227 P, fun _ => Iff.rfl,
    AuxNs2760.aux_lem_31801 P, AuxNs2760.subfield_eq_lem P.pt⟩

end aux_sym_5167.V.AuxNs1303
