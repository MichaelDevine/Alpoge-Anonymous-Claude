import Proofs.Scheme.SchemeIntermediateFieldNumberField34
import Proofs.Scheme.SchemeIntermediateFieldKaehlerIff

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

theorem aux_lem_31178 (_ : AuxStruct173) : derivationDef_69 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc Φ d δ S hδ
  obtain ⟨p, hp⟩ := aux_lem_5936 aux_sym_6007 Φ.toAuxStruct314 𝒰 E K e (fun k => (S k).p) he
  obtain ⟨q, hq⟩ := aux_lem_5936 aux_sym_6007 Φ.toAuxStruct314 𝒰 L Ω ℓ (fun k => (S k).q) hl
  refine ⟨⟨q, p, fun i => ℓ fun k => (S k).A i, fun i => ℓ fun k => (S k).B i,
    aux_lem_2392 aux_sym_6007 _ 𝒰 E K e _ he L Ω ℓ _ _ _ _ q hl hc (fun k => (S k).base) hp hq,
    (hq.1 ⟨_, (aux_sym_6007.fld_735 _).1⟩).2 (.of_forall fun k => (S k).smooth),
    (hq.1 ⟨_, Φ.z.isClosedEmbedding.isClosed_range.isOpen_compl⟩).2 (.of_forall fun k => (S k).off),
    SchemeIntermediateFieldNs6.aux_sym_356 hl fun k => (S k).fld_1149, SchemeIntermediateFieldNs6.aux_sym_356 hl fun k => (S k).fld_781, ?_⟩, hq, fun _ => rfl, fun _ => rfl⟩
  intro u f g f' a b i j s v1 v2 v3
  obtain ⟨f', rfl⟩ := hl.1 f'
  obtain ⟨a, rfl⟩ := hl.1 a
  obtain ⟨b, rfl⟩ := hl.1 b
  simp only [hδ, ← map_mul, ← map_pow]
  refine (SchemeIntermediateFieldNs6.aux_iff_lem_34 hl).2 ?_
  filter_upwards [(hq.2 _ _).1 v1, (hq.2 _ _).1 v2, (hq.2 _ _).1 v3] with k a1 a2 a3
  exact (S k).cross u f g _ _ _ i j s a1 a2 a3

end aux_sym_5167.AuxNs99.aux_sym_5586
