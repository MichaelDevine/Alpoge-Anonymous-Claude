import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.Derivation.DerivationSubmoduleAlgHomEq
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs4407.C

theorem aux_sym_10991 (aux_sym_3308 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_7416 : AuxNs2186.C.auxDef_6711) (aux_sym_3427 : AuxNs2186.C.finsetDef_190) : AuxNs2186.C.auxDef_3777 := by
  intro k K _ _ _ _ fg σ _ _ z D f ι _ b μ w l e T aux_sym_4494 hb ⟨aux_sym_7933, y, g, tb, aux_sym_6713, hg⟩ ⟨j, tr⟩ hT
  have rr := (aux_sym_10921 k K fg σ z D f).1 μ
  obtain ⟨N, x, 𝒢, pd, fin, pu⟩ := aux_sym_7416 k K fg σ z D f ι b μ w aux_sym_4494 hb
  obtain ⟨O, u, i, A, m, t, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := aux_sym_216 f aux_sym_3308 aux_sym_9394 (b j) tr (fun O n => by_contra fun c => n (by
      have := hb O
      rwa [if_neg fun h => c (h j)] at this)) e T hT _ aux_sym_4494.choose_spec (fun Φ => aux_sym_7269 f aux_sym_7975 aux_sym_5807 aux_sym_7933 tb aux_sym_6713 fun a s => ((rr l).1 _).1 (hg a s))
    𝒢 (fun O s => let ⟨_, _, _, u, i, v, _⟩ := pd O s; ⟨u, i, v⟩) fin (AuxNs2186.C.aux_sym_6930 D μ) (fun m => (rr m).2.1 aux_sym_4494) (fun m g => ((rr m).1 g).1) pu (AuxNs2186.C.aux_sym_2733 k)
    fun O u i T v p s => ((aux_sym_3427 k K fg σ).1 O u i T v p s).imp fun _ q => ⟨q.1, q.2, q.2.2.2.2.1⟩
  exact ⟨O, u, i, A, m, t, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912 _, a7⟩
end AuxNs2186.AuxNs4407.C
