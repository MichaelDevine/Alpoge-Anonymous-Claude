import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxStruct29.aux_sym_4585
open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_sym_4885 : auxDef_8691 := by
  intro ⟨c₁, t₁, hN⟩ hL ⟨c₂, c₃, t₂, t₃, hS⟩ ⟨c₄, t₄, hF⟩
  refine ⟨fun p => c₂ (p.1, p.2, 7, 17), fun p => c₃ (p.1, p.2, 7, 17), fun p => c₄ (p.1 + p.2.1 + 7 + 17 + c₁ p.1 +
    c₂ (p.1, p.2.1, 7, 17) + (c₂ (p.1, p.2.1, 7, 17) + 1) ^ 2 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1,
    c₃ (p.1, p.2.1, 7, 17), p.2.2.2.2.2), by fun_prop, by fun_prop, by fun_prop, fun g n hg => ?_⟩
  obtain ⟨N, A₀, aux_sym_2971, eA, hA₀, hSt⟩ := hS g n 7 17 hg (by norm_num) (by norm_num)
  refine ⟨7, 17, N, A₀, aux_sym_2971, eA, by norm_num, by norm_num, by decide, ?_⟩
  intro F K _ _ _ _ _ _ C h_step_18697
  obtain ⟨L, X, s, b, e, hX, h_step_50624⟩ := hSt F K C h_step_18697
  have h_step_20624 : AuxNs3805 X s 1 ((N + 1) ^ 2) := (aux_lem_19692 hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_20624).1 h_step_18697 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_20624).2 f hf
  refine ⟨X, s, b, e, V, h_step_50624, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T aux_sym_5944 => (hV.2 E T aux_sym_5944).2.ge⟩, ?_⟩
  intro J m hm r n' a p u ha hu ε hε
  obtain ⟨A₂, e₂, key⟩ := hF g n 7 17 (c₁ g) N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ (hN g) hm hε a ha
  dsimp only
  rw [← aux_sym_2971, ← eA, ← e₂]
  exact key F K C L X b e r u f Z V hX le_rfl hV h_step_50624.height hu

end aux_sym_5167.aux_sym_7037
