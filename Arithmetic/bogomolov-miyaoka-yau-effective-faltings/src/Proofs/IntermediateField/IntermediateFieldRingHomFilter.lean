import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_decl_928 : auxDef_9135 := by
  intro aux_sym_4070 sp en aux_sym_1771 aux_sym_10943 K _ _ _ X s g L b hb hL
  refine ⟨fun hg h2 => (aux_lem_44 sp X hg h2).1, fun f hf => ?_⟩
  obtain ⟨M, Q, hQ⟩ := en aux_sym_7787 K X s b hb L
  obtain ⟨S, T, -, -, hS, hT, h⟩ := (aux_sym_4070.trop aux_sym_7787 ⊤).neg _ ((aux_sym_4070.trop aux_sym_7787 ⊤).log _
    (aux_sym_4070.mat aux_sym_7787 (Fin M) ⊤ _ (fun τ => (aux_sym_5600 Q f).map τ.φ) _ (fun i j => (aux_sym_4070.alg aux_sym_7787 ⊤).atom _ trivial)
      ((aux_sym_1771 aux_sym_7787 ⊤).1 s M 1 b (fun j => (Q j).val X.x) (fun _ => trivial) fun _ => trivial)).1)
  obtain ⟨_, h1⟩ := (aux_sym_4070.totals Unit (pure ()) aux_sym_7787 (fun _ => RingHom.id aux_sym_7787) Empty Empty.elim
    (AuxNs5148.of_ring_hom_filter_lem _ (B := fun _ => aux_sym_7787) fun _ => RingHom.id aux_sym_7787)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) S T hS hT _ h).exists
  refine ⟨S ∪ T, aux_decl_381 (RingHom.id aux_sym_7787) S - aux_decl_381 (RingHom.id aux_sym_7787) T, hf, fun E _ _ _ T' aux_sym_5944 => ?_⟩
  simp only [aux_sym_10943 aux_sym_7787 K X s b hb L 1 M Q g f one_pos hL hQ (AuxNs146.aux_sym_208 hf)]
  exact h1 E T' aux_sym_5944

end aux_sym_5167.AuxNs6225.AuxStruct29
