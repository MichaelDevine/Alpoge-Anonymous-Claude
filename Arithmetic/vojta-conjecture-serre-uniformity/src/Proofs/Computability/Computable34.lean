import Proofs.Computability.Computable14

namespace aux_sym_5167.D

section
variable {α : Type} [Primcodable α]

theorem computable_lem_156 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => aux_sym_825 (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (aux_sym_435 1)
  have hT : Computable fun x => aux_sym_4230 (a x) (N x) := by
    unfold aux_sym_4230
    exact aux_sym_828 (aux_sym_828 (aux_sym_435 8) ha) (aux_lem_67 hN (aux_sym_435 2))
  have aux_sym_1930 : Computable fun x => aux_decl_457 (a x) (N x) := by
    unfold aux_decl_457
    exact aux_sym_10502 (aux_sym_828 hT (aux_sym_10502 (aux_sym_828 ha hN) (aux_sym_435 2))) (aux_sym_828 (aux_sym_828 (aux_sym_435 2) ha) hN1)
  have hP : Computable fun x => aux_sym_1615 (a x) (N x) := by
    unfold aux_sym_1615
    exact aux_sym_10502 (aux_sym_10502 aux_sym_1930 (aux_sym_828 (aux_sym_828 (aux_sym_435 100) (aux_lem_67 ha (aux_sym_435 2))) (aux_lem_67 hN (aux_sym_435 4)))) (aux_sym_435 5)
  unfold aux_sym_825
  exact aux_sym_828 (aux_sym_828 (aux_sym_435 2) (aux_sym_10502 hd (aux_sym_435 1))) hP

theorem computable_lem_308 {B aux_sym_10515 : ℕ → ℕ} {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable aux_sym_10515)
    (h_step_36264 : Computable (fun q : ℕ × ℕ × ℕ => aux_sym_10316 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => aux_sym_3344 B aux_sym_10515 aux_sym_10316 (a x) (N x) (d x) := by
  have hs : Computable fun x => aux_sym_10515 (aux_sym_825 (a x) (N x) (d x)) := hO.comp (computable_lem_156 ha hN hd)
  have hb : Computable fun x => B (aux_sym_10515 (aux_sym_825 (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => aux_sym_10316 (a x) (N x) (d x) := h_step_36264.comp (ha.pair (hN.pair hd))
  unfold aux_sym_3344
  exact aux_sym_828 hc (aux_sym_10502 (aux_sym_10502 hb (aux_sym_828 (aux_sym_10502 hb (aux_sym_435 1)) hs)) (aux_sym_435 1))

end

theorem aux_lem_28651 : computableDef_97 := fun _ _ _ hB hO h_step_36264 =>
  computable_lem_308 hB hO h_step_36264 Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end aux_sym_5167.D
