import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_10065 : auxDef_3069 := by
  intro aux_sym_7413 S K _ A z ν ω ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905⟩ hω
  have al := aux_sym_7413.alg K A
  have aux_sym_1403 := aux_sym_7413.mon K A
  have a0 : aux_sym_9507 A fun _ => 0 := by simpa using al.nat 0
  have a1 : aux_sym_9507 A fun _ => 1 := by simpa using al.nat 1
  have h1 (i t) : aux_sym_9507 A fun τ => (z.map τ.φ).aux_sym_1281 ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (aux_sym_9946 _ _).1) (al.atom _ (aux_sym_9946 _ _).2))
        (al.mul _ _ (al.atom _ (aux_sym_9946 _ _).1) (al.atom _ (aux_sym_9946 _ _).2))) (al.atom _ (aux_sym_3185 _ _))
    · simp only [AuxNs204.aux_sym_1281, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (aux_sym_1112 _ _)) (al.atom _ (aux_sym_8362 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (aux_sym_4723 _ _))
  have h2 (i t) : aux_sym_9507 A fun τ => (z.map τ.φ).auxDef_10440 ν i t := by
    rcases t with t | t
    · simp only [AuxNs204.auxDef_10440, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      exacts [a1, a0]
    · refine al.det _ _ fun j l => ?_
      simp only [Matrix.updateCol_apply]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (aux_sym_1112 _ _)) (al.atom _ (aux_sym_8362 _ _)), h1 _ _]
  have h3 (t) : aux_sym_87 A fun τ => (z.map τ.φ).auxDef_9817 τ.v ν t := by
    rcases t with t | t
    exacts [aux_sym_1403.one, aux_sym_1403.inv _ (aux_sym_7413.mat K _ A _ _ (fun _ => 1) h1 fun _ => aux_sym_1403.one).1]
  have h4 {r} (M : Matrix (Fin r) (Fin S.M) K) (h : ∀ i j, M i j ∈ (A : Set K)) (w) :
      aux_sym_87 A fun τ => auxDef_245 τ.v (M.map τ.φ) (ω τ w) :=
    (aux_sym_7413.mat K _ A _ (fun τ => M.map τ.φ) (fun τ => ω τ w) (fun i j => al.atom _ (h i j)) (hω w)).2.1
  exact ⟨(aux_sym_7413.trop K A).log _ (aux_sym_1403.max _ _ aux_sym_1403.one (aux_sym_1403.sup _ _ fun a =>
      (aux_sym_7413.mat K _ A _ _ _ h2 h3).2.2 (fun τ => (z.map τ.φ).p a) fun i => al.atom _ (aux_sym_6905 a i))),
    (aux_sym_7413.trop K A).log _ (aux_sym_1403.mul _ _ (aux_sym_1403.mul _ _ (aux_sym_1403.mul _ _ (aux_sym_1403.mul _ _ (h4 _ aux_sym_1112 _) (h4 _ (fun i j => (aux_sym_9946 i j).1) _))
      (h4 _ aux_sym_3185 _)) (h4 _ aux_sym_8362 _)) (h4 _ aux_sym_4723 _))⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
