import Proofs.Finset.FinsetListOption

namespace aux_sym_5167.E.AuxNs3967.aux_sym_8188
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem list_sum_le_lem_2 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (list_sum_le_lem_2 l x hx).trans (Nat.le_add_left _ _)

theorem list_sum_le_lem {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (list_sum_le_lem c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem list_sum_le_lem_6 {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (list_sum_le_lem_6 g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem aux_lem_33057 : auxDef_1864 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have h_step_45318 : ∀ r ∈ T.rules, (up T s true r.S).AuxNs366 (aux_sym_6738.AuxNs149 T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have h_step_16661 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).AuxNs366 (aux_sym_6738.AuxNs149 T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have h_step_21422 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).AuxNs366 (aux_sym_6738.AuxNs149 T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_step_33997 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).AuxNs366 (aux_sym_6738.AuxNs149 T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have aux_sym_3246 : ∀ x ∈ aux_sym_4681 T s, x.AuxNs366 (aux_sym_6738.AuxNs149 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h_step_45318 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_step_45318 r hr, h_step_16661 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_step_45318 r hr, h_step_21422 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_step_45318 r hr, h_step_33997 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have aux_sym_10764 : ∀ (b : Bool) x, aux_decl_877 (up T s b x) ≤ c * aux_decl_877 x := fun b x => hW T s m h b x
  have h_step_39066 : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          aux_decl_877).sum ≤ c * (3 * aux_decl_877 (r.K T.o)) := by
    intro r hr
    have hS1 : aux_decl_877 (up T s true r.S) ≤ c := by simpa [AuxNs441.S, aux_decl_877] using aux_sym_10764 true r.S
    have hK := aux_sym_10764 false (r.K T.o)
    have aux_sym_7039 : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          aux_decl_877).sum ≤ (r.pl.map fun f => c * (aux_decl_877 f.P + 1 + 1 + 1)).sum := by
      refine list_sum_le_lem_6 _ _ _ r.pl fun f _ => ?_
      have h1 := aux_sym_10764 false f.P
      have h2 : aux_decl_877 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [aux_decl_877] using aux_sym_10764 true (.atom (.t r.z {f.ϖ} r.θ))
      show aux_decl_877 (up T s true r.S) + aux_decl_877 (up T s false f.P) +
        (aux_decl_877 (up T s true r.S) + aux_decl_877 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have aux_sym_2965 := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => aux_decl_877 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (aux_decl_877 f.P + 1)).sum :=
      list_sum_le_lem _ _ r.pl fun f _ => by
        have := aux_sym_4249.AuxNs4096.AuxNs5507.aux_le_lem_5951 f.P
        omega
    rw [List.sum_map_mul_left] at aux_sym_7039 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * aux_decl_877 (r.K T.o) = c + c * (r.pl.map fun f => aux_decl_877 f.P + 1).sum := by rw [aux_sym_2965]; ring
    have e0 : aux_decl_877 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        aux_decl_877 (up T s true r.S) + aux_decl_877 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_step_25190 : ((aux_sym_4681 T s).map aux_decl_877).sum ≤ 35 * m ^ 3 := by
    have h1 := list_sum_le_lem_6 _ aux_decl_877 (fun r => c * (3 * aux_decl_877 (r.K T.o))) T.rules h_step_39066
    have h2 : (T.rules.map fun r => c * (3 * aux_decl_877 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((aux_sym_4681 T s).map aux_decl_877).sum ≤ c * 3 * (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨aux_sym_3246 x hx, (list_sum_le_lem_2 _ _ (List.mem_map_of_mem hx)).trans h_step_25190⟩, h_step_25190, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ aux_sym_4681 T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end aux_sym_5167.E.AuxNs3967.aux_sym_8188
