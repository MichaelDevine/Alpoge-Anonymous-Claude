import Proofs.Computability.ComputableList
import Proofs.Computability.AlgHomPrimeComputable

namespace aux_sym_9224.AuxNs3466

theorem aux_lem_4175 {b t b' t' : ℕ} {e e' : aux_sym_6649} (h : aux_sym_241 b t e = aux_sym_241 b' t' e') :
    b = b' ∧ t = t' ∧ e = e' := by
  simp only [aux_sym_241, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
  exact ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩

theorem aux_lt_lem_1208 (b t : ℕ) (e : aux_sym_6649) (i : ℕ) : e.1.getD i e.2 < aux_sym_241 b t e := by
  refine Nat.lt_succ_of_le (le_trans ?_ (Nat.right_le_pair _ _))
  by_cases h : i < e.1.length
  · refine le_trans ?_ ((AuxNs6566.computable_le_of_list_lem e.1 i).trans (Nat.left_le_pair _ _))
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact Nat.right_le_pair _ _

variable {Ω : Type} [Field Ω] (P O : Set Ω)

theorem aux_lem_16876 : ∃ ι : ℕ → Ω, (∀ (s : aux_sym_170) e, ι (aux_sym_241 0 s.aux_sym_293 e) = s.eval (aux_decl_410 ι e)) ∧
    ∀ (φ : aux_sym_7387) e, (∃ x, φ.AuxNs1608 P O fun i => Nat.casesOn i x (aux_decl_410 ι e)) →
      φ.AuxNs1608 P O fun i => Nat.casesOn i (ι (aux_sym_241 1 φ.aux_sym_293 e)) (aux_decl_410 ι e) := by
  classical
  have : Inhabited Ω := ⟨0⟩
  obtain ⟨ι, h⟩ := aux_eq_lem_3895 (X := Ω) (fun n f =>
    if h : ∃ y : aux_sym_170 × aux_sym_6649, n = aux_sym_241 0 y.1.aux_sym_293 y.2 then h.choose.1.eval (aux_decl_410 f h.choose.2) else
    if h : ∃ y : aux_sym_7387 × aux_sym_6649, n = aux_sym_241 1 y.1.aux_sym_293 y.2 then Classical.epsilon fun x =>
      h.choose.1.AuxNs1608 P O fun i => Nat.casesOn i x (aux_decl_410 f h.choose.2) else 0) (by
      intro n f g H
      have key : ∀ b t e, n = aux_sym_241 b t e → aux_decl_410 f e = aux_decl_410 g e := fun b t e hn =>
        funext fun i => H _ (hn ▸ aux_lt_lem_1208 b t e i)
      split_ifs with h1 h2
      · rw [key _ _ _ h1.choose_spec]
      · rw [key _ _ _ h2.choose_spec]
      · rfl)
  refine ⟨ι, fun s e => ?_, fun φ e H => ?_⟩
  · have h1 : ∃ y : aux_sym_170 × aux_sym_6649, aux_sym_241 0 s.aux_sym_293 e = aux_sym_241 0 y.1.aux_sym_293 y.2 := ⟨(s, e), rfl⟩
    obtain ⟨-, a, b⟩ := aux_lem_4175 h1.choose_spec
    rw [h, dif_pos h1, ← b, ← aux_sym_170.aux_lem_21362 a]
  · have h1 : ∃ y : aux_sym_7387 × aux_sym_6649, aux_sym_241 1 φ.aux_sym_293 e = aux_sym_241 1 y.1.aux_sym_293 y.2 := ⟨(φ, e), rfl⟩
    obtain ⟨-, a, b⟩ := aux_lem_4175 h1.choose_spec
    rw [h (aux_sym_241 1 φ.aux_sym_293 e), dif_neg fun ⟨_, h2⟩ => one_ne_zero (aux_lem_4175 h2).1, dif_pos h1, ← b,
      ← aux_sym_7387.aux_lem_21362 a]
    exact Classical.epsilon_spec H

set_option linter.unusedSimpArgs false in
theorem sound {aux_sym_3354 : ℕ → aux_sym_7387} {φ : aux_sym_7387} (h1 : ∀ n v, (aux_sym_3354 n).AuxNs1608 P O v)
    (h2 : ¬ φ.AuxNs1608 P O fun _ => 0) :
    ∃ τ, ∀ k, aux_sym_995 (fun n => (aux_sym_3354 n).aux_sym_293) φ.aux_sym_293 k → aux_sym_305 τ k := by
  obtain ⟨ι, a, b⟩ := aux_lem_16876 P O
  let τ : U → Prop := fun u => ∃ ψ : aux_sym_7387, ψ.aux_sym_293 = u.1 ∧ ψ.AuxNs1608 P O (aux_decl_410 ι u.2)
  have t : ∀ (ψ : aux_sym_7387) e, τ (ψ.aux_sym_293, e) ↔ ψ.AuxNs1608 P O (aux_decl_410 ι e) := fun ψ e =>
    ⟨fun ⟨_, h, h'⟩ => aux_sym_7387.aux_lem_21362 h ▸ h', fun h => ⟨ψ, rfl, h⟩⟩
  have q : ∀ x y, τ (Q x y) ↔ ι x = ι y := fun x y => t _ _
  have p : ∀ x, τ (AuxNs3229 x) ↔ ι x ∈ P := fun x => t _ _
  have o : ∀ x, τ (auxDef_1976 x) ↔ ι x ∈ O := fun x => t _ _
  have a1 : ∀ x y, ι (A x y) = ι x + ι y := fun x y => a _ _
  have a2 : ∀ x y, ι (M x y) = ι x * ι y := fun x y => a _ _
  have a3 : ∀ x, ι (N x) = -ι x := fun x => a _ _
  have aux_sym_6438 : ∀ x, ι (I x) = (ι x)⁻¹ := fun x => a _ _
  have aux_sym_6135 : ι Z = 0 := (a _ _).trans Nat.cast_zero
  have aux_sym_1912 : ι E = 1 := (a _ _).trans Nat.cast_one
  refine ⟨τ, aux_sym_9434.2 ⟨fun x y z w => ?_, fun s s' x e => ?_, fun ψ χ x l e => ?_,
    fun n e => (t _ _).2 (h1 n _), fun h => h2 ?_⟩⟩
  · simp only [aux_sym_8969, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iff_of_list_lem_7, aux_iff_lem_901, aux_iff_lem_1344, aux_iff_lem_1489, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_1305, aux_decl_182, aux_decl_330, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, q, p, o, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [listDef_94, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iff_of_list_lem_7, aux_iff_lem_901, aux_iff_lem_1344, aux_iff_lem_1489, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_1305, aux_decl_182, aux_decl_330, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, q, p, o, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a, t,
      aux_sym_170.eval, aux_sym_7387.AuxNs1608]
    simp [aux_decl_410]
  · simp only [computableListDef_8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iff_of_list_lem_7, aux_iff_lem_901, aux_iff_lem_1344, aux_iff_lem_1489, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_1305, aux_decl_182, aux_decl_330, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, t, aux_sym_7387.AuxNs1608, aux_eq_lem_1937, eq_of_list_lem_73]
    exact ⟨fun h h' => h h', fun h => h, fun h => h.1, fun h => h.2, fun h h' => ⟨h, h'⟩,
      fun h => ⟨_, h⟩, b ψ e, id, id⟩
  · have : aux_decl_410 ι ([], Z) = fun _ => 0 := funext fun _ => aux_sym_6135
    rwa [t, this] at h

end aux_sym_9224.AuxNs3466
