import Proofs.Computability.ComputableListEvalEq

namespace aux_sym_9224.AuxNs3466

set_option linter.unusedSimpArgs false in
theorem aux_lem_277 {aux_sym_3354 : ℕ → aux_sym_7387} {φ : aux_sym_7387} {τ : U → Prop}
    (h : ∀ k, aux_sym_995 (fun n => (aux_sym_3354 n).aux_sym_293) φ.aux_sym_293 k → aux_sym_305 τ k) :
    ∃ (Ω : Type) (_ : Field Ω) (P O : Set Ω), (∀ n v, (aux_sym_3354 n).AuxNs1608 P O v) ∧
      ¬ φ.AuxNs1608 P O fun _ => 0 := by
  have : Nonempty aux_sym_170 := ⟨.nat 0⟩
  have : Nonempty aux_sym_7387 := ⟨φ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := aux_sym_9434.1 h
  simp only [aux_sym_8969, listDef_94, computableListDef_8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iff_of_list_lem_7, aux_iff_lem_901, aux_iff_lem_1344, aux_iff_lem_1489, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_1305, aux_decl_182, aux_decl_330, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, forall_and, forall_const] at h1 h2 h3
  obtain ⟨e1, e2, aux_sym_7858, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830, aux_sym_10713, h_step_47472, h_step_25970⟩ := h1
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, aux_sym_1493, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := h2
  obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712⟩ := h3
  let S : Setoid ℕ := ⟨fun x y => τ (Q x y), e1, e2 _ _, aux_sym_7858 _ _ _⟩
  let Ω := Quotient S
  let ι : ℕ → Ω := Quotient.mk S
  have q : ∀ x y, ι x = ι y ↔ τ (Q x y) := fun x y => Quotient.eq
  let _ : Add Ω := ⟨Quotient.map₂ A fun _ _ h _ _ h' => c1 _ _ _ _ h h'⟩
  let _ : Mul Ω := ⟨Quotient.map₂ M fun _ _ h _ _ h' => c2 _ _ _ _ h h'⟩
  let _ : Neg Ω := ⟨Quotient.map N fun _ _ h => aux_sym_10146 _ _ h⟩
  let _ : Inv Ω := ⟨Quotient.map I fun _ _ h => aux_sym_10046 _ _ h⟩
  let _ : Zero Ω := ⟨ι Z⟩
  let _ : One Ω := ⟨ι E⟩
  let _ : Field Ω := Field.ofMinimalAxioms Ω
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (r1 a b c))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (r2 a))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (aux_sym_1252 a))
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (aux_sym_8663 a b c))
    (fun a b => Quotient.inductionOn₂ a b fun a b => (q _ _).2 (aux_sym_1726 a b))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (aux_sym_9842 a))
    (fun a => Quotient.inductionOn a fun a h => (q _ _).2 (aux_sym_6830 a fun h' => h ((q _ _).2 h')))
    ((q _ _).2 aux_sym_10713)
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (h_step_47472 a b c))
    ⟨ι Z, ι E, fun h => h_step_25970 ((q _ _).1 h)⟩
  have hn : ∀ n e, ι (aux_sym_241 0 (aux_sym_170.nat n).aux_sym_293 e) = (n : Ω) := by
    intro n e
    induction n with
    | zero => exact ((q _ _).2 (t2 e)).trans Nat.cast_zero.symm
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      exact (q _ _).2 (aux_sym_9222 n e)
  have ht : ∀ (s : aux_sym_170) e, ι (aux_sym_241 0 s.aux_sym_293 e) = s.eval (aux_decl_410 ι e) := by
    intro s e
    induction s with
    | var i => exact (q _ _).2 (t1 i e)
    | nat n => exact hn n e
    | add a b ha hb =>
      rw [aux_sym_170.eval, ← ha, ← hb]
      exact (q _ _).2 (aux_sym_8421 a b e)
    | mul a b ha hb =>
      rw [aux_sym_170.eval, ← ha, ← hb]
      exact (q _ _).2 (aux_sym_9739 a b e)
    | neg a ha =>
      rw [aux_sym_170.eval, ← ha]
      exact (q _ _).2 (aux_sym_7625 a e)
    | inv a ha =>
      rw [aux_sym_170.eval, ← ha]
      exact (q _ _).2 (aux_sym_1493 a e)
  let P : Set Ω := ι '' {x | τ (AuxNs3229 x)}
  let O : Set Ω := ι '' {x | τ (auxDef_1976 x)}
  have p : ∀ x, ι x ∈ P ↔ τ (AuxNs3229 x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => aux_sym_4544 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have o : ∀ x, ι x ∈ O ↔ τ (auxDef_1976 x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => aux_sym_6327 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have hf : ∀ (ψ : aux_sym_7387) e, τ (ψ.aux_sym_293, e) ↔ ψ.AuxNs1608 P O (aux_decl_410 ι e) := by
    intro ψ
    induction ψ with
    | eq a b =>
      intro e
      rw [aux_sym_7387.AuxNs1608, ← ht, ← ht, q]
      exact ⟨aux_sym_8407 a b e, aux_sym_6691 a b e⟩
    | base a =>
      intro e
      rw [aux_sym_7387.AuxNs1608, ← ht, p]
      exact ⟨aux_sym_5404 a e, aux_sym_9087 a e⟩
    | int a =>
      intro e
      rw [aux_sym_7387.AuxNs1608, ← ht, o]
      exact ⟨aux_sym_7089 a e, aux_sym_4226 a e⟩
    | not a ha =>
      intro e
      rw [aux_sym_7387.AuxNs1608, ← ha]
      exact ⟨g1 a e, g2 a e⟩
    | and a b ha hb =>
      intro e
      rw [aux_sym_7387.AuxNs1608, ← ha, ← hb]
      exact ⟨fun h => ⟨aux_sym_8244 a b e h, aux_sym_10718 a b e h⟩, fun h => aux_sym_1654 a b e h.1 h.2⟩
    | ex a ha =>
      intro e
      refine ⟨fun h => ⟨_, aux_eq_lem_1937 ι _ e ▸ (ha _).1 (aux_sym_421 a e h)⟩, fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      exact aux_sym_4651 a x e ((ha (x :: e.1, e.2)).2 (aux_eq_lem_1937 ι x e ▸ hx))
    | aux_sym_9758 l a ha =>
      intro e
      rw [aux_sym_7387.AuxNs1608, ← eq_of_list_lem_73, ← ha]
      exact ⟨aux_sym_9160 a l e, aux_sym_712 a l e⟩
  refine ⟨Ω, inferInstance, P, O, fun n v => ?_, fun h => h5 ((hf φ _).2 h)⟩
  choose u hu using fun i => Quotient.exists_rep (v i)
  refine (aux_iff_lem_1571 _ fun i hi => ?_).1
    ((hf _ _).1 (h4 n ((List.range ((aux_sym_3354 n).aux_sym_293 + 1)).map u, 0)))
  rw [aux_decl_410, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simpa using hu i

theorem valid {aux_sym_3354 : ℕ × ℕ → aux_sym_7387} (h : Computable fun x => (aux_sym_3354 x).aux_sym_293) :
    REPred fun x : ℕ × ℕ => ∃ φ : aux_sym_7387, φ.aux_sym_293 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (aux_sym_3354 (x.1, n)).AuxNs1608 P O v) → φ.AuxNs1608 P O fun _ => 0 := by
  refine (AuxNs3469.aux_lem_24742 (aux_sym_7783.aux_lem_18339 aux_eq_lem_6239 Computable.snd).to_re (exists_of_list_lem_3
    (C := fun x : ℕ × ℕ => aux_sym_995 (fun n => (aux_sym_3354 (x.1, n)).aux_sym_293) x.2) (list_of_computable_lem h))).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨φ, e⟩, h1⟩
    refine ⟨φ, e, fun Ω _ P O h2 => by_contra fun h3 => h1 ?_⟩
    rw [← e]
    exact sound P O h2 h3
  · rintro ⟨φ, e, h1⟩
    refine ⟨⟨φ, e⟩, ?_⟩
    rw [← e]
    rintro ⟨τ, h2⟩
    obtain ⟨Ω, _, P, O, h3, h4⟩ := aux_lem_277 h2
    exact h4 (h1 Ω P O h3)

end aux_sym_9224.AuxNs3466

namespace aux_sym_9224

theorem aux_eq_lem_12833 : ComputablePred fun c : ℕ => ∃ φ : aux_sym_7387, φ.aux_sym_293 = c := by
  exact AuxNs3466.aux_eq_lem_6239

theorem aux_injective_lem_237 : Function.Injective aux_sym_7387.aux_sym_293 := by
  exact fun _ _ => aux_sym_7387.aux_lem_21362

theorem eq_of_computable_lem {aux_sym_3354 : ℕ × ℕ → aux_sym_7387} (h : Computable fun x => (aux_sym_3354 x).aux_sym_293) :
    REPred fun x : ℕ × ℕ => ∃ φ : aux_sym_7387, φ.aux_sym_293 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (aux_sym_3354 (x.1, n)).AuxNs1608 P O v) → φ.AuxNs1608 P O fun _ => 0 := by
  exact AuxNs3466.valid h

end aux_sym_9224
