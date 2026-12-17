import Proofs.Polynomial.PolyIdealLocalRingLt

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing PolyLocalRingNs PolyIdealNs4

theorem LocalRingAlgHomNs3.aux_lem_30699 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [aux_sym_6047 K L] (o : aux_sym_360 K L)
    (A : Finset (aux_sym_360 K L)) : ∃ x : L, x ≠ 0 ∧ ∀ Q ≠ o, Q.1 x ≤ 1 ∧ (Q ∈ A → Q.1 x < 1) := by
  classical
  set D : aux_sym_4569 K L := Finsupp.single o ((aux_sym_2928 K L : ℤ) + A.card) - ∑ Q ∈ A, aux_sym_283 Q with hD
  have := aux_sym_2536 D
  have d : D.degree = aux_sym_2928 K L := by simp [hD]
  obtain ⟨x, hx, x0⟩ := aux_lem_24751 (D := D) (by omega)
  refine ⟨x, x0, fun Q ne => ?_⟩
  have e : D Q = -if Q ∈ A then 1 else 0 := by simp [hD, ne, Finsupp.single_apply]
  have := exp_iff_lem_10.1 hx Q
  rw [e] at this
  refine ⟨this.trans ?_, fun a => this.trans_lt ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; split_ifs <;> omega
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp, ite_eq_left a]; omega

theorem aux_lem_6873 (h : AuxStruct33) : auxDef_107 := by
  classical
  intro K L _ _ _ _ _ _ W hW f hf S sub ⟨V₁, h₁⟩ cl
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have fin := (h.closure K L W hW f hf).1.subset (Set.sdiff_subset (t := S))
  have : ∀ V : AuxNs5 L W, ∃ P Q, aux_decl_367 W f (aux_sym_4787 W Q) = AuxNs364.aux_decl_367 ⟨V, P⟩ f := fun V => by
    obtain ⟨_, -⟩ := hV V
    obtain ⟨t, ht, -⟩ := aux_sym_6047.ex (k := ResidueField W) (F := V.auxDef_206)
    obtain ⟨P, -⟩ := aux_lem_24872 ht
    exact ⟨P, (h.fld_1107 K L W hW f hf _ (hb ⟨V, P⟩).1 ((hb ⟨V, P⟩).2 f).1).2.1⟩
  choose P Q e using this
  refine sub.antisymm (Set.sdiff_eq_empty.1 (by_contra fun ne => ?_))
  obtain ⟨x, x0, hx⟩ := LocalRingAlgHomNs3.aux_lem_30699 (Q V₁) (fin.toFinset.image Q)
  obtain ⟨a, a0, ⟨V, aux_sym_6617, ev⟩, ha⟩ := aux_sym_226 fin (Set.nonempty_iff_ne_empty.2 ne) x0 fun V => (hV V).2.1 _
  obtain ⟨_, -⟩ := hV V
  have val : ∀ R : aux_sym_360 K L, R.1 (x / algebraMap K L a) = R.1 x := fun R => by rw [map_div₀, R.2.2 a a0, div_one]
  have off : ∀ p R, aux_decl_367 W f (aux_sym_4787 W R) = AuxNs364.aux_decl_367 ⟨V, p⟩ f → R ≠ Q V₁ := fun p R c d =>
    aux_sym_6617.2 (cl ⟨V₁, P V₁⟩ ⟨V, p⟩ h₁ aux_sym_6617.1 ((e V₁).symm.trans (d ▸ c)))
  have reg : ∀ p, x / algebraMap K L a ∈ AuxNs364.aux_decl_367 ⟨V, p⟩ f := fun p =>
    h.locality K L W hW f hf _ (hb ⟨V, p⟩).1 ((hb ⟨V, p⟩).2 f).1 _
      (fun b m c => ha _ ⟨m, fun s => aux_sym_6617.2 (cl b ⟨V, p⟩ s aux_sym_6617.1 c)⟩) fun R c => val R ▸ (hx R (off p R c)).1
  have z : (Q V).1 (x / algebraMap K L a) < 1 := val _ ▸ (hx _ (off _ _ (e V))).2
    (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 aux_sym_6617))
  have l := (((aux_iff_lem_1757 (hQ (Q V)).1 (hb ⟨V, P V⟩).1).1 (e V)) _ ((e V).ge (reg _))).2
    (((hQ (Q V)).2 _).2.2.2 ⟨z.le, by rw [((Q V).aux_iff_lem_914 z.le).2 z, map_zero]; exact zero_lt_one⟩)
  obtain ⟨p, hp⟩ := aux_lem_24872 (aux_lem_13161 (P V) (V.aux_iff_lem_786.2 (by
    rw [map_div₀, ev, div_self (by simpa using a0)])) (((hb ⟨V, P V⟩).2 _).2.2.1 l).2.ne)
  exact hp (((hb ⟨V, p⟩).2 _).2.1.1 (aux_lem_1651 (hb ⟨V, p⟩).1 (reg p))).2

end aux_sym_5167.AuxNs99
