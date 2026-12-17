import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable
open scoped Classical

namespace MvpolyAlgHomNs9

theorem aux_le_lem_1871 {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  refine le_trans (b := Nat.pair a' b) ?_ ?_
  · rcases ha.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases hb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right a' h).le

theorem aux_lem_423 (aux_sym_5538 : RingHomStruct3) {r m n N N' : ℕ} {x : ℕ → ℂ} (h : N ≤ N') (hp : AuxNs11 r x m n N) :
    AuxNs11 r x m n N' := by
  obtain ⟨f, hf, hb⟩ := hp
  exact ⟨f, hf, fun i hi j hj l hl => (hb i hi j hj l hl).imp_right (aux_sym_5538.mono h)⟩

theorem of_subfield_complex_lem_11 (aux_sym_2321 : aux_decl_904) (aux_sym_5273 : algHomDef_211) (aux_sym_10803 : AuxNs122) {E : List AuxNs44} {r n N : ℕ}
    (H : ∀ (L : Subfield ℂ) (τ : ℂ), AuxNs6291.AuxNs311 L τ → ∀ x, Proj E r x → aux_sym_4546 r x →
      aux_decl_389 L τ (fun i : Fin r => x (2 * i + 1)) ≤ aux_decl_389 L τ fun i : Fin r => x (2 * i)) : ¬complexListDef_7 E r n N := by
  rintro ⟨γ, p, -, ⟨t0, aux_sym_9449⟩, aux_sym_3246⟩
  obtain ⟨τ, -, hτ⟩ := aux_sym_2321.avoid ℕ γ ∅ Set.countable_empty
  have aux_sym_8036 : p.val (aux_decl_83 τ γ) ≠ 0 := fun h0 => hτ ((aux_sym_2321.relation γ τ).2 ⟨p, h0, t0, aux_sym_9449⟩)
  obtain ⟨x, hpx, h_step_13788, hnx⟩ := aux_sym_3246 τ aux_sym_8036
  obtain ⟨L, hB, hγ⟩ := aux_sym_10803 γ τ hτ
  have e : (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) = γ := funext fun i => rfl
  have h_step_40561 : auxDef_55 r x n N (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) τ := by
    rw [e]
    exact hnx
  exact absurd (H L τ hB x hpx h_step_13788) (not_le.2 (aux_sym_5273 L ℂ τ hB r n N x _ h_step_13788 h_step_40561))

end MvpolyAlgHomNs9

open MvpolyAlgHomNs9 in
theorem aux_sym_7214 : auxDef_2540 := by
  intro T aux_sym_2321 SL C aux_sym_4141 aux_sym_5538 aux_sym_5273 aux_sym_10803 aux_sym_5919 Ei
  let S : (List AuxNs44 × ℕ × ℕ) × ℕ → (ℕ → ℂ) → Prop := fun q x => ¬Proj q.1.1 q.1.2.1 x ∨ ¬aux_sym_4546 q.1.2.1 x ∨
    AuxNs11 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 ∨
      complexListDef_7 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2
  have pE : Primrec fun q : (List AuxNs44 × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have pr : Primrec fun q : (List AuxNs44 × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pm : Primrec fun q : (List AuxNs44 × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have aux_sym_2030 : Primrec fun q : (List AuxNs44 × ℕ × ℕ) × ℕ => (Nat.unpair q.2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have aux_sym_1137 : Primrec fun q : (List AuxNs44 × ℕ × ℕ) × ℕ => (Nat.unpair q.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have aux_sym_6589 : Computable fun p : ((List AuxNs44 × ℕ × ℕ) × ℕ) × ℕ => p.2 := Computable.snd
  have h1 : AuxNs344 fun (q : (List AuxNs44 × ℕ × ℕ) × ℕ) x => Proj q.1.1 q.1.2.1 x :=
    T.fld_2339.comp aux_sym_5919.proj (v := fun p : ((List AuxNs44 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List AuxNs44 × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (Primrec.pair pE pr).to_comp aux_sym_6589
  have h2 : AuxNs344 fun (q : (List AuxNs44 × ℕ × ℕ) × ℕ) x => aux_sym_4546 q.1.2.1 x :=
    T.fld_2339.comp aux_sym_5919.aux_sym_4525 (v := fun p : ((List AuxNs44 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List AuxNs44 × ℕ × ℕ) × ℕ => q.1.2.1) pr.to_comp aux_sym_6589
  have h3 : AuxNs344 fun (q : (List AuxNs44 × ℕ × ℕ) × ℕ) x =>
      AuxNs11 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.fld_2339.comp aux_sym_5919.pos (v := fun p : ((List AuxNs44 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List AuxNs44 × ℕ × ℕ) × ℕ =>
      (q.1.2.1, q.1.2.2, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pr (Primrec.pair pm (Primrec.pair aux_sym_2030 aux_sym_1137))).to_comp aux_sym_6589
  have h4 : AuxNs344 fun (q : (List AuxNs44 × ℕ × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      complexListDef_7 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.fld_2339.comp aux_sym_5919.list_fld (v := fun p : ((List AuxNs44 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List AuxNs44 × ℕ × ℕ) × ℕ =>
      (q.1.1, q.1.2.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pE (Primrec.pair pr (Primrec.pair aux_sym_2030 aux_sym_1137))).to_comp aux_sym_6589
  have hS : AuxNs344 S :=
    T.fld_2339.or (C _ _ h1) (T.fld_2339.or (C _ _ h2) (T.fld_2339.or h3 h4))
  have h_step_25190 : ∀ a x, ∃ c, S (a, c) x := by
    intro a x
    by_cases hp : Proj a.1 a.2.1 x
    · by_cases hl : aux_sym_4546 a.2.1 x
      · obtain ⟨n, N, h⟩ := Ei a.1 a.2.1 a.2.2 x hp hl
        refine ⟨Nat.pair n N, Or.inr (Or.inr ?_)⟩
        simp only [Nat.unpair_pair]
        exact h
      · exact ⟨0, Or.inr (Or.inl hl)⟩
    · exact ⟨0, Or.inl hp⟩
  obtain ⟨aux_sym_3759, aux_sym_6804, h_step_49996⟩ := aux_sym_4141 (List AuxNs44 × ℕ × ℕ) S hS h_step_25190
  let aux_sym_10678 : ℕ → ℕ := fun k => ((decode₂ (List AuxNs44 × ℕ × ℕ) k).map aux_sym_3759).getD 0
  have hN1 : Computable aux_sym_10678 :=
    Computable.option_getD (Computable.option_map Primrec.decode₂.to_comp (aux_sym_6804.comp Computable.snd).to₂)
      (Computable.const 0)
  let G : ℕ → ℕ := fun b => Nat.pair b (Nat.pair b b)
  have hG : Computable G :=
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)).to_comp
  let W : ℕ → ℕ := fun b => ∑ i ∈ Finset.range (G b + 1), aux_sym_10678 i
  have hW : Computable W := (computable_finset_mem_lem_4 hN1).comp hG
  have hbound : ∀ (E : List AuxNs44) (r m : ℕ), aux_sym_3759 (E, r, m) ≤ W (encode E + r + m) := by
    intro E r m
    have hk : encode (E, r, m) ≤ G (encode E + r + m) := by
      simp only [Encodable.encode_prod_val, Encodable.encode_nat, G]
      exact aux_le_lem_1871 (by omega) (aux_le_lem_1871 (by omega) (by omega))
    have h1 : aux_sym_10678 (encode (E, r, m)) = aux_sym_3759 (E, r, m) := by
      show ((decode₂ (List AuxNs44 × ℕ × ℕ) (encode (E, r, m))).map aux_sym_3759).getD 0 = aux_sym_3759 (E, r, m)
      rw [Encodable.encodek₂]
      rfl
    rw [← h1]
    exact Finset.single_le_sum (f := aux_sym_10678) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨W, AuxNs5212.of_computable_lem_20 hW, fun E r m H x hp hl => ?_⟩
  obtain ⟨c, hc, hs⟩ := h_step_49996 (E, r, m) x
  rcases hs with h | h | h | h
  · exact absurd hp h
  · exact absurd hl h
  · exact ⟨(Nat.unpair c).1, aux_lem_423 aux_sym_5538 ((Nat.unpair_right_le c).trans (hc.trans (hbound E r m))) h⟩
  · exact absurd h (of_subfield_complex_lem_11 aux_sym_2321 aux_sym_5273 aux_sym_10803 H)

end aux_sym_5167.aux_sym_7037
