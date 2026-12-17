module
public import Proofs.Finset.FinsetCardCoeff

@[expose] public section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open AuxNs5437

theorem card_lem_10 (hacyc : finsetCardDef_7.{u}) (hdiff : finsetDef_452.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : AuxNs5437 ι B) (q : ℕ) (m : ℤ)
    (h_step_50472 : ∀ l, C.twist q l < m + Fintype.card ι) :
    C.finsetDef_41 q (Fintype.card ι) m := by
  intro c e hc hhom _ _
  have aux_sym_6647 : finsetCardSumDef_6 c = 0 := by
    funext J
    by_contra aux_sym_5952
    have := ((hdiff ι B _ _ (C.aux_decl_169 q m) c).1 hc).card_eq J (by simpa using aux_sym_5952)
    have := J.card_le_univ
    omega
  obtain ⟨b, hb, h_step_29025, hbc⟩ := hacyc ι B _ (Fintype.card ι) (C.aux_decl_169 q m) c hc hhom aux_sym_6647
    (fun _ l => by simp only [aux_decl_169]; linarith [h_step_50472 l])
  refine ⟨b, 0, hb, h_step_29025, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hbc, matrixFinsetDef_11]

theorem aux_lem_14501 (aux_sym_5024 : cardDef_22.{u}) (hacyc : finsetCardDef_7.{u})
    (hdiff : finsetDef_452.{u}) : cardDef_68.{u} := by
  intro ι B _ _ _ _ C n m d₀ hn hex h_step_50472
  have key : ∀ s k, k + s = Fintype.card ι - n → C.finsetDef_41 k (n + k) m := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hk' : n + k = Fintype.card ι := by omega
      rw [hk']
      subst hk
      exact card_lem_10 hacyc hdiff C _ m (by simpa using h_step_50472)
    | succ s ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      exact aux_sym_5024 ι B C k (n + k) m d₀ (by omega) (fun h => hex k (by omega))
        (by simpa [Nat.add_assoc] using h1)
  simpa using key (Fintype.card ι - n) 0 (by omega)

theorem card_le_lem_22 {ι B : Type u} [Fintype ι] [CommRing B] (C : AuxNs5437 ι B) :
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ q ≤ Fintype.card ι, ∀ l, C.twist q l < m + Fintype.card ι := by
  refine ⟨(∑ q ∈ Finset.range (Fintype.card ι + 1), ∑ l, |C.twist q l|) + 1 - Fintype.card ι,
    fun m hm q hq l => ?_⟩
  have h1 : |C.twist q l| ≤ ∑ l', |C.twist q l'| :=
    Finset.single_le_sum (f := fun l' => |C.twist q l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h2 : ∑ l', |C.twist q l'| ≤
      ∑ q' ∈ Finset.range (Fintype.card ι + 1), ∑ l', |C.twist q' l'| :=
    Finset.single_le_sum (f := fun q' => ∑ l', |C.twist q' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (C.twist q l)]

theorem aux_lem_14442 (h : cardDef_68.{u}) : cardDef_41.{u} := by
  intro ι B _ _ _ _ C d₀ hex
  obtain ⟨n₀, hn₀⟩ := card_le_lem_22 C
  exact ⟨n₀, fun m hm n hn => h ι B C n m d₀ hn (fun j hj => hex j (by omega))
    (hn₀ m hm _ (Nat.sub_le _ _))⟩

theorem aux_lem_28053 (h : cardDef_68.{u}) : ringHomCardDef_2.{u} := by
  intro ι B _ _ _ _ C
  obtain ⟨n₀, hn₀⟩ := card_le_lem_22 C
  exact ⟨n₀, fun B' _ φ d₀ hex m hm n hn => h ι B' (C.aux_sym_125 φ) n m d₀ hn
    (fun j hj => hex j (by omega)) (hn₀ m hm _ (Nat.sub_le _ _))⟩

end aux_sym_5167.aux_sym_6953.AuxNs41
