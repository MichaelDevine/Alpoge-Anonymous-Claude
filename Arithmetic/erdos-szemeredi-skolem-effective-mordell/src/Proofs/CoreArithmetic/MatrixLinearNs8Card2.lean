module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticStruct524

@[expose] public section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MatrixLinearNs2248

theorem card_prop_lem_2 (hacyc : CardStruct14.{u}) (hdiff : CoreArithmeticStruct524.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : MatrixLinearNs2248 ι B) (q : ℕ) (m : ℤ)
    (h_step_hyp_57022 : ∀ l, C.twist q l < m + Fintype.card ι) :
    C.IsMatrixLinearExistsPred28 q (Fintype.card ι) m := by
  intro c e hc hhom _ _
  have witt_subspace_eq_zero_lem_174 : IsCardSumLtPred c = 0 := by
    funext J
    by_contra matrix_eq_zero_lem_168
    have := ((hdiff ι B _ _ (C.mvpolyPolySubmoduleDef q m) c).1 hc).card_eq J (by simpa using matrix_eq_zero_lem_168)
    have := J.card_le_univ
    omega
  obtain ⟨b, hb, h_tendsto_hyp_68, hbc⟩ := hacyc ι B _ (Fintype.card ι) (C.mvpolyPolySubmoduleDef q m) c hc hhom witt_subspace_eq_zero_lem_174
    (fun _ l => by simp only [mvpolyPolySubmoduleDef]; linarith [h_step_hyp_57022 l])
  refine ⟨b, 0, hb, h_tendsto_hyp_68, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hbc, matrixLinearDef_1014]

theorem core_arithmetic_prop_lem_1708 (core_arithmetic_exists_lem_630 : CardStruct16.{u}) (hacyc : CardStruct14.{u})
    (hdiff : CoreArithmeticStruct524.{u}) : CardStruct58.{u} := by
  intro ι B _ _ _ _ C n m d₀ hn hex h_step_hyp_57022
  have key : ∀ s k, k + s = Fintype.card ι - n → C.IsMatrixLinearExistsPred28 k (n + k) m := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hk' : n + k = Fintype.card ι := by omega
      rw [hk']
      subst hk
      exact card_prop_lem_2 hacyc hdiff C _ m (by simpa using h_step_hyp_57022)
    | succ s ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      exact core_arithmetic_exists_lem_630 ι B C k (n + k) m d₀ (by omega) (fun h => hex k (by omega))
        (by simpa [Nat.add_assoc] using h1)
  simpa using key (Fintype.card ι - n) 0 (by omega)

theorem card_le_lem_44 {ι B : Type u} [Fintype ι] [CommRing B] (C : MatrixLinearNs2248 ι B) :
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

theorem core_arithmetic_eq_lem_11138 (h : CardStruct58.{u}) : CardStruct36.{u} := by
  intro ι B _ _ _ _ C d₀ hex
  obtain ⟨n₀, hn₀⟩ := card_le_lem_44 C
  exact ⟨n₀, fun m hm n hn => h ι B C n m d₀ hn (fun j hj => hex j (by omega))
    (hn₀ m hm _ (Nat.sub_le _ _))⟩

theorem core_arithmetic_eq_lem_21720 (h : CardStruct58.{u}) : CardStruct62.{u} := by
  intro ι B _ _ _ _ C
  obtain ⟨n₀, hn₀⟩ := card_le_lem_44 C
  exact ⟨n₀, fun B' _ φ d₀ hex m hm n hn => h ι B' (C.injDef φ) n m d₀ hn
    (fun j hj => hex j (by omega)) (hn₀ m hm _ (Nat.sub_le _ _))⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs8
