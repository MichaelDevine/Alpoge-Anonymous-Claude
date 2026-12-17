import Proofs.Valuation.ValuationAlgHomSubringEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section h_step_13717

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

def auxDef_10890 (n : ℕ) (y : K) : AuxNs84 L K :=
  AuxNs84.auxDef_165 fun P : aux_sym_9762 L K => -((n : ℤ) * min 0 (P.aux_sym_61 y))

theorem aux_eq_lem_13414 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) (n : ℕ) (P : aux_sym_9762 L K) :
    auxDef_10890 n y P = -((n : ℤ) * min 0 (P.aux_sym_61 y)) := by
  unfold auxDef_10890
  refine AuxNs84.aux_eq_lem_7444 _ ((hC.fld_2726 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem aux_iff_lem_1751 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ aux_sym_2217 L (auxDef_10890 n y) ↔ ∀ P : aux_sym_9762 L K, P.aux_decl_218 ((n : ℤ) * min 0 (P.aux_sym_61 y)) q := by
  rw [hC.aux_sym_3971 L K]
  simp only [aux_eq_lem_13414 hC hy, neg_neg]

theorem aux_subset_lem_5 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) :
    (aux_decl_448 L y).support ⊆ (hC.fld_2726 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, aux_sym_171 hC.fld_2726 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem aux_eq_lem_3638 (hC : AuxNs2638) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (auxDef_10890 n y : AuxNs84 L K).aux_sym_377 = n * (aux_decl_448 L y).aux_sym_5160 := by
  have hE : (auxDef_10890 n y : AuxNs84 L K).support ⊆ (hC.fld_2726 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, aux_eq_lem_13414 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (aux_subset_lem_5 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [aux_eq_lem_13414 hC hy, aux_sym_171 hC.fld_2726 hy]
  rcases le_total (P.aux_sym_61 y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem le_of_alg_hom_lem_48 (hC : AuxNs2638) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : aux_sym_9762 L K, Q.aux_sym_61 y < 0 ∧ 1 ≤ (aux_decl_448 L y).aux_sym_5160 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := aux_lem_24872 hC hy
  have hQ' : Q.aux_sym_61 y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset _ (aux_subset_lem_5 hC hy0) _ (fun _ _ => by simp)]
  have h_step_39029 : Q ∈ (hC.fld_2726 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(aux_decl_448 L y Q)) := by
        rw [aux_sym_171 hC.fld_2726 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(aux_decl_448 L y P))) (fun P _ => le_max_left _ _) h_step_39029

theorem mem_of_alg_hom_finset_lem (hC : AuxNs2638) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (aux_sym_9762 L K)) (hT : ∀ P ∈ T, P.aux_decl_218 0 y) (h : aux_sym_9762 L K → K) (hh : ∀ P : aux_sym_9762 L K, P.aux_decl_218 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.aux_decl_218 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : aux_sym_9762 L K, P.aux_decl_218 ((n : ℤ) * min 0 (P.aux_sym_61 y)) f := by
  obtain ⟨Q, hQ, -⟩ := le_of_alg_hom_lem_48 hC hy
  have h_step_49029 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.fld_2416 L K T Q h (fun _ => 1) h_step_49029
  refine ⟨f, (-(Q.aux_sym_61 f)).toNat, hf1, fun n hn P => ?_⟩
  have aux_sym_2099 : (n : ℤ) * min 0 (P.aux_sym_61 y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.aux_sym_61 y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.aux_sym_61 y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.aux_sym_61 f)).toNat ≤ n := hn
      omega
  · by_cases h_step_44540 : P ∈ T
    · have h1 : P.aux_decl_218 1 (f - h P) := hf1 P h_step_44540
      have h2 : P.aux_decl_218 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.aux_sym_3120 L K P 0 _ _ (P.aux_lem_27824 (by norm_num) h1) (hh P)
      exact P.aux_lem_27824 aux_sym_2099 h2
    · exact P.aux_lem_27824 aux_sym_2099 (hf2 P h_step_44540 hPQ)

theorem aux_eq_lem_13254 (hC : AuxNs2638) (P : aux_sym_9762 L K) {a a' : K} (ha : P.aux_decl_218 0 a) (ha' : P.aux_decl_218 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ha ha'

theorem aux_eq_lem_4598 (hC : AuxNs2638) (P : aux_sym_9762 L K) {a : K} (ha : P.aux_decl_218 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.aux_sym_1816 hC.fld_124 c) ha,
    P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]

end h_step_13717

theorem aux_lem_20608 : auxDef_5926 := by
  intro hC h_step_37741 h_step_51169 hRK aux_sym_7773 hDE h_step_30612 h_step_21301
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f B π hf hB
  haveI := S.pos
  have hK : V.AuxStruct41 b := hRK L Ω F b S V hb hV
  have hCK : V.ValuationPolyAlgHomStruct b f := aux_sym_7773 L Ω F b S V hb hV f hf
  have hgf : ∀ i, AuxNs4021 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => ((h_step_37741 L Ω F b hb (V.v i) f).2 (hgf i)).1
  have hnc : ∀ i (l : L), V.red i f ≠ algebraMap L (S.K i) l := fun i => ((hK.aux_sym_3533 i f).1 (hgf i)).2
  have aux_sym_706 : f ≠ 0 := by
    intro h
    exact hCK.aux_sym_1074 0 (by simp [h])
  have hfi : auxDef_269 b V.v f⁻¹ := by
    intro w
    constructor
    · intro hw
      have h := ((h_step_37741 L Ω F b hb w f⁻¹).2 hw).2.1
      rw [inv_inv] at h
      exact (hf w).1 h
    · rintro ⟨i, rfl⟩
      exact ((h_step_37741 L Ω F b hb (V.v i) f).2 (hgf i)).2.1
  have h_step_18108 : V.ValuationPolyAlgHomStruct b f⁻¹ := aux_sym_7773 L Ω F b S V hb hV f⁻¹ hfi
  have h_step_41242 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have h_step_9808 : ∀ β ∈ B, β.2.aux_decl_218 0 (V.red β.1 f) ∧ (π β).2.aux_decl_218 0 (V.red (π β).1 f) ∧ π β ∉ B :=
    fun β hβ => ⟨(hB β hβ).1.1, (hB β hβ).1.2.1, (hB β hβ).2⟩
  obtain ⟨n₀, hn₀⟩ := h_step_21301 L S (fun i => V.red i f) B π hnc h_step_9808
  have h_step_2030 : ∀ (n : ℕ) (a : F), a ∈ aux_sym_2217 Ω (auxDef_10890 n f) → (∀ i, V.v i a ≤ 1) →
      a ∈ V.A Ω f ∧ ∀ β : S.aux_sym_10325, β.2.aux_decl_218 ((n : ℤ) * min 0 (β.2.aux_sym_61 (V.red β.1 f))) (V.red β.1 a) := by
    intro n a ha hva
    have ha' := (aux_iff_lem_1751 hC aux_sym_706 n a).1 ha
    have hA : a ∈ V.A Ω f := by
      refine ⟨fun x hx => ?_, hva⟩
      rcases hx with h | h
      · exact absurd h aux_sym_706
      · have h' := ha' x
        rwa [min_eq_left h, mul_zero] at h'
    refine ⟨hA, fun β => ?_⟩
    have aux_sym_2099 : (n : ℤ) * min 0 (β.2.aux_sym_61 (V.red β.1 f)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
    by_cases hr : V.aux_sym_8954 f β
    · exact β.2.aux_lem_27824 aux_sym_2099 (hCK.reg a hA β hr)
    · have hr' := not_or.1 hr
      have h_step_15112 : V.red β.1 f ≠ 0 := hr'.1
      have hneg : β.2.aux_sym_61 (V.red β.1 f) < 0 := by
        have h := hr'.2
        omega
      have hmem : a * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
        refine ⟨fun x hx => ?_, fun i => ?_⟩
        · rcases eq_or_ne a 0 with h0 | h0
          · left
            simp [h0]
          · right
            have hxf : x.aux_sym_61 f ≤ 0 := by
              rcases hx with h | h
              · exact absurd (inv_eq_zero.1 h) aux_sym_706
              · rw [x.aux_eq_lem_15486 hC.aux_sym_7194 aux_sym_706] at h
                omega
            have hxa := ha' x
            rw [min_eq_right hxf] at hxa
            rcases hxa with h | h
            · exact absurd h h0
            · rw [hC.aux_sym_7194 Ω F x a _ h0 (pow_ne_zero _ (inv_ne_zero aux_sym_706)),
                x.aux_lem_108 hC.aux_sym_7194 (inv_ne_zero aux_sym_706), x.aux_eq_lem_15486 hC.aux_sym_7194 aux_sym_706]
              linarith
        · rw [map_mul, map_pow, h_step_41242 i, one_pow, mul_one]
          exact hva i
      have h_step_30317 : V.aux_sym_8954 f⁻¹ β := by
        unfold AuxStruct285.aux_sym_8954
        rw [hK.inv β.1 f (hvf β.1)]
        right
        rw [β.2.aux_eq_lem_15486 hC.aux_sym_7194 h_step_15112]
        omega
      have h1 := h_step_18108.reg _ hmem β h_step_30317
      unfold AuxStruct285.aux_sym_8954 at h1
      rw [hV.aux_sym_6601 β.1 a _ (hva β.1) (by rw [map_pow, h_step_41242, one_pow]),
        hK.pow β.1 _ n (le_of_eq (h_step_41242 β.1)), hK.inv β.1 f (hvf β.1)] at h1
      rcases eq_or_ne (V.red β.1 a) 0 with h0 | h0
      · exact Or.inl h0
      · right
        rcases h1 with h | h
        · exact absurd h (mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero h_step_15112)))
        · rw [hC.aux_sym_7194 L (S.K β.1) β.2 _ _ h0 (pow_ne_zero _ (inv_ne_zero h_step_15112)),
            β.2.aux_lem_108 hC.aux_sym_7194 (inv_ne_zero h_step_15112), β.2.aux_eq_lem_15486 hC.aux_sym_7194 h_step_15112] at h
          rw [min_eq_right hneg.le]
          linarith
  have hd := hDE L Ω F b S V hb hV f hf
  have h_step_27805 : ∀ n : ℕ, AuxNs420 b (valuationNnrealFinsetDef_2 V.v) (aux_sym_2217 Ω (auxDef_10890 n f)) := fun n =>
    h_step_51169 L Ω F b hb f S.ι V.v (hC.aux_sym_5160 Ω F f hCK.aux_sym_1074).1 hf _ (hC.fld_1753 Ω F _)
  obtain ⟨_, _, aux_sym_1538⟩ := le_of_alg_hom_lem_48 hC hCK.aux_sym_1074
  have hW : ∀ n : ℕ, 2 * aux_sym_2928 Ω F ≤ n →
      (finrank Ω (aux_sym_2217 Ω (auxDef_10890 n f)) : ℤ) = n * (aux_decl_448 Ω f).aux_sym_5160 + 1 - aux_sym_2928 Ω F := by
    intro n hn
    have hg' : (2 * aux_sym_2928 Ω F : ℤ) ≤ n := by exact_mod_cast hn
    have aux_sym_1930 : (0 : ℤ) ≤ n := by positivity
    rw [hC.fld_1690 Ω F _ (by rw [aux_eq_lem_3638 hC aux_sym_706]; nlinarith), aux_eq_lem_3638 hC aux_sym_706]
  have h_step_7688 : ∀ n : ℕ, n₀ ≤ n → ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.aux_sym_10325, β.2.aux_decl_218 (n * min 0 (β.2.aux_sym_61 (V.red β.1 f))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, aux_sym_2928 L (S.K i) : ℤ) = n * ∑ i, (aux_decl_448 L (V.red i f)).aux_sym_5160 + S.n ∧
      finrank Ω (aux_sym_2217 Ω (auxDef_10890 n f)) ≤ finrank L U ∧
      (finrank L U ≤ finrank Ω (aux_sym_2217 Ω (auxDef_10890 n f)) → ∀ y ∈ U, ∃ a ∈ aux_sym_2217 Ω (auxDef_10890 n f),
        ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i) := by
    intro n hn
    obtain ⟨U, hUf, h_step_14736, aux_sym_6465⟩ := hn₀ n hn
    have aux_sym_5060 : ∀ a ∈ aux_sym_2217 Ω (auxDef_10890 n f), (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U := by
      intro a ha hva
      obtain ⟨hA, aux_sym_10215⟩ := h_step_2030 n a ha hva
      exact (h_step_14736 _).2 ⟨aux_sym_10215, fun β hβ => (hB β hβ).1.2.2 a hA⟩
    exact ⟨U, hUf, h_step_14736, aux_sym_6465, h_step_30612 L Ω F b S V hb hV _ U (h_step_27805 n) hUf aux_sym_5060⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, -, aux_sym_6465, hle, -⟩ := h_step_7688 (n₀ + 2 * aux_sym_2928 Ω F) (Nat.le_add_right _ _)
    have h1 := hW (n₀ + 2 * aux_sym_2928 Ω F) (Nat.le_add_left _ _)
    have h2 : (finrank Ω (aux_sym_2217 Ω (auxDef_10890 (n₀ + 2 * aux_sym_2928 Ω F) f)) : ℤ) ≤ finrank L U := by
      exact_mod_cast hle
    rw [hd] at h1
    have h3 : ((∑ i, aux_sym_2928 L (S.K i) + B.card + 1 : ℕ) : ℤ) ≤ ((aux_sym_2928 Ω F + S.n : ℕ) : ℤ) := by
      push_cast at aux_sym_6465 h1 ⊢
      linarith
    exact_mod_cast h3
  · intro aux_sym_1561 q aux_sym_1386 aux_sym_5010
    have aux_sym_5944 : ∀ i, {P : aux_sym_9762 L (S.K i) | P.aux_sym_61 (V.red i f) ≠ 0}.Finite := fun i =>
      hC.fld_2726 L (S.K i) _ (fun h => hnc i 0 (by simp [h]))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, ∑ P ∈ (aux_sym_5944 i).toFinset, (-(P.aux_sym_61 (q i))).toNat := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n₀ + 2 * aux_sym_2928 Ω F + N := ⟨_, rfl⟩
    obtain ⟨U, -, h_step_14736, aux_sym_6465, -, h_step_1037⟩ := h_step_7688 n (by omega)
    have h_step_51167 : q ∈ U := by
      refine (h_step_14736 q).2 ⟨fun β => ?_, aux_sym_5010⟩
      have aux_sym_2099 : (n : ℤ) * min 0 (β.2.aux_sym_61 (V.red β.1 f)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
      by_cases hr : V.aux_sym_8954 f β
      · exact β.2.aux_lem_27824 aux_sym_2099 (aux_sym_1386 β hr)
      · have hr' := not_or.1 hr
        have hneg : β.2.aux_sym_61 (V.red β.1 f) < 0 := by
          have h := hr'.2
          omega
        rcases eq_or_ne (q β.1) 0 with h0 | h0
        · exact Or.inl h0
        · right
          have h_step_8033 : β.2 ∈ (aux_sym_5944 β.1).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ne_of_lt hneg
          have hle : (-(β.2.aux_sym_61 (q β.1))).toNat ≤ N := by
            rw [hN]
            exact le_trans (Finset.single_le_sum (f := fun P => (-(P.aux_sym_61 (q β.1))).toNat)
              (fun _ _ => Nat.zero_le _) h_step_8033)
              (Finset.single_le_sum (f := fun i => ∑ P ∈ (aux_sym_5944 i).toFinset, (-(P.aux_sym_61 (q i))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ β.1))
          have h1 : min 0 (β.2.aux_sym_61 (V.red β.1 f)) ≤ -1 := min_le_of_right_le (by omega)
          have h2 : (n : ℤ) * min 0 (β.2.aux_sym_61 (V.red β.1 f)) ≤ (n : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : N ≤ n := by omega
          omega
    have hle : finrank L U ≤ finrank Ω (aux_sym_2217 Ω (auxDef_10890 n f)) := by
      have h1 := hW n (by omega)
      rw [hd] at h1
      have h_step_40500 : ((aux_sym_2928 Ω F + S.n : ℕ) : ℤ) ≤ ((∑ i, aux_sym_2928 L (S.K i) + B.card + 1 : ℕ) : ℤ) := by
        exact_mod_cast aux_sym_1561
      have h4 : (finrank L U : ℤ) ≤ finrank Ω (aux_sym_2217 Ω (auxDef_10890 n f)) := by
        push_cast at h_step_40500 aux_sym_6465 h1
        linarith
      exact_mod_cast h4
    obtain ⟨a, ha, h_step_23599⟩ := h_step_1037 hle q h_step_51167
    exact ⟨a, (h_step_2030 n a ha fun i => (h_step_23599 i).1).1, fun i => (h_step_23599 i).2⟩

end aux_sym_5167.AuxNs6291.AuxNs6813
