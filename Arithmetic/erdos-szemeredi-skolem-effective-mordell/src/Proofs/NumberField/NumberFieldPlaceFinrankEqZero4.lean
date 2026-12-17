module
public import Proofs.NumberField.NumberFieldPolyFinrank12
public import Proofs.NumberField.NumberFieldPlaceLogLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem aux_eq_zero_lem_1229 (hH : numberFieldPlaceFinrankDef_78) : aux_sym_9179 ![(1 : K)] = 0 := by
  have h := (hH K).2.1 (1 : K) 2 one_ne_zero
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [one_zpow, h2] at h
  linarith

private theorem aux_eq_zero_lem_2151 (hH : numberFieldPlaceFinrankDef_78) : aux_sym_9179 ![(-1 : K)] = 0 := by
  have h := (hH K).2.1 (-1 : K) 2 (neg_ne_zero.mpr one_ne_zero)
  have e : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [e, h2, aux_eq_zero_lem_1229 hH] at h
  linarith

private theorem aux_eq_lem_8820 (hH : numberFieldPlaceFinrankDef_78) {a : K} (ha : a ≠ 0) : aux_sym_9179 ![a⁻¹] = aux_sym_9179 ![a] := by
  have h := (hH K).2.1 a (-1) ha
  have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [zpow_neg_one, h1, one_mul] at h
  exact h

private theorem aux_le_lem_6257 (hH : numberFieldPlaceFinrankDef_78) (a : K) {b : K} (hb : b ≠ 0) :
    aux_sym_9179 ![a / b] ≤ aux_sym_9179 ![a] + aux_sym_9179 ![b] := by
  rw [div_eq_mul_inv, ← aux_eq_lem_8820 hH hb]
  exact (hH K).1 a b⁻¹

private theorem aux_le_lem_2692 (hH : numberFieldPlaceFinrankDef_78) {ci aux_sym_4629 bi aux_sym_8152 : K} (k : ℤ) (hci : ci ≠ 0)
    (hcj : aux_sym_4629 ≠ 0) (aux_sym_6026 : bi ≠ 0) (hbj : aux_sym_8152 ≠ 0) :
    |(k : ℝ)| * aux_sym_9179 ![bi / aux_sym_8152] ≤ aux_sym_9179 ![ci * bi ^ k / (aux_sym_4629 * aux_sym_8152 ^ k)] + aux_sym_9179 ![ci] + aux_sym_9179 ![aux_sym_4629] := by
  have h1 : aux_sym_8152 ^ k ≠ 0 := zpow_ne_zero k hbj
  have h2 : aux_sym_4629 * aux_sym_8152 ^ k * ci ≠ 0 := mul_ne_zero (mul_ne_zero hcj h1) hci
  have hq : (bi / aux_sym_8152) ^ k = ci * bi ^ k / (aux_sym_4629 * aux_sym_8152 ^ k) * (aux_sym_4629 / ci) := by
    rw [div_zpow, div_mul_div_comm, div_eq_div_iff h1 h2]
    ring
  rw [← (hH K).2.1 (bi / aux_sym_8152) k (div_ne_zero aux_sym_6026 hbj), hq]
  have h3 := (hH K).1 (ci * bi ^ k / (aux_sym_4629 * aux_sym_8152 ^ k)) (aux_sym_4629 / ci)
  have h4 := aux_le_lem_6257 hH aux_sym_4629 hci
  linarith

private theorem sum_le_of_i_union_lem {α ι : Type} [Fintype ι] (U : α → ℝ) (f : ι → α → ℝ)
    (hf : ∀ q, (Function.support (f q)).Finite)
    (hU : Function.support U ⊆ ⋃ q, Function.support (f q))
    (aux_sym_2202 : ∀ v, U v ≤ ∑ q, f q v) : ∑ᶠ v, U v ≤ ∑ q, ∑ᶠ v, f q v := by
  classical
  let S : Finset α := Finset.univ.biUnion fun q => (hf q).toFinset
  have aux_sym_3593 : ∀ q, Function.support (f q) ⊆ (S : Set α) := fun q v aux_sym_6589 =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (hf q).mem_toFinset.mpr aux_sym_6589⟩)
  have hUS : Function.support U ⊆ (S : Set α) := by
    intro v aux_sym_6589
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hU aux_sym_6589)
    exact aux_sym_3593 q hq
  rw [finsum_eq_sum_of_support_subset U hUS]
  calc ∑ v ∈ S, U v ≤ ∑ v ∈ S, ∑ q, f q v := Finset.sum_le_sum fun v _ => aux_sym_2202 v
    _ = ∑ q, ∑ v ∈ S, f q v := Finset.sum_comm
    _ = ∑ q, ∑ᶠ v, f q v :=
        Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (aux_sym_3593 q)).symm

private theorem sum_le_of_place_lem_6 (hH : numberFieldPlaceFinrankDef_78) {n : ℕ} (x : Fin (n + 1) → K) {ι : Type} [Fintype ι]
    (g : ι → K) (hg : ∀ q, g q ≠ 0)
    (hcov : ∀ v : FinitePlace K, (∃ i j, v (x i) ≠ v (x j)) → ∃ q, v (g q) ≠ 1) :
    placeFinrankIdealDef_2 x ≤ ∑ q, 2 * aux_sym_9179 ![g q] := by
  have h_step_14704 : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hq : ∀ q, (∑ᶠ v : FinitePlace K, if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * aux_sym_9179 ![g q] := fun q => (hH K).2.2.2.2 (g q) (hg q)
  have hP0 : ∀ (q : ι) (v : FinitePlace K), 0 ≤ (if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    intro q v
    by_cases h : v (g q) ≠ 1
    · rw [ite_eq_left h]; exact h_step_14704 v
    · rw [ite_eq_right h]
  unfold placeFinrankIdealDef_2
  refine le_trans (div_le_div_of_nonneg_right (sum_le_of_i_union_lem _
    (fun q (v : FinitePlace K) => if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ?_ ?_ ?_) aux_sym_6653) ?_
  · intro q
    have hfin : (Function.mulSupport fun v : FinitePlace K => v (g q)).Finite :=
      FinitePlace.hasFiniteMulSupport (hg q)
    refine hfin.subset ?_
    intro v aux_sym_6589
    rw [Function.mem_support] at aux_sym_6589
    rw [Function.mem_mulSupport]
    intro h1
    exact aux_sym_6589 (by simp [h1])
  · intro v aux_sym_6589
    rw [Function.mem_support] at aux_sym_6589
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex] at aux_sym_6589
      obtain ⟨q, aux_sym_1386⟩ := hcov v hex
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [Function.mem_support]
      rw [ite_eq_left aux_sym_1386]
      exact aux_sym_6589
    · rw [ite_eq_right hex] at aux_sym_6589
      exact absurd rfl aux_sym_6589
  · intro v
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex]
      obtain ⟨q, aux_sym_1386⟩ := hcov v hex
      calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
          = (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            (ite_eq_left aux_sym_1386).symm
        _ ≤ ∑ q, (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if v (g q) ≠ 1 then
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
              (fun q _ => hP0 q v) (Finset.mem_univ q)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun q _ => hP0 q v
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun q _ => hq q

theorem aux_lem_22537 {A : ℕ → ℕ → ℕ → ℕ} (hN : auxDef_7604 A) (hM : finsetCardSumDef_21)
    (hH : numberFieldPlaceFinrankDef_78) : numberFieldFinrankLogDef_106 A := by
  intro K _ _ d hd m c β k hβ hc hsum
  set y : Fin m → K := fun l => c l * β l ^ k with hy
  have hy0 : y ≠ 0 := by
    intro h
    apply hc
    funext l
    have h1 : c l * β l ^ k = 0 := congrFun h l
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (zpow_ne_zero k (hβ l))
  obtain ⟨I, hI2, h_step_11975, h_step_49266, h_step_19526⟩ := hM K m y hsum hy0
  have h_step_51065 : ∀ l ∈ I, c l ≠ 0 := fun l hl h0 =>
    h_step_11975 l hl (show c l * β l ^ k = 0 by rw [h0, zero_mul])
  have hF0 : ∀ a : K, 0 ≤ aux_sym_9179 ![a] := fun a => aux_le_lem_3861 _
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := log_le_lem_384
  have aux_sym_4786 : 0 ≤ ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) :=
    Finset.sum_nonneg fun l _ => add_nonneg (hF0 _) (hF0 _)
  have h_step_47831 : 0 ≤ (finsetDef_100 A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hm1 : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 2) := by nlinarith [sq_nonneg (m : ℝ)]
  have h_step_16059 : ∀ i j, i ≠ j → aux_sym_9179 ![c i] + aux_sym_9179 ![c j] ≤ ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) := by
    intro i j hij
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => aux_sym_9179 ![c l] + aux_sym_9179 ![β l])
      (Finset.subset_univ {i, j}) (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    rw [Finset.sum_pair hij] at h
    have := hF0 (β i)
    have := hF0 (β j)
    linarith
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  ·
    obtain ⟨i, j, hij, h_step_21403⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hi : i ∈ I := by rw [h_step_21403]; exact Finset.mem_insert_self i {j}
    have hj : j ∈ I := by rw [h_step_21403]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    refine ⟨i, j, hij, h_step_51065 i hi, h_step_51065 j hj, ?_⟩
    have hk : |(k : ℝ)| * aux_sym_9179 ![β i / β j] ≤ aux_sym_9179 ![y i / y j] + aux_sym_9179 ![c i] + aux_sym_9179 ![c j] :=
      aux_le_lem_2692 hH k (h_step_51065 i hi) (h_step_51065 j hj) (hβ i) (hβ j)
    have hs : y i + y j = 0 := by
      have h := h_step_49266
      rw [h_step_21403, Finset.sum_pair hij] at h
      exact h
    have aux_sym_4921 : y i / y j = -1 := by
      rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self (h_step_11975 j hj)]
    rw [aux_sym_4921, aux_eq_zero_lem_2151 hH] at hk
    have hT : ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) ≤
        2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) :=
      le_mul_of_one_le_left aux_sym_4786 hm1
    have := h_step_16059 i j hij
    linarith
  ·
    obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hIm : I.card ≤ m := by
      have h := Finset.card_le_univ I
      rwa [Fintype.card_fin] at h
    have hnm : n < m := by omega
    let e : Fin (n + 1) ≃ I := (I.equivFinOfCardEq hn).symm
    let ι : Fin (n + 1) → Fin m := fun a => (e a : Fin m)
    have h_step_18950 : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
    have h_step_44949 : ∀ a, ι a ∈ I := fun a => (e a).2
    have h_step_1697 : ∀ f : Fin m → K, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    have h_step_33349 : ∀ f : Fin m → ℝ, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    let x : Fin (n + 1) → K := fun a => y (ι a)
    have h_step_38987 : ∑ a, x a = 0 := (h_step_1697 y).trans h_step_49266
    have h_step_26707 : finsetSumDef_128 x := by
      intro J aux_sym_5952 h_step_8379
      have h_step_19081 : ∑ a ∈ J, x a = ∑ l ∈ J.image ι, y l :=
        (Finset.sum_image (f := y) (s := J) (g := ι) h_step_18950.injOn).symm
      rw [h_step_19081]
      apply h_step_19526
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
          exact h_step_44949 a
        · intro h_step_12015
          apply h_step_8379
          ext a
          simp only [Finset.mem_univ, iff_true]
          have ha : ι a ∈ J.image ι := by rw [h_step_12015]; exact h_step_44949 a
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
          exact h_step_18950 hba ▸ hb
      · exact aux_sym_5952.image ι
    have hBN := hN n d 0 hn2 K hd x h_step_38987 h_step_26707
    have aux_sym_3145 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [aux_sym_3145] at hBN
    have hg : ∀ q, (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q : K) ≠ 0 := by
      rintro (a | a)
      · exact h_step_51065 _ (h_step_44949 a)
      · exact hβ _
    have hcov : ∀ v : FinitePlace K, (∃ a b, v (x a) ≠ v (x b)) →
        ∃ q, v (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q) ≠ 1 := by
      rintro v ⟨a, b, hab⟩
      by_contra hno
      push Not at hno
      have h1 : ∀ a, v (x a) = 1 := by
        intro a
        have hc1 : v (c (ι a)) = 1 := hno (Sum.inl a)
        have hb1 : v (β (ι a)) = 1 := hno (Sum.inr a)
        show v (c (ι a) * β (ι a) ^ k) = 1
        rw [map_mul, map_zpow₀, hc1, hb1, one_zpow, one_mul]
      exact hab (by rw [h1 a, h1 b])
    have hN1 : placeFinrankIdealDef_2 x ≤ 2 * ∑ l ∈ I, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) := by
      refine (sum_le_of_place_lem_6 hH x _ hg hcov).trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (h_step_33349 fun l => aux_sym_9179 ![c l] + aux_sym_9179 ![β l])
    have h_step_45446 : ∑ l ∈ I, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) ≤ ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let a1 : Fin (n + 1) := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => absurd (congrArg Fin.val h) (by simp [a0, a1])
    have hij : ι a0 ≠ ι a1 := fun h => ha01 (h_step_18950 h)
    refine ⟨ι a0, ι a1, hij, h_step_51065 _ (h_step_44949 a0), h_step_51065 _ (h_step_44949 a1), ?_⟩
    have hk : |(k : ℝ)| * aux_sym_9179 ![β (ι a0) / β (ι a1)] ≤
        aux_sym_9179 ![x a0 / x a1] + aux_sym_9179 ![c (ι a0)] + aux_sym_9179 ![c (ι a1)] :=
      aux_le_lem_2692 hH k (h_step_51065 _ (h_step_44949 a0)) (h_step_51065 _ (h_step_44949 a1)) (hβ _) (hβ _)
    have hyx : aux_sym_9179 ![x a0 / x a1] ≤ aux_decl_372 x := (hH K).2.2.2.1 (n + 1) x a0 a1 (h_step_11975 _ (h_step_44949 a1))
    have hA : (A n d 0 : ℝ) ≤ finsetDef_100 A m d := by
      have h : A n d 0 ≤ finsetDef_100 A m d :=
        Finset.le_sup (f := fun n => A n d 0) (Finset.mem_range.mpr hnm)
      exact_mod_cast h
    have hC : (n.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h : n.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right, sq]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h
    have hD1 : 0 ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
    have aux_sym_10106 : (A n d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (finsetDef_100 A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := mul_le_mul_of_nonneg_right hA hD1
    have aux_sym_9197 : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by positivity
    have h7 : ((n.choose 2 : ℝ) + 1) * placeFinrankIdealDef_2 x ≤
        ((n.choose 2 : ℝ) + 1) * (2 * ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l])) :=
      mul_le_mul_of_nonneg_left (hN1.trans (by linarith)) aux_sym_9197
    have h_step_21241 : 0 ≤ (2 * ((m : ℝ) ^ 2 + 2) - 2 * ((n.choose 2 : ℝ) + 1) - 1) *
        ∑ l, (aux_sym_9179 ![c l] + aux_sym_9179 ![β l]) := mul_nonneg (by linarith) aux_sym_4786
    have := h_step_16059 _ _ hij
    nlinarith

end aux_sym_5167.AuxNs191.AuxNs380
