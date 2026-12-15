module
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLog
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart5

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem combinatorics_graph_eq_zero_lem_342 (hH : FinPlaceLogAbsStruct) : formHeight ![(1 : K)] = 0 := by
  have h := (hH K).2.1 (1 : K) 2 one_ne_zero
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [one_zpow, h2] at h
  linarith

private theorem combinatorics_graph_eq_zero_lem_626 (hH : FinPlaceLogAbsStruct) : formHeight ![(-1 : K)] = 0 := by
  have h := (hH K).2.1 (-1 : K) 2 (neg_ne_zero.mpr one_ne_zero)
  have e : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [e, h2, combinatorics_graph_eq_zero_lem_342 hH] at h
  linarith

private theorem combinatorics_graph_eq_lem_3238 (hH : FinPlaceLogAbsStruct) {a : K} (ha : a ≠ 0) : formHeight ![a⁻¹] = formHeight ![a] := by
  have h := (hH K).2.1 a (-1) ha
  have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [zpow_neg_one, h1, one_mul] at h
  exact h

private theorem combinatorics_graph_le_lem_1858 (hH : FinPlaceLogAbsStruct) (a : K) {b : K} (hb : b ≠ 0) :
    formHeight ![a / b] ≤ formHeight ![a] + formHeight ![b] := by
  rw [div_eq_mul_inv, ← combinatorics_graph_eq_lem_3238 hH hb]
  exact (hH K).1 a b⁻¹

private theorem abs_le_lem_584 (hH : FinPlaceLogAbsStruct) {ci val_lt_lem_128 bi norm_exists_lem_166 : K} (k : ℤ) (hci : ci ≠ 0)
    (hcj : val_lt_lem_128 ≠ 0) (matrix_linear_eq_lem_7622 : bi ≠ 0) (hbj : norm_exists_lem_166 ≠ 0) :
    |(k : ℝ)| * formHeight ![bi / norm_exists_lem_166] ≤ formHeight ![ci * bi ^ k / (val_lt_lem_128 * norm_exists_lem_166 ^ k)] + formHeight ![ci] + formHeight ![val_lt_lem_128] := by
  have h1 : norm_exists_lem_166 ^ k ≠ 0 := zpow_ne_zero k hbj
  have h2 : val_lt_lem_128 * norm_exists_lem_166 ^ k * ci ≠ 0 := mul_ne_zero (mul_ne_zero hcj h1) hci
  have hq : (bi / norm_exists_lem_166) ^ k = ci * bi ^ k / (val_lt_lem_128 * norm_exists_lem_166 ^ k) * (val_lt_lem_128 / ci) := by
    rw [div_zpow, div_mul_div_comm, div_eq_div_iff h1 h2]
    ring
  rw [← (hH K).2.1 (bi / norm_exists_lem_166) k (div_ne_zero matrix_linear_eq_lem_7622 hbj), hq]
  have h3 := (hH K).1 (ci * bi ^ k / (val_lt_lem_128 * norm_exists_lem_166 ^ k)) (val_lt_lem_128 / ci)
  have h4 := combinatorics_graph_le_lem_1858 hH val_lt_lem_128 hci
  linarith

private theorem sum_le_of_supp_lem_8 {α ι : Type} [Fintype ι] (U : α → ℝ) (f : ι → α → ℝ)
    (hf : ∀ q, (Function.support (f q)).Finite)
    (hU : Function.support U ⊆ ⋃ q, Function.support (f q))
    (matrix_linear_exists_lem_288 : ∀ v, U v ≤ ∑ q, f q v) : ∑ᶠ v, U v ≤ ∑ q, ∑ᶠ v, f q v := by
  classical
  let S : Finset α := Finset.univ.biUnion fun q => (hf q).toFinset
  have artin_galois_exists_lem_314 : ∀ q, Function.support (f q) ⊆ (S : Set α) := fun q v core_arithmetic_eq_lem_15176 =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (hf q).mem_toFinset.mpr core_arithmetic_eq_lem_15176⟩)
  have hUS : Function.support U ⊆ (S : Set α) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hU core_arithmetic_eq_lem_15176)
    exact artin_galois_exists_lem_314 q hq
  rw [finsum_eq_sum_of_support_subset U hUS]
  calc ∑ v ∈ S, U v ≤ ∑ v ∈ S, ∑ q, f q v := Finset.sum_le_sum fun v _ => matrix_linear_exists_lem_288 v
    _ = ∑ q, ∑ v ∈ S, f q v := Finset.sum_comm
    _ = ∑ q, ∑ᶠ v, f q v :=
        Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (artin_galois_exists_lem_314 q)).symm

private theorem sum_le_of_fin_place_lem_24 (hH : FinPlaceLogAbsStruct) {n : ℕ} (x : Fin (n + 1) → K) {ι : Type} [Fintype ι]
    (g : ι → K) (hg : ∀ q, g q ≠ 0)
    (hcov : ∀ v : FinitePlace K, (∃ i j, v (x i) ≠ v (x j)) → ∃ q, v (g q) ≠ 1) :
    IsFinPlaceIdealNormIdealExistsPred4 x ≤ ∑ q, 2 * formHeight ![g q] := by
  have h_le_hyp_4022 : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hq : ∀ q, (∑ᶠ v : FinitePlace K, if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight ![g q] := fun q => (hH K).2.2.2.2 (g q) (hg q)
  have hP0 : ∀ (q : ι) (v : FinitePlace K), 0 ≤ (if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    intro q v
    by_cases h : v (g q) ≠ 1
    · rw [ite_eq_left h]; exact h_le_hyp_4022 v
    · rw [ite_eq_right h]
  unfold IsFinPlaceIdealNormIdealExistsPred4
  refine le_trans (div_le_div_of_nonneg_right (sum_le_of_supp_lem_8 _
    (fun q (v : FinitePlace K) => if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ?_ ?_ ?_) core_arithmetic_exists_lem_828) ?_
  · intro q
    have hfin : (Function.mulSupport fun v : FinitePlace K => v (g q)).Finite :=
      FinitePlace.hasFiniteMulSupport (hg q)
    refine hfin.subset ?_
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    rw [Function.mem_mulSupport]
    intro h1
    exact core_arithmetic_eq_lem_15176 (by simp [h1])
  · intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex] at core_arithmetic_eq_lem_15176
      obtain ⟨q, polynomial_rings_eq_lem_774⟩ := hcov v hex
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [Function.mem_support]
      rw [ite_eq_left polynomial_rings_eq_lem_774]
      exact core_arithmetic_eq_lem_15176
    · rw [ite_eq_right hex] at core_arithmetic_eq_lem_15176
      exact absurd rfl core_arithmetic_eq_lem_15176
  · intro v
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex]
      obtain ⟨q, polynomial_rings_eq_lem_774⟩ := hcov v hex
      calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
          = (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            (ite_eq_left polynomial_rings_eq_lem_774).symm
        _ ≤ ∑ q, (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if v (g q) ≠ 1 then
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
              (fun q _ => hP0 q v) (Finset.mem_univ q)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun q _ => hP0 q v
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun q _ => hq q

theorem combinatorics_graph_prop_lem_1080 {A : ℕ → ℕ → ℕ → ℕ} (hN : IsWittSubspaceLePred118 A) (hM : CardSumStruct14)
    (hH : FinPlaceLogAbsStruct) : DiscrFinrankLogStruct42 A := by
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
  obtain ⟨I, hI2, h_nonempty_hyp_8, h_sum_hyp_322, h_step_hyp_22080⟩ := hM K m y hsum hy0
  have h_mem_hyp_3966 : ∀ l ∈ I, c l ≠ 0 := fun l hl h0 =>
    h_nonempty_hyp_8 l hl (show c l * β l ^ k = 0 by rw [h0, zero_mul])
  have hF0 : ∀ a : K, 0 ≤ formHeight ![a] := fun a => witt_subspace_le_lem_472 _
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := discr_abs_le_lem_22
  have val_fld_2864 : 0 ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
    Finset.sum_nonneg fun l _ => add_nonneg (hF0 _) (hF0 _)
  have h_le_hyp_13260 : 0 ≤ (wittSubspaceDef_238 A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hm1 : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 2) := by nlinarith [sq_nonneg (m : ℝ)]
  have h_step_hyp_18170 : ∀ i j, i ≠ j → formHeight ![c i] + formHeight ![c j] ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) := by
    intro i j hij
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => formHeight ![c l] + formHeight ![β l])
      (Finset.subset_univ {i, j}) (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    rw [Finset.sum_pair hij] at h
    have := hF0 (β i)
    have := hF0 (β j)
    linarith
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  ·
    obtain ⟨i, j, hij, h_step_hyp_24160⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hi : i ∈ I := by rw [h_step_hyp_24160]; exact Finset.mem_insert_self i {j}
    have hj : j ∈ I := by rw [h_step_hyp_24160]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    refine ⟨i, j, hij, h_mem_hyp_3966 i hi, h_mem_hyp_3966 j hj, ?_⟩
    have hk : |(k : ℝ)| * formHeight ![β i / β j] ≤ formHeight ![y i / y j] + formHeight ![c i] + formHeight ![c j] :=
      abs_le_lem_584 hH k (h_mem_hyp_3966 i hi) (h_mem_hyp_3966 j hj) (hβ i) (hβ j)
    have hs : y i + y j = 0 := by
      have h := h_sum_hyp_322
      rw [h_step_hyp_24160, Finset.sum_pair hij] at h
      exact h
    have polynomial_rings_eq_lem_3176 : y i / y j = -1 := by
      rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self (h_nonempty_hyp_8 j hj)]
    rw [polynomial_rings_eq_lem_3176, combinatorics_graph_eq_zero_lem_626 hH] at hk
    have hT : ∑ l, (formHeight ![c l] + formHeight ![β l]) ≤
        2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
      le_mul_of_one_le_left val_fld_2864 hm1
    have := h_step_hyp_18170 i j hij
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
    have h_inj_hyp_116 : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
    have h_mem_hyp_3474 : ∀ a, ι a ∈ I := fun a => (e a).2
    have h_step_hyp_1956 : ∀ f : Fin m → K, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    have h_sum_mem_hyp_98 : ∀ f : Fin m → ℝ, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    let x : Fin (n + 1) → K := fun a => y (ι a)
    have h_step_hyp_44132 : ∑ a, x a = 0 := (h_step_hyp_1956 y).trans h_sum_hyp_322
    have h_step_hyp_30258 : IsSumNeZeroPred34 x := by
      intro J matrix_eq_zero_lem_168 h_supp_ne_hyp
      have h_le_hyp_5314 : ∑ a ∈ J, x a = ∑ l ∈ J.image ι, y l :=
        (Finset.sum_image (f := y) (s := J) (g := ι) h_inj_hyp_116.injOn).symm
      rw [h_le_hyp_5314]
      apply h_step_hyp_22080
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
          exact h_mem_hyp_3474 a
        · intro h_zmod_eq_hyp_14
          apply h_supp_ne_hyp
          ext a
          simp only [Finset.mem_univ, iff_true]
          have ha : ι a ∈ J.image ι := by rw [h_zmod_eq_hyp_14]; exact h_mem_hyp_3474 a
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
          exact h_inj_hyp_116 hba ▸ hb
      · exact matrix_eq_zero_lem_168.image ι
    have hBN := hN n d 0 hn2 K hd x h_step_hyp_44132 h_step_hyp_30258
    have matrix_linear_le_lem_662 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [matrix_linear_le_lem_662] at hBN
    have hg : ∀ q, (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q : K) ≠ 0 := by
      rintro (a | a)
      · exact h_mem_hyp_3966 _ (h_mem_hyp_3474 a)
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
    have hN1 : IsFinPlaceIdealNormIdealExistsPred4 x ≤ 2 * ∑ l ∈ I, (formHeight ![c l] + formHeight ![β l]) := by
      refine (sum_le_of_fin_place_lem_24 hH x _ hg hcov).trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (h_sum_mem_hyp_98 fun l => formHeight ![c l] + formHeight ![β l])
    have h_step_hyp_51326 : ∑ l ∈ I, (formHeight ![c l] + formHeight ![β l]) ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let a1 : Fin (n + 1) := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => absurd (congrArg Fin.val h) (by simp [a0, a1])
    have hij : ι a0 ≠ ι a1 := fun h => ha01 (h_inj_hyp_116 h)
    refine ⟨ι a0, ι a1, hij, h_mem_hyp_3966 _ (h_mem_hyp_3474 a0), h_mem_hyp_3966 _ (h_mem_hyp_3474 a1), ?_⟩
    have hk : |(k : ℝ)| * formHeight ![β (ι a0) / β (ι a1)] ≤
        formHeight ![x a0 / x a1] + formHeight ![c (ι a0)] + formHeight ![c (ι a1)] :=
      abs_le_lem_584 hH k (h_mem_hyp_3966 _ (h_mem_hyp_3474 a0)) (h_mem_hyp_3966 _ (h_mem_hyp_3474 a1)) (hβ _) (hβ _)
    have hyx : formHeight ![x a0 / x a1] ≤ affineHeight x := (hH K).2.2.2.1 (n + 1) x a0 a1 (h_nonempty_hyp_8 _ (h_mem_hyp_3474 a1))
    have hA : (A n d 0 : ℝ) ≤ wittSubspaceDef_238 A m d := by
      have h : A n d 0 ≤ wittSubspaceDef_238 A m d :=
        Finset.le_sup (f := fun n => A n d 0) (Finset.mem_range.mpr hnm)
      exact_mod_cast h
    have hC : (n.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h : n.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right, sq]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h
    have hD1 : 0 ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
    have core_arithmetic_eq_lem_23628 : (A n d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (wittSubspaceDef_238 A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := mul_le_mul_of_nonneg_right hA hD1
    have val_fld_5610 : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by positivity
    have h7 : ((n.choose 2 : ℝ) + 1) * IsFinPlaceIdealNormIdealExistsPred4 x ≤
        ((n.choose 2 : ℝ) + 1) * (2 * ∑ l, (formHeight ![c l] + formHeight ![β l])) :=
      mul_le_mul_of_nonneg_left (hN1.trans (by linarith)) val_fld_5610
    have h_dvd_hyp_98 : 0 ≤ (2 * ((m : ℝ) ^ 2 + 2) - 2 * ((n.choose 2 : ℝ) + 1) - 1) *
        ∑ l, (formHeight ![c l] + formHeight ![β l]) := mul_nonneg (by linarith) val_fld_2864
    have := h_step_hyp_18170 _ _ hij
    nlinarith

end Arithmetic2.Roth.Subspace2
