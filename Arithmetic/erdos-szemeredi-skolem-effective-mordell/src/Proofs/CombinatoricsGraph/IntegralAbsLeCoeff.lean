module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

theorem abs_le_of_coeff_lem_2 (n : ℕ) (φ : ℤ[X]) (H : ℤ) (hH : ∀ i, |φ.coeff i| ≤ H) (x y : ℤ) :
    |mvpolyPolyDef_66 n φ x y| ≤ (n + 1) * H * max |x| |y| ^ n := by
  have h_ne_zero_hyp_280 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  unfold mvpolyPolyDef_66
  calc |∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)|
      ≤ ∑ i ∈ Finset.range (n + 1), |φ.coeff i * x ^ i * y ^ (n - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), H * max |x| |y| ^ n := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |φ.coeff i| * |x| ^ i * |y| ^ (n - i) ≤ H * max |x| |y| ^ i * max |x| |y| ^ (n - i) := by
            gcongr
            · exact hH i
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = H * max |x| |y| ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
    _ = (n + 1) * H * max |x| |y| ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem combinatorics_graph_eq_of_nat_deg_lem_6 (n : ℕ) (φ : ℤ[X]) (IsPolyCoeffNatDegLePred6 : (φ.map (Int.castRingHom ℚ)).natDegree ≤ n)
    (x y : ℤ) (hy : y ≠ 0) :
    ((mvpolyPolyDef_66 n φ x y : ℤ) : ℚ) = (y : ℚ) ^ n * (φ.map (Int.castRingHom ℚ)).eval ((x : ℚ) / y) := by
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6), Finset.mul_sum]
  unfold mvpolyPolyDef_66
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.add_sub_cancel' hi', pow_add]
  field_simp

theorem coprime_ncard_abs_eq_zero_lem (n : ℕ) (φ : ℤ[X]) (hsq : IsNatDegEqPred n (φ.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2}.encard ≤ ((2 * n + 2 : ℕ) : ℕ∞) := by
  have coeff_ne_zero_of_val_lem : φ.map (Int.castRingHom ℚ) ≠ 0 := fun h => not_squarefree_zero (h ▸ hsq.1)
  have IsPolyCoeffNatDegLePred6 : (φ.map (Int.castRingHom ℚ)).natDegree ≤ n := by rcases hsq.2 with h | h <;> omega
  let R : Finset (ℤ × ℤ) := {(1, 0), (-1, 0)} ∪ (φ.map (Int.castRingHom ℚ)).roots.toFinset.biUnion
    fun q => {(q.num, (q.den : ℤ)), (-q.num, -(q.den : ℤ))}
  have hsub : {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2} ⊆ (R : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨core_arithmetic_eq_lem_15176, hc⟩
    simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Multiset.mem_toFinset]
    rcases eq_or_ne y 0 with rfl | hy
    · left
      rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hc) with rfl | rfl <;> simp
    · right
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((x : ℚ) / y) ∈ (φ.map (Int.castRingHom ℚ)).roots := by
        rw [mem_roots coeff_ne_zero_of_val_lem, IsRoot.def]
        have h := combinatorics_graph_eq_of_nat_deg_lem_6 n φ IsPolyCoeffNatDegLePred6 x y hy
        simp only at core_arithmetic_eq_lem_15176
        rw [core_arithmetic_eq_lem_15176, Int.cast_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hy))
      refine ⟨(x : ℚ) / y, witt_subspace_prop_of_mvpoly_poly_lem_138, ?_⟩
      have hcop : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hc
      rcases hy.lt_or_gt with hneg | hpos
      · have hq : ((x : ℚ) / y) = ((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ) := by push_cast; rw [neg_div_neg_eq]
        have h2 : Nat.Coprime (-x).natAbs (-y).natAbs := by simpa only [Int.natAbs_neg] using hcop
        have hnum := Rat.num_div_eq_of_coprime (by omega) h2
        have hden := Rat.den_div_eq_of_coprime (by omega) h2
        rw [hq, hnum, hden]
        simp
      · rw [Rat.num_div_eq_of_coprime hpos hcop, Rat.den_div_eq_of_coprime hpos hcop]
        simp
  have hcard : R.card ≤ 2 * n + 2 := by
    have h1 : ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)).card ≤ 2 := Finset.card_le_two
    have h2 : ((φ.map (Int.castRingHom ℚ)).roots.toFinset.biUnion
        fun q => ({(q.num, (q.den : ℤ)), (-q.num, -(q.den : ℤ))} : Finset (ℤ × ℤ))).card ≤ 2 * n := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun q _ => Finset.card_le_two).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      have := (Multiset.toFinset_card_le (φ.map (Int.castRingHom ℚ)).roots).trans
        ((card_roots' _).trans IsPolyCoeffNatDegLePred6)
      omega
    exact (Finset.card_union_le _ _).trans (by omega)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

private lemma deriv_abs_eq_zero_lem (n : ℕ) (φ : ℤ[X]) (hsq : IsNatDegEqPred n (φ.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2}.Finite :=
  Set.finite_of_encard_le_coe (coprime_ncard_abs_eq_zero_lem n φ hsq)

private lemma combinatorics_graph_eq_lem_3098 (hsum : IsCoprimeNcardCoeffExistsPred4) : IsCoprimeNcardCoeffExistsPred2 := by
  intro n hn
  obtain ⟨N₀, hN₀⟩ := hsum n hn (2 * n)
  refine ⟨N₀, (n + 1) ^ 2 * N₀ + N₀ + 2, fun φ H m hsq hH hC => ?_⟩
  set C := (n + 1) ^ 2 * N₀ + N₀ + 2 with h_step_hyp_33144
  by_contra hlt
  rw [not_le] at hlt
  have hm : m ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at hC
    exact (hC.trans_le' (by positivity)).false
  obtain ⟨p, hp, h_step_hyp_47216⟩ := hN₀ φ H m _ hsq hH hm (fun p hp => hp) hlt
  obtain ⟨core_arithmetic_eq_lem_15176, -⟩ := hp
  set M := max |p.1| |p.2|
  have hbound := abs_le_of_coeff_lem_2 n φ H hH p.1 p.2
  rw [core_arithmetic_eq_lem_15176] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm
  have h_ne_zero_hyp_280 : (0 : ℤ) ≤ H := by positivity
  have prop_fld_1538 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have h_eq_hyp_322 : |m| ≤ (((n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) : ℕ) : ℤ) := by
    have h1 : |m| * |m| ≤ ((n + 1) * H * M ^ n) * ((n + 1) * H * M ^ n) :=
      mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
    have h2 : ((n + 1) * H * M ^ n) * ((n + 1) * H * M ^ n) = (n + 1) ^ 2 * H ^ 2 * M ^ (2 * n) := by
      rw [mul_comm 2 n, pow_mul]; ring
    have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * M ^ (2 * n) ≤ (n + 1) ^ 2 * H ^ 2 * (N₀ * H ^ N₀ * |m|) := by
      gcongr
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (N₀ * H ^ N₀ * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  have log_height_abs_le_lem : (n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) ≤ C * H ^ C := by
    rcases Nat.eq_zero_or_pos H with rfl | h_norm_lt_hyp_74
    · simp [h_step_hyp_33144]
    · gcongr <;> omega
  have : |m| ≤ ((C * H ^ C : ℕ) : ℤ) := h_eq_hyp_322.trans (by exact_mod_cast log_height_abs_le_lem)
  push_cast at this
  exact absurd hC (not_lt.mpr this)

private lemma coprime_abs_eq_of_coeff_lem (hsum : IsCoprimeNcardCoeffExistsPred4) (n : ℕ) (hn : 3 ≤ n) (φ : ℤ[X]) (H : ℕ)
    (hsq : IsNatDegEqPred n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (m : ℤ) (hm : m ≠ 0) :
    {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.Finite := by
  obtain ⟨N₁, hN₁⟩ := hsum n hn 1
  set S := {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set B : ℤ := N₁ * H ^ N₁ * |m|
  have h_eq_hyp_6426 : (S ∩ {p | B < max |p.1| |p.2|}).Finite := by
    refine Set.finite_of_encard_le_coe (k := N₁) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, h_step_hyp_47216⟩ := hN₁ φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at h_step_hyp_47216
    exact absurd hp.2 (not_lt.mpr h_step_hyp_47216)
  refine (h_eq_hyp_6426.union ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B))).subset ?_
  rintro ⟨x, y⟩ hp
  by_cases hb : B < max |x| |y|
  · exact Or.inl ⟨hp, hb⟩
  · rw [not_lt, max_le_iff, abs_le, abs_le] at hb
    exact Or.inr ⟨⟨hb.1.1, hb.1.2⟩, ⟨hb.2.1, hb.2.2⟩⟩

theorem combinatorics_graph_eq_lem_3806 : IsArtinGaloisEqPred1394 := by
  intro hsum
  have hL := combinatorics_graph_eq_lem_3098 hsum
  refine ⟨hL, fun n hn φ hsq => ?_⟩
  obtain ⟨val_fld_682, C, h_ne_zero_hyp_354⟩ := hL n hn
  set H : ℕ := ∑ i ∈ Finset.range (φ.natDegree + 1), (φ.coeff i).natAbs
  have hH : ∀ i, |φ.coeff i| ≤ H := by
    intro i
    by_cases hi : i ≤ φ.natDegree
    · rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun j => (φ.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi), abs_zero]
      positivity
  set S : ℤ → Set (ℤ × ℤ) := fun m => {p : ℤ × ℤ | mvpolyPolyDef_66 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  have hfin : ∀ m, (S m).Finite := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · exact deriv_abs_eq_zero_lem n φ hsq
    · exact coprime_abs_eq_of_coeff_lem hsum n hn φ H hsq hH m hm
  set K : ℤ := ((C * H ^ C : ℕ) : ℤ)
  refine ⟨val_fld_682 + ∑ m ∈ Finset.Icc (-K) K, (S m).ncard, fun m => ?_⟩
  by_cases hm : K < |m|
  · refine (h_ne_zero_hyp_354 φ H m hsq hH (by simpa [K] using hm)).trans ?_
    exact_mod_cast Nat.le_add_right _ _
  · rw [not_lt, abs_le] at hm
    change (S m).encard ≤ _
    rw [← (hfin m).cast_ncard_eq]
    have hmem : m ∈ Finset.Icc (-K) K := Finset.mem_Icc.mpr hm
    have := Finset.single_le_sum (f := fun m => (S m).ncard) (fun _ _ => Nat.zero_le _) hmem
    exact_mod_cast this.trans (Nat.le_add_left _ _)

end Corollaries.Integral
