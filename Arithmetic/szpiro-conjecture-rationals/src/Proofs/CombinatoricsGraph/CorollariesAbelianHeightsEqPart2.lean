module

public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

noncomputable section

namespace Corollaries

open Polynomial WeierstrassCurve

private theorem abelian_heights_eq_lem_1852 {R : Type} [CommRing R] (A B : ℤ) (c : R) (v : Fin 2 → R) :
    wittSubspaceDef_58 A B (c • v) = c ^ 4 • wittSubspaceDef_58 A B v := by
  ext k
  fin_cases k <;> simp [wittSubspaceDef_58] <;> ring

private theorem combinatorics_graph_eq_lem_5752 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ) (f : R →+* S)
    (v : Fin 2 → R) : wittSubspaceDef_58 A B (f ∘ v) = f ∘ wittSubspaceDef_58 A B v := by
  ext k
  fin_cases k <;> simp [wittSubspaceDef_58, map_ofNat]

private theorem combinatorics_graph_eq_lem_4382 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ)
    (f : R →+* S) (v : Fin 2 → R) (i : ℕ) :
    (wittSubspaceDef_58 A B)^[i] (f ∘ v) = f ∘ (wittSubspaceDef_58 A B)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, combinatorics_graph_eq_lem_5752]

private theorem combinatorics_graph_ne_zero_lem_470 (hD : IsWittSubspaceExistsPred218) {A B : ℤ} (hAB : wittSubspaceDef_222 A B ≠ 0)
    (P : WittSubspaceStruct44 A B) (i : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ ((2 ^ i) • P).xRep = s • (wittSubspaceDef_58 A B)^[i] P.xRep := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hi⟩ := ih
    obtain ⟨t, ht, h2⟩ := hD A B hAB ((2 ^ i) • P)
    refine ⟨t * s ^ 4, mul_ne_zero ht (pow_ne_zero 4 hs), ?_⟩
    rw [pow_succ', mul_nsmul', h2, hi, abelian_heights_eq_lem_1852, Function.iterate_succ_apply', smul_smul]

private def combinatoricsGraphDef_242 (A B : ℤ) (i : ℕ) : Fin 2 → ℚ[X] :=
  (wittSubspaceDef_58 A B)^[i] ![X, 1]

private theorem combinatorics_graph_eq_lem_4368 (A B : ℤ) (i : ℕ) :
    combinatoricsGraphDef_242 A B (i + 1) = wittSubspaceDef_58 A B (combinatoricsGraphDef_242 A B i) :=
  Function.iterate_succ_apply' _ _ _

private theorem combinatorics_graph_eq_lem_5224 (A B : ℤ) (i : ℕ) (x : ℚ) (k : Fin 2) :
    (combinatoricsGraphDef_242 A B i k).eval x = (wittSubspaceDef_58 A B)^[i] ![x, 1] k := by
  have h : (evalRingHom x) ∘ ![X, (1 : ℚ[X])] = ![x, 1] := by
    ext k
    fin_cases k <;> simp
  rw [← h, combinatorics_graph_eq_lem_4382]
  rfl

private theorem nat_deg_le_lem_284 {p q r s : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p - q - r + s).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) hr)) hs)

private theorem coeff_nat_deg_le_lem_80 (A B : ℤ) (i : ℕ) :
    (combinatoricsGraphDef_242 A B i 0).natDegree ≤ 4 ^ i ∧ (combinatoricsGraphDef_242 A B i 0).coeff (4 ^ i) = 1 ∧
      (combinatoricsGraphDef_242 A B i 1).natDegree ≤ 4 ^ i - 1 ∧
      (combinatoricsGraphDef_242 A B i 1).coeff (4 ^ i - 1) = 4 ^ i := by
  induction i with
  | zero => simp [combinatoricsGraphDef_242]
  | succ i ih =>
    obtain ⟨hu, hu1, core_arithmetic_eq_lem_15176, hv1⟩ := ih
    have hD : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hD' : 4 ^ (i + 1) = 4 * 4 ^ i := pow_succ' 4 i
    have polynomial_rings_eq_lem_3802 : ((A : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast A).le
    have polynomial_rings_eq_lem_418 : ((B : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast B).le
    have h_deg_nat_deg_le_hyp_4 : (2 * (A : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have h_deg_nat_deg_le_hyp : (8 * (B : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have h_deg_nat_deg_le_hyp_2 : ((A : ℚ[X]) ^ 2).natDegree ≤ 0 := by compute_degree
    have linear_recurrence_eq_lem_844 : (4 : ℚ[X]).natDegree ≤ 0 := by compute_degree
    rw [combinatorics_graph_eq_lem_4368]
    simp only [wittSubspaceDef_58, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := combinatoricsGraphDef_242 A B i 0
    set v := combinatoricsGraphDef_242 A B i 1
    have t1 : (u ^ 4).natDegree ≤ 4 * 4 ^ i := natDegree_pow_le_of_le 4 hu
    have t2 : (2 * (A : ℚ[X]) * u ^ 2 * v ^ 2).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h_deg_nat_deg_le_hyp_4 (natDegree_pow_le_of_le 2 hu))
        (natDegree_pow_le_of_le 2 core_arithmetic_eq_lem_15176)).trans (by omega)
    have matrix_linear_le_lem_2088 : (8 * (B : ℚ[X]) * u * v ^ 3).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h_deg_nat_deg_le_hyp hu)
        (natDegree_pow_le_of_le 3 core_arithmetic_eq_lem_15176)).trans (by omega)
    have matrix_linear_lt_lem_352 : ((A : ℚ[X]) ^ 2 * v ^ 4).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le h_deg_nat_deg_le_hyp_2 (natDegree_pow_le_of_le 4 core_arithmetic_eq_lem_15176)).trans (by omega)
    have complexAnalyticDef_38 : ((A : ℚ[X]) * u * v ^ 2).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le polynomial_rings_eq_lem_3802 hu)
        (natDegree_pow_le_of_le 2 core_arithmetic_eq_lem_15176)).trans (by omega)
    have complexAnalyticDef_128 : ((B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le polynomial_rings_eq_lem_418 (natDegree_pow_le_of_le 3 core_arithmetic_eq_lem_15176)).trans (by omega)
    have hw : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i :=
      natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_pow_le_of_le 3 hu) (complexAnalyticDef_38.trans (by omega))) (complexAnalyticDef_128.trans (by omega))
    have hw1 : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).coeff (3 * 4 ^ i) = 1 := by
      rw [coeff_add, coeff_add, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (complexAnalyticDef_38.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (complexAnalyticDef_128.trans_lt (by omega))]
      norm_num
    have h4v : (4 * v).natDegree ≤ 4 ^ i - 1 :=
      (natDegree_mul_le_of_le linear_recurrence_eq_lem_844 core_arithmetic_eq_lem_15176).trans (by omega)
    have h_coeff_eq_hyp_40 : (4 * v).coeff (4 ^ i - 1) = 4 * 4 ^ i := by
      rw [coeff_ofNat_mul, hv1]
    rw [hD']
    refine ⟨nat_deg_le_lem_284 t1 (t2.trans (by omega)) (matrix_linear_le_lem_2088.trans (by omega))
      (matrix_linear_lt_lem_352.trans (by omega)), ?_, (natDegree_mul_le_of_le h4v hw).trans (by omega), ?_⟩
    · rw [coeff_add, coeff_sub, coeff_sub, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (t2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (matrix_linear_le_lem_2088.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (matrix_linear_lt_lem_352.trans_lt (by omega))]
      norm_num
    · rw [show 4 * 4 ^ i - 1 = (4 ^ i - 1) + 3 * 4 ^ i by omega,
        coeff_mul_add_eq_of_natDegree_le h4v hw, h_coeff_eq_hyp_40, hw1]
      ring

private def IsNatDegLePred16 (A B : ℤ) (a b : ℕ) : ℚ[X] :=
  combinatoricsGraphDef_242 A B b 0 * combinatoricsGraphDef_242 A B a 1 - combinatoricsGraphDef_242 A B b 1 * combinatoricsGraphDef_242 A B a 0

private theorem nat_deg_le_lem_50 (A B : ℤ) {a b : ℕ} (hab : a < b) :
    (IsNatDegLePred16 A B a b).natDegree ≤ 2 * 4 ^ b := by
  obtain ⟨hua, -, hva, -⟩ := coeff_nat_deg_le_lem_80 A B a
  obtain ⟨combinatoricsGraphDef_132, -, hvb, -⟩ := coeff_nat_deg_le_lem_80 A B b
  have hle : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le combinatoricsGraphDef_132 hva)
    (natDegree_mul_le_of_le hvb hua)).trans (max_le (by omega) (by omega))

private theorem combinatorics_graph_ne_zero_lem_416 (A B : ℤ) {a b : ℕ} (hab : a < b) :
    IsNatDegLePred16 A B a b ≠ 0 := by
  obtain ⟨hua, h_step_hyp_45644, hva, h_step_hyp_2772⟩ := coeff_nat_deg_le_lem_80 A B a
  obtain ⟨combinatoricsGraphDef_132, h_mem_hyp_770, hvb, h_val_hyp_314⟩ := coeff_nat_deg_le_lem_80 A B b
  have ha : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hb : 1 ≤ 4 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 ^ b + (4 ^ a - 1) = (4 ^ b - 1) + 4 ^ a := by omega
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff (4 ^ b + (4 ^ a - 1))) h
  simp only [IsNatDegLePred16, coeff_sub, coeff_zero] at hc
  rw [coeff_mul_add_eq_of_natDegree_le combinatoricsGraphDef_132 hva, e, coeff_mul_add_eq_of_natDegree_le hvb hua,
    h_mem_hyp_770, h_step_hyp_2772, h_val_hyp_314, h_step_hyp_45644] at hc
  have hlt : (4 : ℚ) ^ a < 4 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

private theorem combinatorics_graph_eq_zero_lem_448 (hD : IsWittSubspaceExistsPred218) {A B : ℤ} (hAB : wittSubspaceDef_222 A B ≠ 0)
    {x y : ℚ} (h : (abelianHeightsDef_798 A B).toAffine.Nonsingular x y) {a b : ℕ}
    (hab : (2 ^ a) • (Affine.Point.some x y h : WittSubspaceStruct44 A B) =
      (2 ^ b) • Affine.Point.some x y h) :
    (IsNatDegLePred16 A B a b).eval x = 0 := by
  obtain ⟨s, -, hsa⟩ := combinatorics_graph_ne_zero_lem_470 hD hAB (Affine.Point.some x y h) a
  obtain ⟨t, ht, val_prod_le_lem_4⟩ := combinatorics_graph_ne_zero_lem_470 hD hAB (Affine.Point.some x y h) b
  rw [hab, val_prod_le_lem_4, Affine.Point.xRep_some] at hsa
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [IsNatDegLePred16, eval_sub, eval_mul, combinatorics_graph_eq_lem_5224]
  have hm : t * ((wittSubspaceDef_58 A B)^[b] ![x, 1] 0 * (wittSubspaceDef_58 A B)^[a] ![x, 1] 1 -
      (wittSubspaceDef_58 A B)^[b] ![x, 1] 1 * (wittSubspaceDef_58 A B)^[a] ![x, 1] 0) = 0 := by
    linear_combination (wittSubspaceDef_58 A B)^[a] ![x, 1] 1 * h0 - (wittSubspaceDef_58 A B)^[a] ![x, 1] 0 * h1
  exact (mul_eq_zero.mp hm).resolve_left ht

private theorem combinatorics_graph_le_lem_3090 {G : Type*} [AddMonoid G] {P : G}
    (hP : IsOfFinAddOrder P) {N : ℕ} (hN : addOrderOf P ≤ N) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (2 ^ a) • P = (2 ^ b) • P := by
  classical
  have hpos := hP.addOrderOf_pos
  have hc : ((Finset.range (addOrderOf P)).image (· • P)).card < (Finset.range (N + 1)).card :=
    calc ((Finset.range (addOrderOf P)).image (· • P)).card
        ≤ (Finset.range (addOrderOf P)).card := Finset.card_image_le
      _ < (Finset.range (N + 1)).card := by simp only [Finset.card_range]; omega
  have hf : Set.MapsTo (fun i : ℕ => (2 ^ i) • P) (Finset.range (N + 1) : Set ℕ)
      ((Finset.range (addOrderOf P)).image (· • P) : Set G) := by
    intro i _
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨2 ^ i % addOrderOf P, Nat.mod_lt _ hpos, mod_addOrderOf_nsmul ..⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, he⟩
  · exact ⟨j, i, h, by omega, he.symm⟩

private def injAbsDef_6 {A B : ℤ} : WittSubspaceStruct44 A B → Option (ℚ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (0 ≤ y))

private theorem inj_prop_lem_92 {A B : ℤ} :
    Function.Injective (injAbsDef_6 (A := A) (B := B)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [injAbsDef_6] at h
  · simp [injAbsDef_6] at h
  · simp only [injAbsDef_6, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    obtain rfl : y₁ = y₂ := by
      rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with e | e
      · exact e
      · have e' : y₁ = -y₂ := by simpa [Affine.negY, abelianHeightsDef_798] using e
        rcases le_or_gt 0 y₂ with hy2 | hy2
        · have := hy.mpr hy2
          linarith
        · have := hy.mp (by linarith)
          linarith
    rfl

theorem combinatorics_graph_eq_lem_5768 : IsWittSubspaceEqPred194 := by
  rintro hD ⟨N, hN⟩
  refine ⟨2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1, fun A B hAB s hs => ?_⟩
  classical
  set absDef_100 := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun matrixLinearDef_184 => matrixLinearDef_184.1 < matrixLinearDef_184.2)
  set xs : Finset ℚ := absDef_100.biUnion fun matrixLinearDef_184 => (IsNatDegLePred16 A B matrixLinearDef_184.1 matrixLinearDef_184.2).roots.toFinset
  have hmaps : Set.MapsTo injAbsDef_6 (s : Set (WittSubspaceStruct44 A B))
      (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))) := by
    intro P hP
    have h_step_hyp_29500 := hs P hP
    obtain ⟨a, b, hab, h_le_hyp_5800, he⟩ := combinatorics_graph_le_lem_3090 h_step_hyp_29500 (hN A B hAB P h_step_hyp_29500)
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩, Finset.mem_univ _⟩))
      · simp only [absDef_100, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hab⟩
      · rw [Multiset.mem_toFinset, mem_roots (combinatorics_graph_ne_zero_lem_416 A B hab)]
        exact combinatorics_graph_eq_zero_lem_448 hD hAB h he
  have hxs : xs.card ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ matrixLinearDef_184 ∈ absDef_100, (IsNatDegLePred16 A B matrixLinearDef_184.1 matrixLinearDef_184.2).roots.toFinset.card
        ≤ ∑ _ab ∈ absDef_100, 2 * 4 ^ N := by
          refine Finset.sum_le_sum fun matrixLinearDef_184 hab => ?_
          simp only [absDef_100, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
            ((nat_deg_le_lem_50 A B hab.2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      _ = absDef_100.card * (2 * 4 ^ N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          simp
  calc s.card ≤ (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))).card :=
        Finset.card_le_card_of_injOn _ hmaps inj_prop_lem_92.injOn
    _ ≤ ((xs ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ xs.card * 2 + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1 := by omega

end Corollaries
