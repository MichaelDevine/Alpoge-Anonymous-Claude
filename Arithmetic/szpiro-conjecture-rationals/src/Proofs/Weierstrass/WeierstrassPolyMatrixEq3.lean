module

public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

public section

noncomputable section

namespace AuxNs3019

open Polynomial WeierstrassCurve

private theorem aux_eq_lem_9533 {R : Type} [CommRing R] (A B : ℤ) (c : R) (v : Fin 2 → R) :
    aux_sym_689 A B (c • v) = c ^ 4 • aux_sym_689 A B v := by
  ext k
  fin_cases k <;> simp [aux_sym_689] <;> ring

private theorem eq_of_ring_hom_lem_412 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ) (f : R →+* S)
    (v : Fin 2 → R) : aux_sym_689 A B (f ∘ v) = f ∘ aux_sym_689 A B v := by
  ext k
  fin_cases k <;> simp [aux_sym_689, map_ofNat]

private theorem eq_of_ring_hom_lem_312 {R S : Type} [CommRing R] [CommRing S] (A B : ℤ)
    (f : R →+* S) (v : Fin 2 → R) (i : ℕ) :
    (aux_sym_689 A B)^[i] (f ∘ v) = f ∘ (aux_sym_689 A B)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, eq_of_ring_hom_lem_412]

private theorem aux_ne_zero_lem_1037 (hD : auxDef_9523) {A B : ℤ} (hAB : aux_sym_2112 A B ≠ 0)
    (P : auxDef_2138 A B) (i : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ ((2 ^ i) • P).xRep = s • (aux_sym_689 A B)^[i] P.xRep := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hi⟩ := ih
    obtain ⟨t, ht, h2⟩ := hD A B hAB ((2 ^ i) • P)
    refine ⟨t * s ^ 4, mul_ne_zero ht (pow_ne_zero 4 hs), ?_⟩
    rw [pow_succ', mul_nsmul', h2, hi, aux_eq_lem_9533, Function.iterate_succ_apply', smul_smul]

private def polyDef_72 (A B : ℤ) (i : ℕ) : Fin 2 → ℚ[X] :=
  (aux_sym_689 A B)^[i] ![X, 1]

private theorem aux_eq_lem_11594 (A B : ℤ) (i : ℕ) :
    polyDef_72 A B (i + 1) = aux_sym_689 A B (polyDef_72 A B i) :=
  Function.iterate_succ_apply' _ _ _

private theorem eval_eq_lem_113 (A B : ℤ) (i : ℕ) (x : ℚ) (k : Fin 2) :
    (polyDef_72 A B i k).eval x = (aux_sym_689 A B)^[i] ![x, 1] k := by
  have h : (evalRingHom x) ∘ ![X, (1 : ℚ[X])] = ![x, 1] := by
    ext k
    fin_cases k <;> simp
  rw [← h, eq_of_ring_hom_lem_312]
  rfl

private theorem poly_le_lem_188 {p q r s : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p - q - r + s).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) hr)) hs)

private theorem poly_coeff_le_lem_45 (A B : ℤ) (i : ℕ) :
    (polyDef_72 A B i 0).natDegree ≤ 4 ^ i ∧ (polyDef_72 A B i 0).coeff (4 ^ i) = 1 ∧
      (polyDef_72 A B i 1).natDegree ≤ 4 ^ i - 1 ∧
      (polyDef_72 A B i 1).coeff (4 ^ i - 1) = 4 ^ i := by
  induction i with
  | zero => simp [polyDef_72]
  | succ i ih =>
    obtain ⟨hu, hu1, aux_sym_6589, hv1⟩ := ih
    have hD : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hD' : 4 ^ (i + 1) = 4 * 4 ^ i := pow_succ' 4 i
    have aux_sym_5822 : ((A : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast A).le
    have aux_sym_878 : ((B : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast B).le
    have h_step_44798 : (2 * (A : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have h_step_14158 : (8 * (B : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have h_step_29489 : ((A : ℚ[X]) ^ 2).natDegree ≤ 0 := by compute_degree
    have aux_sym_9236 : (4 : ℚ[X]).natDegree ≤ 0 := by compute_degree
    rw [aux_eq_lem_11594]
    simp only [aux_sym_689, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := polyDef_72 A B i 0
    set v := polyDef_72 A B i 1
    have t1 : (u ^ 4).natDegree ≤ 4 * 4 ^ i := natDegree_pow_le_of_le 4 hu
    have t2 : (2 * (A : ℚ[X]) * u ^ 2 * v ^ 2).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h_step_44798 (natDegree_pow_le_of_le 2 hu))
        (natDegree_pow_le_of_le 2 aux_sym_6589)).trans (by omega)
    have aux_sym_9222 : (8 * (B : ℚ[X]) * u * v ^ 3).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h_step_14158 hu)
        (natDegree_pow_le_of_le 3 aux_sym_6589)).trans (by omega)
    have aux_sym_8421 : ((A : ℚ[X]) ^ 2 * v ^ 4).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le h_step_29489 (natDegree_pow_le_of_le 4 aux_sym_6589)).trans (by omega)
    have aux_sym_2416 : ((A : ℚ[X]) * u * v ^ 2).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le aux_sym_5822 hu)
        (natDegree_pow_le_of_le 2 aux_sym_6589)).trans (by omega)
    have aux_sym_9490 : ((B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le aux_sym_878 (natDegree_pow_le_of_le 3 aux_sym_6589)).trans (by omega)
    have hw : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i :=
      natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_pow_le_of_le 3 hu) (aux_sym_2416.trans (by omega))) (aux_sym_9490.trans (by omega))
    have hw1 : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).coeff (3 * 4 ^ i) = 1 := by
      rw [coeff_add, coeff_add, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (aux_sym_2416.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (aux_sym_9490.trans_lt (by omega))]
      norm_num
    have h4v : (4 * v).natDegree ≤ 4 ^ i - 1 :=
      (natDegree_mul_le_of_le aux_sym_9236 aux_sym_6589).trans (by omega)
    have h_step_37390 : (4 * v).coeff (4 ^ i - 1) = 4 * 4 ^ i := by
      rw [coeff_ofNat_mul, hv1]
    rw [hD']
    refine ⟨poly_le_lem_188 t1 (t2.trans (by omega)) (aux_sym_9222.trans (by omega))
      (aux_sym_8421.trans (by omega)), ?_, (natDegree_mul_le_of_le h4v hw).trans (by omega), ?_⟩
    · rw [coeff_add, coeff_sub, coeff_sub, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (t2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (aux_sym_9222.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (aux_sym_8421.trans_lt (by omega))]
      norm_num
    · rw [show 4 * 4 ^ i - 1 = (4 ^ i - 1) + 3 * 4 ^ i by omega,
        coeff_mul_add_eq_of_natDegree_le h4v hw, h_step_37390, hw1]
      ring

private def polyDef_164 (A B : ℤ) (a b : ℕ) : ℚ[X] :=
  polyDef_72 A B b 0 * polyDef_72 A B a 1 - polyDef_72 A B b 1 * polyDef_72 A B a 0

private theorem poly_le_lem_40 (A B : ℤ) {a b : ℕ} (hab : a < b) :
    (polyDef_164 A B a b).natDegree ≤ 2 * 4 ^ b := by
  obtain ⟨hua, -, hva, -⟩ := poly_coeff_le_lem_45 A B a
  obtain ⟨aux_sym_1520, -, hvb, -⟩ := poly_coeff_le_lem_45 A B b
  have hle : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le aux_sym_1520 hva)
    (natDegree_mul_le_of_le hvb hua)).trans (max_le (by omega) (by omega))

private theorem aux_ne_zero_lem_920 (A B : ℤ) {a b : ℕ} (hab : a < b) :
    polyDef_164 A B a b ≠ 0 := by
  obtain ⟨hua, h_step_40297, hva, h_step_2381⟩ := poly_coeff_le_lem_45 A B a
  obtain ⟨aux_sym_1520, h_step_9433, hvb, h_step_50608⟩ := poly_coeff_le_lem_45 A B b
  have ha : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hb : 1 ≤ 4 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 ^ b + (4 ^ a - 1) = (4 ^ b - 1) + 4 ^ a := by omega
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff (4 ^ b + (4 ^ a - 1))) h
  simp only [polyDef_164, coeff_sub, coeff_zero] at hc
  rw [coeff_mul_add_eq_of_natDegree_le aux_sym_1520 hva, e, coeff_mul_add_eq_of_natDegree_le hvb hua,
    h_step_9433, h_step_2381, h_step_50608, h_step_40297] at hc
  have hlt : (4 : ℚ) ^ a < 4 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

private theorem eval_eq_zero_lem_12 (hD : auxDef_9523) {A B : ℤ} (hAB : aux_sym_2112 A B ≠ 0)
    {x y : ℚ} (h : (weierstrassDef_71 A B).toAffine.Nonsingular x y) {a b : ℕ}
    (hab : (2 ^ a) • (Affine.Point.some x y h : auxDef_2138 A B) =
      (2 ^ b) • Affine.Point.some x y h) :
    (polyDef_164 A B a b).eval x = 0 := by
  obtain ⟨s, -, hsa⟩ := aux_ne_zero_lem_1037 hD hAB (Affine.Point.some x y h) a
  obtain ⟨t, ht, aux_sym_8993⟩ := aux_ne_zero_lem_1037 hD hAB (Affine.Point.some x y h) b
  rw [hab, aux_sym_8993, Affine.Point.xRep_some] at hsa
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [polyDef_164, eval_sub, eval_mul, eval_eq_lem_113]
  have hm : t * ((aux_sym_689 A B)^[b] ![x, 1] 0 * (aux_sym_689 A B)^[a] ![x, 1] 1 -
      (aux_sym_689 A B)^[b] ![x, 1] 1 * (aux_sym_689 A B)^[a] ![x, 1] 0) = 0 := by
    linear_combination (aux_sym_689 A B)^[a] ![x, 1] 1 * h0 - (aux_sym_689 A B)^[a] ![x, 1] 0 * h1
  exact (mul_eq_zero.mp hm).resolve_left ht

private theorem aux_le_lem_10427 {G : Type*} [AddMonoid G] {P : G}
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

private def optionDef_61 {A B : ℤ} : auxDef_2138 A B → Option (ℚ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (0 ≤ y))

private theorem aux_injective_lem_148 {A B : ℤ} :
    Function.Injective (optionDef_61 (A := A) (B := B)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [optionDef_61] at h
  · simp [optionDef_61] at h
  · simp only [optionDef_61, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    obtain rfl : y₁ = y₂ := by
      rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with e | e
      · exact e
      · have e' : y₁ = -y₂ := by simpa [Affine.negY, weierstrassDef_71] using e
        rcases le_or_gt 0 y₂ with hy2 | hy2
        · have := hy.mpr hy2
          linarith
        · have := hy.mp (by linarith)
          linarith
    rfl

theorem aux_lem_30275 : auxDef_1814 := by
  rintro hD ⟨N, hN⟩
  refine ⟨2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1, fun A B hAB s hs => ?_⟩
  classical
  set aux_sym_1882 := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun aux_sym_1303 => aux_sym_1303.1 < aux_sym_1303.2)
  set xs : Finset ℚ := aux_sym_1882.biUnion fun aux_sym_1303 => (polyDef_164 A B aux_sym_1303.1 aux_sym_1303.2).roots.toFinset
  have hmaps : Set.MapsTo optionDef_61 (s : Set (auxDef_2138 A B))
      (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))) := by
    intro P hP
    have h_step_26073 := hs P hP
    obtain ⟨a, b, hab, h_step_20824, he⟩ := aux_le_lem_10427 h_step_26073 (hN A B hAB P h_step_26073)
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩, Finset.mem_univ _⟩))
      · simp only [aux_sym_1882, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hab⟩
      · rw [Multiset.mem_toFinset, mem_roots (aux_ne_zero_lem_920 A B hab)]
        exact eval_eq_zero_lem_12 hD hAB h he
  have hxs : xs.card ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ aux_sym_1303 ∈ aux_sym_1882, (polyDef_164 A B aux_sym_1303.1 aux_sym_1303.2).roots.toFinset.card
        ≤ ∑ _ab ∈ aux_sym_1882, 2 * 4 ^ N := by
          refine Finset.sum_le_sum fun aux_sym_1303 hab => ?_
          simp only [aux_sym_1882, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
            ((poly_le_lem_40 A B hab.2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      _ = aux_sym_1882.card * (2 * 4 ^ N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          simp
  calc s.card ≤ (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))).card :=
        Finset.card_le_card_of_injOn _ hmaps aux_injective_lem_148.injOn
    _ ≤ ((xs ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ xs.card * 2 + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1 := by omega

end AuxNs3019
