import Proofs.CoreArithmetic.CoreArithmeticNs1138CoreArithmeticEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1138
open IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem core_arithmetic_exists_lem_770 {t : L} (ht : Transcendental K t) {ι : Type} (s : Finset ι) (a : ι → K⟮t⟯) :
    ∃ D : K[X], D ≠ 0 ∧ ∀ i ∈ s, ∃ q : K[X], aeval t q = algebraMap K⟮t⟯ L (a i) * aeval t D := by
  classical
  obtain ⟨_, _, _, _, e⟩ := ArtinGaloisNs1868.V.artin_galois_exists_lem_874 (k := K) (F := L) ht
  obtain ⟨⟨D, hD⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) (s.image a)
  refine ⟨D, nonZeroDivisors.ne_zero hD, fun i hi => ?_⟩
  obtain ⟨q, hq⟩ := h (a i) (Finset.mem_image_of_mem a hi)
  refine ⟨q, ?_⟩
  have := congrArg (algebraMap K⟮t⟯ L) hq
  rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, e, e] at this
  rw [this, mul_comm]

theorem sum_eq_lem_1344 (V : Comp2 L W) {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ V.V) :
    (∑ i ∈ s, f i) ∈ V.V ∧ V.zmodZmodDef (∑ i ∈ s, f i) = ∑ i ∈ s, V.zmodZmodDef (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, V.core_arithmetic_eq_zero_lem_196⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h0 h1, by rw [V.zmod_le_lem_42 h0 h1, h2]⟩

theorem artin_galois_iff_lem_14 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u w : Γ} {n : ℕ} (hn : n ≠ 0)
    (h : u ^ n = w ^ n) : u = w := by
  rcases lt_trichotomy u w with h' | h' | h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne
  · exact h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne'

theorem val_eq_lem_448 [IsAlgClosed K] (V : Comp2 L W) {x : L} (x0 : x ≠ 0) {ci val_lt_lem_128 : K} (hci : ci ≠ 0) {i j : ℕ}
    (hij : j < i) (h : V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ i =
      V.V.valuation (algebraMap K L val_lt_lem_128) * V.V.valuation x ^ j) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
  have hx : V.V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have h_abs_hyp_122 : V.V.valuation (algebraMap K L ci) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hci)
  rw [pow_add] at h
  have h' : (V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ (m + 1)) * V.V.valuation x ^ j =
      V.V.valuation (algebraMap K L val_lt_lem_128) * V.V.valuation x ^ j := by
    rw [← h, mul_assoc, mul_comm (V.V.valuation x ^ (m + 1))]
  have h2 := mul_right_cancel₀ (pow_ne_zero j hx) h'
  have h3 : V.V.valuation x ^ (m + 1) = V.V.valuation (algebraMap K L val_lt_lem_128) / V.V.valuation (algebraMap K L ci) :=
    eq_div_of_mul_eq h_abs_hyp_122 (by rw [mul_comm]; exact h2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (val_lt_lem_128 / ci) (Nat.succ_pos m)
  refine ⟨b, artin_galois_iff_lem_14 (Nat.succ_ne_zero m) ?_⟩
  rw [h3, ← map_pow, ← map_pow, hb, map_div₀, map_div₀]

theorem value_2 [IsAlgClosed K] [ArtinGaloisNs1868.V.CoreArithmeticNs2252 K L] [IsAlgClosed (ResidueField W)] (V : Comp2 L W) (x : L) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := V.matrix_linear_mem_of_mvpoly_poly_lem_134
  have matrix_linear_mem_lem_1702 := core_arithmetic_eq_lem_22716 V ht
  have := ArtinGaloisNs1868.V.separable_exists_lem_6 matrix_linear_mem_lem_1702
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) x
  obtain ⟨D, hD, hq⟩ := core_arithmetic_exists_lem_770 matrix_linear_mem_lem_1702 (Finset.range (p.natDegree + 1)) (fun i => p.coeff i)
  choose! q hq using hq
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), aeval t (q i) * x ^ i = 0 := by
    calc _ = ∑ i ∈ Finset.range (p.natDegree + 1), aeval t D * (p.coeff i • x ^ i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, ← aeval_eq_sum_range, hpx, mul_zero]
  have coeff_ne_zero_of_val_lem : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i ≠ 0 → aeval t (q i) * x ^ i ≠ 0 :=
    fun i hi hc => by
      rw [hq i hi]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hc) fun e => matrix_linear_mem_lem_1702 ⟨D, hD, e⟩) (pow_ne_zero _ x0)
  have zmodDef_48 : ∀ i, aeval t (q i) * x ^ i ≠ 0 → ∃ c : K, c ≠ 0 ∧
      V.V.valuation (aeval t (q i) * x ^ i) = V.V.valuation (algebraMap K L c) * V.V.valuation x ^ i :=
    fun i h => by
      have polynomial_rings_eq_lem_1442 : q i ≠ 0 := by rintro e; rw [e, map_zero, zero_mul] at h; exact h rfl
      obtain ⟨c, c0, hc, -⟩ := poly_eventually_lem_4 V ht (q i) polynomial_rings_eq_lem_1442
      exact ⟨c, c0, by rw [map_mul, map_pow, hc]⟩
  have hlm := Finset.self_mem_range_succ p.natDegree
  obtain ⟨core_arithmetic_le_lem_4728, hi1, hmax⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => V.V.valuation (aeval t (q i) * x ^ i)) ⟨_, hlm⟩
  have hlead := coeff_ne_zero_of_val_lem _ hlm (by rwa [coeff_natDegree, Ne, leadingCoeff_eq_zero])
  have h1 : aeval t (q core_arithmetic_le_lem_4728) * x ^ core_arithmetic_le_lem_4728 ≠ 0 := fun e =>
    hlead ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hlm).trans (by rw [e, map_zero])) zero_le))
  obtain ⟨j, -, hji, h_ne_hyp_74⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ core_arithmetic_le_lem_4728 ∧
      V.V.valuation (aeval t (q j) * x ^ j) = V.V.valuation (aeval t (q core_arithmetic_le_lem_4728) * x ^ core_arithmetic_le_lem_4728) := by
    by_contra! H
    have hlt : ∀ j ∈ (Finset.range (p.natDegree + 1)).erase core_arithmetic_le_lem_4728,
        V.V.valuation (aeval t (q j) * x ^ j) < V.V.valuation (aeval t (q core_arithmetic_le_lem_4728) * x ^ core_arithmetic_le_lem_4728) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (H j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hl := Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h1) hlt
    have e2 := congrArg V.V.valuation hsum
    rw [← Finset.add_sum_erase _ _ hi1, Valuation.map_add_eq_of_lt_left _ hl, map_zero] at e2
    exact (Valuation.ne_zero_iff _).2 h1 e2
  have hj0 : aeval t (q j) * x ^ j ≠ 0 := fun e => by
    rw [e, map_zero, eq_comm, Valuation.zero_iff] at h_ne_hyp_74; exact h1 h_ne_hyp_74
  obtain ⟨ci, h_ne_zero_hyp_1016, hci⟩ := zmodDef_48 core_arithmetic_le_lem_4728 h1
  obtain ⟨val_lt_lem_128, h_step_hyp_36558, hcj⟩ := zmodDef_48 j hj0
  rw [hci, hcj] at h_ne_hyp_74
  rcases lt_or_gt_of_ne hji with h | h
  · exact val_eq_lem_448 V x0 h_ne_zero_hyp_1016 h h_ne_hyp_74.symm
  · exact val_eq_lem_448 V x0 h_step_hyp_36558 h h_ne_hyp_74

theorem polynomial_rings_eq_of_mvpoly_poly_lem_734 [IsAlgClosed K] [ArtinGaloisNs1868.V.CoreArithmeticNs2252 K L] [IsAlgClosed (ResidueField W)] (V : Comp2 L W) {t : L}
    (ht : ConvexMeasureNs1152 K V.V t) (s : Finset V.PolynomialRingsStruct14)
    (hs : LinearIndependent (ResidueField W)⟮V.zmodZmodDef t⟯ fun i : s => (i : V.PolynomialRingsStruct14))
    (l : V.PolynomialRingsStruct14 → L) (hl : ∀ y, l y ∈ V.V ∧ V.zmodZmodDef (l y) = y) : LinearIndependent K⟮t⟯ fun i : s => l i := by
  classical
  have matrix_linear_mem_lem_1702 := core_arithmetic_eq_lem_22716 V ht
  have hτ := (prime_iff_lem_42 V t).1 ht
  rw [linearIndependent_iff'] at hs ⊢
  intro s' g hg i0 matrix_linear_eq_zero_lem_1390
  by_contra hg0
  obtain ⟨D, hD, hq⟩ := core_arithmetic_exists_lem_770 matrix_linear_mem_lem_1702 s' g
  choose! q hq using hq
  have hrel : ∑ i ∈ s', aeval t (q i) * l i = 0 := by
    calc _ = ∑ i ∈ s', aeval t D * (g i • l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, hg, mul_zero]
  have polynomial_rings_eq_lem_1442 : q i0 ≠ 0 := fun e => by
    have := hq i0 matrix_linear_eq_zero_lem_1390
    rw [e, map_zero, eq_comm] at this
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hg0) (fun e => matrix_linear_mem_lem_1702 ⟨D, hD, e⟩) this
  obtain ⟨c, -, p, hp, core_arithmetic_le_lem_4728, hi1, n, hn⟩ := sqrtNormDef (W := W) s' q ⟨i0, matrix_linear_eq_zero_lem_1390, polynomial_rings_eq_lem_1442⟩
  have hmem : ∀ i ∈ s', aeval t ((p i).map W.subtype) * l i ∈ V.V := fun i _ =>
    mul_mem (core_arithmetic_eq_lem_9278 V ht.1 (p i)).1 (hl i).1
  have h_sum_hyp_324 : ∑ i ∈ s', aeval t ((p i).map W.subtype) * l i = 0 := by
    calc _ = ∑ i ∈ s', algebraMap K L c⁻¹ * (aeval t (q i) * l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hp i hi, map_mul, aeval_C, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrel, mul_zero]
  have h_step_hyp_26672 := (sum_eq_lem_1344 V s' _ hmem).2
  rw [h_sum_hyp_324, V.core_arithmetic_eq_zero_lem_196] at h_step_hyp_26672
  have h0 : ∑ i ∈ s', aeval (AdjoinSimple.gen (ResidueField W) (V.zmodZmodDef t)) ((p i).map (residue W)) •
      (i : V.PolynomialRingsStruct14) = 0 := by
    rw [h_step_hyp_26672]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V.zmod_le_lem_74 (core_arithmetic_eq_lem_9278 V ht.1 (p i)).1 (hl i).1, (core_arithmetic_eq_lem_9278 V ht.1 (p i)).2, (hl i).2,
      Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have key := congrArg (algebraMap _ V.PolynomialRingsStruct14) (hs s' _ h0 core_arithmetic_le_lem_4728 hi1)
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at key
  refine hτ ⟨(p core_arithmetic_le_lem_4728).map (residue W), fun e => ?_, key⟩
  have := congrArg (fun r => r.coeff n) e
  simp [coeff_map, hn] at this

theorem polynomial_rings_eq_lem_74 [IsAlgClosed K] [ArtinGaloisNs1868.V.CoreArithmeticNs2252 K L] [IsAlgClosed (ResidueField W)] (V : Comp2 L W) :
    ArtinGaloisNs1868.V.CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := by
  obtain ⟨t, ht⟩ := V.matrix_linear_mem_of_mvpoly_poly_lem_134
  have := ArtinGaloisNs1868.V.separable_exists_lem_6 (core_arithmetic_eq_lem_22716 V ht)
  choose l val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170 using V.combinatorics_graph_exists_of_prime_zmod_lem
  refine ⟨⟨V.zmodZmodDef t, (prime_iff_lem_42 V t).1 ht, ?_⟩⟩
  refine Module.rank_lt_aleph0_iff.1 ((_root_.rank_le (n := finrank K⟮t⟯ L) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  have := (polynomial_rings_eq_of_mvpoly_poly_lem_734 V ht s hs l fun y => ⟨val_fld_1682 y, polynomial_rings_mem_of_mvpoly_poly_lem_170 y⟩).fintype_card_le_finrank
  simpa using this

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1138
