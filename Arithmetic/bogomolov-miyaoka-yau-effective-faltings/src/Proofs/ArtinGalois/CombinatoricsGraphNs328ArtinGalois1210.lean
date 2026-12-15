import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8.CombinatoricsGraphNs328

open Filter Module Polynomial DynamicalSetting

theorem artin_galois_prop_lem_1210 {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → ArtinGaloisStruct462}
    (h : TensorLiouvilleNs154 U (B := fun _ => ArtinGaloisStruct462) φ) {κ : Type} (a : κ → K) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range a)) :
    ∀ᶠ i in U, φ i x ∈ Subfield.closure (Set.range fun t => φ i (a t)) := by
  have hle : (IntermediateField.adjoin ℚ (Set.range a)).toSubfield ≤
      h.tensorLiouvilleDef_18 fun i => Subfield.closure (Set.range fun t => φ i (a t)) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨t, rfl⟩)
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · exact (h.tensor_liouville_iff_lem_6 _ _).2 (.of_forall fun i => Subfield.subset_closure ⟨t, rfl⟩)
  exact (h.tensor_liouville_iff_lem_6 _ x).1 (hle hx)

theorem artin_galois_prop_lem_2914 {F : Type} [Field F] [Algebra F ArtinGaloisStruct462] {κ : Type} {b : κ → ArtinGaloisStruct462} (hb : ∀ t, ArtinGaloisNs846 F (b t))
    {y : ArtinGaloisStruct462} (hy : y ∈ Subfield.closure (Set.range b)) : ArtinGaloisNs846 F y := by
  have hle : Subfield.closure (Set.range b) ≤ (algebraMap F ArtinGaloisStruct462).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hb t
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hle hy
  exact ⟨c, hc⟩

theorem artin_galois_prop_lem_1502 {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → ArtinGaloisStruct462}
    (h : TensorLiouvilleNs154 U (B := fun _ => ArtinGaloisStruct462) φ) {κ : Type} (a : κ → K) (c : K)
    (hc : IsIntegral (IntermediateField.adjoin ℚ (Set.range a)) c) (hD : IsPolyFinrankLogExistsPred)
    (hpos : ∀ y : ArtinGaloisStruct462, 0 ≤ ht ![y]) :
    ∃ n : ℕ, ∀ᶠ i in U, WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => (∀ t, ArtinGaloisNs846 F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
      Real.log M ≤ n * finrank ℚ F * ht ![φ i c] ∧
        ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, IsNonarchimedean v → v M * v (φ i c) ≤ 1 := by
  set p := minpoly (IntermediateField.adjoin ℚ (Set.range a)) c with hp
  have h_step_hyp_18768 : p.Monic := minpoly.monic hc
  refine ⟨p.natDegree, ?_⟩
  have zmodDef_48 : ∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : K) * c ^ k) = 0 := by
    have h0 := minpoly.aeval (IntermediateField.adjoin ℚ (Set.range a)) c
    rw [← hp, aeval_eq_sum_range] at h0
    simpa [Algebra.smul_def] using h0
  have core_arithmetic_eq_lem_7230 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1),
      φ i (p.coeff k : K) ∈ Subfield.closure (Set.range fun t => φ i (a t)) :=
    (eventually_all_finset _).2 fun k _ => artin_galois_prop_lem_1210 h a (p.coeff k).2
  have deriv_coeff_nat_deg_le_lem_6 : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1), φ i (c ^ k) = φ i c ^ k :=
    (eventually_all_finset _).2 fun k _ => h.pow c k
  filter_upwards [core_arithmetic_eq_lem_7230, deriv_coeff_nat_deg_le_lem_6, h.card_sum_eq_lem_2 (Finset.range (p.natDegree + 1)) (fun k => (p.coeff k : K))
    (fun k => c ^ k), h.mvpoly_poly_eq_lem_20, h.one] with i h1 h2 h3 h4 h5
  intro F _ _ _ hF
  have core_arithmetic_prop_lem_2620 : ∀ k ∈ Finset.range (p.natDegree + 1), ArtinGaloisNs846 F (φ i (p.coeff k : K)) :=
    fun k hk => artin_galois_prop_lem_2914 hF (h1 k hk)
  choose! g hg using core_arithmetic_prop_lem_2620
  set q : F[X] := ∑ k ∈ Finset.range (p.natDegree + 1), C (g k) * X ^ k with hq
  have hqc : q.coeff p.natDegree = g p.natDegree := by
    rw [hq, finsetSum_coeff]
    simp
  have hgn : g p.natDegree ≠ 0 := by
    intro h0
    have core_arithmetic_eq_lem_23628 := hg p.natDegree (by simp)
    rw [h0, h_step_hyp_18768.coeff_natDegree] at core_arithmetic_eq_lem_23628
    simp only [up, map_zero, OneMemClass.coe_one, h5] at core_arithmetic_eq_lem_23628
    exact zero_ne_one core_arithmetic_eq_lem_23628
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h0 => hgn (by rw [← hqc, h0, coeff_zero])
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval (φ i c) q = 0 := by
    have e : ∀ k ∈ Finset.range (p.natDegree + 1),
        algebraMap F ArtinGaloisStruct462 (g k) * φ i c ^ k = φ i (p.coeff k : K) * φ i (c ^ k) := fun k hk => by
      rw [h2 k hk]
      exact congrArg (· * φ i c ^ k) (hg k hk)
    rw [hq, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [Finset.sum_congr rfl e, ← h3, zmodDef_48, h4]
  have IsPolyCoeffNatDegLePred6 : q.natDegree ≤ p.natDegree := by
    rw [hq]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_range] at hk
    omega
  obtain ⟨M, prop_fld_1538, diff_on_diff_exists_lem_8, core_arithmetic_eq_lem_15176⟩ := hD F (φ i c) q polynomial_rings_eq_lem_1442 witt_subspace_prop_of_mvpoly_poly_lem_138
  refine ⟨M, prop_fld_1538, diff_on_diff_exists_lem_8.trans ?_, core_arithmetic_eq_lem_15176⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 IsPolyCoeffNatDegLePred6) (Nat.cast_nonneg _)) (hpos _)

end Arithmetic2.Parshin.LinearRecurrenceNs8.CombinatoricsGraphNs328

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter Module Polynomial DynamicalSetting CombinatoricsGraphNs328

theorem combinatorics_graph_eq_lem_4948 : PolynomialRingsNs836 := by
  classical
  intro hP hS hA hD I U K _ _ _ φ κ _ a h halg A f hf
  obtain ⟨S, T, -, -, ⟨t₀, h_step_hyp_3378, ht₀⟩, hfeq⟩ := hf
  have hpos : ∀ y : ArtinGaloisStruct462, 0 ≤ ht ![y] := fun y => (hP.part.1 (Fin 1) (Fin 1) ![y] ![y] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  let c : S → K := fun s => (s : K) / t₀
  have hden : ∀ s : S, ∃ n : ℕ, ∀ᶠ i in U, WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => (∀ t, ArtinGaloisNs846 F (φ i (a t))) →
      ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ n * finrank ℚ F * ht ![φ i (c s)] ∧
        ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, IsNonarchimedean v → v M * v (φ i (c s)) ≤ 1 :=
    fun s => artin_galois_prop_lem_1502 h a (c s) (halg.isAlgebraic (c s)).isIntegral hD hpos
  choose n hn using hden
  obtain ⟨C, hC⟩ := hA I U K φ κ a h halg S c
  refine ⟨(∑ s, (n s : ℝ)) * C, ?_⟩
  filter_upwards [core_arithmetic_eventually_lem_58 h hfeq, eventually_all.2 hn, hC, h.matrix_linear_ne_zero_lem_18 ht₀,
    eventually_all.2 fun s : S => h.mul (c s) t₀] with i hf' hn' hC' h_ne_zero_hyp_1770 hmul
  intro F _ _ _ hF
  choose M prop_fld_1538 diff_on_diff_exists_lem_8 core_arithmetic_eq_lem_15176 using fun s => hn' s F hF
  have hle : ∀ s, ht ![φ i (c s)] ≤ C * (ht (fun t => φ i (a t)) + 1) := fun s =>
    ((hP.part.1 S (Fin 1) (fun j => φ i (c j)) ![φ i (c s)] fun j => Or.inr (Or.inr ⟨s, by simp⟩)).2).trans hC'
  refine ⟨∏ s, M s, Finset.prod_ne_zero_iff.2 fun s _ => prop_fld_1538 s, ?_, ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.2 (prop_fld_1538 s)]
    calc ∑ s, Real.log (M s : ℝ)
        ≤ ∑ s, (n s : ℝ) * finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) :=
          Finset.sum_le_sum fun s _ => (diff_on_diff_exists_lem_8 s).trans
            (mul_le_mul_of_nonneg_left (hle s) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = finrank ℚ F * ((∑ s, (n s : ℝ)) * C * (ht (fun t => φ i (a t)) + 1)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  · intro v hna
    have log_height_abs_le_lem : ∀ m : ℕ, v (m : ArtinGaloisStruct462) ≤ 1 := fun m =>
      hna.apply_natCast_le_one (by simp) (by simp)
    rw [hf' v]
    set τ : ConvexMeasureNs42 K := ⟨ArtinGaloisStruct462, φ i, v⟩
    have hT := (hS K T T).1 τ
    have h_eq_hyp_2232 : 0 < v ((∏ s, M s : ℕ) : ArtinGaloisStruct462) :=
      v.pos (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => prop_fld_1538 s))
    have hMs : ∀ s, v ((∏ s, M s : ℕ) : ArtinGaloisStruct462) ≤ v (M s : ArtinGaloisStruct462) := fun s => by
      rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => log_height_abs_le_lem _)
    rcases eq_or_lt_of_le hT.1 with h0 | h_prime_mem_hyp_6
    · rw [← h0, div_zero, mul_zero]
      exact zero_le_one
    rw [← mul_div_assoc, div_le_one h_prime_mem_hyp_6]
    have h_le_hyp_13786 : τ.abs_eq_lem_14 S ≤ τ.abs_eq_lem_14 T / v ((∏ s, M s : ℕ) : ArtinGaloisStruct462) := by
      refine Real.iSup_le (fun s => ?_) (div_nonneg h_prime_mem_hyp_6.le h_eq_hyp_2232.le)
      rw [le_div_iff₀ h_eq_hyp_2232]
      have hs : φ i s = φ i (c s) * φ i t₀ := by
        rw [← hmul s]
        congr 1
        exact (div_mul_cancel₀ _ ht₀).symm
      show v (φ i s) * _ ≤ _
      rw [hs, map_mul]
      calc v (φ i (c s)) * v (φ i t₀) * v ((∏ s, M s : ℕ) : ArtinGaloisStruct462)
          = v ((∏ s, M s : ℕ) : ArtinGaloisStruct462) * v (φ i (c s)) * v (φ i t₀) := by ring
        _ ≤ v (M s : ArtinGaloisStruct462) * v (φ i (c s)) * v (φ i t₀) := by gcongr; exact hMs s
        _ ≤ 1 * v (φ i t₀) := by gcongr; exact core_arithmetic_eq_lem_15176 s v hna
        _ = τ.v (τ.φ t₀) := one_mul _
        _ ≤ τ.abs_eq_lem_14 T := hT.2.2.1 t₀ h_step_hyp_3378
    calc v ((∏ s, M s : ℕ) : ArtinGaloisStruct462) * τ.abs_eq_lem_14 S ≤ v ((∏ s, M s : ℕ) : ArtinGaloisStruct462) * (τ.abs_eq_lem_14 T / v ((∏ s, M s : ℕ) : ArtinGaloisStruct462)) :=
          mul_le_mul_of_nonneg_left h_le_hyp_13786 h_eq_hyp_2232.le
      _ = τ.abs_eq_lem_14 T := mul_div_cancel₀ _ h_eq_hyp_2232.ne'

end Arithmetic2.Parshin.LinearRecurrenceNs8
