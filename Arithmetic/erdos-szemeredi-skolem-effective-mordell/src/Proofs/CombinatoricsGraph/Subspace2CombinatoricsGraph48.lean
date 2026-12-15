module
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLog
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart5
public import Proofs.WittSubspace.Subspace2FinPlaceEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Polynomial

def combinatoricsGraphDef_48 (d : ℕ) : ℕ := d * (2 * 6 ^ d + 1) ^ (d + 1) + 1

def IsFinPlaceLePred2 (d : ℕ) : ℕ := 2 * d * combinatoricsGraphDef_48 d

variable {K : Type} [Field K] [NumberField K]

private theorem combinatorics_graph_prop_of_fin_place_lem (γ : K)
    (h : ∀ v : FinitePlace K, v γ ≤ 1) : IsIntegral ℤ γ := by
  have core_arithmetic_eq_lem_15176 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K γ ≤ 1 := by
    intro v
    have h1 := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h1
    have h2 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K γ) ≤ 1 := by exact_mod_cast h1
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp h2
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K γ core_arithmetic_eq_lem_15176
  rw [← hy, ← RingOfIntegers.coe_eq_algebraMap]
  exact RingOfIntegers.isIntegral_coe y

private theorem combinatorics_graph_le_of_fin_place_lem (v : FinitePlace K) (γ : K) :
    v γ ≤ finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  unfold finiteNorm
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)

private theorem combinatorics_graph_le_of_fin_place_lem_4 (v : FinitePlace K) (γ : K) :
    finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤ relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  classical
  have hs := fin_place_eq_lem_28 (F := K) ![γ]
  have hfin : finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤
      ∏ᶠ u : FinitePlace K, finiteNorm u (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ hs (Finset.subset_insert v hs.toFinset),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _)]
    exact le_mul_of_one_le_right (zero_le_one.trans (witt_subspace_le_of_fin_place_lem_8 v ![γ]))
      (Finset.one_le_prod₀ fun u _ => witt_subspace_le_of_fin_place_lem_8 u ![γ])
  have hinf : 1 ≤ ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (witt_subspace_le_of_inf_place_lem_8 w ![γ])
  unfold relativeLogHeight
  exact hfin.trans (le_mul_of_one_le_left
    (zero_le_one.trans ((witt_subspace_le_of_fin_place_lem_8 v ![γ]).trans hfin)) hinf)

private def IsCardSumLePred12 (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

private theorem card_le_lem_696 (d C : ℕ) :
    (IsCardSumLePred12 d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold IsCardSumLePred12
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem nat_deg_le_lem_128 {d C : ℕ} {p : ℤ[X]} (hp : p ∈ IsCardSumLePred12 d C) :
    p.natDegree ≤ d := by
  unfold IsCardSumLePred12 at hp
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp i.isLt

private theorem combinatorics_graph_mem_of_coeff_nat_deg_lem {d C : ℕ} (p : ℤ[X]) (IsPolyCoeffNatDegLePred6 : p.natDegree ≤ d)
    (hc : ∀ i, |p.coeff i| ≤ C) : p ∈ IsCardSumLePred12 d C := by
  unfold IsCardSumLePred12
  refine Finset.mem_image.mpr ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hc i)
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6)).symm

open scoped Classical in
private def IsCardLePred16 (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (IsCardSumLePred12 d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset

private theorem card_le_lem_730 (d C : ℕ) :
    (IsCardLePred16 K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  unfold IsCardLePred16
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d fun p hp => ?_).trans ?_)
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (nat_deg_le_lem_128 hp)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_lem_696 d C)

private theorem finrank_mem_of_norm_lem {x : K} (hx : IsIntegral ℤ x) (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 3) :
    x ∈ IsCardLePred16 K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, combinatorics_graph_mem_of_coeff_nat_deg_lem _ ?_ ?_, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← artin_galois_exists_of_submodule_matrix_lem]
    exact minpoly.natDegree_le x
  · intro i
    have hb := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hφ i
    rw [artin_galois_exists_of_submodule_matrix_lem, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hb
    have h3 : max (3 : ℝ) 1 = 3 := by norm_num
    rw [h3] at hb
    have hch : (((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℕ) : ℝ) ≤
        2 ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hr : |((minpoly ℤ x).coeff i : ℝ)| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by
      calc |((minpoly ℤ x).coeff i : ℝ)|
          ≤ 3 ^ Module.finrank ℚ K * ((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℝ) :=
            hb
        _ ≤ 3 ^ Module.finrank ℚ K * 2 ^ Module.finrank ℚ K := by gcongr
        _ = ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; norm_num
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  · rw [Multiset.mem_toFinset]
    refine (mem_roots ((minpoly.monic hx).map (algebraMap ℤ K)).ne_zero).mpr ?_
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℤ x

private theorem combinatorics_graph_eq_lem_82 {γ : K} (h0 : γ ≠ 0) {a b : ℕ} (hab : a < b)
    (h : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  have h1 : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h1

theorem finrank_lt_lem_6 : FinrankStruct6 IsFinPlaceLePred2 := by
  classical
  intro K _ _ d hd γ h_le_hyp_8336 witt_subspace_prop_of_mvpoly_poly_lem_138
  subst hd
  have h_lt_hyp_842 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have infPlaceFinPlaceDiscrDef : 0 ≤ formHeight ![γ] := witt_subspace_le_lem_472 _
  have hE : (Module.finrank ℚ K : ℝ) * formHeight ![γ] =
      Real.log (relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K)) := by
    unfold formHeight affineHeight
    rw [mul_div_cancel₀ _ h_lt_hyp_842.ne']
  have hN1 : (1 : ℝ) ≤ (combinatoricsGraphDef_48 (Module.finrank ℚ K) : ℝ) := by
    unfold combinatoricsGraphDef_48; exact_mod_cast Nat.le_add_left 1 _
  have hC : (IsFinPlaceLePred2 (Module.finrank ℚ K) : ℝ) * formHeight ![γ] =
      2 * ((combinatoricsGraphDef_48 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])) := by
    unfold IsFinPlaceLePred2; push_cast; ring
  by_cases hint : ∀ v : FinitePlace K, v γ ≤ 1
  ·
    have h_eq_hyp_1808 := combinatorics_graph_prop_of_fin_place_lem γ hint
    by_contra hlt
    push_neg at hlt
    have h_le_hyp_7470 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := mul_nonneg h_lt_hyp_842.le infPlaceFinPlaceDiscrDef
    have h_step_hyp_47216 : (combinatoricsGraphDef_48 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])
        ≤ 1 := by
      have := mul_nonneg (zero_le_one.trans hN1) h_le_hyp_7470
      linarith
    have deriv_coeff_nat_deg_le_lem_6 : ∀ k : Fin (combinatoricsGraphDef_48 (Module.finrank ℚ K)), ∀ φ : K →+* ℂ,
        ‖φ (γ ^ ((k : ℕ) + 1))‖ ≤ 3 := by
      intro k φ
      have h1 := witt_subspace_eq_lem_264 K φ γ
      have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (combinatoricsGraphDef_48 (Module.finrank ℚ K) : ℝ) := by
        exact_mod_cast k.isLt
      rw [map_pow, norm_pow]
      calc ‖φ γ‖ ^ ((k : ℕ) + 1)
          ≤ Real.exp ((Module.finrank ℚ K : ℝ) * formHeight ![γ]) ^ ((k : ℕ) + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans h1) _
        _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])) := by
            rw [← Real.exp_nat_mul] <;> congr 1 <;> push_cast <;> ring
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk h_le_hyp_7470).trans h_step_hyp_47216)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinj : Function.Injective
        fun k : Fin (combinatoricsGraphDef_48 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1) := by
      intro a b hab
      simp only at hab
      by_contra coeff_ne_zero_of_val_lem
      have hne' : (a : ℕ) ≠ b := fun h => coeff_ne_zero_of_val_lem (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hab' | hab'
      · exact witt_subspace_prop_of_mvpoly_poly_lem_138 _ (by omega) (combinatorics_graph_eq_lem_82 h_le_hyp_8336 (by omega) hab)
      · exact witt_subspace_prop_of_mvpoly_poly_lem_138 _ (by omega) (combinatorics_graph_eq_lem_82 h_le_hyp_8336 (by omega) hab.symm)
    have hcard : combinatoricsGraphDef_48 (Module.finrank ℚ K) ≤
        (IsCardLePred16 K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (fun k : Fin (combinatoricsGraphDef_48 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1))
        (fun k _ => finrank_mem_of_norm_lem (h_eq_hyp_1808.pow _) (deriv_coeff_nat_deg_le_lem_6 k)) hinj.injOn
      simpa using this
    have hle := card_le_lem_730 (K := K) (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)
    unfold combinatoricsGraphDef_48 at hcard
    rw [Nat.mul_comm] at hle
    omega
  ·
    push_neg at hint
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hint
    have h2 : (2 : ℝ) ≤ v γ := by
      rw [← FinitePlace.norm_embedding_eq v γ] at core_arithmetic_eq_lem_15176 ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ core_arithmetic_eq_lem_15176
    have hR : (2 : ℝ) ≤ relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K) :=
      h2.trans ((combinatorics_graph_le_of_fin_place_lem v γ).trans (combinatorics_graph_le_of_fin_place_lem_4 v γ))
    have diff_on_diff_exists_lem_8 : Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := by
      rw [hE]
      exact Real.log_le_log (by norm_num) hR
    have h_le_hyp_7470 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := mul_nonneg h_lt_hyp_842.le infPlaceFinPlaceDiscrDef
    have hm := mul_le_mul_of_nonneg_right hN1 h_le_hyp_7470
    rw [hC]
    linarith [Real.log_two_gt_d9]

end Arithmetic2.Roth.Subspace2
