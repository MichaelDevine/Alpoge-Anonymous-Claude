module
public import Proofs.NumberField.NumberFieldPolyFinrank12
public import Proofs.NumberField.NumberFieldPlaceFinrank43
public import Proofs.NumberField.NumberFieldPlaceLinIndep

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

def auxDef_500 (d : ℕ) : ℕ := d * (2 * 6 ^ d + 1) ^ (d + 1) + 1

def auxDef_4992 (d : ℕ) : ℕ := 2 * d * auxDef_500 d

variable {K : Type} [Field K] [NumberField K]

private theorem of_place_lem (γ : K)
    (h : ∀ v : FinitePlace K, v γ ≤ 1) : IsIntegral ℤ γ := by
  have aux_sym_6589 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K γ ≤ 1 := by
    intro v
    have h1 := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h1
    have h2 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K γ) ≤ 1 := by exact_mod_cast h1
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp h2
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K γ aux_sym_6589
  rw [← hy, ← RingOfIntegers.coe_eq_algebraMap]
  exact RingOfIntegers.isIntegral_coe y

private theorem le_of_place_lem_25 (v : FinitePlace K) (γ : K) :
    v γ ≤ placeISupDef v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  unfold placeISupDef
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)

private theorem le_of_place_lem_100 (v : FinitePlace K) (γ : K) :
    placeISupDef v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤ auxDef_2074 (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  classical
  have hs := place_lem_9 (F := K) ![γ]
  have hfin : placeISupDef v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤
      ∏ᶠ u : FinitePlace K, placeISupDef u (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ hs (Finset.subset_insert v hs.toFinset),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _)]
    exact le_mul_of_one_le_right (zero_le_one.trans (le_of_place_lem_13 v ![γ]))
      (Finset.one_le_prod₀ fun u _ => le_of_place_lem_13 u ![γ])
  have hinf : 1 ≤ ∏ w : InfinitePlace K, placeISupDef_2 w (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (le_of_place_lem_15 w ![γ])
  unfold auxDef_2074
  exact hfin.trans (le_mul_of_one_le_left
    (zero_le_one.trans ((le_of_place_lem_13 v ![γ]).trans hfin)) hinf)

private def polyFinsetSumDef_18 (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

private theorem card_le_lem_255 (d C : ℕ) :
    (polyFinsetSumDef_18 d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold polyFinsetSumDef_18
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem poly_le_lem_85 {d C : ℕ} {p : ℤ[X]} (hp : p ∈ polyFinsetSumDef_18 d C) :
    p.natDegree ≤ d := by
  unfold polyFinsetSumDef_18 at hp
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp i.isLt

private theorem mem_of_poly_coeff_lem_6 {d C : ℕ} (p : ℤ[X]) (aux_sym_8921 : p.natDegree ≤ d)
    (hc : ∀ i, |p.coeff i| ≤ C) : p ∈ polyFinsetSumDef_18 d C := by
  unfold polyFinsetSumDef_18
  refine Finset.mem_image.mpr ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hc i)
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le aux_sym_8921)).symm

open scoped Classical in
private def algHomFinsetIUnionDef (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (polyFinsetSumDef_18 d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset

private theorem card_le_lem_264 (d C : ℕ) :
    (algHomFinsetIUnionDef K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  unfold algHomFinsetIUnionDef
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d fun p hp => ?_).trans ?_)
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (poly_le_lem_85 hp)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_lem_255 d C)

private theorem finrank_mem_of_ring_hom_complex_lem {x : K} (hx : IsIntegral ℤ x) (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 3) :
    x ∈ algHomFinsetIUnionDef K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have aux_sym_2099 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, mem_of_poly_coeff_lem_6 _ ?_ ?_, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← aux_sym_2099]
    exact minpoly.natDegree_le x
  · intro i
    have hb := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hφ i
    rw [aux_sym_2099, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hb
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

private theorem aux_eq_lem_371 {γ : K} (h0 : γ ≠ 0) {a b : ℕ} (hab : a < b)
    (h : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  have h1 : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h1

theorem aux_lem_966 : numberFieldFinrankDef_6 auxDef_4992 := by
  classical
  intro K _ _ d hd γ h_step_29846 aux_sym_5102
  subst hd
  have h_step_21006 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have aux_sym_8602 : 0 ≤ aux_sym_9179 ![γ] := aux_le_lem_3861 _
  have hE : (Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ] =
      Real.log (auxDef_2074 (Fin.cons 1 ![γ] : Fin (1 + 1) → K)) := by
    unfold aux_sym_9179 aux_decl_372
    rw [mul_div_cancel₀ _ h_step_21006.ne']
  have hN1 : (1 : ℝ) ≤ (auxDef_500 (Module.finrank ℚ K) : ℝ) := by
    unfold auxDef_500; exact_mod_cast Nat.le_add_left 1 _
  have hC : (auxDef_4992 (Module.finrank ℚ K) : ℝ) * aux_sym_9179 ![γ] =
      2 * ((auxDef_500 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ])) := by
    unfold auxDef_4992; push_cast; ring
  by_cases hint : ∀ v : FinitePlace K, v γ ≤ 1
  ·
    have h_step_10321 := of_place_lem γ hint
    by_contra hlt
    push_neg at hlt
    have h_step_26716 : 0 ≤ (Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ] := mul_nonneg h_step_21006.le aux_sym_8602
    have h_step_41736 : (auxDef_500 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ])
        ≤ 1 := by
      have := mul_nonneg (zero_le_one.trans hN1) h_step_26716
      linarith
    have aux_sym_5406 : ∀ k : Fin (auxDef_500 (Module.finrank ℚ K)), ∀ φ : K →+* ℂ,
        ‖φ (γ ^ ((k : ℕ) + 1))‖ ≤ 3 := by
      intro k φ
      have h1 := aux_lem_2701 K φ γ
      have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (auxDef_500 (Module.finrank ℚ K) : ℝ) := by
        exact_mod_cast k.isLt
      rw [map_pow, norm_pow]
      calc ‖φ γ‖ ^ ((k : ℕ) + 1)
          ≤ Real.exp ((Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ]) ^ ((k : ℕ) + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans h1) _
        _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ])) := by
            rw [← Real.exp_nat_mul] <;> congr 1 <;> push_cast <;> ring
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk h_step_26716).trans h_step_41736)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinj : Function.Injective
        fun k : Fin (auxDef_500 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1) := by
      intro a b hab
      simp only at hab
      by_contra aux_sym_8036
      have hne' : (a : ℕ) ≠ b := fun h => aux_sym_8036 (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hab' | hab'
      · exact aux_sym_5102 _ (by omega) (aux_eq_lem_371 h_step_29846 (by omega) hab)
      · exact aux_sym_5102 _ (by omega) (aux_eq_lem_371 h_step_29846 (by omega) hab.symm)
    have hcard : auxDef_500 (Module.finrank ℚ K) ≤
        (algHomFinsetIUnionDef K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (fun k : Fin (auxDef_500 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1))
        (fun k _ => finrank_mem_of_ring_hom_complex_lem (h_step_10321.pow _) (aux_sym_5406 k)) hinj.injOn
      simpa using this
    have hle := card_le_lem_264 (K := K) (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)
    unfold auxDef_500 at hcard
    rw [Nat.mul_comm] at hle
    omega
  ·
    push_neg at hint
    obtain ⟨v, aux_sym_6589⟩ := hint
    have h2 : (2 : ℝ) ≤ v γ := by
      rw [← FinitePlace.norm_embedding_eq v γ] at aux_sym_6589 ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ aux_sym_6589
    have hR : (2 : ℝ) ≤ auxDef_2074 (Fin.cons 1 ![γ] : Fin (1 + 1) → K) :=
      h2.trans ((le_of_place_lem_25 v γ).trans (le_of_place_lem_100 v γ))
    have aux_sym_5417 : Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ] := by
      rw [hE]
      exact Real.log_le_log (by norm_num) hR
    have h_step_26716 : 0 ≤ (Module.finrank ℚ K : ℝ) * aux_sym_9179 ![γ] := mul_nonneg h_step_21006.le aux_sym_8602
    have hm := mul_le_mul_of_nonneg_right hN1 h_step_26716
    rw [hC]
    linarith [Real.log_two_gt_d9]

end aux_sym_5167.AuxNs191.AuxNs380
