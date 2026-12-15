import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFin
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem prime_spectrum_fin_place_ideal_exists_lem (v : FinitePlace K) : 1 < finPlaceIdealNormIdealDef v := by
  unfold finPlaceIdealNormIdealDef
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem witt_subspace_eq_of_fin_place_lem_86 (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = finPlaceIdealNormIdealDef v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [finPlaceIdealNormIdealDef]

private theorem mvpoly_poly_fin_place_le_lem (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem ideal_norm_ideal_le_of_fin_place_lem_28 (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finPlaceIdealNormIdealDef v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := prime_spectrum_fin_place_ideal_exists_lem v
  have val_fld_4070 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := witt_subspace_eq_of_fin_place_lem_86 v val_fld_4070
  rw [hk] at hlt ⊢
  have core_arithmetic_exists_lem_758 : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc finPlaceIdealNormIdealDef v ^ k * finPlaceIdealNormIdealDef v = finPlaceIdealNormIdealDef v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem combinatorics_graph_prop_of_fin_place_lem {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem witt_subspace_le_of_fin_place_lem_8 (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

omit [NumberField K] in
private theorem witt_subspace_le_of_inf_place_lem_8 (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem witt_subspace_le_of_fin_place_lem_58 (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem witt_subspace_eq_of_fin_place_lem_22 (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) = finPlaceIdealNormIdealDef v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := witt_subspace_le_of_fin_place_lem_8 v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := witt_subspace_eq_of_fin_place_lem_86 v hyi
  have hN := prime_spectrum_fin_place_ideal_exists_lem v
  have core_arithmetic_exists_lem_758 : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg core_arithmetic_exists_lem_758]

private theorem fin_place_abs_prod_exists_lem (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v core_arithmetic_eq_lem_15176 => ?_
    simp [hx] at core_arithmetic_eq_lem_15176
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v core_arithmetic_eq_lem_15176 => ne_of_gt core_arithmetic_eq_lem_15176

private theorem log_height_log_le_lem_16 (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => witt_subspace_eq_of_fin_place_lem_22 v l
  have h_finite_hyp_166 : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => fin_place_abs_prod_exists_lem (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ finPlaceIdealNormIdealDef v ^ e v := by
    intro v j
    rw [← he v]
    have h := witt_subspace_le_of_fin_place_lem_58 v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ h_finite_hyp_166.toFinset := by
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_mulSupport] at core_arithmetic_eq_lem_15176
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < finiteNorm v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (witt_subspace_le_of_fin_place_lem_8 v l) (Ne.symm core_arithmetic_eq_lem_15176)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ h_finite_hyp_166.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply combinatorics_graph_prop_of_fin_place_lem
    intro v
    rw [map_mul]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ h_finite_hyp_166.toFinset
    · rw [← Finset.mul_prod_erase _ _ core_arithmetic_eq_lem_15176, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := ideal_norm_ideal_le_of_fin_place_lem_28 v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have h_prod_mem_hyp_4 := mvpoly_poly_fin_place_le_lem v
        (∏ u ∈ h_finite_hyp_166.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := prime_spectrum_fin_place_ideal_exists_lem v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ h_finite_hyp_166.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * finPlaceIdealNormIdealDef v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_prod_mem_hyp_4 (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finPlaceIdealNormIdealDef v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact core_arithmetic_eq_lem_15176 ((Set.Finite.mem_toFinset h_finite_hyp_166).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (mvpoly_poly_fin_place_le_lem v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, finPlaceIdealNormIdealDef]

private theorem inf_place_prop_of_prod_lem_28 (w : InfinitePlace K) (l : Fin n → K) :
    infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (witt_subspace_le_of_inf_place_lem_8 u l)
  have h0 := witt_subspace_le_of_inf_place_lem_8 w l
  calc infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ infiniteNorm w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem inf_place_prop_of_prod_lem_22 (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (witt_subspace_le_of_inf_place_lem_8 u l)

private theorem inf_place_prop_of_prod_lem_8 (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, infiniteNorm u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (inf_place_prop_of_prod_lem_28 (InfinitePlace.mk φ) l)

theorem inf_place_exp_prod_le_lem : IsFinrankLogExistsPred2 fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 h_step_hyp_16794 h_eq_hyp_7688 using fun r => log_height_log_le_lem_16 (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + listHeight L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + listHeight L)) := by
    intro r
    have hQ := inf_place_prop_of_prod_lem_22 (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [h_eq_hyp_7688 r, relativeLogHeight, mul_comm]
    have hpos : 0 < relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have core_arithmetic_exists_lem_828 : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have diff_on_diff_exists_lem_8 : Real.log (relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * formHeight (L r) := by
      rw [formHeight, affineHeight, hd]; field_simp
    have hh : formHeight (L r) ≤ listHeight L := le_ciSup (f := fun r => formHeight (L r))
      (Set.finite_range _).bddAbove r
    have hle : relativeLogHeight (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + listHeight L)) := by
      rw [← Real.exp_log hpos, diff_on_diff_exists_lem_8]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨h_step_hyp_16794 r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + listHeight L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (inf_place_prop_of_prod_lem_8 (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + listHeight L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end ExplicitBounds.WittSubspaceNs696
