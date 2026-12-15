module
public import Proofs.CoreArithmetic.Subspace2AbelianHeights574

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem det_card_le_of_matrix_lem_18 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {x : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * x ^ Fintype.card ι := by
  have h0 : ∀ σ : Equiv.Perm ι,
      ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ ≤ x ^ Fintype.card ι := by
    intro σ
    have hs : ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ = ∏ i, ‖A (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, Units.smul_def, norm_prod]
    rw [hs, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hx _ _)
  calc ‖A.det‖ = ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := by
        rw [Matrix.det_apply]
    _ ≤ ∑ σ : Equiv.Perm ι, ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, x ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => h0 σ
    _ = (Fintype.card ι).factorial * x ^ Fintype.card ι := by
        simp [Fintype.card_perm]

private theorem discr_abs_le_lem_32 {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ F) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr F : ℚ)| ≤ |Algebra.discr ℚ b| := by
  let e := (integralBasis F).indexEquiv b
  let constantZero := (integralBasis F).reindex e
  let Q : Matrix ι ι ℤ := fun i j =>
    (RingOfIntegers.basis F).repr (⟨b j, hb j⟩ : 𝓞 F) (e.symm i)
  have hP : constantZero.toMatrix b = Q.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply, Matrix.map_apply]
    exact integralBasis_repr_apply (K := F) ⟨b j, hb j⟩ (e.symm i)
  have h1 := Algebra.discr_of_matrix_vecMul (A := ℚ) (⇑constantZero) (constantZero.toMatrix b)
  rw [constantZero.toMatrix_map_vecMul b] at h1
  have h2 : Algebra.discr ℚ constantZero = (discr F : ℚ) := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have diff_det_eq_of_matrix_lem_6 : (constantZero.toMatrix b).det = (Q.det : ℚ) := by
    rw [hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hQ : Q.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [h1, h2, diff_det_eq_of_matrix_lem_6, h0]
    simp
  rw [h1, h2, diff_det_eq_of_matrix_lem_6]
  have hk : (1 : ℚ) ≤ (Q.det : ℚ) ^ 2 := by
    have h3 : (1 : ℚ) ≤ |(Q.det : ℚ)| := by exact_mod_cast Int.one_le_abs hQ
    nlinarith [sq_abs (Q.det : ℚ), abs_nonneg (Q.det : ℚ)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg (Q.det : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) hk

private theorem discr_card_le_of_norm_lem {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ F)
    {x : ℝ} (hx : ∀ (τ : F →ₐ[ℚ] ℂ) i, ‖τ (b i)‖ ≤ x) :
    |((Algebra.discr ℚ b : ℚ) : ℝ)| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι) ^ 2 := by
  have hcard : Fintype.card ι = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b]
  let e : ι ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have hn : ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ = |((Algebra.discr ℚ b : ℚ) : ℝ)| := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [← hn, h, norm_pow]
  gcongr
  exact det_card_le_of_matrix_lem_18 _ fun i j => by
    simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix] using hx (e j) i

private def IsIdealNormIdealLtPred (v : FinitePlace F) : ℕ := Ideal.absNorm v.maximalIdeal.asIdeal

private theorem prime_spectrum_lt_of_fin_place_lem (v : FinitePlace F) : 1 < IsIdealNormIdealLtPred v :=
  NumberField.HeightOneSpectrum.one_lt_absNorm (v := v.maximalIdeal)

private theorem fin_place_exists_lem_2 (v : FinitePlace F) : 1 < (IsIdealNormIdealLtPred v : ℝ) := by
  exact_mod_cast prime_spectrum_lt_of_fin_place_lem v

private theorem fin_place_ideal_norm_eq_of_prime_spectrum_lem_26 (v : FinitePlace F) {x : F} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (IsIdealNormIdealLtPred v : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
  have key : ∀ z : ℤ, (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ z : NNReal) : ℝ) =
      (IsIdealNormIdealLtPred v : ℝ) ^ z := fun z => by
    rw [NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  exact ⟨_, key _⟩

private theorem mvpoly_poly_fin_place_le_lem (v : FinitePlace F) (m : ℕ) : v (m : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := v.maximalIdeal) m

private theorem witt_subspace_le_of_fin_place_lem_114 (v : FinitePlace F) :
    v (IsIdealNormIdealLtPred v : F) ≤ (IsIdealNormIdealLtPred v : ℝ)⁻¹ := by
  have hmem : ((IsIdealNormIdealLtPred v : ℕ) : 𝓞 F) ∈ v.maximalIdeal.asIdeal := Ideal.absNorm_mem _
  have hlt : v (IsIdealNormIdealLtPred v : F) < 1 := by
    have := (FinitePlace.norm_lt_one_iff_mem (K := F) (v := v.maximalIdeal) _).mpr hmem
    rw [FinitePlace.norm_embedding_eq, map_natCast] at this
    exact this
  have hq := fin_place_exists_lem_2 v
  have coeff_ne_zero_of_val_lem : (IsIdealNormIdealLtPred v : F) ≠ 0 := Nat.cast_ne_zero.mpr (by have := prime_spectrum_lt_of_fin_place_lem v; omega)
  obtain ⟨k, hk⟩ := fin_place_ideal_norm_eq_of_prime_spectrum_lem_26 v coeff_ne_zero_of_val_lem
  rw [hk] at hlt ⊢
  have hk' : k < 0 := by
    by_contra h
    have := one_le_zpow₀ hq.le (not_lt.mp h)
    linarith
  calc (IsIdealNormIdealLtPred v : ℝ) ^ k ≤ (IsIdealNormIdealLtPred v : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hq.le (by omega)
    _ = _ := zpow_neg_one _

private theorem witt_subspace_prop_of_fin_place_lem_20 {y : F} (hy : ∀ v : FinitePlace F, v y ≤ 1) :
    IsIntegral ℤ y := by
  obtain ⟨z, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) (K := F) y fun v => by
      have h := hy (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (v := v))).mp (by exact_mod_cast h)
  exact RingOfIntegers.isIntegral_coe z

private theorem witt_subspace_le_of_fin_place_lem_14 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove 0
  simpa [finiteNorm] using this

private theorem fin_place_ne_zero_lem_8 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    v (α i) ≤ finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove
    i.succ
  simpa [finiteNorm] using this

private theorem witt_subspace_le_of_fin_place_lem_2 (v : FinitePlace F) (y : ℝ) :
    ∃ e : ℕ, y ≤ (IsIdealNormIdealLtPred v : ℝ) ^ e :=
  (pow_unbounded_of_one_lt y (fin_place_exists_lem_2 v)).imp fun _ h => h.le

private def IsFinPlaceFinPlaceLePred {n : ℕ} (α : Fin n → F) (v : FinitePlace F) : ℕ := by
  classical
  exact Nat.find (witt_subspace_le_of_fin_place_lem_2 v (finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F)))

private theorem witt_subspace_le_of_fin_place_lem_52 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) ≤ (IsIdealNormIdealLtPred v : ℝ) ^ IsFinPlaceFinPlaceLePred α v := by
  unfold IsFinPlaceFinPlaceLePred
  exact Nat.find_spec (witt_subspace_le_of_fin_place_lem_2 v _)

private theorem witt_subspace_lt_of_fin_place_lem_4 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) {k : ℕ}
    (hk : k < IsFinPlaceFinPlaceLePred α v) : (IsIdealNormIdealLtPred v : ℝ) ^ k < finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold IsFinPlaceFinPlaceLePred at hk
  exact not_le.mp (Nat.find_min _ hk)

private theorem witt_subspace_le_of_fin_place_lem_74 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) {k : ℕ}
    (hk : finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) ≤ (IsIdealNormIdealLtPred v : ℝ) ^ k) : IsFinPlaceFinPlaceLePred α v ≤ k := by
  unfold IsFinPlaceFinPlaceLePred
  exact Nat.find_min' _ hk

private theorem witt_subspace_le_of_fin_place_lem_94 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    (IsIdealNormIdealLtPred v : ℝ) ^ IsFinPlaceFinPlaceLePred α v ≤ finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hq := fin_place_exists_lem_2 v
  rcases hk : IsFinPlaceFinPlaceLePred α v with _ | k
  · simpa using witt_subspace_le_of_fin_place_lem_14 v α
  · have artin_galois_exists_of_submodule_matrix_lem := witt_subspace_lt_of_fin_place_lem_4 v α (k := k) (by omega)
    obtain ⟨j, hj⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i))
    have hj' : finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) = v ((Fin.cons 1 α : Fin (n + 1) → F) j) :=
      hj.symm
    rw [hj'] at artin_galois_exists_of_submodule_matrix_lem ⊢
    have hpos : (Fin.cons 1 α : Fin (n + 1) → F) j ≠ 0 := by
      intro h0
      rw [h0, map_zero] at artin_galois_exists_of_submodule_matrix_lem
      linarith [pow_pos (by linarith : (0 : ℝ) < IsIdealNormIdealLtPred v) k]
    obtain ⟨z, hz⟩ := fin_place_ideal_norm_eq_of_prime_spectrum_lem_26 v hpos
    rw [hz] at artin_galois_exists_of_submodule_matrix_lem ⊢
    rw [← zpow_natCast] at artin_galois_exists_of_submodule_matrix_lem ⊢
    have h_step_hyp_56120 : (k : ℤ) < z := (zpow_lt_zpow_iff_right₀ hq).mp artin_galois_exists_of_submodule_matrix_lem
    exact zpow_le_zpow_right₀ hq.le (by push_cast; omega)

private theorem fin_place_eq_lem_12 {n : ℕ} (α : Fin n → F) :
    (Function.mulSupport fun v : FinitePlace F =>
      finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F)).Finite := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace F | 1 < v (α i)}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases h : α i = 0
    · refine Set.Finite.subset Set.finite_empty fun v core_arithmetic_eq_lem_15176 => ?_
      simp only [h, map_zero, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176
      linarith
    · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport h) fun v core_arithmetic_eq_lem_15176 => ne_of_gt core_arithmetic_eq_lem_15176
  refine hfin.subset fun v core_arithmetic_eq_lem_15176 => ?_
  have h1 : 1 < finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) :=
    lt_of_le_of_ne (witt_subspace_le_of_fin_place_lem_14 v α) (Ne.symm core_arithmetic_eq_lem_15176)
  obtain ⟨j, hj⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i))
  unfold finiteNorm at h1
  rw [← hj] at h1
  refine Set.mem_iUnion.mpr ?_
  cases j using Fin.cases with
  | zero => simp at h1
  | succ i => exact ⟨i, by simpa using h1⟩

private def mvpolyPolyDerivDef {n : ℕ} (α : Fin n → F) : ℕ :=
  ∏ v ∈ (fin_place_eq_lem_12 α).toFinset, IsIdealNormIdealLtPred v ^ IsFinPlaceFinPlaceLePred α v

private theorem witt_subspace_lt_lem_162 {n : ℕ} (α : Fin n → F) : 0 < mvpolyPolyDerivDef α :=
  Finset.prod_pos fun v _ => pow_pos (by have := prime_spectrum_lt_of_fin_place_lem v; omega) _

private theorem fin_place_finite_of_prod_lem_2 {n : ℕ} (α : Fin n → F) :
    (mvpolyPolyDerivDef α : ℝ) ≤ ∏ᶠ v : FinitePlace F, finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := (fin_place_eq_lem_12 α).toFinset)
    (by simp)]
  unfold mvpolyPolyDerivDef
  push_cast
  exact Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => witt_subspace_le_of_fin_place_lem_94 v α)

private theorem witt_subspace_le_of_fin_place_lem_120 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    v (mvpolyPolyDerivDef α : F) * (IsIdealNormIdealLtPred v : ℝ) ^ IsFinPlaceFinPlaceLePred α v ≤ 1 := by
  classical
  by_cases core_arithmetic_eq_lem_15176 : v ∈ (fin_place_eq_lem_12 α).toFinset
  · obtain ⟨c', hc'⟩ : ∃ c' : ℕ, mvpolyPolyDerivDef α = IsIdealNormIdealLtPred v ^ IsFinPlaceFinPlaceLePred α v * c' :=
      ⟨_, by unfold mvpolyPolyDerivDef; rw [← Finset.mul_prod_erase _ _ core_arithmetic_eq_lem_15176]⟩
    rw [hc', Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    have h1 := witt_subspace_le_of_fin_place_lem_114 v
    have h2 := mvpoly_poly_fin_place_le_lem v c'
    have hq := fin_place_exists_lem_2 v
    have h0 : 0 ≤ v (IsIdealNormIdealLtPred v : F) := apply_nonneg v _
    calc v (IsIdealNormIdealLtPred v : F) ^ IsFinPlaceFinPlaceLePred α v * v (c' : F) * (IsIdealNormIdealLtPred v : ℝ) ^ IsFinPlaceFinPlaceLePred α v
        ≤ ((IsIdealNormIdealLtPred v : ℝ)⁻¹) ^ IsFinPlaceFinPlaceLePred α v * 1 * (IsIdealNormIdealLtPred v : ℝ) ^ IsFinPlaceFinPlaceLePred α v := by
          gcongr
      _ = 1 := by
          rw [mul_one, inv_pow, inv_mul_cancel₀ (by positivity)]
  · have hn : finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) = 1 := by
      simpa [Set.Finite.mem_toFinset, Function.mem_mulSupport] using core_arithmetic_eq_lem_15176
    have he : IsFinPlaceFinPlaceLePred α v = 0 := by
      have := witt_subspace_le_of_fin_place_lem_74 v α (k := 0) (by simp [hn])
      omega
    rw [he, pow_zero, mul_one]
    exact mvpoly_poly_fin_place_le_lem v _

private theorem witt_subspace_prop_lem_686 {n : ℕ} (α : Fin n → F) (i : Fin n) :
    IsIntegral ℤ ((mvpolyPolyDerivDef α : F) * α i) := by
  apply witt_subspace_prop_of_fin_place_lem_20
  intro v
  rw [map_mul]
  have h1 := witt_subspace_le_of_fin_place_lem_120 v α
  have h2 : v (α i) ≤ (IsIdealNormIdealLtPred v : ℝ) ^ IsFinPlaceFinPlaceLePred α v :=
    (fin_place_ne_zero_lem_8 v α i).trans (witt_subspace_le_of_fin_place_lem_52 v α)
  calc v (mvpolyPolyDerivDef α : F) * v (α i) ≤ v (mvpolyPolyDerivDef α : F) * (IsIdealNormIdealLtPred v : ℝ) ^ IsFinPlaceFinPlaceLePred α v :=
        mul_le_mul_of_nonneg_left h2 (apply_nonneg v _)
    _ ≤ 1 := h1

omit [NumberField F] in
private theorem witt_subspace_le_of_inf_place_lem_40 (w : InfinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => w ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove 0
  simpa [infiniteNorm] using this

omit [NumberField F] in
private theorem fin_place_le_of_inf_place_lem_2 (w : InfinitePlace F) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    w (α i) ≤ infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => w ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove
    i.succ
  simpa [infiniteNorm] using this

private theorem inf_place_prop_of_prod_lem_10 (w₀ : InfinitePlace F) {n : ℕ} (α : Fin n → F) :
    infiniteNorm w₀ (Fin.cons 1 α : Fin (n + 1) → F) ≤
      ∏ w : InfinitePlace F, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
  have h1 : (1 : ℝ) ≤ ∏ w ∈ Finset.univ.erase w₀,
      infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult := by
    calc (1 : ℝ) = ∏ _w ∈ Finset.univ.erase w₀, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun w _ => one_le_pow₀ (witt_subspace_le_of_inf_place_lem_40 w α))
  have h0 := witt_subspace_le_of_inf_place_lem_40 w₀ α
  calc infiniteNorm w₀ (Fin.cons 1 α : Fin (n + 1) → F)
      ≤ infiniteNorm w₀ (Fin.cons 1 α : Fin (n + 1) → F) ^ w₀.mult :=
        le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ h0)) h1

private theorem inf_place_prop_of_prod_lem_22 {n : ℕ} (α : Fin n → F) :
    1 ≤ ∏ w : InfinitePlace F, infiniteNorm w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult :=
  calc (1 : ℝ) = ∏ _w : InfinitePlace F, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => one_le_pow₀ (witt_subspace_le_of_inf_place_lem_40 w α))

private theorem inf_place_le_lem_12 (τ : F →ₐ[ℚ] ℂ) {n : ℕ} (α : Fin n → F) :
    (mvpolyPolyDerivDef α : ℝ) * infiniteNorm (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ≤
      relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold relativeLogHeight
  rw [mul_comm]
  exact mul_le_mul (inf_place_prop_of_prod_lem_10 _ α) (fin_place_finite_of_prod_lem_2 α) (Nat.cast_nonneg _)
    (zero_le_one.trans (inf_place_prop_of_prod_lem_22 α))

private theorem witt_subspace_le_lem_674 {n : ℕ} (α : Fin n → F) :
    1 ≤ relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold relativeLogHeight
  have h1 := inf_place_prop_of_prod_lem_22 α
  have h2 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace F, finiteNorm v (Fin.cons 1 α : Fin (n + 1) → F) :=
    le_trans (Nat.one_le_cast.mpr (witt_subspace_lt_lem_162 α)) (fin_place_finite_of_prod_lem_2 α)
  nlinarith

private def submoduleProdDef_2 {n : ℕ} (α : Fin n → F) (k : ℕ) : Set F :=
  {x | ∃ l : List (Fin n), l.length ≤ k ∧ x = (l.map α).prod}

private theorem inf_place_norm_le_lem_6 (τ : F →ₐ[ℚ] ℂ) {n : ℕ} (α : Fin n → F) (l : List (Fin n)) :
    ‖τ (l.map α).prod‖ ≤
      infiniteNorm (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, norm_mul, List.length_cons, pow_succ']
    have ha : ‖τ (α a)‖ ≤ infiniteNorm (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) :=
      calc ‖τ (α a)‖ = (InfinitePlace.mk τ.toRingHom) (α a) := by rw [InfinitePlace.apply]; rfl
        _ ≤ _ := fin_place_le_of_inf_place_lem_2 _ α a
    exact mul_le_mul ha ih (norm_nonneg _) (zero_le_one.trans (witt_subspace_le_of_inf_place_lem_40 _ α))

private theorem witt_subspace_prop_lem_44 {n : ℕ} (α : Fin n → F) (l : List (Fin n)) :
    IsIntegral ℤ ((mvpolyPolyDerivDef α : F) ^ l.length * (l.map α).prod) := by
  induction l with
  | nil => simpa using isIntegral_one
  | cons a l ih =>
    have h : (mvpolyPolyDerivDef α : F) ^ (a :: l).length * ((a :: l).map α).prod =
        ((mvpolyPolyDerivDef α : F) * α a) * ((mvpolyPolyDerivDef α : F) ^ l.length * (l.map α).prod) := by
      simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
      ring
    rw [h]
    exact (witt_subspace_prop_lem_686 α a).mul ih

private theorem finrank_submodule_eq_lem_52 {n : ℕ} (α : Fin n → F)
    (hα : Algebra.adjoin ℚ (Set.range α) = ⊤) :
    Submodule.span ℚ (submoduleProdDef_2 α (Module.finrank ℚ F - 1)) = ⊤ := by
  set W : ℕ → Submodule ℚ F := fun k => Submodule.span ℚ (submoduleProdDef_2 α k) with hW
  have hmono : ∀ k, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono fun x ⟨l, hl, hx⟩ => ⟨l, by omega, hx⟩
  have matrix_linear_le_lem_796 : ∀ k, (1 : F) ∈ W k := fun k => Submodule.subset_span ⟨[], by simp, by simp⟩
  have hmul : ∀ k i, ∀ x ∈ W k, α i * x ∈ W (k + 1) := by
    intro k i x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact Submodule.subset_span ⟨i :: l, by simp; omega, by simp⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  have h_step_hyp_23066 : ∀ k, W (k + 1) = W k → W k = ⊤ := by
    intro k hk
    have key : ∀ y ∈ Algebra.adjoin ℚ (Set.range α), ∀ x ∈ W k, y * x ∈ W k := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        intro x hx
        rw [← hk]
        exact hmul k i x hx
      | algebraMap r =>
        intro x hx
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ r hx
      | add y z _ _ hy hz =>
        intro x hx
        rw [add_mul]
        exact add_mem (hy x hx) (hz x hx)
      | mul y z _ _ hy hz =>
        intro x hx
        rw [mul_assoc]
        exact hy _ (hz x hx)
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Algebra.adjoin ℚ (Set.range α) := hα ▸ Algebra.mem_top
    simpa using key y hy 1 (matrix_linear_le_lem_796 k)
  have hrank : ∀ k, W k = ⊤ ∨ k + 1 ≤ Module.finrank ℚ (W k) := by
    intro k
    induction k with
    | zero =>
      right
      have coeff_ne_zero_of_val_lem : W 0 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨1, matrix_linear_le_lem_796 0, one_ne_zero⟩
      have : Module.finrank ℚ (W 0) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (Submodule.finrank_eq_zero.mp h)
      omega
    | succ k ih =>
      by_cases htop : W k = ⊤
      · left
        exact top_le_iff.mp (htop ▸ hmono k)
      rcases ih with h | h
      · exact absurd h htop
      by_cases heq : W (k + 1) = W k
      · exact absurd (h_step_hyp_23066 k heq) htop
      right
      have hlt : W k < W (k + 1) := lt_of_le_of_ne (hmono k) (Ne.symm heq)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rcases hrank (Module.finrank ℚ F - 1) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_le (W (Module.finrank ℚ F - 1))
    have h2 : Module.finrank ℚ F - 1 + 1 = Module.finrank ℚ F := Nat.sub_add_cancel hd
    refine le_antisymm h1 ?_
    calc Module.finrank ℚ F = Module.finrank ℚ F - 1 + 1 := h2.symm
      _ ≤ _ := h

theorem witt_subspace_lt_lem_46 : IsWittSubspaceEqPred1516 abelianHeightsDef_574 := by
  intro n d F _ _ hd α hα
  classical
  have core_arithmetic_exists_lem_828 : 0 < d := hd ▸ Module.finrank_pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hadj : Algebra.adjoin ℚ (Set.range α) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hα, IntermediateField.top_toSubalgebra]
  have h_submodule_hyp_2 : Submodule.span ℚ (submoduleProdDef_2 α m) = ⊤ := by
    have := finrank_submodule_eq_lem_52 α hadj
    rwa [hd, Nat.add_sub_cancel] at this
  obtain ⟨s, hs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent ℚ (submoduleProdDef_2 α m)
  have h_eq_hyp_4730 : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : s → F)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074, h_submodule_hyp_2]
  let B := Basis.mk hli h_eq_hyp_4730
  haveI : Fintype s := @Fintype.ofFinite _ (Module.Finite.finite_basis B)
  have hcard : Fintype.card s = m + 1 := by rw [← hd, Module.finrank_eq_card_basis B]
  have hc : ((mvpolyPolyDerivDef α : ℚ)) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (witt_subspace_lt_lem_162 α).ne')
  let B' := B.isUnitSMul (w := fun _ => (mvpolyPolyDerivDef α : ℚ) ^ m) (fun _ => hc.isUnit)
  have hB' : ∀ i, B' i = (mvpolyPolyDerivDef α : F) ^ m * (i : F) := by
    intro i
    simp [B', B, Basis.isUnitSMul_apply, Basis.mk_apply, Algebra.smul_def]
  have hint : ∀ i, IsIntegral ℤ (B' i) := by
    intro i
    rw [hB']
    obtain ⟨l, hl, hx⟩ := hs i.2
    rw [hx, show m = (m - l.length) + l.length by omega, pow_add, mul_assoc]
    exact ((isIntegral_natCast _).pow _).mul (witt_subspace_prop_lem_44 α l)
  set H := relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) with h_step_hyp_47006
  have hH : 1 ≤ H := witt_subspace_le_lem_674 α
  have h_step_hyp_47216 : ∀ (τ : F →ₐ[ℚ] ℂ) i, ‖τ (B' i)‖ ≤ H ^ m := by
    intro τ i
    rw [hB']
    obtain ⟨l, hl, hx⟩ := hs i.2
    rw [hx, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    have hR := witt_subspace_le_of_inf_place_lem_40 (InfinitePlace.mk τ.toRingHom) α
    calc (mvpolyPolyDerivDef α : ℝ) ^ m * ‖τ (l.map α).prod‖
        ≤ (mvpolyPolyDerivDef α : ℝ) ^ m *
            infiniteNorm (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ^ m := by
          gcongr
          exact (inf_place_norm_le_lem_6 τ α l).trans (pow_le_pow_right₀ hR hl)
      _ = ((mvpolyPolyDerivDef α : ℝ) *
            infiniteNorm (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F)) ^ m :=
          (mul_pow _ _ _).symm
      _ ≤ H ^ m := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hR))
          (inf_place_le_lem_12 τ α) m
  have h1 := discr_abs_le_lem_32 B' hint
  have h2 := discr_card_le_of_norm_lem B' h_step_hyp_47216
  rw [hcard] at h2
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h3 : |(discr F : ℝ)| ≤ (((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2 := by
    have h4 := h1
    rw [← Rat.cast_le (K := ℝ)] at h4
    push_cast at h4
    exact h4.trans h2
  have h_ne_zero_hyp_280 : 0 < H := zero_lt_one.trans_le hH
  have diff_on_diff_exists_lem_8 : Real.log |(discr F : ℝ)| ≤
      2 * (Real.log ((m + 1).factorial : ℝ) + ((m + 1 : ℝ) * m) * Real.log H) := by
    calc Real.log |(discr F : ℝ)|
        ≤ Real.log ((((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2) := Real.log_le_log hD h3
      _ = _ := by
        rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos (pow_pos h_ne_zero_hyp_280 _) _).ne',
          Real.log_pow, Real.log_pow]
        push_cast
        ring
  have hL : 0 ≤ Real.log H := Real.log_nonneg hH
  have hfac : Real.log ((m + 1).factorial : ℝ) ≤ (m + 1 : ℝ) * m := by
    have h4 : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.factorial_le_pow (m + 1)
    have h5 : Real.log ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h4
    have core_arithmetic_eq_lem_23628 : Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
      push_cast at this ⊢
      linarith
    push_cast at h5 core_arithmetic_eq_lem_23628 ⊢
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 hm]
  have hh : formHeight α = Real.log H / (m + 1 : ℝ) := by
    simp only [formHeight, affineHeight, hd, h_step_hyp_47006]
    push_cast
    rfl
  rw [hh]
  unfold abelianHeightsDef_574
  push_cast
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_eq_hyp_322 : (2 : ℝ) * (m + 1) ^ 3 * (1 + Real.log H / (m + 1)) =
      2 * (m + 1) ^ 3 + 2 * (m + 1) ^ 2 * Real.log H := by
    field_simp
  rw [h_eq_hyp_322]
  have hA : ((m + 1 : ℝ) * m) * Real.log H ≤ (m + 1) ^ 2 * Real.log H :=
    mul_le_mul_of_nonneg_right (by nlinarith) hL
  have hB : (m + 1 : ℝ) * m ≤ (m + 1) ^ 3 := by nlinarith
  linarith

end Arithmetic2.Roth.Subspace2
