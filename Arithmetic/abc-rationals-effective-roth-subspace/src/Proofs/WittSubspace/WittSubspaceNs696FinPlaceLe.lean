import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart4
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem fin_place_le_of_inf_place_lem_6 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

private theorem inf_place_le_of_fin_place_lem (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
private theorem fin_place_le_of_inf_place_lem_4 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem inf_place_le_of_fin_place_lem_2 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

omit [NumberField K] in
private theorem witt_subspace_eq_of_inf_place_lem_10 (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infiniteNorm w (μ • x) = w μ * infiniteNorm w x := by
  unfold infiniteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem witt_subspace_eq_of_fin_place_lem_2 (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finiteNorm v (μ • x) = v μ * finiteNorm v x := by
  unfold finiteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

omit [NumberField K] in
private theorem witt_subspace_lt_of_inf_place_lem_12 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (fin_place_le_of_inf_place_lem_4 w x i)

private theorem witt_subspace_lt_of_fin_place_lem_10 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < finiteNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (inf_place_le_of_fin_place_lem_2 v x i)

private theorem fin_place_eq_lem_32 {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v core_arithmetic_eq_lem_15176
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply core_arithmetic_eq_lem_15176
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (inf_place_le_of_fin_place_lem_2 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem witt_subspace_ne_zero_lem_172 {x : Fin n → K} (hx : x ≠ 0) : 0 < relativeLogHeight x := by
  unfold relativeLogHeight
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (witt_subspace_lt_of_inf_place_lem_12 w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => witt_subspace_lt_of_fin_place_lem_10 v hx

private theorem witt_subspace_eq_lem_2034 {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeLogHeight (μ • x) = relativeLogHeight x := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (μ • x) = w μ * infiniteNorm w x :=
    fun w => witt_subspace_eq_of_inf_place_lem_10 w x μ
  have hF : ∀ v : FinitePlace K, finiteNorm v (μ • x) = v μ * finiteNorm v x := fun v => witt_subspace_eq_of_fin_place_lem_2 v x μ
  unfold relativeLogHeight
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (fin_place_eq_lem_32 hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x) := by
          ring
    _ = _ := by rw [hP, one_mul]

private theorem witt_subspace_eq_zero_lem_214 (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : affineHeight (μ • x) = affineHeight x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold affineHeight
    rw [witt_subspace_eq_lem_2034 hμ hx]

private theorem inf_place_le_lem_10 (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight x := by
  unfold relativeLogHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w x := fun w => by
    simpa [h1] using fin_place_le_of_inf_place_lem_4 w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm v x := fun v => by
    simpa [h1] using inf_place_le_of_fin_place_lem_2 v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

private theorem witt_subspace_le_lem_404 {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ affineHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← witt_subspace_eq_zero_lem_214 x (inv_ne_zero hi₀)]
  unfold affineHeight
  refine div_nonneg (Real.log_nonneg (inf_place_le_lem_10 _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀

private theorem witt_subspace_le_lem_278 {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) : affineHeight (fun i => x (e i)) ≤ affineHeight x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy rfl
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (fun i => x (e i)) ≤ infiniteNorm w x := fun w =>
    Real.iSup_le (fun i => fin_place_le_of_inf_place_lem_4 w x (e i)) (fin_place_le_of_inf_place_lem_6 w x)
  have hF : ∀ v : FinitePlace K, finiteNorm v (fun i => x (e i)) ≤ finiteNorm v x := fun v =>
    Real.iSup_le (fun i => inf_place_le_of_fin_place_lem_2 v x (e i)) (inf_place_le_of_fin_place_lem v x)
  have hR : relativeLogHeight (fun i => x (e i)) ≤ relativeLogHeight x := by
    unfold relativeLogHeight
    refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem_6 w _) _)
      fun w _ => pow_le_pow_left₀ (fin_place_le_of_inf_place_lem_6 w _) (hI w) _) ?_
      (finprod_nonneg fun v => inf_place_le_of_fin_place_lem v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem_6 w x) _)
    exact finprod_le_finprod₀ (fin_place_eq_lem_32 hy) (fun v => inf_place_le_of_fin_place_lem v _)
      (fin_place_eq_lem_32 hx) hF
  unfold affineHeight
  exact div_le_div_of_nonneg_right (Real.log_le_log (witt_subspace_ne_zero_lem_172 hy) hR) (Nat.cast_nonneg _)

private theorem witt_subspace_le_of_exp_lem_4 {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) :
    affineHeight x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : relativeLogHeight x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold relativeLogHeight
    have h1 : ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
        fun v => ⟨inf_place_le_of_fin_place_lem v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (fin_place_le_of_inf_place_lem_6 w x) _)
        fun w _ => pow_le_pow_left₀ (fin_place_le_of_inf_place_lem_6 w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => inf_place_le_of_fin_place_lem v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold affineHeight
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (witt_subspace_ne_zero_lem_172 hx)).mpr hR
  linarith

private theorem discr_abs_le_lem_6 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem ideal_norm_ideal_ne_zero_of_fin_place_lem_4 (T : Finset (FinitePlace K)) : 1 ≤ finPlaceIdealNormIdealDef_4 T := by
  unfold finPlaceIdealNormIdealDef_4
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem witt_subspace_le_lem_462 (l : Fin n → K) : 0 ≤ formHeight l := by
  unfold formHeight
  refine witt_subspace_le_lem_404 fun h => ?_
  have h0 := congr_fun h 0
  simp at h0

private theorem witt_subspace_lt_of_inf_place_fin_place_lem_2 {R : ℕ} {L : Fin R → Fin n → K} {T : Finset (FinitePlace K)}
    {h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R} {IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R}
    (hF : Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < infPlaceFinPlaceExpDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_eq_hyp_2504 w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold infPlaceFinPlaceExpDef
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w *ᵥ z) i)) i

theorem log_height_eq_lem_8 : InfPlaceFinPlaceStruct10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact witt_subspace_eq_zero_lem_214 x hμ
  · intro K _ _ n R L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (h_eq_hyp_2504 w i) ⬝ᵥ (μ • x)) / infiniteNorm w (μ • x) = w (L (h_eq_hyp_2504 w i) ⬝ᵥ x) / infiniteNorm w x := by
      intro w i
      rw [witt_subspace_eq_of_inf_place_lem_10, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ (μ • x)) / finiteNorm v (μ • x) = v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) / finiteNorm v x := by
      intro v i
      rw [witt_subspace_eq_of_fin_place_lem_2, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold lhs
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨witt_subspace_ne_zero_lem_172 hx, witt_subspace_le_lem_404 hx⟩
  · intro K _ _ m n x e hy
    exact witt_subspace_le_lem_278 x e hy
  · intro K _ _ n x h hx hint hh
    exact witt_subspace_le_of_exp_lem_4 hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => formHeight (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := witt_subspace_le_lem_278 (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := discr_abs_le_lem_6
    have h2 : 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) := Real.log_nonneg (ideal_norm_ideal_ne_zero_of_fin_place_lem_4 T)
    have h3 : 0 ≤ listHeight L := Real.iSup_nonneg fun r => witt_subspace_le_lem_462 (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold complexAnalyticDef_2
    linarith
  · intro K _ _ n R L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF a b x lam hS
    obtain ⟨hli, core_arithmetic_eq_lem_7230⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(core_arithmetic_eq_lem_7230 k).2.1]
      exact witt_subspace_lt_of_inf_place_fin_place_lem_2 hF b (hli.ne_zero k)
    · rw [(core_arithmetic_eq_lem_7230 k').2.1]
      refine (core_arithmetic_eq_lem_7230 k).2.2 (x k') (core_arithmetic_eq_lem_7230 k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)

end ExplicitBounds.WittSubspaceNs696
