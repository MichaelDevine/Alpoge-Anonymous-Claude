module
public import Proofs.NumberField.NumberFieldPlaceMatrixLe39
public import Proofs.Convex.ConvexMeasureMatrix
public import Proofs.Measure.MeasureNumberFieldPlace
public import Proofs.Galois.GaloisNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def aux_sym_7663 : index K → InfinitePlace K
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

private def linearMapComplexDef_14 : index K → ℂ →ₗ[ℝ] ℝ
  | Sum.inl _ => Complex.reLm
  | Sum.inr w => if w.2 = 0 then Complex.reLm else Complex.imLm

private def placeLinearMapComplexDef (w : InfinitePlace K) (k : Fin n) : (index K × Fin n → ℝ) →ₗ[ℝ] ℂ :=
  if hw : w.IsReal then
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj (Sum.inl ⟨w, hw⟩, k)
  else
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k) +
      LinearMap.mulRight ℝ Complex.I ∘ₗ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)

private theorem eq_of_place_lem_47 (w : InfinitePlace K) (k : Fin n) (z : Fin n → K) :
    placeLinearMapComplexDef w k (auxDef_10532 K n z) = w.embedding (z k) := by
  unfold placeLinearMapComplexDef
  split_ifs with hw
  · simp [aux_eq_lem_2614, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, aux_eq_lem_2614,
      stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex,
      LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    exact Complex.re_add_im _

private def linearMapSumDef_5 (A : aux_sym_10109 K n) : (index K × Fin n → ℝ) →ₗ[ℝ] (index K × Fin n → ℝ) :=
  LinearMap.pi fun p => linearMapComplexDef_14 p.1 ∘ₗ ∑ k,
    LinearMap.mulLeft ℝ ((aux_sym_7663 p.1).embedding (A.inf (aux_sym_7663 p.1) p.2 k)) ∘ₗ
      placeLinearMapComplexDef (aux_sym_7663 p.1) k

private theorem sum_eq_lem_916 (A : aux_sym_10109 K n) (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    linearMapSumDef_5 A y p = linearMapComplexDef_14 p.1 (∑ k, (aux_sym_7663 p.1).embedding (A.inf (aux_sym_7663 p.1) p.2 k) *
      placeLinearMapComplexDef (aux_sym_7663 p.1) k y) := by
  simp [linearMapSumDef_5, LinearMap.sum_apply]

private theorem aux_lem_10109 (A : aux_sym_10109 K n) (z : Fin n → K) (p : index K × Fin n) :
    linearMapSumDef_5 A (auxDef_10532 K n z) p =
      linearMapComplexDef_14 p.1 ((aux_sym_7663 p.1).embedding ((A.inf (aux_sym_7663 p.1) *ᵥ z) p.2)) := by
  rw [sum_eq_lem_916]
  congr 1
  simp only [eq_of_place_lem_47, Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem injective_of_det_lem_2 (A : aux_sym_10109 K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    Function.Injective (linearMapSumDef_5 A) := by
  refine (injective_iff_map_eq_zero (linearMapSumDef_5 A)).2 fun y hy => ?_
  have hζ : ∀ w : InfinitePlace K, ∀ k, placeLinearMapComplexDef w k y = 0 := by
    intro w
    set c : Matrix (Fin n) (Fin n) ℂ := (A.inf w).map w.embedding with hc
    have h_step_35676 : c.det ≠ 0 := by
      rw [hc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero _).2 (hA w)
    have hcz : c *ᵥ (fun k => placeLinearMapComplexDef w k y) = 0 := by
      funext j
      by_cases hw : w.IsReal
      · have h1 := congrFun hy (Sum.inl ⟨w, hw⟩, j)
        rw [sum_eq_lem_916] at h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, aux_sym_7663, linearMapComplexDef_14] using h1
        · simp only [c, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
            Pi.zero_apply, Complex.zero_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [placeLinearMapComplexDef, dif_pos hw]
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
            Complex.ofRealCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, add_zero]
          rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, zero_mul]
      · have hc' := not_isReal_iff_isComplex.1 hw
        have h0 := congrFun hy (Sum.inr (⟨w, hc'⟩, 0), j)
        have h1 := congrFun hy (Sum.inr (⟨w, hc'⟩, 1), j)
        rw [sum_eq_lem_916] at h0 h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, aux_sym_7663, linearMapComplexDef_14] using h0
        · simpa [c, Matrix.mulVec, dotProduct, aux_sym_7663, linearMapComplexDef_14] using h1
    have h := Matrix.eq_zero_of_mulVec_eq_zero h_step_35676 hcz
    exact fun k => congrFun h k
  funext ⟨τ, k⟩
  rcases τ with w | ⟨w, i⟩
  · have h := hζ w.1 k
    rw [placeLinearMapComplexDef, dif_pos w.2] at h
    simpa using h
  · have h := hζ w.1 k
    rw [placeLinearMapComplexDef, dif_neg (not_isReal_iff_isComplex.2 w.2)] at h
    have aux_sym_8919 := congrArg Complex.re h
    have aux_sym_6739 := congrArg Complex.im h
    simp at aux_sym_8919 aux_sym_6739
    fin_cases i <;> simp_all

private theorem linear_map_exp_le_lem (A : aux_sym_10109 K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (p q : index K × Fin n) :
    |LinearMap.toMatrix' (linearMapSumDef_5 A) p q| ≤ 2 * n * Real.exp h₁ := by
  rw [LinearMap.toMatrix'_apply, sum_eq_lem_916]
  set e : index K × Fin n → ℝ := Pi.single q 1 with he
  have aux_sym_11019 : ∀ (τ : index K) (c : ℂ), |linearMapComplexDef_14 τ c| ≤ ‖c‖ := by
    intro τ c
    rcases τ with w | ⟨w, i⟩
    · exact Complex.abs_re_le_norm c
    · simp only [linearMapComplexDef_14]
      split_ifs
      · exact Complex.abs_re_le_norm c
      · exact Complex.abs_im_le_norm c
  have hy : ∀ r, |e r| ≤ 1 := by
    intro r
    rw [he, Pi.single_apply]
    split_ifs <;> simp
  have hζ : ∀ (w : InfinitePlace K) (k : Fin n), ‖placeLinearMapComplexDef w k e‖ ≤ 2 := by
    intro w k
    unfold placeLinearMapComplexDef
    split_ifs with hw
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
      linarith [hy (Sum.inl ⟨w, hw⟩, k)]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k),
        hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)]
  refine (aux_sym_11019 _ _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ k, ‖(aux_sym_7663 p.1).embedding (A.inf (aux_sym_7663 p.1) p.2 k) * placeLinearMapComplexDef (aux_sym_7663 p.1) k e‖
      ≤ ∑ _k : Fin n, Real.exp h₁ * 2 := sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_embedding_le_house _ _).trans (hh _ _ _)) (hζ _ _)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * n * Real.exp h₁ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem det_linear_map_ne_zero_lem_2 (A : aux_sym_10109 K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    (LinearMap.toMatrix' (linearMapSumDef_5 A)).det ≠ 0 := by
  have hinj : Function.Injective (LinearMap.toMatrix' (linearMapSumDef_5 A)).mulVec := by
    intro y y' h
    apply injective_of_det_lem_2 A hA
    simpa [LinearMap.toMatrix'_mulVec] using h
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private theorem det_linear_map_le_lem (A : aux_sym_10109 K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) :
    |(LinearMap.toMatrix' (linearMapSumDef_5 A)).det| ≤
      (Fintype.card (index K × Fin n)).factorial *
        (2 * n * Real.exp h₁) ^ Fintype.card (index K × Fin n) := by
  have h := det_le (A := LinearMap.toMatrix' (linearMapSumDef_5 A)) (abv := AbsoluteValue.abs)
    (fun p q => linear_map_exp_le_lem A hh p q)
  simpa [nsmul_eq_mul] using h

private theorem place_sum_eq_lem_3 (f : InfinitePlace K → ℝ) :
    ∑ τ : index K, f (aux_sym_7663 τ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w => (w.mult : ℝ) * f w)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, aux_sym_7663, mult_isReal,
    mult_isComplex, two_mul]

private theorem card_eq_lem_27 : Fintype.card (index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
    NumberField.mixedEmbedding.finrank (K := K)]

private def matrixDef_128 (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (Real.exp (-b w i) : ℂ) * w.embedding (A.inf w i j)

private theorem norm_exp_of_place_lem (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (j : Fin n) :
    ‖(matrixDef_128 A b w *ᵥ fun l => w.embedding (z l)) j‖ =
      Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) := by
  have h : (matrixDef_128 A b w *ᵥ fun l => w.embedding (z l)) j =
      (Real.exp (-b w j) : ℂ) * w.embedding ((A.inf w *ᵥ z) j) := by
    simp only [matrixDef_128, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul,
      Finset.mul_sum, mul_assoc]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    InfinitePlace.norm_embedding_eq]

private def placeDef_20 (hP : matrixComplexNormDef_18) (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (w : InfinitePlace K) : Equiv.Perm (Fin n) :=
  Classical.choose (hP n (matrixDef_128 A b w) fun i j => w.embedding (x i j))

private theorem of_place_exp_lem (hP : matrixComplexNormDef_18) (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : AuxNs1993 A a b x lam) (z : Fin n → K) (hz : z ∈ aux_sym_5846 A a) (h_step_18726 : z ≠ 0)
    (aux_sym_903 : ∀ w i, Real.exp (-b w (placeDef_20 hP A b x w i)) *
      w ((A.inf w *ᵥ z) (placeDef_20 hP A b x w i)) < lam i / (n * 2 ^ n)) : False := by
  obtain ⟨hli, hk⟩ := hS
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact h_step_18726 (funext fun i => i.elim0)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let aux_sym_3409 : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbx : ⇑aux_sym_3409 = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := aux_sym_3409.repr z with ht
  have aux_sym_9449 : t ≠ 0 := fun h => h_step_18726 (by
    have := aux_sym_3409.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 aux_sym_9449
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have h_step_431 : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have h_step_24349 : ∀ (y : Fin n → K) (k : ℕ),
      y ∈ aux_sym_140 x k ↔ ↑(aux_sym_3409.repr y).support ⊆ {j : Fin n | j.val < k} := by
    intro y k
    rw [aux_sym_140, ← hbx, Module.Basis.mem_span_image]
  have h_step_22737 : z ∉ aux_sym_140 x m.val := by
    rw [h_step_24349]
    intro h
    have h' : m.val < m.val := h (Finsupp.mem_support_iff.2 htm)
    exact lt_irrefl _ h'
  have hmono : ∀ i j : Fin n, i ≤ j → lam i ≤ lam j := by
    intro i j hij
    have hxj : x j ∉ aux_sym_140 x i.val := by
      rw [h_step_24349, ← hbx, aux_sym_3409.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero]
      simpa using not_lt.2 hij
    calc lam i ≤ placeExpISupDef A b (x j) := (hk i).2.2 (x j) (hk j).1 hxj
      _ = lam j := ((hk j).2.1).symm
  have h_step_41741 : 0 ≤ lam m := by rw [(hk m).2.1]; exact le_of_place_lem_61 _ _ _
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have h_step_8231 : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (aux_sym_3409.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have aux_sym_3246 : ∀ w j, Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < lam m := by
    intro w j
    set π := placeDef_20 hP A b x w with hπ
    have hspec := Classical.choose_spec (hP n (matrixDef_128 A b w) fun i j => w.embedding (x i j))
    set U := matrixDef_128 A b w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_8231, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [h_step_431 i (Fin.lt_iff_val_lt_val.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, norm_exp_of_place_lem]
      calc _ < lam i / (n * 2 ^ n) := aux_sym_903 w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono i m hi) hc.le
    have h_step_5812 : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by rw [if_pos (by omega)]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have h_step_47440 := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left h_step_5812 (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push_neg at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self h_step_41741 hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, norm_exp_of_place_lem] at h
  have aux_sym_9715 : placeExpISupDef A b z < lam m := by
    unfold placeExpISupDef
    obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace K =>
      ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    rw [← hw₀]
    obtain ⟨j₀, aux_sym_1391⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n =>
      Real.exp (-b w₀ i) * w₀ ((A.inf w₀ *ᵥ z) i))
    rw [← aux_sym_1391]
    exact aux_sym_3246 w₀ j₀
  exact absurd ((hk m).2.2 z hz h_step_22737) (not_le.2 aux_sym_9715)

private def placeMatrixLinearMapDef (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) :
    Matrix (index K × Fin n) (index K × Fin n) ℝ :=
  diagonal (fun p => Real.exp (-b (aux_sym_7663 p.1) p.2)) * LinearMap.toMatrix' (linearMapSumDef_5 A)

private theorem exp_eq_of_place_lem (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ)
    (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    (placeMatrixLinearMapDef A b *ᵥ y) p = Real.exp (-b (aux_sym_7663 p.1) p.2) * linearMapSumDef_5 A y p := by
  rw [placeMatrixLinearMapDef, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, LinearMap.toMatrix'_mulVec]

private theorem place_det_eq_lem_2 (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) :
    |(placeMatrixLinearMapDef A b).det| = Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
      |(LinearMap.toMatrix' (linearMapSumDef_5 A)).det| := by
  rw [placeMatrixLinearMapDef, det_mul, det_diagonal, abs_mul, ← Real.exp_sum,
    abs_of_pos (Real.exp_pos _), Fintype.sum_prod_type]
  congr 2
  rw [← place_sum_eq_lem_3 (fun w => ∑ j, b w j)]
  simp only [sum_neg_distrib]

private theorem exp_lt_of_place_lem (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (ρ : index K × Fin n → ℝ) (aux_sym_903 : ∀ p, |(placeMatrixLinearMapDef A b *ᵥ auxDef_10532 K n z) p| < ρ p)
    (w : InfinitePlace K) (j : Fin n) (c : ℝ) (hc : ∀ τ, aux_sym_7663 τ = w → ρ (τ, j) ≤ c) :
    Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < 2 * c := by
  set s := w.embedding ((A.inf w *ᵥ z) j) with hs
  have hwn : w ((A.inf w *ᵥ z) j) = ‖s‖ := (InfinitePlace.norm_embedding_eq w _).symm
  have he := Real.exp_pos (-b w j)
  rw [hwn]
  by_cases hw : w.IsReal
  · have h := aux_sym_903 (Sum.inl ⟨w, hw⟩, j)
    rw [exp_eq_of_place_lem, aux_lem_10109] at h
    have hsre : ‖s‖ = |s.re| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs,
        Complex.ofReal_re]
    have h_step_43467 := hc (Sum.inl ⟨w, hw⟩) rfl
    simp only [aux_sym_7663, linearMapComplexDef_14, Complex.reLm_coe] at h
    rw [abs_mul, abs_of_pos he, ← hs] at h
    rw [hsre]
    have h0 : 0 ≤ Real.exp (-b w j) * |s.re| := mul_nonneg he.le (abs_nonneg _)
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := aux_sym_903 (Sum.inr (⟨w, hcx⟩, 0), j)
    have h1 := aux_sym_903 (Sum.inr (⟨w, hcx⟩, 1), j)
    rw [exp_eq_of_place_lem, aux_lem_10109] at h0 h1
    simp only [aux_sym_7663, linearMapComplexDef_14, Complex.reLm_coe, Complex.imLm_coe] at h0 h1
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Complex.reLm_coe,
      Complex.imLm_coe] at h0 h1
    rw [abs_mul, abs_of_pos he, ← hs] at h0 h1
    have h_step_22640 := hc (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h_step_36804 := hc (Sum.inr (⟨w, hcx⟩, 1)) rfl
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have := mul_le_mul_of_nonneg_left hn he.le
    linarith

theorem lt_of_place_det_lem (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : AuxNs1993 A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0) (i : Fin n) : 0 < lam i := by
  obtain ⟨hli, hk⟩ := hS
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hx0 : x i ≠ 0 := hli.ne_zero i
  have h_step_388 : A.inf w *ᵥ x i ≠ 0 := fun h => hx0 (Matrix.eq_zero_of_mulVec_eq_zero (hA w) h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h_step_388
  have hpos : 0 < w ((A.inf w *ᵥ x i) j) := InfinitePlace.pos_iff.2 (by simpa using hj)
  rw [(hk i).2.1]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (exp_le_of_place_lem_6 A b (x i) w j)

theorem place_finrank_le_of_det_lem (hP : matrixComplexNormDef_18) (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : AuxNs1993 A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0)
    (hT : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (hn : 0 < n) :
    (∏ i, lam i / (2 * n * 2 ^ n)) ^ Module.finrank ℚ K ≤
      Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
        (((Module.finrank ℚ K * n).factorial : ℝ) *
          (2 * n * Real.exp h₁) ^ (Module.finrank ℚ K * n)) *
        ((∏ v ∈ A.T, ∏ i, placeIdealDef_2 v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n) := by
  obtain ⟨L, hd, hz, h_step_18642, h_step_25616⟩ := submodule_sqrt_le_of_place_lem A a hT
  have aux_sym_6910 := lt_of_place_det_lem A a b x lam hS hA
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set π := placeDef_20 hP A b x with hπ
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have h_step_20317 : 0 < c0 := by positivity
  set ρ : index K × Fin n → ℝ := fun p => lam ((π (aux_sym_7663 p.1)).symm p.2) / c0 with hρ
  have h_step_4685 : ∀ p, 0 < ρ p := fun p => div_pos (aux_sym_6910 _) h_step_20317
  have hG : (placeMatrixLinearMapDef A b).det ≠ 0 := by
    rw [placeMatrixLinearMapDef, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun p _ => (Real.exp_pos _).ne')
      (det_linear_map_ne_zero_lem_2 A hA)
  have h_step_7688 := det_prod_le_of_matrix_lem_8 L (placeMatrixLinearMapDef A b) hG ρ h_step_4685 (fun y hy aux_sym_903 => by
    obtain ⟨z, h_step_39597, rfl⟩ := h_step_18642 y hy
    by_contra hy0
    have h_step_18726 : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    refine of_place_exp_lem hP A a b x lam hS z h_step_39597 h_step_18726 fun w i => ?_
    have h := exp_lt_of_place_lem A b z ρ aux_sym_903 w (π w i) (lam i / c0) (fun τ hτ => by
      simp only [hρ, hτ, Equiv.symm_apply_apply, le_refl])
    calc _ < 2 * (lam i / c0) := h
      _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp)
  have hL : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ K := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ τ : index K, ∏ j, ρ (τ, j) = ∏ i, lam i / c0 := fun τ =>
      Equiv.prod_comp (π (aux_sym_7663 τ)).symm (fun i => lam i / c0)
    rw [prod_congr rfl fun τ _ => h1 τ, prod_const, card_univ, card_eq_lem_27]
  have aux_sym_6395 := det_linear_map_le_lem A hh
  rw [Fintype.card_prod, card_eq_lem_27, Fintype.card_fin] at aux_sym_6395
  rw [hL, place_det_eq_lem_2] at h_step_7688
  refine h_step_7688.trans (mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_6395 (Real.exp_pos _).le) h_step_25616
    (ZLattice.covolume_pos L _).le (by positivity))

end aux_sym_5167.AuxNs191.AuxNs380
