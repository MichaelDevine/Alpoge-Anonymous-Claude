import Proofs.NumberField.NumberFieldPlaceMatrixLe56
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix Finset

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem det_prod_le_of_matrix_lem_14 {A : Type*} [CommRing A] [Nontrivial A] (abv : AbsoluteValue A ℝ)
    (Y : Matrix (Fin n) (Fin n) A) (c l : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hl : ∀ j, 0 ≤ l j)
    (hY : ∀ i j, abv (Y i j) ≤ c i * l j) :
    abv Y.det ≤ n.factorial * ((∏ i, c i) * ∏ j, l j) := by
  calc abv Y.det = abv (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, Y (σ i) i) :=
        congr_arg abv (det_apply _)
    _ ≤ ∑ σ : Equiv.Perm (Fin n), abv (Equiv.Perm.sign σ • ∏ i, Y (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, abv (Y (σ i) i) :=
        sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, (c (σ i) * l i) :=
        sum_le_sum fun σ _ => prod_le_prod₀ (fun i _ => abv.nonneg _) fun i _ => hY _ _
    _ = ∑ _σ : Equiv.Perm (Fin n), (∏ i, c i) * ∏ j, l j := by
        refine sum_congr rfl fun σ _ => ?_
        rw [prod_mul_distrib, Equiv.prod_comp σ c]
    _ = n.factorial * ((∏ i, c i) * ∏ j, l j) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem sum_le_of_place_finset_lem_3 (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K) (M :
    ℝ)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun y => v y ≤ M)
    (fun p q hp hq => (FinitePlace.add_le v p q).trans (max_le hp hq)) (by simpa using hM) hf

private theorem det_prod_le_of_place_lem (v : FinitePlace K) (Y : Matrix (Fin n) (Fin n) K) (c : Fin n →
    ℝ)
    (hc : ∀ i, 0 ≤ c i) (hY : ∀ i j, v (Y i j) ≤ c i) : v Y.det ≤ ∏ i, c i := by
  rw [det_apply]
  refine sum_le_of_place_finset_lem_3 v _ _ _ (prod_nonneg fun i _ => hc i) fun σ _ => ?_
  rw [FinitePlace.coe_apply, AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
  calc ∏ i, v.val (Y (σ i) i) ≤ ∏ i, c (σ i) :=
        prod_le_prod₀ (fun i _ => v.val.nonneg _) fun i _ => hY _ _
    _ = ∏ i, c i := Equiv.prod_comp σ c

theorem prod_le_of_finset_lem_23 {ι : Type*} (f : ι → ℝ) (hf : Function.HasFiniteMulSupport f)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (T : Finset ι) : ∏ᶠ i, f i ≤ ∏ i ∈ T, f i := by
  classical
  have hsub : Function.mulSupport f ⊆ ↑(T ∪ Set.Finite.toFinset hf) := fun i hi =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hi))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub,
    ← prod_sdiff (subset_union_left : T ⊆ T ∪ Set.Finite.toFinset hf)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i)
    (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

private theorem aux_sym_810 (v : FinitePlace K) {α : K} (hα : IsIntegral ℤ α) : v α ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨α, hα⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem lt_of_place_lem_12 (v : FinitePlace K) : 1 < placeIdealDef_2 v := by
  unfold placeIdealDef_2
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

omit [NumberField K] in
theorem det_of_matrix_lem_3 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h_step_24407 : M = (algebraMap (𝓞 K) K).mapMatrix M' := by ext i j; rfl
  rw [h_step_24407, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

private theorem place_prod_le_lem_4 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    1 ≤ ∏ w : InfinitePlace K, w α ^ w.mult := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have aux_sym_8036 : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  rw [InfinitePlace.prod_eq_abs_norm, ← hz]
  rw [← hz] at aux_sym_8036
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    exact aux_sym_8036 (map_zero _)
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs h_step_18726
  simp only [eq_intCast]
  exact_mod_cast h1

private theorem finrank_le_of_place_lem_3 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (w₀ : InfinitePlace K) :
    1 ≤ H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := by
  classical
  have h1 := place_prod_le_lem_4 hα h0
  rw [← Finset.mul_prod_erase univ (fun w : InfinitePlace K => w α ^ w.mult) (mem_univ w₀)] at h1
  have h2 : ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ ∏ w ∈ univ.erase w₀, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ ∑ w ∈ univ.erase w₀, w.mult := prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ ∑ w : InfinitePlace K, w.mult :=
          pow_le_pow_right₀ hH (sum_le_sum_of_subset (erase_subset _ _))
      _ = H ^ Module.finrank ℚ K := by rw [InfinitePlace.sum_mult_eq]
  calc (1 : ℝ) ≤ w₀ α ^ w₀.mult * ∏ w ∈ univ.erase w₀, w α ^ w.mult := h1
    _ ≤ w₀ α ^ w₀.mult * H ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (w₀.1.nonneg _) _)
    _ = H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := mul_comm _ _

private theorem place_prod_eq_lem {α : K} (h0 : α ≠ 0) :
    ∏ᶠ v : FinitePlace K, v α = (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ := by
  rw [FinitePlace.prod_eq_inv_abs_norm h0, InfinitePlace.prod_eq_abs_norm]
  push_cast
  rfl

private theorem finrank_prod_le_of_place_lem {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (S : Finset (FinitePlace K)) :
    1 ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α := by
  have hF := prod_le_of_finset_lem_23 (fun v : FinitePlace K => v α)
    (FinitePlace.hasFiniteMulSupport h0) (fun v => v.val.nonneg _)
    (fun v => aux_sym_810 v hα) S
  rw [place_prod_eq_lem h0] at hF
  have hP : ∏ w : InfinitePlace K, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, w α ^ w.mult ≤ ∏ w : InfinitePlace K, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ Module.finrank ℚ K := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hpos : 0 < ∏ w : InfinitePlace K, w α ^ w.mult :=
    lt_of_lt_of_le one_pos (place_prod_le_lem_4 hα h0)
  calc (1 : ℝ) = (∏ w : InfinitePlace K, w α ^ w.mult) * (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α :=
        mul_le_mul hP hF (inv_nonneg.2 hpos.le) (pow_nonneg (by linarith) _)

theorem le_of_place_lem_61 (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ placeExpISupDef A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (w.1.nonneg _)

private theorem exp_le_of_place_lem (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n
    → K)
    (w : InfinitePlace K) (i : Fin n) :
    w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * placeExpISupDef A b z := by
  have h := mul_le_mul_of_nonneg_left (exp_le_of_place_lem_6 A b z w i) (Real.exp_pos (b w i)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem place_det_le_lem (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : AuxNs1993 A a b x lam) :
    (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (∏ v ∈ A.T, v (A.fin v).det) *
        ∏ v ∈ A.T, ∏ i, placeIdealDef_2 v ^ a v i ≤
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
  classical
  obtain ⟨hli, hk⟩ := hS
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hX
  have h_step_45997 : IsUnit X := (linearIndependent_cols_iff_isUnit (A := X)).mp hli
  have hδ : X.det ≠ 0 := ((isUnit_iff_isUnit_det X).mp h_step_45997).ne_zero
  have h_step_47445 : IsIntegral ℤ X.det := det_of_matrix_lem_3 X fun i j => (hk j).1.1 i
  have h_step_41741 : ∀ j, 0 ≤ lam j := fun j => by rw [(hk j).2.1]; exact le_of_place_lem_61 _ _ _
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) K) i j, (M * X) i j = (M *ᵥ x j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hX]
  have hinf : ∀ w : InfinitePlace K, w (A.inf w).det * w X.det ≤
      n.factorial * (Real.exp (∑ i, b w i) * ∏ j, lam j) := by
    intro w
    rw [← map_mul, ← det_mul]
    have h := det_prod_le_of_matrix_lem_14 w.1 (A.inf w * X) (fun i => Real.exp (b w i)) lam
      (fun i => (Real.exp_pos _).le) h_step_41741 fun i j => by
        rw [hmul, (hk j).2.1]
        exact exp_le_of_place_lem A b (x j) w i
    rwa [← Real.exp_sum] at h
  have hfin : ∀ v ∈ A.T, v (A.fin v).det * v X.det ≤ ∏ i, (placeIdealDef_2 v ^ a v i)⁻¹ := by
    intro v aux_sym_6589
    rw [← map_mul, ← det_mul]
    refine det_prod_le_of_place_lem v _ _ (fun i => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
      fun i j => ?_
    rw [hmul]
    have h := (hk j).1.2 v aux_sym_6589 i
    rwa [_root_.zpow_neg, zpow_natCast] at h
  set h_step_6850 := ∏ w : InfinitePlace K, w X.det ^ w.mult with h_step_47915
  set h_step_27760 := ∏ v ∈ A.T, v X.det with h_step_27795
  set PT := ∏ v ∈ A.T, v (A.fin v).det with h_step_44540
  set NT := ∏ v ∈ A.T, ∏ i, placeIdealDef_2 v ^ a v i with h_step_38920
  have h_step_35822 : 0 < h_step_6850 := lt_of_lt_of_le one_pos (place_prod_le_lem_4 h_step_47445 hδ)
  have hF : h_step_6850⁻¹ ≤ h_step_27760 := by
    have h := prod_le_of_finset_lem_23 (fun v : FinitePlace K => v X.det)
      (FinitePlace.hasFiniteMulSupport hδ) (fun v => v.val.nonneg _)
      (fun v => aux_sym_810 v h_step_47445) A.T
    rwa [place_prod_eq_lem hδ] at h
  have h_step_50882 : 0 < NT := prod_pos fun v _ => prod_pos fun i _ =>
    pow_pos (lt_trans one_pos (lt_of_place_lem_12 v)) _
  have h_step_23816 : 0 ≤ PT := prod_nonneg fun v _ => v.val.nonneg _
  have h_step_41530 : PT * h_step_27760 ≤ NT⁻¹ := by
    rw [h_step_44540, h_step_27795, ← prod_mul_distrib, h_step_38920, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun v _ => mul_nonneg (v.val.nonneg _) (v.val.nonneg _)) fun v aux_sym_6589 => ?_
    rw [← prod_inv_distrib]
    exact hfin v aux_sym_6589
  have h_step_37502 : PT * NT ≤ h_step_6850 := by
    have h1 : PT * NT * h_step_6850⁻¹ ≤ 1 := by
      calc PT * NT * h_step_6850⁻¹ ≤ PT * NT * h_step_27760 :=
            mul_le_mul_of_nonneg_left hF (mul_nonneg h_step_23816 h_step_50882.le)
        _ = (PT * h_step_27760) * NT := by ring
        _ ≤ NT⁻¹ * NT := mul_le_mul_of_nonneg_right h_step_41530 h_step_50882.le
        _ = 1 := inv_mul_cancel₀ h_step_50882.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 h_step_35822.le
    rwa [mul_assoc, inv_mul_cancel₀ h_step_35822.ne', mul_one, one_mul] at h2
  have aux_sym_10283 : (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * h_step_6850 ≤
      ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult := by
    rw [h_step_47915, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun w _ => mul_nonneg (pow_nonneg (w.1.nonneg _) _)
      (pow_nonneg (w.1.nonneg _) _)) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (w.1.nonneg _) (w.1.nonneg _)) (hinf w) _
  have h_step_33604 : ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult =
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    ring
  calc (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * PT * NT
      = (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (PT * NT) := by ring
    _ ≤ (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * h_step_6850 :=
        mul_le_mul_of_nonneg_left h_step_37502 (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
    _ ≤ _ := aux_sym_10283
    _ = _ := h_step_33604

private theorem matrix_det_le_of_place_lem {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ} (hL : expDef_13 L h₁)
    (J : Fin n → Fin R) (w : InfinitePlace K) :
    w (Matrix.of fun i j => L (J i) j).det ≤ n.factorial * Real.exp (n * h₁) := by
  have h := det_le (A := Matrix.of fun i j => L (J i) j) (abv := w.1) (x := Real.exp h₁)
    fun i j => by
      calc w.1 (L (J i) j) = ‖w.embedding (L (J i) j)‖ :=
            (InfinitePlace.norm_embedding_eq w _).symm
        _ ≤ house (L (J i) j) := norm_embedding_le_house _ _
        _ ≤ Real.exp h₁ := (hL (J i) j).2
  rw [Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul] at h
  exact h

theorem place_det_le_of_finset_lem {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) (hL : expDef_13 L h₁)
    (hh : 0 ≤ h₁) (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin R)
    (aux_sym_5389 : FinitePlace K → Fin n → Fin R) (hF : AuxNs100 L T h_step_14247 aux_sym_5389) :
    1 ≤ ((n.factorial : ℝ) * Real.exp (n * h₁)) ^
        (Module.finrank ℚ K * Module.finrank ℚ K + Module.finrank ℚ K * R ^ n) *
      ((∏ w : InfinitePlace K, w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult) *
        ∏ v ∈ T, v ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).fin v).det) := by
  classical
  set d := Module.finrank ℚ K with hd
  set H : ℝ := n.factorial * Real.exp (n * h₁) with hH
  have h_step_6656 : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
    (Real.one_le_exp (by positivity))
  have aux_sym_6395 : ∀ J : Fin n → Fin R, ((∃ w : InfinitePlace K, h_step_14247 w = J) ∨ ∃ v ∈ T, aux_sym_5389 v = J) →
      (Matrix.of fun i j => L (J i) j).det ≠ 0 := by
    rintro J (⟨w, rfl⟩ | ⟨v, aux_sym_6589, rfl⟩)
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (h_step_14247 w i) j)).mp (hF.1 w))).ne_zero
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (aux_sym_5389 v i) j)).mp (hF.2 v aux_sym_6589))).ne_zero
  have hint : ∀ J : Fin n → Fin R, IsIntegral ℤ (Matrix.of fun i j => L (J i) j).det :=
    fun J => det_of_matrix_lem_3 _ fun i j => (hL (J i) j).1
  have hcard : Fintype.card (InfinitePlace K) ≤ d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
    exact sum_le_sum fun w _ => Nat.succ_le_of_lt InfinitePlace.mult_pos
  have hI : 1 ≤ H ^ (d * d) *
      ∏ w : InfinitePlace K, w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K,
        1 ≤ H ^ d * w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult :=
      fun w => finrank_le_of_place_lem_3 (hint (h_step_14247 w)) (aux_sym_6395 _ (Or.inl ⟨w, rfl⟩)) h_step_6656
        (fun w' => matrix_det_le_of_place_lem hL (h_step_14247 w) w') w
    have h2 : (1 : ℝ) ≤ ∏ w : InfinitePlace K,
        H ^ d * w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult := by
      exact one_le_prod₀ fun w _ => h1 w
    calc (1 : ℝ) ≤ ∏ w : InfinitePlace K,
          H ^ d * w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult := h2
      _ = (H ^ d) ^ Fintype.card (InfinitePlace K) *
          ∏ w : InfinitePlace K, w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult := by
          rw [prod_mul_distrib, prod_const, card_univ]
      _ ≤ H ^ (d * d) *
          ∏ w : InfinitePlace K, w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ h_step_6656 (Nat.mul_le_mul_left _ hcard)
  have hT : 1 ≤ H ^ (d * R ^ n) * ∏ v ∈ T, v ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).fin v).det := by
    set α : (Fin n → Fin R) → K := fun J => (Matrix.of fun i j => L (J i) j).det with hα
    have h_step_23817 : ∏ v ∈ T, v ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).fin v).det =
        ∏ J ∈ T.image aux_sym_5389, ∏ v ∈ T with aux_sym_5389 v = J, v (α J) := by
      rw [← prod_fiberwise_of_maps_to (g := aux_sym_5389) (t := T.image aux_sym_5389)
        (fun v aux_sym_6589 => mem_image_of_mem aux_sym_5389 aux_sym_6589)]
      refine prod_congr rfl fun J _ => prod_congr rfl fun v aux_sym_6589 => ?_
      show v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det = v (α J)
      rw [(mem_filter.1 aux_sym_6589).2]
    have aux_sym_5952 : ∀ J ∈ T.image aux_sym_5389, 1 ≤ H ^ d * ∏ v ∈ T with aux_sym_5389 v = J, v (α J) := by
      intro J aux_sym_5952
      obtain ⟨v, aux_sym_6589, rfl⟩ := mem_image.1 aux_sym_5952
      exact finrank_prod_le_of_place_lem (hint (aux_sym_5389 v)) (aux_sym_6395 _ (Or.inr ⟨v, aux_sym_6589, rfl⟩)) h_step_6656
        (fun w => matrix_det_le_of_place_lem hL (aux_sym_5389 v) w) _
    have h2 : (1 : ℝ) ≤ ∏ J ∈ T.image aux_sym_5389, H ^ d * ∏ v ∈ T with aux_sym_5389 v = J, v (α J) := by
      exact one_le_prod₀ aux_sym_5952
    have h_step_55692 : (T.image aux_sym_5389).card ≤ R ^ n := by
      calc (T.image aux_sym_5389).card ≤ Fintype.card (Fin n → Fin R) := card_le_univ _
        _ = R ^ n := by simp [Fintype.card_fun, Fintype.card_fin]
    rw [h_step_23817]
    calc (1 : ℝ) ≤ ∏ J ∈ T.image aux_sym_5389, H ^ d * ∏ v ∈ T with aux_sym_5389 v = J, v (α J) := h2
      _ = (H ^ d) ^ (T.image aux_sym_5389).card *
          ∏ J ∈ T.image aux_sym_5389, ∏ v ∈ T with aux_sym_5389 v = J, v (α J) := by
          rw [prod_mul_distrib, prod_const]
      _ ≤ H ^ (d * R ^ n) * ∏ J ∈ T.image aux_sym_5389, ∏ v ∈ T with aux_sym_5389 v = J, v (α J) := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun J _ => prod_nonneg fun v _ => v.val.nonneg _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ h_step_6656 (Nat.mul_le_mul_left _ h_step_55692)
  calc (1 : ℝ) ≤ (H ^ (d * d) *
        ∏ w : InfinitePlace K, w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult) *
        (H ^ (d * R ^ n) * ∏ v ∈ T, v ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).fin v).det) :=
        one_le_mul_of_one_le_of_one_le hI hT
    _ = _ := by rw [pow_add]; ring

end aux_sym_4781.AuxNs4098
