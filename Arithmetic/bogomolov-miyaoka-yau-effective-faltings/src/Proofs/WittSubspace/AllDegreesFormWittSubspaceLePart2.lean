import Proofs.WittSubspace.AllDegreesFormDefsWittSubspaceExistsPart2
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset

variable {F : Type} [Field F] [NumberField F]

private lemma witt_subspace_le_of_inf_place_lem_12 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma inf_place_prop_of_sum_lem_4 (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)),
      (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

omit [NumberField F] in
private lemma witt_subspace_eq_zero_of_inf_place_lem_4 {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_470 (τ : InfinitePlace F → ℂ) (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ finrankExpDef_4 F := by
  obtain ⟨u, hu, h_eq_hyp_3334⟩ := matrix_linear_eq_lem_11342 F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
  refine ⟨a, fun w => ?_⟩
  have h := h_eq_hyp_3334 w
  rw [mul_one] at h
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real,
      norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h

private def infPlaceInfPlaceDef_4 (w : InfinitePlace F) (j : ℕ) : ℤ :=
  if ((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit j then -1 else 1

private lemma witt_subspace_eq_of_inf_place_lem_50 (w : InfinitePlace F) (j : ℕ) :
    infPlaceInfPlaceDef_4 w j * infPlaceInfPlaceDef_4 w j = 1 := by
  unfold infPlaceInfPlaceDef_4; split_ifs <;> norm_num

private lemma inf_place_card_norm_lt_lem (w : InfinitePlace F) (j : ℕ) : ‖((infPlaceInfPlaceDef_4 w j : ℤ) : ℂ)‖ = 1 := by
  unfold infPlaceInfPlaceDef_4; split_ifs <;> simp

private lemma inf_place_finrank_card_le_lem_2 : Fintype.card (InfinitePlace F) < 2 ^ zmod_eq_of_measurable_lem F := by
  have h1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← sum_mult_eq]
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w _ => mult_pos
  have h2 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  calc _ ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h1.trans h2
    _ < 2 ^ zmod_eq_of_measurable_lem F := Nat.pow_lt_pow_right (by norm_num) (by unfold zmod_eq_of_measurable_lem; omega)

private lemma witt_subspace_ne_of_inf_place_lem {w v : InfinitePlace F} (h : w ≠ v) :
    ∃ i : Fin (zmod_eq_of_measurable_lem F), infPlaceInfPlaceDef_4 w i ≠ infPlaceInfPlaceDef_4 v i := by
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_not] at coeff_ne_zero_of_val_lem
  apply h
  apply (Fintype.equivFin (InfinitePlace F)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < zmod_eq_of_measurable_lem F
  · have := coeff_ne_zero_of_val_lem ⟨i, hi⟩
    simp only [infPlaceInfPlaceDef_4] at this
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit i)
      with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) v : ℕ).testBit i)
      with h2 | h2 <;> simp_all
  · have h2 : 2 ^ zmod_eq_of_measurable_lem F ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) w).2.trans inf_place_finrank_card_le_lem_2) h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) v).2.trans inf_place_finrank_card_le_lem_2) h2)]

private lemma polynomial_rings_le_lem_1748 {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hnt : n * t ≤ 1) :
    (1 + t) ^ n ≤ 1 + 2 * n * t := by
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h0 : (0 : ℝ) ≤ n * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := n * t) (by rw [abs_of_nonneg h0]; exact hnt)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (n * t) - 1)]

private lemma card_norm_prod_le_lem {n : ℕ} (z c : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j, ‖c j‖ ≤ 1) (hz : ∀ j, ‖z j - c j‖ ≤ a) :
    ‖∏ j, z j - ∏ j, c j‖ ≤ (1 + a) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun j => z j.succ) (fun j => c j.succ) (fun j => hc _) (fun j => hz _)
    have hc1 : ‖∏ j : Fin n, c j.succ‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc _)
    have h2 : ‖∏ j : Fin n, z j.succ‖ ≤ (1 + a) ^ n := by
      have := norm_sub_norm_le (∏ j : Fin n, z j.succ) (∏ j : Fin n, c j.succ)
      linarith
    have e : z 0 * ∏ j : Fin n, z j.succ - c 0 * ∏ j : Fin n, c j.succ =
        (z 0 - c 0) * ∏ j : Fin n, z j.succ +
          c 0 * (∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ) := by ring
    rw [e]
    calc _ ≤ ‖z 0 - c 0‖ * ‖∏ j : Fin n, z j.succ‖ +
          ‖c 0‖ * ‖∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ a * (1 + a) ^ n + 1 * ((1 + a) ^ n - 1) :=
          add_le_add (mul_le_mul (hz 0) h2 (norm_nonneg _) ha)
            (mul_le_mul (hc 0) h1 (norm_nonneg _) zero_le_one)
      _ = (1 + a) ^ (n + 1) - 1 := by ring

private lemma prod_mem_lem_274 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (a b : Fin r → ℤ) :
    value_2 s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) = ∏ j, ((a j : R) * s j + b j) := by
  unfold value_2 absProdMatrixDef
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty, Finset.compl_eq_univ_sdiff]
  push_cast
  rw [Finset.prod_mul_distrib]
  ring

open Classical in
private def IsInfPlaceNormAbsEqZeroPred (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0

private lemma inf_place_abs_le_of_norm_lem (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (h_sum_hyp_8 : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k) - G * IsInfPlaceNormAbsEqZeroPred k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤
      ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with h_step_hyp_43226
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ :=
    fun k => (mult k.1 : ℝ) * (k.1.embedding x * IsInfPlaceNormAbsEqZeroPred k k.1).re with h_step_hyp_22732
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * IsInfPlaceNormAbsEqZeroPred k v)).re with h_eq_hyp_7114
  have matrix_linear_mem_lem_1702 : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [inf_place_prop_of_sum_lem_4]
    have h_finrank_le_hyp_18 : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * IsInfPlaceNormAbsEqZeroPred k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [h_step_hyp_22732]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ core_arithmetic_eq_lem_15176; simp [IsInfPlaceNormAbsEqZeroPred, core_arithmetic_eq_lem_15176]
      · simp
    rw [h_finrank_le_hyp_18, h_eq_hyp_7114, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * IsInfPlaceNormAbsEqZeroPred k v) +
      v.embedding x * (v.embedding (b k) - G * IsInfPlaceNormAbsEqZeroPred k v) by ring, Complex.add_re]
    ring
  have h_eq_hyp_1326 : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) *
        (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [h_step_hyp_22732, IsInfPlaceNormAbsEqZeroPred, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one,
        one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (witt_subspace_eq_zero_of_inf_place_lem_4 hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * IsInfPlaceNormAbsEqZeroPred k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have h_step_hyp_30420 : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, h_step_hyp_43226, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * IsInfPlaceNormAbsEqZeroPred k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (h_sum_hyp_8 v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [matrix_linear_mem_lem_1702, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left h_eq_hyp_1326 hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

private lemma inf_place_le_of_sum_lem (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  witt_subspace_le_of_inf_place_lem_12 x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)

private lemma witt_subspace_eq_of_inf_place_finrank_lem (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (h_step_hyp_7268 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (h_sum_hyp_8 : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k : F) - G * IsInfPlaceNormAbsEqZeroPred k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) :
    IsFinrankFinrankExistsPred (fun i => b (κ i)) G := by
  refine ⟨fun i => h_step_hyp_7268 _, ?_⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := inf_place_abs_le_of_norm_lem (fun k => (b k : F)) hG h_sum_hyp_8
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| =
      ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
    (Fintype.sum_equiv κ _ _ fun i => rfl).symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := polynomial_rings_le_of_mvpoly_poly_lem_152 x
    rw [hsum, hx] at h0
    simp only [Pi.zero_apply, Rat.cast_zero, abs_zero, Finset.sum_const_zero] at h0
    have hS : ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ 0 := by
      by_contra hneg
      have : 0 < G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x := by
        have := not_le.1 hneg; positivity
      linarith
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hw : InfinitePlace.mk φ x ≤ 0 :=
      (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
        ((Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x) (fun w _ => by positivity)
          (Finset.mem_univ (InfinitePlace.mk φ))).trans hS)
    rw [InfinitePlace.apply] at hw
    exact (map_eq_zero φ).1 (norm_le_zero_iff.1 hw)
  have hdim : finrank ℚ F = finrank ℚ (Fin (finrank ℚ F) → ℚ) := by simp
  let e := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ y, Φ (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun i => e.symm (Pi.single i 1), fun i j => ?_, fun i => ?_⟩
  · have := congr_fun (he (Pi.single i 1)) j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  · have h := polynomial_rings_le_of_mvpoly_poly_lem_152 (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤
        (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (inf_place_le_of_sum_lem _) hG.le
      _ ≤ 4 := by nlinarith

private lemma witt_subspace_eq_of_inf_place_lem_2 {w v : InfinitePlace F} {j : ℕ}
    (h : infPlaceInfPlaceDef_4 w j ≠ infPlaceInfPlaceDef_4 v j) : infPlaceInfPlaceDef_4 w j * infPlaceInfPlaceDef_4 v j = -1 := by
  unfold infPlaceInfPlaceDef_4 at *; split_ifs at * <;> simp_all

private lemma norm_le_of_inf_place_lem_4 (w v : InfinitePlace F) (j : ℕ) :
    ‖(((infPlaceInfPlaceDef_4 w j * infPlaceInfPlaceDef_4 v j : ℤ) : ℂ) + 1) / 2‖ ≤ 1 := by
  unfold infPlaceInfPlaceDef_4; split_ifs <;> norm_num

private def infPlaceInfPlaceDef_2 (k : Σ w : InfinitePlace F, Fin (mult w)) : Fin (zmod_eq_of_measurable_lem F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then 0 else 1) (fun j => infPlaceInfPlaceDef_4 k.1 j)

private def infPlaceDef_10 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Fin (zmod_eq_of_measurable_lem F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then (g : ℤ) else 0) (fun _ => (g : ℤ))

private def infPlaceDef_40 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Finset (Fin (zmod_eq_of_measurable_lem F + 1)) → ℤ :=
  fun J => (∏ j ∈ J, infPlaceInfPlaceDef_2 k j) * ∏ j ∈ Jᶜ, infPlaceDef_10 g k j

open Classical in
private def infPlaceDef_24 (g : ℕ) (j : Fin (zmod_eq_of_measurable_lem F + 1)) (v : InfinitePlace F) : ℂ :=
  Fin.lastCases (motive := fun _ => ℂ) (if IsReal v then (g : ℂ) else g * Complex.I)
    (fun i => (infPlaceInfPlaceDef_4 v i : ℂ) * g) j

private lemma norm_eq_of_inf_place_lem_6 (g : ℕ) (j : Fin (zmod_eq_of_measurable_lem F + 1)) (v : InfinitePlace F) :
    ‖infPlaceDef_24 g j v‖ = g := by
  induction j using Fin.lastCases with
  | last => simp only [infPlaceDef_24, Fin.lastCases_last]; split_ifs <;> simp
  | cast i =>
    have : |((infPlaceInfPlaceDef_4 v i : ℤ) : ℝ)| = 1 := by unfold infPlaceInfPlaceDef_4; split_ifs <;> simp
    simp [infPlaceDef_24, this]

private lemma prod_mem_lem_136 {r : ℕ} (s : Fin r → 𝓞 F) (a b : Fin r → ℤ) (φ : F →+* ℂ) :
    φ ((value_2 s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) : 𝓞 F) : F) =
      ∏ j, ((a j : ℂ) * φ (s j) + b j) := by
  rw [prod_mem_lem_274]; simp [map_prod]

private lemma norm_le_of_inf_place_lem {g : ℕ} (hg : 0 < g) (s : Fin (zmod_eq_of_measurable_lem F + 1) → 𝓞 F)
    (hs : ∀ j v, ‖v.embedding (s j : F) - infPlaceDef_24 g j v‖ ≤ finrankExpDef_4 F)
    (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) :
    ‖v.embedding ((value_2 s (infPlaceDef_40 g k) : 𝓞 F) : F) -
        (((2 * g) ^ zmod_eq_of_measurable_lem F * g : ℝ) : ℂ) * IsInfPlaceNormAbsEqZeroPred k v‖ ≤
      ((2 * g) ^ zmod_eq_of_measurable_lem F * g : ℝ) * ((1 + finrankExpDef_4 F / g) ^ (zmod_eq_of_measurable_lem F + 1) - 1) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have matrix_linear_mem_lem_2216 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hμ : 0 ≤ finrankExpDef_4 F := (norm_nonneg _).trans (hs 0 v)
  let sc : Fin (zmod_eq_of_measurable_lem F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) (g : ℂ)
    (fun _ => 2 * (g : ℂ))
  have mvpoly_poly_supp_mem_lem_114 : ∀ j, sc j ≠ 0 := by
    intro j; induction j using Fin.lastCases with
    | last => simpa [sc] using matrix_linear_mem_lem_2216
    | cast i => simpa [sc] using matrix_linear_mem_lem_2216
  let Z : Fin (zmod_eq_of_measurable_lem F + 1) → ℂ := fun j =>
    ((infPlaceInfPlaceDef_2 k j : ℂ) * v.embedding (s j) + infPlaceDef_10 g k j) / sc j
  let C : Fin (zmod_eq_of_measurable_lem F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ)
    (if (k.2 : ℕ) = 0 then 1 else infPlaceDef_24 g (Fin.last _) v / g)
    (fun i => (((infPlaceInfPlaceDef_4 k.1 i * infPlaceInfPlaceDef_4 v i : ℤ) : ℂ) + 1) / 2)
  have h_eq_hyp_2418 : v.embedding ((value_2 s (infPlaceDef_40 g k) : 𝓞 F) : F) =
      (((2 * g) ^ zmod_eq_of_measurable_lem F * g : ℝ) : ℂ) * ∏ j, Z j := by
    unfold infPlaceDef_40
    rw [prod_mem_lem_136]
    have h1 : ∀ j, (infPlaceInfPlaceDef_2 k j : ℂ) * v.embedding (s j) + infPlaceDef_10 g k j = sc j * Z j :=
      fun j => (mul_div_cancel₀ _ (mvpoly_poly_supp_mem_lem_114 j)).symm
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    simp [sc]
  have hT : IsInfPlaceNormAbsEqZeroPred k v = ∏ j, C j := by
    by_cases core_arithmetic_eq_lem_15176 : v = k.1
    · rw [IsInfPlaceNormAbsEqZeroPred, Fin.prod_univ_castSucc]
      simp only [core_arithmetic_eq_lem_15176, ↓reduceIte]
      have h1 : ∀ i : Fin (zmod_eq_of_measurable_lem F), C i.castSucc = 1 := by
        intro i
        simp only [C, Fin.lastCases_castSucc, core_arithmetic_eq_lem_15176, witt_subspace_eq_of_inf_place_lem_50]
        norm_num
      simp only [h1, Finset.prod_const_one, one_mul, C, Fin.lastCases_last]
      split_ifs with ht
      · rfl
      · have hnr : ¬ IsReal v := by
          intro hr
          have hm : mult k.1 = 1 := mult_isReal ⟨k.1, core_arithmetic_eq_lem_15176 ▸ hr⟩
          have := k.2.2
          omega
        simp only [infPlaceDef_24, Fin.lastCases_last, hnr, ↓reduceIte]
        field_simp
    · obtain ⟨i, hi⟩ := witt_subspace_ne_of_inf_place_lem (Ne.symm core_arithmetic_eq_lem_15176)
      rw [IsInfPlaceNormAbsEqZeroPred]
      simp only [core_arithmetic_eq_lem_15176, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
      have h' : ((infPlaceInfPlaceDef_4 k.1 i : ℂ) * infPlaceInfPlaceDef_4 v i) = -1 := by
        exact_mod_cast witt_subspace_eq_of_inf_place_lem_2 hi
      simp only [C, Fin.lastCases_castSucc, Int.cast_mul, h']
      ring
  have hC : ∀ j, ‖C j‖ ≤ 1 := by
    intro j; induction j using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      split_ifs with ht
      · simp
      · rw [norm_div, norm_eq_of_inf_place_lem_6, Complex.norm_natCast, div_self hg'.ne']
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact norm_le_of_inf_place_lem_4 _ _ _
  have IsConvexMeasureExistsPred82 : ∀ j, ‖Z j - C j‖ ≤ finrankExpDef_4 F / g := by
    intro j; induction j using Fin.lastCases with
    | last =>
      have h := hs (Fin.last _) v
      simp only [Z, C, sc, infPlaceInfPlaceDef_2, infPlaceDef_10, Fin.lastCases_last]
      split_ifs with ht
      · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, div_self matrix_linear_mem_lem_2216, sub_self,
          norm_zero]
        positivity
      · simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
        rw [← sub_div, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right h hg'.le
    | cast i =>
      have h := hs i.castSucc v
      simp only [infPlaceDef_24, Fin.lastCases_castSucc] at h
      simp only [Z, C, sc, infPlaceInfPlaceDef_2, infPlaceDef_10, Fin.lastCases_castSucc]
      have e : ((infPlaceInfPlaceDef_4 k.1 i : ℂ) * v.embedding (s i.castSucc) + ((g : ℤ) : ℂ)) / (2 * g) -
          (((infPlaceInfPlaceDef_4 k.1 i * infPlaceInfPlaceDef_4 v i : ℤ) : ℂ) + 1) / 2 = (infPlaceInfPlaceDef_4 k.1 i : ℂ) *
            (v.embedding (s i.castSucc) - (infPlaceInfPlaceDef_4 v i : ℂ) * g) / (2 * g) := by
        field_simp; push_cast; ring
      rw [e, norm_div, norm_mul, inf_place_card_norm_lt_lem, one_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat]
      calc _ ≤ finrankExpDef_4 F / (2 * g) := div_le_div_of_nonneg_right h (by positivity)
        _ ≤ finrankExpDef_4 F / g := div_le_div_of_nonneg_left hμ hg' (by linarith)
  rw [h_eq_hyp_2418, hT, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (card_norm_prod_le_lem Z C (by positivity) hC IsConvexMeasureExistsPred82)
    (by positivity)

private lemma abs_le_of_inf_place_lem (k : Σ w : InfinitePlace F, Fin (mult w)) (j : Fin (zmod_eq_of_measurable_lem F + 1)) :
    |(infPlaceInfPlaceDef_2 k j : ℝ)| ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp only [infPlaceInfPlaceDef_2, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp only [infPlaceInfPlaceDef_2, Fin.lastCases_castSucc]; unfold infPlaceInfPlaceDef_4; split_ifs <;> simp

private lemma abs_le_of_inf_place_lem_2 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w))
    (j : Fin (zmod_eq_of_measurable_lem F + 1)) : |(infPlaceDef_10 g k j : ℝ)| ≤ g := by
  induction j using Fin.lastCases with
  | last => simp only [infPlaceDef_10, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp [infPlaceDef_10]

theorem finrank_le_lem_158 : InfPlaceFinrankLogStruct6 := by
  intro F _ _ g hg
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (2 : ℝ) ≤ zmod_eq_of_measurable_lem F := by
    have : 2 ≤ zmod_eq_of_measurable_lem F := by unfold zmod_eq_of_measurable_lem; omega
    exact_mod_cast this
  have hμ : 0 < finrankExpDef_4 F := by unfold finrankExpDef_4; positivity
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have h_le_hyp_7400 : 0 < g := by exact_mod_cast hg0
  have h_le_hyp_4568 : 2 ≤ (zmod_eq_of_measurable_lem F : ℝ) * finrank ℚ F := by nlinarith
  have hμg : 16 * finrankExpDef_4 F ≤ g := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_4568 hμ.le]
  set t := finrankExpDef_4 F / g with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have core_arithmetic_eq_lem_3266 : 8 * zmod_eq_of_measurable_lem F * finrank ℚ F * t ≤ 1 := by
    have : 8 * (zmod_eq_of_measurable_lem F : ℝ) * finrank ℚ F * t =
        8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F / g := by
      rw [ht]; ring
    rw [this, div_le_one hg0]
    exact hg
  have deriv_coeff_nat_deg_le_lem_6 : (1 + t) ^ (zmod_eq_of_measurable_lem F + 1) - 1 ≤ 3 / (8 * finrank ℚ F) := by
    have hdt : 0 ≤ (finrank ℚ F : ℝ) * t := by positivity
    have h1 := polynomial_rings_le_lem_1748 (zmod_eq_of_measurable_lem F + 1) matrix_linear_exists_lem_1318 (by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt, mul_nonneg (sub_nonneg.2 hd) matrix_linear_exists_lem_1318])
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt]
  have hex : ∀ j, ∃ a : 𝓞 F, ∀ v : InfinitePlace F,
      ‖v.embedding (a : F) - infPlaceDef_24 g j v‖ ≤ finrankExpDef_4 F := by
    intro j
    apply polynomial_rings_prop_of_mvpoly_poly_lem_470
    intro w hw
    induction j using Fin.lastCases with
    | last => simp [infPlaceDef_24, hw]
    | cast i => simp [infPlaceDef_24]
  choose s hs using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  have h_step_hyp_47996 := norm_le_of_inf_place_lem h_le_hyp_7400 s hs
  set G : ℝ := (2 * g) ^ zmod_eq_of_measurable_lem F * g with hG
  have h_ne_zero_hyp_1506 : 0 < G := by positivity
  have hX : G * ((1 + t) ^ (zmod_eq_of_measurable_lem F + 1) - 1) ≤ 3 / 8 * G / finrank ℚ F := by
    rw [mul_comm, div_eq_mul_inv]
    calc ((1 + t) ^ (zmod_eq_of_measurable_lem F + 1) - 1) * G ≤ 3 / (8 * finrank ℚ F) * G :=
          mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 h_ne_zero_hyp_1506.le
      _ = 3 / 8 * G * (finrank ℚ F : ℝ)⁻¹ := by field_simp
  have hX1 : G * ((1 + t) ^ (zmod_eq_of_measurable_lem F + 1) - 1) ≤ G := by
    refine hX.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, fun i => infPlaceDef_40 g (κ i), fun i => ⟨?_, fun w => ?_⟩, ?_, fun i J => ?_⟩
  · refine witt_subspace_le_of_inf_place_lem_12 _ (by positivity) fun w => ?_
    rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (w.embedding (s i : F)) (infPlaceDef_24 g i w)
    rw [norm_eq_of_inf_place_lem_6] at h1
    linarith [hs i w]
  · rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (infPlaceDef_24 g i w) (w.embedding (s i : F))
    rw [norm_sub_rev, norm_eq_of_inf_place_lem_6] at h1
    linarith [hs i w]
  · apply witt_subspace_eq_of_inf_place_finrank_lem (fun k => value_2 s (infPlaceDef_40 g k)) h_ne_zero_hyp_1506 _ _ κ
    · intro k
      refine witt_subspace_le_of_inf_place_lem_12 _ (by positivity) fun v => ?_
      rw [← norm_embedding_eq]
      have h1 := h_step_hyp_47996 k v
      have h2 : ‖IsInfPlaceNormAbsEqZeroPred k v‖ ≤ 1 := by unfold IsInfPlaceNormAbsEqZeroPred; split_ifs <;> simp
      have h3 := norm_sub_norm_le (v.embedding ((value_2 s (infPlaceDef_40 g k) : 𝓞 F) : F))
        ((G : ℂ) * IsInfPlaceNormAbsEqZeroPred k v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_ne_zero_hyp_1506.le] at h3
      nlinarith
    · intro v
      calc ∑ k, ‖v.embedding ((value_2 s (infPlaceDef_40 g k) : 𝓞 F) : F) - (G : ℂ) * IsInfPlaceNormAbsEqZeroPred k v‖
          ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), G * ((1 + t) ^ (zmod_eq_of_measurable_lem F + 1) - 1) :=
            Finset.sum_le_sum fun k _ => h_step_hyp_47996 k v
        _ = finrank ℚ F * (G * ((1 + t) ^ (zmod_eq_of_measurable_lem F + 1) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ ≤ finrank ℚ F * (3 / 8 * G / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ ≤ 3 / 4 * G := by
            rw [mul_div_cancel₀ _ (by positivity)]
            linarith
  · have e1 : Real.exp (Real.log (2 * g) * J.card) = (2 * g) ^ J.card := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (2 * (g : ℝ)) ^ J.card = ∏ _j ∈ J, (2 * (g : ℝ)) := (Finset.prod_const _).symm
    rw [e1]
    simp only [infPlaceDef_40]
    push_cast
    rw [e2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ j ∈ J, |(infPlaceInfPlaceDef_2 (κ i) j : ℝ)|) * (∏ j ∈ Jᶜ, |(infPlaceDef_10 g (κ i) j : ℝ)|) *
          ∏ _j ∈ J, (2 * (g : ℝ))
        = (∏ j ∈ J, (|(infPlaceInfPlaceDef_2 (κ i) j : ℝ)| * (2 * g))) *
            ∏ j ∈ Jᶜ, |(infPlaceDef_10 g (κ i) j : ℝ)| := by
          rw [Finset.prod_mul_distrib (s := J) (f := fun j => |(infPlaceInfPlaceDef_2 (κ i) j : ℝ)|)
            (g := fun _ => 2 * (g : ℝ))]
          ring
      _ ≤ (∏ _j ∈ J, (2 * (g : ℝ))) * ∏ _j ∈ Jᶜ, (2 * (g : ℝ)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · nlinarith [abs_le_of_inf_place_lem (κ i) j]
          · linarith [abs_le_of_inf_place_lem_2 g (κ i) j]
      _ = 2 * ((2 * g) ^ zmod_eq_of_measurable_lem F * g) := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

end Arithmetic2.AllDegreesForm
