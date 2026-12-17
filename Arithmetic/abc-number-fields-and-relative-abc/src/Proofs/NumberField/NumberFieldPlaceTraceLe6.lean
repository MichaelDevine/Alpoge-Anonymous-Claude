import Proofs.NumberField.NumberFieldPlaceMvpoly146
import Proofs.NumberField.NumberFieldPlaceFinrankLe91

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset

variable {F : Type} [Field F] [NumberField F]

private lemma aux_le_lem_1985 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma place_trace_lem (x : F) :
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
private lemma eq_zero_of_place_lem_4 {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]

private lemma aux_lem_14106 (τ : InfinitePlace F → ℂ) (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ finrankExpDef F := by
  obtain ⟨u, hu, h_step_18966⟩ := aux_lem_26868 F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
  refine ⟨a, fun w => ?_⟩
  have h := h_step_18966 w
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

private def placeDef_17 (w : InfinitePlace F) (j : ℕ) : ℤ :=
  if ((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit j then -1 else 1

private lemma eq_of_place_lem_92 (w : InfinitePlace F) (j : ℕ) :
    placeDef_17 w j * placeDef_17 w j = 1 := by
  unfold placeDef_17; split_ifs <;> norm_num

private lemma complex_norm_eq_of_place_lem (w : InfinitePlace F) (j : ℕ) : ‖((placeDef_17 w j : ℤ) : ℂ)‖ = 1 := by
  unfold placeDef_17; split_ifs <;> simp

private lemma place_card_lt_lem : Fintype.card (InfinitePlace F) < 2 ^ aux_decl_193 F := by
  have h1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← sum_mult_eq]
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w _ => mult_pos
  have h2 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  calc _ ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h1.trans h2
    _ < 2 ^ aux_decl_193 F := Nat.pow_lt_pow_right (by norm_num) (by unfold aux_decl_193; omega)

private lemma ne_of_place_lem {w v : InfinitePlace F} (h : w ≠ v) :
    ∃ i : Fin (aux_decl_193 F), placeDef_17 w i ≠ placeDef_17 v i := by
  by_contra aux_sym_8036
  simp only [not_exists, not_not] at aux_sym_8036
  apply h
  apply (Fintype.equivFin (InfinitePlace F)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < aux_decl_193 F
  · have := aux_sym_8036 ⟨i, hi⟩
    simp only [placeDef_17] at this
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit i)
      with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) v : ℕ).testBit i)
      with h2 | h2 <;> simp_all
  · have h2 : 2 ^ aux_decl_193 F ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) w).2.trans place_card_lt_lem) h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) v).2.trans place_card_lt_lem) h2)]

private lemma aux_le_lem_9564 {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hnt : n * t ≤ 1) :
    (1 + t) ^ n ≤ 1 + 2 * n * t := by
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h0 : (0 : ℝ) ≤ n * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := n * t) (by rw [abs_of_nonneg h0]; exact hnt)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (n * t) - 1)]

private lemma norm_prod_le_of_complex_lem_5 {n : ℕ} (z c : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a)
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

private lemma prod_eq_lem_117 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (a b : Fin r → ℤ) :
    aux_sym_42 s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) = ∏ j, ((a j : R) * s j + b j) := by
  unfold aux_sym_42 auxDef_10582
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty, Finset.compl_eq_univ_sdiff]
  push_cast
  rw [Finset.prod_mul_distrib]
  ring

open Classical in
private def aux_sym_6086 (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0

private lemma place_trace_le_of_norm_lem (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (h_step_1806 : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k) - G * aux_sym_6086 k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤
      ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with h_step_38171
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ :=
    fun k => (mult k.1 : ℝ) * (k.1.embedding x * aux_sym_6086 k k.1).re with h_step_20107
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * aux_sym_6086 k v)).re with h_step_40938
  have aux_sym_6778 : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [place_trace_lem]
    have h_step_6722 : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * aux_sym_6086 k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [h_step_20107]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ aux_sym_6589; simp [aux_sym_6086, aux_sym_6589]
      · simp
    rw [h_step_6722, h_step_40938, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * aux_sym_6086 k v) +
      v.embedding x * (v.embedding (b k) - G * aux_sym_6086 k v) by ring, Complex.add_re]
    ring
  have h_step_7688 : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) *
        (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [h_step_20107, aux_sym_6086, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one,
        one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (eq_zero_of_place_lem_4 hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * aux_sym_6086 k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have h_step_26848 : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, h_step_38171, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * aux_sym_6086 k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (h_step_1806 v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [aux_sym_6778, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left h_step_7688 hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

private lemma place_sum_le_lem_4 (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  aux_le_lem_1985 x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)

private lemma of_place_finrank_lem_2 (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (h_step_6378 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (h_step_1806 : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k : F) - G * aux_sym_6086 k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) :
    traceFinrankDef_3 (fun i => b (κ i)) G := by
  refine ⟨fun i => h_step_6378 _, ?_⟩
  have aux_sym_8976 := place_trace_le_of_norm_lem (fun k => (b k : F)) hG h_step_1806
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
    have h0 := aux_sym_8976 x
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
  · have h := aux_sym_8976 (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤
        (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (place_sum_le_lem_4 _) hG.le
      _ ≤ 4 := by nlinarith

private lemma eq_of_place_lem_8 {w v : InfinitePlace F} {j : ℕ}
    (h : placeDef_17 w j ≠ placeDef_17 v j) : placeDef_17 w j * placeDef_17 v j = -1 := by
  unfold placeDef_17 at *; split_ifs at * <;> simp_all

private lemma complex_norm_le_of_place_lem (w v : InfinitePlace F) (j : ℕ) :
    ‖(((placeDef_17 w j * placeDef_17 v j : ℤ) : ℂ) + 1) / 2‖ ≤ 1 := by
  unfold placeDef_17; split_ifs <;> norm_num

private def placeDef_13 (k : Σ w : InfinitePlace F, Fin (mult w)) : Fin (aux_decl_193 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then 0 else 1) (fun j => placeDef_17 k.1 j)

private def placeDef_10 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Fin (aux_decl_193 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then (g : ℤ) else 0) (fun _ => (g : ℤ))

private def placeFinsetProdDef (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Finset (Fin (aux_decl_193 F + 1)) → ℤ :=
  fun J => (∏ j ∈ J, placeDef_13 k j) * ∏ j ∈ Jᶜ, placeDef_10 g k j

open Classical in
private def placeComplexDef_2 (g : ℕ) (j : Fin (aux_decl_193 F + 1)) (v : InfinitePlace F) : ℂ :=
  Fin.lastCases (motive := fun _ => ℂ) (if IsReal v then (g : ℂ) else g * Complex.I)
    (fun i => (placeDef_17 v i : ℂ) * g) j

private lemma norm_eq_of_place_lem_2 (g : ℕ) (j : Fin (aux_decl_193 F + 1)) (v : InfinitePlace F) :
    ‖placeComplexDef_2 g j v‖ = g := by
  induction j using Fin.lastCases with
  | last => simp only [placeComplexDef_2, Fin.lastCases_last]; split_ifs <;> simp
  | cast i =>
    have : |((placeDef_17 v i : ℤ) : ℝ)| = 1 := by unfold placeDef_17; split_ifs <;> simp
    simp [placeComplexDef_2, this]

private lemma complex_prod_mem_of_ring_hom_lem {r : ℕ} (s : Fin r → 𝓞 F) (a b : Fin r → ℤ) (φ : F →+* ℂ) :
    φ ((aux_sym_42 s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) : 𝓞 F) : F) =
      ∏ j, ((a j : ℂ) * φ (s j) + b j) := by
  rw [prod_eq_lem_117]; simp [map_prod]

private lemma aux_lem_3037 {g : ℕ} (hg : 0 < g) (s : Fin (aux_decl_193 F + 1) → 𝓞 F)
    (hs : ∀ j v, ‖v.embedding (s j : F) - placeComplexDef_2 g j v‖ ≤ finrankExpDef F)
    (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) :
    ‖v.embedding ((aux_sym_42 s (placeFinsetProdDef g k) : 𝓞 F) : F) -
        (((2 * g) ^ aux_decl_193 F * g : ℝ) : ℂ) * aux_sym_6086 k v‖ ≤
      ((2 * g) ^ aux_decl_193 F * g : ℝ) * ((1 + finrankExpDef F / g) ^ (aux_decl_193 F + 1) - 1) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have aux_sym_8786 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hμ : 0 ≤ finrankExpDef F := (norm_nonneg _).trans (hs 0 v)
  let sc : Fin (aux_decl_193 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) (g : ℂ)
    (fun _ => 2 * (g : ℂ))
  have aux_sym_9897 : ∀ j, sc j ≠ 0 := by
    intro j; induction j using Fin.lastCases with
    | last => simpa [sc] using aux_sym_8786
    | cast i => simpa [sc] using aux_sym_8786
  let Z : Fin (aux_decl_193 F + 1) → ℂ := fun j =>
    ((placeDef_13 k j : ℂ) * v.embedding (s j) + placeDef_10 g k j) / sc j
  let C : Fin (aux_decl_193 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ)
    (if (k.2 : ℕ) = 0 then 1 else placeComplexDef_2 g (Fin.last _) v / g)
    (fun i => (((placeDef_17 k.1 i * placeDef_17 v i : ℤ) : ℂ) + 1) / 2)
  have h_step_13798 : v.embedding ((aux_sym_42 s (placeFinsetProdDef g k) : 𝓞 F) : F) =
      (((2 * g) ^ aux_decl_193 F * g : ℝ) : ℂ) * ∏ j, Z j := by
    unfold placeFinsetProdDef
    rw [complex_prod_mem_of_ring_hom_lem]
    have h1 : ∀ j, (placeDef_13 k j : ℂ) * v.embedding (s j) + placeDef_10 g k j = sc j * Z j :=
      fun j => (mul_div_cancel₀ _ (aux_sym_9897 j)).symm
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    simp [sc]
  have hT : aux_sym_6086 k v = ∏ j, C j := by
    by_cases aux_sym_6589 : v = k.1
    · rw [aux_sym_6086, Fin.prod_univ_castSucc]
      simp only [aux_sym_6589, ↓reduceIte]
      have h1 : ∀ i : Fin (aux_decl_193 F), C i.castSucc = 1 := by
        intro i
        simp only [C, Fin.lastCases_castSucc, aux_sym_6589, eq_of_place_lem_92]
        norm_num
      simp only [h1, Finset.prod_const_one, one_mul, C, Fin.lastCases_last]
      split_ifs with ht
      · rfl
      · have hnr : ¬ IsReal v := by
          intro hr
          have hm : mult k.1 = 1 := mult_isReal ⟨k.1, aux_sym_6589 ▸ hr⟩
          have := k.2.2
          omega
        simp only [placeComplexDef_2, Fin.lastCases_last, hnr, ↓reduceIte]
        field_simp
    · obtain ⟨i, hi⟩ := ne_of_place_lem (Ne.symm aux_sym_6589)
      rw [aux_sym_6086]
      simp only [aux_sym_6589, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
      have h' : ((placeDef_17 k.1 i : ℂ) * placeDef_17 v i) = -1 := by
        exact_mod_cast eq_of_place_lem_8 hi
      simp only [C, Fin.lastCases_castSucc, Int.cast_mul, h']
      ring
  have hC : ∀ j, ‖C j‖ ≤ 1 := by
    intro j; induction j using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      split_ifs with ht
      · simp
      · rw [norm_div, norm_eq_of_place_lem_2, Complex.norm_natCast, div_self hg'.ne']
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact complex_norm_le_of_place_lem _ _ _
  have aux_sym_5944 : ∀ j, ‖Z j - C j‖ ≤ finrankExpDef F / g := by
    intro j; induction j using Fin.lastCases with
    | last =>
      have h := hs (Fin.last _) v
      simp only [Z, C, sc, placeDef_13, placeDef_10, Fin.lastCases_last]
      split_ifs with ht
      · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, div_self aux_sym_8786, sub_self,
          norm_zero]
        positivity
      · simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
        rw [← sub_div, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right h hg'.le
    | cast i =>
      have h := hs i.castSucc v
      simp only [placeComplexDef_2, Fin.lastCases_castSucc] at h
      simp only [Z, C, sc, placeDef_13, placeDef_10, Fin.lastCases_castSucc]
      have e : ((placeDef_17 k.1 i : ℂ) * v.embedding (s i.castSucc) + ((g : ℤ) : ℂ)) / (2 * g) -
          (((placeDef_17 k.1 i * placeDef_17 v i : ℤ) : ℂ) + 1) / 2 = (placeDef_17 k.1 i : ℂ) *
            (v.embedding (s i.castSucc) - (placeDef_17 v i : ℂ) * g) / (2 * g) := by
        field_simp; push_cast; ring
      rw [e, norm_div, norm_mul, complex_norm_eq_of_place_lem, one_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat]
      calc _ ≤ finrankExpDef F / (2 * g) := div_le_div_of_nonneg_right h (by positivity)
        _ ≤ finrankExpDef F / g := div_le_div_of_nonneg_left hμ hg' (by linarith)
  rw [h_step_13798, hT, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_prod_le_of_complex_lem_5 Z C (by positivity) hC aux_sym_5944)
    (by positivity)

private lemma le_of_place_lem_7 (k : Σ w : InfinitePlace F, Fin (mult w)) (j : Fin (aux_decl_193 F + 1)) :
    |(placeDef_13 k j : ℝ)| ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp only [placeDef_13, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp only [placeDef_13, Fin.lastCases_castSucc]; unfold placeDef_17; split_ifs <;> simp

private lemma le_of_place_lem_69 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w))
    (j : Fin (aux_decl_193 F + 1)) : |(placeDef_10 g k j : ℝ)| ≤ g := by
  induction j using Fin.lastCases with
  | last => simp only [placeDef_10, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp [placeDef_10]

theorem aux_lem_15877 : numberFieldPlaceFinrankDef_44 := by
  intro F _ _ g hg
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (2 : ℝ) ≤ aux_decl_193 F := by
    have : 2 ≤ aux_decl_193 F := by unfold aux_decl_193; omega
    exact_mod_cast this
  have hμ : 0 < finrankExpDef F := by unfold finrankExpDef; positivity
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have h_step_26496 : 0 < g := by exact_mod_cast hg0
  have h_step_16601 : 2 ≤ (aux_decl_193 F : ℝ) * finrank ℚ F := by nlinarith
  have hμg : 16 * finrankExpDef F ≤ g := by nlinarith [mul_le_mul_of_nonneg_right h_step_16601 hμ.le]
  set t := finrankExpDef F / g with ht
  have aux_sym_9449 : 0 ≤ t := by positivity
  have aux_sym_1552 : 8 * aux_decl_193 F * finrank ℚ F * t ≤ 1 := by
    have : 8 * (aux_decl_193 F : ℝ) * finrank ℚ F * t =
        8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F / g := by
      rw [ht]; ring
    rw [this, div_le_one hg0]
    exact hg
  have aux_sym_5406 : (1 + t) ^ (aux_decl_193 F + 1) - 1 ≤ 3 / (8 * finrank ℚ F) := by
    have hdt : 0 ≤ (finrank ℚ F : ℝ) * t := by positivity
    have h1 := aux_le_lem_9564 (aux_decl_193 F + 1) aux_sym_9449 (by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt, mul_nonneg (sub_nonneg.2 hd) aux_sym_9449])
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt]
  have hex : ∀ j, ∃ a : 𝓞 F, ∀ v : InfinitePlace F,
      ‖v.embedding (a : F) - placeComplexDef_2 g j v‖ ≤ finrankExpDef F := by
    intro j
    apply aux_lem_14106
    intro w hw
    induction j using Fin.lastCases with
    | last => simp [placeComplexDef_2, hw]
    | cast i => simp [placeComplexDef_2]
  choose s hs using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  have h_step_42453 := aux_lem_3037 h_step_26496 s hs
  set G : ℝ := (2 * g) ^ aux_decl_193 F * g with hG
  have h_step_41509 : 0 < G := by positivity
  have hX : G * ((1 + t) ^ (aux_decl_193 F + 1) - 1) ≤ 3 / 8 * G / finrank ℚ F := by
    rw [mul_comm, div_eq_mul_inv]
    calc ((1 + t) ^ (aux_decl_193 F + 1) - 1) * G ≤ 3 / (8 * finrank ℚ F) * G :=
          mul_le_mul_of_nonneg_right aux_sym_5406 h_step_41509.le
      _ = 3 / 8 * G * (finrank ℚ F : ℝ)⁻¹ := by field_simp
  have hX1 : G * ((1 + t) ^ (aux_decl_193 F + 1) - 1) ≤ G := by
    refine hX.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, fun i => placeFinsetProdDef g (κ i), fun i => ⟨?_, fun w => ?_⟩, ?_, fun i J => ?_⟩
  · refine aux_le_lem_1985 _ (by positivity) fun w => ?_
    rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (w.embedding (s i : F)) (placeComplexDef_2 g i w)
    rw [norm_eq_of_place_lem_2] at h1
    linarith [hs i w]
  · rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (placeComplexDef_2 g i w) (w.embedding (s i : F))
    rw [norm_sub_rev, norm_eq_of_place_lem_2] at h1
    linarith [hs i w]
  · apply of_place_finrank_lem_2 (fun k => aux_sym_42 s (placeFinsetProdDef g k)) h_step_41509 _ _ κ
    · intro k
      refine aux_le_lem_1985 _ (by positivity) fun v => ?_
      rw [← norm_embedding_eq]
      have h1 := h_step_42453 k v
      have h2 : ‖aux_sym_6086 k v‖ ≤ 1 := by unfold aux_sym_6086; split_ifs <;> simp
      have h3 := norm_sub_norm_le (v.embedding ((aux_sym_42 s (placeFinsetProdDef g k) : 𝓞 F) : F))
        ((G : ℂ) * aux_sym_6086 k v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_step_41509.le] at h3
      nlinarith
    · intro v
      calc ∑ k, ‖v.embedding ((aux_sym_42 s (placeFinsetProdDef g k) : 𝓞 F) : F) - (G : ℂ) * aux_sym_6086 k v‖
          ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), G * ((1 + t) ^ (aux_decl_193 F + 1) - 1) :=
            Finset.sum_le_sum fun k _ => h_step_42453 k v
        _ = finrank ℚ F * (G * ((1 + t) ^ (aux_decl_193 F + 1) - 1)) := by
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
    simp only [placeFinsetProdDef]
    push_cast
    rw [e2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ j ∈ J, |(placeDef_13 (κ i) j : ℝ)|) * (∏ j ∈ Jᶜ, |(placeDef_10 g (κ i) j : ℝ)|) *
          ∏ _j ∈ J, (2 * (g : ℝ))
        = (∏ j ∈ J, (|(placeDef_13 (κ i) j : ℝ)| * (2 * g))) *
            ∏ j ∈ Jᶜ, |(placeDef_10 g (κ i) j : ℝ)| := by
          rw [Finset.prod_mul_distrib (s := J) (f := fun j => |(placeDef_13 (κ i) j : ℝ)|)
            (g := fun _ => 2 * (g : ℝ))]
          ring
      _ ≤ (∏ _j ∈ J, (2 * (g : ℝ))) * ∏ _j ∈ Jᶜ, (2 * (g : ℝ)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · nlinarith [le_of_place_lem_7 (κ i) j]
          · linarith [le_of_place_lem_69 g (κ i) j]
      _ = 2 * ((2 * g) ^ aux_decl_193 F * g) := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

end aux_sym_5167.aux_sym_10058
