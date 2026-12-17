import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace110
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt11

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open NumberField Real Finset Filter IsDedekindDomain Height

section
variable {F : Type} [Field F] (v : AbsoluteValue F ℝ) {s : ℝ}

theorem aux_sym_288 (s0 : 0 ≤ s) (aux_sym_6589 : ∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) (y : F) : ∃ i, aux_decl_204 y i / aux_sym_4002 y i ≠ 0 ∧
    -(2 * posLog (v y)) - s ≤ log (v (aux_decl_204 y i / aux_sym_4002 y i)) ∧ (s = 0 → v (aux_sym_4002 y i) = 1) := by
  have add : ∀ z, v z < 1 → 1 + z ≠ 0 ∧ log (v (1 + z)) ≤ s ∧ (s = 0 → v (1 + z) = 1) := fun z hz => by
    have h0 : 1 + z ≠ 0 := fun e => by rw [eq_neg_of_add_eq_zero_right e] at hz; simp at hz
    have h1 := aux_sym_6589 1 z
    rw [map_one, max_eq_left hz.le, mul_one] at h1
    refine ⟨h0, (log_le_iff_le_exp (v.pos h0)).2 h1, ?_⟩
    rintro rfl
    have h2 := aux_sym_6589 (1 + z) (-z)
    rw [add_neg_cancel_right, map_one, exp_zero, one_mul, v.map_neg] at h2
    exact le_antisymm (by simpa using h1) ((le_max_iff.1 h2).resolve_right (not_le.2 hz))
  have p0 : 0 ≤ posLog (v y) := posLog_nonneg
  rcases lt_trichotomy (v y) 1 with h | h | h
  · obtain ⟨a, b, c⟩ := add y h
    refine ⟨1, one_div_ne_zero a, ?_, c⟩
    change _ ≤ log (v (1 / (1 + y)))
    rw [one_div, map_inv₀, log_inv]; linarith
  · refine ⟨0, one_div_ne_zero (show y ≠ 0 from fun e => by simp [e] at h), ?_, fun _ => h⟩
    change _ ≤ log (v (1 / y))
    rw [one_div, map_inv₀, log_inv]; rw [h] at p0 ⊢; rw [log_one]; linarith
  · obtain ⟨a, b, c⟩ := add y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
    have aux_sym_3129 : y ≠ 0 := fun e => by rw [e, map_zero] at h; linarith
    refine ⟨2, div_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 aux_sym_3129))) a, ?_, c⟩
    change _ ≤ log (v (-(y ^ 2)⁻¹ / (1 + y⁻¹)))
    have : log (v y) ≤ posLog (v y) := le_max_right _ _
    rw [map_div₀, v.map_neg, map_inv₀, map_pow, log_div (inv_ne_zero (pow_ne_zero 2 (v.ne_zero aux_sym_3129))) (v.ne_zero a),
      log_inv, log_pow]
    push_cast; linarith

theorem aux_decl_367 (s0 : 0 ≤ s) (aux_sym_6589 : ∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) {ρ n : ℕ} {ν : Type}
    (x : (Fin ρ ⊕ Fin n) ⊕ ν → F) (V : Fin ρ ⊕ Fin n → (Fin ρ ⊕ Fin n) ⊕ ν → F)
    (hV : ∀ s t, V s (.inl t) = if s = t then 1 else 0) (d : Fin ρ → ν → F) (D : Matrix (Fin ρ) (Fin ρ) F)
    (hd : ∀ i j, d i j = ∑ l, D i l * V (.inl l) (.inr j)) (I : Fin ρ → ν) (aux_sym_6360 : Fin ρ → Bool)
    (h0 : (Matrix.of fun i j => d i (I j)).det ≠ 0) (h1 : ∀ j, aux_sym_6360 j = true → x (.inr (I j)) ≠ 0) :
    D.det ≠ 0 ∧ ∃ f, aux_sym_211 x V f ≠ 0 ∧ (∀ t, aux_sym_4002 (x (f t).1) (f t).2 ≠ 0) ∧ log (v (Matrix.of fun i j => d i (I j)).det) -
      (∑ j, if aux_sym_6360 j then log (v (x (.inr (I j)))) else 2 * posLog (v (x (.inr (I j))))) ≤
        log (v D.det) + log (v (aux_sym_211 x V f)) + 2 * ∑ c, posLog (v (x (.inl (.inr c)))) + (ρ + n) * s ∧
      (s = 0 → (∀ j, aux_sym_6360 j = true → v (x (.inr (I j))) = 1) → ∀ t, v (aux_sym_4002 (x (f t).1) (f t).2) = 1) := by
  have e : (Matrix.of fun i j => d i (I j)) = D * Matrix.of fun l j => V (.inl l) (.inr (I j)) :=
    Matrix.ext fun i j => hd i (I j)
  rw [e, Matrix.det_mul] at h0 ⊢
  have : ∀ j, ∃ i, aux_decl_204 (x (.inr (I j))) i / aux_sym_4002 (x (.inr (I j))) i ≠ 0 ∧ -(if aux_sym_6360 j then log (v (x (.inr (I j)))) else
      2 * posLog (v (x (.inr (I j))))) - s ≤ log (v (aux_decl_204 (x (.inr (I j))) i / aux_sym_4002 (x (.inr (I j))) i)) ∧
      (s = 0 → (aux_sym_6360 j = true → v (x (.inr (I j))) = 1) → v (aux_sym_4002 (x (.inr (I j))) i) = 1) := fun j => by
    split_ifs with h
    · refine ⟨0, one_div_ne_zero (h1 j h), ?_, fun _ a => a h⟩
      change _ ≤ log (v (1 / x _))
      rw [one_div, map_inv₀, log_inv]; linarith
    · exact (aux_sym_288 v s0 aux_sym_6589 _).imp fun i a => ⟨a.1, a.2.1, fun b _ => a.2.2 b⟩
  choose f f1 f2 aux_sym_2616 using this
  choose g g1 g2 aux_sym_8244 using fun c => aux_sym_288 v s0 aux_sym_6589 (x (.inl (.inr c)))
  let φ : Fin ρ ⊕ Fin n → ((Fin ρ ⊕ Fin n) ⊕ ν) × Fin 3 :=
    Sum.elim (fun j => (.inr (I j), f j)) fun c => (.inl (.inr c), g c)
  have n0 : ∀ t, aux_decl_204 (x (φ t).1) (φ t).2 / aux_sym_4002 (x (φ t).1) (φ t).2 ≠ 0 := Sum.rec f1 g1
  have aux_sym_7117 : aux_sym_211 x V φ = (∏ t, aux_decl_204 (x (φ t).1) (φ t).2 / aux_sym_4002 (x (φ t).1) (φ t).2) *
      (Matrix.of fun l j => V (.inl l) (.inr (I j))).det := by
    have := Matrix.det_fromBlocks_zero₁₂ (Matrix.of fun l j => V (.inl l) (.inr (I j)))
      (Matrix.of fun l j => V (.inr l) (.inr (I j))) (1 : Matrix (Fin n) (Fin n) F)
    rw [Matrix.det_one, mul_one] at this
    rw [← this, ← Matrix.det_mul_row, aux_sym_211]
    congr 1
    ext a b
    rw [Matrix.of_apply, Matrix.of_apply, mul_div_assoc, mul_comm]
    congr 1
    cases a <;> cases b <;> simp [φ, hV, Matrix.one_apply]
  have p0 := prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => n0 t
  refine ⟨left_ne_zero_of_mul h0, φ, aux_sym_7117 ▸ mul_ne_zero p0 (right_ne_zero_of_mul h0), fun t => (div_ne_zero_iff.1 (n0 t)).2,
    ?_, fun a b => Sum.rec (fun j => aux_sym_2616 j a (b j)) fun c => aux_sym_8244 c a⟩
  have a1 := sum_le_sum fun j (_ : j ∈ Finset.univ) => f2 j
  have a2 := sum_le_sum fun j (_ : j ∈ Finset.univ) => g2 j
  simp only [sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a1 a2
  rw [← mul_sum] at a2
  rw [aux_sym_7117, map_mul, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h0)) (v.ne_zero (right_ne_zero_of_mul h0)),
    log_mul (v.ne_zero p0) (v.ne_zero (right_ne_zero_of_mul h0)), map_prod, log_prod fun t _ => v.ne_zero (n0 t),
    Fintype.sum_sum_type]
  simp only [φ, Sum.elim_inl, Sum.elim_inr]
  linarith
end

section
variable {K : Type} [Field K] [NumberField K]
theorem eventually_ne_zero_lem_12 {ι : Type} [Finite ι] (z : ι → K) : ∀ᶠ w : FinitePlace K in cofinite, ∀ i, z i ≠ 0 → w (z i) = 1 :=
  eventually_all.2 fun i => by
    by_cases h : z i = 0
    · exact .of_forall fun _ a => absurd h a
    · exact (eventually_cofinite.2 (FinitePlace.hasFiniteMulSupport h)).mono fun _ a _ => a

def aux_decl_350 (S : Finset (FinitePlace K)) : (AbsoluteValue K ℝ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) • LinearMap.proj v.1 + ∑ w ∈ S, LinearMap.proj w.1
theorem aux_eq_lem_8319 (S : Finset (FinitePlace K)) (f : AbsoluteValue K ℝ → ℝ) :
    aux_decl_350 S f = ∑ v : InfinitePlace K, v.mult * f v.1 + ∑ w ∈ S, f w.1 := by simp [aux_decl_350]

theorem log_i_sup_eq_of_place_lem {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) (S : Finset (FinitePlace K))
    (h : ∀ w ∉ S, ∀ i, x i ≠ 0 → w (x i) = 1) : aux_decl_350 S (fun v => log (⨆ i, v (x i))) = logHeight x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have : Nonempty ι := ⟨j⟩
  have le : ∀ v : AbsoluteValue K ℝ, v (x j) ≤ ⨆ i, v (x i) := fun v =>
    le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j
  have p : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (x i)) ≠ 0 := fun v => ((v.pos hj).trans_le (le v)).ne'
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun w hw => by
    by_contra c
    refine hw (le_antisymm (ciSup_le fun i => ?_) ((h w c j hj).ge.trans (le w.1)))
    by_cases z : x i = 0
    · simp [z]
    · exact (h w c i z).le]
  have a : ∀ v ∈ (Finset.univ : Finset (InfinitePlace K)), (⨆ i, v (x i)) ^ v.mult ≠ 0 := fun v _ => pow_ne_zero _ (p v.1)
  have b : ∀ w ∈ S, (⨆ i, w (x i)) ≠ 0 := fun w _ => p w.1
  rw [log_mul (prod_ne_zero_iff.2 a) (prod_ne_zero_iff.2 b), log_prod a, log_prod b, aux_eq_lem_8319]
  simp only [log_pow]; rfl

theorem eq_of_place_finset_lem_2 (x : K) (S : Finset (FinitePlace K)) (h : ∀ w ∉ S, x ≠ 0 → w x = 1) :
    aux_decl_350 S (fun v => posLog (v x)) = logHeight₁ x := by
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset (s := S) _ fun w hw => by
    by_contra c
    by_cases z : x = 0
    · exact hw (by simp [z])
    · exact hw (by simp [h w c z]), aux_eq_lem_8319]
  rfl
end

theorem complex_iff_of_number_field_place_lem {K : AuxStruct297} [NumberField K] (w : FinitePlace K) : ∃ O : ValuationSubring ℂ, (∀ p : K, (p : ℂ) ∈ O ↔ w p ≤ 1) ∧
    ∀ a : 𝓞 K, O.valuation ((a : K) : ℂ) < 1 ↔ a ∈ w.maximalIdeal.asIdeal := by
  obtain ⟨O, h⟩ := aux_sym_9078.aux_sym_6397.comap_eq_of_ring_hom_lem_3 (algebraMap K ℂ) (w.maximalIdeal.valuation K).valuationSubring
  refine ⟨O, fun p => ?_, fun a => ?_⟩
  · change p ∈ O.comap (algebraMap K ℂ) ↔ _
    rw [h, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
    exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).symm
  · refine (aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem_22 O (algebraMap K ℂ) (a : K)).symm.trans ?_
    rw [h]
    exact (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.symm.trans
      (w.maximalIdeal.valuation_lt_one_iff_mem (K := K) a)

theorem aux_sym_7617 {K : AuxStruct297} [NumberField K] {ρ n : ℕ} {ν β : Type} [Fintype ν] [Fintype β] {κ : β → Type}
    [∀ b, Fintype (κ b)] (x : (Fin ρ ⊕ Fin n) ⊕ ν → K) (V : Fin ρ ⊕ Fin n → (Fin ρ ⊕ Fin n) ⊕ ν → K)
    (hV : ∀ s t, V s (.inl t) = if s = t then 1 else 0) (d : Fin ρ → ν → K) (D : Matrix (Fin ρ) (Fin ρ) K)
    (hd : ∀ i j, d i j = ∑ l, D i l * V (.inl l) (.inr j)) (X : ∀ b, κ b → K) (e : β → ℤ) (a m : ℕ)
    {aux_sym_8494 : ValuationSubring ℂ → Prop} {t : ℝ} (hW : aux_sym_7418 K aux_sym_8494 t) (aux_sym_2679 : ∀ b, X b ≠ 0)
    (h : ∀ (v : AbsoluteValue K ℝ) (s : ℝ), 0 ≤ s → (∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) →
      ∃ (I : Fin ρ → ν) (aux_sym_6360 : Fin ρ → Bool), (Matrix.of fun i j => d i (I j)).det ≠ 0 ∧
      (∀ j, aux_sym_6360 j = true → x (.inr (I j)) ≠ 0 ∧ ∀ O : ValuationSubring ℂ, (∀ p : K, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ aux_sym_8494 O →
        v (x (.inr (I j))) = 1) ∧ ∑ b, e b * log (⨆ i, v (X b i)) ≤ a * (log (v (Matrix.of fun i j => d i (I j)).det) -
        ∑ j, if aux_sym_6360 j then log (v (x (.inr (I j)))) else 2 * posLog (v (x (.inr (I j))))) + m * s) :
    ∃ A B, (∀ w, aux_sym_211 x V (A w) ≠ 0) ∧ (∀ w, aux_sym_211 x V (B w) ≠ 0) ∧ ∑ b, e b * logHeight (X b) ≤
      a * (aux_sym_5526 (aux_sym_211 x V) (fun I s => aux_sym_4002 (x (I s).1) (I s).2) A B + t * Module.finrank ℚ K +
        2 * ∑ c, logHeight₁ (x (.inl (.inr c)))) + (a * (ρ + n) + m) * Module.finrank ℚ K := by
  classical
  let L : AbsoluteValue K ℝ → ℝ := ∑ b, (e b : ℝ) • (fun v => log (⨆ i, v (X b i))) -
    (a : ℝ) • ((fun v => log (⨆ _ : Unit, v D.det)) + (2 : ℝ) • ∑ c, fun v => posLog (v (x (.inl (.inr c)))))
  have key : ∀ (v : AbsoluteValue K ℝ) (s : ℝ), 0 ≤ s → (∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) → D.det ≠ 0 ∧
      ∃ f, aux_sym_211 x V f ≠ 0 ∧ (∀ t, aux_sym_4002 (x (f t).1) (f t).2 ≠ 0) ∧ L v ≤ a * log (v (aux_sym_211 x V f)) + (a * (ρ + n) + m) * s ∧
      (s = 0 → ∀ O : ValuationSubring ℂ, (∀ p : K, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ aux_sym_8494 O →
        ∀ t, v (aux_sym_4002 (x (f t).1) (f t).2) = 1) := fun v s s0 aux_sym_6589 => by
    obtain ⟨I, aux_sym_6360, h0, h1, h2⟩ := h v s s0 aux_sym_6589
    obtain ⟨a1, f, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_decl_367 v s0 aux_sym_6589 x V hV d D hd I aux_sym_6360 h0 fun j b => (h1 j b).1
    refine ⟨a1, f, a2, a3, ?_, fun b O c c' => aux_sym_6135 b fun j hj => (h1 j hj).2 O c c'⟩
    have := mul_le_mul_of_nonneg_left aux_sym_6438 (Nat.cast_nonneg a)
    simp only [L, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, ciSup_const]
    linarith
  choose aux_sym_1531 A A1 _ aux_sym_8971 _ using fun v : InfinitePlace K => key v.1 1 zero_le_one fun s t => by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 := le_max_left (v.1 s) (v.1 t)
    have h3 := le_max_right (v.1 s) (v.1 t)
    nlinarith [v.1.add_le s t, v.1.nonneg s]
  choose _ B aux_sym_10729 aux_sym_7296 aux_sym_1455 aux_sym_6115 using fun w : FinitePlace K => key w.1 0 le_rfl fun s t => by
    rw [exp_zero, one_mul]
    exact w.add_le s t
  replace aux_sym_1531 := aux_sym_1531 (Classical.arbitrary _)
  refine ⟨A, B, A1, aux_sym_10729, ?_⟩
  have aux_sym_398 := eventually_cofinite.1 (((eventually_all.2 fun b => eventually_ne_zero_lem_12 (X b)).and (eventually_ne_zero_lem_12 fun _ : Unit => D.det)).and
    ((eventually_ne_zero_lem_12 x).and ((eventually_ne_zero_lem_12 (aux_sym_211 x V)).and (eventually_ne_zero_lem_12 fun k : _ × Fin 3 => aux_sym_4002 (x k.1) k.2))))
  have hS := fun w (hw : w ∉ aux_sym_398.toFinset) => not_not.1 (aux_sym_398.mem_toFinset.not.1 hw)
  generalize aux_sym_398.toFinset = S at hS
  have eL : aux_decl_350 S L = ∑ b, e b * logHeight (X b) - a * (2 * ∑ c, logHeight₁ (x (.inl (.inr c)))) := by
    have := log_i_sup_eq_of_place_lem (x := fun _ : Unit => D.det) (Function.ne_iff.2 ⟨(), aux_sym_1531⟩) S fun w hw => (hS w hw).1.2
    rw [logHeight_eq_zero_of_subsingleton] at this
    simp only [L, map_sub, map_sum, map_smul, map_add, smul_eq_mul, this, zero_add,
      fun b => log_i_sup_eq_of_place_lem (aux_sym_2679 b) S fun w hw => (hS w hw).1.1 b, fun c => eq_of_place_finset_lem_2 (x c) S fun w hw => (hS w hw).2.1 c]
  have aux_sym_2918 := hW ((S.filter fun w => ∃ i, w (aux_sym_4002 (x (B w i).1) (B w i).2) ≠ 1).image (·.maximalIdeal)) fun u hu => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := complex_iff_of_number_field_place_lem w
    obtain ⟨i, hi⟩ := (mem_filter.1 hw).2
    exact ⟨O, by_contra fun c => hi (aux_sym_6115 w rfl O aux_sym_9003 c i), aux_sym_6212⟩
  rw [sum_image fun _ _ _ _ e => FinitePlace.maximalIdeal_injective e, sum_filter] at aux_sym_2918
  have hd : ∑ v : InfinitePlace K, (v.mult : ℝ) = Module.finrank ℚ K := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 := sum_le_sum fun (v : InfinitePlace K) (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (aux_sym_8971 v) (Nat.cast_nonneg v.mult)
  have h2 := sum_le_sum fun (w : FinitePlace K) (_ : w ∈ S) => aux_sym_1455 w
  simp only [mul_one, mul_zero, add_zero, ← mul_sum] at h1 h2
  generalize (a : ℝ) * (ρ + n) + m = N at h1 ⊢
  simp only [mul_add, sum_add_distrib, ← sum_mul, hd, mul_left_comm _ (a : ℝ), ← mul_sum] at h1
  have aux_sym_2110 : aux_sym_5526 (aux_sym_211 x V) (fun I s => aux_sym_4002 (x (I s).1) (I s).2) A B = ∑ v : InfinitePlace K, v.mult * log (v.1 (aux_sym_211 x V (A v))) +
      (∑ w ∈ S, log (w.1 (aux_sym_211 x V (B w))) - ∑ w ∈ S, if ∃ i, w (aux_sym_4002 (x (B w i).1) (B w i).2) ≠ 1 then
        log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    rw [aux_sym_5526, finsum_eq_sum_of_support_subset (s := S) _ fun w hw => by
      by_contra c
      refine hw ?_
      beta_reduce
      rw [(hS w c).2.2.1 _ (aux_sym_10729 w), if_neg fun ⟨i, hi⟩ => hi ((hS w c).2.2.2 _ (aux_sym_7296 w i)), log_one, sub_zero],
      sum_sub_distrib]
    congr!
  have h3 := mul_le_mul_of_nonneg_left aux_sym_2918 (Nat.cast_nonneg (α := ℝ) a)
  rw [aux_eq_lem_8319] at eL
  rw [aux_sym_2110]
  linarith

end aux_sym_2832.aux_sym_7288.K
