import Proofs.NumberField.NumberFieldPlaceFinrankLe85

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309.WittNumberFieldNs3
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module

section Integers

theorem aux_le_lem_8631 (a : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 a := Real.log_nonneg (le_max_left _ _)

theorem aux_le_lem_3195 (a b : ℤ) : aux_sym_5167.aux_sym_17 (a * b) ≤ aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem log_eq_lem_69 {a : ℤ} (ha : a ≠ 0) : aux_sym_5167.aux_sym_17 a = Real.log |(a : ℝ)| := by
  unfold aux_sym_5167.aux_sym_17
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem aux_eq_lem_11461 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_5167.aux_sym_17 (a * b) = aux_sym_5167.aux_sym_17 a + aux_sym_5167.aux_sym_17 b := by
  rw [log_eq_lem_69 ha, log_eq_lem_69 hb, log_eq_lem_69 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem aux_eq_lem_15958 {a : ℤ} (ha : a ≠ 0) (m : ℕ) : aux_sym_5167.aux_sym_17 (a ^ m) = m * aux_sym_5167.aux_sym_17 a := by
  induction m with
  | zero => simp [aux_sym_5167.aux_sym_17]
  | succ m ih =>
    rw [pow_succ, aux_eq_lem_11461 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section h_step_26727
variable (aux_sym_8186 : aux_sym_4781.aux_sym_5681.aux_sym_309.numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F]
include aux_sym_8186

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_349.aux_sym_2211 (x * y) ≤ aux_sym_349.aux_sym_2211 x + aux_sym_349.aux_sym_2211 y := ((aux_sym_8186 F).2 x y).1

theorem aux_le_lem_6634 (x y : 𝓞 F) : aux_sym_349.aux_sym_2211 (x + y) ≤ max (aux_sym_349.aux_sym_2211 x) (aux_sym_349.aux_sym_2211 y) + 1 := ((aux_sym_8186 F).2 x y).2.1

theorem aux_eq_lem_4033 (x : 𝓞 F) : aux_sym_349.aux_sym_2211 (-x) = aux_sym_349.aux_sym_2211 x := ((aux_sym_8186 F).2 x x).2.2.1

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_349.aux_sym_2211 x := ((aux_sym_8186 F).2 x x).2.2.2.1

theorem aux_le_lem_9845 (x y : 𝓞 F) (hy : y ≠ 0) : aux_sym_349.aux_sym_2211 x ≤ aux_sym_349.aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_349.aux_sym_2211 y :=
  ((aux_sym_8186 F).2 x y).2.2.2.2.1 hy

theorem finrank_norm_le_lem (x : 𝓞 F) : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) ≤ finrank ℚ F * aux_sym_349.aux_sym_2211 x := ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.1

theorem norm_log_eq_lem_8 (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.2.1 hx

theorem place_exp_iff_lem (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : aux_sym_349.aux_sym_2211 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((aux_sym_8186 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem aux_sym_3995 (m : ℤ) : aux_sym_349.aux_sym_2211 (m : 𝓞 F) = aux_sym_5167.aux_sym_17 m := ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem aux_lem_30658 : aux_sym_349.aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have := aux_sym_3995 aux_sym_8186 (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [aux_sym_5167.aux_sym_17]

theorem aux_eq_zero_lem_513 : aux_sym_349.aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have := aux_sym_3995 aux_sym_8186 (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [aux_sym_5167.aux_sym_17]

theorem aux_le_lem_2234 (x : 𝓞 F) (m : ℕ) : aux_sym_349.aux_sym_2211 (x ^ m) ≤ m * aux_sym_349.aux_sym_2211 x := by
  induction m with
  | zero => simp [aux_lem_30658 aux_sym_8186]
  | succ m ih =>
    rw [pow_succ]
    have := aux_le_lem_1580 aux_sym_8186 (x ^ m) x
    push_cast
    linarith

theorem prod_le_lem_46 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : aux_sym_349.aux_sym_2211 (∏ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_349.aux_sym_2211 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_lem_30658 aux_sym_8186]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := aux_le_lem_1580 aux_sym_8186 (f a) (∏ i ∈ s, f i)
    linarith

theorem card_sum_le_lem_12 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, aux_sym_349.aux_sym_2211 (f i) ≤ B) :
    aux_sym_349.aux_sym_2211 (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_513 aux_sym_8186, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := aux_le_lem_6634 aux_sym_8186 (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (aux_sym_349.aux_sym_2211 (f a)) (aux_sym_349.aux_sym_2211 (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem det_le_of_matrix_lem_3 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, aux_sym_349.aux_sym_2211 (A b i) ≤ B) : aux_sym_349.aux_sym_2211 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_step_12338 : ∀ π : Equiv.Perm μ, aux_sym_349.aux_sym_2211 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have aux_sym_8200 : aux_sym_349.aux_sym_2211 (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (prod_le_lem_46 aux_sym_8186 _ _).trans ?_
      calc ∑ i, aux_sym_349.aux_sym_2211 (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact aux_sym_8200
    · rw [hs, Units.neg_smul, one_smul, aux_eq_lem_4033 aux_sym_8186]; exact aux_sym_8200
  have := card_sum_le_lem_12 aux_sym_8186 Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => h_step_12338 π
  simpa [Fintype.card_perm] using this

theorem aux_le_lem_2639 {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, aux_sym_349.aux_sym_2211 (f s) ≤ Y) :
    aux_sym_349.aux_sym_2211 (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (prod_le_lem_46 aux_sym_8186 _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (aux_le_lem_2234 aux_sym_8186 _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem eq_zero_of_eval_sum_lem {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ aux_sym_4781.aux_sym_5681.aux_sym_309.numberFieldMvpolyCoeffDef_4 κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, aux_sym_349.aux_sym_2211 (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra aux_sym_8036
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp aux_sym_8036
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), aux_eq_zero_lem_513 aux_sym_8186]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end h_step_26727

section h_step_11505
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem eq_of_mvpoly_lem_249 (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : aux_sym_3628 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (aux_sym_4781.aux_sym_8528.coeffDef_10 p K n (β := β) den) = (aux_sym_4781.aux_sym_8528.wittMvpolyRingHomDef p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [aux_sym_4781.aux_sym_8528.coeffDef_10, map_pow]
  congr 1
  have key : ∀ W : WittVector p (aux_sym_4781.aux_sym_8528.auxDef_4972 K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (aux_sym_4781.aux_sym_8528.auxDef_4972 K n (α ⊕ β)))) (fun a => aux_sym_3790 p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, aux_sym_3790, ev, hn]
    exact aeval_X _ _

end h_step_11505

end aux_sym_5167.V.aux_sym_309.WittNumberFieldNs3
