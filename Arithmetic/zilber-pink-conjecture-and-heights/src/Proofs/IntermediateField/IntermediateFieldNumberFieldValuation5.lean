import Proofs.NumberField.NumberFieldValuationMatrixEq
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open Matrix Complex NumberField
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
variable {g M : ℕ}

def aux_sym_6736 (k : AuxStruct297) (u : aux_sym_6119 g M → k) (T : Finset (aux_sym_6119 g M)) (φ : k →+* ℂ) (c₁ : aux_sym_6119 g M) (p : ℕ) : Prop :=
  finsetCardDef_52 T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ AuxNs3849 O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def aux_sym_7689 (k : AuxStruct297) (u : aux_sym_6119 g M → k) (a : aux_sym_6119 g M → ℕ) (c₁ : aux_sym_6119 g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : AuxStruct24 g, ∀ c, AuxNs2220 b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem number_field_finrank_le_lem_31 (k : AuxStruct297) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : AuxStruct297) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem aux_ne_lem_37 (lv : AuxNs34 g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem complex_eq_of_prime_lem_8 {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := aux_eq_lem_14526 O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem eq_zero_of_number_field_lem_13 {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem aux_sym_10094 {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

theorem aux_sym_7200 (hC : auxDef_6581) (hH : finrankDef_7) (h1 : primeComplexDef_9) (aux_sym_5952 : complexDef_83) (aux_sym_4786 : aux_sym_8380) (lv : AuxNs34 g M) : ∃ c : ℕ, ∀ (τ : aux_sym_3628 g) (k : AuxStruct297)
    [NumberField k] (c₀ : aux_sym_6119 g M) (u : aux_sym_6119 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : aux_decl_822 g ℤ) (T : Finset (aux_sym_6119 g M))
    (φ : k →+* ℂ) (c₁ : aux_sym_6119 g M) (𝒬 : Finset ℕ) (H : ℝ), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = aux_sym_177 M c₀ τ c) → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, aux_sym_6736 k u T φ c₁ p) →
    aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, hI⟩ := aux_sym_204 g M
  obtain ⟨c, hw⟩ := aux_decl_32 hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H aux_sym_7472 n0 hu aux_sym_5150 hpr aux_sym_3199 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := aux_lt_lem_1122 lv
  obtain ⟨aux_sym_7014, aux_sym_6603⟩ := aux_eq_lem_1395 M0
  have h_step_30105 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, aux_sym_8036, h_step_7798, h_step_6419, O₁, σ₁, h_step_50528, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_step_22422 := eq_of_ring_hom_complex_lem_91 in₁ (aux_eq_lem_14526 O₁ h_step_50528 h_step_7798 fun h => ((Nat.Prime.dvd_mul h_step_7798).1 h).elim
    (fun h => h_step_6419 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_step_6419 (h_step_7798.dvd_of_dvd_pow h)) aux_sym_7014
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (aux_sym_4786 g M M0 lv.2.2.1).1 σ₁ (by rw [← aux_sym_6603, map_pow, h_step_22422]) τ aux_sym_7472.1
  have hs' : ∀ c, aux_sym_9136 M τ' c = s * σ₁ (aux_sym_9136 M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = aux_sym_177 M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, aux_sym_177, aux_sym_177, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := number_field_finrank_le_lem_31 k φ
  obtain ⟨y, yz, h_step_49825, h_step_46051, h_step_25030, aux_sym_7049, h_step_5015, h_step_37281, -, aux_sym_3246⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, aux_sym_7472.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => aux_sym_8036 (by rw [← hι, ← hι', e])
  have hat : aux_sym_6738 I c₀ τ τ' fun i => y i :=
    ⟨aux_sym_7472.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_step_49825, hι],
      fun c => ⟨by simp only [aux_sym_7049, hι, hu], by simp only [h_step_5015, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [h_step_46051, aux_sym_7049]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_step_25030, h_step_5015]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, aux_sym_7049, h_step_5015]
    · rw [yz, aux_sym_7049, h_step_5015, h_step_37281, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (aux_sym_6694 (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) aux_sym_5150 hpr
  have aux_sym_2935 : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul aux_sym_2935 (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) aux_sym_1247
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have aux_sym_1323 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have aux_sym_1492 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have aux_sym_4257 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_step_36665 : ι ⟨_, aux_sym_7472.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext aux_sym_7014
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) aux_sym_5150 hpr aux_sym_3199
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (aux_sym_3246 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [eq_zero_of_number_field_lem_13 h_step_30105 h_step_36665]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, aux_sym_10094 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, aux_sym_8025, hφ, un, mem, aux_sym_4537⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact aux_sym_8025 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have aux_sym_3558 : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have aux_sym_3782 : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have aux_sym_10634 : ∀ i, (y i : ℂ) ∈ O := by
    refine aux_sym_3246 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using aux_sym_3558 c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (aux_lem_18375 O h_step_30105 aux_sym_7014).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one aux_sym_3782]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (aux_sym_3558 c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (aux_sym_4537 c) zero_le
  refine ⟨pp, aux_ne_lem_37 lv pM, O.comap (algebraMap k' ℂ), (comap_iff_of_ring_hom_lem_22 _ O _).2 (by simpa using vp), aux_sym_10634,
    (comap_iff_of_ring_hom_lem_22 _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_step_38825, hσ'⟩ := aux_sym_5952 k' O O' σ e.symm aux_sym_8025
  have h_step_32071 : O'.valuation (p : ℂ) < 1 := by
    have := (comap_iff_of_ring_hom_lem_22 (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, comap_iff_of_ring_hom_lem_22] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (complex_eq_of_prime_lem_8 pp lp pM hl h_step_32071) (fun i => ?_) h_step_38825 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := aux_sym_10634 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [aux_sym_7049, h_step_5015, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a

theorem aux_sym_5657 (hC : auxDef_6581) (hH : finrankDef_7) (h2 : primeComplexDef_18) (lv : AuxNs34 g M) : ∃ c : ℕ, ∀ (τ : aux_sym_3628 g) (k : AuxStruct297)
    [NumberField k] (c₀ : aux_sym_6119 g M) (u : aux_sym_6119 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : aux_decl_822 g ℤ) (a : aux_sym_6119 g M → ℕ)
    (c₁ : aux_sym_6119 g M) (𝒬 : Finset ℕ) (H : ℝ), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = aux_sym_177 M c₀ τ c) → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, finsetCardDef_52 T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, aux_sym_7689 k u a c₁ p) → aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, hI⟩ := aux_sym_204 g M
  obtain ⟨c, hw⟩ := aux_decl_32 hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H aux_sym_7472 n0 hu aux_sym_5150 hpr aux_sym_3199 hk hN H0 hh ⟨T, hT, aux_sym_8380⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := aux_lt_lem_1122 lv
  obtain ⟨aux_sym_7014, -⟩ := aux_eq_lem_1395 M0
  have h_step_30105 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_step_49825, -, -, aux_sym_7049, h_step_5015, h_step_37281, h_step_9530, aux_sym_3246⟩ := hI k (u c₁) ⟨_, aux_sym_7472.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : aux_sym_6738 I c₀ τ τ fun i => y i :=
    ⟨aux_sym_7472.1, aux_sym_7472.1, n0, n0, by simp only [h_step_49825], fun c => ⟨by simp only [aux_sym_7049, hu], by simp only [h_step_5015, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, aux_sym_7049], fun c => by rw [aux_sym_7049, h_step_5015], fun c hc => by simpa [aux_sym_7049] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using aux_sym_8380 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [aux_sym_7049, yz, h_step_37281, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [h_step_37281, h_step_9530]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have aux_sym_918 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have aux_sym_1323 : H ≤ P * H := le_mul_of_one_le_left H0 aux_sym_918
  have aux_sym_1492 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have aux_sym_4257 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_36665 : (⟨_, aux_sym_7472.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext aux_sym_7014
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) aux_sym_5150 hpr aux_sym_3199
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (aux_sym_3246 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [eq_zero_of_number_field_lem_13 h_step_30105 h_step_36665]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, aux_sym_10094 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, aux_sym_10094 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, h_step_47251, h_step_31248, aux_sym_4537, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_step_31248.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 h_step_47251))
  refine ⟨pp, aux_ne_lem_37 lv pM, w, vp, aux_sym_3246 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (aux_lem_18375 w h_step_30105 h_step_36665).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_step_31248 a0.ne', fun O e l lp Pl aux_sym_9034 hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π aux_sym_7472 n0 aux_sym_5150 hpr lp aux_sym_9034
    (complex_eq_of_prime_lem_8 pp lp pM hl (by simpa using (comap_iff_of_ring_hom_lem_22 _ O _).1 vp)) π.2 (fun e => h_step_47251 (Subtype.ext e))
    ((comap_iff_of_ring_hom_lem_22 _ O _).1 h_step_31248) (fun x hx h => (comap_lem_5 _ O ⟨x, hx⟩ π).1 (aux_sym_4537 _ ((comap_iff_of_ring_hom_lem_22 _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((comap_lem_5 _ O _ _).1 e1.le) ((comap_lem_5 _ O _ _).1 e1.ge)
end aux_sym_9078.aux_sym_6091.aux_sym_5345
