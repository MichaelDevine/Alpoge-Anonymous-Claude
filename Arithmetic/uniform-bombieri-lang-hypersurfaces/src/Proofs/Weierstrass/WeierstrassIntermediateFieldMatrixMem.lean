import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

namespace AuxNs3019.AuxNs6114

open aux_sym_4157 Real Module Matrix
open scoped Classical

namespace AuxNs5036

variable {p : ℕ}

lemma matrix_zmod_mem_lem {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : matrixZmodDef_34 A) :
    (∀ a ∈ A, ∀ b ∈ A, ∀ s t : ZMod p, s • a + t • b ∈ A) ∧ ∀ s : ZMod p, s • (1 : Matrix _ _ _) ∈ A := by
  rcases hA with ⟨ν, -, rfl⟩ | ⟨J, -, rfl⟩
  · refine ⟨fun a ⟨x, hx⟩ b ⟨y, hy⟩ s t => ⟨s * x + t * y, ?_⟩, fun s => ⟨s, ?_⟩⟩
    · rw [vecMul_add, vecMul_smul, vecMul_smul, hx, hy, smul_smul, smul_smul, add_smul]
    · rw [vecMul_smul, vecMul_one]
  · refine ⟨fun a ⟨x, y, hx⟩ b ⟨x', y', hy⟩ s t => ⟨s * x + t * x', s * y + t * y', ?_⟩,
      fun s => ⟨s, 0, by simp⟩⟩
    rw [hx, hy]
    module

def aux_sym_7724 {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : matrixZmodDef_34 A) :
    AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)) where
  carrier := A
  add_mem' ha hb := by simpa using (matrix_zmod_mem_lem hA).1 _ ha _ hb 1 1
  zero_mem' := by simpa using (matrix_zmod_mem_lem hA).2 0
  neg_mem' ha := by simpa using (matrix_zmod_mem_lem hA).1 _ ha _ ha (-1) 0

lemma iff_of_matrix_zmod_lem_7 {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : matrixZmodDef_34 A)
    (a : Matrix (Fin 2) (Fin 2) (ZMod p)) : a ∈ aux_sym_7724 hA ↔ a ∈ A := Iff.rfl

lemma aux_exists_lem_187 [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : matrixZmodDef_34 A) :
    ∃ a, a ∉ A := by
  rcases hA with ⟨ν, hν, rfl⟩ | ⟨J, ⟨aux_sym_6778, aux_sym_6395⟩, rfl⟩
  · by_cases h0 : ν 0 = 0
    · have h1 : ν 1 ≠ 0 := fun h1 => hν (by ext i; fin_cases i <;> simp [h0, h1])
      refine ⟨!![0, 0; 1, 0], fun ⟨t, ht⟩ => h1 ?_⟩
      have := congr_fun ht 0
      simp [vecMul, dotProduct, Fin.sum_univ_two, h0] at this
      exact this
    · refine ⟨!![0, 1; 0, 0], fun ⟨t, ht⟩ => h0 ?_⟩
      have e0 := congr_fun ht 0
      have e1 := congr_fun ht 1
      simp [vecMul, dotProduct, Fin.sum_univ_two] at e0 e1
      rcases e0 with rfl | h
      · simpa using e1
      · exact h
  · refine ⟨!![1, 0; 0, 0], fun ⟨s, t, hst⟩ => ?_⟩
    have aux_sym_6981 := congr_fun (congr_fun hst 0) 0
    have h_step_39727 := congr_fun (congr_fun hst 0) 1
    have aux_sym_10327 := congr_fun (congr_fun hst 1) 0
    have h_step_19138 := congr_fun (congr_fun hst 1) 1
    simp at aux_sym_6981 h_step_39727 aux_sym_10327 h_step_19138
    rw [trace_fin_two] at aux_sym_6778
    by_cases ht : t = 0
    · subst ht
      simp at aux_sym_6981 h_step_19138
      exact one_ne_zero (aux_sym_6981.trans h_step_19138.symm)
    · have aux_sym_3145 : J 0 1 = 0 := by simpa [ht] using h_step_39727
      have h_step_42554 : J 1 0 = 0 := by simpa [ht] using aux_sym_10327
      apply aux_sym_6395 (J 0 0)
      rw [det_fin_two, aux_sym_3145, h_step_42554]
      linear_combination J 0 0 * aux_sym_6778

lemma matrix_zmod_eq_of_prime_lem [Fact p.Prime] : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (Fin 2 → Fin 2 → ZMod p) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin]
  ring

lemma aux_le_lem_433 [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : matrixZmodDef_34 A) :
    p ≤ A.ncard ∧ A.ncard ≤ p ^ 3 := by
  have hp := (Fact.out : p.Prime)
  constructor
  · have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p))) (t := A)
      (fun s => s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) (fun s _ => (matrix_zmod_mem_lem hA).2 s)
      (fun s _ s' _ h => by simpa using congr_fun (congr_fun h 0) 0)
    simpa [Set.ncard_univ, Nat.card_zmod] using this
  · have hdvd := (aux_sym_7724 hA).card_addSubgroup_dvd_card
    have hcard : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      rw [Nat.card_eq_fintype_card, matrix_zmod_eq_of_prime_lem]
    have hA' : Nat.card (aux_sym_7724 hA) = A.ncard := Nat.card_coe_set_eq A
    rw [hcard, hA', Nat.dvd_prime_pow hp] at hdvd
    obtain ⟨k, hk, hk'⟩ := hdvd
    rw [hk']
    refine Nat.pow_le_pow_right hp.pos ?_
    by_contra h4
    obtain ⟨a, ha⟩ := aux_exists_lem_187 hA
    have htop : aux_sym_7724 hA = ⊤ := by
      rw [← AddSubgroup.card_eq_iff_eq_top, hA', hk', hcard]
      congr 1
      omega
    exact ha ((iff_of_matrix_zmod_lem_7 hA a).1 (htop ▸ AddSubgroup.mem_top a))

lemma aux_sym_8962 [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : matrixZmodDef_34 A)
    (μ : Fin 2 → ZMod p) (hμ : μ ≠ 0) :
    (A ⊆ matrixZmodDef_41 μ ∧ p ≤ {v | ∃ a ∈ A, v = μ ᵥ* a}.ncard) ∨ p ^ 2 ≤ {v | ∃ a ∈ A, v = μ ᵥ* a}.ncard := by
  have hclosed := matrix_zmod_mem_lem hA
  by_cases h : A ⊆ matrixZmodDef_41 μ
  · refine Or.inl ⟨h, ?_⟩
    have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p)))
      (t := {v | ∃ a ∈ A, v = μ ᵥ* a}) (fun s => s • μ)
      (fun s _ => ⟨s • 1, hclosed.2 s, by rw [vecMul_smul, vecMul_one]⟩)
      (fun s _ s' _ hs => smul_left_injective (ZMod p) hμ hs)
    simpa [Set.ncard_univ, Nat.card_zmod] using this
  · refine Or.inr ?_
    obtain ⟨a, ha, hab⟩ := Set.not_subset.1 h
    have hw : ∀ t : ZMod p, μ ᵥ* a ≠ t • μ := fun t ht => hab ⟨t, ht⟩
    have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p × ZMod p)))
      (t := {v | ∃ a ∈ A, v = μ ᵥ* a}) (fun st => st.1 • μ + st.2 • (μ ᵥ* a))
      (fun st _ => ⟨st.1 • 1 + st.2 • a, hclosed.1 _ (by simpa using hclosed.2 1) _ ha _ _, by
        rw [vecMul_add, vecMul_smul, vecMul_smul, vecMul_one]⟩)
      (by
        rintro ⟨s, t⟩ - ⟨s', t'⟩ - hst
        simp only at hst
        by_cases h_step_36891 : t = t'
        · subst h_step_36891
          simpa using smul_left_injective (ZMod p) hμ (add_right_cancel hst)
        · exfalso
          have h2 : (t - t') • (μ ᵥ* a) = (s' - s) • μ := by
            linear_combination (norm := module) hst
          apply hw ((t - t')⁻¹ * (s' - s))
          rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h_step_36891), one_smul])
    simpa [Set.ncard_univ, Nat.card_zmod, sq] using this

lemma le_of_complex_lem_5 [Fact p.Prime] {N : ℕ} {f : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hf : LinearIndependent ℂ f) : N ≤ p ^ 4 := by
  have := hf.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card ℂ (η := Matrix (Fin 2) (Fin 2) (ZMod p)), matrix_zmod_eq_of_prime_lem] at this
  simpa using this


lemma norm_le_lem_74 {Λ : PeriodPair} (hΛ : AuxStruct253 Λ) (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ‖Λ.ω₁‖ ≤ 2 * ‖x * Λ.ω₁ + y * Λ.ω₂‖ := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hpos : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 h1
  set τ := Λ.ω₂ / Λ.ω₁ with h_step_20118
  have he : (x : ℂ) * Λ.ω₁ + y * Λ.ω₂ = Λ.ω₁ * (x + y * τ) := by
    rw [h_step_20118]
    field_simp
  suffices h : 1 / 2 ≤ ‖(x : ℂ) + y * τ‖ by
    rw [he, norm_mul]
    nlinarith
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.2 hy)
    subst hy
    simp only [Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast]
    have : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
    linarith
  · have hτ : 1 ≤ ‖τ‖ := by
      rw [h_step_20118, norm_div, le_div_iff₀ hpos]
      linarith [hΛ.1]
    have aux_sym_8919 : |τ.re| ≤ 1 / 2 := hΛ.2
    have aux_sym_6739 : 1 / 2 ≤ |τ.im| := by
      have h2 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h3 : τ.re ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg τ.re, sq_abs τ.re]
      nlinarith [abs_nonneg τ.im, sq_abs τ.im]
    have h_step_9787 : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
    calc (1 / 2 : ℝ) ≤ |(y : ℝ)| * |τ.im| := by nlinarith [abs_nonneg τ.im]
      _ = |((x : ℂ) + y * τ).im| := by simp [abs_mul]
      _ ≤ _ := Complex.abs_im_le_norm _

lemma norm_le_of_zmod_prime_lem_8 [Fact p.Prime] {Λ : PeriodPair} (hΛ : AuxStruct253 Λ) (a : Fin 2 → ZMod p) (ha : a ≠ 0)
    (ω : ℂ) (hω : ω ∈ Λ.lattice) : ‖Λ.ω₁‖ / (2 * p) ≤ ‖aux_sym_728 Λ a - ω‖ := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hω
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set x : ℤ := (a 0).val - p * m with h_step_5469
  set y : ℤ := (a 1).val - p * n with h_step_11123
  have hx : ((x : ℤ) : ZMod p) = a 0 := by simp [h_step_5469]
  have hy : ((y : ℤ) : ZMod p) = a 1 := by simp [h_step_11123]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    ext i
    fin_cases i
    · simpa [h.1] using hx.symm
    · simpa [h.2] using hy.symm
  have he : aux_sym_728 Λ a - (m * Λ.ω₁ + n * Λ.ω₂) = (x * Λ.ω₁ + y * Λ.ω₂) / p := by
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [aux_sym_728, h_step_5469, h_step_11123]
    push_cast
    field_simp
    ring
  rw [he, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hp]
  nlinarith [norm_le_lem_74 hΛ x y hxy]

lemma weierstrass_norm_le_of_zmod_lem [Fact p.Prime] (hS : AuxNs6443) {Λ : PeriodPair} (hΛ : AuxStruct253 Λ)
    (a : Fin 2 → ZMod p) (ha : a ≠ 0) :
    ‖Λ.weierstrassP (aux_sym_728 Λ a)‖ ≤ (4 * p ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2 := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hpos : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 h1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ((hS Λ hΛ).1 (aux_sym_728 Λ a) (‖Λ.ω₁‖ / (2 * p)) (by positivity) (norm_le_of_zmod_prime_lem_8 hΛ a ha)).trans
    (le_of_eq ?_)
  field_simp
  ring

lemma norm_le_lem_55 (hS : AuxNs6443) {Λ : PeriodPair} (hΛ : AuxStruct253 Λ) : ‖Λ.g₂‖ ≤ 1800 * ‖Λ.ω₁‖⁻¹ ^ 4 := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, (e v : ℂ) = v 0 * Λ.ω₁ + v 1 * Λ.ω₂ := fun v => Λ.latticeEquiv_symm_apply _
  set f : (Fin 2 → ℤ) → ℂ := fun v => ((v 0 * Λ.ω₁ + v 1 * Λ.ω₂) ^ 4)⁻¹ with h_step_21895
  have hG : Λ.G 4 = ∑' v, f v := by
    rw [PeriodPair.G, ← e.tsum_eq (fun l : Λ.lattice => ((l : ℂ) ^ 4)⁻¹)]
    simp only [he, h_step_21895]
  have hf : ∀ v, ‖f v‖ = if 1 ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0 := by
    intro v
    split_ifs with aux_sym_6589
    · simp [h_step_21895, norm_inv, norm_pow]
    · have h0 : v = 0 := by
        ext i
        have h' := (norm_le_pi_norm v i).trans_lt (not_le.1 aux_sym_6589)
        rw [Int.norm_eq_abs] at h'
        have h'' : |v i| < 1 := by exact_mod_cast h'
        rw [abs_lt] at h''
        simp only [Pi.zero_apply]
        omega
      simp [h_step_21895, h0]
  have hsum : ‖∑' v, f v‖ ≤ ∑' v, ‖f v‖ := by
    by_cases hs : Summable fun v => ‖f v‖
    · exact norm_tsum_le_tsum_norm hs
    · rw [tsum_eq_zero_of_not_summable (summable_norm_iff.not.1 hs), tsum_eq_zero_of_not_summable hs]
      simp
  have h_step_38790 := (hS Λ hΛ).2 1 le_rfl
  simp only [one_pow, one_mul] at h_step_38790
  rw [PeriodPair.g₂, norm_mul, hG]
  calc ‖(60 : ℂ)‖ * ‖∑' v, f v‖ ≤ 60 * ∑' v, ‖f v‖ := by
        rw [show ‖(60 : ℂ)‖ = 60 by norm_num]
        gcongr
    _ = 60 * ∑' v : Fin 2 → ℤ, (if 1 ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
        rw [tsum_congr hf]
    _ ≤ 60 * (30 / ‖Λ.ω₁‖ ^ 4) := by gcongr
    _ = _ := by rw [inv_pow]; ring

lemma norm_le_of_zmod_prime_lem [Fact p.Prime] (hS : AuxNs6443) {Λ : PeriodPair} (hΛ : AuxStruct253 Λ)
    (s : Finset (Fin 2 → ZMod p)) (hs : (0 : Fin 2 → ZMod p) ∉ s) :
    ‖weierstrassZmodComplexDef_3 Λ s‖ ≤ (p : ℝ) ^ 2 * (6 * ((4 * p ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2) ^ 2 +
      900 * ‖Λ.ω₁‖⁻¹ ^ 4) := by
  set P := (4 * (p : ℝ) ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2
  have hcard : (s.card : ℝ) ≤ p ^ 2 := by
    have := s.card_le_univ
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have h_step_12338 : ∀ a ∈ s, ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4 := by
    intro a ha
    have h1 := weierstrass_norm_le_of_zmod_lem hS hΛ a (fun h => hs (h ▸ ha))
    have h2 := norm_le_lem_55 hS hΛ
    have e1 : ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2‖ = 6 * ‖Λ.weierstrassP (aux_sym_728 Λ a)‖ ^ 2 := by
      rw [norm_mul, norm_pow]
      norm_num
    have e2 : ‖Λ.g₂ / 2‖ = ‖Λ.g₂‖ / 2 := by
      rw [norm_div]
      norm_num
    calc _ ≤ ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2‖ + ‖Λ.g₂ / 2‖ := norm_sub_le _ _
      _ ≤ 6 * P ^ 2 + 1800 * ‖Λ.ω₁‖⁻¹ ^ 4 / 2 := by
        rw [e1, e2]
        gcongr
      _ = _ := by ring
  calc ‖weierstrassZmodComplexDef_3 Λ s‖ ≤ ∑ a ∈ s, ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, (6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4) := Finset.sum_le_sum h_step_12338
    _ = s.card * (6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

lemma exp_le_lem_125 {x u r l : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hr : 0 ≤ r) (hl : 10 ^ 8 ≤ l)
    (hxE : x ≤ exp (l / 100)) (h_step_15817 : u ≤ exp (l / 100)) (h_step_32379 : r ≤ l) :
    x ^ 2 * (6 * ((4 * x ^ 2 + 300 * r ^ 2) * u ^ 2) ^ 2 + 900 * u ^ 4) ≤ exp l := by
  set E := exp (l / 100) with hE
  have aux_sym_4735 : 1 ≤ E := one_le_exp (by positivity)
  have h_step_3645 : l ≤ E := by
    have := quadratic_le_exp_of_nonneg (x := l / 100) (by positivity)
    nlinarith
  have h_step_7814 : r ≤ E := h_step_32379.trans h_step_3645
  have h_step_42554 : E ^ 10 = exp (l / 10) := by
    rw [hE, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have aux_sym_10106 : (10 : ℝ) ^ 6 ≤ exp (9 * l / 10) := by nlinarith [add_one_le_exp (9 * l / 10)]
  have hsplit : exp l = exp (9 * l / 10) * exp (l / 10) := by
    rw [← exp_add]
    congr 1
    ring
  have h_step_53591 : E ^ 6 ≤ E ^ 10 := pow_le_pow_right₀ aux_sym_4735 (by norm_num)
  have h_step_35653 : E ^ 2 * (6 * ((4 * E ^ 2 + 300 * E ^ 2) * E ^ 2) ^ 2 + 900 * E ^ 4) =
      554496 * E ^ 10 + 900 * E ^ 6 := by ring
  calc x ^ 2 * (6 * ((4 * x ^ 2 + 300 * r ^ 2) * u ^ 2) ^ 2 + 900 * u ^ 4)
      ≤ E ^ 2 * (6 * ((4 * E ^ 2 + 300 * E ^ 2) * E ^ 2) ^ 2 + 900 * E ^ 4) := by gcongr
    _ ≤ 10 ^ 6 * E ^ 10 := by
        rw [h_step_35653]
        nlinarith
    _ ≤ exp l := by
        rw [h_step_42554, hsplit]
        gcongr

lemma aux_le_lem_3858 {X α : ℕ} (hα : 0 < α) (h_step_36515 : α ≤ X) :
    ∃ T : ℕ, 1 ≤ T ∧ X < T ^ 2 * α ∧ T ^ 2 * α ≤ 4 * X := by
  set q := X / α
  have aux_sym_1386 : 1 ≤ q := (Nat.le_div_iff_mul_le hα).2 (by simpa using h_step_36515)
  have hs : 1 ≤ Nat.sqrt q := Nat.sqrt_pos.2 aux_sym_1386
  have hsq := Nat.sqrt_le' q
  have hlt := Nat.lt_succ_sqrt' q
  have h_step_42051 : q * α ≤ X := Nat.div_mul_le_self X α
  have h_step_1819 : X < q * α + α := Nat.lt_div_mul_add hα
  refine ⟨Nat.sqrt q + 1, by omega, ?_, ?_⟩
  · have h1 : q + 1 ≤ (Nat.sqrt q + 1) ^ 2 := hlt
    have h2 := Nat.mul_le_mul_right α h1
    rw [add_mul, one_mul] at h2
    omega
  · have h4 : (Nat.sqrt q + 1) ^ 2 ≤ 4 * q := by nlinarith
    have h5 := Nat.mul_le_mul_right α h4
    rw [mul_assoc] at h5
    omega

lemma zmod_ne_zero_of_prime_lem [Fact p.Prime] {ν : Fin 2 → ℤ} (h : IsCoprime (ν 0) (ν 1)) :
    (fun i => (ν i : ZMod p)) ≠ 0 ∧ 1 ≤ max (ν 0).natAbs (ν 1).natAbs := by
  obtain ⟨u, v, huv⟩ := h
  constructor
  · intro h0
    have h_step_51736 : (ν 0 : ZMod p) = 0 := congr_fun h0 0
    have h_step_48525 : (ν 1 : ZMod p) = 0 := congr_fun h0 1
    have := congr_arg (Int.cast : ℤ → ZMod p) huv
    push_cast at this
    rw [h_step_51736, h_step_48525] at this
    simp at this
  · by_contra hm
    push Not at hm
    obtain ⟨h0, h1⟩ := max_lt_iff.1 hm
    rw [Int.natAbs_eq_zero.1 (Nat.lt_one_iff.1 h0), Int.natAbs_eq_zero.1 (Nat.lt_one_iff.1 h1)] at huv
    simp at huv

lemma of_intermediate_field_matrix_lem {L : IntermediateField ℚ aux_sym_335} {j : L} {Λ : PeriodPair}
    {A B : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : weierstrassGaloisIntermediateFieldDef_12 L j Λ A) (hAB : A ⊆ B) :
    weierstrassGaloisIntermediateFieldDef_12 L j Λ B := by
  obtain ⟨h1, h2, h3, x, y, hxy, hσ⟩ := h
  exact ⟨h1, h2, h3, x, y, hxy, fun σ hσ' =>
    let ⟨g, hg, hu, hact⟩ := hσ σ hσ'
    ⟨g, hAB hg, hu, hact⟩⟩

lemma card_eq_of_matrix_zmod_lem {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : matrixZmodDef_34 A) :
    Nat.card (aux_sym_7724 hA) = A.ncard := Nat.card_coe_set_eq A

end AuxNs5036

open AuxNs5036 in
theorem aux_lem_21021 : AuxNs5036 := by
  intro h_step_4434 _ h_step_30120 h_step_41842 h_step_19887 h_step_32369 h_step_32164 h_step_49823 p hpf L h_step_9087 j Λ A hΛ h_step_5457 hA h_step_50758
  set l := aux_sym_226 (finrank ℚ L) (ht j) p with hl
  by_contra hlt
  push Not at hlt
  have hp := (Fact.out : p.Prime)
  have hd : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have h_step_45122 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have aux_sym_8200 : Real.log p ≤ finrank ℚ L * (ht j + Real.log p + 1) := by nlinarith
  have h_step_42574 : 10 ^ 8 ≤ l := by
    simp only [hl, aux_sym_226]
    nlinarith
  have h_step_43532 : (p : ℝ) ≤ exp (l / 100) := by
    calc (p : ℝ) = exp (Real.log p) := (exp_log (by exact_mod_cast hp.pos)).symm
      _ ≤ exp (l / 100) := by
        gcongr
        simp only [hl, aux_sym_226]
        nlinarith
  have h_step_24568 : 10 ^ 8 ≤ p := by
    have : (10 : ℝ) ^ 8 ≤ p := (h_step_42574.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hlt.le
    exact_mod_cast this
  obtain ⟨hr, hu, -⟩ := h_step_30120 p L j Λ A l (by omega) hΛ h_step_50758 rfl
  have h_step_37587 : ∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 → A ⊆ matrixZmodDef_41 (fun i => (ν i : ZMod p)) →
      p < max (ν 0).natAbs (ν 1).natAbs ^ 4 :=
    fun ν hν hsub => h_step_41842 p L j Λ ν hΛ hν (of_intermediate_field_matrix_lem h_step_50758 hsub) hlt
  obtain ⟨N, S, hN, h0, hinv, hequiv, hind⟩ :=
    h_step_19887 p Λ A h_step_24568 hΛ hA fun ν hν h_step_25880 => h_step_37587 ν hν h_step_25880.subset
  have h_step_41110 := le_of_complex_lem_5 hind
  obtain ⟨hα1, hα3⟩ := aux_le_lem_433 hA
  set α := A.ncard
  have h_step_46541 : 0 < α := lt_of_lt_of_le hp.pos hα1
  have hα4 : α ≤ p ^ 4 := hα3.trans (Nat.pow_le_pow_right hp.pos (by norm_num))
  have h_step_36515 : α ≤ (300 * p ^ 2) ^ 2 := hα4.trans (by nlinarith)
  obtain ⟨T, aux_sym_9572, h_step_19834, h_step_31269⟩ := aux_le_lem_3858 h_step_46541 h_step_36515
  have h_step_37502 : (10 * T) ^ 2 ≤ 10 ^ 13 * N := by
    have : (10 * T) ^ 2 * α ≤ 10 ^ 13 * N * α := by nlinarith
    exact Nat.le_of_mul_le_mul_right this h_step_46541
  have h_step_18917 : 10 * T ≤ p ^ 2 := by
    have h1 : (10 * T) ^ 2 * α ≤ (p ^ 2) ^ 2 * α := by nlinarith
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (Nat.le_of_mul_le_mul_right h1 h_step_46541)
  have h_step_16490 : l ^ 15 ≤ ((10 * T : ℕ) : ℝ) := by
    have h1 : p < T ^ 2 := by
      have : p * p ^ 3 < T ^ 2 * p ^ 3 := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    have h2 : (l ^ 15) ^ 2 < (T : ℝ) ^ 2 := by
      rw [← pow_mul]
      exact hlt.trans (by exact_mod_cast h1)
    have h3 := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg T) h2
    push_cast
    linarith
  have aux_sym_3753 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∈ A := by simpa using (matrix_zmod_mem_lem hA).2 1
  obtain ⟨b, aux_sym_989, h_step_36307⟩ := h_step_32164 p Λ N (10 * T) l (fun i m => weierstrassZmodComplexDef_3 Λ (S i m)) (by omega) h_step_42574 hΛ hr hu
    h_step_43532 h_step_16490 h_step_18917 h_step_41110 h_step_37502 (fun i m => by simp only [hinv i m 1 aux_sym_3753])
    (fun i m => (norm_le_of_zmod_prime_lem h_step_4434 hΛ (S i m) (h0 i m)).trans
      (exp_le_lem_125 (Nat.cast_nonneg _) (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _) h_step_42574 h_step_43532 hu hr))
    (fun b hb a ha k hk => h_step_32369 p L j Λ A N (10 * T) S b a k (by omega) hΛ h_step_50758 h_step_41110 h_step_18917 hequiv hb ha hk)
  set c := ∑ i, (b i : ℂ) • fun m => weierstrassZmodComplexDef_3 Λ (S i m) with h_step_47321
  have hc0 : c ≠ 0 := by
    intro hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 aux_sym_989
    exact hi (by exact_mod_cast Fintype.linearIndependent_iff.1 hind (fun i => (b i : ℂ)) hc i)
  have h_step_53807 : ∀ a ∈ aux_sym_7724 hA, ∀ m, c (m + a) = c m := by
    intro a ha m
    simp only [h_step_47321, Finset.sum_apply, Pi.smul_apply, hinv _ m a ha]
  rcases h_step_49823 p Λ (aux_sym_7724 hA) c T (by omega) h_step_5457 hc0 h_step_53807 aux_sym_9572 h_step_36307 with h1 | ⟨ν, hcop, hν⟩
  · rw [card_eq_of_matrix_zmod_lem] at h1
    nlinarith
  · obtain ⟨hμ, hm1⟩ := zmod_ne_zero_of_prime_lem (p := p) hcop
    set m := max (ν 0).natAbs (ν 1).natAbs
    change m ^ 2 * {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2 at hν
    set V := {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard
    rcases aux_sym_8962 hA _ hμ with ⟨hsub, hV⟩ | hV
    · have h_step_24319 := h_step_37587 ν hμ hsub
      have e2 : p ^ 2 ≤ V ^ 2 := Nat.pow_le_pow_left hV 2
      have aux_sym_7858 : (p + 1) * p ^ 2 * T ^ 2 ≤ m ^ 4 * V ^ 2 * T ^ 2 := by gcongr; exact h_step_24319
      have aux_sym_755 : α * T ^ 2 ≤ p ^ 3 * T ^ 2 := by gcongr
      have aux_sym_6595 := Nat.pow_le_pow_left hν 2
      have aux_sym_8197 : (m ^ 2 * V * T) ^ 2 = m ^ 4 * V ^ 2 * T ^ 2 := by ring
      have h_step_33036 : (p + 1) * p ^ 2 * T ^ 2 = p ^ 3 * T ^ 2 + p ^ 2 * T ^ 2 := by ring
      have aux_sym_8291 : 0 < p ^ 2 * T ^ 2 := by positivity
      nlinarith
    · have h_step_1006 : 300 < T := by
        have : 300 ^ 2 * p ^ 4 < T ^ 2 * p ^ 4 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_right this)
      have h_step_6005 : p ^ 2 ≤ m ^ 2 * V := hV.trans (Nat.le_mul_of_pos_left _ (pow_pos hm1 2))
      have : p ^ 2 * T ≤ m ^ 2 * V * T := Nat.mul_le_mul_right T h_step_6005
      nlinarith

end AuxNs3019.AuxNs6114
