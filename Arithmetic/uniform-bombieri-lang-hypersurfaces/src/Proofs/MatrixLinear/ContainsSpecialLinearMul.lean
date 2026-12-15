import Proofs.MatrixLinear.ContainsSpecialLinearMatrixLinearNs1270
import Proofs.MatrixLinear.ContainsSpecialLinearDetLeMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear
open ArtinGaloisNs2890
variable {ν : ℕ}
open MvPolynomial Module ArtinGaloisNs3042
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L)

section
variable {O} {K : ℕ} {p q : MatrixLinearNs1270 ν L} {t t' : O.ValueGroup}
theorem AbelianHeightsNs314.mul (h : AbelianHeightsNs314 O K p t) (h' : AbelianHeightsNs314 O K q t') : AbelianHeightsNs314 O K (p * q) (t * t') := by
  intro α hα
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Valuation.map_sum_le _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ α.degree := Finsupp.degree_mono (hx ▸ le_self_add)
  have h2 : x.2.degree ≤ α.degree := Finsupp.degree_mono (hx ▸ le_add_self)
  rw [map_mul]
  exact mul_le_mul' (h _ (h1.trans hα)) (h' _ (h2.trans hα))
theorem matrix_linear_eq_lem_1320 (h : AbelianHeightsNs314 O K p t) (h' : AbelianHeightsNs314 O K q t) : AbelianHeightsNs314 O K (p + q) t := by
  intro α hα
  rw [map_add]
  exact (Valuation.map_add _ _ _).trans (max_le (h α hα) (h' α hα))
theorem sum_mem_lem_1762 : AbelianHeightsNs314 O K (0 : MatrixLinearNs1270 ν L) t := by
  intro α _
  rw [map_zero, map_zero]
  exact zero_le
theorem sum_mem_lem_696 {ι : Type} (s : Finset ι) (f : ι → MatrixLinearNs1270 ν L) (h : ∀ i ∈ s, AbelianHeightsNs314 O K (f i) t) :
    AbelianHeightsNs314 O K (∑ i ∈ s, f i) t := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact sum_mem_lem_1762
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact matrix_linear_eq_lem_1320 (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
theorem coeff_val_le_lem : AbelianHeightsNs314 O K (1 : MatrixLinearNs1270 ν L) 1 := by
  intro α _
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · rw [map_one]
  · rw [map_zero]; exact zero_le
theorem coeff_prod_mem_of_val_lem (c : L) (hc : O.valuation c ≤ t) : AbelianHeightsNs314 O K (algebraMap L (MatrixLinearNs1270 ν L) c) t := by
  intro α _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, MvPowerSeries.coeff_one, smul_eq_mul]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero, map_zero]; exact zero_le
theorem prod_mem_lem_236 {ι : Type} (s : Finset ι) (f : ι → MatrixLinearNs1270 ν L) (h : ∀ i ∈ s, AbelianHeightsNs314 O K (f i) 1) :
    AbelianHeightsNs314 O K (∏ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty]; exact coeff_val_le_lem
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have := AbelianHeightsNs314.mul (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
    rwa [mul_one] at this
theorem abs_eq_lem_1382 (h : AbelianHeightsNs314 O K p 1) (n : ℕ) : AbelianHeightsNs314 O K (p ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero]; exact coeff_val_le_lem
  | succ n ih =>
    rw [pow_succ]
    have := AbelianHeightsNs314.mul ih h
    rwa [mul_one] at this
theorem AbelianHeightsNs314.aeval {ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L} (h : ∀ a, AbelianHeightsNs314 O K (ξ a) 1) {P : MatrixLinearNs70 L ν} (hP : PolynomialRingsNs1066 O P t) : AbelianHeightsNs314 O K (aeval ξ P) t := by
  classical
  rw [P.as_sum, map_sum]
  refine sum_mem_lem_696 _ _ fun m _ => ?_
  rw [MvPolynomial.aeval_monomial]
  have := AbelianHeightsNs314.mul (coeff_prod_mem_of_val_lem (P.coeff m) (hP m))
    (prod_mem_lem_236 m.support (fun i => ξ i ^ m i) fun i _ => abs_eq_lem_1382 (h i) (m i))
  rwa [mul_one] at this
theorem coeff_deg_val_le_lem_2 {α : Fin ν →₀ ℕ} (h : AbelianHeightsNs314 O K p (O.valuation (p.coeff α))) (hα : α.degree ≤ K) :
    ∃ α' : Fin ν →₀ ℕ, α'.degree ≤ α.degree ∧ O.valuation (p.coeff α') = O.valuation (p.coeff α) ∧
      ∀ δ : Fin ν →₀ ℕ, δ.degree ≤ K → MonomialOrder.degLex.toSyn δ < MonomialOrder.degLex.toSyn α' →
        O.valuation (p.coeff δ) < O.valuation (p.coeff α) := by
  obtain ⟨s, ⟨hs1, det_eq_lem_132⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := (wellFounded_lt (α := MonomialOrder.degLex.syn (σ := Fin ν))).has_min
    {s | (MonomialOrder.degLex.toSyn.symm s).degree ≤ K ∧
      O.valuation (p.coeff (MonomialOrder.degLex.toSyn.symm s)) = O.valuation (p.coeff α)}
    ⟨MonomialOrder.degLex.toSyn α, by simp [hα]⟩
  refine ⟨MonomialOrder.degLex.toSyn.symm s, ?_, det_eq_lem_132, ?_⟩
  · have hle : s ≤ MonomialOrder.degLex.toSyn α := by
      by_contra hc
      exact artin_galois_exists_of_submodule_matrix_lem _ ⟨by simpa using hα, by simp⟩ (lt_of_not_ge hc)
    have : MonomialOrder.degLex.toSyn (MonomialOrder.degLex.toSyn.symm s) ≤ MonomialOrder.degLex.toSyn α := by
      simpa using hle
    exact Finsupp.DegLex.monotone_degree this
  · intro δ hδ hlt
    refine lt_of_le_of_ne (h δ hδ) ?_
    intro heq
    exact artin_galois_exists_of_submodule_matrix_lem (MonomialOrder.degLex.toSyn δ) ⟨by simpa using hδ, by simpa using heq⟩ hlt

theorem AbelianHeightsNs314.submoduleMvpolyPolyDef {α β : Fin ν →₀ ℕ} (h : AbelianHeightsNs314 O K p (O.valuation (p.coeff α))) (h' : AbelianHeightsNs314 O K q (O.valuation (q.coeff β)))
    (hK : α.degree + β.degree ≤ K) : ∃ γ : Fin ν →₀ ℕ, γ.degree ≤ α.degree + β.degree ∧
      O.valuation ((p * q).coeff γ) = O.valuation (p.coeff α) * O.valuation (q.coeff β) := by
  classical
  have h_step_hyp_31946 : α.degree ≤ K := le_trans (Nat.le_add_right _ _) hK
  have h_deg_le_hyp_2 : β.degree ≤ K := le_trans (Nat.le_add_left _ _) hK
  by_cases hp0 : O.valuation (p.coeff α) = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have h0 : O.valuation (p.coeff 0) = 0 := le_antisymm (hp0 ▸ h 0 (by simp)) (by simp)
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, map_mul, h0, hp0,
      zero_mul, zero_mul]
  by_cases polynomial_rings_eq_lem_1442 : O.valuation (q.coeff β) = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have h0 : O.valuation (q.coeff 0) = 0 := le_antisymm (polynomial_rings_eq_lem_1442 ▸ h' 0 (by simp)) (by simp)
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, map_mul, h0, polynomial_rings_eq_lem_1442,
      mul_zero, mul_zero]
  obtain ⟨α', h_step_hyp_54256, h_step_hyp_25848, h_le_hyp_8348⟩ := coeff_deg_val_le_lem_2 h h_step_hyp_31946
  obtain ⟨β', h_step_hyp_16410, h_step_hyp_11382, h_step_hyp_6194⟩ := coeff_deg_val_le_lem_2 h' h_deg_le_hyp_2
  refine ⟨α' + β', ?_, ?_⟩
  · rw [map_add]; omega
  have hmem : (α', β') ∈ Finset.HasAntidiagonal.antidiagonal (α' + β') := by simp
  have h_eq_hyp_1326 : O.valuation (p.coeff α' * q.coeff β') =
      O.valuation (p.coeff α) * O.valuation (q.coeff β) := by rw [map_mul, h_step_hyp_25848, h_step_hyp_11382]
  rw [MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem, Valuation.map_add_eq_of_lt_left, h_eq_hyp_1326]
  rw [h_eq_hyp_1326]
  apply Valuation.map_sum_lt _ (mul_ne_zero hp0 polynomial_rings_eq_lem_1442)
  intro x hx
  obtain ⟨coeff_ne_zero_of_val_lem, hx⟩ := Finset.mem_erase.1 hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have IsPolyCoeffNatDegLePred6 := congrArg Finsupp.degree hx
  rw [map_add, map_add] at IsPolyCoeffNatDegLePred6
  have core_arithmetic_eq_lem_3242 : x.1.degree ≤ K := by omega
  have has_deriv_eq_lem_62 : x.2.degree ≤ K := by omega
  have hs := congrArg MonomialOrder.degLex.toSyn hx
  rw [map_add, map_add] at hs
  have hP := h x.1 core_arithmetic_eq_lem_3242
  have hQ := h' x.2 has_deriv_eq_lem_62
  rw [map_mul]
  rcases lt_trichotomy (MonomialOrder.degLex.toSyn x.1) (MonomialOrder.degLex.toSyn α') with hl | he | hg
  · have h1 := h_le_hyp_8348 x.1 core_arithmetic_eq_lem_3242 hl
    exact (mul_le_mul_of_nonneg_left hQ (by simp)).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 polynomial_rings_eq_lem_1442))
  · exfalso
    apply coeff_ne_zero_of_val_lem
    have h1 : x.1 = α' := MonomialOrder.degLex.toSyn.injective he
    have h2 : x.2 = β' := by rw [h1] at hx; exact add_left_cancel hx
    exact Prod.ext h1 h2
  · have hl : MonomialOrder.degLex.toSyn x.2 < MonomialOrder.degLex.toSyn β' := by
      by_contra hc
      have hc' := le_of_not_gt hc
      have := add_lt_add_of_lt_of_le hg hc'
      rw [hs] at this
      exact lt_irrefl _ this
    have h2 := h_step_hyp_6194 x.2 has_deriv_eq_lem_62 hl
    exact (mul_le_mul_of_nonneg_right hP (by simp)).trans_lt (mul_lt_mul_of_pos_left h2 (zero_lt_iff.2 hp0))
theorem PolynomialRingsNs1066.polynomial_rings_eq_lem_18 {P Q : MatrixLinearNs70 L ν} (h : PolynomialRingsNs1066 O (P * Q) t) {α} (hP : 1 ≤ O.valuation (P.coeff α)) : PolynomialRingsNs1066 O Q t := by
  unfold PolynomialRingsNs1066 at h ⊢
  classical
  intro β
  by_contra hβ
  push Not at hβ
  set v := O.valuation with core_arithmetic_eq_lem_15176
  have hPs : α ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, map_zero] at hP; exact absurd hP (not_le.mpr zero_lt_one)
  have hQs : β ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, map_zero] at hβ; exact absurd hβ (not_lt.mpr zero_le')
  obtain ⟨h_le_hyp_4946, hα1, h_step_hyp_17462⟩ := P.support.exists_max_image (fun a => v (P.coeff a)) ⟨α, hPs⟩
  obtain ⟨h_le_hyp_11092, h_le_hyp_2972, h_step_hyp_23558⟩ := Q.support.exists_max_image (fun a => v (Q.coeff a)) ⟨β, hQs⟩
  obtain ⟨α0, hα0, h_step_hyp_5628⟩ := (P.support.filter (fun a => v (P.coeff a) = v (P.coeff h_le_hyp_4946))).exists_max_image toLex
    ⟨h_le_hyp_4946, Finset.mem_filter.mpr ⟨hα1, rfl⟩⟩
  obtain ⟨h_ne_zero_hyp_1158, h_ne_zero_hyp_1696, h_step_hyp_63100⟩ := (Q.support.filter (fun a => v (Q.coeff a) = v (Q.coeff h_le_hyp_11092))).exists_max_image toLex
    ⟨h_le_hyp_11092, Finset.mem_filter.mpr ⟨h_le_hyp_2972, rfl⟩⟩
  rw [Finset.mem_filter] at hα0 h_ne_zero_hyp_1696
  set matrix_linear_mem_lem_2048 := v (P.coeff h_le_hyp_4946)
  set mQ := v (Q.coeff h_le_hyp_11092)
  have h_eq_hyp_7688 : 1 ≤ matrix_linear_mem_lem_2048 := hP.trans (h_step_hyp_17462 α hPs)
  have h_le_hyp_11174 : t < mQ := hβ.trans_le (h_step_hyp_23558 β hQs)
  have h_ne_zero_hyp_1454 : matrix_linear_mem_lem_2048 ≠ 0 := (zero_lt_one.trans_le h_eq_hyp_7688).ne'
  have h_ne_zero_hyp_1358 : mQ ≠ 0 := (zero_le'.trans_lt h_le_hyp_11174).ne'
  have h_eq_hyp_1326 : v (P.coeff α0 * Q.coeff h_ne_zero_hyp_1158) = matrix_linear_mem_lem_2048 * mQ := by rw [map_mul, hα0.2, h_ne_zero_hyp_1696.2]
  have h_prod_mem_hyp_4 : v (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (α0 + h_ne_zero_hyp_1158)).erase (α0, h_ne_zero_hyp_1158), P.coeff x.1 * Q.coeff x.2) < matrix_linear_mem_lem_2048 * mQ := by
    refine Valuation.map_sum_lt _ (mul_ne_zero h_ne_zero_hyp_1454 h_ne_zero_hyp_1358) fun x hx => ?_
    rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    by_cases hx1 : P.coeff x.1 = 0
    · rw [hx1, map_zero, zero_mul]; exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_1454 h_ne_zero_hyp_1358)
    by_cases hx2 : Q.coeff x.2 = 0
    · rw [hx2, map_zero, mul_zero]; exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_1454 h_ne_zero_hyp_1358)
    have witt_subspace_le_of_fin_place_ideal_lem_2 : v (P.coeff x.1) ≤ matrix_linear_mem_lem_2048 := h_step_hyp_17462 _ (MvPolynomial.mem_support_iff.mpr hx1)
    have matrix_linear_le_lem_2210 : v (Q.coeff x.2) ≤ mQ := h_step_hyp_23558 _ (MvPolynomial.mem_support_iff.mpr hx2)
    rcases witt_subspace_le_of_fin_place_ideal_lem_2.lt_or_eq with l1 | e1
    · calc v (P.coeff x.1) * v (Q.coeff x.2) ≤ v (P.coeff x.1) * mQ := by gcongr
        _ < matrix_linear_mem_lem_2048 * mQ := mul_lt_mul_of_pos_right l1 (zero_lt_iff.mpr h_ne_zero_hyp_1358)
    rcases matrix_linear_le_lem_2210.lt_or_eq with sqrtNormIntegralDef | e2
    · rw [e1]; exact mul_lt_mul_of_pos_left sqrtNormIntegralDef (zero_lt_iff.mpr h_ne_zero_hyp_1454)
    exfalso
    have t1 : toLex x.1 ≤ toLex α0 := h_step_hyp_5628 _ (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hx1, e1⟩)
    have t2 : toLex x.2 ≤ toLex h_ne_zero_hyp_1158 := h_step_hyp_63100 _ (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hx2, e2⟩)
    have hs : toLex x.1 + toLex x.2 = toLex α0 + toLex h_ne_zero_hyp_1158 := by
      rw [← toLex_add, ← toLex_add, hx.2]
    rcases t1.lt_or_eq with l1 | h_step_hyp_50370
    · exact absurd hs (add_lt_add_of_lt_of_le l1 t2).ne
    have a1 : x.1 = α0 := toLex.injective h_step_hyp_50370
    have a2 : x.2 = h_ne_zero_hyp_1158 := by rw [a1] at hs; exact toLex.injective (add_left_cancel hs)
    exact hx.1 (Prod.ext a1 a2)
  have key : v ((P * Q).coeff (α0 + h_ne_zero_hyp_1158)) = matrix_linear_mem_lem_2048 * mQ := by
    have hm : ((α0, h_ne_zero_hyp_1158) : (Fin (ν + 1) →₀ ℕ) × (Fin (ν + 1) →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal (α0 + h_ne_zero_hyp_1158) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ (fun x => P.coeff x.1 * Q.coeff x.2) hm]
    rw [Valuation.map_add_eq_of_lt_left _ (h_eq_hyp_1326 ▸ h_prod_mem_hyp_4), h_eq_hyp_1326]
  have := h (α0 + h_ne_zero_hyp_1158)
  rw [key] at this
  exact absurd (h_le_hyp_11174.trans_le ((le_mul_of_one_le_left' h_eq_hyp_7688).trans this)) (lt_irrefl _)
end
theorem coeff_deg_eq_zero_lem_10 (f g : MatrixLinearNs1270 ν L) (m n : ℕ)
    (hf : ∀ γ : Fin ν →₀ ℕ, γ.degree < m → f.coeff γ = 0)
    (hg : ∀ γ : Fin ν →₀ ℕ, γ.degree < n → g.coeff γ = 0) :
    ∀ γ : Fin ν →₀ ℕ, γ.degree < m + n → (f * g).coeff γ = 0 := by
  classical
  intro γ hγ
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h2 : p.1.degree + p.2.degree = γ.degree := by
    rw [← hp, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← Finset.sum_add_distrib]
    rfl
  by_cases h1 : p.1.degree < m
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem coeff_deg_eq_zero_lem_2 (p P q Q : MatrixLinearNs1270 ν L) (n m : ℕ)
    (hP : ∀ γ : Fin ν →₀ ℕ, γ.degree < n → P.coeff γ = 0)
    (hp : ∀ γ : Fin ν →₀ ℕ, γ.degree < n + 1 → (p - P).coeff γ = 0)
    (hQ : ∀ γ : Fin ν →₀ ℕ, γ.degree < m → Q.coeff γ = 0)
    (hq : ∀ γ : Fin ν →₀ ℕ, γ.degree < m + 1 → (q - Q).coeff γ = 0) :
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n + m → (P * Q).coeff γ = 0) ∧
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n + m + 1 → (p * q - P * Q).coeff γ = 0) := by
  refine ⟨coeff_deg_eq_zero_lem_10 P Q n m hP hQ, ?_⟩
  have hq' : ∀ γ : Fin ν →₀ ℕ, γ.degree < m → q.coeff γ = 0 := by
    intro γ hγ
    have h1 := hq γ (by omega)
    have h2 := hQ γ hγ
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, h2]
  have e : p * q - P * Q = (p - P) * q + P * (q - Q) := by ring
  intro γ hγ
  rw [e, map_add, coeff_deg_eq_zero_lem_10 (p - P) q (n + 1) m hp hq' γ (by omega),
    coeff_deg_eq_zero_lem_10 P (q - Q) n (m + 1) hP hq γ (by omega), add_zero]

theorem coeff_deg_eq_zero_lem (p P : MatrixLinearNs1270 ν L) (n : ℕ)
    (hP : ∀ γ : Fin ν →₀ ℕ, γ.degree < n → P.coeff γ = 0)
    (hp : ∀ γ : Fin ν →₀ ℕ, γ.degree < n + 1 → (p - P).coeff γ = 0) (e : ℕ) :
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n * e → (P ^ e).coeff γ = 0) ∧
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n * e + 1 → (p ^ e - P ^ e).coeff γ = 0) := by
  induction e with
  | zero => exact ⟨fun γ h => by omega, fun γ _ => by simp⟩
  | succ e ih =>
    have h := coeff_deg_eq_zero_lem_2 (p ^ e) (P ^ e) p P (n * e) n ih.1 ih.2 hP hp
    rw [pow_succ, pow_succ, show n * (e + 1) = n * e + n by ring]
    exact h

theorem coeff_eq_lem_432 (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (a : Fin (ν + 1)) : ideal_deg_exists_of_mvpoly_poly_lem ξ a 0 = (ξ a).coeff 0 := by
  simp [ideal_deg_exists_of_mvpoly_poly_lem]
theorem coeff_eq_lem_230 (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (a : Fin (ν + 1)) (i : Fin ν) :
    ideal_deg_exists_of_mvpoly_poly_lem ξ a i.succ = (ξ a).coeff (Finsupp.single i 1) := by
  simp [ideal_deg_exists_of_mvpoly_poly_lem]

theorem matrix_linear_exists_of_deg_lem (γ : Fin ν →₀ ℕ) (h : γ.degree < 2) :
    γ = 0 ∨ ∃ i, γ = Finsupp.single i 1 := by
  classical
  by_cases h0 : γ = 0
  · exact Or.inl h0
  right
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h0 (Finsupp.ext hc)
  refine ⟨i, ?_⟩
  have hsplit : γ.degree = γ i + ∑ j ∈ Finset.univ.erase i, γ j := by
    rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h_prod_mem_hyp_4 : ∑ j ∈ Finset.univ.erase i, γ j = 0 := by omega
  ext j
  by_cases hj : j = i
  · subst hj
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
    exact (Finset.sum_eq_zero_iff.1 h_prod_mem_hyp_4) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)

theorem matrix_coeff_eq_lem_10 (lam : Fin (ν + 1) → MatrixLinearNs1270 ν L) (hl : ideal_deg_exists_of_mvpoly_poly_lem lam = 1) (a : Fin (ν + 1)) :
    (lam a).coeff 0 = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a 0 ∧
    ∀ i : Fin ν, (lam a).coeff (Finsupp.single i 1) = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a i.succ := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← hl, coeff_eq_lem_432]
  · rw [← hl, coeff_eq_lem_230]

theorem coeff_deg_eq_zero_of_matrix_lem (lam : Fin (ν + 1) → MatrixLinearNs1270 ν L) (hl : ideal_deg_exists_of_mvpoly_poly_lem lam = 1) (a : Fin (ν + 1)) (P : MatrixLinearNs1270 ν L)
    (h0 : P.coeff 0 = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a 0)
    (h1 : ∀ i : Fin ν, P.coeff (Finsupp.single i 1) = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a i.succ) :
    ∀ γ : Fin ν →₀ ℕ, γ.degree < 2 → (lam a - P).coeff γ = 0 := by
  obtain ⟨e0, e1⟩ := matrix_coeff_eq_lem_10 lam hl a
  intro γ hγ
  rcases matrix_linear_exists_of_deg_lem γ hγ with rfl | ⟨i, rfl⟩ <;> rw [map_sub, sub_eq_zero]
  · rw [e0, h0]
  · rw [e1 i, h1 i]

theorem coeff_deg_eq_zero_lem_12 (i : Fin ν) :
    ∀ γ : Fin ν →₀ ℕ, γ.degree < 1 → (MvPowerSeries.X i : MatrixLinearNs1270 ν L).coeff γ = 0 := by
  intro γ hγ
  have h0 : γ = 0 := by
    rcases matrix_linear_exists_of_deg_lem γ (by omega) with h | ⟨j, h⟩
    · exact h
    · rw [h, Finsupp.degree_single] at hγ; omega
  rw [h0]
  exact MvPowerSeries.coeff_zero_X i

theorem coeff_deg_sum_eq_zero_lem {ι : Type} (s : Finset ι) (p P : ι → MatrixLinearNs1270 ν L) (n : ι → ℕ)
    (hP : ∀ i ∈ s, ∀ γ : Fin ν →₀ ℕ, γ.degree < n i → (P i).coeff γ = 0)
    (hp : ∀ i ∈ s, ∀ γ : Fin ν →₀ ℕ, γ.degree < n i + 1 → (p i - P i).coeff γ = 0) :
    (∀ γ : Fin ν →₀ ℕ, γ.degree < ∑ i ∈ s, n i → (∏ i ∈ s, P i).coeff γ = 0) ∧
    (∀ γ : Fin ν →₀ ℕ, γ.degree < ∑ i ∈ s, n i + 1 → (∏ i ∈ s, p i - ∏ i ∈ s, P i).coeff γ = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun γ h => by simp at h, fun γ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    have h := coeff_deg_eq_zero_lem_2 (p i) (P i) (∏ j ∈ s, p j) (∏ j ∈ s, P j) (n i) (∑ j ∈ s, n j)
      (hP i (Finset.mem_insert_self i s)) (hp i (Finset.mem_insert_self i s)) ih1 ih2
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact h

theorem prod_eq_lem_124 (β : Fin ν →₀ ℕ) :
    (∏ i : Fin ν, (MvPowerSeries.X i : MatrixLinearNs1270 ν L) ^ β i) = MvPowerSeries.monomial β 1 := by
  classical
  have key : ∀ s : Finset (Fin ν), (∏ i ∈ s, (MvPowerSeries.X i : MatrixLinearNs1270 ν L) ^ β i) =
      MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (β i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      ext γ
      simp [MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [key]
  congr 1
  ext j
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem coeff_prod_eq_of_deg_lem (lam : Fin (ν + 1) → MatrixLinearNs1270 ν L) (hl : ideal_deg_exists_of_mvpoly_poly_lem lam = 1) (a : ℕ) (β γ : Fin ν →₀ ℕ)
    (hγ : γ.degree ≤ β.degree) :
    (lam 0 ^ a * ∏ i : Fin ν, lam i.succ ^ β i).coeff γ = if γ = β then 1 else 0 := by
  classical
  have n0 := coeff_deg_eq_zero_lem (lam 0) 1 0 (fun γ h => by omega)
    (fun γ h => coeff_deg_eq_zero_of_matrix_lem lam hl 0 1 (by simp [MvPowerSeries.coeff_one])
      (fun i => by rw [MvPowerSeries.coeff_one, if_neg (by simp), Matrix.one_apply_ne (Fin.succ_ne_zero i).symm])
      γ (by omega)) a
  have core_arithmetic_eq_lem_18448 := fun i : Fin ν => coeff_deg_eq_zero_lem (lam i.succ) (MvPowerSeries.X i) 1 (coeff_deg_eq_zero_lem_12 i)
    (coeff_deg_eq_zero_of_matrix_lem lam hl i.succ _
      (by rw [MvPowerSeries.coeff_zero_X, Matrix.one_apply_ne (Fin.succ_ne_zero i)])
      (fun i' => by
        rw [MvPowerSeries.coeff_X, Matrix.one_apply]
        by_cases h : i' = i
        · subst h; simp
        · rw [if_neg (fun e => h (Finsupp.single_left_injective one_ne_zero e)),
            if_neg (fun e => h (Fin.succ_injective _ e).symm)])) (β i)
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := coeff_deg_sum_eq_zero_lem Finset.univ (fun i => lam i.succ ^ β i)
    (fun i => MvPowerSeries.X i ^ β i) (fun i => 1 * β i) (fun i _ => (core_arithmetic_eq_lem_18448 i).1) (fun i _ => (core_arithmetic_eq_lem_18448 i).2)
  have n := coeff_deg_eq_zero_lem_2 _ _ _ _ (0 * a) (∑ i, 1 * β i) n0.1 n0.2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  have IsPolyCoeffNatDegLePred6 : β.degree = ∑ i, β i := Finsupp.degree_eq_sum β
  have hd := n.2 γ (by simp only [zero_mul, one_mul, zero_add]; omega)
  rw [map_sub, sub_eq_zero] at hd
  rw [hd, one_pow, one_mul, prod_eq_lem_124, MvPowerSeries.coeff_monomial]

theorem submodule_sum_mem_of_matrix_lem (k : ℕ) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    ∀ p ∈ homogeneousSubmodule (Fin (ν + 1)) L k,
      (bind₁ (fun a => ∑ i, C (M a i) * X i) : MatrixLinearNs70 L ν →ₐ[L] MatrixLinearNs70 L ν).toLinearMap p ∈
        homogeneousSubmodule (Fin (ν + 1)) L k := by
  intro p hp
  rw [mem_homogeneousSubmodule] at hp ⊢
  have h := hp.eval₂ (algebraMap L (MatrixLinearNs70 L ν)) (fun a => ∑ i, C (M a i) * X i)
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ r)
    (fun a => IsHomogeneous.sum _ _ 1 fun i _ => isHomogeneous_C_mul_X _ _)
  rw [one_mul] at h
  exact h

noncomputable def submoduleMatrixDef_2 (k : ℕ) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    homogeneousSubmodule (Fin (ν + 1)) L k →ₗ[L] homogeneousSubmodule (Fin (ν + 1)) L k :=
  (bind₁ (fun a => ∑ i, C (M a i) * X i) : MatrixLinearNs70 L ν →ₐ[L] MatrixLinearNs70 L ν).toLinearMap.restrict (submodule_sum_mem_of_matrix_lem k M)

theorem submodule_sum_eq_of_matrix_lem (k : ℕ) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (p : homogeneousSubmodule (Fin (ν + 1)) L k) :
    ((submoduleMatrixDef_2 k M p : homogeneousSubmodule (Fin (ν + 1)) L k) : MatrixLinearNs70 L ν) =
      bind₁ (fun a => ∑ i, C (M a i) * X i) (p : MatrixLinearNs70 L ν) := rfl

theorem matrix_sum_eq_lem_38 (k : ℕ) : submoduleMatrixDef_2 k (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) = LinearMap.id := by
  ext p : 1
  apply Subtype.ext
  rw [submodule_sum_eq_of_matrix_lem]
  have e : (fun a : Fin (ν + 1) => ∑ i, C ((1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a i) * (X i : MatrixLinearNs70 L ν)) = X := by
    funext a
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb), map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ a) h), Matrix.one_apply_eq, map_one, one_mul]
  rw [e, bind₁_X_left]
  rfl

theorem matrix_linear_eq_of_matrix_lem_1298 (k : ℕ) (M M' : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    submoduleMatrixDef_2 k (M * M') = submoduleMatrixDef_2 k M' ∘ₗ submoduleMatrixDef_2 k M := by
  ext p : 1
  apply Subtype.ext
  rw [LinearMap.comp_apply, submodule_sum_eq_of_matrix_lem, submodule_sum_eq_of_matrix_lem, submodule_sum_eq_of_matrix_lem, bind₁_bind₁]
  congr 2
  funext a
  simp only [map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

noncomputable def matrixDef_800 (k : ℕ) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L →* L where
  toFun M := LinearMap.det (submoduleMatrixDef_2 k M)
  map_one' := by rw [matrix_sum_eq_lem_38, LinearMap.det_id]
  map_mul' M M' := by rw [matrix_linear_eq_of_matrix_lem_1298, LinearMap.det_comp, mul_comm]

theorem matrix_eq_of_submodule_deg_lem (k : ℕ) (μ : Basis (MatrixLinearNs1768 ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k))
    (hμ : ∀ α, (μ α : MatrixLinearNs70 L ν) = X 0 ^ (k - α.1.degree) * ∏ i : Fin ν, X i.succ ^ α.1 i) (c : L) :
    submoduleMatrixDef_2 k (c • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)) = (c ^ k) • LinearMap.id := by
  refine μ.ext fun α => ?_
  apply Subtype.ext
  rw [submodule_sum_eq_of_matrix_lem, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul, hμ]
  have e : (fun a : Fin (ν + 1) => ∑ i, C ((c • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)) a i) * (X i : MatrixLinearNs70 L ν)) =
      fun a => C c * X a := by
    funext a
    rw [Finset.sum_eq_single a (fun b _ hb => by
        rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_zero, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ a) h), Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [e]
  have hd : α.1.degree = ∑ i, α.1 i := Finsupp.degree_eq_sum α.1
  have hk : α.1.degree ≤ k := α.2
  simp only [map_mul, map_pow, map_prod, bind₁_X_right, mul_pow, Finset.prod_mul_distrib]
  rw [smul_eq_C_mul]
  have h3 : c ^ k = c ^ (k - α.1.degree) * ∏ i, c ^ α.1 i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; omega
  rw [h3, C_mul, C_pow, map_prod]
  simp only [C_pow]
  ring

theorem matrix_card_eq_of_submodule_deg_lem (k : ℕ) (μ : Basis (MatrixLinearNs1768 ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k))
    (hμ : ∀ α, (μ α : MatrixLinearNs70 L ν) = X 0 ^ (k - α.1.degree) * ∏ i : Fin ν, X i.succ ^ α.1 i) (c : L) :
    matrixDef_800 k (c • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)) = c ^ (k * Fintype.card (MatrixLinearNs1768 ν k)) := by
  show LinearMap.det (submoduleMatrixDef_2 k _) = _
  rw [matrix_eq_of_submodule_deg_lem k μ hμ, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_eq_card_basis μ, pow_mul]

noncomputable def submoduleDef_282 (k : ℕ) (η : Fin (ν + 1) → MatrixLinearNs1270 ν L) :
    homogeneousSubmodule (Fin (ν + 1)) L k →ₗ[L] (MatrixLinearNs1768 ν k → L) :=
  LinearMap.pi fun β => MvPowerSeries.coeff β.1 ∘ₗ (aeval η : MatrixLinearNs70 L ν →ₐ[L] MatrixLinearNs1270 ν L).toLinearMap ∘ₗ
    (homogeneousSubmodule (Fin (ν + 1)) L k).subtype

theorem coeff_eq_of_submodule_lem_2 (k : ℕ) (η : Fin (ν + 1) → MatrixLinearNs1270 ν L) (p : homogeneousSubmodule (Fin (ν + 1)) L k) (β : MatrixLinearNs1768 ν k) :
    submoduleDef_282 k η p β = (aeval η (p : MatrixLinearNs70 L ν)).coeff β.1 := rfl

theorem sum_eq_of_matrix_det_lem (k : ℕ) (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (J : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (matrix_eq_zero_lem_168 : IsUnit J.det) :
    submoduleDef_282 k ξ = submoduleDef_282 k (fun a => ∑ b, J⁻¹ a b • ξ b) ∘ₗ submoduleMatrixDef_2 k J := by
  have e : (fun a => aeval (fun a => ∑ b, J⁻¹ a b • ξ b) (∑ i, C (J a i) * X i : MatrixLinearNs70 L ν)) = ξ := by
    funext a
    simp only [map_sum, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv J matrix_eq_zero_lem_168]
    simp [Matrix.one_apply]
  ext p : 1
  funext β
  rw [LinearMap.comp_apply, coeff_eq_of_submodule_lem_2, coeff_eq_of_submodule_lem_2, submodule_sum_eq_of_matrix_lem, aeval_bind₁, e]

theorem sum_eq_of_matrix_lem_206 (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    ideal_deg_exists_of_mvpoly_poly_lem (fun a => ∑ b, M a b • ξ b) = M * ideal_deg_exists_of_mvpoly_poly_lem ξ := by
  ext a i
  induction i using Fin.cases with
  | zero => simp [coeff_eq_lem_432, Matrix.mul_apply, map_sum]
  | succ i => simp [coeff_eq_lem_230, Matrix.mul_apply, map_sum]

open Classical in
theorem matrix_det_eq_of_submodule_deg_lem (k : ℕ) (lam : Fin (ν + 1) → MatrixLinearNs1270 ν L) (hl : ideal_deg_exists_of_mvpoly_poly_lem lam = 1)
    (μ : Basis (MatrixLinearNs1768 ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k))
    (hμ : ∀ α, (μ α : MatrixLinearNs70 L ν) = X 0 ^ (k - α.1.degree) * ∏ i : Fin ν, X i.succ ^ α.1 i) :
    (LinearMap.toMatrix μ (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k lam)).det = 1 := by
  rw [← Matrix.det_transpose]
  have hM : ∀ β' β : MatrixLinearNs1768 ν k, (LinearMap.toMatrix μ (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k lam)).transpose β' β =
      (aeval lam (μ β' : MatrixLinearNs70 L ν)).coeff β.1 := by
    intro β' β
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, coeff_eq_of_submodule_lem_2]
  have h_eq_hyp_6180 : ∀ β' β : MatrixLinearNs1768 ν k, β.1.degree ≤ β'.1.degree →
      (aeval lam (μ β' : MatrixLinearNs70 L ν)).coeff β.1 = if β = β' then 1 else 0 := by
    intro β' β h
    have h_le_hyp_8424 : aeval lam (μ β' : MatrixLinearNs70 L ν) = lam 0 ^ (k - β'.1.degree) * ∏ i : Fin ν, lam i.succ ^ β'.1 i := by
      rw [hμ]
      simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [h_le_hyp_8424, coeff_prod_eq_of_deg_lem lam hl _ _ _ h]
    by_cases hb : β = β'
    · subst hb; simp
    · rw [if_neg hb, if_neg (fun h2 => hb (Subtype.ext h2))]
  have hbt : Matrix.BlockTriangular (LinearMap.toMatrix μ (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k lam)).transpose
      (fun β => β.1.degree) := by
    intro β' β h
    rw [hM, h_eq_hyp_6180 β' β h.le, if_neg]
    rintro rfl
    exact lt_irrefl _ h
  rw [hbt.det]
  refine Finset.prod_eq_one fun d _ => ?_
  have h1 : (LinearMap.toMatrix μ (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k lam)).transpose.toSquareBlock
      (fun β => β.1.degree) d = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.one_apply]
    change (LinearMap.toMatrix μ (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k lam)).transpose i j = _
    have hi' : i.1.degree = d := hi
    have hj' : j.1.degree = d := hj
    rw [hM, h_eq_hyp_6180 i j (by rw [hi', hj'])]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ (⟨i, hi⟩ : {a : MatrixLinearNs1768 ν k // a.1.degree = d}) = ⟨j, hj⟩ := fun h2 => h (congrArg Subtype.val h2)
      rw [if_neg (Ne.symm h), if_neg h']
  rw [h1, Matrix.det_one]

open Classical in
theorem matrix_det_ne_zero_of_submodule_lem_4 [CharZero L] {k : ℕ} (g : Basis (MatrixLinearNs1768 ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k)) : ∃ c : L, c ≠ 0 ∧
    ∀ ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L, (ideal_deg_exists_of_mvpoly_poly_lem ξ).det ≠ 0 → (Matrix.of fun α β : MatrixLinearNs1768 ν k => (aeval ξ (g α : MatrixLinearNs70 L ν)).coeff β.1).det ^ (ν + 1) =
      c * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det ^ (k * Fintype.card (MatrixLinearNs1768 ν k)) := by
  obtain ⟨μ, hμ⟩ := matrix_linear_prop_of_submodule_deg_lem (L := L) (N := ν) k
  refine ⟨(LinearMap.toMatrix g μ LinearMap.id).det ^ (ν + 1), ?_, ?_⟩
  · have h1 : LinearMap.toMatrix μ g LinearMap.id * LinearMap.toMatrix g μ LinearMap.id = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact pow_ne_zero (ν + 1) (right_ne_zero_of_mul_eq_one h2)
  · intro ξ hξ
    have matrix_eq_zero_lem_168 : IsUnit (ideal_deg_exists_of_mvpoly_poly_lem ξ).det := isUnit_iff_ne_zero.mpr hξ
    have hl : ideal_deg_exists_of_mvpoly_poly_lem (fun a => ∑ b, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ a b • ξ b) = 1 := by
      rw [sum_eq_of_matrix_lem_206, Matrix.nonsing_inv_mul _ matrix_eq_zero_lem_168]
    have hA : (Matrix.of fun α β : MatrixLinearNs1768 ν k => (aeval ξ (g α : MatrixLinearNs70 L ν)).coeff β.1) =
        (LinearMap.toMatrix g (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k ξ)).transpose := by
      ext α β
      rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, coeff_eq_of_submodule_lem_2]
      rfl
    have e1 : LinearMap.toMatrix g (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k ξ) =
        LinearMap.toMatrix μ (Pi.basisFun L (MatrixLinearNs1768 ν k)) (submoduleDef_282 k (fun a => ∑ b, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ a b • ξ b)) *
          LinearMap.toMatrix g μ LinearMap.id * LinearMap.toMatrix g g (submoduleMatrixDef_2 k (ideal_deg_exists_of_mvpoly_poly_lem ξ)) := by
      rw [sum_eq_of_matrix_det_lem k ξ (ideal_deg_exists_of_mvpoly_poly_lem ξ) matrix_eq_zero_lem_168, LinearMap.toMatrix_comp g g, ← LinearMap.toMatrix_comp g μ,
        LinearMap.comp_id]
    rw [hA, Matrix.det_transpose, e1, Matrix.det_mul, Matrix.det_mul, matrix_det_eq_of_submodule_deg_lem k _ hl μ hμ,
      LinearMap.det_toMatrix, one_mul, mul_pow]
    congr 1
    have h3 := matrix_det_card_eq_lem_8 (matrixDef_800 k) (ideal_deg_exists_of_mvpoly_poly_lem ξ) hξ
    rw [Fintype.card_fin, matrix_card_eq_of_submodule_deg_lem k μ hμ] at h3
    exact h3

def coeffDegDef_2 (η : L) (p : MatrixLinearNs1270 ν L) : MatrixLinearNs1270 ν L := fun α => η ^ α.degree * MvPowerSeries.coeff α p

theorem coeff_deg_eq_lem (η : L) (p : MatrixLinearNs1270 ν L) (α : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff α (coeffDegDef_2 η p) = η ^ α.degree * MvPowerSeries.coeff α p := rfl

noncomputable def matrixLinearDef_918 (η : L) : MatrixLinearNs1270 ν L →ₐ[L] MatrixLinearNs1270 ν L where
  toFun := coeffDegDef_2 η
  map_one' := by
    classical
    ext α
    rw [coeff_deg_eq_lem, MvPowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_mul' p q := by
    classical
    ext α
    rw [coeff_deg_eq_lem, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_deg_eq_lem, coeff_deg_eq_lem, ← hx, map_add Finsupp.degree, pow_add]
    ring
  map_zero' := by
    ext α
    rw [coeff_deg_eq_lem]; simp
  map_add' p q := by
    ext α
    rw [coeff_deg_eq_lem, map_add, map_add, coeff_deg_eq_lem, coeff_deg_eq_lem, mul_add]
  commutes' c := by
    classical
    ext α
    change MvPowerSeries.coeff α (coeffDegDef_2 η (algebraMap L (MatrixLinearNs1270 ν L) c)) = _
    rw [coeff_deg_eq_lem, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp

theorem coeff_deg_eq_lem_8 (η : L) (p : MatrixLinearNs1270 ν L) (α : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff α (matrixLinearDef_918 η p) = η ^ α.degree * MvPowerSeries.coeff α p := rfl

theorem matrix_eq_lem_3014 (η : L) (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) :
    ideal_deg_exists_of_mvpoly_poly_lem (fun a => matrixLinearDef_918 η (ξ a)) = ideal_deg_exists_of_mvpoly_poly_lem ξ * Matrix.diagonal (Fin.cons 1 fun _ => η) := by
  ext a b
  rw [Matrix.mul_diagonal]
  induction b using Fin.cases with
  | zero => simp [coeff_eq_lem_432, coeff_deg_eq_lem_8]
  | succ i => simp [coeff_eq_lem_230, coeff_deg_eq_lem_8, mul_comm]

theorem det_val_le_of_matrix_lem_2 (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (hM : ∀ a b, O.valuation (M a b) ≤ 1) :
    (∀ a b, O.valuation (M.adjugate a b) ≤ 1) ∧ O.valuation M.det ≤ 1 := by
  let M' : Matrix (Fin (ν + 1)) (Fin (ν + 1)) O := Matrix.of fun a b => ⟨M a b, (O.valuation_le_one_iff _).1 (hM a b)⟩
  have hM' : O.subtype.mapMatrix M' = M := by ext a b; rfl
  refine ⟨fun a b => ?_, ?_⟩
  · rw [O.valuation_le_one_iff, ← hM', ← RingHom.map_adjugate]
    exact (M'.adjugate a b).2
  · rw [O.valuation_le_one_iff, ← hM', ← RingHom.map_det]
    exact (M'.det).2

theorem val_le_lem_310 (K : ℕ) (hK : 1 ≤ K) (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (h : ∀ a, AbelianHeightsNs314 O K (ξ a) 1) :
    ∀ a b, O.valuation (ideal_deg_exists_of_mvpoly_poly_lem ξ a b) ≤ 1 := by
  intro a b
  induction b using Fin.cases with
  | zero => rw [coeff_eq_lem_432]; exact h a 0 (by simp)
  | succ i => rw [coeff_eq_lem_230]; exact h a (Finsupp.single i 1) (by simpa using hK)

theorem sum_prop_lem_100 (K : ℕ) (t : O.ValueGroup) (f : Fin (ν + 1) → MatrixLinearNs1270 ν L) (h : ∀ i, AbelianHeightsNs314 O K (f i) t) :
    AbelianHeightsNs314 O K (∑ i, f i) t := by
  intro α hα
  rw [map_sum]
  exact Valuation.map_sum_le _ (fun i _ => h i α hα)

theorem matrix_linear_prop_of_coeff_deg_lem (K j : ℕ) (p q : MatrixLinearNs1270 ν L) (hpq : p * q = 1) (hp0 : MvPowerSeries.coeff 0 p = 1)
    (polynomial_rings_eq_lem_1442 : MvPowerSeries.coeff 0 q = 1)
    (hp : ∀ α : Fin ν →₀ ℕ, j ≤ α.degree → α.degree ≤ K → O.valuation (MvPowerSeries.coeff α p) ≤ 1)
    (hq : ∀ α : Fin ν →₀ ℕ, j ≤ α.degree → α.degree ≤ K → O.valuation (MvPowerSeries.coeff α q) ≤ 1)
    (hK : 2 * (j - 1) ≤ K) : AbelianHeightsNs314 O K p 1 ∧ AbelianHeightsNs314 O K q 1 := by
  classical
  have h0 : (0 : Fin ν →₀ ℕ).degree ≤ j - 1 := by simp
  obtain ⟨α, -, hα⟩ := Finset.exists_max_image (Finset.univ : Finset (MatrixLinearNs1768 ν (j - 1)))
    (fun α => O.valuation (MvPowerSeries.coeff α.1 p)) ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  obtain ⟨β, -, hβ⟩ := Finset.exists_max_image (Finset.univ : Finset (MatrixLinearNs1768 ν (j - 1)))
    (fun α => O.valuation (MvPowerSeries.coeff α.1 q)) ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  have hα1 : 1 ≤ O.valuation (MvPowerSeries.coeff α.1 p) := by
    have := hα ⟨0, h0⟩ (Finset.mem_univ _)
    simpa [hp0] using this
  have h_le_hyp_2972 : 1 ≤ O.valuation (MvPowerSeries.coeff β.1 q) := by
    have := hβ ⟨0, h0⟩ (Finset.mem_univ _)
    simpa [polynomial_rings_eq_lem_1442] using this
  have bp : AbelianHeightsNs314 O K p (O.valuation (MvPowerSeries.coeff α.1 p)) := by
    intro γ hγ
    by_cases h_eq_hyp_5256 : γ.degree ≤ j - 1
    · exact hα ⟨γ, h_eq_hyp_5256⟩ (Finset.mem_univ _)
    · exact (hp γ (by omega) hγ).trans hα1
  have sumProdDef_16 : AbelianHeightsNs314 O K q (O.valuation (MvPowerSeries.coeff β.1 q)) := by
    intro γ hγ
    by_cases h_eq_hyp_5256 : γ.degree ≤ j - 1
    · exact hβ ⟨γ, h_eq_hyp_5256⟩ (Finset.mem_univ _)
    · exact (hq γ (by omega) hγ).trans h_le_hyp_2972
  have h_eq_hyp_9566 := α.2
  have h_eq_hyp_6626 := β.2
  obtain ⟨γ, -, hγ⟩ := AbelianHeightsNs314.submoduleMvpolyPolyDef bp sumProdDef_16 (by omega)
  rw [hpq, MvPowerSeries.coeff_one] at hγ
  have hm : 1 ≤ O.valuation (MvPowerSeries.coeff α.1 p) * O.valuation (MvPowerSeries.coeff β.1 q) :=
    one_le_mul hα1 h_le_hyp_2972
  have mvpoly_poly_tot_deg_le_lem_206 : O.valuation (MvPowerSeries.coeff α.1 p) * O.valuation (MvPowerSeries.coeff β.1 q) = 1 := by
    split_ifs at hγ
    · simpa using hγ.symm
    · rw [map_zero] at hγ
      rw [← hγ] at hm
      exact absurd hm (not_le.mpr zero_lt_one)
  have hA : O.valuation (MvPowerSeries.coeff α.1 p) ≤ 1 :=
    (le_mul_of_one_le_right' h_le_hyp_2972).trans mvpoly_poly_tot_deg_le_lem_206.le
  have hB : O.valuation (MvPowerSeries.coeff β.1 q) ≤ 1 :=
    (le_mul_of_one_le_left' hα1).trans mvpoly_poly_tot_deg_le_lem_206.le
  exact ⟨fun γ hγ => (bp γ hγ).trans hA, fun γ hγ => (sumProdDef_16 γ hγ).trans hB⟩

theorem matrix_linear_eq_lem_8688 {M : Type} [CommMonoid M] (a b : M) (j : ℕ) :
    (a ^ j * b ^ 2) ^ (j + ν) = (a ^ ν * (a ^ j * b ^ 2)) ^ j * b ^ (2 * ν) := by
  calc (a ^ j * b ^ 2) ^ (j + ν) = a ^ (j * (j + ν)) * b ^ (2 * (j + ν)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ = a ^ (ν * j + j * j) * b ^ (2 * j + 2 * ν) := by
        rw [show j * (j + ν) = ν * j + j * j by ring, show 2 * (j + ν) = 2 * j + 2 * ν by ring]
    _ = (a ^ ν * (a ^ j * b ^ 2)) ^ j * b ^ (2 * ν) := by
        rw [pow_add, pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ac_rfl

theorem IdealPrimeNcardStruct [IsAlgClosed L] {b₀ K j : ℕ} (Φ : Fin (ν + 1) → MatrixLinearNs70 L ν) (A : Fin (ν + 1) → Fin (ν + 1) → MatrixLinearNs70 L ν)
    (h : ∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) (e : O.ValueGroup) (he : 1 ≤ e) (hΦ : ∀ a, PolynomialRingsNs1066 O (Φ a) e) (hA : ∀ a b, PolynomialRingsNs1066 O (A a b) e)
    (ξ φ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (c b' : Fin (ν + 1)) (hc : ξ c = 1) (hφ : ∀ a, aeval ξ (Φ a) = aeval ξ (Φ b') * φ a)
    (h1 : ∀ a, AbelianHeightsNs314 O K (ξ a) 1 ∧ AbelianHeightsNs314 O K (φ a) 1) (hw : (ideal_deg_exists_of_mvpoly_poly_lem ξ).det ≠ 0) (hj : 0 < j) (hK : 2 * (j + ν) ≤ K) :
    ∃ val_fld_48, ArtinGaloisNs88 O Φ K (j + ν) (e ^ 2) val_fld_48 ((aeval ξ (Φ b')).coeff 0) ∧
      O.valuation (ideal_deg_exists_of_mvpoly_poly_lem ξ).det ^ (j + ν) = O.valuation (ideal_deg_exists_of_mvpoly_poly_lem val_fld_48).det ^ j * e ^ (2 * ν) := by
  classical
  have h_eq_hyp_4992 : ∀ a, AbelianHeightsNs314 O K (ξ a) 1 := fun a => (h1 a).1
  obtain ⟨-, h_ideal_mem_hyp_32⟩ := det_val_le_of_matrix_lem_2 O (ideal_deg_exists_of_mvpoly_poly_lem ξ) (val_le_lem_310 O K (by omega) ξ h_eq_hyp_4992)
  have hBS : aeval ξ (Φ b') * ∑ i, aeval ξ (A c i) * φ i = 1 := by
    have := congrArg (aeval ξ) (h c)
    simp only [map_pow, aeval_X, hc, one_pow, map_sum, map_mul] at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ i]; ring
  have h_nat_deg_hyp_62 : AbelianHeightsNs314 O K (∑ i, aeval ξ (A c i) * φ i) e :=
    sum_prop_lem_100 O K e _ fun i => by simpa using AbelianHeightsNs314.mul (AbelianHeightsNs314.aeval h_eq_hyp_4992 (hA c i)) (h1 i).2
  have h_step_hyp_18248 : AbelianHeightsNs314 O K (aeval ξ (Φ b')) e := AbelianHeightsNs314.aeval h_eq_hyp_4992 (hΦ b')
  have h0 : MvPowerSeries.coeff 0 (aeval ξ (Φ b')) * MvPowerSeries.coeff 0 (∑ i, aeval ξ (A c i) * φ i) = 1 := by
    have := congrArg (MvPowerSeries.coeff 0) hBS
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, MvPowerSeries.coeff_one] at this
    exact this.trans (by simp)
  have hβ : MvPowerSeries.coeff 0 (aeval ξ (Φ b')) ≠ 0 := left_ne_zero_of_mul_eq_one h0
  have h_step_hyp_3454 : O.valuation (MvPowerSeries.coeff 0 (aeval ξ (Φ b'))) ≤ e := h_step_hyp_18248 0 (by simp)
  have h_val_hyp_2 : O.valuation (MvPowerSeries.coeff 0 (aeval ξ (Φ b')))⁻¹ ≤ e := by
    rw [inv_eq_of_mul_eq_one_right h0]; exact h_nat_deg_hyp_62 0 (by simp)
  have he0 : e ≠ 0 := (zero_lt_one.trans_le he).ne'
  obtain ⟨ε, hε⟩ := O.valuation_surjective e
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((ideal_deg_exists_of_mvpoly_poly_lem ξ).det / ε ^ 2) hj
  have h_val_hyp_190 : O.valuation η ^ j * e ^ 2 = O.valuation (ideal_deg_exists_of_mvpoly_poly_lem ξ).det := by
    have := congrArg O.valuation hη
    rw [map_pow, map_div₀, map_pow, hε] at this
    rw [this, div_mul_cancel₀ _ (pow_ne_zero 2 he0)]
  have matrix_linear_eq_lem_6442 : 1 ≤ e ^ 2 := one_le_pow_of_one_le' he 2
  have hu1 : O.valuation η ≤ 1 := by
    refine (pow_le_one_iff hj.ne').1 ?_
    calc O.valuation η ^ j ≤ O.valuation η ^ j * e ^ 2 := le_mul_of_one_le_right' matrix_linear_eq_lem_6442
      _ ≤ 1 := h_val_hyp_190 ▸ h_ideal_mem_hyp_32
  have h_lt_hyp_1032 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow hj.ne', eq_comm, div_eq_zero_iff] at hη
    rcases hη with hη | hη
    · exact hw hη
    · rw [pow_eq_zero_iff two_ne_zero] at hη
      subst hη
      rw [map_zero] at hε
      exact he0 hε.symm
  have h_supp_mem_hyp_58 : ∀ (p : MatrixLinearNs1270 ν L) α, O.valuation (MvPowerSeries.coeff α (matrixLinearDef_918 η p)) =
      O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α p) := fun p α => by
    rw [coeff_deg_eq_lem_8, map_mul, map_pow]
  have h_step_hyp_35234 : ∀ (p : MatrixLinearNs1270 ν L) α t, O.valuation (MvPowerSeries.coeff α p) ≤ t →
      O.valuation (MvPowerSeries.coeff α (matrixLinearDef_918 η p)) ≤ t := fun p α t hp => by
    rw [h_supp_mem_hyp_58]; exact (mul_le_of_le_one_left' (pow_le_one' hu1 _)).trans hp
  have h_step_hyp_9006 : ∀ P, aeval (fun a => matrixLinearDef_918 η (ξ a)) P = matrixLinearDef_918 η (aeval ξ P) := fun P =>
    (MvPolynomial.comp_aeval_apply ξ (matrixLinearDef_918 η) P).symm
  have hdet' : (ideal_deg_exists_of_mvpoly_poly_lem fun a => matrixLinearDef_918 η (ξ a)).det = η ^ ν * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det := by
    rw [matrix_eq_lem_3014, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp; ring
  have h_eq_hyp_322 : ∀ (x : L) (p : MatrixLinearNs1270 ν L) (α : Fin ν →₀ ℕ), O.valuation x ≤ e → O.valuation (MvPowerSeries.coeff α p) ≤ e →
      j ≤ α.degree → O.valuation (x * MvPowerSeries.coeff α (matrixLinearDef_918 η p)) ≤ 1 := by
    intro x p α hx hp hα
    rw [map_mul, h_supp_mem_hyp_58]
    calc O.valuation x * (O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α p))
        ≤ e * (O.valuation η ^ j * e) := mul_le_mul' hx (mul_le_mul' (pow_le_pow_right_of_le_one' hu1 hα) hp)
      _ = O.valuation η ^ j * e ^ 2 := by rw [pow_two]; ac_rfl
      _ ≤ 1 := h_val_hyp_190 ▸ h_ideal_mem_hyp_32
  set β := MvPowerSeries.coeff 0 (aeval ξ (Φ b')) with h_step_hyp_31898
  set R := matrixLinearDef_918 η with h_eq_hyp_7114
  have hFG : (MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * (MvPowerSeries.C β * R (∑ i, aeval ξ (A c i) * φ i)) = 1 := by
    calc (MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * (MvPowerSeries.C β * R (∑ i, aeval ξ (A c i) * φ i))
        = MvPowerSeries.C (β⁻¹ * β) * R (aeval ξ (Φ b') * ∑ i, aeval ξ (A c i) * φ i) := by
          rw [map_mul, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hβ, hBS, map_one, map_one, one_mul]
  have hF0 : MvPowerSeries.coeff 0 (MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) = 1 := by
    rw [MvPowerSeries.coeff_C_mul, h_eq_hyp_7114, coeff_deg_eq_lem_8, map_zero Finsupp.degree, pow_zero, one_mul,
      ← h_step_hyp_31898, inv_mul_cancel₀ hβ]
  have h_ne_zero_hyp_1506 : MvPowerSeries.coeff 0 (MvPowerSeries.C β * R (∑ i, aeval ξ (A c i) * φ i)) = 1 := by
    rw [MvPowerSeries.coeff_C_mul, h_eq_hyp_7114, coeff_deg_eq_lem_8, map_zero Finsupp.degree, pow_zero, one_mul]
    exact h0
  obtain ⟨h_step_hyp_11026, h_eq_hyp_696⟩ := matrix_linear_prop_of_coeff_deg_lem O K j _ _ hFG hF0 h_ne_zero_hyp_1506
    (fun α hα h_step_hyp_31946 => by rw [MvPowerSeries.coeff_C_mul]; exact h_eq_hyp_322 _ _ α h_val_hyp_2 (h_step_hyp_18248 α h_step_hyp_31946) hα)
    (fun α hα h_step_hyp_31946 => by rw [MvPowerSeries.coeff_C_mul]; exact h_eq_hyp_322 _ _ α h_step_hyp_3454 (h_nat_deg_hyp_62 α h_step_hyp_31946) hα)
    (by omega)
  refine ⟨fun a => R (ξ a), ⟨?_, hβ, ?_, ?_, matrix_linear_eq_lem_6442, ?_, ?_, ?_⟩, ?_⟩
  · rw [hdet']; exact mul_ne_zero (pow_ne_zero ν h_lt_hyp_1032) hw
  · exact fun a α hα => h_step_hyp_35234 _ _ _ (h_eq_hyp_4992 a α hα)
  · intro a α hα
    have hE : aeval (fun a => R (ξ a)) (Φ a) =
        MvPowerSeries.C β * ((MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * R (φ a)) := by
      rw [h_step_hyp_9006, hφ a, map_mul]
      rw [show MvPowerSeries.C β * ((MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * R (φ a)) =
          MvPowerSeries.C (β * β⁻¹) * (R (aeval ξ (Φ b')) * R (φ a)) by rw [map_mul]; ring,
        mul_inv_cancel₀ hβ, map_one, one_mul]
    have hb := AbelianHeightsNs314.mul h_step_hyp_11026 (fun γ hγ => h_step_hyp_35234 _ _ _ ((h1 a).2 γ hγ)) α hα
    rw [hE, MvPowerSeries.coeff_C_mul, map_mul]
    rw [mul_one] at hb
    exact mul_le_of_le_one_right' hb
  · intro a α
    rw [MvPolynomial.coeff_C_mul, map_mul, pow_two]
    exact mul_le_mul' h_val_hyp_2 (hΦ a α)
  · intro P n hP α hα h_step_hyp_31946
    rw [h_step_hyp_9006, h_supp_mem_hyp_58]
    have hb := AbelianHeightsNs314.aeval h_eq_hyp_4992 hP α h_step_hyp_31946
    have hnj : n * j ≤ α.degree := by
      have : n * j ≤ n * (j + ν) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α (aeval ξ P))
        ≤ O.valuation η ^ (n * j) * (e ^ 2) ^ n := mul_le_mul' (pow_le_pow_right_of_le_one' hu1 hnj) hb
      _ = (O.valuation η ^ j * e ^ 2) ^ n := by rw [mul_pow, mul_comm n j, pow_mul]
      _ = O.valuation (ideal_deg_exists_of_mvpoly_poly_lem ξ).det ^ n := by rw [h_val_hyp_190]
      _ ≤ 1 := pow_le_one' h_ideal_mem_hyp_32 n
  · intro a α hα h_step_hyp_31946
    obtain ⟨hadj, -⟩ := det_val_le_of_matrix_lem_2 O (ideal_deg_exists_of_mvpoly_poly_lem fun a => R (ξ a))
      (val_le_lem_310 O K (by omega) _ fun a α hα => h_step_hyp_35234 _ _ _ (h_eq_hyp_4992 a α hα))
    have hsum : O.valuation (∑ b, (ideal_deg_exists_of_mvpoly_poly_lem fun a => R (ξ a)).adjugate a b * MvPowerSeries.coeff α (R (ξ b))) ≤
        O.valuation η ^ α.degree := by
      refine Valuation.map_sum_le _ fun b _ => ?_
      rw [map_mul, h_supp_mem_hyp_58]
      calc O.valuation ((ideal_deg_exists_of_mvpoly_poly_lem fun a => R (ξ a)).adjugate a b) * (O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α (ξ b)))
          ≤ 1 * (O.valuation η ^ α.degree * 1) := mul_le_mul' (hadj a b) (mul_le_mul' le_rfl (h_eq_hyp_4992 b α h_step_hyp_31946))
        _ = O.valuation η ^ α.degree := by rw [one_mul, mul_one]
    have hx0 : O.valuation (η ^ ν * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det) ≠ 0 := by
      rw [Ne, map_eq_zero]; exact mul_ne_zero (pow_ne_zero ν h_lt_hyp_1032) hw
    have hle : O.valuation η ^ α.degree ≤ O.valuation (η ^ ν * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det) := by
      rw [map_mul, map_pow, ← h_val_hyp_190]
      calc O.valuation η ^ α.degree ≤ O.valuation η ^ (ν + (j + 1)) := pow_le_pow_right_of_le_one' hu1 (by omega)
        _ = O.valuation η ^ ν * (O.valuation η ^ j * O.valuation η) := by rw [← pow_succ, ← pow_add]
        _ ≤ O.valuation η ^ ν * (O.valuation η ^ j * e ^ 2) := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hu1.trans matrix_linear_eq_lem_6442))
    have hrw : ∑ b, (ideal_deg_exists_of_mvpoly_poly_lem fun a => R (ξ a))⁻¹ a b * MvPowerSeries.coeff α (R (ξ b)) =
        (η ^ ν * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det)⁻¹ * ∑ b, (ideal_deg_exists_of_mvpoly_poly_lem fun a => R (ξ a)).adjugate a b * MvPowerSeries.coeff α (R (ξ b)) := by
      rw [Matrix.inv_def, hdet', Ring.inverse_eq_inv', Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hrw, map_mul, map_inv₀]
    calc (O.valuation (η ^ ν * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det))⁻¹ * O.valuation (∑ b, (ideal_deg_exists_of_mvpoly_poly_lem fun a => R (ξ a)).adjugate a b * MvPowerSeries.coeff α (R (ξ b)))
        ≤ (O.valuation (η ^ ν * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det))⁻¹ * O.valuation (η ^ ν * (ideal_deg_exists_of_mvpoly_poly_lem ξ).det) :=
          mul_le_mul' le_rfl (hsum.trans hle)
      _ = 1 := inv_mul_cancel₀ hx0
  · rw [hdet', map_mul, map_pow, ← h_val_hyp_190]
    exact matrix_linear_eq_lem_8688 _ _ j
section
open Classical
variable [CharZero L] {Φ : Fin (ν + 1) → MatrixLinearNs70 L ν} {K j : ℕ} {e : O.ValueGroup} {ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L} {β : L} {n a b : ℕ}
  (g : Basis (MatrixLinearNs1768 ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
section
omit [CharZero L]
variable {O} {p q : MatrixLinearNs1270 ν L} {t t' : O.ValueGroup}
theorem coeff_val_le_lem_10 {α : Fin ν →₀ ℕ} (h : ∀ β γ, β + γ = α → O.valuation (p.coeff β) * O.valuation (q.coeff γ) ≤ t) :
    O.valuation ((p * q).coeff α) ≤ t := by
  rw [MvPowerSeries.coeff_mul]
  exact O.valuation.map_sum_le fun x hx => (map_mul _ _ _).trans_le (h _ _ (by simpa using hx))
theorem coeff_prod_lt_lem_4 : AbelianHeightsNs314 O K (1 : MatrixLinearNs1270 ν L) 1 := fun α _ => by rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
theorem abs_prod_eq_lem_10 {m : ℕ} {f : Fin m → MatrixLinearNs1270 ν L} (h : ∀ i, AbelianHeightsNs314 O K (f i) t) : AbelianHeightsNs314 O K (∏ i, f i) (t ^ m) := by
  induction m with
  | zero => simpa using coeff_prod_lt_lem_4
  | succ m ih => rw [Fin.prod_univ_succ, pow_succ']; exact (h 0).mul (ih fun i => h _)
theorem val_eq_lem_316 (h : AbelianHeightsNs314 O K p t) (m : ℕ) : AbelianHeightsNs314 O K (p ^ m) (t ^ m) := by simpa using abs_prod_eq_lem_10 (m := m) fun _ => h
theorem mvpoly_poly_eventually_lem_44 (h : AbelianHeightsNs314 O K p t) (c : L) : AbelianHeightsNs314 O K (c • p) (O.valuation c * t) := fun α hα => by
  rw [map_smul, smul_eq_mul, map_mul]; exact mul_le_mul_right (h α hα) _
theorem coeff_deg_val_le_lem (p : MatrixLinearNs1270 ν L) : ∃ α : Fin ν →₀ ℕ, α.degree ≤ K ∧ AbelianHeightsNs314 O K p (O.valuation (p.coeff α)) :=
  have : Nonempty (MatrixLinearNs1768 ν K) := ⟨⟨0, by simp⟩⟩
  (Finite.exists_max fun α : MatrixLinearNs1768 ν K => O.valuation (p.coeff α.1)).elim fun α h => ⟨α.1, α.2, fun β hβ => h ⟨β, hβ⟩⟩
theorem coeff_val_exists_lem_2 (P : MatrixLinearNs70 L ν) : ∃ α, PolynomialRingsNs1066 O P (O.valuation (P.coeff α)) := by
  obtain ⟨α, -, h⟩ := Finset.exists_max_image (insert 0 P.support) (fun α => O.valuation (P.coeff α)) (by simp)
  refine ⟨α, fun β => (_root_.em _).elim (fun e => h β (Finset.mem_insert_of_mem e)) fun e => ?_⟩
  rw [notMem_support_iff.1 e, map_zero]; exact zero_le
theorem coeff_val_prod_eq_lem {P Q : MatrixLinearNs70 L ν} (h : PolynomialRingsNs1066 O P t) (h' : PolynomialRingsNs1066 O Q t') : PolynomialRingsNs1066 O (P * Q) (t * t') := fun α => by
  rw [coeff_mul]
  exact O.valuation.map_sum_le fun x _ => (map_mul _ _ _).trans_le (mul_le_mul' (h _) (h' _))
theorem coeff_abs_prod_lt_lem {m : ℕ} {f : Fin m → MatrixLinearNs70 L ν} (h : ∀ i, PolynomialRingsNs1066 O (f i) t) : PolynomialRingsNs1066 O (∏ i, f i) (t ^ m) := by
  induction m with
  | zero => intro α; rw [Fin.prod_univ_zero, coeff_one]; split_ifs <;> simp
  | succ m ih => rw [Fin.prod_univ_succ, pow_succ']; exact coeff_val_prod_eq_lem (h 0) (ih fun i => h _)
theorem matrix_linear_prop_lem_1428 (h : ArtinGaloisNs88 O Φ K j e ξ β) {P : MatrixLinearNs70 L ν} (hP : IsProdExistsPred Φ a b P) :
    AbelianHeightsNs314 O K (β⁻¹ ^ a • aeval ξ P) 1 ∧ PolynomialRingsNs1066 O (β⁻¹ ^ a • P) (e ^ a) := by
  obtain ⟨p, q, rfl⟩ := hP
  constructor
  · have := mvpoly_poly_eventually_lem_44 ((abs_prod_eq_lem_10 fun i => h.phi (p i)).mul (abs_prod_eq_lem_10 fun i => h.int (q i))) (β⁻¹ ^ a)
    rw [one_pow, mul_one, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ h.val_fld_6352, one_pow, map_one] at this
    simpa only [map_mul, map_prod, aeval_X] using this
  · have := coeff_val_prod_eq_lem (coeff_abs_prod_lt_lem fun i => h.subsetLogPrice (p i)) (coeff_abs_prod_lt_lem (t := 1) (f := fun i => X (q i)) fun i α => by
      rw [coeff_X]; split_ifs <;> simp)
    simpa only [Finset.prod_mul_distrib, smul_eq_C_mul, mul_assoc, Finset.prod_const, Finset.card_fin, map_pow, one_pow,
      mul_one] using this
theorem sum_eq_of_submodule_lem_34 {M : Type} [AddCommGroup M] [Module L M] (φ : MatrixLinearNs70 L ν →ₗ[L] M) (hβ : β ≠ 0)
    (P : homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)) : ∑ γ, (β ^ a * g.repr P γ) • β⁻¹ ^ a • φ (g γ) = φ P := by
  conv_rhs => rw [← g.sum_repr P, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [smul_smul, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hβ, one_pow, one_mul, Submodule.coe_smul, map_smul]
theorem coeff_deg_val_le_lem_4 (h : AbelianHeightsNs314 O K p 1) (ht : t ≤ 1) (h1 : ∀ α : Fin ν →₀ ℕ, α.degree ≤ 1 → O.valuation (p.coeff α) ≤ t) (m : ℕ) :
    ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation ((p ^ m).coeff α) ≤ t ^ (m - α.degree / 2) := by
  induction m with
  | zero => intro α hα; simpa using coeff_prod_lt_lem_4 α hα
  | succ m ih =>
    intro α hα
    rw [pow_succ]
    refine coeff_val_le_lem_10 fun β γ e => ?_
    have d : β.degree + γ.degree = α.degree := by rw [← e, map_add]
    by_cases c : γ.degree ≤ 1
    · exact (mul_le_mul' (ih β (by omega)) (h1 γ c)).trans ((pow_succ _ _).ge.trans (pow_le_pow_right_of_le_one' ht (by omega)))
    · exact (mul_le_mul' (ih β (by omega)) (h γ (by omega))).trans ((mul_one _).trans_le (pow_le_pow_right_of_le_one' ht (by omega)))
theorem coeff_deg_val_le_lem_6 (h : AbelianHeightsNs314 O K p 1) {α : Fin ν →₀ ℕ} (h1 : O.valuation (p.coeff α) = 1) (hα : α.degree ≤ j) (m : ℕ) (hm : m * j ≤ K) :
    ∃ γ : Fin ν →₀ ℕ, γ.degree ≤ m * j ∧ O.valuation ((p ^ m).coeff γ) = 1 := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hm ⊢
    obtain ⟨γ, a1, a2⟩ := ih (by omega)
    obtain ⟨γ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := AbelianHeightsNs314.submoduleMvpolyPolyDef (p := p ^ m) (α := γ) (by simpa [a2] using val_eq_lem_316 h m) (h1.symm ▸ h) (by omega)
    exact ⟨γ', by omega, by rw [pow_succ, polynomial_rings_eq_lem_4406, a2, h1, one_mul]⟩
theorem coeff_val_le_of_det_deg_lem (h : (ideal_deg_exists_of_mvpoly_poly_lem ξ).det ≠ 0) (c : Fin (ν + 1)) {α : Fin ν →₀ ℕ} (hα : α.degree ≤ 1) :
    O.valuation ((∑ d, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ c d • ξ d).coeff α) ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ d, (ξ d).coeff α = ideal_deg_exists_of_mvpoly_poly_lem ξ d i := by
    rcases matrix_linear_exists_of_deg_lem α (by omega) with rfl | ⟨i, rfl⟩
    · exact ⟨0, fun d => (coeff_eq_lem_432 ξ d).symm⟩
    · exact ⟨i.succ, fun d => (coeff_eq_lem_230 ξ d i).symm⟩
  simp only [map_sum, map_smul, smul_eq_mul, hi]
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ h.isUnit, Matrix.one_apply]
  split_ifs <;> simp
theorem submodule_card_val_exists_lem (c : Fin (ν + 1) → L) : (∑ d, c d • X d : MatrixLinearNs70 L ν) ∈ homogeneousSubmodule (Fin (ν + 1)) L 1 :=
  sum_mem fun d _ => Submodule.smul_mem _ _ (isHomogeneous_X L d)
end
theorem core_arithmetic_prop_lem_2390 (hν : 1 ≤ ν) (h : ArtinGaloisNs88 O Φ K j e ξ β) (hg : ∀ α, IsProdExistsPred Φ a b (g α)) (hb : b + 2 ≤ n) (hK : (4 * n + a) * j + 8 * n + b ≤ K) :
    ∃ N : O.ValueGroup, (∀ c, AbelianHeightsNs314 O K (∑ d, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ c d • ξ d) N) ∧
      N ^ (4 * n * Fintype.card (MatrixLinearNs1768 ν (4 * n + b))) * O.valuation (CoreArithmeticNs2686 g a ξ β) ^ 16 ≤ 1 := by
  have hA : ∀ α γ, (Matrix.of fun α γ : MatrixLinearNs1768 ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : MatrixLinearNs70 L ν)).coeff γ.1) α γ ∈ O :=
    fun α γ => (O.valuation_le_one_iff _).1 ((matrix_linear_prop_lem_1428 h (hg α)).1 γ.1 (γ.2.trans (by omega)))
  choose α hα hb' using fun c => coeff_deg_val_le_lem (O := O) (K := K) (∑ d, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ c d • ξ d)
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => O.valuation ((∑ d, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ c d • ξ d).coeff (α c))
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = (∑ d, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ c d • ξ d).coeff (α c) := ⟨_, rfl⟩
  rw [← hϖ] at hc
  refine ⟨_, fun c' γ hγ => (hb' c' γ hγ).trans (hc c'), ?_⟩
  rcases le_or_gt (O.valuation ϖ) 1 with l | l
  · exact mul_le_one' (pow_le_one' l _) (pow_le_one' ((det_val_le_of_matrix_lem_4 O _ (fun _ => 1) fun i j =>
      (O.valuation_le_one_iff _).2 (hA i j)).trans_eq Finset.prod_const_one) _)
  have h_step_hyp_17952 : O.valuation ϖ ≠ 0 := (zero_lt_one.trans l).ne'
  have t1 : (O.valuation ϖ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ l.le
  obtain ⟨ℓ, val_fld_2394, hℓ⟩ : ∃ ℓ : MatrixLinearNs70 L ν, ℓ.IsHomogeneous 1 ∧ aeval ξ ℓ = ϖ⁻¹ • ∑ d, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ c d • ξ d :=
    ⟨_, Submodule.smul_mem _ ϖ⁻¹ (submodule_card_val_exists_lem ((ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ c)), by simp⟩
  have p1 : AbelianHeightsNs314 O K (aeval ξ ℓ) 1 := by simpa only [hℓ, ← hϖ, map_inv₀, inv_mul_cancel₀ h_step_hyp_17952] using mvpoly_poly_eventually_lem_44 (hb' c) ϖ⁻¹
  have matrix_linear_eq_lem_662 : (4 * n + a) * j = 4 * n * j + a * j := add_mul _ _ _
  obtain ⟨γ, h_mem_hyp_2934, h_step_hyp_49720⟩ := coeff_deg_val_le_lem_6 (j := j) (α := α c) p1 (by rw [hℓ, map_smul, ← hϖ, smul_eq_mul, map_mul, map_inv₀, inv_mul_cancel₀ h_step_hyp_17952])
    (not_lt.1 fun e => l.not_ge (by simpa [hϖ] using h.dual c _ e (hα c))) (4 * n) (by omega)
  obtain ⟨δ, hδ⟩ := coeff_val_exists_lem_2 (O := O) (ℓ ^ (4 * n))
  have h_step_hyp_59176 : 1 ≤ O.valuation ((ℓ ^ (4 * n)).coeff δ) := h_step_hyp_49720.ge.trans (by simpa using AbelianHeightsNs314.aeval h.int hδ γ (by omega))
  have h_step_hyp_47374 : ℓ ^ (4 * n) ≠ 0 := fun e => by simp [e] at h_step_hyp_59176
  let m : homogeneousSubmodule (Fin (ν + 1)) L (4 * n + b) →ₗ[L] homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b) :=
    (LinearMap.mulLeft L (ℓ ^ (4 * n))).restrict fun s hs => by
      have := (val_fld_2394.pow (4 * n)).mul hs
      rwa [show 1 * (4 * n) + (4 * n + b) = 8 * n + b by ring] at this
  let Ψ := (β ^ a • g.equivFun.toLinearMap) ∘ₗ m
  let J : homogeneousSubmodule (Fin (ν + 1)) L (4 * n + b) →ₗ[L] MatrixLinearNs1768 ν (2 * n + b) → L :=
    .pi fun γ => MvPowerSeries.coeff γ.1 ∘ₗ (aeval ξ).toLinearMap ∘ₗ Submodule.subtype _
  have inj : Function.Injective Ψ := fun s s' e => Subtype.ext (mul_left_cancel₀ h_step_hyp_47374 (congrArg Subtype.val
    (g.equivFun.injective (smul_right_injective _ (pow_ne_zero a h.val_fld_6352) e))))
  obtain ⟨μ, -⟩ := matrix_linear_prop_of_submodule_deg_lem (L := L) (N := ν) (4 * n + b)
  have := Module.Finite.of_basis μ
  have r1 := J.finrank_range_add_finrank_ker
  have r2 := (LinearMap.range J).finrank_le
  rw [finrank_eq_card_basis μ, (Submodule.equivMapOfInjective Ψ inj _).finrank_eq] at r1
  rw [Module.finrank_fintype_fun_eq_card] at r2
  have key := finrank_det_le_of_submodule_matrix_lem O _ hA ((LinearMap.ker J).map Ψ) ((O.valuation ϖ)⁻¹ ^ n) (by
    rintro _ ⟨s, hs, rfl⟩ hi δ'
    replace hi : ∀ γ, O.valuation (β ^ a * g.repr (m s) γ) ≤ 1 := fun γ => (O.valuation_le_one_iff _).2 (hi γ)
    have e1 := sum_eq_of_submodule_lem_34 g (a := a) (aeval ξ).toLinearMap h.val_fld_6352 (m s)
    have e2 := sum_eq_of_submodule_lem_34 g (a := a) LinearMap.id h.val_fld_6352 (m s)
    change _ = aeval ξ (ℓ ^ (4 * n) * s.1) at e1
    change _ = ℓ ^ (4 * n) * s.1 at e2
    rw [map_mul, map_pow] at e1
    have mvpoly_poly_eq_lem_1986 : AbelianHeightsNs314 O K (aeval ξ ℓ ^ (4 * n) * aeval ξ s.1) 1 := fun γ hγ => by
      rw [← e1, map_sum]
      exact O.valuation.map_sum_le fun x _ => (mvpoly_poly_eventually_lem_44 (matrix_linear_prop_lem_1428 h (hg x)).1 _ γ hγ).trans ((mul_one _).trans_le (hi x))
    have polynomial_rings_eq_lem_4406 : PolynomialRingsNs1066 O s.1 (e ^ a) := PolynomialRingsNs1066.polynomial_rings_eq_lem_18 (fun γ => by
      rw [← e2, coeff_sum]
      exact O.valuation.map_sum_le fun x _ => (map_mul _ _ _).trans_le ((mul_le_mul' (hi x) ((matrix_linear_prop_lem_1428 h (hg x)).2 γ)).trans_eq
        (one_mul _))) h_step_hyp_59176
    obtain ⟨ε, h_eq_hyp_8616, h_eq_hyp_6226⟩ := coeff_deg_val_le_lem (O := O) (K := K) (aeval ξ s.1)
    have polynomial_rings_eq_lem_3516 : O.valuation ((aeval ξ s.1).coeff ε) ≤ 1 := by
      refine (lt_or_ge (a * j) ε.degree).elim (fun e => h.high _ a polynomial_rings_eq_lem_4406 ε e h_eq_hyp_8616) fun e => ?_
      obtain ⟨γ', c1, c2⟩ := AbelianHeightsNs314.submoduleMvpolyPolyDef (p := aeval ξ ℓ ^ (4 * n)) (α := γ) (by simpa [h_step_hyp_49720] using val_eq_lem_316 p1 (4 * n)) h_eq_hyp_6226 (by omega)
      simpa only [c2, h_step_hyp_49720, one_mul] using mvpoly_poly_eq_lem_1986 γ' (by omega)
    have matrix_linear_eq_lem_9940 : Matrix.vecMul (Ψ s) (Matrix.of fun α γ : MatrixLinearNs1768 ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : MatrixLinearNs70 L ν)).coeff γ.1) δ' =
        (aeval ξ ℓ ^ (4 * n) * aeval ξ s.1).coeff δ'.1 := by rw [← e1, map_sum]; rfl
    rw [matrix_linear_eq_lem_9940]
    refine coeff_val_le_lem_10 fun β' γ' e => ?_
    have d : β'.degree + γ'.degree ≤ 8 * n + b := by rw [← map_add, e]; exact δ'.2
    by_cases c' : γ'.degree ≤ 2 * n + b
    · rw [show (aeval ξ s.1).coeff γ' = 0 from congrFun hs ⟨γ', c'⟩, map_zero, mul_zero]; exact zero_le
    · refine (mul_le_mul' (coeff_deg_val_le_lem_4 p1 t1 (fun α' h' => ?_) _ β' (by omega)) ((h_eq_hyp_6226 γ' (by omega)).trans polynomial_rings_eq_lem_3516)).trans
        ((mul_one _).trans_le (pow_le_pow_right_of_le_one' t1 (by omega)))
      rw [hℓ, map_smul, smul_eq_mul, map_mul, map_inv₀]
      exact mul_le_of_le_one_right' (coeff_val_le_of_det_deg_lem h.ne c h'))
  have matrix_linear_le_lem_238 : Fintype.card (MatrixLinearNs1768 ν (4 * n + b)) ≤ 4 * finrank L ((LinearMap.ker J).map Ψ) := by
    have := card_le_lem_568 hν hb; omega
  refine (mul_le_mul' (pow_le_pow_right' l.le (Nat.mul_le_mul_left _ matrix_linear_le_lem_238)) (pow_le_pow_left' key 16)).trans_eq ?_
  rw [← pow_mul, ← pow_mul, inv_pow, show 4 * n * (4 * finrank L ((LinearMap.ker J).map Ψ)) =
    n * (finrank L ((LinearMap.ker J).map Ψ) * 16) by ring, mul_inv_cancel₀ (pow_ne_zero _ h_step_hyp_17952)]
theorem core_arithmetic_prop_lem_2588 (hν : 1 ≤ ν) (hO : ∀ q : ℚ, (q : L) ∈ O) (h : ArtinGaloisNs88 O Φ K j e ξ β) (hg : ∀ α, IsProdExistsPred Φ (2 * a) b (g α)) (hb : b + 2 ≤ n)
    (hK : (4 * n + 2 * a) * j + 8 * n + b ≤ K) (g' : MatrixLinearNs1768 ν (4 * n + b) → MatrixLinearNs70 L ν)
    (hg' : ∀ α, IsProdExistsPred Φ a b (g' α) ∧ (g' α).IsHomogeneous (4 * n + b)) (z : MatrixLinearNs1768 ν (4 * n + b) → ArtinGaloisStruct14 L ν) :
    (∏ i, valDef_34 O ((ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹.mulVec (z i))) ^ (4 * n) * O.valuation (Matrix.of fun α i => eval (z i) (g' α)).det *
      O.valuation (CoreArithmeticNs2686 g (2 * a) ξ β) ^ 17 * O.valuation β ^ (a * Fintype.card (MatrixLinearNs1768 ν (4 * n + b))) ≤
        ∏ i, valDef_34 O (fun c => eval (z i) (Φ c)) ^ (2 * a) * valDef_34 O (z i) ^ b := by
  obtain ⟨N, hN, h1⟩ := core_arithmetic_prop_lem_2390 O g hν h hg hb hK
  obtain ⟨c, hc⟩ := submodule_card_exists_of_mvpoly_poly_lem O hO fun i => (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹.mulVec (z i)
  obtain ⟨ℓ, val_fld_2394, h_step_hyp_53270, h_step_hyp_12256⟩ : ∃ ℓ : MatrixLinearNs70 L ν, ℓ.IsHomogeneous 1 ∧ AbelianHeightsNs314 O K (aeval ξ ℓ) N ∧
      ∀ i, O.valuation (eval (z i) ℓ) = valDef_34 O ((ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹.mulVec (z i)) := by
    refine ⟨_, sum_mem (t := Finset.univ) fun a _ => Submodule.smul_mem _ (c a : L) (submodule_card_val_exists_lem ((ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ a)), fun γ hγ => ?_,
      fun i => .trans (congrArg _ (by simp [Matrix.mulVec, dotProduct])) (hc i)⟩
    rw [map_sum, map_sum]
    refine O.valuation.map_sum_le fun a _ => le_trans ?_ (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O (c a))))
    simpa only [map_smul, map_sum, aeval_X] using mvpoly_poly_eventually_lem_44 (hN a) (c a : L) γ hγ
  have hP : ∀ α, ℓ ^ (4 * n) * β⁻¹ ^ a • g' α ∈ homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b) := fun α => by
    have := (val_fld_2394.pow (4 * n)).mul ((homogeneousSubmodule _ _ _).smul_mem (β⁻¹ ^ a) (hg' α).2)
    rwa [show 1 * (4 * n) + (4 * n + b) = 8 * n + b by ring] at this
  have h_ne_zero_hyp_1158 : O.valuation β ≠ 0 := (map_ne_zero _).2 h.val_fld_6352
  have key := det_card_le_of_matrix_lem_40 O (Matrix.of fun α γ : MatrixLinearNs1768 ν (8 * n + b) => β⁻¹ ^ (2 * a) * (aeval ξ (g α : MatrixLinearNs70 L ν)).coeff γ.1)
    (fun α γ => (O.valuation_le_one_iff _).1 ((matrix_linear_prop_lem_1428 h (hg α)).1 γ.1 (γ.2.trans (by omega))))
    (Matrix.of fun α γ => β ^ (2 * a) * g.repr ⟨_, hP α⟩ γ) (Matrix.of fun γ i => β⁻¹ ^ (2 * a) * aeval (z i) (g γ : MatrixLinearNs70 L ν))
    (N ^ (4 * n)) (fun i => (O.valuation β)⁻¹ ^ (2 * a) * (valDef_34 O (fun c => eval (z i) (Φ c)) ^ (2 * a) * valDef_34 O (z i) ^ b))
    (fun α δ => by
      refine (congrArg _ (sum_eq_of_submodule_lem_34 g (MvPowerSeries.coeff δ.1 ∘ₗ (aeval ξ).toLinearMap) h.val_fld_6352 ⟨_, hP α⟩)).trans_le ?_
      simpa using (val_eq_lem_316 h_step_hyp_53270 (4 * n)).mul (matrix_linear_prop_lem_1428 h (hg' α).1).1 δ.1 (δ.2.trans (by omega)))
    (fun γ i => by
      obtain ⟨p, q, e⟩ := hg γ
      simp only [Matrix.of_apply, e, map_mul, map_prod, map_pow, map_inv₀, aeval_X]
      refine mul_le_mul_right (mul_le_mul' ((Finset.prod_le_pow_card _ _ _ fun x _ => Finset.le_sup
        (f := fun c => O.valuation (eval (z i) (Φ c))) (Finset.mem_univ (p x))).trans_eq ?_) ((Finset.prod_le_pow_card _ _ _
          fun x _ => Finset.le_sup (f := fun c => O.valuation (z i c)) (Finset.mem_univ (q x))).trans_eq ?_)) _ <;>
        rw [Finset.card_fin] <;> rfl)
  rw [show (Matrix.of fun α γ => β ^ (2 * a) * g.repr ⟨_, hP α⟩ γ) * (Matrix.of fun γ i => β⁻¹ ^ (2 * a) *
      aeval (z i) (g γ : MatrixLinearNs70 L ν)) = Matrix.of fun α i => (eval (z i) ℓ ^ (4 * n) * β⁻¹ ^ a) *
        (Matrix.of fun α i => eval (z i) (g' α)) α i from Matrix.ext fun α i =>
      (sum_eq_of_submodule_lem_34 g (aeval (z i)).toLinearMap h.val_fld_6352 ⟨_, hP α⟩).trans (by simp [mul_assoc, mul_left_comm]), Matrix.det_mul_row] at key
  simp only [map_mul, map_prod, map_pow, map_inv₀, h_step_hyp_12256, Finset.prod_mul_distrib (f := fun _ => _ ^ _), Finset.prod_const,
    Finset.card_univ, Finset.prod_pow, ← pow_mul] at key ⊢
  change _ * O.valuation (CoreArithmeticNs2686 g (2 * a) ξ β) ≤ _ at key
  generalize O.valuation (CoreArithmeticNs2686 g (2 * a) ξ β) = D at key h1 ⊢
  generalize Fintype.card (MatrixLinearNs1768 ν (4 * n + b)) = r at key h1 ⊢
  have := mul_le_mul_left key (D ^ 16 * O.valuation β ^ (2 * a * r))
  refine le_trans (le_of_eq ?_) (this.trans (le_trans (le_of_eq ?_) (mul_le_of_le_one_left' h1)))
  · rw [mul_assoc 2, two_mul, pow_add, inv_pow]; field_simp
  · rw [inv_pow]; field_simp
end

end
end PolynomialRingsNs2312.ContainsSpecialLinear
