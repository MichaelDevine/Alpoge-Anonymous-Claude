module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace PolynomialRingsNs1580

lemma polynomial_rings_subset_lem_56 {lam : ℚ} {κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    MatrixLinearNs2836 lam κ c ⊆ MatrixLinearNs2836 lam κ₁ c₁ := by
  rintro z ⟨h1, h2, h3⟩
  have core_arithmetic_eq_lem_15176 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg core_arithmetic_eq_lem_15176.le _)), by linarith⟩

lemma polynomial_rings_subset_lem_68 {lam : ℚ} {a κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    IsMatrixLinearExistsPred266 lam a κ c ⊆ IsMatrixLinearExistsPred266 lam a κ₁ c₁ := by
  rintro z ⟨h1, h2⟩
  have core_arithmetic_eq_lem_15176 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg core_arithmetic_eq_lem_15176.le _)), by linarith⟩

lemma abelian_heights_eq_lem_28 {lam h_step_hyp_60558 : ℚ} {κ c : ℝ} (hl : h_step_hyp_60558 ≤ lam) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    MatrixLinearNs2836 h_step_hyp_60558 κ c ⊆ MatrixLinearNs2836 lam κ c := by
  rintro z ⟨h1, h2, h3⟩
  have core_arithmetic_eq_lem_15176 : 1 ≤ (z.2 : ℝ) := by linarith
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ), h3⟩
  exact Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_15176 (by exact_mod_cast hl)

lemma polynomial_rings_subset_lem_44 {lam h_step_hyp_60558 : ℚ} {S : Set (ℚ × ℚ)} (hl : h_step_hyp_60558 ≤ lam) (h : CoreArithmeticNs2236 (MatrixLinearNs2836 lam) (· ⊆ S)) :
    CoreArithmeticNs2236 (MatrixLinearNs2836 h_step_hyp_60558) (· ⊆ S) := by
  obtain ⟨κ, c, hκ, hc, hS⟩ := h
  refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
  exact (abelian_heights_eq_lem_28 hl hκ.le (le_max_right _ _)).trans
    ((polynomial_rings_subset_lem_56 le_rfl (le_max_left _ _) hc.le).trans hS)

lemma polynomial_rings_le_lem_1656 {d : ℝ} (hd : 0 < d) (X : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : ℝ, c ≤ v → X ≤ v ^ d := by
  refine ⟨max 1 (max X 0 ^ d⁻¹), le_max_left _ _, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have h0 : 0 ≤ max X 0 ^ d⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc X ≤ max X 0 := le_max_left _ _
    _ = (max X 0 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow (le_max_right _ _) hd.ne').symm
    _ ≤ v ^ d := Real.rpow_le_rpow h0 ((le_max_right _ _).trans core_arithmetic_eq_lem_15176) hd.le

lemma polynomial_rings_subset_lem_60 {lam h_step_hyp_60558 : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)} (hl : h_step_hyp_60558 < lam) (ha : 0 < a)
    (h : CoreArithmeticNs2236 (MatrixLinearNs2836 lam) (· ⊆ S)) : CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 h_step_hyp_60558 a) (· ⊆ S) := by
  obtain ⟨inf_place_fld_8, c₀, h_le_hyp_8596, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_le_lem_1656 (d := (lam : ℝ) - h_step_hyp_60558) (by
    have : (h_step_hyp_60558 : ℝ) < lam := by exact_mod_cast hl
    linarith) (3 * a / (2 * inf_place_fld_8))
  refine ⟨a / 2, max c₀ c₁, by positivity, lt_max_of_lt_left hc₀, ?_⟩
  refine Set.Subset.trans ?_ hS
  rintro z ⟨h1, h2⟩
  have h_step_hyp_42924 := le_max_left c₀ c₁
  have h_lt_hyp_970 := le_max_right c₀ c₁
  have h_lt_hyp_1372 : 0 < (z.2 : ℝ) := by linarith
  have hp : 0 < (z.2 : ℝ) ^ (h_step_hyp_60558 : ℝ) := Real.rpow_pos_of_pos h_lt_hyp_1372 _
  have hsplit :
      (z.2 : ℝ) ^ (lam : ℝ) = (z.2 : ℝ) ^ (h_step_hyp_60558 : ℝ) * (z.2 : ℝ) ^ ((lam : ℝ) - h_step_hyp_60558) := by
    rw [← Real.rpow_add h_lt_hyp_1372]
    congr 1
    ring
  have hX := core_arithmetic_eq_lem_15176 (z.2 : ℝ) (by linarith)
  have hX' : 3 * a / 2 ≤ inf_place_fld_8 * (z.2 : ℝ) ^ ((lam : ℝ) - h_step_hyp_60558) := by
    have e : 3 * a / 2 = inf_place_fld_8 * (3 * a / (2 * inf_place_fld_8)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hX h_le_hyp_8596.le
  obtain ⟨h_step_hyp_34306, h2b⟩ := abs_le.mp h1
  refine ⟨?_, ?_, by linarith⟩
  · have : (0 : ℝ) < z.1 := by nlinarith
    exact_mod_cast this
  · rw [hsplit]
    nlinarith

abbrev polynomialRingsDef_1052 : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma deg_le_lem_74 (z : ℚ × ℚ) : CombinatoricsGraphNs350 polynomialRingsDef_1052 z = (z.2, z.1) := by
  simp [CombinatoricsGraphNs350, ev, polynomialRingsDef_1052, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma polynomial_rings_prop_of_deg_lem {f : BinaryPolynomial} {lam : ℚ} {S : Set (ℚ × ℚ)} (val_fld_4140 : 0 < lam)
    (hS : CoreArithmeticNs2236 (MatrixLinearNs2836 lam) (· ⊆ S)) (hd : f.degreeOf 1 ≤ 1) : IsPrimeZmodLtPred8 f S := by
  obtain ⟨κ, c₀, hκ, hc₀, hsub⟩ := hS
  refine ⟨polynomialRingsDef_1052, 0, ?_, ?_, ?_⟩
  · rw [deg_le_lem_74]
    rfl
  · have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    simpa [polynomialRingsDef_1052, h] using hd
  · intro c hc
    obtain ⟨c₁, hc₁, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_le_lem_1656 (d := (lam : ℝ)) (by exact_mod_cast val_fld_4140) (c / κ)
    refine ⟨(⌈max c₀ c₁⌉₊ : ℚ), fun t ht => hsub ?_⟩
    rw [deg_le_lem_74]
    have ht' : max c₀ c₁ < (t : ℝ) := by
      have h1 : max c₀ c₁ ≤ (⌈max c₀ c₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈max c₀ c₁⌉₊ : ℚ) : ℝ) < (t : ℝ) := by exact_mod_cast ht
      push_cast at h2
      linarith
    have hX := core_arithmetic_eq_lem_15176 (t : ℝ) (by linarith [le_max_right c₀ c₁])
    refine ⟨hc, ?_, by linarith [le_max_left c₀ c₁]⟩
    rw [div_le_iff₀ hκ] at hX
    linarith

lemma abs_exists_lem_376 (hL : IsAbsLePred84) {f : BinaryPolynomial} (R : Finset ℝ) (T : ℝ → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, IsAbsEqZeroPred28 f (T a)) : IsAbsEqZeroPred28 f {z | ∃ a ∈ R, z ∈ T a} := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine (hL f).1 _ _ ?_ ((hL f).2.2 0).1
    rintro z ⟨a, ha, -⟩
    simp at ha
  | insert a R ha ih =>
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    rintro z ⟨b, hb, hz⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl hz
    · exact Or.inr ⟨b, hb, hz⟩

lemma polynomial_rings_le_lem_1284 (hL : IsAbsLePred84) {f : BinaryPolynomial} {lam : ℚ} (R : Finset ℝ)
    (h : ∀ a ∈ R, CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (IsAbsEqZeroPred28 f)) : ∃ inf_place_fld_8 c₀ : ℝ, 0 < inf_place_fld_8 ∧ 1 ≤ c₀ ∧
      ∀ κ c : ℝ, κ ≤ inf_place_fld_8 → c₀ ≤ c → ∀ a ∈ R, IsAbsEqZeroPred28 f (IsMatrixLinearExistsPred266 lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ a ha => by simp at ha⟩
  | insert a R ha ih =>
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min κ₁ κ₂, max c₁ c₂, lt_min hκ₁ hκ₂, le_max_of_le_right hc₂, fun κ c hκ hc b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hL f).1 _ _ (polynomial_rings_subset_lem_68 (hκ.trans (min_le_left _ _))
        ((le_max_left _ _).trans hc) hc₁.le) h₁
    · exact h₂ κ c (hκ.trans (min_le_right _ _)) ((le_max_right _ _).trans hc) b hb

lemma polynomial_rings_prop_lem_662 {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hd : IsIdealLinIndepPrimeExistsPred f S') :
    IsIdealLinIndepPrimeExistsPred f S := by
  obtain ⟨c, hc, hd⟩ := hd
  exact ⟨c, hc, fun z hz => hd z (h hz)⟩

lemma polynomial_rings_prop_of_deg_tot_deg_lem_4 (hM : CombinatoricsGraphNs420) {f : BinaryPolynomial} {lam : ℚ} {κ c : ℝ} {D : Set (ℚ × ℚ)}
    (h3 : 3 ≤ f.totalDegree) (h1 : 2 ≤ f.degreeOf 1) (h_step_hyp_59770 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (hc : 1 ≤ c) (hD : D ⊆ MatrixLinearNs2836 lam κ c) (hdom : IsIdealLinIndepPrimeExistsPred f D) : IsAbsEqZeroPred28 f D := by
  refine hM f D hdom (fun z hz => ⟨(hD hz).1, ?_⟩) h3 h1 ?_
  · have := (hD hz).2.2
    have : (0 : ℝ) < z.2 := by linarith
    exact_mod_cast this
  · rcases h_step_hyp_59770 with hl | h0
    · refine Or.inr ⟨(⌈max κ 0⌉₊ : ℚ), fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hD hz
      have core_arithmetic_eq_lem_15176 : 1 ≤ (z.2 : ℝ) := by linarith
      have deriv_coeff_nat_deg_le_lem_6 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_15176 (show (lam : ℝ) ≤ 1 by exact_mod_cast hl)
      have hκ : max κ 0 ≤ (⌈max κ 0⌉₊ : ℝ) := Nat.le_ceil _
      have key : (z.1 : ℝ) ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := by
        calc (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) := h2
          _ ≤ max κ 0 * (z.2 : ℝ) ^ (lam : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ max κ 0 * z.2 := mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (le_max_right _ _)
          _ ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := mul_le_mul_of_nonneg_right hκ (by linarith)
      exact_mod_cast key
    · exact Or.inl h0

def InjMvpolyPolyStruct (f : BinaryPolynomial) (lam μ : ℚ) : Finset ℝ :=
  ((core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ)).roots.toFinset.filter (fun a => 0 < a)

lemma polynomial_rings_mem_lem_388 {f : BinaryPolynomial} {lam μ : ℚ} {a : ℝ} (ha : 0 < a) (hm : 0 < sumDef_10 f lam μ a) :
    a ∈ InjMvpolyPolyStruct f lam μ := by
  rw [sumDef_10, Polynomial.rootMultiplicity_pos'] at hm
  simp only [InjMvpolyPolyStruct, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨Polynomial.mem_roots'.mpr hm, ha⟩

lemma polynomial_rings_le_lem_1724 {f : BinaryPolynomial} {lam μ : ℚ} {a : ℝ} (ha : a ∈ InjMvpolyPolyStruct f lam μ) :
    0 < a ∧ 1 ≤ sumDef_10 f lam μ a := by
  simp only [InjMvpolyPolyStruct, Finset.mem_filter, Multiset.mem_toFinset] at ha
  refine ⟨ha.2, ?_⟩
  rw [sumDef_10, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos']
  exact Polynomial.mem_roots'.mp ha.1

lemma nat_deg_le_lem_292 (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) :
    sumDef_10 f lam μ a ≤ (core_arithmetic_eq_lem_258 f lam μ).natDegree := by
  classical
  rw [sumDef_10, ← Polynomial.count_roots, ← Polynomial.natDegree_map (algebraMap ℚ ℝ)]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)

lemma polynomial_rings_prop_lem_1612 (hL : IsAbsLePred84) (hN : IsNatDegAbsExistsPred2) (hM : CombinatoricsGraphNs420) (hT : IsDegNatDegTotDegLePred)
    {f : BinaryPolynomial} {lam μ : ℚ} (htop : CoreArithmeticNs54 f lam μ) (val_fld_4140 : 0 < lam)
    (h_step_hyp_45732 : ∀ (g : BinaryPolynomial) (l ν : ℚ), CoreArithmeticNs54 g l ν → 0 < l →
      (core_arithmetic_eq_lem_258 g l ν).natTrailingDegree < (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree → IsDegTotDegLePred2 g l)
    (h_step_hyp_4248 : ∀ (g : BinaryPolynomial) (n : ℕ) (ν : ℚ), CoreArithmeticNs54 g n ν → 1 ≤ n →
      (core_arithmetic_eq_lem_258 g n ν).natTrailingDegree = (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        IsDegTotDegLePred2 g n)
    {S : Set (ℚ × ℚ)} (hS : CoreArithmeticNs2236 (MatrixLinearNs2836 lam) (· ⊆ S))
    (hsub : (3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ ArtinGaloisNs1314 S)
    (h3 : 3 ≤ f.totalDegree) (core_arithmetic_eq_lem_3242 : 2 ≤ f.degreeOf 1) (h_step_hyp_59770 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) :
    CoreArithmeticNs2236 (MatrixLinearNs2836 lam) (IsAbsEqZeroPred28 f) ∨ WittSubspaceNs904 f S := by
  by_cases mvpoly_poly_submodule_exists_lem_6 : WittSubspaceNs904 f S
  · exact Or.inr mvpoly_poly_submodule_exists_lem_6
  left
  rcases hN f lam μ htop val_fld_4140 with
    ⟨A, κ, c, hκ, hc, hdom⟩ | ⟨h_step_hyp_60558, μ', h_ne_zero_hyp_656, hl'l, h_mem_hyp_2526, h_finrank_le_hyp_42, h_step_hyp_2966, κ, hκ, hκ'⟩
  · refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
    have hD : IsAbsEqZeroPred28 f (MatrixLinearNs2836 lam κ (max c 1) ∩ {z | A < z.1}) :=
      polynomial_rings_prop_of_deg_tot_deg_lem_4 hM h3 core_arithmetic_eq_lem_3242 h_step_hyp_59770 (le_max_right _ _) Set.inter_subset_left
        (polynomial_rings_prop_lem_662
          (Set.inter_subset_inter_left _ (polynomial_rings_subset_lem_56 le_rfl (le_max_left _ _) hc.le)) hdom)
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hD ((hL f).2.2 A).1)
    intro z hz
    by_cases hA : A < z.1
    · exact Or.inl ⟨hz, hA⟩
    · right
      change |z.1| ≤ A
      rw [abs_of_pos hz.1]
      exact le_of_not_gt hA
  ·
    have h_deg_le_hyp_4 : h_step_hyp_60558 ≤ 1 ∨ 2 ≤ f.degreeOf 0 := h_step_hyp_59770.imp_left fun h => hl'l.le.trans h
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h_step_hyp_39474⟩ : CoreArithmeticNs2236 (MatrixLinearNs2836 h_step_hyp_60558) (IsAbsEqZeroPred28 f) := by
      have h_step_hyp_7400 : (3 ≤ f.totalDegree ∧ h_step_hyp_60558 ≤ 1) ∨ ArtinGaloisNs1314 S :=
        hsub.imp_left fun h => ⟨h.1, hl'l.le.trans h.2⟩
      rcases h_step_hyp_45732 f h_step_hyp_60558 μ' h_mem_hyp_2526 h_ne_zero_hyp_656 h_step_hyp_2966 S (polynomial_rings_subset_lem_44 hl'l.le hS) h_step_hyp_7400 with h | h | h
      · exact h
      · exact absurd h mvpoly_poly_submodule_exists_lem_6
      · exfalso
        rcases h_step_hyp_59770 with h' | h'
        · exact h.1 ⟨h3, hl'l.le.trans h'⟩
        · omega
    have hR : ∀ a ∈ InjMvpolyPolyStruct f h_step_hyp_60558 μ', CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 h_step_hyp_60558 a) (IsAbsEqZeroPred28 f) := by
      intro a ha
      obtain ⟨ha0, hk⟩ := polynomial_rings_le_lem_1724 ha
      have core_arithmetic_eq_lem_17526 : sumDef_10 f h_step_hyp_60558 μ' a ≤ (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree :=
        h_finrank_le_hyp_42 ▸ nat_deg_le_lem_292 f h_step_hyp_60558 μ' a
      refine (hT f h_step_hyp_60558 μ' a S h_mem_hyp_2526 h_ne_zero_hyp_656 ha0 hk (polynomial_rings_subset_lem_60 hl'l ha0 hS) h3 core_arithmetic_eq_lem_3242 h_deg_le_hyp_4
        fun g n ν core_arithmetic_eq_lem_3266 hn matrix_linear_mem_lem_1702 matrix_eq_of_mvpoly_poly_lem_14 => ?_).resolve_right mvpoly_poly_submodule_exists_lem_6
      rcases lt_or_eq_of_le core_arithmetic_eq_lem_17526 with hlt | heq
      · exact h_step_hyp_45732 g n ν core_arithmetic_eq_lem_3266 (by exact_mod_cast hn) (matrix_linear_mem_lem_1702 ▸ hlt)
      · rcases matrix_eq_of_mvpoly_poly_lem_14 with hn' | hlt'
        · exact h_step_hyp_4248 g n ν core_arithmetic_eq_lem_3266 hn (matrix_linear_mem_lem_1702.trans heq) (hn' ▸ hl'l)
        · exfalso
          rw [h_finrank_le_hyp_42] at hlt'
          omega
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h_step_hyp_53866⟩ := polynomial_rings_le_lem_1284 hL (InjMvpolyPolyStruct f h_step_hyp_60558 μ') hR
    obtain ⟨c, hc, hdom⟩ := hκ' (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
    set κ' := min κ₁ κ₂ with h_step_hyp_40976
    set c' := max (max c c₁) c₂ with h_step_hyp_8686
    have h_step_hyp_39990 : c ≤ c' := (le_max_left _ _).trans (le_max_left _ _)
    have h_le_hyp_2684 : c₁ ≤ c' := (le_max_right _ _).trans (le_max_left _ _)
    have h_le_hyp_226 : c₂ ≤ c' := le_max_right _ _
    have h_step_hyp_16896 : 1 ≤ c' := hc₂.trans h_le_hyp_226
    refine ⟨κ, c', hκ, by linarith, ?_⟩
    have hDs :
        IsAbsEqZeroPred28 f ((MatrixLinearNs2836 lam κ c \ (MatrixLinearNs2836 h_step_hyp_60558 κ' c ∪ IsMatrixLinearExistsPred354 f h_step_hyp_60558 μ' κ' c)) ∩ MatrixLinearNs2836 lam κ c') :=
      polynomial_rings_prop_of_deg_tot_deg_lem_4 hM h3 core_arithmetic_eq_lem_3242 h_step_hyp_59770 h_step_hyp_16896 Set.inter_subset_right
        (polynomial_rings_prop_lem_662 Set.inter_subset_left hdom)
    have hTs : IsAbsEqZeroPred28 f {z | ∃ a ∈ InjMvpolyPolyStruct f h_step_hyp_60558 μ', z ∈ IsMatrixLinearExistsPred266 h_step_hyp_60558 a κ' c'} :=
      abs_exists_lem_376 hL _ _ fun a ha => h_step_hyp_53866 κ' c' (min_le_right _ _) h_le_hyp_226 a ha
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hDs ((hL f).2.1 _ _ h_step_hyp_39474 hTs))
    intro z hz
    by_cases hH : z ∈ MatrixLinearNs2836 h_step_hyp_60558 κ' c
    · right; left
      obtain ⟨h1, h2, -⟩ := hH
      have core_arithmetic_eq_lem_15176 : 0 < (z.2 : ℝ) := by linarith [hz.2.2]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg core_arithmetic_eq_lem_15176.le _)), by linarith [hz.2.2]⟩
    by_cases h_step_hyp_17190 : z ∈ IsMatrixLinearExistsPred354 f h_step_hyp_60558 μ' κ' c
    · right; right
      obtain ⟨a, ha, hm, ht⟩ := h_step_hyp_17190
      exact ⟨a, polynomial_rings_mem_lem_388 ha hm, ht.1, hz.2.2⟩
    · left
      exact ⟨⟨polynomial_rings_subset_lem_56 le_rfl h_step_hyp_39990 hc.le hz, fun h => h.elim hH h_step_hyp_17190⟩, hz⟩

lemma matrix_linear_eq_lem_192 (hL : IsAbsLePred84) (hN : IsNatDegAbsExistsPred2) (hM : CombinatoricsGraphNs420) (hD : IsDegTotDegLePred) (hT : IsDegNatDegTotDegLePred)
    {f : BinaryPolynomial} {lam μ : ℚ} (htop : CoreArithmeticNs54 f lam μ) (val_fld_4140 : 0 < lam)
    (h_step_hyp_45732 : ∀ (g : BinaryPolynomial) (l ν : ℚ), CoreArithmeticNs54 g l ν → 0 < l →
      (core_arithmetic_eq_lem_258 g l ν).natTrailingDegree < (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree → IsDegTotDegLePred2 g l)
    (h_step_hyp_4248 : ∀ (g : BinaryPolynomial) (n : ℕ) (ν : ℚ), CoreArithmeticNs54 g n ν → 1 ≤ n →
      (core_arithmetic_eq_lem_258 g n ν).natTrailingDegree = (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        IsDegTotDegLePred2 g n) :
    IsDegTotDegLePred2 f lam := by
  intro S hS hsub
  by_cases core_arithmetic_eq_lem_3242 : f.degreeOf 1 ≤ 1
  · exact Or.inr (Or.inl (Or.inl (polynomial_rings_prop_of_deg_lem val_fld_4140 hS core_arithmetic_eq_lem_3242)))
  have h_le_hyp_13298 : 2 ≤ f.degreeOf 1 := by omega
  by_cases hA : 3 ≤ f.totalDegree ∧ lam ≤ 1
  · rcases polynomial_rings_prop_lem_1612 hL hN hM hT htop val_fld_4140 h_step_hyp_45732 h_step_hyp_4248 hS hsub hA.1 h_le_hyp_13298 (Or.inl hA.2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hW : ArtinGaloisNs1314 S := hsub.resolve_left hA
  by_cases h0 : f.degreeOf 0 ≤ 1
  · exact Or.inr (Or.inr ⟨hA, h0⟩)
  by_cases h2 : f.totalDegree ≤ 2
  · rcases hD f S h2 hW with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  rcases polynomial_rings_prop_lem_1612 hL hN hM hT htop val_fld_4140 h_step_hyp_45732 h_step_hyp_4248 hS hsub (by omega) h_le_hyp_13298 (Or.inr (by omega)) with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma log_exists_lem_48 {f : BinaryPolynomial} (hf : f ≠ 0) (lam : ℚ) : ∃ μ, CoreArithmeticNs54 f lam μ := by
  have coeff_ne_zero_of_val_lem : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (wt lam) coeff_ne_zero_of_val_lem
  exact ⟨wt lam m, hmax, m, hm, rfl⟩

lemma card_le_lem_1152 (hL : IsAbsLePred84) (hN : IsNatDegAbsExistsPred2) (hM : CombinatoricsGraphNs420) (hD : IsDegTotDegLePred)
    (hT : IsDegNatDegTotDegLePred)
    (t : ℕ) : ∀ (n : ℕ) (f : BinaryPolynomial) (lam μ : ℚ), CoreArithmeticNs54 f lam μ → 0 < lam →
      (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree = t → ⌈lam⌉₊ = n → IsDegTotDegLePred2 f lam := by
  induction t using Nat.strong_induction_on with
  | _ t h_eq_hyp_3366 =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro f lam μ htop val_fld_4140 ht hn
  refine matrix_linear_eq_lem_192 hL hN hM hD hT htop val_fld_4140 ?_ ?_
  · intro g l ν core_arithmetic_eq_lem_3266 hl hlt
    exact h_eq_hyp_3366 _ (ht ▸ hlt) _ g l ν core_arithmetic_eq_lem_3266 hl rfl rfl
  · intro g k ν core_arithmetic_eq_lem_3266 hk heq hlt
    refine ihn k ?_ g k ν core_arithmetic_eq_lem_3266 (by exact_mod_cast hk) (heq.trans ht) (Nat.ceil_natCast k)
    rw [← hn]
    exact Nat.lt_ceil.mpr hlt

end PolynomialRingsNs1580

open PolynomialRingsNs1580 in
theorem polynomial_rings_eq_lem_688 : IsPolynomialRingsEqPred124 := by
  intro hL hN hM hD hT f lam hf val_fld_4140
  obtain ⟨μ, htop⟩ := log_exists_lem_48 hf lam
  exact card_le_lem_1152 hL hN hM hD hT _ _ f lam μ htop val_fld_4140 rfl rfl
end Arithmetic2.Deduction.BinaryValues
