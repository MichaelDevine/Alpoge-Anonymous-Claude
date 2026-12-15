module
public import Proofs.ArtinGalois.LocArtinGaloisNs950

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial Arithmetic2.WittSubspaceWeightNs10.Core

namespace AbelianHeightsNs266

theorem card_coeff_norm_le_lem_2 {L α : Type} [CommRing L] (τ : L →+* ℂ) (r : α → L) (s : Finset α) :
    ∀ k, ‖τ ((∏ a ∈ s, (X - C (r a))).coeff k)‖ ≤ ∏ a ∈ s, (1 + ‖τ (r a)‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; rw [Finset.prod_empty, Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert b s hb ih =>
    intro k
    rw [Finset.prod_insert hb, Finset.prod_insert hb, mul_comm (X - C (r b))]
    have hP : 0 ≤ ∏ a ∈ s, (1 + ‖τ (r a)‖) := Finset.prod_nonneg fun a _ => by positivity
    have hr := norm_nonneg (τ (r b))
    rcases k with _ | k
    · rw [mul_coeff_zero, map_mul, norm_mul]
      have : ‖τ ((X - C (r b)).coeff 0)‖ = ‖τ (r b)‖ := by simp
      rw [this]
      nlinarith [ih 0, norm_nonneg (τ ((∏ a ∈ s, (X - C (r a))).coeff 0))]
    · rw [coeff_mul_X_sub_C, map_sub, map_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih k, ih (k + 1), norm_nonneg (τ ((∏ a ∈ s, (X - C (r a))).coeff (k + 1)))]

theorem abelian_heights_eq_lem_2698 {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) (x : L) :
    τ (aeval x p) = aeval (τ x) p := by
  rw [aeval_def, aeval_def, hom_eval₂]; congr 1; exact Subsingleton.elim _ _

theorem abelian_heights_eq_lem_980 (p : ℚ[X]) (z : ℂ) : aeval (starRingEnd ℂ z) p = starRingEnd ℂ (aeval z p) := by
  rw [aeval_def, aeval_def, hom_eval₂]; congr 1; exact Subsingleton.elim _ _

theorem abelian_heights_eq_lem_3214 {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) {x y : L}
    (h : τ y = τ x ∨ τ y = starRingEnd ℂ (τ x)) :
    τ (aeval y p) = τ (aeval x p) ∨ τ (aeval y p) = starRingEnd ℂ (τ (aeval x p)) := by
  rw [abelian_heights_eq_lem_2698, abelian_heights_eq_lem_2698]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, abelian_heights_eq_lem_980])

theorem norm_eq_lem_350 {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) (D : ℚ)
    {x y : L} (h : τ y = τ x ∨ τ y = starRingEnd ℂ (τ x)) :
    ‖τ (aeval y p / (D : L))‖ = ‖τ (aeval x p / (D : L))‖ := by
  rw [map_div₀, map_div₀, norm_div, norm_div]
  rcases abelian_heights_eq_lem_3214 τ p h with h' | h'
  · rw [h']
  · rw [h', Complex.norm_conj]

theorem GaloisGaloisStruct {L ι : Type} [Field L] [NumberField L] [Fintype ι] (p : ℚ[X]) (r : ι → L)
    (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (r i) = r j := by
  have h0 : aeval (r i) p = 0 := by
    rw [aeval_def, ← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hz : (p.map (algebraMap ℚ L)).eval (γ (r i)) = 0 := by
    have := Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) (r i) p
    rw [h0, map_zero] at this
    rw [eval_map, ← aeval_def]; simpa using this
  rw [hp, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj⟩

theorem abelian_heights_exists_of_prod_lem {L ι : Type} [Field L] [NumberField L] [Fintype ι] (τ : L →+* ℂ) (p : ℚ[X])
    (r : ι → L) (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (i : ι) :
    ∃ j, τ (r j) = starRingEnd ℂ (τ (r i)) := by
  have h0 : aeval (r i) p = 0 := by
    rw [aeval_def, ← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hq : p.map (algebraMap ℚ ℂ) = ∏ j, (X - C (τ (r j))) := by
    have : algebraMap ℚ ℂ = τ.comp (algebraMap ℚ L) := Subsingleton.elim _ _
    rw [this, ← Polynomial.map_map, hp, Polynomial.map_prod]; simp
  have hz : (p.map (algebraMap ℚ ℂ)).eval (starRingEnd ℂ (τ (r i))) = 0 := by
    rw [eval_map, ← aeval_def, abelian_heights_eq_lem_980, ← abelian_heights_eq_lem_2698, h0, map_zero, map_zero]
  rw [hq, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj.symm⟩

def absDef_200 (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, |z.im|)

def IsAbelianHeightsLtPred8 (z : ℂ) : ℂ := if 0 < z.im then Complex.I else if z.im < 0 then -Complex.I else 0

def IsCardLtPred {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) : ℂ :=
  ((Finset.univ.filter fun j => absDef_200 (f j) < absDef_200 z).card : ℂ) + IsAbelianHeightsLtPred8 z

theorem abelian_heights_eq_lem_1636 (z : ℂ) : absDef_200 (starRingEnd ℂ z) = absDef_200 z := by
  simp [absDef_200, abs_neg]

theorem abs_eq_zero_lem_158 (z : ℂ) : IsAbelianHeightsLtPred8 (starRingEnd ℂ z) = starRingEnd ℂ (IsAbelianHeightsLtPred8 z) := by
  unfold IsAbelianHeightsLtPred8
  rw [Complex.conj_im]
  split_ifs <;> first | (exfalso; linarith) | simp

theorem abelian_heights_eq_zero_lem_176 (z : ℂ) : (IsAbelianHeightsLtPred8 z).re = 0 := by
  unfold IsAbelianHeightsLtPred8; split_ifs <;> simp

theorem norm_le_lem_1018 (z : ℂ) : (IsAbelianHeightsLtPred8 z).im = if 0 < z.im then 1 else if z.im < 0 then -1 else 0 := by
  unfold IsAbelianHeightsLtPred8; split_ifs <;> simp

theorem norm_le_lem_1194 (z : ℂ) : ‖IsAbelianHeightsLtPred8 z‖ ≤ 1 := by
  unfold IsAbelianHeightsLtPred8; split_ifs <;> simp

theorem abelian_heights_eq_lem_1056 {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) :
    IsCardLtPred f (starRingEnd ℂ z) = starRingEnd ℂ (IsCardLtPred f z) := by
  unfold IsCardLtPred
  rw [abelian_heights_eq_lem_1636, abs_eq_zero_lem_158, map_add, map_natCast]

theorem card_norm_le_lem_38 {ι : Type} [Fintype ι] (f : ι → ℂ) (i : ι) :
    ‖IsCardLtPred f (f i)‖ ≤ Fintype.card ι := by
  classical
  unfold IsCardLtPred
  have hsub : (Finset.univ.filter fun j => absDef_200 (f j) < absDef_200 (f i)) ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl; exact lt_irrefl _ hj
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hc
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc' : ((Finset.univ.filter fun j => absDef_200 (f j) < absDef_200 (f i)).card : ℝ) + 1 ≤ Fintype.card ι := by
    exact_mod_cast (by omega : (Finset.univ.filter fun j => absDef_200 (f j) < absDef_200 (f i)).card + 1 ≤ Fintype.card ι)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_natCast]
  linarith [norm_le_lem_1194 (f i)]

theorem card_lt_lem_52 {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) :
    (IsCardLtPred f z).re = ((Finset.univ.filter fun j => absDef_200 (f j) < absDef_200 z).card : ℝ) := by
  simp [IsCardLtPred, abelian_heights_eq_zero_lem_176]

theorem inj_norm_ne_lem_2 {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) : (IsCardLtPred f z).im = (IsAbelianHeightsLtPred8 z).im := by
  simp [IsCardLtPred]

theorem norm_le_of_inj_lem {ι : Type} [Fintype ι] (f : ι → ℂ) (hf : Function.Injective f) {i j : ι}
    (hij : i ≠ j) : 1 ≤ ‖IsCardLtPred f (f i) - IsCardLtPred f (f j)‖ := by
  have key : ∀ i j, absDef_200 (f i) < absDef_200 (f j) → 1 ≤ ‖IsCardLtPred f (f i) - IsCardLtPred f (f j)‖ := by
    intro i j hlt
    have hsub : (Finset.univ.filter fun l => absDef_200 (f l) < absDef_200 (f i)) ⊂
        (Finset.univ.filter fun l => absDef_200 (f l) < absDef_200 (f j)) := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans hlt
      · simpa using hlt
      · simp
    have hc := Finset.card_lt_card hsub
    have hc' : ((Finset.univ.filter fun l => absDef_200 (f l) < absDef_200 (f i)).card : ℝ) + 1 ≤
        ((Finset.univ.filter fun l => absDef_200 (f l) < absDef_200 (f j)).card : ℝ) := by exact_mod_cast hc
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, card_lt_lem_52, card_lt_lem_52, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  rcases lt_trichotomy (absDef_200 (f i)) (absDef_200 (f j)) with h | h | h
  · exact key i j h
  · have hp : ((f i).re, |(f i).im|) = ((f j).re, |(f j).im|) := toLex.injective h
    simp only [Prod.mk.injEq] at hp
    have core_arithmetic_eq_of_has_deriv_lem : (f i).im ≠ (f j).im := fun core_arithmetic_eq_of_has_deriv_lem => hij (hf (Complex.ext hp.1 core_arithmetic_eq_of_has_deriv_lem))
    have hneg : (f i).im = -(f j).im := by
      rcases abs_eq_abs.mp hp.2 with h' | h'
      · exact absurd h' core_arithmetic_eq_of_has_deriv_lem
      · exact h'
    have coeff_ne_zero_of_val_lem : (f j).im ≠ 0 := fun h0 => core_arithmetic_eq_of_has_deriv_lem (by rw [hneg, h0, neg_zero])
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, inj_norm_ne_lem_2, inj_norm_ne_lem_2, norm_le_lem_1018, norm_le_lem_1018, hneg]
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h0 | h0
    · have : 0 < -(f j).im := by linarith
      simp only [this, ite_true, h0, not_lt.mpr h0.le]; norm_num
    · have : ¬ (0 < -(f j).im) := by linarith
      have : -(f j).im < 0 := by linarith
      simp only [*, ite_true, ite_false, not_lt.mpr h0.le]; norm_num
  · rw [norm_sub_rev]; exact key j i h

def expIntegralDef (w : ℂ) (a b : ℝ) (z : ℂ) : ℂ := if z = w ∨ z = starRingEnd ℂ w then a else b

theorem abelian_heights_eq_lem_2674 (w : ℂ) (a b : ℝ) (z : ℂ) :
    expIntegralDef w a b (starRingEnd ℂ z) = starRingEnd ℂ (expIntegralDef w a b z) := by
  unfold expIntegralDef
  have hiff : (starRingEnd ℂ z = w ∨ starRingEnd ℂ z = starRingEnd ℂ w) ↔ (z = w ∨ z = starRingEnd ℂ w) := by
    constructor <;> rintro (h | h)
    · right; rw [← h, Complex.conj_conj]
    · left; exact (starRingEnd ℂ).injective h
    · right; rw [h]
    · left; rw [h, Complex.conj_conj]
  by_cases hz : z = w ∨ z = starRingEnd ℂ w
  · rw [ite_cond_eq_true _ _ (eq_true (hiff.mpr hz)), ite_cond_eq_true _ _ (eq_true hz),
      Complex.conj_ofReal]
  · rw [ite_cond_eq_false _ _ (eq_false (mt hiff.mp hz)), ite_cond_eq_false _ _ (eq_false hz),
      Complex.conj_ofReal]

theorem log_height_log_abs_eq_lem (z : ℤ) : Height.logHeight₁ (z : ℚ) = artinGaloisDef z := by
  rw [Rat.logHeight₁_eq_log_max, artinGaloisDef]
  congr 1
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have h := log_height_log_abs_eq_lem (M : ℤ)
  rw [Int.cast_natCast] at h
  rw [h, artinGaloisDef]
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  congr 1
  simp [max_eq_right this]

theorem log_height_coeff_le_lem_2 {a : ℚ[X]} {h : ℝ} (ha : AbelianHeightsNs252 a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, h_step_hyp_33772, hz⟩ := ha
  obtain ⟨z, matrix_linear_eq_lem_8390, h_step_hyp_22656⟩ := hz k
  rw [matrix_linear_eq_lem_8390, div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le _ _).trans ?_
  rw [Height.logHeight₁_inv, log_height_log_abs_eq_lem, logHeight₁_natCast hM]
  linarith

theorem log_height_le_of_exp_lem (v B : ℝ) (hB : 0 ≤ B) (core_arithmetic_eq_lem_15176 : Real.exp (-B) ≤ v) (hv' : v ≤ Real.exp B) :
    ∃ β : ℚ, v ≤ β ∧ (β : ℝ) ≤ 2 * v ∧ Height.logHeight₁ β ≤ B + 1 := by
  have abs_sum_le_lem_246 : 0 < v := (Real.exp_pos _).trans_le core_arithmetic_eq_lem_15176
  have he := Real.exp_one_gt_d9
  by_cases h1 : 1 ≤ v
  · have hc1 : (1 : ℝ) ≤ ⌈v⌉₊ := h1.trans (Nat.le_ceil v)
    have norm_le_lem_26 := Nat.ceil_lt_add_one abs_sum_le_lem_246.le
    refine ⟨(⌈v⌉₊ : ℚ), by push_cast; exact Nat.le_ceil v, by push_cast; linarith, ?_⟩
    rw [logHeight₁_natCast (by exact_mod_cast (by linarith : (0 : ℝ) < ⌈v⌉₊)),
      Real.log_le_iff_le_exp (by linarith)]
    have : Real.exp (B + 1) = Real.exp B * Real.exp 1 := Real.exp_add B 1
    have : 1 ≤ Real.exp B := Real.one_le_exp hB
    nlinarith
  · push_neg at h1
    have hx : 1 ≤ 1 / v := by rw [le_div_iff₀ abs_sum_le_lem_246]; linarith
    set m := ⌊1 / v⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
    have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h_step_hyp_34698 : (m : ℝ) ≤ 1 / v := Nat.floor_le (by linarith)
    have h_lt_hyp_442 : 1 / v < m + 1 := Nat.lt_floor_add_one _
    have hvm : v * m ≤ 1 := by rw [le_div_iff₀ abs_sum_le_lem_246] at h_step_hyp_34698; linarith
    have h_le_hyp_1416 : 1 ≤ 2 * v * m := by
      have h_eq_hyp_9214 : v * (1 / v) = 1 := by field_simp
      by_cases h2 : 1 / v ≤ 2
      · nlinarith
      · push_neg at h2; nlinarith
    refine ⟨((m : ℚ))⁻¹, ?_, ?_, ?_⟩
    · push_cast; rw [le_inv_comm₀ abs_sum_le_lem_246 (by linarith), ← one_div]; exact h_step_hyp_34698
    · push_cast; rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    · rw [Height.logHeight₁_inv, logHeight₁_natCast (by omega), Real.log_le_iff_le_exp (by linarith)]
      have h3 : 1 / v ≤ Real.exp B := by
        rw [div_le_iff₀ abs_sum_le_lem_246]
        have := Real.exp_neg B
        calc (1 : ℝ) = Real.exp B * Real.exp (-B) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp B * v := by gcongr
      have : Real.exp B ≤ Real.exp (B + 1) := Real.exp_le_exp.mpr (by linarith)
      linarith

def injProdDef {L ι : Type} [Field L] [NumberField L] [Fintype ι] (p : ℚ[X]) (r : ι → L) (hr : Function.Injective r)
    (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (i₀ : ι) : TensorLiouvilleUltraNs L ι :=
  ⟨r, hr, fun γ i => GaloisGaloisStruct p r hp γ i, i₀⟩

theorem card_deg_lt_of_exp_lem (h_step_hyp_11562 : ExpCardDegStruct) {L ι : Type} [Field L] [NumberField L] [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι)
    (τ : L →+* ℂ) (B N : ℝ) (g : ℂ → ℂ) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hg : ∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (g z))
    (polynomial_rings_eq_lem_148 : ∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)))
    (hb : ∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖g (τ (Φ.ρ i))‖ ≤ 2 * Fintype.card ι)
    (hsep : ∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ AbelianHeightsNs252 b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - g (τ (Φ.ρ i))‖ ≤ Real.exp (-N) :=
  h_step_hyp_11562 L ι Φ τ B N (fun i => g (τ (Φ.ρ i))) hB hN
    (fun i => by obtain ⟨j, hj⟩ := polynomial_rings_eq_lem_148 i; exact ⟨j, hj, by rw [hj, hg]⟩) hb hsep

theorem exp_exists_lem_6 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem exp_le_lem_162 (n : ℕ) : (3 : ℝ) ^ n ≤ Real.exp (2 * n) := by
  have h : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc (3 : ℝ) ^ n ≤ Real.exp 2 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp (2 * n) := by rw [← Real.exp_nat_mul, mul_comm]

theorem norm_le_of_abs_lem_4 (w : ℂ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (z : ℂ) : ‖expIntegralDef w a b z‖ ≤ 1 := by
  unfold expIntegralDef
  split_ifs <;> rwa [Complex.norm_real, Real.norm_eq_abs]

theorem norm_le_lem_792 {L : Type} [CommRing L] (τ : L →+* ℂ) {x y : L} {m : ℝ} (hm : 0 < m)
    (hxy : x * y = 1) (hy : m ≤ ‖τ y‖) : ‖τ x‖ ≤ 1 / m := by
  have h1 : ‖τ x‖ * ‖τ y‖ = 1 := by rw [← norm_mul, ← map_mul, hxy, map_one, norm_one]
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg (τ x)]

theorem norm_sum_le_of_card_lem {A : Type} [Fintype A] (u : A → ℂ) (P : A → Prop) [DecidablePred P] (a₀ : A)
    (hP : P a₀) (η : ℝ) (h_le_hyp_6070 : η ≤ 1) (k : ℕ) (hk : 0 < k) (h1 : ∀ a, P a → ‖u a - 1‖ ≤ η)
    (h0 : ∀ a, ¬ P a → ‖u a‖ ≤ η) (h_step_hyp_47216 : Fintype.card A * (k * 2 ^ k) * η ≤ 1 / 2) :
    1 / 2 ≤ ‖∑ a, u a ^ k‖ := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k * 2 ^ k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  have h_abs_hyp_36 : ∀ a, ‖u a ^ k - (if P a then 1 else 0)‖ ≤ k * 2 ^ k * η := by
    intro a
    by_cases ha : P a
    · rw [ite_cond_eq_true _ _ (eq_true ha)]
      have h_lt_hyp_1032 : 0 ≤ η := (norm_nonneg _).trans (h1 a ha)
      have hu : ‖u a‖ ≤ 2 := by
        have := norm_sub_norm_le (u a) 1
        rw [norm_one] at this
        linarith [h1 a ha]
      rw [← geom_sum_mul, norm_mul]
      have hs : ‖∑ i ∈ Finset.range k, u a ^ i‖ ≤ k * 2 ^ k := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range k, ‖u a ^ i‖ ≤ ∑ _i ∈ Finset.range k, (2 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) hu i).trans
                (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
          _ = k * 2 ^ k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul hs (h1 a ha) (norm_nonneg _) (by positivity)
    · rw [ite_cond_eq_false _ _ (eq_false ha), sub_zero, norm_pow]
      have hu := h0 a ha
      have hu1 : ‖u a‖ ≤ 1 := hu.trans h_le_hyp_6070
      calc ‖u a‖ ^ k ≤ ‖u a‖ := pow_le_of_le_one (norm_nonneg _) hu1 hk.ne'
        _ ≤ η := hu
        _ ≤ k * 2 ^ k * η := le_mul_of_one_le_left ((norm_nonneg _).trans hu) schemes_curves_mem_lem_272
  have hind : ∑ a, (if P a then (1 : ℂ) else 0) = ((Finset.univ.filter P).card : ℂ) := by
    rw [Finset.sum_boole]
  have hcard : (1 : ℝ) ≤ (Finset.univ.filter P).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨a₀, by simp [hP]⟩
  have hdiff : ‖∑ a, u a ^ k - ∑ a, (if P a then (1 : ℂ) else 0)‖ ≤ Fintype.card A * (k * 2 ^ k * η) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h_abs_hyp_36 a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := norm_sub_norm_le (∑ a, (if P a then (1 : ℂ) else 0)) (∑ a, u a ^ k)
  rw [norm_sub_rev] at this
  rw [hind, Complex.norm_natCast] at this
  rw [hind] at hdiff
  rw [mul_assoc] at h_step_hyp_47216
  linarith

theorem abelian_heights_le_lem_808 (δ : ℕ) : (δ : ℝ) + 1 ≤ 3 ^ δ := by
  have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2) δ
  norm_num at this
  linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]

end AbelianHeightsNs266

open AbelianHeightsNs266

theorem AbelianHeightsNs136.abelian_heights_exists_lem_42 {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : AbelianHeightsNs136 R η ζ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    ∃ w, T.polynomialRingsDef_766 j a = T.tensor_liouville_eq_lem a * w ∧ (w = 1 ∨ w = T.vp ∨ w = T.artin_galois_le_lem_2710 a ∨ (∃ l, w = T.y l a) ∨
      ∃ i, w = T.mvpolyPolyDef_720 i (T.s i a) ∨ w = T.ia i a ∨ w = T.ib i a) := by
  rcases j with j | j | ⟨m, i⟩
  · fin_cases j
    · exact ⟨1, by simp [AbelianHeightsNs136.polynomialRingsDef_766], Or.inl rfl⟩
    · exact ⟨T.vp, by simp [AbelianHeightsNs136.polynomialRingsDef_766], Or.inr (Or.inl rfl)⟩
    · exact ⟨T.artin_galois_le_lem_2710 a, by simp [AbelianHeightsNs136.polynomialRingsDef_766], Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨T.y j a, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))⟩
  · fin_cases m
    · exact ⟨T.mvpolyPolyDef_720 i (T.s i a), by simp [AbelianHeightsNs136.polynomialRingsDef_766], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))⟩
    · exact ⟨T.ia i a, by simp [AbelianHeightsNs136.polynomialRingsDef_766], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)))⟩
    · exact ⟨T.ib i a, by simp [AbelianHeightsNs136.polynomialRingsDef_766], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩)))⟩

theorem AbelianHeightsNs136.abelian_heights_prop_of_card_norm_lem {L η ζ A : Type} {E : ζ → Type} [CommRing L] [Fintype η] [Fintype ζ] [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : AbelianHeightsNs136 L η ζ A E) (τ : L →+* ℂ) (δ c : ℕ) (G : ℝ)
    (hG : 1 ≤ G) (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ)
    (hc : Fintype.card η + Fintype.card ζ ≤ c) (h_step_hyp_19990 : ∀ j a, ‖τ (T.polynomialRingsDef_766 j a)‖ ≤ G)
    (h_step_hyp_7972 : ∀ i σ, ‖τ (T.mvpolyPolyDef_720 i σ)‖ ≤ G) (hep : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G)
    (h_norm_hyp_174 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G) (h_eq_hyp_8556 : ‖τ T.matrixDef_726‖ ≤ G) :
    ∀ t ∈ T.forms, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * G) ^ ((3 * c + 5) * (δ + 1)) := by
  classical
  set Q := 2 * ((δ : ℝ) + 1) * G with hQ
  have prop_fld_1244 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h_le_hyp_2732 : G ≤ Q := by nlinarith
  have h_step_hyp_9322 : 1 ≤ Q := hG.trans h_le_hyp_2732
  have h_le_hyp_5894 : 2 * G ≤ Q := by nlinarith
  have h_step_hyp_19510 : (δ : ℝ) ≤ Q := by nlinarith
  set M := (3 * c + 5) * (δ + 1) with hM
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n, n ≤ M → Q ^ n ≤ Q ^ M := fun n hn => pow_le_pow_right₀ h_step_hyp_9322 hn
  have h_le_hyp_9014 : δ + 2 ≤ M := by nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ {α : Type} (s : Finset α) (r : α → L), (∀ a ∈ s, ‖τ (r a)‖ ≤ G) → s.card ≤ δ →
      ∀ k, ‖τ ((∏ a ∈ s, (X - C (r a))).coeff k)‖ ≤ Q ^ δ := by
    intro α s r hr hs k
    refine (card_coeff_norm_le_lem_2 τ r s k).trans ?_
    calc ∏ a ∈ s, (1 + ‖τ (r a)‖) ≤ ∏ _a ∈ s, (2 * G) :=
          Finset.prod_le_prod₀ (fun a _ => by positivity) (fun a ha => by linarith [hr a ha])
      _ = (2 * G) ^ s.card := Finset.prod_const _
      _ ≤ Q ^ s.card := pow_le_pow_left₀ (by linarith) h_le_hyp_5894 _
      _ ≤ Q ^ δ := pow_le_pow_right₀ h_step_hyp_9322 hs
  have h_step_hyp_10222 : ∀ i (a : E i → L), (∀ σ, ‖τ (a σ)‖ ≤ G) → ∀ k, ‖τ ((T.norm_le_lem_1096 i a).coeff k)‖ ≤ Q ^ M := by
    intro i a ha k
    unfold AbelianHeightsNs136.norm_le_lem_1096
    rw [finset_sum_coeff, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ, ‖τ ((C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.mvpolyPolyDef_720 i σ'))).coeff k)‖
        ≤ ∑ _σ : E i, G * Q ^ δ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [coeff_C_mul, map_mul, norm_mul]
          exact mul_le_mul (ha σ) (mvpoly_poly_tot_deg_le_lem_206 _ _ (fun σ' _ => h_step_hyp_7972 i σ')
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i)) k)
            (norm_nonneg _) (by linarith)
      _ = Fintype.card (E i) * (G * Q ^ δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Q * (Q * Q ^ δ) := by
          have : (Fintype.card (E i) : ℝ) ≤ Q := le_trans (by exact_mod_cast hE i) h_step_hyp_19510
          have h0 : 0 ≤ G * Q ^ δ := by positivity
          calc _ ≤ Q * (G * Q ^ δ) := mul_le_mul_of_nonneg_right this h0
            _ ≤ Q * (Q * Q ^ δ) := by gcongr
      _ = Q ^ (δ + 2) := by ring
      _ ≤ Q ^ M := deriv_coeff_nat_deg_le_lem_6 _ h_le_hyp_9014
  intro t ht
  simp only [AbelianHeightsNs136.forms, Set.mem_setOf_eq] at ht
  rcases ht with rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩
  · exact h_eq_hyp_8556.trans (h_le_hyp_2732.trans (by simpa using deriv_coeff_nat_deg_le_lem_6 1 (by nlinarith)))
  · exact (mvpoly_poly_tot_deg_le_lem_206 _ _ (fun σ _ => h_step_hyp_7972 i σ) (by rw [Finset.card_univ]; exact hE i) k).trans (deriv_coeff_nat_deg_le_lem_6 _ (by omega))
  · exact h_step_hyp_10222 i _ (hep i) k
  · exact h_step_hyp_10222 i _ (h_norm_hyp_174 i) k
  · exact (mvpoly_poly_tot_deg_le_lem_206 _ _ (fun a _ => h_step_hyp_19990 j a) (by rw [Finset.card_univ]; exact hA) k).trans (deriv_coeff_nat_deg_le_lem_6 _ (by omega))
  · rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have matrix_eq_zero_lem_168 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 3 * c := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
    have hsum : ∑ j, μ j ≤ (3 + 3 * c) * δ := by
      calc ∑ j, μ j ≤ ∑ _j : Fin 3 ⊕ η ⊕ Fin 3 × ζ, δ :=
            Finset.sum_le_sum fun j _ => ((hμ j).le.trans (by omega))
        _ = Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) * δ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ (3 + 3 * c) * δ := Nat.mul_le_mul_right _ matrix_eq_zero_lem_168
    calc ∑ a, ‖τ (∏ j, T.polynomialRingsDef_766 j a ^ μ j)‖ ≤ ∑ _a : A, G ^ ((3 + 3 * c) * δ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [map_prod, norm_prod]
          calc ∏ j, ‖τ (T.polynomialRingsDef_766 j a ^ μ j)‖ ≤ ∏ j, G ^ μ j := by
                refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
                rw [map_pow, norm_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (h_step_hyp_19990 j a) _
            _ = G ^ ∑ j, μ j := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ G ^ ((3 + 3 * c) * δ) := pow_le_pow_right₀ hG hsum
      _ = Fintype.card A * G ^ ((3 + 3 * c) * δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Q * Q ^ ((3 + 3 * c) * δ) := by
          have : (Fintype.card A : ℝ) ≤ Q := le_trans (by exact_mod_cast hA) h_step_hyp_19510
          exact mul_le_mul this (pow_le_pow_left₀ (by linarith) h_le_hyp_2732 _) (by positivity) (by linarith)
      _ = Q ^ ((3 + 3 * c) * δ + 1) := by ring
      _ ≤ Q ^ M := deriv_coeff_nat_deg_le_lem_6 _ (by nlinarith)


end Arithmetic2.WittSubspaceWeightNs10.Loc
