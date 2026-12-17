module
public import Proofs.Matrix.MatrixDetFinrank11
import all Proofs.Matrix.MatrixDetZmodLt4
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

theorem det_exp_lem (τ₁ τ₂ : ℍ) {a : ℝ} (ha : 0 < a) :
    Summable fun X : {X // aux_sym_9908 X τ₁ τ₂} => exp (-(a * (X.1.det : ℝ))) := by
  have inj : Function.Injective fun X : {X // aux_sym_9908 X τ₁ τ₂} => X.1 1 := fun X Y e => by
    have e0 : X.1 1 0 = Y.1 1 0 := congrFun e 0
    have e1 : X.1 1 1 = Y.1 1 1 := congrFun e 1
    have h := X.2.2
    rw [e0, e1, ← Y.2.2] at h
    have a0 : X.1 0 0 = Y.1 0 0 := by simpa [τ₁.im_ne_zero] using congrArg Complex.im h
    have a1 : X.1 0 1 = Y.1 0 1 := by simpa [a0] using h
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  refine (((EisensteinSeries.summable_norm_eisSummand (k := 4) (by norm_num) τ₁).comp_injective inj).mul_left
    (2 * (τ₁.im / (a * τ₂.im)) ^ 2)).of_nonneg_of_le (fun _ => (exp_pos _).le) fun X => ?_
  have d : (0 : ℝ) < X.1.det := Int.cast_pos.2 X.2.1
  have re := congrArg Complex.re X.2.2
  have im := congrArg Complex.im X.2.2
  have aux_sym_2778 := τ₁.im_pos
  have y2 := τ₂.im_pos
  have k : ‖(X.1 1 0 : ℂ) * τ₁ + X.1 1 1‖ ^ 2 = X.1.det * τ₁.im / τ₂.im := by
    rw [eq_div_iff y2.ne', Complex.sq_norm, Complex.normSq_apply, det_fin_two]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      coe_re, coe_im] at re im ⊢
    push_cast
    linear_combination (X.1 1 0 * τ₁.im) * re - (X.1 1 0 * τ₁.re + X.1 1 1) * im
  have e : 2 * (τ₁.im / (a * τ₂.im)) ^ 2 * ‖EisensteinSeries.eisSummand 4 (X.1 1) τ₁‖ = ((a * X.1.det) ^ 2 / 2)⁻¹ := by
    rw [EisensteinSeries.eisSummand, norm_zpow, _root_.zpow_neg, show (4 : ℤ) = (2 * 2 : ℕ) from rfl, zpow_natCast,
      pow_mul, k]
    field_simp
  rw [Function.comp_apply, e, exp_neg]
  have := mul_pos ha d
  exact inv_anti₀ (by positivity) (by linarith [quadratic_le_exp_of_nonneg this.le])

theorem det_lem_28 (i : ℕ) {y : ℕ} (hy : 1 ≤ y) (U : Sub p) (τ₁ τ₂ : ℍ) :
    Summable fun X : {X // aux_sym_9908 X τ₁ τ₂} => wt i y U (aux_sym_27 p X.1) X.1.det := by
  have r : 0 < √(y : ℝ) := sqrt_pos.2 (Nat.cast_pos.2 hy)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ((det_exp_lem τ₁ τ₂ (a := 2 * π / √y) (by positivity)).add
    ((det_exp_lem τ₁ τ₂ (a := 2 * π * √y / p ^ 2) (by positivity)).mul_left (y / p ^ (4 - i) : ℝ))).of_nonneg_of_le
    (fun _ => aux_le_lem_7761 _ _ _ _ _) fun X => add_le_add ?_ ?_ <;> split_ifs
  · exact le_of_eq (by congr 1; ring)
  · positivity
  · exact le_of_eq (by congr 2; ring)
  · positivity

theorem AuxNs5506.det_le_lem_8 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {X : aux_sym_10380} (h : 0 < X.det) :
    (auxDef_5051 c ψ X : ℝ) ≤ 2 * N₀ * wt t.1 t.2 ψ (aux_sym_27 p X) X.det := by
  have w := aux_le_lem_7761 t.1 t.2 ψ (aux_sym_27 p X) X.det
  obtain ⟨-, -, -, aux_sym_8976, -, -, aux_sym_10215, -⟩ := H.2.2 ψ hψ
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h.le
  unfold auxDef_5051
  split_ifs
  · rw [Int.cast_zero]; positivity
  rcases le_or_gt m m₀ with k | k
  · have := (aux_sym_10215 m (aux_sym_27 p X) (by omega) k (by rw [AuxNs3512.H.aux_sym_615, hm, Int.cast_natCast])).2
    rwa [hm, Int.cast_natCast]
  · rw [aux_sym_8976 _ _ (by omega), Int.cast_zero]; positivity

theorem AuxNs5506.le_of_det_lem_14 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (y2 : t.2 ≤ p ^ (4 - t.1)) {X : aux_sym_10380}
    (h : 0 < X.det) (aux_sym_6589 : auxDef_4857 t.2 ψ X) : (N₀ : ℤ) ≤ 1200 * auxDef_5051 c ψ X := by
  obtain ⟨-, -, -, -, -, -, aux_sym_10215, -⟩ := H.2.2 ψ hψ
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h.le
  obtain ⟨a, b, d⟩ := aux_sym_6589
  rw [hm] at d
  have d' : m ^ 2 ≤ t.2 := by exact_mod_cast d
  have m0 : 0 < m := by omega
  have k : m ≤ m₀ := le_trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ((d'.trans y2).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))) H.2.1
  unfold auxDef_5051
  rw [if_neg fun ⟨k, g, e⟩ => a (by rw [e, AuxNs3512.H.aux_sym_925]; simp)]
  have h1 := (aux_sym_10215 m (aux_sym_27 p X) m0 k (by rw [AuxNs3512.H.aux_sym_615, hm, Int.cast_natCast])).1
  have r : (m : ℝ) ≤ √t.2 := le_sqrt_of_sq_le (by exact_mod_cast d')
  have aux_sym_6612 : (0 : ℝ) < √t.2 := (Nat.cast_pos.2 m0).trans_le r
  have h2 : (600 : ℝ)⁻¹ ≤ wt t.1 t.2 ψ (aux_sym_27 p X) m := by
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [if_pos b]
    refine (inv_anti₀ (exp_pos _) exp_lt_lem_10.le).trans ?_
    rw [← exp_neg, exp_le_exp, le_div_iff₀ aux_sym_6612]
    nlinarith [pi_pos]
  rw [hm, ← Int.cast_le (R := ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) N₀)]

theorem le_of_finset_sum_lem_17 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (aux_sym_2778 : 1 ≤ t.2) (y2 : t.2 ≤ p ^ (4 - t.1)) (τ₁ τ₂ : ℍ)
    (o : ℕ∞) (lo' : ∀ s : Finset aux_sym_10380, (∀ X ∈ s, aux_sym_9908 X τ₁ τ₂ ∧ -X ∉ s) →
      ((24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat : ℕ∞) ≤ o)
    (hi : ∃ s : Finset aux_sym_10380, (∀ X ∈ s, aux_sym_9908 X τ₁ τ₂) ∧ o ≤ (24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat) :
    ∃ μ : ℕ, o = μ ∧ N₀ * lo t.2 ψ τ₁ τ₂ ≤ 100 * μ ∧ μ ≤ 100 * N₀ * aux_sym_199 t.1 t.2 ψ τ₁ τ₂ := by
  classical
  obtain ⟨s, hs, ho⟩ := hi
  lift o to ℕ using ne_top_of_le_ne_top (ENat.coe_ne_top _) ho with μ
  refine ⟨μ, rfl, ?_, ?_⟩
  · unfold lo
    by_cases f : {X | aux_sym_9908 X τ₁ τ₂ ∧ auxDef_4857 t.2 ψ X}.Finite
    swap
    · rw [Set.Infinite.ncard f]; omega
    rw [Set.ncard_eq_toFinset_card _ f]
    set S := f.toFinset
    have hS : ∀ X, X ∈ S ↔ aux_sym_9908 X τ₁ τ₂ ∧ auxDef_4857 t.2 ψ X := fun X => f.mem_toFinset
    set s' := S.filter fun X => 0 < X 0 0 ∨ X 0 0 = 0 ∧ 0 < X 1 0
    have h1 := ENat.coe_le_coe.1 (lo' s' fun X a => ⟨((hS X).1 (Finset.mem_filter.1 a).1).1, fun b => by
      have a := (Finset.mem_filter.1 a).2
      have b := (Finset.mem_filter.1 b).2
      simp only [neg_apply] at b
      omega⟩)
    have h2 : S ⊆ s' ∪ s'.image Neg.neg := fun X a => by
      obtain ⟨a1, a2, a3, aux_sym_6438⟩ := (hS X).1 a
      by_cases b : 0 < X 0 0 ∨ X 0 0 = 0 ∧ 0 < X 1 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨a, b⟩)
      have r : aux_sym_27 p (-X) = -aux_sym_27 p X := by ext; simp
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-X, Finset.mem_filter.2 ⟨(hS _).2
        ⟨neg_one_smul ℤ X ▸ (AuxNs3512.H.aux_iff_lem_215 (by simp)).2 a1, r ▸ neg_ne_zero.2 a2, r ▸ neg_mem a3,
          by simpa [det_neg] using aux_sym_6438⟩, ?_⟩, neg_neg X⟩)
      have : ¬(X 0 0 = 0 ∧ X 1 0 = 0) := fun z => by simpa [det_fin_two, z] using a1.1
      simp only [neg_apply]
      omega
    have h3 : S.card ≤ s'.card + s'.card := (Finset.card_le_card h2).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have h4 := Finset.card_nsmul_le_sum s' (fun X => 1200 * auxDef_5051 c ψ X) N₀ fun X a =>
      have a := (hS X).1 (Finset.mem_filter.1 a).1
      H.le_of_det_lem_14 hψ y2 a.1.1 a.2
    rw [← Finset.mul_sum, nsmul_eq_mul, ← Nat.cast_mul, mul_comm s'.card] at h4
    have := Nat.mul_le_mul_left N₀ h3
    rw [mul_add] at this
    have h5 : (24 * ∑ i ∈ s', auxDef_5051 c ψ i).toNat ≤ μ ∧ ((N₀ * s'.card : ℕ) : ℤ) ≤ 1200 * ∑ i ∈ s', auxDef_5051 c ψ i :=
      ⟨h1, h4⟩
    omega
  · have m0 : 0 ≤ aux_sym_199 t.1 t.2 ψ τ₁ τ₂ := tsum_nonneg fun _ => aux_le_lem_7761 _ _ _ _ _
    have h1 : ∑ X ∈ s, wt t.1 t.2 ψ (aux_sym_27 p X) X.det ≤ aux_sym_199 t.1 t.2 ψ τ₁ τ₂ := by
      rw [← Finset.sum_subtype_of_mem _ hs]
      exact (det_lem_28 t.1 aux_sym_2778 ψ τ₁ τ₂).sum_le_tsum _ fun _ _ => aux_le_lem_7761 _ _ _ _ _
    have h2 := Finset.sum_le_sum fun X a => H.det_le_lem_8 hψ (hs X a).1
    rw [← Finset.mul_sum, ← Int.cast_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N₀)
    have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N₀) m0
    have h5 := ENat.coe_le_coe.1 ho
    generalize ∑ X ∈ s, auxDef_5051 c ψ X = z at h2 h5
    rcases (by omega : μ = 0 ∨ (μ : ℤ) ≤ 24 * z) with rfl | aux_sym_10106
    · rw [Nat.cast_zero]; linarith
    · have h7 : (μ : ℝ) ≤ 24 * z := by exact_mod_cast aux_sym_10106
      linarith

end AuxNs3512.E
