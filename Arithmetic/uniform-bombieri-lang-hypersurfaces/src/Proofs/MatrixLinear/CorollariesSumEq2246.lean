module
public import Proofs.MatrixLinear.CorollariesMatrixLinearNs280
public import Proofs.ComplexAnalytic.CorollariesMatrixCardZmod

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sum_eq_lem_2246 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 2 → α) → M) :
    ∑ v, F v = ∑ a, ∑ b, F ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private lemma sum_eq_of_matrix_lem_166 {α M : Type*} [Fintype α] [AddCommMonoid M]
    (F : Matrix (Fin 2) (Fin 2) α → M) :
    ∑ Z, F Z = ∑ a, ∑ b, ∑ c, ∑ d, F !![a, b; c, d] := by
  change ∑ r : Fin 2 → Fin 2 → α, F (Matrix.of r) = ∑ a, ∑ b, ∑ c, ∑ d, F !![a, b; c, d]
  rw [sum_eq_lem_2246, sum_eq_lem_2246 (fun abelianHeightsDef_526 => ∑ r1, F (Matrix.of ![abelianHeightsDef_526, r1]))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sum_eq_lem_2246]

private lemma zmod_eq_zero_of_sum_lem_4 (c : ZMod p) :
    ∑ a : ZMod p, ZMod.stdAddChar (a * c) = if c = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

private lemma zmod_eq_zero_of_sum_lem_18 (s t : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p, ZMod.stdAddChar (a * s + b * t) =
      if s = 0 ∧ t = 0 then (p : ℂ) ^ 2 else 0 := by
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, zmod_eq_zero_of_sum_lem_4]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht, sq]

private lemma matrix_linear_eq_of_matrix_zmod_lem_2 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    matrixZmodDef_2 (matrixZmodDef_2 φ) = φ := by
  funext Y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ w : Fin 2 → ZMod p, ∑ v : Fin 2 → ZMod p,
      ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) =
        if w 0 = Y 0 1 ∧ w 1 = Y 1 1 then (p : ℂ) ^ 2 else 0 := by
    intro w
    rw [sum_eq_lem_2246]
    have h : ∀ a b : ZMod p, ZMod.stdAddChar (w 0 * ![a, b] 1 - w 1 * ![a, b] 0) *
        ZMod.stdAddChar (![a, b] 0 * Y 1 1 - ![a, b] 1 * Y 0 1) =
        ZMod.stdAddChar (a * (Y 1 1 - w 1) + b * (w 0 - Y 0 1)) := by
      intro a b
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h, zmod_eq_zero_of_sum_lem_18, sub_eq_zero]
    exact if_congr ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩ rfl rfl
  calc matrixZmodDef_2 (matrixZmodDef_2 φ) Y
      = ∑ w : Fin 2 → ZMod p, ((p : ℂ)⁻¹ * (p : ℂ)⁻¹ * φ !![Y 0 0, w 0; Y 1 0, w 1]) *
          ∑ v : Fin 2 → ZMod p, ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) *
            ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) := by
        simp only [matrixZmodDef_2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by ring
    _ = φ Y := by
        simp_rw [key]
        rw [sum_eq_lem_2246]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Finset.sum_eq_single (Y 0 1), Finset.sum_eq_single (Y 1 1)]
        · have hY : !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] = Y := (Matrix.eta_fin_two Y).symm
          rw [hY]
          simp only [and_self, ite_true]
          field_simp
        · intro b _ hb
          simp [hb]
        · simp
        · intro a _ ha
          simp [ha]
        · simp

private lemma matrix_linear_eq_of_matrix_zmod_lem_22 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_2 (matrixZmodDef_8 f) Y = matrixZmodDef_2 f (Y * !![0, -1; 1, 0]) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ Z : Matrix (Fin 2) (Fin 2) (ZMod p), ∑ v : Fin 2 → ZMod p,
      ZMod.stdAddChar (matrixZmodMatrixDef_16 !![Y 0 0, v 0; Y 1 0, v 1] Z) *
        ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) =
        ZMod.stdAddChar (Y 0 0 * Z 1 1 - Y 1 0 * Z 0 1) *
          if Z 0 0 = Y 0 1 ∧ Z 1 0 = Y 1 1 then (p : ℂ) ^ 2 else 0 := by
    intro Z
    rw [sum_eq_lem_2246]
    have h : ∀ a b : ZMod p, ZMod.stdAddChar (matrixZmodMatrixDef_16 !![Y 0 0, ![a, b] 0; Y 1 0, ![a, b] 1] Z) *
        ZMod.stdAddChar (![a, b] 0 * Y 1 1 - ![a, b] 1 * Y 0 1) =
        ZMod.stdAddChar (Y 0 0 * Z 1 1 - Y 1 0 * Z 0 1) *
          ZMod.stdAddChar (a * (Y 1 1 - Z 1 0) + b * (Z 0 0 - Y 0 1)) := by
      intro a b
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [matrixZmodMatrixDef_16, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    simp_rw [h, ← Finset.mul_sum, zmod_eq_zero_of_sum_lem_18, sub_eq_zero]
    congr 1
    exact if_congr ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩ rfl rfl
  calc matrixZmodDef_2 (matrixZmodDef_8 f) Y
      = ∑ Z, ((p : ℂ)⁻¹ * ((p : ℂ) ^ 2)⁻¹ * f Z) * ∑ v : Fin 2 → ZMod p,
          ZMod.stdAddChar (matrixZmodMatrixDef_16 !![Y 0 0, v 0; Y 1 0, v 1] Z) *
            ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) := by
        simp only [matrixZmodDef_2, matrixZmodDef_8, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by ring
    _ = matrixZmodDef_2 f (Y * !![0, -1; 1, 0]) := by
        simp_rw [key]
        rw [sum_eq_of_matrix_lem_166]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        rw [Finset.sum_eq_single (Y 0 1)]
        · simp only [matrixZmodDef_2, Finset.mul_sum]
          rw [sum_eq_lem_2246]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single (Y 1 1)]
          · refine Finset.sum_congr rfl fun d _ => ?_
            simp [Matrix.mul_apply, Fin.sum_univ_two]
            field_simp
            rw [show -(Y 1 0 * b) + Y 0 0 * d = Y 0 0 * d - Y 1 0 * b by ring]
          · intro c _ hc
            simp [hc]
          · simp
        · intro a _ ha
          simp [ha]
        · simp

private lemma matrix_linear_eq_of_matrix_zmod_lem_48 {φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hφ : ∀ X, φ (-X) = φ X)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZmodDef_2 φ (-Y) = matrixZmodDef_2 φ Y := by
  unfold matrixZmodDef_2
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Fin 2 → ZMod p))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : !![(-Y) 0 0, (-u) 0; (-Y) 1 0, (-u) 1] = -!![Y 0 0, u 0; Y 1 0, u 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [Equiv.neg_apply]
  rw [hm, hφ]
  congr 2
  simp only [Pi.neg_apply, Matrix.neg_apply]
  ring

private lemma sum_eq_of_matrix_zmod_lem {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (φ : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_2 (fun Y => ∑ i, c i * φ i Y) X = ∑ i, c i * matrixZmodDef_2 (φ i) X := by
  simp only [matrixZmodDef_2, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  ring

private lemma matrix_linear_eq_of_matrix_zmod_lem (c : ℂ) (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_2 (fun Y => c * φ Y) X = c * matrixZmodDef_2 φ X := by
  simp only [matrixZmodDef_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

private lemma det_zmod_eq_of_matrix_lem_2 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_2 (fun Z => ZMod.stdAddChar (-Z.det) * f Z) Y =
      matrixZmodDef_2 f (Y * !![1, 1; 0, 1]) := by
  unfold matrixZmodDef_2
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hM : !![(Y * !![1, 1; 0, 1] : Matrix _ _ _) 0 0, v 0;
      (Y * !![1, 1; 0, 1] : Matrix _ _ _) 1 0, v 1] = !![Y 0 0, v 0; Y 1 0, v 1] := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  beta_reduce
  rw [hM, mul_comm (ZMod.stdAddChar (-Matrix.det _)), mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

private lemma matrix_linear_eq_of_matrix_det_lem_140 {v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} {c : ℂ}
    (hU : ∀ X, matrixZmodDef_8 (fun Y => ZMod.stdAddChar (-Y.det) * v Y) X = c * v X)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_2 v (Y * IsMatrixCardZmodExistsPred p) = c * matrixZmodDef_2 v Y := by
  have hM : IsMatrixCardZmodExistsPred p = !![0, -1; 1, 0] * !![1, 1; 0, 1] := by
    simp [IsMatrixCardZmodExistsPred]
  rw [hM, ← Matrix.mul_assoc, ← det_zmod_eq_of_matrix_lem_2, ← matrix_linear_eq_of_matrix_zmod_lem_22,
    funext hU, matrix_linear_eq_of_matrix_zmod_lem]

private lemma mvpoly_poly_eq_lem_1456 {σ ι : Type*} [Finite ι] [DecidableEq (σ → ℂ)]
    (P : ι → σ → ℂ) (i₀ : ι) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (P i) g = if P i = P i₀ then 1 else 0 := by
  have := Fintype.ofFinite ι
  let s : ∀ i, P i ≠ P i₀ → σ := fun i hi => Classical.choose (Function.ne_iff.1 hi)
  have hs : ∀ i (hi : P i ≠ P i₀), P i (s i hi) ≠ P i₀ (s i hi) := fun i hi =>
    Classical.choose_spec (Function.ne_iff.1 hi)
  refine ⟨∏ i, if hi : P i = P i₀ then 1 else
    MvPolynomial.C (P i₀ (s i hi) - P i (s i hi))⁻¹ *
      (MvPolynomial.X (s i hi) - MvPolynomial.C (P i (s i hi))), fun j => ?_⟩
  rw [map_prod]
  split_ifs with hj
  · refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hi
    · simp
    · have : P i₀ (s i hi) - P i (s i hi) ≠ 0 := sub_ne_zero.2 (hs i hi).symm
      simp [hj, this]
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj]

private lemma matrix_linear_prop_of_mvpoly_poly_lem_356 (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (Y₀ Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ)
    (P : GL (Fin 2) (ZMod p) → Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} → ℂ)
    (hP : P = fun (h : GL (Fin 2) (ZMod p)) (core_arithmetic_iff_lem_206 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) =>
      absZmodDef_24 core_arithmetic_iff_lem_206.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ core_arithmetic_iff_lem_206.2.1) τ) :
    ∑ m ∈ g.support, g.coeff m * mvpolyPolyDef_900 (MvPolynomial.monomial m 1) Y₀ 0 Y τ =
      ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        MvPolynomial.eval (P h) g else 0 := by
  subst hP
  unfold mvpolyPolyDef_900
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · conv_rhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
  · simp

private lemma matrix_linear_eq_lem_4794 {B : ℂ → ℂ} {c : ℂ} (hB : AnalyticAt ℂ B c) (k : ℕ) {l : ℕ}
    (hl : l ≤ k) : iteratedDeriv l (fun z => (z - c) ^ k * B z) c =
      if l = k then k.factorial * B c else 0 := by
  have h := iteratedDeriv_mul (n := l) (x := c) (f := fun z => (z - c) ^ k) (g := B)
    (by fun_prop) hB.contDiffAt
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, iteratedDeriv i (fun z => (z - c) ^ k) c =
      if i = k then (k.factorial : ℂ) else 0 := fun i => by
    rw [iteratedDeriv_comp_sub_const (f := fun z : ℂ => z ^ k)]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  refine h.trans ?_
  simp only [deriv_coeff_nat_deg_le_lem_6]
  split_ifs with hlk
  · subst hlk
    rw [Finset.sum_eq_single l] <;> simp +contextual
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ k := by have := Finset.mem_range.1 hi; omega
    simp [this]

private noncomputable def zmodDef_320 (h : GL (Fin 2) (ZMod p)) (z : ℂ)
    (core_arithmetic_iff_lem_206 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) : ℂ :=
  absZmodDef_24 core_arithmetic_iff_lem_206.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ core_arithmetic_iff_lem_206.2.1) (ofComplex z)

private noncomputable def mvpolyPolyMatrixDef_138 (h : GL (Fin 2) (ZMod p)) (u : Fin 2 → ZMod p) : ℂ → ℂ :=
  dslope (fun z => absZmodDef_24 0 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) (ofComplex z))
    (ρ : ℂ)

private noncomputable def mvpolyPolyDef_1092 (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (u : Fin 2 → ZMod p) (k : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (z : ℂ) : ℂ :=
  ∑ Y₀, w Y₀ * ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
    MvPolynomial.eval (zmodDef_320 h z) g * mvpolyPolyMatrixDef_138 h u z ^ k else 0

private lemma matrix_linear_prop_of_mvpoly_poly_lem_410 (hE : IsPrimeZmodExistsPred2)
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) {u : Fin 2 → ZMod p} (hu : u ≠ 0) (k : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : AnalyticAt ℂ (mvpolyPolyDef_1092 g w u k Y) (ρ : ℂ) := by
  refine Finset.analyticAt_fun_sum _ fun Y₀ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun h _ => ?_)
  split_ifs
  · refine AnalyticAt.mul ?_ (AnalyticAt.pow ?_ k)
    · induction g using MvPolynomial.induction_on with
      | C a => simpa using analyticAt_const
      | add P Q hP hQ =>
        simp only [map_add]
        exact hP.add hQ
      | mul_X P i hP =>
        simp only [map_mul, MvPolynomial.eval_X]
        exact hP.mul
          (complex_analytic_eq_of_zmod_lem_16 hE i.1 (matrix_zmod_ne_zero_lem_4 h i.2.2))
    · obtain ⟨q, hq⟩ := complex_analytic_eq_of_zmod_lem_16 hE 0 (matrix_zmod_ne_zero_lem_4 h hu)
      exact ⟨_, hq.has_fpower_series_dslope_fslope⟩
  · exact analyticAt_const

private lemma mvpoly_poly_supp_mem_lem_70
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (u : {v : Fin 2 → ZMod p // v ≠ 0}) (k : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (z : ℂ) :
    ∑ Y₀, w Y₀ * ∑ m ∈ (g * MvPolynomial.X (0, u) ^ k).support,
      (g * MvPolynomial.X (0, u) ^ k).coeff m *
        mvpolyPolyDef_900 (MvPolynomial.monomial m 1) Y₀ 0 Y (ofComplex z) =
      (z - ρ) ^ k * mvpolyPolyDef_1092 g w u k Y z := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_356 _ _ Y (ofComplex z) (fun h => zmodDef_320 h z) rfl, mvpolyPolyDef_1092,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y₀ _ => Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · have hq : zmodDef_320 h z (0, u) = (z - ρ) * mvpolyPolyMatrixDef_138 h u z := by
      rw [mvpolyPolyMatrixDef_138, ← smul_eq_mul, sub_smul_dslope, ofComplex_apply, zmod_eq_zero_lem_38, sub_zero]
      rfl
    rw [map_mul, map_pow, MvPolynomial.eval_X, hq, mul_pow]
    ring
  · simp

open Classical in
private lemma matrix_linear_prop_of_mvpoly_poly_lem_248 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hS : IsPrimeZmodExistsPred22)
    (hp : 6 < p) {g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ}
    (hg : ∀ h : GL (Fin 2) (ZMod p), MvPolynomial.eval (zmodDef_320 h ρ) g =
      if zmodDef_320 h ρ = zmodDef_320 1 ρ then 1 else 0) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (h_step_hyp_53306 : ∀ Y, w (Y * IsMatrixCardZmodExistsPred p) = (ρ : ℂ) ^ (2 * k) * w Y) {u : Fin 2 → ZMod p} (hu : u ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    mvpolyPolyDef_1092 g w u k Y ρ = ((Finset.univ.filter fun h : GL (Fin 2) (ZMod p) =>
      zmodDef_320 h ρ = zmodDef_320 1 ρ).card : ℂ) * IsDerivZmodZmodNeZeroPred u ^ k * w Y := by
  simp only [mvpolyPolyDef_1092, hg, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hiff : ∀ Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p), Y = Y₀ * h.val ↔ Y₀ = Y * h⁻¹.val := fun Y₀ =>
    ⟨fun e => by simp [e], fun e => by simp [e]⟩
  simp only [hiff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hh
  · obtain ⟨i, hi⟩ := matrix_zmod_exists_lem hS hp h fun v core_arithmetic_eq_lem_15176 => by
      simpa [zmodDef_320] using congrFun hh (2, ⟨v, core_arithmetic_eq_lem_15176⟩)
    have key := complex_analytic_eq_of_matrix_zmod_lem hW hE hw h_step_hyp_53306 i (Y * h⁻¹.val) hu
    rw [← hi, Units.inv_mul_cancel_right] at key
    rw [mvpolyPolyMatrixDef_138, dslope_same]
    simp only [one_mul, Nat.cast_one]
    exact key.trans (mul_comm _ _)
  · simp

theorem matrix_zmod_exists_of_det_lem (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2)
    (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hR : IsPrimeZmodEqPred12) (hO : IsAnalyticOrderEqZeroPred) (hp : 1000 ≤ p)
    (k : ℕ) (hk : k < 3) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (core_arithmetic_eq_lem_15176 : ∀ X, v (-X) = v X)
    (hU : ∀ X, matrixZmodDef_8 (fun Y => ZMod.stdAddChar (-Y.det) * v Y) X =
      Complex.exp (2 * π * Complex.I / 3) ^ (2 * k) * v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ),
      (∀ i, CoreArithmeticNs3774 (F i)) ∧
      ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z))
          (Complex.exp (2 * π * Complex.I / 3)) = 0) ∧
        iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z))
          (Complex.exp (2 * π * Complex.I / 3)) = v X := by
  classical
  rw [complex_analytic_eq_lem_694] at hU ⊢
  obtain ⟨g, hg⟩ := mvpoly_poly_eq_lem_1456 (fun h : GL (Fin 2) (ZMod p) => zmodDef_320 h ρ) 1
  have hu : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  set N : ℂ := ((Finset.univ.filter fun h : GL (Fin 2) (ZMod p) =>
    zmodDef_320 h ρ = zmodDef_320 1 ρ).card : ℂ) with hN
  have val_fld_4070 : N ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp⟩)
  have hs := matrix_linear_ne_zero_of_zmod_lem hE hS matrix_eq_zero_lem_168 hR hO (by omega) hu
  have core_arithmetic_exists_lem_758 : (k.factorial : ℂ) ≠ 0 := by interval_cases k <;> simp
  set c : ℂ := (k.factorial * (N * IsDerivZmodZmodNeZeroPred (![1, 0] : Fin 2 → ZMod p) ^ k))⁻¹ with hc
  set w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Y => c * matrixZmodDef_2 v Y with hw
  have zmodDef_48 : ∀ Y, mvpolyPolyDef_1092 g w ![1, 0] k Y ρ = (k.factorial : ℂ)⁻¹ * matrixZmodDef_2 v Y := by
    intro Y
    rw [matrix_linear_prop_of_mvpoly_poly_lem_248 hW hE hS (by omega) (by convert hg) (fun Y => by
      simp only [hw, matrix_linear_eq_of_matrix_zmod_lem_48 core_arithmetic_eq_lem_15176]) (fun Y => by
      simp only [hw, matrix_linear_eq_of_matrix_det_lem_140 hU, mul_left_comm]) hu, ← hN, hw, hc]
    field_simp
  set G := g * MvPolynomial.X (0, ⟨![1, 0], hu⟩) ^ k with hG'
  let ι := Matrix (Fin 2) (Fin 2) (ZMod p) × G.support
  let F' : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ := fun i =>
    mvpolyPolyDef_270 (MvPolynomial.monomial i.2.1 1) i.1 0
  let a' : ι → ℂ := fun i => w i.1 * G.coeff i.2.1
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, F' ∘ e.symm, a' ∘ e.symm, fun i =>
    matrix_linear_prop_of_mvpoly_poly_lem_476 hW hE hG _ _ _, fun X => ?_⟩
  have h_eq_hyp_9734 : (fun z => ∑ i, (a' ∘ e.symm) i * (F' ∘ e.symm) i X (ofComplex z)) = fun z =>
      (z - ρ) ^ k * matrixZmodDef_2 (fun Y => mvpolyPolyDef_1092 g w ![1, 0] k Y z) X := by
    funext z
    rw [show ∑ i, (a' ∘ e.symm) i * (F' ∘ e.symm) i X (ofComplex z) =
      ∑ i, a' i * F' i X (ofComplex z) from
        Equiv.sum_comp e.symm (fun i => a' i * F' i X (ofComplex z))]
    simp only [F', mvpolyPolyDef_270]
    rw [← sum_eq_of_matrix_zmod_lem, ← matrix_linear_eq_of_matrix_zmod_lem]
    congr 1
    funext Y
    rw [← mvpoly_poly_supp_mem_lem_70 g w ⟨_, hu⟩, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Y₀ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort G.support]
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  have han : AnalyticAt ℂ (fun z => matrixZmodDef_2 (fun Y => mvpolyPolyDef_1092 g w ![1, 0] k Y z) X)
      (ρ : ℂ) := analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun u _ =>
    (matrix_linear_prop_of_mvpoly_poly_lem_410 hE g w hu k _).mul analyticAt_const)
  rw [h_eq_hyp_9734]
  refine ⟨fun l hl => ?_, ?_⟩
  · simp [matrix_linear_eq_lem_4794 han k hl.le, hl.ne]
  · simp only [matrix_linear_eq_lem_4794 han k le_rfl, ite_true, zmodDef_48]
    rw [matrix_linear_eq_of_matrix_zmod_lem, matrix_linear_eq_of_matrix_zmod_lem_2, mul_inv_cancel_left₀ core_arithmetic_exists_lem_758]

end Corollaries
