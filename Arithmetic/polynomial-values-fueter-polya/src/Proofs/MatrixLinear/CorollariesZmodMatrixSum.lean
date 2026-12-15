module
public import Proofs.MatrixLinear.CorollariesMatrixLinearNs280

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_prop_of_matrix_sum_lem (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ Z, F Z = ∑ a : Fin 2 → ZMod p, ∑ b : Fin 2 → ZMod p, F !![a 0, b 0; a 1, b 1] := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun matrixLinearDef_184 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
    !![matrixLinearDef_184.1 0, matrixLinearDef_184.2 0; matrixLinearDef_184.1 1, matrixLinearDef_184.2 1]) (Function.bijective_iff_has_inverse.2
      ⟨fun Y => (fun i => Y i 0, fun i => Y i 1), fun matrixLinearDef_184 => ?_, fun Y => ?_⟩) _ _
        fun _ => rfl).symm
  · ext i <;> fin_cases i <;> rfl
  · exact (Matrix.eta_fin_two Y).symm

private lemma zmod_eq_zero_of_sum_lem_10 (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
      if u = 0 then (p : ℂ) ^ 2 else 0 := by
  have h : ∀ a b : ZMod p, ZMod.stdAddChar (a * u 1 - b * u 0) =
      ZMod.stdAddChar (a * u 1) * ZMod.stdAddChar (b * -u 0) := fun a b => by
    rw [← AddChar.map_add_eq_mul, mul_neg, sub_eq_add_neg]
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h,
    ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, funext_iff, Fin.forall_fin_two, Pi.zero_apply, neg_eq_zero]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [h0, h1, sq]

private lemma sum_zmod_eq_lem_16 (f : (Fin 2 → ZMod p) → ℂ) (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, (∑ w, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0)) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) = (p : ℂ) ^ 2 * f u := by
  have h : ∀ v w : Fin 2 → ZMod p, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
        f w * ZMod.stdAddChar (v 0 * (u - w) 1 - v 1 * (u - w) 0) := fun v w => by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, Pi.sub_apply, Pi.sub_apply]
    congr 2
    ring
  simp only [Finset.sum_mul, h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, zmod_eq_zero_of_sum_lem_10, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]

private lemma matrix_linear_eq_of_matrix_zmod_lem_2 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    matrixZmodDef_2 (matrixZmodDef_2 φ) = φ := by
  funext Y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := sum_zmod_eq_lem_16 (fun w => φ !![Y 0 0, w 0; Y 1 0, w 1]) fun i => Y i 1
  simp only [← Matrix.eta_fin_two] at h
  simp only [matrixZmodDef_2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc (p : ℂ)⁻¹, ← Finset.mul_sum, h]
  field_simp

private lemma matrix_linear_eq_of_matrix_zmod_lem_22 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_2 (matrixZmodDef_8 f) Y = matrixZmodDef_2 f (Y * !![0, -1; 1, 0]) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := sum_zmod_eq_lem_16 (fun a => ∑ b : Fin 2 → ZMod p,
    f !![a 0, b 0; a 1, b 1] * ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) fun i => Y i 1
  have e : ∀ v : Fin 2 → ZMod p, matrixZmodDef_8 f !![Y 0 0, v 0; Y 1 0, v 1] =
      ((p : ℂ) ^ 2)⁻¹ * ∑ a : Fin 2 → ZMod p, (∑ b : Fin 2 → ZMod p, f !![a 0, b 0; a 1, b 1] *
        ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) *
          ZMod.stdAddChar (a 0 * v 1 - a 1 * v 0) := by
    intro v
    simp only [matrixZmodDef_8, zmod_prop_of_matrix_sum_lem, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_comm]
    congr 2
    simp [matrixZmodMatrixDef_16, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ring
  have hY : Y * !![0, -1; 1, 0] = !![Y 0 1, -Y 0 0; Y 1 1, -Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [matrixZmodDef_2, e, mul_assoc ((p : ℂ) ^ 2)⁻¹, ← Finset.mul_sum, h, hY,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hp0)]

private lemma matrix_linear_mem_lem_416 {x : ℂ} (hx : x ∈ (abelianHeightsDef_192 I).lattice) :
    Complex.I * x ∈ (abelianHeightsDef_192 I).lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [abelianHeightsDef_192, coe_I, Int.cast_neg]
  linear_combination (-(n : ℂ)) * Complex.I_sq

private def matrixLinearDef_1532 : (abelianHeightsDef_192 I).lattice ≃ (abelianHeightsDef_192 I).lattice where
  toFun l := ⟨Complex.I * l, matrix_linear_mem_lem_416 l.2⟩
  invFun l := ⟨-Complex.I * l, by rw [neg_mul]; exact neg_mem (matrix_linear_mem_lem_416 l.2)⟩
  left_inv l := Subtype.ext (by
    change -Complex.I * (Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)
  right_inv l := Subtype.ext (by
    change Complex.I * (-Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)

private lemma matrix_linear_eq_zero_lem_174 : (abelianHeightsDef_192 I).G 6 = 0 := by
  rw [← CharZero.eq_neg_self_iff, PeriodPair.G, ← tsum_neg, ← matrixLinearDef_1532.tsum_eq]
  congr 1 with l
  change ((Complex.I * l) ^ 6)⁻¹ = -((l : ℂ) ^ 6)⁻¹
  have core_arithmetic_eq_lem_23628 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [mul_pow, core_arithmetic_eq_lem_23628, neg_one_mul, inv_neg]

private lemma matrix_linear_ne_zero_lem_46 : abelianHeightsDef_328 I = 0 := by
  simp [abelianHeightsDef_328, PeriodPair.g₃, matrix_linear_eq_zero_lem_174]

private lemma matrix_linear_ne_zero_lem_122 (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hO : IsAnalyticOrderEqZeroPred) :
    abelianHeightsDef_74 I ≠ 0 := by
  let p := 2
  intro h0
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have hab : (![1, 0] : Fin 2 → ZMod p) ≠ ![0, 1] := fun h => by simpa using congrFun h 0
  have hab' : (![1, 0] : Fin 2 → ZMod p) ≠ -![0, 1] := fun h => by simpa using congrFun h 0
  obtain ⟨coeff_ne_zero_of_val_lem, m, A, β, β', -, h1, h2⟩ := hS p _ _ ha hb hab hab'
  set u := zmodDef_236 p ![1, 0] ![0, 1] with hu
  have hc : ContinuousAt (fun τ => ((p : ℂ) ^ m * u τ) * ((p : ℂ) ^ m / u τ)) I :=
    h1.1.continuous.continuousAt.mul h2.1.continuous.continuousAt
  have hu0 : u I = 0 := by simp [hu, zmodDef_236, h0]
  have hpos : (0 : ℝ) < ‖((p : ℂ) ^ m) ^ 2‖ := by
    exact norm_pos_iff.2 (pow_ne_zero _ (pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ τ in nhds I, discrMatrixDef τ = 0 := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hpos)] with τ hτ
    have h_step_hyp_4998 : u τ = 0 := by
      by_contra hne'
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have : (p : ℂ) ^ m * u τ * ((p : ℂ) ^ m / u τ) = ((p : ℂ) ^ m) ^ 2 := by
        field_simp
      simp only [hu0, mul_zero, div_zero, dist_zero_right, this] at hτ
      exact lt_irrefl _ hτ
    have hd : abelianHeightsDef_74 τ = 0 := by
      simp only [hu, zmodDef_236, div_eq_zero_iff, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, sub_eq_zero] at h_step_hyp_4998
      exact h_step_hyp_4998.resolve_left (coeff_ne_zero_of_val_lem τ)
    rw [← matrix_eq_zero_lem_168, zmodDef_170, hd, div_zero]
  have hcont : ContinuousAt ofComplex (I : ℂ) :=
    (mdifferentiableAt_ofComplex (by simp : 0 < (I : ℂ).im)).continuousAt
  rw [ContinuousAt, ofComplex_apply] at hcont
  have hz : ∀ᶠ z in nhds (I : ℂ), discrMatrixDef (ofComplex z) - discrMatrixDef I = 0 :=
    (hcont.eventually matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun z hz => by rw [hz, matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds, sub_zero]
  have h3 := hO I
  rw [analyticOrderAt_eq_top.2 hz, matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds] at h3
  simp at h3

private lemma matrix_linear_ne_zero_lem_414 (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hO : IsAnalyticOrderEqZeroPred) :
    abelianHeightsDef_246 I ≠ 0 := by
  intro h
  apply matrix_linear_ne_zero_lem_122 hS matrix_eq_zero_lem_168 hO
  simp [abelianHeightsDef_74, h, matrix_linear_ne_zero_lem_46]

private lemma matrix_linear_eq_lem_4524 (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hO : IsAnalyticOrderEqZeroPred) : discrMatrixDef I = 1728 := by
  have h4 := matrix_linear_ne_zero_lem_414 hS matrix_eq_zero_lem_168 hO
  rw [← matrix_eq_zero_lem_168, zmodDef_170, abelianHeightsDef_74, matrix_linear_ne_zero_lem_46]
  field_simp
  ring

omit [Fact p.Prime] in
private lemma zmod_ne_zero_lem_10 (v : Fin 2 → ZMod p) : absZmodDef_24 0 p v I = 0 := by
  simp [absZmodDef_24, matrix_linear_ne_zero_lem_46]

private lemma matrix_linear_eq_of_zmod_lem_48 (hS : IsPrimeZmodExistsPred22) {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : zmodZmodDef_50 p a I = zmodZmodDef_50 p b I) : b = a ∨ b = -a := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  exact (hS p a b ha hb (Ne.symm coeff_ne_zero_of_val_lem.1) fun h' => coeff_ne_zero_of_val_lem.2 (by rw [h', neg_neg])).1 I h

private def matrixMatrixDef_6 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private lemma matrix_lt_of_zmod_lem (a : Fin 2 → ZMod p) : (matrixMatrixDef_6 p).mulVec a = ![-a 1, a 0] := by
  ext i
  fin_cases i <;> simp [matrixMatrixDef_6, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matrix_zmod_ne_zero_lem_6 : matrixMatrixDef_6 p ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixMatrixDef_6, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_linear_ne_zero_of_zmod_lem_6 (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ![-a 1, a 0] ≠ 0 ∧ ![-a 1, a 0] ≠ a ∧ ![-a 1, a 0] ≠ -a := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  have key : a 0 = 0 → a 1 = 0 → False := fun h0 h1 =>
    ha (by ext i; fin_cases i <;> simp [h0, h1])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have e0 := congrFun h 0 <;> have e1 := congrFun h 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.zero_apply] at e0 e1
  · exact key e1 (neg_eq_zero.1 e0)
  · have h1 : a 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination -e1 - e0 : (2 : ZMod p) * a 1 = 0)).resolve_left h2
    exact key (by rw [e1, h1]) h1
  · have h0 : a 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 + e0 : (2 : ZMod p) * a 0 = 0)).resolve_left h2
    exact key h0 (by linear_combination h0 - e0)

private lemma matrix_linear_eq_of_zmod_lem_24 (hW : IsPrimeZmodEqPred4) (k : Fin 3) (a : Fin 2 → ZMod p) (τ : ℍ) :
    absZmodDef_24 k p ((matrixMatrixDef_6 p).mulVec a) (ModularGroup.S • τ) = absZmodDef_24 k p a τ := by
  rw [← hW k p ModularGroup.S a]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, matrixMatrixDef_6]

omit [Fact p.Prime] in
private lemma matrix_linear_eq_of_zmod_lem_88 (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hO : IsAnalyticOrderEqZeroPred)
    {a b : Fin 2 → ZMod p} (h : absZmodDef_24 1 p b I = absZmodDef_24 1 p a I) :
    zmodZmodDef_50 p b I = zmodZmodDef_50 p a I ∨ zmodZmodDef_50 p b I = -zmodZmodDef_50 p a I := by
  have h4 := matrix_linear_ne_zero_lem_414 hS matrix_eq_zero_lem_168 hO
  have hd := matrix_linear_ne_zero_lem_122 hS matrix_eq_zero_lem_168 hO
  simp only [absZmodDef_24] at h
  field_simp at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

private lemma matrix_linear_ne_zero_of_zmod_lem_2 (hW : IsPrimeZmodEqPred4) (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hO : IsAnalyticOrderEqZeroPred)
    (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    zmodZmodDef_50 p ![-a 1, a 0] I = -zmodZmodDef_50 p a I ∧ zmodZmodDef_50 p a I ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := matrix_linear_ne_zero_of_zmod_lem_6 hp ha
  have coeff_ne_zero_of_val_lem : zmodZmodDef_50 p ![-a 1, a 0] I ≠ zmodZmodDef_50 p a I := (hS p _ _ h0 ha h1 h2).1 I
  have h := matrix_linear_eq_of_zmod_lem_24 hW 1 a I
  rw [show ModularGroup.S • I = I by rw [modular_S_smul]; ext; simp, matrix_lt_of_zmod_lem] at h
  have e := (matrix_linear_eq_of_zmod_lem_88 hS matrix_eq_zero_lem_168 hO h).resolve_left coeff_ne_zero_of_val_lem
  exact ⟨e, fun h => coeff_ne_zero_of_val_lem (by rw [e, h, neg_zero])⟩

private lemma matrix_linear_eq_of_zmod_lem_168 (hW : IsPrimeZmodEqPred4) (hS : IsPrimeZmodExistsPred22)
    (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hO : IsAnalyticOrderEqZeroPred) (hp : 1000 ≤ p) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : absZmodDef_24 1 p b I = absZmodDef_24 1 p a I) :
    ∃ n : Fin 4, b = (matrixMatrixDef_6 p ^ n.val).mulVec a := by
  have h3 : matrixMatrixDef_6 p ^ 3 = -matrixMatrixDef_6 p := by rw [pow_succ, matrix_zmod_ne_zero_lem_6, neg_one_mul]
  rcases matrix_linear_eq_of_zmod_lem_88 hS matrix_eq_zero_lem_168 hO h with hx | hx
  · rcases matrix_linear_eq_of_zmod_lem_48 hS ha hb hx.symm with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨2, by simp [e, matrix_zmod_ne_zero_lem_6, Matrix.neg_mulVec]⟩
  · rcases matrix_linear_eq_of_zmod_lem_48 hS (matrix_linear_ne_zero_of_zmod_lem_6 hp ha).1 hb
      (by rw [(matrix_linear_ne_zero_of_zmod_lem_2 hW hS matrix_eq_zero_lem_168 hO hp ha).1, hx]) with e | e
    · exact ⟨1, by rw [e, Fin.val_one, pow_one, matrix_lt_of_zmod_lem]⟩
    · exact ⟨3, by
        rw [e, show ((3 : Fin 4) : ℕ) = 3 from rfl, h3, Matrix.neg_mulVec, matrix_lt_of_zmod_lem]⟩

private lemma matrix_linear_eq_of_matrix_zmod_lem_12 (hp : 1000 ≤ p) {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ n : Fin 4, M.mulVec a = (matrixMatrixDef_6 p ^ n.val).mulVec a) :
    ∃ n : ℕ, M = matrixMatrixDef_6 p ^ n := by
  have coeff_ne_zero_of_val_lem : ∀ t : ZMod p, (![1, t] : Fin 2 → ZMod p) ≠ 0 := fun t e => by
    simpa using congrFun e 0
  choose n hn using fun t => h _ (coeff_ne_zero_of_val_lem t)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt n
    (by rw [ZMod.card, Fintype.card_fin]; omega)
  refine ⟨n s, ?_⟩
  have hs := hn s
  have ht := hn t
  rw [← e] at ht
  generalize matrixMatrixDef_6 p ^ (n s).val = U at hs ht
  have artin_galois_le_lem_3434 : ∀ i, M i 1 = U i 1 ∧ M i 0 = U i 0 := fun i => by
    have e1 := congrFun hs i
    have e2 := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e1 e2
    have matrix_linear_eq_lem_9940 : M i 1 = U i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination e1 - e2)
    exact ⟨matrix_linear_eq_lem_9940, by linear_combination e1 - s * matrix_linear_eq_lem_9940⟩
  ext i j
  fin_cases j
  exacts [(artin_galois_le_lem_3434 i).2, (artin_galois_le_lem_3434 i).1]

private lemma matrix_linear_eq_of_zmod_lem_16 (hE : IsPrimeZmodExistsPred2) (k : Fin 3) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : AnalyticAt ℂ (fun z => absZmodDef_24 k p a (ofComplex z)) Complex.I := by
  obtain ⟨β, -, hβ, -⟩ := hE k p a ha
  have hm : (abelianHeightsDef_274 k p : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h1 := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp))
  have h2 : (fun z => absZmodDef_24 k p a (ofComplex z)) = fun z => (abelianHeightsDef_274 k p : ℂ)⁻¹ *
      ((fun τ => abelianHeightsDef_274 k p * absZmodDef_24 k p a τ) ∘ ofComplex) z := by
    funext z
    simp [hm]
  rw [h2]
  exact analyticAt_const.mul h1

private lemma zmod_eq_lem_12 : ofComplex Complex.I = I := ofComplex_apply I

private noncomputable def IsDerivZmodZmodNeZeroPred (a : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => absZmodDef_24 0 p a (ofComplex z)) Complex.I

private lemma matrix_linear_ne_zero_of_zmod_lem (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hS : IsPrimeZmodExistsPred22)
    (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hR : IsPrimeZmodEqPred12) (hO : IsAnalyticOrderEqZeroPred) (hp : 1000 ≤ p) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : IsDerivZmodZmodNeZeroPred a ≠ 0 := by
  intro h
  have h0 := matrix_linear_eq_of_zmod_lem_16 hE 0 ha
  have h1 := matrix_linear_eq_of_zmod_lem_16 hE 1 ha
  have hj : analyticOrderAt (fun z : ℂ => discrMatrixDef (ofComplex z) - 1728) Complex.I = 2 := by
    simpa [matrix_linear_eq_lem_4524 hS matrix_eq_zero_lem_168 hO] using hO I
  have h_ne_hyp_46 : AnalyticAt ℂ (fun z : ℂ => discrMatrixDef (ofComplex z) - 1728) Complex.I :=
    (analyticOrderAt_ne_zero.1 (by rw [hj]; norm_num)).1
  have h_eq_hyp_1652 : analyticOrderAt (fun z => absZmodDef_24 1 p a (ofComplex z)) Complex.I = 0 := by
    rw [h1.analyticOrderAt_eq_zero, zmod_eq_lem_12]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (matrix_linear_ne_zero_lem_414 hS matrix_eq_zero_lem_168 hO))
      (pow_ne_zero _ (matrix_linear_ne_zero_of_zmod_lem_2 hW hS matrix_eq_zero_lem_168 hO hp ha).2)) (matrix_linear_ne_zero_lem_122 hS matrix_eq_zero_lem_168 hO)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => absZmodDef_24 0 p a (ofComplex z)) Complex.I := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, zmod_eq_lem_12, zmod_ne_zero_lem_10]
    · rw [iteratedDeriv_one]
      exact h
  have e : (fun z => absZmodDef_24 0 p a (ofComplex z)) * (fun z => absZmodDef_24 0 p a (ofComplex z)) =
      (fun z : ℂ => discrMatrixDef (ofComplex z) - 1728) * fun z => absZmodDef_24 1 p a (ofComplex z) := by
    funext z
    simpa [sq] using (hR p a (ofComplex z)).1
  have e2 := congrArg (analyticOrderAt · Complex.I) e
  simp only [analyticOrderAt_mul h0 h0, analyticOrderAt_mul h_ne_hyp_46 h1, hj, h_eq_hyp_1652] at e2
  have h3 := add_le_add h2 h2
  rw [e2] at h3
  exact absurd h3 (by decide)

private lemma matrix_linear_eq_of_zmod_lem_130 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : IsDerivZmodZmodNeZeroPred ((matrixMatrixDef_6 p).mulVec a) = -IsDerivZmodZmodNeZeroPred a := by
  have hb : (matrixMatrixDef_6 p).mulVec a ≠ 0 := by
    rw [matrix_lt_of_zmod_lem]
    exact (matrix_linear_ne_zero_of_zmod_lem_6 hp ha).1
  have hI : (-Complex.I)⁻¹ = Complex.I := by simp
  have hinv : HasDerivAt (fun z : ℂ => (-z)⁻¹) (-1) Complex.I := by
    convert (hasDerivAt_neg Complex.I).inv (neg_ne_zero.2 Complex.I_ne_zero) using 1
    simp
  have hd := (matrix_linear_eq_of_zmod_lem_16 hE 0 hb).differentiableAt.hasDerivAt
  rw [← hI] at hd
  have hc := hd.comp Complex.I hinv
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z => absZmodDef_24 0 p a (ofComplex z)) =ᶠ[nhds Complex.I]
      (fun z => absZmodDef_24 0 p ((matrixMatrixDef_6 p).mulVec a) (ofComplex z)) ∘ fun z : ℂ => (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp)] with z hz
    rw [← matrix_linear_eq_of_zmod_lem_24 hW, ofComplex_apply_of_im_pos hz, modular_S_smul,
      Function.comp_apply, ← ofComplex_apply (UpperHalfPlane.mk _ _)]
  rw [IsDerivZmodZmodNeZeroPred, IsDerivZmodZmodNeZeroPred, (hc.congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12).deriv, hI]
  ring

private lemma matrix_linear_ne_zero_of_zmod_lem_4 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (n : ℕ) : (matrixMatrixDef_6 p ^ n).mulVec a ≠ 0 ∧
      IsDerivZmodZmodNeZeroPred ((matrixMatrixDef_6 p ^ n).mulVec a) = (-1) ^ n * IsDerivZmodZmodNeZeroPred a := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, matrix_linear_eq_of_zmod_lem_130 hW hE hp ih.1, ih.2,
      matrix_lt_of_zmod_lem]
    exact ⟨(matrix_linear_ne_zero_of_zmod_lem_6 hp ih.1).1, by ring⟩

private noncomputable def zmodDef_320 (h : GL (Fin 2) (ZMod p)) (τ : ℍ)
    (core_arithmetic_iff_lem_206 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) : ℂ :=
  absZmodDef_24 core_arithmetic_iff_lem_206.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec core_arithmetic_iff_lem_206.2.1) τ

private noncomputable def matrixZmodMatrixDef_22 (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
  matrixZmodDef_2 fun Y => w (Y * (h⁻¹ : GL (Fin 2) (ZMod p)))

private lemma mvpoly_poly_sum_eq_lem_18 (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    ∑ Y₀, w Y₀ * mvpolyPolyDef_270 f Y₀ 0 X τ =
      ∑ h, matrixZmodMatrixDef_22 w h X * MvPolynomial.aeval (zmodDef_320 h τ) f := by
  have key : ∀ Y, ∑ Y₀, w Y₀ * mvpolyPolyDef_900 f Y₀ 0 Y τ = ∑ h : GL (Fin 2) (ZMod p),
      w (Y * (h⁻¹ : GL (Fin 2) (ZMod p))) * MvPolynomial.aeval (zmodDef_320 h τ) f := by
    intro Y
    simp only [mvpolyPolyDef_900, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [← Units.mul_inv_eq_iff_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rfl
  calc ∑ Y₀, w Y₀ * mvpolyPolyDef_270 f Y₀ 0 X τ
      = matrixZmodDef_2 (fun Y => ∑ Y₀, w Y₀ * mvpolyPolyDef_900 f Y₀ 0 Y τ) X := by
        simp only [mvpolyPolyDef_270, matrixZmodDef_2, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [key, matrixZmodMatrixDef_22, matrixZmodDef_2, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma mvpoly_poly_submodule_mem_lem_4 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    (fun X τ => ∑ h, matrixZmodMatrixDef_22 w h X * MvPolynomial.eval (zmodDef_320 h τ) g) ∈
      Submodule.span ℂ {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ | CoreArithmeticNs3774 F} := by
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    have e : (fun X τ => ∑ h, matrixZmodMatrixDef_22 w h X *
        MvPolynomial.eval (zmodDef_320 h τ) (MvPolynomial.monomial m a)) =
        a • ∑ Y₀, w Y₀ • mvpolyPolyDef_270 (MvPolynomial.monomial m 1) Y₀ 0 := by
      funext X τ
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mvpoly_poly_sum_eq_lem_18,
        MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Y₀ _ => Submodule.smul_mem _ _
      (Submodule.subset_span (matrix_linear_prop_of_mvpoly_poly_lem_476 hW hE hG _ _ _)))
  | add f g hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    funext X τ
    simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]

open Classical in
private lemma mvpoly_poly_eq_lem_2272 {ι σ : Type*} [Fintype ι] (x : ι → σ → ℂ) (x₀ : σ → ℂ) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (x i) g = if x i = x₀ then 1 else 0 := by
  have h : ∀ i, ∃ g : MvPolynomial σ ℂ, MvPolynomial.eval x₀ g = 1 ∧
      (x i ≠ x₀ → MvPolynomial.eval (x i) g = 0) := by
    intro i
    by_cases hi : x i = x₀
    · exact ⟨1, map_one _, fun h => absurd hi h⟩
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hi
      refine ⟨MvPolynomial.C (x₀ s - x i s)⁻¹ * (MvPolynomial.X s - MvPolynomial.C (x i s)),
        ?_, fun _ => by simp⟩
      simp [sub_ne_zero.2 hs.symm]
  choose g hg using h
  refine ⟨∏ i, g i, fun i => ?_⟩
  rw [map_prod]
  split_ifs with hi
  · simp [hi, fun j => (hg j).1]
  · exact Finset.prod_eq_zero (Finset.mem_univ i) ((hg i).2 hi)

private lemma mvpoly_poly_diff_eq_lem_2 (hE : IsPrimeZmodExistsPred2) (h : GL (Fin 2) (ZMod p))
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    DifferentiableAt ℂ (fun z => MvPolynomial.eval (zmodDef_320 h (ofComplex z)) g) Complex.I := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using hf.fun_add hg
  | mul_X f core_arithmetic_iff_lem_206 hf =>
    simpa [zmodDef_320] using hf.fun_mul
      (matrix_linear_eq_of_zmod_lem_16 hE core_arithmetic_iff_lem_206.1 (matrix_zmod_ne_zero_lem_4 h core_arithmetic_iff_lem_206.2.2)).differentiableAt

private lemma matrix_zmod_eq_lem_24 (hW : IsPrimeZmodEqPred4) (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (hO : IsAnalyticOrderEqZeroPred) (hp : 1000 ≤ p) {h : GL (Fin 2) (ZMod p)}
    (e : zmodDef_320 h I = zmodDef_320 1 I) :
    ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = matrixMatrixDef_6 p ^ n ∧
      ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = matrixMatrixDef_6 p ^ n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = matrixMatrixDef_6 p ^ n :=
    matrix_linear_eq_of_matrix_zmod_lem_12 hp fun a ha =>
      matrix_linear_eq_of_zmod_lem_168 hW hS matrix_eq_zero_lem_168 hO hp ha (matrix_zmod_ne_zero_lem_4 h ha)
        (by simpa [zmodDef_320] using congrFun e (1, ⟨a, ha⟩))
  refine ⟨n, hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  have diff_det_eq_of_matrix_lem_6 := congrArg Matrix.det hn
  rw [Matrix.det_adjugate, Matrix.det_pow] at diff_det_eq_of_matrix_lem_6
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, matrixMatrixDef_6, Matrix.det_fin_two_of,
    mul_zero, mul_one, zero_sub, neg_neg, one_pow] at diff_det_eq_of_matrix_lem_6
  rw [← hn, Matrix.mul_adjugate, diff_det_eq_of_matrix_lem_6, one_smul]

private lemma matrix_linear_eq_of_matrix_zmod_lem_42 {v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} {ε : ℂ}
    (hU : ∀ X, matrixZmodDef_8 v X = ε * v X) {h : GL (Fin 2) (ZMod p)} {n : ℕ}
    (hn : ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = matrixMatrixDef_6 p ^ n)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_22 (matrixZmodDef_2 v) h X = ε ^ n * v X := by
  have matrixLinearDef_1242 : ∀ (c : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Y,
      matrixZmodDef_2 (fun Z => c * f Z) Y = c * matrixZmodDef_2 f Y := by
    intro c f Y
    simp only [matrixZmodDef_2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (m : ℕ) Y,
      matrixZmodDef_2 v (Y * matrixMatrixDef_6 p ^ m) = ε ^ m * matrixZmodDef_2 v Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro Y
      rw [pow_succ, ← Matrix.mul_assoc, matrixMatrixDef_6, ← matrix_linear_eq_of_matrix_zmod_lem_22,
        show matrixZmodDef_8 v = fun Z => ε * v Z from funext hU, matrixLinearDef_1242, ← matrixMatrixDef_6, ih]
      ring
  rw [matrixZmodMatrixDef_22, hn]
  simp only [deriv_coeff_nat_deg_le_lem_6]
  rw [matrixLinearDef_1242, matrix_linear_eq_of_matrix_zmod_lem_2]

theorem matrix_sum_zmod_exists_lem_2 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (hR : IsPrimeZmodEqPred12) (hO : IsAnalyticOrderEqZeroPred) (hp : 1000 ≤ p) (k : ℕ) (hk : k < 2) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (core_arithmetic_eq_lem_15176 : ∀ X, v (-X) = v X) (hU : ∀ X, matrixZmodDef_8 v X = (-1) ^ k * v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ), (∀ i, CoreArithmeticNs3774 (F i)) ∧
      ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = 0) ∧
        iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = v X := by
  classical
  have _ := core_arithmetic_eq_lem_15176
  obtain ⟨g, hg⟩ := mvpoly_poly_eq_lem_2272 (fun h : GL (Fin 2) (ZMod p) => zmodDef_320 h I)
    (zmodDef_320 1 I)
  set T := Finset.univ.filter fun h : GL (Fin 2) (ZMod p) => zmodDef_320 h I = zmodDef_320 1 I
    with hT
  have hN : (T.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp [hT]⟩)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun e => by simpa using congrFun e 0
  have hD := matrix_linear_ne_zero_of_zmod_lem hW hE hS matrix_eq_zero_lem_168 hR hO hp ha
  obtain ⟨n, a, F, hF⟩ := Submodule.mem_span_set'.1 (mvpoly_poly_submodule_mem_lem_4 hW hE hG
    (matrixZmodDef_2 v) (MvPolynomial.C ((T.card : ℂ) * IsDerivZmodZmodNeZeroPred ![(1 : ZMod p), 0] ^ k)⁻¹ *
      MvPolynomial.X (0, ⟨_, ha⟩) ^ k * g))
  refine ⟨n, fun i => (F i).1, a, fun i => (F i).2, fun X => ?_⟩
  have e : (fun z => ∑ i, a i * (F i).1 X (ofComplex z)) = fun z => ∑ h,
      matrixZmodMatrixDef_22 (matrixZmodDef_2 v) h X *
        (((T.card : ℂ) * IsDerivZmodZmodNeZeroPred ![(1 : ZMod p), 0] ^ k)⁻¹ *
          zmodDef_320 h (ofComplex z) (0, ⟨_, ha⟩) ^ k *
            MvPolynomial.eval (zmodDef_320 h (ofComplex z)) g) := by
    funext z
    simpa using congrFun (congrFun hF X) (ofComplex z)
  have hsum : ∀ d : GL (Fin 2) (ZMod p) → ℂ, (∀ h ∈ T, d h = (T.card : ℂ)⁻¹ * v X) →
      ∑ h, d h * MvPolynomial.eval (zmodDef_320 h I) g = v X := by
    intro d hd
    simp only [hg, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e]
  interval_cases k
  · refine ⟨fun l hl => absurd hl (Nat.not_lt_zero l), ?_⟩
    simp only [iteratedDeriv_zero, zmod_eq_lem_12, ← mul_assoc]
    refine hsum _ fun h hh => ?_
    obtain ⟨m, -, hm⟩ := matrix_zmod_eq_lem_24 hW hS matrix_eq_zero_lem_168 hO hp (Finset.mem_filter.1 hh).2
    rw [matrix_linear_eq_of_matrix_zmod_lem_42 hU hm]
    simp [mul_comm]
  · refine ⟨fun l hl => ?_, ?_⟩
    · obtain rfl : l = 0 := by omega
      simp [zmod_eq_lem_12, zmodDef_320,   zmod_ne_zero_lem_10]
    · have diff_deriv_eq_lem_12 := HasDerivAt.fun_sum (u := Finset.univ) fun (h : GL (Fin 2) (ZMod p)) _ =>
        ((((matrix_linear_eq_of_zmod_lem_16 hE 0
          (matrix_zmod_ne_zero_lem_4 h ha)).differentiableAt.hasDerivAt.const_mul
            ((T.card : ℂ) * IsDerivZmodZmodNeZeroPred ![(1 : ZMod p), 0])⁻¹).mul
          (mvpoly_poly_diff_eq_lem_2 hE h g).hasDerivAt).const_mul
            (matrixZmodMatrixDef_22 (matrixZmodDef_2 v) h X))
      simp only [iteratedDeriv_one, pow_one]
      refine diff_deriv_eq_lem_12.deriv.trans ?_
      simp only [zmod_eq_lem_12, zmod_ne_zero_lem_10, mul_zero, zero_mul, add_zero, ← mul_assoc]
      refine hsum _ fun h hh => ?_
      obtain ⟨m, hm', hm⟩ :=
        matrix_zmod_eq_lem_24 hW hS matrix_eq_zero_lem_168 hO hp (Finset.mem_filter.1 hh).2
      rw [matrix_linear_eq_of_matrix_zmod_lem_42 hU hm, hm', ← IsDerivZmodZmodNeZeroPred,
        (matrix_linear_ne_zero_of_zmod_lem_4 hW hE hp ha m).2]
      have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [pow_one]
      field_simp
      rw [hsq]
      ring

end Corollaries
