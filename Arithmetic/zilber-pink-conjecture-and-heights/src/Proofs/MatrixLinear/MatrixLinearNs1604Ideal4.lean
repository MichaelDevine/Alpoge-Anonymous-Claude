import Proofs.MatrixLinear.EAlgClosureLoc10
import Proofs.MatrixLinear.MatrixLinearNs1720ConvexMeasure642
import Proofs.MatrixLinear.LMatrixLinearSubmodule
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.MatrixLinearNs1604
open Matrix Filter Topology PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106)
variable {n : ℕ} {L : MatrixMatrixSumStruct n}

theorem idealDef_4 (A : CoreArithmeticNs1920 n ℤ) (m : ℕ) : ∃ C : CoreArithmeticNs1920 n ℤ, (1 + (3 : ℤ) • A) ^ m - 1 = ((m : ℤ) • 1 + (3 : ℤ) • C) * ((3 : ℤ) • A) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, e⟩ := ih
    refine ⟨C + ((m : ℤ) • 1 + (3 : ℤ) • C) * A, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq e]
    simp only [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, smul_add, add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

theorem polynomial_rings_le_lem_6 (C : CoreArithmeticNs1920 n ℤ) {m : ℕ} (h : ¬ 3 ∣ m) : (((m : ℤ) • 1 + (3 : ℤ) • C : CoreArithmeticNs1920 n ℤ)).det ≠ 0 := fun e => by
  have e1 := (Int.castRingHom (ZMod 3)).map_det ((m : ℤ) • 1 + (3 : ℤ) • C : CoreArithmeticNs1920 n ℤ)
  have e2 : (Int.castRingHom (ZMod 3)).mapMatrix ((m : ℤ) • 1 + (3 : ℤ) • C : CoreArithmeticNs1920 n ℤ) = (m : ZMod 3) • 1 := by
    rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3) 3,
      show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_smul, add_zero, Int.cast_natCast]
  rw [e, map_zero, e2, det_smul, det_one, mul_one] at e1
  exact h ((ZMod.natCast_eq_zero_iff m 3).1 (h_step_hyp_19864 e1.symm))
where h_step_hyp_19864 {x : ZMod 3} {k : ℕ} (h : x ^ k = 0) : x = 0 := eq_zero_of_pow_eq_zero h

variable {K : Type} [Field K] [CharZero K]

theorem witt_subspace_eq_lem_2272 (S T : CoreArithmeticNs1920 n ℤ) (h : S.det ≠ 0) (b : IsPolynomialRingsEqPred490 n K) (e : (Int.castRingHom K).mapMatrix (S * T) *ᵥ b = 0) :
    (Int.castRingHom K).mapMatrix T *ᵥ b = 0 := by
  rw [map_mul, ← mulVec_mulVec] at e
  refine eq_zero_of_mulVec_eq_zero ?_ e
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.2 h

theorem core_arithmetic_exists_lem_600 (b : IsPolynomialRingsEqPred490 n K) (m : ℕ) : m ≠ 0 → ∀ A : CoreArithmeticNs1920 n ℤ, (Int.castRingHom K).mapMatrix ((1 + (3 : ℤ) • A) ^ m - 1) *ᵥ b = 0 →
    (Int.castRingHom K).mapMatrix ((3 : ℤ) • A) *ᵥ b = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 A e
    by_cases h : 3 ∣ m
    · obtain ⟨m, rfl⟩ := h
      have matrix_linear_eq_lem_9940 : (1 + (3 : ℤ) • A) ^ 3 = 1 + (3 : ℤ) • ((((1 : ℕ) : ℤ) • 1 + (3 : ℤ) • (A + A * A)) * ((3 : ℤ) • A)) := by
        simp only [pow_succ, pow_zero, Nat.cast_one, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
        module
      rw [pow_mul, matrix_linear_eq_lem_9940] at e
      have matrix_linear_eq_lem_662 := ih m (by omega) (by omega) _ e
      rw [map_zsmul, smul_mulVec, ← Int.cast_smul_eq_zsmul K, smul_eq_zero_iff_right (by norm_num)] at matrix_linear_eq_lem_662
      exact witt_subspace_eq_lem_2272 _ _ (polynomial_rings_le_lem_6 _ (by norm_num)) b matrix_linear_eq_lem_662
    · obtain ⟨C, e1⟩ := idealDef_4 A m
      rw [e1] at e
      exact witt_subspace_eq_lem_2272 _ _ (polynomial_rings_le_lem_6 C h) b e

def MatrixLinearNs898 (V : Set (IsPolynomialRingsEqPred490 n K)) (V' : Submodule K (IsPolynomialRingsEqPred490 n K)) : Submodule K (CoreArithmeticNs1920 n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V'}
  add_mem' h h' x m := by rw [add_mulVec]; exact V'.add_mem (h x m) (h' x m)
  zero_mem' x _ := by rw [zero_mulVec]; exact V'.zero_mem
  smul_mem' c _ h x m := by rw [smul_mulVec]; exact V'.smul_mem c (h x m)

theorem matrix_eventually_lem_2 (γ : matrixLinearDef_768 n) : (matrixMatrixDef_106 γ.1).map (Rat.cast : ℚ → K) = artinGaloisDef_1108 K γ := by
  ext i j; simp [matrixMatrixDef_106]

theorem matrix_linear_mem_lem_1954 {Γ : Subgroup (matrixLinearDef_768 n)} (h : ∀ x, ad L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = matrixMatrixDef_106 γ.1 - 1})
    (S : Submodule K (CoreArithmeticNs1920 n K)) (hS : ∀ γ ∈ Γ, artinGaloisDef_1108 K γ - 1 ∈ S) (y : IsPolynomialRingsEqPred490 n K) : ad L K y ∈ S := by
  have k : ∀ A ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = matrixMatrixDef_106 γ.1 - 1}, (Rat.castHom K).mapMatrix A ∈ S := fun A m => by
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨γ, m, rfl⟩ := m
      rw [map_sub, map_one]
      have := hS γ m
      rwa [← matrix_eventually_lem_2] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul c A _ a =>
      have : (Rat.castHom K).mapMatrix (c • A) = (c : K) • (Rat.castHom K).mapMatrix A := by ext i j; simp
      rw [this]; exact S.smul_mem _ a
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  convert k _ (h (Pi.single i 1)) using 1
  ext p q
  simp [ad, Matrix.sum_apply, Pi.single_apply]

variable {l : ℕ} [Fact l.Prime]

theorem deriv_sum_eq_of_coeff_lem {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (X : CoreArithmeticNs1920 n ℚ_[l]) (t : ℕ → ℚ_[l]) (a : ℕ → CoreArithmeticNs1920 n ℚ_[l])
    (h : ∀ i, t i ≠ 0 ∧ MatrixLinearNs2814 L (1 + t i • a i)) (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 X)) :
    ∃ y, X = ad L ℚ_[l] y := by
  refine matrix_linear_exists_of_matrix_lem_38 matrix_eq_zero_lem_168 fun x => ?_
  have c0 : Continuous (ad L ℚ_[l]) := (matrixDef_478 L ℚ_[l]).continuous_on_pi
  have c1 : Continuous fun A : CoreArithmeticNs1920 n ℚ_[l] => ad L ℚ_[l] (A *ᵥ x) := c0.comp (continuous_id.matrix_mulVec continuous_const)
  have t1 := (c1.tendsto X).comp ha
  have t2 := ((ha.mul_const (ad L ℚ_[l] x)).sub (ha.const_mul (ad L ℚ_[l] x))).sub (ht.smul (t1.mul ha))
  rw [zero_smul, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  refine smul_right_injective _ (h i).1 ?_
  have e := (h i).2 x
  simp only [add_mulVec, one_mulVec, smul_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm] at e
  simp only [Function.comp]
  linear_combination (norm := module) e

open MatrixLinearNs1720

variable (l) in
def mvpolyPolySumDef (Γ : Subgroup (matrixLinearDef_768 n)) : Submonoid (CoreArithmeticNs1920 n ℚ_[l]) where
  carrier := {g | ∃ γ ∈ Γ, g = artinGaloisDef_1108 ℚ_[l] γ}
  one_mem' := ⟨1, Γ.one_mem, matrix_eq_lem_1670.symm⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨δ, m', rfl⟩
    exact ⟨_, Γ.mul_mem m m', (matrix_eq_lem_940 γ δ).symm⟩

theorem matrix_linear_eq_lem_7152 (Γ : Subgroup (matrixLinearDef_768 n)) : AbelianHeightsNs314 (mvpolyPolySumDef l Γ) := by
  rintro _ ⟨γ, m, rfl⟩
  exact ⟨(norm_le_lem_1184 zero_le_one).2 fun i j => Padic.norm_int_le_one _, _, ⟨_, Γ.inv_mem m, rfl⟩, matrix_linear_eq_lem_8980 γ⟩

theorem val_lt_lem_294 : IsMatrixLinearExistsPred80 := by
  intro D l _ Γ le sp
  have artinGaloisDef_260 : ∀ γ ∈ Γ, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ MatrixLinearNs774 3 γ.1 1 := fun γ m => ((card_abs_eq_lem_4 D 3).1 γ).1 (le m)
  have hm : ∀ g ∈ mvpolyPolySumDef l Γ, MatrixLinearNs2814 D.L g := by
    rintro _ ⟨γ, m, rfl⟩
    exact matrix_linear_eq_lem_11240 (artinGaloisDef_260 γ m).1
  have IsMvpolyPolyCardExistsPred10 := matrix_linear_eq_lem_7152 (l := l) Γ
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 D.n ℚ_[l]), ∀ x, x ∈ W ↔ MatrixLinearNs1736 l (mvpolyPolySumDef l Γ) (ad D.L ℚ_[l] x) :=
    ⟨(deriv_sum_eq_zero_lem l (mvpolyPolySumDef l Γ)).comap (matrixDef_478 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] y ∈ MatrixLinearNs898 (W : Set (IsPolynomialRingsEqPred490 D.n ℚ_[l])) W := matrix_linear_mem_lem_1954 sp _ fun γ m x IsMatrixLinearLePred76 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 ?_) IsMatrixLinearLePred76
    rw [matrix_linear_eq_lem_7176 (artinGaloisDef_260 γ m).1]
    exact ((hW x).1 IsMatrixLinearLePred76).conj IsMvpolyPolyCardExistsPred10 ⟨γ, m, rfl⟩ ⟨_, Γ.inv_mem m, rfl⟩ (matrix_linear_eq_lem_8980 γ).1
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o W, b = 0 := fun b coreArithmeticDef_2492 => by
    have linear_recurrence_eq_lem_486 : ∀ w ∈ W, ad D.L ℚ_[l] w *ᵥ b = 0 := fun w submodule_eq_lem_196 =>
      eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 (R := ℚ_[l]) D.mem) (funext fun i => by
        have e := matrix_eq_lem_1636 (L := D.L) w (Pi.single i 1) b
        rw [matrix_eq_lem_1910, neg_dotProduct, (matrix_linear_le_lem_2040 W b).1 coreArithmeticDef_2492 _ (id _ w submodule_eq_lem_196), neg_inj] at e
        simpa using e.symm)
    have linear_recurrence_eq_lem_500 : ∀ y, ad D.L ℚ_[l] y ∈ MatrixLinearNs898 {b} ⊥ := matrix_linear_mem_lem_1954 sp _ fun γ m x IsMatrixLinearLePred76 => by
      obtain rfl : x = b := IsMatrixLinearLePred76
      obtain ⟨j, ideal_zmod_eventually_lem, sum_eq_lem_1946⟩ := tensorPower IsMvpolyPolyCardExistsPred10 ⟨γ, m, rfl⟩ (pow_pos (abelianHeightsDef_526 (l := l)) 2)
      obtain ⟨a, X, a1, a2, a3⟩ := matrixLinearDef_900 (l := l) sum_eq_lem_1946.le
      have matrix_eq_lem_2602 : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ mvpolyPolySumDef l Γ := fun k => by
        rw [a1]; exact pow_mem (pow_mem (show artinGaloisDef_1108 ℚ_[l] γ ∈ mvpolyPolySumDef l Γ from ⟨γ, m, rfl⟩) j) _
      obtain ⟨w, rfl⟩ := deriv_sum_eq_of_coeff_lem D.mem X _ a (fun k => ⟨pow_ne_zero k convexMeasureDef_642, hm _ (matrix_eq_lem_2602 k)⟩) core_arithmetic_ne_zero_lem_778 a2
      have e1 := a3 (of fun i _ => x i) (Matrix.ext fun i _ => congrFun (linear_recurrence_eq_lem_486 w ((hW w).2 (MatrixLinearNs1736.matrix_linear_eq_of_tendsto_lem_18 matrix_eq_lem_2602 a2))) i)
      have e2 : (artinGaloisDef_1108 ℚ_[l] γ ^ j - 1) *ᵥ x = 0 := funext fun i => congrFun (congrFun e1 i) i
      choose A hA using (artinGaloisDef_260 γ m).2
      have matrix_linear_eq_lem_9940 : γ.1 - 1 = (3 : ℤ) • (of A : CoreArithmeticNs1920 D.n ℤ) := Matrix.ext fun p q => hA p q
      have matrix_linear_eq_lem_662 := core_arithmetic_exists_lem_600 x j ideal_zmod_eventually_lem.ne' (of A) (by rw [← matrix_linear_eq_lem_9940, add_sub_cancel, map_sub, map_pow, map_one]; exact e2)
      rw [← matrix_linear_eq_lem_9940, map_sub, map_one] at matrix_linear_eq_lem_662
      exact matrix_linear_eq_lem_662
    refine matrix_linear_eq_zero_lem_210 D.mem (mvpoly_poly_coeff_eq_lem_76 fun u v => ?_)
    rw [matrix_eq_lem_1910, show ad D.L ℚ_[l] v *ᵥ b = 0 from linear_recurrence_eq_lem_500 v b rfl, neg_zero, zero_mulVec]
  have al : ∀ y, y ∈ W := fun y => by
    rw [← polynomial_rings_le_lem_1078 W, matrix_linear_le_lem_2040]
    intro x IsMatrixLinearLePred76
    rw [z x IsMatrixLinearLePred76, zero_dotProduct]
  obtain ⟨ε, e0, h⟩ := MatrixLinearNs1720.val_lt_lem_294 (l := l) IsMvpolyPolyCardExistsPred10 {g | MatrixLinearNs2814 D.L g} (fun g m x IsMatrixLinearLePred76 => (hm g m).mul IsMatrixLinearLePred76) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := deriv_sum_eq_of_coeff_lem D.mem X t a h1 h2 h3
    exact (hW y).1 (al y)
  refine ⟨ε, e0, fun g complex_analytic_eq_lem_432 d ε' e' => ?_⟩
  obtain ⟨_, ⟨γ, m, rfl⟩, d'⟩ := h g complex_analytic_eq_lem_432.2 ((matrix_norm_iff_lem e0).2 d).le ε' e'
  refine ⟨γ, m, ?_⟩
  rw [core_arithmetic_eq_lem_218, matrix_eventually_lem_2]
  exact (matrix_norm_iff_lem e').1 d'

end PureShimura.E.MatrixLinearNs1604
