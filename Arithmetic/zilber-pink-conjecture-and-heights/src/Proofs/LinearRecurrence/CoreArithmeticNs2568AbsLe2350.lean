import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
section h_step_hyp_57140
variable {K : Type} [Field K] (v : Val K)

theorem abs_le_lem_2350 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.sum_le_lem_288 _ _).trans (max_le ih (by simp))

theorem det_abs_le_lem (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using abs_le_lem_2350 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast abs_le_lem_2350 v (k + 1)

variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem det_le_lem_36 : v.ν (matrix_linear_mem_lem_2370 L K).det ≤ 1 := by
  have e : (matrix_linear_mem_lem_2370 L K).det = (((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : K) := (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm
  rw [e]; exact det_abs_le_lem v _

theorem linear_recurrence_le_lem_80 {c : ℕ} {b : ℝ} (ok : ConvexMeasureSitesNs2 L v c b) : 1 ≤ b ∧ ∀ k : ℕ, k ≤ 2 * c → 1 ≤ b * v.ν (k.factorial : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := det_le_lem_36 v L
  have f := abs_le_lem_2350 v (2 * c).factorial
  have a0 := v.ν.nonneg (matrix_linear_mem_lem_2370 L K).det
  have linear_recurrence_eq_lem_96 := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg linear_recurrence_eq_lem_96 a0]
  refine ⟨?_, fun k hk => ?_⟩
  · nlinarith [mul_le_mul f a a0 zero_le_one]
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have e : ((2 * c).factorial : K) = (k.factorial : K) * (q : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hq
    have hle : v.ν ((2 * c).factorial : K) ≤ v.ν (k.factorial : K) := by
      rw [e, map_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le_lem_2350 v q) (v.ν.nonneg _)).trans (mul_one _).le
    nlinarith [mul_le_mul_of_nonneg_right hle a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (k.factorial : K))]

theorem matrix_le_lem_82 {r : ℝ} {x : IsPolynomialRingsEqPred490 n K} (abelianHeightsDef_526 : 0 ≤ r) (hx : ConvexMeasureSitesNs v r x) : MatrixLinearNs2280 v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact sum_le_lem_10 _ abelianHeightsDef_526 fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (det_abs_le_lem v _) (v.ν.nonneg _) abelianHeightsDef_526).trans (mul_one r).le

variable {v} in
theorem linear_recurrence_le_lem_28 {r s : ℝ} {A : CoreArithmeticNs1920 n K} (a : MatrixLinearNs2280 v r A) (h : r ≤ s) : MatrixLinearNs2280 v s A := fun p q => (a p q).trans h

variable {v} in
theorem abs_le_lem_1276 {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) {A : CoreArithmeticNs1920 n K} (a : MatrixLinearNs2280 v r A) (k : ℕ) : MatrixLinearNs2280 v (r ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using (mvpoly_poly_matrix_le_lem_16 : MatrixLinearNs2280 v 1 (1 : CoreArithmeticNs1920 n K))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul a (pow_nonneg abelianHeightsDef_526 _) abelianHeightsDef_526

variable [CharZero K]

variable {v} in
theorem linear_recurrence_prop_lem_60 {s t : ℝ} {q : ℚ} (hq : v.ν (q : K) ≤ s) (s0 : 0 ≤ s) {A : CoreArithmeticNs1920 n K} (a : MatrixLinearNs2280 v t A) :
    MatrixLinearNs2280 v (s * t) (q • A) := fun p p' => by
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  exact mul_le_mul hq (a p p') (v.ν.nonneg _) s0

theorem linear_recurrence_eq_zero_lem_46 {A : CoreArithmeticNs1920 n K} (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at this

theorem linear_recurrence_eq_lem_1006 {A w : CoreArithmeticNs1920 n K} (hA : IsNilpotent A) (hc : Commute w A) : Commute w (IsNilpotent.exp A) := by
  rw [IsNilpotent.exp_eq_sum (linear_recurrence_eq_zero_lem_46 hA)]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

end h_step_hyp_57140

section h_step_hyp_1946
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K]

def LinearRecurrenceStruct8 {n : ℕ} (_ : MatrixMatrixSumStruct n) (K : Type) : Type := IsPolynomialRingsEqPred490 n K

instance h_step_hyp_63282 : AddCommGroup (LinearRecurrenceStruct8 L K) := inferInstanceAs (AddCommGroup (IsPolynomialRingsEqPred490 n K))

instance h_step_hyp_50734 : LieRing (LinearRecurrenceStruct8 L K) :=
  { (inferInstance : AddCommGroup (LinearRecurrenceStruct8 L K)) with
    bracket := fun x y => (ad L K x *ᵥ y : IsPolynomialRingsEqPred490 n K)
    add_lie := fun x y z => (congrArg (· *ᵥ (id z : IsPolynomialRingsEqPred490 n K)) (PureShimura.L.matrix_linear_eq_lem_7480 (L := L) (id x : IsPolynomialRingsEqPred490 n K) (id y))).trans
      (add_mulVec _ _ _)
    lie_add := fun x y z => mulVec_add (ad L K x) (id y : IsPolynomialRingsEqPred490 n K) (id z)
    lie_self := fun x => PureShimura.L.matrix_linear_eq_zero_lem_986 (L := L) x
    leibniz_lie := fun x y z => PureShimura.L.matrix_linear_eq_lem_128 (L := L) x y z }

instance h_step_hyp_11324 : Module K (LinearRecurrenceStruct8 L K) := inferInstanceAs (Module K (IsPolynomialRingsEqPred490 n K))
instance h_step_hyp_41586 : LieAlgebra K (LinearRecurrenceStruct8 L K) where
  lie_smul := fun t x y => Matrix.mulVec_smul (ad L K x) t (id y : IsPolynomialRingsEqPred490 n K)
instance h_step_hyp_54102 : Module ℚ (LinearRecurrenceStruct8 L K) := inferInstanceAs (Module ℚ (IsPolynomialRingsEqPred490 n K))

variable {L K}

theorem linear_recurrence_eq_lem_150 {y : IsPolynomialRingsEqPred490 n K} (hy : IsNilpotent (ad L K y)) : PureShimura.L.MatrixLinearNs2814 L (IsNilpotent.exp (ad L K y)) := by
  let D := LieDerivation.ad K (LinearRecurrenceStruct8 L K) (y : LinearRecurrenceStruct8 L K)
  have e : ∀ z : IsPolynomialRingsEqPred490 n K, (D : Module.End K (LinearRecurrenceStruct8 L K)) z = ad L K y *ᵥ z := fun z => by
    first
    | exact (LieDerivation.ad_apply_apply K (LinearRecurrenceStruct8 L K) y z).trans rfl
    | (rw [LieDerivation.coeFn_coe]; exact (LieDerivation.ad_apply_apply K (LinearRecurrenceStruct8 L K) y z).trans rfl)
    | (simp only [D, LieDerivation.coeFn_coe, LieDerivation.ad_apply_apply]; rfl)
  have hp : ∀ (k : ℕ) (z : IsPolynomialRingsEqPred490 n K), ((D : Module.End K (LinearRecurrenceStruct8 L K)) ^ k) z = (ad L K y ^ k) *ᵥ z := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ k ih => intro z; rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; exact e _
  have hD : IsNilpotent (D : Module.End K (LinearRecurrenceStruct8 L K)) := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, LinearMap.ext fun (z : IsPolynomialRingsEqPred490 n K) => (hp k z).trans (by rw [hk, zero_mulVec]; rfl)⟩
  have hk := linear_recurrence_eq_zero_lem_46 hy
  have matrix_linear_eq_lem_5150 : ∀ z : IsPolynomialRingsEqPred490 n K, (IsNilpotent.exp (D : Module.End K (LinearRecurrenceStruct8 L K))) z = IsNilpotent.exp (ad L K y) *ᵥ z := by
    intro z
    have h_eq_hyp_7178 : (D : Module.End K (LinearRecurrenceStruct8 L K)) ^ n = 0 := LinearMap.ext fun (w : IsPolynomialRingsEqPred490 n K) => (hp n w).trans (by rw [hk, zero_mulVec]; rfl)
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum h_eq_hyp_7178, Matrix.sum_mulVec]
    refine (show ∀ (s : Finset ℕ) (F : ℕ → Module.End K (LinearRecurrenceStruct8 L K)), (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z from
      fun s F => by
        first
        | exact LinearMap.sum_apply s F z
        | simp only [LinearMap.coeFn_sum, Finset.sum_apply]) _ _ |>.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, ← hp i z]
    rfl
  intro x
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hx : ∀ w : IsPolynomialRingsEqPred490 n K, (D.exp hD) w = IsNilpotent.exp (ad L K y) *ᵥ w := fun w =>
    (LieDerivation.exp_map_apply D hD w).trans (matrix_linear_eq_lem_5150 w)
  have hl := (D.exp hD).map_lie (@id (LinearRecurrenceStruct8 L K) x) (@id (LinearRecurrenceStruct8 L K) (Pi.single j 1))
  exact (hx (⁅@id (LinearRecurrenceStruct8 L K) x, @id (LinearRecurrenceStruct8 L K) (Pi.single j 1)⁆ : LinearRecurrenceStruct8 L K)).symm.trans
    (hl.trans (congrArg₂ (fun p q : IsPolynomialRingsEqPred490 n K => ad L K p *ᵥ q) (hx x) (hx (Pi.single j 1))))

end h_step_hyp_1946


section h_step_hyp_4542
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]

def linearRecurrenceDef_106 {y : IsPolynomialRingsEqPred490 n K} (hy : IsNilpotent (ad L K y)) : GL (Fin n) K :=
  ⟨IsNilpotent.exp (ad L K y), IsNilpotent.exp (-ad L K y), IsNilpotent.exp_mul_exp_neg_self hy,
    IsNilpotent.exp_neg_mul_exp_self hy⟩

theorem linear_recurrence_mem_lem_106 {y : IsPolynomialRingsEqPred490 n K} (hy : IsNilpotent (ad L K y)) {g : GL (Fin n) K}
    (hg : g.1 = IsNilpotent.exp (ad L K y)) : g ∈ G L K := by
  have hy' : IsNilpotent (ad L K (-y)) := by rw [PureShimura.L.matrix_linear_eq_lem_11984]; exact hy.neg
  have hinv : (g⁻¹ : GL (Fin n) K).1 = IsNilpotent.exp (ad L K (-y)) := by
    rw [PureShimura.L.matrix_linear_eq_lem_11984]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact IsNilpotent.exp_mul_exp_neg_self hy)
  refine Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩⟩
  · show PureShimura.L.MatrixLinearNs2814 L g.1
    rw [hg]; exact linear_recurrence_eq_lem_150 hy
  · show PureShimura.L.MatrixLinearNs2814 L (g⁻¹ : GL (Fin n) K).1
    rw [hinv]; exact linear_recurrence_eq_lem_150 hy'
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hg]; exact linear_recurrence_eq_lem_1006 hy (hw y)
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hinv]; exact linear_recurrence_eq_lem_1006 hy' (hw (-y))

def linearRecurrenceDef_64 (k : GL (Fin n) K) : CoreArithmeticNs1920 n K →+* CoreArithmeticNs1920 n K where
  toFun M := k.1 * M * (k⁻¹ : GL (Fin n) K).1
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' M N := by
    show k.1 * (M * N) * (k⁻¹ : GL (Fin n) K).1 =
      (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1)
    rw [show (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1) =
      k.1 * M * ((k⁻¹ : GL (Fin n) K).1 * k.1) * N * (k⁻¹ : GL (Fin n) K).1 by simp only [mul_assoc],
      Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

end h_step_hyp_4542

theorem linear_recurrence_eq_lem_24 : IsArtinGaloisExistsPred356 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, hf⟩ := linear_recurrence_le_lem_80 v L ok
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact linear_recurrence_mem_lem_106 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have matrix_det_le_of_cont_lem : ad L K (k.1 *ᵥ y) = linearRecurrenceDef_64 k (ad L K y) := hk.matrix_linear_eq_lem_11628 k.mul_inv y
    refine ⟨by rw [matrix_det_le_of_cont_lem]; exact hn.map (linearRecurrenceDef_64 k), ?_⟩
    rw [matrix_det_le_of_cont_lem, ← IsNilpotent.map_exp hn (linearRecurrenceDef_64 k), ← hg]
    rfl
  · intro y hy
    refine ⟨linearRecurrenceDef_106 hy, ⟨hy, rfl⟩, ⟨by rw [PureShimura.L.matrix_linear_eq_lem_11984]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [PureShimura.L.matrix_linear_eq_lem_11984]
    intro r abelianHeightsDef_526 IsCoreArithmeticEqPred2272 hr
    have hA := matrix_le_lem_82 v L abelianHeightsDef_526 hr
    show MatrixLinearNs2280 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (linear_recurrence_eq_zero_lem_46 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (MatrixLinearNs2280 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg matrix_linear_eq_lem_4104 c) abelianHeightsDef_526) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine linear_recurrence_le_lem_28 (linear_recurrence_prop_lem_60 hq matrix_linear_eq_lem_4104 (abs_le_lem_1276 abelianHeightsDef_526 hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ abelianHeightsDef_526 IsCoreArithmeticEqPred2272 i) matrix_linear_eq_lem_4104) abelianHeightsDef_526
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 hi') abelianHeightsDef_526

end PureShimura.CoreArithmeticNs2568
