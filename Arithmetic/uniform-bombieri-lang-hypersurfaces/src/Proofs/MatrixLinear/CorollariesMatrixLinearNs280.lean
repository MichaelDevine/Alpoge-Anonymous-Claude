module
public import Proofs.PolynomialRings.CorollariesDetEqMatrix
public import Proofs.CoreArithmetic.CorollariesNormLtPred6
public import Proofs.CoreArithmetic.CorollariesCoeffNormEq
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart3

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def MatrixLinearNs280 (σ : ℂ ≃+* ℂ) (f g : ℍ → ℂ) : Prop :=
  ∃ (A D : ℕ) (φ : PowerSeries ℂ), 0 < D ∧
    (∀ n, (D : ℂ) * PowerSeries.coeff n φ ∈ matrixZmodPrimeDef p) ∧
    CoreArithmeticNs868 p A f φ ∧ CoreArithmeticNs868 p A g (PowerSeries.map (σ : ℂ →+* ℂ) φ)

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_2752 (c : ℂ) : CoreArithmeticNs868 p 0 (fun _ => c) (PowerSeries.C c) := by
  intro τ
  rw [pow_zero, one_mul]
  convert hasSum_single (f := fun n =>
    PowerSeries.coeff n (PowerSeries.C c) * Function.Periodic.qParam p τ ^ n) 0
    (fun n hn => by simp [PowerSeries.coeff_C, hn]) using 1
  simp

variable {σ : ℂ ≃+* ℂ}

theorem MatrixLinearNs280.const {c c' : ℂ} {D : ℕ} (hD : 0 < D) (hc : (D : ℂ) * c ∈ matrixZmodPrimeDef p)
    (hσ : σ c = c') : MatrixLinearNs280 p σ (fun _ => c) (fun _ => c') := by
  refine ⟨0, D, PowerSeries.C c, hD, fun n => ?_, matrix_linear_eq_lem_2752 c, ?_⟩
  · rw [PowerSeries.coeff_C]
    split_ifs
    · exact hc
    · simp
  · rw [PowerSeries.map_C]
    simpa [hσ] using matrix_linear_eq_lem_2752 (p := p) c'

theorem MatrixLinearNs280.computable_eq_lem_50 (q : Prop) [Decidable q] {f g : ℍ → ℂ} (h : q → MatrixLinearNs280 p σ f g) :
    MatrixLinearNs280 p σ (fun τ => if q then f τ else 0) (fun τ => if q then g τ else 0) := by
  split_ifs with hq
  · exact h hq
  · exact MatrixLinearNs280.const one_pos (by simp) (map_zero σ)

theorem MatrixLinearNs280.add {f g f' g' : ℍ → ℂ} (h : MatrixLinearNs280 p σ f g)
    (h' : MatrixLinearNs280 p σ f' g') :
    MatrixLinearNs280 p σ (fun τ => f τ + f' τ) (fun τ => g τ + g' τ) := by
  obtain ⟨A, D, φ, hD, hφ, hf, hg⟩ := h
  obtain ⟨A', D', φ', hD', hφ', hf', hg'⟩ := h'
  have hmem : ∀ (a b E n : ℕ) (ψ : PowerSeries ℂ),
      (∀ n, (E : ℂ) * PowerSeries.coeff n ψ ∈ matrixZmodPrimeDef p) →
      (b : ℂ) * E * PowerSeries.coeff n (PowerSeries.X ^ a * ψ) ∈ matrixZmodPrimeDef p := by
    intro a b E n ψ hψ
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · rw [mul_assoc]
      exact (matrixZmodPrimeDef p).mul_mem (natCast_mem (matrixZmodPrimeDef p) b) (hψ _)
    · simp
  refine ⟨A + A', D * D', PowerSeries.X ^ A' * φ + PowerSeries.X ^ A * φ', Nat.mul_pos hD hD',
    fun n => ?_, ?_, ?_⟩
  · rw [map_add, mul_add, Nat.cast_mul]
    refine (matrixZmodPrimeDef p).add_mem ?_ ?_
    · rw [mul_comm (D : ℂ)]
      exact hmem A' D' D n φ hφ
    · exact hmem A D D' n φ' hφ'
  · have h2 := hf'.core_arithmetic_prop_lem_926 A
    rw [Nat.add_comm A' A] at h2
    exact (hf.core_arithmetic_prop_lem_926 A').add h2
  · have h2 := hg'.core_arithmetic_prop_lem_926 A
    rw [Nat.add_comm A' A] at h2
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X] using (hg.core_arithmetic_prop_lem_926 A').add h2

theorem MatrixLinearNs280.mul {f g f' g' : ℍ → ℂ} (h : MatrixLinearNs280 p σ f g)
    (h' : MatrixLinearNs280 p σ f' g') :
    MatrixLinearNs280 p σ (fun τ => f τ * f' τ) (fun τ => g τ * g' τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨A, D, φ, hD, hφ, hf, hg⟩ := h
  obtain ⟨A', D', φ', hD', hφ', hf', hg'⟩ := h'
  refine ⟨A + A', D * D', φ * φ', Nat.mul_pos hD hD', fun n => ?_, hf.mul hp hf', ?_⟩
  · rw [PowerSeries.coeff_mul, Finset.mul_sum]
    refine (matrixZmodPrimeDef p).sum_mem fun mvpolyPolyAbsDef_78 _ => ?_
    rw [Nat.cast_mul, show (D : ℂ) * D' * (PowerSeries.coeff mvpolyPolyAbsDef_78.1 φ * PowerSeries.coeff mvpolyPolyAbsDef_78.2 φ') =
      (D * PowerSeries.coeff mvpolyPolyAbsDef_78.1 φ) * (D' * PowerSeries.coeff mvpolyPolyAbsDef_78.2 φ') by ring]
    exact (matrixZmodPrimeDef p).mul_mem (hφ _) (hφ' _)
  · simpa [map_mul] using hg.mul hp hg'

theorem MatrixLinearNs280.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) {f g : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, MatrixLinearNs280 p σ (f i) (g i)) :
    MatrixLinearNs280 p σ (fun τ => ∑ i ∈ s, f i τ) (fun τ => ∑ i ∈ s, g i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using MatrixLinearNs280.const (p := p) (σ := σ) (c := 0) one_pos
      (by simp) (map_zero σ)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem MatrixLinearNs280.aeval {ι : Type*} (P : MvPolynomial ι ℚ) {x y : ι → ℍ → ℂ}
    (h : ∀ i, MatrixLinearNs280 p σ (x i) (y i)) :
    MatrixLinearNs280 p σ (fun τ => MvPolynomial.aeval (fun i => x i τ) P)
      (fun τ => MvPolynomial.aeval (fun i => y i τ) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    refine MatrixLinearNs280.const a.den_pos ?_ ?_
    · rw [show ((a.den : ℕ) : ℂ) * algebraMap ℚ ℂ a = (a.num : ℂ) by
        rw [eq_ratCast, Rat.cast_def]
        field_simp]
      exact intCast_mem (matrixZmodPrimeDef p) _
    · simp [eq_ratCast, map_ratCast]
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hP.mul (h i)

theorem zmod_mem_lem_40 (n : ℕ) : (ZMod.stdAddChar (n : ZMod p) : ℂ) = zmodDef_408 p ^ n := by
  rw [show (n : ZMod p) = n • (1 : ZMod p) by simp, AddChar.map_nsmul_eq_pow]
  rfl

theorem zmod_mem_lem_44 (a : ZMod p) : (ZMod.stdAddChar a : ℂ) ∈ matrixZmodPrimeDef p := by
  rw [← ZMod.natCast_zmod_val a, zmod_mem_lem_40]
  have hζ : zmodDef_408 p ∈ matrixZmodPrimeDef p := by
    unfold matrixZmodPrimeDef zmodDef_408
    exact Subring.subset_closure (Set.mem_singleton _)
  exact pow_mem hζ _

theorem zmod_eq_of_prime_lem_92 {s : ZMod p} (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ s.val) (a : ZMod p) :
    σ (ZMod.stdAddChar a) = ZMod.stdAddChar (s * a) := by
  rw [← ZMod.natCast_zmod_val a, zmod_mem_lem_40, map_pow, hσ, ← pow_mul,
    ← zmod_mem_lem_40, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem MatrixLinearNs280.zmod_eq_lem_4 {s : ZMod p} (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ s.val)
    (a : ZMod p) :
    MatrixLinearNs280 p σ (fun _ => (ZMod.stdAddChar a : ℂ)) (fun _ => ZMod.stdAddChar (s * a)) :=
  MatrixLinearNs280.const one_pos (by simpa using zmod_mem_lem_44 a) (zmod_eq_of_prime_lem_92 hσ a)

theorem matrix_linear_eq_of_zmod_lem_194 (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ s.val) (k : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) :
    MatrixLinearNs280 p σ (fun τ => absZmodDef_24 k p u τ) (fun τ => absZmodDef_24 k p ![s * u 0, u 1] τ) := by
  have hu' : (![s * u 0, u 1] : Fin 2 → ZMod p) ≠ 0 := by
    intro h0
    apply hu
    ext i
    fin_cases i
    · have h1 := congr_fun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero] at h1
      exact h1.resolve_left hs
    · simpa using congr_fun h0 1
  obtain ⟨β, hβ, matrix_linear_eq_lem_5150⟩ := hE k p u hu
  obtain ⟨β', -, h_le_hyp_1510⟩ := hE k p _ hu'
  have h_step_hyp_20204 := hG k p u s σ β β' hu hs hσ matrix_linear_eq_lem_5150 h_le_hyp_1510
  have hM : (abelianHeightsDef_274 k p : ℂ) ≠ 0 := by
    simp [abelianHeightsDef_274, (Fact.out : p.Prime).ne_zero]
  have hq : CoreArithmeticNs868 p p (fun τ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p u τ)
      (PowerSeries.mk β) := fun τ => by simpa using matrix_linear_eq_lem_5150.2 τ
  have mvpoly_poly_coeff_eq_lem_106 : PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.mk β) = PowerSeries.mk β' := by
    ext n
    simp [h_step_hyp_20204]
  have hq' : CoreArithmeticNs868 p p (fun τ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p ![s * u 0, u 1] τ)
      (PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.mk β)) := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact fun τ => by simpa using h_le_hyp_1510.2 τ
  refine ⟨p, abelianHeightsDef_274 k p, PowerSeries.C (abelianHeightsDef_274 k p : ℂ)⁻¹ * PowerSeries.mk β,
    by simp [abelianHeightsDef_274, (Fact.out : p.Prime).pos], fun n => ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
    exact hβ n
  · simpa [← mul_assoc, inv_mul_cancel₀ hM] using hq.sum_mem_lem_8 (abelianHeightsDef_274 k p : ℂ)⁻¹
  · rw [map_mul, PowerSeries.map_C]
    simpa [← mul_assoc, inv_mul_cancel₀ hM, map_inv₀, map_natCast] using
      hq'.sum_mem_lem_8 (abelianHeightsDef_274 k p : ℂ)⁻¹

theorem matrix_linear_eq_of_matrix_zmod_lem_46 (h : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : ZMod p)
    (v : Fin 2 → ZMod p) :
    (h * !![1, 0; 0, s]).adjugate.mulVec v =
      ![s * (h.adjugate.mulVec v) 0, (h.adjugate.mulVec v) 1] := by
  rw [Matrix.adjugate_mul_distrib, ← Matrix.mulVec_mulVec, Matrix.adjugate_fin_two_of]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrix_zmod_ne_zero_lem_4 (h : GL (Fin 2) (ZMod p)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec v ≠ 0 := by
  intro h0
  have diff_det_eq_of_matrix_lem_6 : (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 :=
    (Matrix.isUnits_det_units h).ne_zero
  apply core_arithmetic_eq_lem_15176
  have := congrArg (fun w => (h : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w) h0
  simp only [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.mulVec_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec] at this
  exact (smul_eq_zero.mp this).resolve_left diff_det_eq_of_matrix_lem_6

theorem matrix_linear_eq_of_mvpoly_poly_lem_426 (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ s.val)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    MatrixLinearNs280 p σ (fun τ => mvpolyPolyDef_900 f Y₀ k Y τ)
      (fun τ => mvpolyPolyDef_900 f Y₀ k (Y * !![1, 0; 0, s]) τ) := by
  have h_step_hyp_18170 : MatrixLinearNs280 p σ (fun τ => mvpolyPolyDef_900 f Y₀ k Y τ)
      (fun τ => ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        ZMod.stdAddChar (s * (k * (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det)) *
          MvPolynomial.aeval (fun core_arithmetic_iff_lem_206 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} =>
            absZmodDef_24 core_arithmetic_iff_lem_206.1 p ![s * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec core_arithmetic_iff_lem_206.2.1) 0,
              ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec core_arithmetic_iff_lem_206.2.1) 1] τ) f
        else 0) := by
    unfold mvpolyPolyDef_900
    refine MatrixLinearNs280.core_arithmetic_prop_lem_8 _ fun h _ => MatrixLinearNs280.computable_eq_lem_50 _ fun _ => ?_
    exact (MatrixLinearNs280.zmod_eq_lem_4 hσ _).mul (MatrixLinearNs280.aeval f fun core_arithmetic_iff_lem_206 =>
      matrix_linear_eq_of_zmod_lem_194 hE hG hs hσ core_arithmetic_iff_lem_206.1 (matrix_zmod_ne_zero_lem_4 h core_arithmetic_iff_lem_206.2.2))
  convert h_step_hyp_18170 using 1
  funext τ
  unfold mvpolyPolyDef_900
  have hd : (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by simp [hs]
  have h_eq_hyp_594 : (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; 0, s⁻¹] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [hs]
  let d : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  rw [← Equiv.sum_comp (Equiv.mulRight d)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hcoe : ((Equiv.mulRight d h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; 0, s] := rfl
  rw [hcoe]
  have hiff : Y * !![1, 0; 0, s] = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; 0, s]) ↔
      Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [← Matrix.mul_assoc]
    constructor
    · intro he
      simpa [Matrix.mul_assoc, h_eq_hyp_594] using congrArg (· * !![1, 0; 0, s⁻¹]) he
    · intro he
      rw [he]
  simp only [hiff]
  split_ifs
  · simp only [Matrix.det_mul, matrix_linear_eq_of_matrix_zmod_lem_46]
    congr 2
    simp only [Matrix.det_fin_two_of, mul_zero, sub_zero]
    ring
  · rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_362 (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) {s : ZMod p}
    (hs : s ≠ 0) (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ s.val)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    MatrixLinearNs280 p σ (fun τ => mvpolyPolyDef_270 f Y₀ k X τ) (fun τ => mvpolyPolyDef_270 f Y₀ k X τ) := by
  have h_step_hyp_18170 : MatrixLinearNs280 p σ (fun τ => mvpolyPolyDef_270 f Y₀ k X τ)
      (fun τ => (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
        mvpolyPolyDef_900 f Y₀ k (!![X 0 0, v 0; X 1 0, v 1] * !![1, 0; 0, s]) τ *
          ZMod.stdAddChar (s * (v 0 * X 1 1 - v 1 * X 0 1))) := by
    simp only [mvpolyPolyDef_270, matrixZmodDef_2]
    refine (MatrixLinearNs280.const (D := p) (Fact.out : p.Prime).pos ?_ ?_).mul
      (MatrixLinearNs280.core_arithmetic_prop_lem_8 _ fun v _ => (matrix_linear_eq_of_mvpoly_poly_lem_426 hE hG hs hσ f Y₀ k _).mul
        (MatrixLinearNs280.zmod_eq_lem_4 hσ _))
    · rw [mul_inv_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
      exact one_mem _
    · simp [map_inv₀, map_natCast]
  convert h_step_hyp_18170 using 1
  funext τ
  simp only [mvpolyPolyDef_270, matrixZmodDef_2]
  congr 1
  let e : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) :=
    { toFun := fun v => s • v
      invFun := fun v => s⁻¹ • v
      left_inv := fun v => by simp [smul_smul, inv_mul_cancel₀ hs]
      right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hs] }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hM : (!![X 0 0, v 0; X 1 0, v 1] * !![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![X 0 0, (e v) 0; X 1 0, (e v) 1] := by
    simp [e, mul_comm]
  rw [hM]
  congr 2
  simp only [e, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul]
  ring

theorem matrix_linear_eq_lem_11522 (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T • τ : ℍ) : ℂ) =
      zmodDef_408 p * Function.Periodic.qParam p τ := by
  rw [UpperHalfPlane.modular_T_smul, zmodDef_408,
    show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp, ZMod.stdAddChar_coe]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem coeff_eq_zero_of_zmod_lem_2 {g : ℍ → ℂ} {A : ℕ} {ψ : PowerSeries ℂ}
    (hq : CoreArithmeticNs868 p A g ψ) (a : ZMod p)
    (hT : ∀ τ, g (ModularGroup.T • τ) = ZMod.stdAddChar a * g τ) {n : ℕ}
    (hn : (n : ZMod p) - A ≠ a) : PowerSeries.coeff n ψ = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have coeff_ne_zero_of_val_lem : ∀ b : ZMod p, (ZMod.stdAddChar b : ℂ) ≠ 0 := fun b => by
    rw [ZMod.stdAddChar_apply]
    exact Circle.coe_ne_zero _
  set c : ℂ := zmodDef_408 p ^ A * ZMod.stdAddChar a with hc
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem a)
  have h2 : CoreArithmeticNs868 p A g
      (PowerSeries.mk fun m => PowerSeries.coeff m ψ * zmodDef_408 p ^ m * c⁻¹) := by
    intro τ
    have h1 := (hq (ModularGroup.T • τ)).mul_left c⁻¹
    rw [matrix_linear_eq_lem_11522, hT] at h1
    convert h1 using 1
    · funext m
      rw [PowerSeries.coeff_mk, mul_pow]
      ring
    · rw [show (zmodDef_408 p * Function.Periodic.qParam p τ) ^ A *
          (ZMod.stdAddChar a * g τ) = c * (Function.Periodic.qParam p τ ^ A * g τ) by
        rw [hc, mul_pow]
        ring, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have huniq := congrArg (PowerSeries.coeff n) (hq.convex_measure_mem_lem_14 hp h2)
  rw [PowerSeries.coeff_mk, eq_mul_inv_iff_mul_eq₀ hc0] at huniq
  by_contra h0
  apply hn
  have deriv_coeff_nat_deg_le_lem_6 : zmodDef_408 p ^ n = c := (mul_left_cancel₀ h0 huniq).symm
  rw [hc, ← zmod_mem_lem_40, ← zmod_mem_lem_40, ← AddChar.map_add_eq_mul] at deriv_coeff_nat_deg_le_lem_6
  rw [ZMod.injective_stdAddChar deriv_coeff_nat_deg_le_lem_6]
  ring

theorem matrix_linear_eq_lem_4134 {g : ℍ → ℂ} {A A' : ℕ} {χ ψ : PowerSeries ℂ}
    (hχ : CoreArithmeticNs868 p A g χ) (hψ : CoreArithmeticNs868 p A' g ψ)
    (h_cont_hyp_16 : CoreArithmeticNs868 p A' g (PowerSeries.map (σ : ℂ →+* ℂ) ψ)) :
    PowerSeries.map (σ : ℂ →+* ℂ) χ = χ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 := hψ.core_arithmetic_prop_lem_926 A
  have h2 := h_cont_hyp_16.core_arithmetic_prop_lem_926 A
  rw [Nat.add_comm A' A] at h1 h2
  have e1 := (hχ.core_arithmetic_prop_lem_926 A').convex_measure_mem_lem_14 hp h1
  have e2 := (hχ.core_arithmetic_prop_lem_926 A').convex_measure_mem_lem_14 hp h2
  refine mul_left_cancel₀ (pow_ne_zero A' PowerSeries.X_ne_zero) ?_
  calc PowerSeries.X ^ A' * PowerSeries.map (σ : ℂ →+* ℂ) χ
      = PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.X ^ A' * χ) := by simp
    _ = PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.X ^ A * ψ) := by rw [e1]
    _ = PowerSeries.X ^ A * PowerSeries.map (σ : ℂ →+* ℂ) ψ := by simp
    _ = PowerSeries.X ^ A' * χ := e2.symm

theorem matrix_linear_eq_of_zmod_lem_92 {x : ℂ} (hx : x ∈ matrixZmodPrimeDef p)
    (hfix : ∀ (ρ : ℂ ≃+* ℂ) (s : ZMod p), s ≠ 0 → ρ (zmodDef_408 p) = zmodDef_408 p ^ s.val →
      ρ x = x) :
    ∃ z : ℤ, ((p : ℂ) - 1) * x = z := by
  have hx' : x ∈ Algebra.adjoin ℤ {zmodDef_408 p} := by
    rw [Algebra.adjoin_int]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  replace hP : Polynomial.aeval (zmodDef_408 p) P = x := hP
  subst hP
  have hsum : ∀ y : ℂ, Polynomial.aeval y P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℂ) * y ^ i := fun y => by
    rw [Polynomial.aeval_eq_sum_range]
    simp [zsmul_eq_mul]
  have hconj : ∀ s : ZMod p, s ≠ 0 → Polynomial.aeval (zmodDef_408 p) P =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i : ℂ) * ZMod.stdAddChar (s * (i : ZMod p)) := by
    intro s hs
    have hcop : s.val.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr
      fun hd => hs ((ZMod.val_eq_zero s).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt s))))
    obtain ⟨ρ, hρ⟩ := polynomial_rings_eq_of_prime_coprime_lem p s.val hcop
    rw [← hfix ρ s hs hρ, hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast, map_pow, hρ, ← pow_mul, ← zmod_mem_lem_40, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1),
    P.coeff i * ((if (i : ZMod p) = 0 then (p : ℤ) else 0) - 1), ?_⟩
  have hcard : ((p : ℂ) - 1) = ((Finset.univ.erase (0 : ZMod p)).card : ℂ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_congr rfl fun s hs => hconj s (Finset.ne_of_mem_erase hs), Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  split_ifs <;> simp [ZMod.card]

theorem matrix_linear_prop_of_mvpoly_poly_lem_476 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) :
    CoreArithmeticNs3774 (mvpolyPolyDef_270 f Y₀ k) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_step_hyp_18170 : ∀ {ρ : ℂ ≃+* ℂ} {s : ZMod p}, s ≠ 0 → ρ (zmodDef_408 p) = zmodDef_408 p ^ s.val →
      ∀ X, MatrixLinearNs280 p ρ (mvpolyPolyDef_270 f Y₀ k X) (mvpolyPolyDef_270 f Y₀ k X) :=
    fun hs hρ X => matrix_linear_eq_of_mvpoly_poly_lem_362 hE hG hs hρ f Y₀ k X
  have matrix_linear_le_lem_796 : (RingEquiv.refl ℂ) (zmodDef_408 p) = zmodDef_408 p ^ (1 : ZMod p).val := by
    rw [ZMod.val_one, pow_one]
    rfl
  have h0 : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), ∃ (A D : ℕ) (φ : PowerSeries ℂ), 0 < D ∧
      (∀ n, (D : ℂ) * PowerSeries.coeff n φ ∈ matrixZmodPrimeDef p) ∧
      CoreArithmeticNs868 p A (mvpolyPolyDef_270 f Y₀ k X) φ ∧
      CoreArithmeticNs868 p A (mvpolyPolyDef_270 f Y₀ k X)
        (PowerSeries.map ((RingEquiv.refl ℂ : ℂ ≃+* ℂ) : ℂ →+* ℂ) φ) :=
    fun X => h_step_hyp_18170 one_ne_zero matrix_linear_le_lem_796 X
  choose A D φ hD hφ hq _hq' using h0
  set A₀ := ∑ X, A X with hA₀
  set D₀ := ∏ X, D X with h_eq_hyp_3386
  have hA : ∀ X, A X + (A₀ - A X) = A₀ := fun X =>
    Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ X))
  set ψ : Matrix (Fin 2) (Fin 2) (ZMod p) → PowerSeries ℂ :=
    fun X => PowerSeries.X ^ (A₀ - A X) * φ X with h_step_hyp_45494
  have hψ : ∀ X, CoreArithmeticNs868 p A₀ (mvpolyPolyDef_270 f Y₀ k X) (ψ X) := fun X => by
    have h1 := (hq X).core_arithmetic_prop_lem_926 (A₀ - A X)
    rwa [hA X] at h1
  have hint : ∀ X n, (D₀ : ℂ) * PowerSeries.coeff n (ψ X) ∈ matrixZmodPrimeDef p := by
    intro X n
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ X)
    rw [← h_eq_hyp_3386] at hr
    rw [hr, h_step_hyp_45494, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · rw [Nat.cast_mul, mul_comm (D X : ℂ), mul_assoc]
      exact mul_mem (natCast_mem _ r) (hφ X _)
    · simp
  have hfix : ∀ X n (ρ : ℂ ≃+* ℂ) (s : ZMod p), s ≠ 0 →
      ρ (zmodDef_408 p) = zmodDef_408 p ^ s.val →
      ρ (PowerSeries.coeff n (ψ X)) = PowerSeries.coeff n (ψ X) := by
    intro X n ρ s hs hρ
    obtain ⟨A', -, φ', -, -, h1, h2⟩ := h_step_hyp_18170 hs hρ X
    have h3 := congrArg (PowerSeries.coeff n) (matrix_linear_eq_lem_4134 (hψ X) h1 h2)
    rwa [PowerSeries.coeff_map] at h3
  have hcong : ∀ X (n : ℕ), (n : ZMod p) - A₀ ≠ -X.det → PowerSeries.coeff n (ψ X) = 0 :=
    fun X n hn => coeff_eq_zero_of_zmod_lem_2 (hψ X) (-X.det)
      (fun τ => det_zmod_eq_of_mvpoly_poly_lem hW f Y₀ k X τ) hn
  let c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun m X =>
    if -(A₀ : ℤ) ≤ m then PowerSeries.coeff (m + A₀).toNat (ψ X) else 0
  have hc : ∀ (n : ℕ) X, c ((n : ℤ) - A₀) X = PowerSeries.coeff n (ψ X) := fun n X => by
    simp only [c, show -(A₀ : ℤ) ≤ (n : ℤ) - A₀ by omega, ↓reduceIte, sub_add_cancel,
      Int.toNat_natCast]
  have hW' : CoreArithmeticNs320 (mvpolyPolyDef_270 f Y₀ k) A₀ c := by
    intro X
    refine ⟨⟨(hψ X).complex_analytic_prop_of_matrix_zmod_lem_2 hp, fun τ => ?_⟩, fun m hm => ?_, fun m hm => ?_⟩
    · simpa only [hc] using hψ X τ
    · simp only [c, not_le.mpr hm, ↓reduceIte]
    · simp only [c]
      split_ifs with h
      · apply hcong
        have h1 : (((m + A₀).toNat : ℕ) : ℤ) = m + A₀ := Int.toNat_of_nonneg (by omega)
        have h2 := congrArg (Int.cast : ℤ → ZMod p) h1
        push_cast at h2
        rw [h2]
        simpa using hm
      · rfl
  have hd : 0 < (p - 1) * D₀ :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (Finset.prod_pos fun X _ => hD X)
  refine ⟨⟨⟨A₀, c, hW'⟩, fun X τ => polynomial_rings_eq_of_mvpoly_poly_lem_1134 hW f Y₀ k X τ⟩, A₀, (p - 1) * D₀, c, hd, hW',
    fun m X => ?_⟩
  simp only [c]
  split_ifs
  · obtain ⟨z, hz⟩ := matrix_linear_eq_of_zmod_lem_92 (hint X (m + A₀).toNat)
      (fun ρ s hs hρ => by rw [map_mul, map_natCast, hfix X _ ρ s hs hρ])
    refine ⟨z, ?_⟩
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hd.ne'), ← hz, Nat.cast_mul,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    ring
  · exact ⟨0, by simp⟩

end Corollaries
