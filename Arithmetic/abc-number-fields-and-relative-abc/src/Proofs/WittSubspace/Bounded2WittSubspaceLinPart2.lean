import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace WittSubspaceNs608

theorem witt_subspace_prop_of_lin_indep_matrix_lem {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have core_arithmetic_eq_lem_15176 : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM core_arithmetic_eq_lem_15176) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def absDef_534 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then sum_eq_lem_32 w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem sum_eq_lem_474 (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    sum_eq_lem_32 u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * sum_eq_lem_32 u α (k β) := by
  simp only [sum_eq_lem_32, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring

theorem core_arithmetic_eq_lem_20326 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, sum_eq_lem_32 w α (k β) = 0) (i : ι) :
    IsCoreArithmeticPropPred62 (shift k i) (Sum.elim w w') fun α => absDef_534 w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, sum_eq_lem_32 (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [sum_eq_lem_474]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_534]
    · rw [sum_eq_lem_474]
      simp [sum_eq_lem_32, Fintype.sum_sum_type, Fintype.sum_prod_type, absDef_534, mul_comm]

theorem witt_subspace_prop_of_matrix_det_lem_14 {A : ConvexMeasureReductionNs} (P : A.CoreArithmeticInjNs2) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜 → A.CoreArithmeticNs16) (k : σ' → 𝒜 → ℤ) (hw : ConvexMeasureNs2250 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β')).det)) :
    ConvexMeasureNs2250 P (absDef_534 (ι := ι) w w' k) := by
  set f : A.CoreArithmeticNs16 →+* MatrixLinearNs370.AlgClosureLoc6 P.1 := WittVector.constantCoeff.comp P.2 with hf
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun β β' => f (sum_eq_lem_32 w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β')) =
        Matrix.of fun β β' => f (sum_eq_lem_32 w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine witt_subspace_prop_of_lin_indep_matrix_lem (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw diff_det_eq_of_matrix_lem_6
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [absDef_534]
  · simp only [Matrix.of_apply, absDef_534, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def absSumDef_14 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def sumAbsSumDef_2 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem sum_prop_lem_60 {A : ConvexMeasureReductionNs} (S : CoreArithmeticNs106 A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : IsAbsSumEqZeroPred) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    tac_step_4 S (∑ i : Fin N, absSumDef_14 a i) (sumAbsSumDef_2 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.prop_fld_2326))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, absSumDef_14 a i) (.inl α, j) : ℝ) -
      sumAbsSumDef_2 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, absSumDef_14, sumAbsSumDef_2]
  have h2 : ∀ i β j, |((∑ i' : Fin N, absSumDef_14 a i') (.inr (i, β), j) : ℝ) -
      sumAbsSumDef_2 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, absSumDef_14, sumAbsSumDef_2]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem core_arithmetic_eq_lem_9634 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    IsCoreArithmeticPropPred62 (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (absDef_534 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_534]⟩

theorem witt_subspace_prop_lem_236 (convex_measure_eq_lem_6766 : Arithmetic2.E.ZmodStruct18) {A : ConvexMeasureReductionNs} {n : ℕ} {S : CoreArithmeticNs106 A n} {P : A.CoreArithmeticInjNs2}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → convexMeasureDef_52} {w : σ → 𝒜 → A.CoreArithmeticNs16}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.AbelianHeightsLogDerivNs P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.AbelianHeightsLogDerivNs P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (convex_measure_eq_lem_6766 _ _ _ _ _ hE hp)).trans he⟩

theorem core_arithmetic_le_lem_6802 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) :
    100 ≤ L.ε ∧ L.S.coreArithmeticDef_2634 ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.coreArithmeticDef_1400 ≤ L.μ₁ := by
  obtain ⟨⟨hU, core_arithmetic_le_lem_1142, h_ne_zero_hyp_902⟩, ⟨val_fld_4140, -, h_le_hyp_8318⟩, -, h_eq_hyp_542, ⟨h_le_hyp_4226, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have PolynomialRingsNs994 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have IsArtinGaloisEqPred1428 : (0 : ℝ) < L.U := by linarith
  have wittSubspaceDef_592 : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast h_ne_zero_hyp_902
  have sum_eq_lem_1224 : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans val_fld_4140
  have ArtinGaloisNs1332 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos IsArtinGaloisEqPred1428 5]
  have ConvexMeasureNs1902 : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  have h_le_hyp_6372 : (1 : ℝ) ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast L.S.one_le
  have PolynomialRingsNs148 := pow_pos IsArtinGaloisEqPred1428 5
  have PolynomialRingsNs1746 := pow_pos IsArtinGaloisEqPred1428 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CoreArithmeticGeneratorsNs.ε, le_div_iff₀ PolynomialRingsNs148]
    linarith
  · have ideal_iff_lem_88 : L.S.coreArithmeticDef_2634 * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.coreArithmeticDef_2634 ≤ 2 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) := by
        rw [CoreArithmeticNs106.coreArithmeticDef_2634]
        have : (L.S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 := pow_le_pow_right₀ h_le_hyp_6372 (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h_le_hyp_5650 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans sum_eq_lem_1224
      have matrix_linear_eq_lem_9940 : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have matrix_linear_eq_lem_662 : 0 ≤ L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 := by positivity
      have matrix_linear_eq_lem_8308 : 0 ≤ L.S.coreArithmeticDef_2634 := by rw [CoreArithmeticNs106.coreArithmeticDef_2634]; positivity
      calc L.S.coreArithmeticDef_2634 * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 PolynomialRingsNs1746.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 ConvexMeasureNs1902
    rw [CoreArithmeticGeneratorsNs.h, le_div_iff₀ PolynomialRingsNs1746]
    exact ideal_iff_lem_88
  · rw [CoreArithmeticGeneratorsNs.top, CoreArithmeticGeneratorsNs.h]
    field_simp
  · rw [CoreArithmeticGeneratorsNs.h]
    positivity
  · rw [CoreArithmeticGeneratorsNs.ε]
    field_simp
  · nlinarith
  · have AbelianHeightsNs376 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have PolynomialRingsNs1610 := pow_pos IsArtinGaloisEqPred1428 14
    have CoreArithmeticNs820 := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right AbelianHeightsNs376 CoreArithmeticNs820).trans hJ2
    rcases le_or_gt L.S.coreArithmeticDef_1400 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos PolynomialRingsNs1610.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.coreArithmeticDef_1400) ≤ (L.U : ℝ) ^ 15 * L.S.coreArithmeticDef_1400 := by
        rw [e]
        nlinarith [mul_pos PolynomialRingsNs1610 h]
      nlinarith

theorem exp_le_lem_94 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, h_le_hyp_7330, hN, -⟩, -⟩ := hL
  have PolynomialRingsNs994 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have AbelianHeightsNs376 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have PolynomialRingsNs148 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_hyp_61860 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.artinGaloisDef_1300 - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.artinGaloisDef_1300 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h_le_hyp_7330])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem witt_subspace_prop_of_exp_card_lem_2 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) (h_step_hyp_29370 : CombinatoricsGraphNs1022)
    (convex_measure_eq_lem_6200 : Arithmetic2.E.ConvexMeasureStruct140) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → convexMeasureDef_52) (V : Fin N × σ' → convexMeasureDef_52)
    (h_step_hyp_41566 : ConvexMeasureNs2086 (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have h_exp_card_le_hyp_2 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, convex_measure_eq_lem_6200 _ _ _ hg fun l v => v (.inl l)⟩)
    ((h_step_hyp_29370 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_step_hyp_41566).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v core_arithmetic_eq_lem_15176 α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := core_arithmetic_eq_lem_15176 _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have matrix_linear_eq_lem_9940 : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, matrix_linear_eq_lem_9940]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right h_exp_card_le_hyp_2 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem witt_subspace_prop_lem_974 (h_step_hyp_44320 : WittSubspaceNs398) (h_step_hyp_24776 : IsCoreArithmeticMemPred48) {A : ConvexMeasureReductionNs} {n : ℕ} {S : CoreArithmeticNs106 A n}
    {P : A.CoreArithmeticInjNs2} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → convexMeasureDef_52} (IsConvexMeasureExistsPred82 : ∀ l, MatrixLinearNs370.Loc (Z l))
    (V : Fin N × σ' → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜 → A.CoreArithmeticNs16) (k : σ' → 𝒜 → ℤ)
    (det_exists_lem_30 : ∀ α β, sum_eq_lem_32 w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : SchemesCurvesNs400) (hrep : S.AbelianHeightsLogDerivNs P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β')).det))
    (hoff : MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (shift k i) (Sum.elim Z V)) p') :
    S.AbelianHeightsLogDerivNs P (Sum.elim Z V) (absDef_534 w w' k) (absSumDef_14 a i) (g • y) e (p - p') := by
  classical
  have hfr : ConvexMeasureNs2250 P (absDef_534 (ι := Fin N) w w' k) := witt_subspace_prop_of_matrix_det_lem_14 P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (h_step_hyp_24776 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' IsConvexMeasureExistsPred82 hoff (core_arithmetic_eq_lem_20326 w w' k det_exists_lem_30 i)
  have hs := ((h_step_hyp_44320 S P (absDef_534 w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (absSumDef_14 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [absSumDef_14]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [absSumDef_14, this]

theorem witt_subspace_prop_of_sum_lem (h_step_hyp_44320 : WittSubspaceNs398) (convex_measure_eq_lem_6766 : Arithmetic2.E.ZmodStruct18) {A : ConvexMeasureReductionNs} {n : ℕ}
    {S : CoreArithmeticNs106 A n} {P : A.CoreArithmeticInjNs2} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜 → A.CoreArithmeticNs16) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.AbelianHeightsLogDerivNs P Z (absDef_534 w w' k) (∑ i : Fin N, absSumDef_14 a i) x e p)
    (hgd : tac_step_4 S (∑ i : Fin N, absSumDef_14 a i) (sumAbsSumDef_2 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.AbelianHeightsLogDerivNs P Z (absDef_534 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have h_exp_le_hyp_114 := convex_measure_eq_lem_6766 _ _ _ _ _ hE hp
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := h_step_hyp_44320 S P (absDef_534 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.IsConvexMeasureExistsPred2 (absDef_534 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.IsConvexMeasureExistsPred2 (absDef_534 w w' k) (sumAbsSumDef_2 (N : ℝ≥0) a) P E :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.sub (τ := σ) Sum.inl (sumAbsSumDef_2 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [sumAbsSumDef_2]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.primeDef_126 P x) (S.IsConvexMeasureExistsPred2 (absDef_534 w w' k) (sumAbsSumDef_2 (N : ℝ≥0) a) P E)
        ≤ dist (A.primeDef_126 P x) (S.IsConvexMeasureExistsPred2 (absDef_534 w w' k) (∑ i, absSumDef_14 a i) P E) +
          dist (S.IsConvexMeasureExistsPred2 (absDef_534 w w' k) (∑ i, absSumDef_14 a i) P E)
            (S.IsConvexMeasureExistsPred2 (absDef_534 w w' k) (sumAbsSumDef_2 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E h_exp_le_hyp_114) (by rw [(witt_subspace_eq_of_mvpoly_poly_lem_350.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end WittSubspaceNs608

open WittSubspaceNs608 in
theorem witt_subspace_eq_lem_1920 : IsCoreArithmeticEqPred476 := by
  intro h_step_hyp_55342 h_eq_hyp_4872 h_step_hyp_44320 h_step_hyp_24776 h_step_hyp_29370 h_step_hyp_6654 cardDef_78 A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c h_step_hyp_2238 hσ'
    det_exists_lem_30 diff_det_eq_of_matrix_lem_6 h_det_hyp_40 hk h_step_hyp_58680 Z IsConvexMeasureExistsPred82
  obtain ⟨y, h_step_hyp_45472, h_step_hyp_60364⟩ := h_step_hyp_58680 Z IsConvexMeasureExistsPred82
  obtain ⟨-, -, -, -, convex_measure_eq_lem_6200, -, -, h_step_hyp_43042, convex_measure_eq_lem_834, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, convex_measure_eq_lem_6766, -, h_step_hyp_21636, -, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  obtain ⟨hε, ideal_iff_lem_88, htop, hh, h_step_hyp_20612, hκ, hμ⟩ := core_arithmetic_le_lem_6802 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have matrix_linear_mem_lem_1702 : L.S.mvpoly_poly_eq_lem_4 ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have val_fld_4070 : 0 < N := hN ▸ pow_pos (by have := hL.combinatorics_graph_le_lem_2790.1; omega) _
  have h_le_hyp_11796 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose IsMvpolyPolyAbsEqZeroPred6 h_integrable_hyp_174 using IsConvexMeasureExistsPred82.1
  have h_step_hyp_47868 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion IsMvpolyPolyAbsEqZeroPred6 : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun l =>
    (h_integrable_hyp_174 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem IsMvpolyPolyAbsEqZeroPred6 (Finset.mem_univ l)))
  obtain ⟨V, I', h_step_hyp_432, hV⟩ := h_step_hyp_43042 (τ := Fin N × σ') (Finset.univ.biUnion IsMvpolyPolyAbsEqZeroPred6) fun _ => L.x
  have h_step_hyp_41566 : ConvexMeasureNs2086 (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := convex_measure_eq_lem_834 Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV h_step_hyp_432 (fun _ _ _ _ => rfl) h_step_hyp_47868 IsConvexMeasureExistsPred82
      (fun _ => le_rfl) (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → convexMeasureDef_52) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact h_step_hyp_21636 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add h_step_hyp_2238.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨h_step_hyp_50004, h_dvd_hyp_116⟩ := exp_le_lem_94 hL hcard
  have sumDef_588 := (h_step_hyp_29370 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_step_hyp_41566).1 L.S
    (by rintro (l | m); exacts [h_step_hyp_2238.matrix_linear_mem_of_mvpoly_poly_lem_134 l, le_rfl])
  choose g hoff using witt_subspace_prop_of_exp_card_lem_2 hL h_step_hyp_29370 convex_measure_eq_lem_6200 z k Z V h_step_hyp_41566 hσ' hk
  have hunit := (h_step_hyp_55342 L.S).unit _ (L.J ^ 2) diff_det_eq_of_matrix_lem_6 h_det_hyp_40
  have h_step_hyp_58940 : L.S.ConvexMeasureNs2124 (c * L.μ₁ + 2 * L.J ^ 2) fun P => ConvexMeasureNs2250 P (absDef_534 (ι := Fin N) w w' k) ∧
      ∀ i, L.S.AbelianHeightsLogDerivNs P (Sum.elim Z V) (absDef_534 w w' k) (absSumDef_14 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (h_step_hyp_55342 L.S).mono ((h_step_hyp_55342 L.S).and h_step_hyp_60364 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨witt_subspace_prop_of_matrix_det_lem_14 P w w' k hrep.1 hu, fun i => ?_⟩
    exact witt_subspace_prop_lem_974 h_step_hyp_44320 h_step_hyp_24776 hP IsConvexMeasureExistsPred82.1 V w w' k det_exists_lem_30 a y _ _ _ i (g i) hrep hu (hoff i)
  have h_step_hyp_13544 : ∀ i, A.ConvexMeasureNs4 L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨h_step_hyp_45472.1.matrix_linear_eq_lem_120 _, CoreArithmeticNs1618.convex_measure_le_lem_210 h_step_hyp_45472.2.1 _, (A.convex_measure_eq_lem_2552 _ h_step_hyp_45472.1).trans_le h_step_hyp_45472.2.2⟩
  have h_card_le_hyp_260 : Fintype.card (Fin N) * L.ρ ≤ L.S.CombinatoricsGraphNs470 := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.combinatorics_graph_le_lem_2790.1; omega)
      (by norm_num))) hL.low.1
  have core_arithmetic_exists_lem_630 : D + c * L.h + L.S.coreArithmeticDef_2634 ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast h_step_hyp_2238.card_le_of_mvpoly_poly_lem_20
    have polynomial_rings_le_lem_644 : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have h_le_hyp_12072 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := h_step_hyp_2238.ht
    rw [htop] at this ⊢
    nlinarith
  have h_step_hyp_592 : 0 ≤ L.top := by rw [htop]; positivity
  have h_sum_hyp_26 : ∑ _i : Fin N, (D + c * L.h + L.S.coreArithmeticDef_2634) ≤ L.S.AbelianHeightsNs490 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_le_hyp_11796]
    have h_le_hyp_986 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.coreArithmeticDef_2634) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_630 (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right h_le_hyp_986 h_step_hyp_592
      _ ≤ L.S.AbelianHeightsNs490 := hL.low.2.1
  obtain ⟨x, h_step_hyp_1696, h_step_hyp_32944⟩ := h_step_hyp_6654 L.S (Sum.elim Z V) (absDef_534 w w' k) (absSumDef_14 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ h_step_hyp_13544 h_card_le_hyp_260 h_sum_hyp_26 h_step_hyp_58940
  have hgd : tac_step_4 L.S (∑ i : Fin N, absSumDef_14 a i) (sumAbsSumDef_2 (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := sum_prop_lem_60 L.S h_eq_hyp_4872 N a L.U (by exact_mod_cast h_step_hyp_2238.sum)
    have h0 : 0 ≤ tac_step_4 L.S (∑ i : Fin N, absSumDef_14 a i) (sumAbsSumDef_2 (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [h_le_hyp_11796, mul_div_assoc', h_step_hyp_20612]
        ring
      rw [e, h_le_hyp_11796]
      have CoreArithmeticNs1336 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have PolynomialRingsNs994 : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ CoreArithmeticNs1336, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast val_fld_4070)
      (show 0 < L.ε / 5 by linarith)]
  have h_eq_hyp_8354 : L.S.MatrixLinearCommNs (Sum.elim Z V) (absDef_534 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.mvpoly_poly_eq_lem_4 + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.coreArithmeticDef_1400) := by
    refine (h_step_hyp_55342 L.S).mono h_step_hyp_32944 (by simp) fun P hP hrep => ?_
    have h := witt_subspace_prop_of_sum_lem h_step_hyp_44320 convex_measure_eq_lem_6766 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [h_dvd_hyp_116, hL.normDef_24.1])
    refine witt_subspace_prop_lem_236 convex_measure_eq_lem_6766 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.coreArithmeticDef_2634) := h_step_hyp_1696.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have h_step_hyp_60350 : L.S.ConvexMeasureNs1988 (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := sumDef_588 P hP
    exact ⟨E, convex_measure_eq_lem_6766 _ _ _ _ _ hE h_step_hyp_50004⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := h_step_hyp_2238.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', h_step_hyp_8070, h_step_hyp_25208⟩ := cardDef_78 L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (absDef_534 (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.mvpoly_poly_eq_lem_4 + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.coreArithmeticDef_1400) (by exact_mod_cast val_fld_4070) h_step_hyp_1696.1 hD h_eq_hyp_8354 h_step_hyp_60350 h_step_hyp_41566.1
    ((MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω ⟨α, h⟩ => h rfl).le.trans hL.normDef_24.1.le)
    (core_arithmetic_eq_lem_9634 w w' k) h_step_hyp_2238.card hsum
  have h_sum_hyp_8 : c * L.ε + L.S.mvpoly_poly_eq_lem_4 + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.coreArithmeticDef_1400 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [h_le_hyp_11796]
    push_cast
    linarith
  exact ⟨y', h_step_hyp_8070, (h_step_hyp_55342 L.S).mono h_step_hyp_25208 hm fun P _ h => witt_subspace_prop_lem_236 convex_measure_eq_lem_6766 h h_sum_hyp_8 le_rfl⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
