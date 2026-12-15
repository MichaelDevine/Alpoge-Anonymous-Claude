import Proofs.ArtinGalois.ALinearRecurrenceNs94
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m k : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m}

def IsAbsPropPred2 (x : IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n ℂ := fun i => x i
def coeff_deg_sum_mem_lem (x : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n ℂ := fun i => x i
def coreArithmeticDef_2886 (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℂ := M.map Int.cast
section
variable (σ : LinearRecurrenceNs94) (M : Matrix (Fin m) (Fin n) ℤ)
theorem matrix_eq_lem_230 (x y : IsPolynomialRingsEqPred490 n ℤ) : IsAbsPropPred2 (ad L ℤ x *ᵥ y) = B L (IsAbsPropPred2 x) (IsAbsPropPred2 y) := funext fun i => by
  simp only [IsAbsPropPred2, artin_galois_eq_lem_5694, ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]
theorem matrix_eq_lem_2240 (x y : IsPolynomialRingsEqPred490 n ℚ) : coeff_deg_sum_mem_lem (ad L ℚ x *ᵥ y) = B L (coeff_deg_sum_mem_lem x) (coeff_deg_sum_mem_lem y) := funext fun i => by
  simp [coeff_deg_sum_mem_lem, artin_galois_eq_lem_5694, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem matrix_eq_lem_372 (x : IsPolynomialRingsEqPred490 n ℤ) : IsAbsPropPred2 (M *ᵥ x) = coreArithmeticDef_2886 M *ᵥ IsAbsPropPred2 x := funext fun i => by simp [IsAbsPropPred2, coreArithmeticDef_2886, mulVec, dotProduct]
theorem matrix_eq_lem_2252 (x : IsPolynomialRingsEqPred490 n ℚ) : coeff_deg_sum_mem_lem (M.map Int.cast *ᵥ x) = coreArithmeticDef_2886 M *ᵥ coeff_deg_sum_mem_lem x := funext fun i => by simp [coeff_deg_sum_mem_lem, coreArithmeticDef_2886, mulVec, dotProduct]
theorem matrix_linear_eq_lem_2534 (x : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (matrixMatrixDef_34 M *ᵥ x) = coreArithmeticDef_2886 M *ᵥ mvpoly_poly_eq_lem_10 x := funext fun i => by simp [mvpoly_poly_eq_lem_10, matrixMatrixDef_34, coreArithmeticDef_2886, mulVec, dotProduct]
theorem matrix_linear_eq_lem_7798 (x : IsPolynomialRingsEqPred490 n ℤ) : S σ (IsAbsPropPred2 x) = IsAbsPropPred2 x := funext fun _ => map_intCast σ _
theorem matrix_linear_eq_lem_1762 (x : IsPolynomialRingsEqPred490 n ℚ) : S σ (coeff_deg_sum_mem_lem x) = coeff_deg_sum_mem_lem x := funext fun _ => map_ratCast σ _
theorem matrix_eq_lem_1344 (x : IsPolynomialRingsEqPred490 n ℂ) : S σ (coreArithmeticDef_2886 M *ᵥ x) = coreArithmeticDef_2886 M *ᵥ S σ x :=
  (artin_galois_eq_of_matrix_lem_80 σ x _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_intCast σ _))
theorem matrix_eq_zero_lem_264 (i : Fin n) : IsAbsPropPred2 (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [IsAbsPropPred2, Pi.single_apply]
theorem matrix_mem_lem_142 (i : Fin n) : coeff_deg_sum_mem_lem (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  by_cases h : j = i <;> simp [coeff_deg_sum_mem_lem, Pi.single_apply, h]
theorem convex_measure_eq_lem_6694 : Function.Injective (coeff_deg_sum_mem_lem (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem ArtinGaloisNs846.coreArithmeticDef_2886 {E : IntermediateField ℚ ℂ} {x : IsPolynomialRingsEqPred490 n ℂ} (h : ArtinGaloisNs846 E x) : ArtinGaloisNs846 E (coreArithmeticDef_2886 M *ᵥ x) := fun i =>
  show ∑ j, (M i j : ℂ) * x j ∈ E from sum_mem fun j _ => mul_mem (intCast_mem E _) (h j)
theorem matrix_linear_mem_of_submodule_matrix_lem_24 {Θ : Matrix (Fin m) (Fin n) ℂ} {W : Submodule ℂ (IsPolynomialRingsEqPred490 m ℂ)} (h : ∀ j, Θ *ᵥ Pi.single j 1 ∈ W) (x : IsPolynomialRingsEqPred490 n ℂ) :
    Θ *ᵥ x ∈ W := by
  rw [pi_eq_sum_univ' x, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact W.smul_mem _ (h j)
end

theorem polynomial_rings_ne_zero_of_matrix_abs_lem {Λ : Submodule ℤ (IsPolynomialRingsEqPred490 m ℂ)} (fg : Λ.FG) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (n : ℕ) (L : MatrixMatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ), (Function.Injective fun x => Θ *ᵥ IsAbsPropPred2 x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ IsAbsPropPred2 x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 fg
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ Λ) := ⟨_, ⟨Module.finBasis ℤ Λ⟩⟩
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ IsAbsPropPred2 x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, IsAbsPropPred2, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ IsAbsPropPred2 x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ IsAbsPropPred2 x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → CoreArithmeticNs1920 n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * coreArithmeticDef_2886 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have matrix_linear_le_lem_2338 : ∀ x : IsPolynomialRingsEqPred490 n ℂ, Θ * ∑ i, x i • coreArithmeticDef_2886 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : CoreArithmeticNs1920 n ℤ, Θ * coreArithmeticDef_2886 M = Θ * coreArithmeticDef_2886 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨n, ⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ IsAbsPropPred2 (w i j) = Θ *ᵥ IsAbsPropPred2 (-w j i) by
      rw [show IsAbsPropPred2 (-w j i) = -IsAbsPropPred2 (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, det_sum_eq_of_matrix_lem])) k
  · rw [show coreArithmeticDef_2886 (∑ k, c i k j • c k) = ∑ k, IsAbsPropPred2 (w i j) k • coreArithmeticDef_2886 (c k) from Matrix.ext fun p q => by
      simp only [coreArithmeticDef_2886, IsAbsPropPred2, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show coreArithmeticDef_2886 (c i * c j - c j * c i) = coreArithmeticDef_2886 (c i) * coreArithmeticDef_2886 (c j) - coreArithmeticDef_2886 (c j) * coreArithmeticDef_2886 (c i) from
      Matrix.ext fun p q => by simp [coreArithmeticDef_2886, mul_apply], matrix_linear_le_lem_2338, hw, artin_galois_eq_lem_5694, matrix_linear_eq_lem_4996, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec y, mulVec_mulVec y, ← matrix_linear_le_lem_2338]; rfl
theorem matrixDef {Θ : Matrix (Fin m) (Fin n) ℂ} (ψ : IsPolynomialRingsEqPred490 k ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 m ℂ) (h : ∀ j, ∃ x, Θ *ᵥ IsAbsPropPred2 x = ψ (Pi.single j 1)) :
    ∃ M : Matrix (Fin n) (Fin k) ℤ, ∀ x, Θ *ᵥ coreArithmeticDef_2886 M *ᵥ x = ψ x := by
  choose w hw using h
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := Θ.mulVecLin ∘ₗ (coreArithmeticDef_2886 _).mulVecLin) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, ← hw]
  exact congrArg (Θ *ᵥ ·) (mulVec_single_one _ j)

theorem artin_galois_eq_lem_2448 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {c : ℂ} (h : ∀ σ : LinearRecurrenceNs94, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, sqrtNormIntegralDef⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (sqrtNormIntegralDef 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem den (q : IsPolynomialRingsEqPred490 n ℚ) : ∃ (d : ℤ) (x : IsPolynomialRingsEqPred490 n ℤ), d ≠ 0 ∧ submoduleDef_248 x = (d : ℚ) • q ∧ IsAbsPropPred2 x = (d : ℂ) • coeff_deg_sum_mem_lem q := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose x hx using h
  have : ∀ i, (x i : ℚ) = d * q i := fun i => (hx i).trans (zsmul_eq_mul _ _)
  exact ⟨d, x, nonZeroDivisors.ne_zero hd, funext this, funext fun i => show (x i : ℂ) = d * q i by exact_mod_cast this i⟩
theorem finrank_exists_of_card_abs_lem (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {Θ : Matrix (Fin m) (Fin n) ℂ} (inj : Function.Injective fun x => Θ *ᵥ IsAbsPropPred2 x) (v : IsPolynomialRingsEqPred490 n ℂ)
    (h : ∀ σ, Θ *ᵥ S σ v = 0) : v = 0 := by
  classical
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  refine funext fun k => by_contra fun (d : v k ≠ 0) => ?_
  have a : ∀ ρ, S ρ ((v k)⁻¹ • v) - (v k)⁻¹ • v = 0 := fun ρ => by
    refine ih _ ?_ _ (fun σ => ?_) rfl
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i a => ?_).2 ⟨k, by simpa using d, fun z => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun z => (Finset.mem_filter.1 a).2
        (show ρ ((v k)⁻¹ * v i) - (v k)⁻¹ * v i = 0 by simp [z])⟩
    · exact (Finset.mem_filter.1 z).2 (show ρ ((v k)⁻¹ * v k) - (v k)⁻¹ * v k = 0 by simp [d])
    · simp only [map_sub, artin_galois_eq_lem_8172, mulVec_sub, mulVec_smul, artin_galois_eq_lem_6302, h, smul_zero, sub_zero]
  choose q hq using fun i => artin_galois_eq_lem_2448 a2 (c := ((v k)⁻¹ • v) i) fun ρ => congrFun (sub_eq_zero.1 (a ρ)) i
  obtain ⟨e, x, e0, -, hx⟩ := den q
  rw [show coeff_deg_sum_mem_lem q = (v k)⁻¹ • v from funext hq] at hx
  obtain rfl : x = 0 := inj (show Θ *ᵥ IsAbsPropPred2 x = Θ *ᵥ IsAbsPropPred2 0 by
    rw [hx, mulVec_smul, mulVec_smul, show Θ *ᵥ v = 0 from h (.refl ℂ), show IsAbsPropPred2 0 = (0 : IsPolynomialRingsEqPred490 n ℂ) from funext fun _ => Int.cast_zero]
    simp)
  simpa [IsAbsPropPred2, d, e0] using (congrFun hx k).symm

theorem poly_exists_lem_24 {Q A B : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := matrix_exists_lem_154 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * e * P - t * P' * B * P - Pᵀ * Aᵀ * P'ᵀ * i'
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    linear_combination (norm := noncomm_ring) P * e * P' - i * A * P * P' - A * i)
  rw [show A * B = A * P * (P' * B * P) * P' by linear_combination (norm := noncomm_ring) -(A * i * B * P * P') - A * B * i,
    trace_mul_comm, ← mul_assoc P', ← mul_assoc P', b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

variable {J : IsPolynomialRingsEqPred490 n ℝ} {J' : IsPolynomialRingsEqPred490 m ℝ} {ι : Type} (T : Finset ι)
theorem pull {R : ι → Matrix (Fin m) (Fin n) ℝ} (h : J' ∈ matrix_linear_nonempty_lem_12 L') (hm : ∀ s x, R s * ad L ℝ x = ad L' ℝ (R s *ᵥ x) * R s)
    (hj : ∀ s, R s * ad L ℝ J = ad L' ℝ J' * R s) (inj : ∀ x, (∀ s ∈ T, R s *ᵥ x = 0) → x = 0)
    (cen : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ matrix_linear_nonempty_lem_12 L := by
  have e' : ∀ s (M : CoreArithmeticNs1920 n ℝ), R s * (ad L ℝ J * M) = ad L' ℝ J' * (R s * M) := fun s M => by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  have measurableDef_2 : ∀ s, R s * matrixDef_210 L J = matrixDef_210 L' J' * R s := fun s => by
    rw [matrixDef_210, matrixDef_210, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', hj, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have s0 := fun s => (matrix_linear_eq_lem_5762 h).posSemidef.conjTranspose_mul_mul_same (R s)
  have q : (∑ s ∈ T, (R s)ᴴ * PureShimura.L.matrixMatrixDef_250 L' J' * R s).PosDef := by
    refine .of_dotProduct_mulVec_pos (posSemidef_sum _ fun s _ => s0 s).1 fun v v0 => ?_
    obtain ⟨j, hj⟩ := not_forall.1 (mt (inj v) v0)
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨j, (Classical.not_imp.1 hj).1, ?_⟩
    have := (matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos (Classical.not_imp.1 hj).2
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (inj _ fun s _ => ?_), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pow_three, e', e', Matrix.mul_neg, hj, ← Matrix.neg_mul, ← h.1, pow_three,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_self]
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, matrix_eq_zero_lem_248, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, matrix_linear_eq_lem_290, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, matrix_linear_eq_lem_12614, neg_pos]
    refine poly_exists_lem_24 q ?_ (mt (cen x) x0)
    change _ = -(_ * ad L ℝ (matrixDef_210 L J *ᵥ x))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := matrix_linear_eq_lem_8440 h.1 (matrixDef_210 L' J' *ᵥ R s *ᵥ x)
    rw [coeff_abs_eq_zero_lem h] at t
    have u : (ad L' ℝ (R s *ᵥ x))ᵀ * PureShimura.L.matrixMatrixDef_250 L' J' = -(PureShimura.L.matrixMatrixDef_250 L' J' * ad L' ℝ (matrixDef_210 L' J' *ᵥ R s *ᵥ x)) := by
      rw [PureShimura.L.matrixMatrixDef_250, mul_neg, neg_mul, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, mul_assoc, mul_assoc, t]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ (R s), hm, mulVec_mulVec, measurableDef_2, ← mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hm, transpose_mul, Matrix.mul_assoc (R s)ᵀ, u, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem matrix_linear_mem_of_matrix_lem_78 {Θ : ι → Matrix (Fin m) (Fin n) ℂ} (h : J' ∈ matrix_linear_nonempty_lem_12 L') (re : ∀ s i j, star (Θ s i j) = Θ s i j)
    (hm : ∀ s x y, Θ s *ᵥ B L x y = B L' (Θ s *ᵥ x) (Θ s *ᵥ y)) (hj : ∀ s y, Θ s *ᵥ B L (mvpoly_poly_eq_lem_10 J) y = B L' (mvpoly_poly_eq_lem_10 J') (Θ s *ᵥ y))
    (inj : ∀ x, (∀ s ∈ T, Θ s *ᵥ x = 0) → x = 0) (cen : ∀ x, (∀ y, B L x y = 0) → x = 0) : J ∈ matrix_linear_nonempty_lem_12 L := by
  have e : ∀ s x, mvpoly_poly_eq_lem_10 ((Θ s).map Complex.re *ᵥ x) = Θ s *ᵥ mvpoly_poly_eq_lem_10 x := fun s x =>
    (matrix_linear_eq_of_matrix_lem_1158 _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => conj_eq_iff_re.1 (re s i j)))
  exact pull T (R := fun s => (Θ s).map Complex.re) h
    (fun s x => ext_iff_mulVec.2 fun v => inj_ne_zero_lem_10 (by simp only [← mulVec_mulVec, e, inj_eq_lem_266, hm]))
    (fun s => ext_iff_mulVec.2 fun v => inj_ne_zero_lem_10 (by simp only [← mulVec_mulVec, e, inj_eq_lem_266, hj]))
    (fun x a => inj_ne_zero_lem_10 (inj _ fun s b => (e s x).symm.trans (congrArg mvpoly_poly_eq_lem_10 (a s b)))) fun x a => inj_ne_zero_lem_10 (cen _ fun y => by
      rw [artin_galois_eq_lem_5694, matrix_eq_lem_400, a, Matrix.map_zero _ ofReal_zero, zero_mulVec])

variable {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : J ∈ matrix_linear_nonempty_lem_12 L) (a : ∀ w ∈ W, S val_lt_lem_128 w ∈ W) (b : ∀ w ∈ W, B L (mvpoly_poly_eq_lem_10 J) w ∈ W)
include h a b
open scoped ComplexOrder in
theorem polynomial_rings_dvd_of_mvpoly_poly_lem : ∀ w ∈ W, (∀ x ∈ W, w ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ x = 0) → w = 0 := fun w m z => by_contra fun d => by
  have p := ((artin_galois_lt_lem_414 h.2).dotProduct_mulVec_pos (artin_galois_exists_lem_728 (σ := val_lt_lem_128) d)).ne'
  have e : (-(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(matrix_linear_mem_lem_2370 L ℂ * (1 + (2 : ℂ) • ad L ℂ (mvpoly_poly_eq_lem_10 J) ^ 2)) := by
    rw [matrix_linear_mem_lem_940, matrix_eq_lem_400, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = _
    simp only [map_neg, map_mul, map_add, map_pow, map_one]; rfl
  rw [show star (S val_lt_lem_128 w) = w from artin_galois_eq_lem_6038 w, e, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, ← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, z _ (add_mem (a w m) (W.smul_mem _ (b _ (b _ (a w m))))), neg_zero] at p
  exact p rfl
theorem matrix_linear_exists_lem_22 (s : Lie.Sub L W) {z : IsPolynomialRingsEqPred490 n ℂ} (c : ∀ w ∈ W, B L z w ∈ W) : ∃ u ∈ W, ∀ w ∈ W, B L (z - u) w = 0 := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := complex_analytic_exists_of_submodule_lem W (polynomial_rings_dvd_of_mvpoly_poly_lem h a b) z
  refine ⟨u, u1, fun w d => polynomial_rings_dvd_of_mvpoly_poly_lem h a b _ (by rw [map_sub, LinearMap.sub_apply]; exact sub_mem (c w d) (s u u1 w d)) fun x e => ?_⟩
  rw [det_sum_eq_of_matrix_lem, neg_dotProduct, artin_galois_eq_lem_5694, matrix_eq_lem_1636, neg_neg]
  exact core_arithmetic_eq_lem_20322 _ (s w d x e)

end PureShimura.LT.A
