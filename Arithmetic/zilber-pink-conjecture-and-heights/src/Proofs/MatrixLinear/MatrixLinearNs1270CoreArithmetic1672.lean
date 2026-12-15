import Proofs.MatrixLinear.MatrixLinearNs1270ArtinGaloisJoin
import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomial
open Lie (matrix_linear_le_of_matrix_lem_2)
section
variable {n : ℕ} {ι : Type} (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {U : MatrixLinearNs1520 n} {L : MatrixMatrixSumStruct n}
def coreArithmeticDef_1672 (K : Type) [Field K] [CharZero K] : IsPolynomialRingsEqPred490 n K →ₗ[K] Matrix ι ι K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
theorem matrix_eq_lem_1150 (K : Type) [Field K] [CharZero K] (x : IsPolynomialRingsEqPred490 n ℚ) : coreArithmeticDef_1672 ρ K (fun i => x i) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem matrix_linear_eq_lem_9902 (x : IsPolynomialRingsEqPred490 n ℚ) : coreArithmeticDef_1672 ρ ℝ (matrix_linear_prop_of_prime_lem_26 x) = (ρ x).map Rat.cast := matrix_eq_lem_1150 ρ ℝ x
theorem matrix_eq_lem_1606 (x : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 x) = (coreArithmeticDef_1672 ρ ℝ x).map ofReal := by
  ext a b; simp [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply, mvpoly_poly_eq_lem_10]
theorem matrix_eq_lem_1794 (x : IsPolynomialRingsEqPred490 n ℚ) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) = fun i => (x i : ℂ) := funext fun _ => ofReal_ratCast _
theorem matrix_linear_iff_lem_426 {x : IsPolynomialRingsEqPred490 n ℝ} : mvpoly_poly_eq_lem_10 x ∈ core_arithmetic_le_lem U ↔ x ∈ matrixLinearDef_666 U :=
  ⟨fun h => matrix_linear_iff_lem_1258.2 fun φ => convex_measure_iff_lem_52.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
    fun h => convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem submodule_le_lem_38 {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ x ∈ U, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ W) : core_arithmetic_le_lem U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem matrix_linear_mem_lem_378 (τ : ℂ ≃+* ℂ) {x : IsPolynomialRingsEqPred490 n ℂ} (h : x ∈ core_arithmetic_le_lem U) : τ ∘ x ∈ core_arithmetic_le_lem U :=
  convex_measure_iff_lem_52.2 fun φ => convex_measure_iff_lem_52.1 h (φ ∘ₗ τ.toAddMonoidHom.toRatLinearMap)
theorem matrix_linear_eq_lem_9224 (τ : ℂ ≃+* ℂ) (x y : IsPolynomialRingsEqPred490 n ℂ) : τ ∘ matrix_linear_le_of_matrix_lem_2 L ℂ x y = matrix_linear_le_of_matrix_lem_2 L ℂ (τ ∘ x) (τ ∘ y) := funext fun i => by
  simp [matrix_linear_le_of_matrix_lem_2, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem matrix_eq_lem_2468 (u v : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (ad L ℝ u *ᵥ v) = matrix_linear_le_of_matrix_lem_2 L ℂ (mvpoly_poly_eq_lem_10 u) (mvpoly_poly_eq_lem_10 v) := by rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_400, matrix_linear_eq_of_matrix_lem_1158]
theorem submodule_mem_lem_132 {s : Set (IsPolynomialRingsEqPred490 n ℂ)} {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ x ∈ s, ∀ y ∈ s, matrix_linear_le_of_matrix_lem_2 L ℂ x y ∈ W) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, matrix_linear_le_of_matrix_lem_2 L ℂ x y ∈ W := fun x a y b => by
  induction a using Submodule.span_induction with
  | mem x a => exact Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin).2 (fun z c => h x a z c) b
  | zero => rw [matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ p q => rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem p q
  | smul c _ _ p => rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact W.smul_mem c p
end
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
theorem submodule_eq_lem_98 (h : D.Sub U) : Lie.Sub D.L (core_arithmetic_le_lem U) := submodule_mem_lem_132 (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← matrix_eq_lem_2468, matrix_linear_eq_lem_6016]; exact matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 (h x a z b)))
theorem matrix_linear_exists_lem_1306 {z : IsPolynomialRingsEqPred490 D.n ℂ} {s : ℂ} (s1 : s * s = 1) (h : D.artinGaloisDef_152 y *ᵥ z = (I * s) • z) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ z = z ∨ D.pm y *ᵥ z = z := by
  refine (mul_self_eq_one_iff.1 s1).imp (fun e => ?_) fun e => ?_ <;> subst e <;>
    simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul] <;>
    match_scalars <;> linear_combination -I_mul_I

section
variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {P : Type} [Ring P] [Algebra ℂ P]
  (j : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] P) (T : (ℂ ≃+* ℂ) → P →+* P) (T1 : ∀ τ x, T τ (j x) = j (τ ∘ x)) (t : D.CoreArithmeticNs236 U y)
  (hb : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem U, j (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) = j x * j z - j z * j x)
  (hs : ∀ x ∈ core_arithmetic_le_lem U, D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x ∨ D.pm y *ᵥ x = x → j x ^ 2 = 0)
include fx T1 t hb hs
theorem submodule_abs_eq_zero_lem_2 : core_arithmetic_le_lem U = Submodule.span ℂ {x ∈ core_arithmetic_le_lem U | j x ^ 2 = 0} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ a => a.1)
  generalize e : Submodule.span ℂ {x ∈ core_arithmetic_le_lem U | j x ^ 2 = 0} = W
  have m : ∀ x ∈ core_arithmetic_le_lem U, j x ^ 2 = 0 → x ∈ W := fun x a b => e ▸ Submodule.subset_span ⟨a, b⟩
  have s := submodule_eq_lem_98 t.1.2.1
  have a1 : ∀ x ∈ core_arithmetic_le_lem U, j x ^ 2 = 0 → ∀ z ∈ core_arithmetic_le_lem U, j z ^ 2 = 0 →
      z + matrix_linear_le_of_matrix_lem_2 D.L ℂ x z + (2 : ℂ)⁻¹ • matrix_linear_le_of_matrix_lem_2 D.L ℂ x (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) ∈ W := fun x a b z c d => by
    refine m _ (add_mem (add_mem c (s x a z c)) (Submodule.smul_mem _ _ (s x a _ (s x a z c)))) ?_
    rw [map_add, map_add, map_smul, hb x a _ (s x a z c), hb x a z c]
    generalize j x = X, j z = Z at b d
    rw [show X * (X * Z - Z * X) - (X * Z - Z * X) * X = (2 : ℂ) • -(X * Z * X) by
      rw [two_smul]; linear_combination (norm := noncomm_ring) b * Z + Z * b, inv_smul_smul₀ two_ne_zero]
    linear_combination (norm := noncomm_ring) (1 + X) * d * (1 - X) - (1 + X) * Z * b * Z * (1 - X)
  have w : Lie.Sub D.L W := fun x a z b => submodule_mem_lem_132 (by
    rintro x ⟨a, b⟩ z ⟨c, d⟩
    have := W.smul_mem 2⁻¹ (sub_mem (a1 x a b z c d) (a1 (-x) (neg_mem a) (by rw [map_neg, neg_sq, b]) z c d))
    simp only [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg, neg_neg] at this ⊢
    convert this using 1; module) x (e ▸ a) z (e ▸ b)
  obtain ⟨U', u⟩ : ∃ U' : MatrixLinearNs1520 D.n, ∀ x, x ∈ U' ↔ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [matrix_eq_lem_1794]; rfl⟩
  have d : W ≤ core_arithmetic_le_lem U' := finrank_exists_of_card_abs_lem fx (fun τ x a => by
    rw [← e] at a
    induction a using Submodule.span_induction with
    | mem x a => exact m _ (matrix_linear_mem_lem_378 τ a.1) (by rw [← T1, ← map_pow, a.2, map_zero])
    | zero => rw [show τ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ a b => exact (show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _) ▸ add_mem a b
    | smul c x _ a => exact (show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _) ▸ W.smul_mem _ a)
    fun q a => by rw [← matrix_eq_lem_1794] at a ⊢; exact matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 ((u q).2 a))
  refine submodule_le_lem_38 fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => matrix_linear_iff_lem_426.1 (d ?_)) a)
  · rw [← matrix_linear_eq_lem_6016, matrix_eq_lem_2468]; exact w _ ((u x).1 a) _ ((u z).1 b)
  have k : ∀ s : ℂ, s * s = 1 → mvpoly_poly_eq_lem_10 x - (I * s) • mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ x) ∈ W := fun s s1 => by
    have c := sub_mem (matrix_linear_iff_lem_426.2 a.1) (Submodule.smul_mem _ (I * s) (matrix_linear_iff_lem_426.2 (matrix_linear_mem_of_submodule_lem_232 t.1.2.2 x a.1)))
    refine m _ c (hs _ c (matrix_linear_exists_lem_1306 s1 ?_))
    rw [PolynomialRingsNs280.artinGaloisDef_152, mulVec_sub, mulVec_smul, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_10982 t.1.1 a.2,
      show mvpoly_poly_eq_lem_10 (-x) = -mvpoly_poly_eq_lem_10 x from funext fun _ => ofReal_neg _]
    match_scalars
    · linear_combination s * s * I_mul_I - s1
    · ring
  convert W.smul_mem 2⁻¹ (add_mem (k 1 (one_mul 1)) (k (-1) (by simp))) using 1; module
theorem bij_exists_lem_6 (MatrixLinearNs352 : ∀ τ (c : ℂ) a, T τ (c • a) = τ c • T τ a) : ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] CoreArithmeticNs1920 m ℚ)
    (v₀ : Fin m → ℂ) (Λ : Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U) →ₐ[ℂ] CoreArithmeticNs1920 m ℂ), Function.Bijective (fun a => Λ a *ᵥ v₀) ∧
      ∀ x (h : x ∈ core_arithmetic_le_lem U), coreArithmeticDef_1672 ρ ℂ x = Λ ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := by
  classical
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := exists_linearIndependent ℂ {x ∈ core_arithmetic_le_lem U | j x ^ 2 = 0}
  rw [← submodule_abs_eq_zero_lem_2 fx j T T1 t hb hs] at s2
  have := witt_subspace_eq_lem_2272.setFinite.fintype
  have k : Fintype.card s ≤ D.n := by simpa using witt_subspace_eq_lem_2272.fintype_card_le_finrank
  have prodDef_92 : ∀ x ∈ core_arithmetic_le_lem U, j x ∈ Submodule.span ℂ (Set.range fun i : s => j i) := fun x a => by
    rw [← Set.image_eq_range, ← Submodule.map_span, s2]; exact ⟨x, a, rfl⟩
  have le : (Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U)).toSubmodule ≤ _ := fun a h => card_mem_lem_2 (x := fun i : s => j i) (e := 1)
    (fun i l => by rw [← hb _ (s1 i.2).1 _ (s1 l.2).1]; exact prodDef_92 _ (submodule_eq_lem_98 t.1.2.1 _ (s1 i.2).1 _ (s1 l.2).1))
    (fun i => by rw [(s1 i.2).2]; exact zero_mem _)
    (Algebra.adjoin_le (by rintro _ ⟨x, a, rfl⟩; exact Algebra.span_le_adjoin _ _ (prodDef_92 x a)) h)
  have linear_recurrence_eq_lem_96 := Module.Finite.span_of_finite ℂ (Set.finite_range fun f : Fin (Fintype.card s * 1) → Option s =>
    (List.ofFn fun l => (f l).elim 1 fun i : s => j i).prod)
  have : FiniteDimensional ℂ (Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U)) := Submodule.finiteDimensional_of_le le
  have rk : Module.finrank ℂ (Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U)) ≤ (D.n + 1) ^ D.n :=
    ((Submodule.finrank_mono le).trans (finrank_range_le_card _)).trans (by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, mul_one]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k))
  have q : ∀ τ x, T τ (j (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x))) = j (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) := fun τ x => by
    rw [T1, matrix_eq_lem_1794]; congr 1; exact funext fun _ => map_ratCast τ _
  let j' : core_arithmetic_le_lem U →ₗ[ℂ] Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U) := (j ∘ₗ (core_arithmetic_le_lem U).subtype).codRestrict
    (Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U)).toSubmodule fun x => Algebra.subset_adjoin ⟨x, x.2, rfl⟩
  obtain ⟨R, hR⟩ := j'.exists_extend
  replace hR : ∀ x (h : x ∈ core_arithmetic_le_lem U), R x = ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := fun x h => LinearMap.congr_fun hR ⟨x, h⟩
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := exists_linearIndependent ℂ {a : Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U) | ∀ τ, T τ a = a}
  have top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : F → _)) := by
    rw [Subtype.range_coe, f2]
    have g : ∀ a : Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U), (∀ τ, T τ a = a) →
      a ∈ Submodule.span ℂ {a : Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U) | ∀ τ, T τ a = a} := fun a h => Submodule.subset_span h
    rintro ⟨a, h⟩ -
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨x, h, rfl⟩ := h
      rw [← hR x h]
      refine Submodule.mem_comap.1 (submodule_le_lem_38 (fun x a => Submodule.mem_comap.2 (g _ fun τ => ?_)) h)
      rw [hR _ (matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 a))]; exact q τ x
    | algebraMap r =>
      have := Submodule.smul_mem _ r (g 1 fun τ => map_one (T τ))
      rwa [← Algebra.algebraMap_eq_smul_one] at this
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b =>
      have := Submodule.mul_mem_mul a b
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, c, b, d, rfl⟩ τ
      exact (map_mul (T τ) _ _).trans (congrArg₂ _ (c τ) (d τ))
  have := linear_recurrence_eq_lem_228.setFinite.fintype
  obtain ⟨b, mvpoly_poly_eq_lem_1986⟩ : ∃ b : Module.Basis (Fin (Fintype.card F)) ℂ (Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U)), ∀ i τ, T τ (b i) = b i :=
    ⟨(Module.Basis.mk linear_recurrence_eq_lem_228 top).reindex (Fintype.equivFin F), fun i => by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact f1 (Subtype.prop _)⟩
  have IsMvpolyPolyCoeffNeZeroPred : ∀ a : Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U), (∀ τ, T τ a = a) → ∀ i, ∃ r : ℚ, (r : ℂ) = b.repr a i := fun a h i =>
    fx _ fun τ => by
      have : ∑ i, τ (b.repr a i) • b i = a := Subtype.ext (by
        conv_rhs => rw [← h τ, ← b.sum_repr a]
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, MatrixLinearNs352, mvpoly_poly_eq_lem_1986])
      conv_rhs => rw [← this, b.repr_sum_self]
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine ⟨_, linear_recurrence_eq_lem_228.fintype_card_le_finrank.trans rk, φ.mapMatrix ∘ₗ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R).restrictScalars ℚ ∘ₗ
    (Algebra.linearMap ℚ ℂ).compLeft _, b.repr 1, Algebra.leftMulMatrix b, ?_, fun x h => ?_⟩
  · simp only [Algebra.leftMulMatrix_mulVec_repr, mul_one]; exact b.equivFun.bijective
  rw [← hR x h]
  refine submodule_le_lem_38 (W := LinearMap.eqLocus _ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R)) (fun x a => ?_) h
  rw [LinearMap.mem_eqLocus, matrix_eq_lem_1794, matrix_eq_lem_1150]
  ext r s
  change (φ (Algebra.leftMulMatrix b (R fun i => x i) r s) : ℂ) = Algebra.leftMulMatrix b (R fun i => x i) r s
  obtain ⟨c, e⟩ := IsMvpolyPolyCoeffNeZeroPred (R (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) * b s) (fun τ => by
    rw [hR _ (matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 a))]; exact (map_mul (T τ) _ _).trans (congrArg₂ _ (q τ x) (mvpoly_poly_eq_lem_1986 s τ))) r
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← matrix_eq_lem_1794, ← e]
  exact congrArg _ (LinearMap.congr_fun hφ c)
end

def absDef_436 {m : ℕ} (τ : ℂ ≃+* ℂ) (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ) : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ where
  toFun x := τ.symm.mapMatrix (σ (τ ∘ x))
  map_add' x z := by rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, map_add, map_add]
  map_smul' c x := by
    rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, map_smul]; ext; simp
theorem matrix_exists_lem_294 {m : ℕ} (τ : ℂ ≃+* ℂ) {σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ} (h : PolynomialRingsNs272 y U σ) : PolynomialRingsNs272 y U (absDef_436 τ σ) := fun x a =>
  ⟨fun z b => by
    change τ.symm.mapMatrix (σ (τ ∘ _)) = _
    rw [matrix_linear_eq_lem_9224, (h _ (matrix_linear_mem_lem_378 τ a)).1 _ (matrix_linear_mem_lem_378 τ b), map_sub, map_mul, map_mul]; rfl, fun p τ' => by
    change τ.symm.mapMatrix (σ ((τ'.trans τ) ∘ x)) ^ 2 = 0
    rw [← map_pow, (h x a).2 p, map_zero]⟩
theorem convex_measure_eq_lem (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.CoreArithmeticNs236 U y) :
    ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] CoreArithmeticNs1920 m ℚ) (v₀ : Fin m → ℂ), PolynomialRingsNs272 y U (coreArithmeticDef_1672 ρ ℂ) ∧
      Set.BijOn (fun A : CoreArithmeticNs1920 m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' core_arithmetic_le_lem U)) Set.univ ∧
      ∀ m' (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m' ℂ), PolynomialRingsNs272 y U σ →
        ∃ f : Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' core_arithmetic_le_lem U) →ₐ[ℂ] CoreArithmeticNs1920 m' ℂ, ∀ x (h : x ∈ core_arithmetic_le_lem U), f ⟨_, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ = σ x := by
  let S := Σ m, {σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ // PolynomialRingsNs272 y U σ}
  let j : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ∀ s : S, CoreArithmeticNs1920 s.1 ℂ := LinearMap.pi fun s => s.2.1
  have hb : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem U, j (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) = j x * j z - j z * j x := fun x a z b =>
    funext fun s => (s.2.2 x a).1 z b
  obtain ⟨m, hm, ρ, v₀, Λ, l1, sqrtNormIntegralDef⟩ := bij_exists_lem_6 fx j (fun τ => RingHom.pi fun s => τ.toRingHom.mapMatrix.comp
      (Pi.evalRingHom (fun s : S => CoreArithmeticNs1920 s.1 ℂ) ⟨s.1, absDef_436 τ s.2.1, matrix_exists_lem_294 τ s.2.2⟩))
    (fun τ x => funext fun s => Matrix.ext fun _ _ => τ.apply_symm_apply _) t hb
    (fun x a p => funext fun s => (s.2.2 x a).2 p (.refl ℂ)) fun τ c a => funext fun s => Matrix.ext fun _ _ => map_mul τ _ _
  have i : Function.Injective Λ := fun a b e => l1.1 (congrArg (· *ᵥ v₀) e)
  have e : Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' core_arithmetic_le_lem U) = Λ.range := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    congr 1; ext A
    exact ⟨fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, (sqrtNormIntegralDef x a).symm.trans b⟩,
      fun ⟨_, ⟨x, a, b⟩, c⟩ => ⟨x, a, (sqrtNormIntegralDef x a).trans ((congrArg Λ (Subtype.ext b)).trans c)⟩⟩
  refine ⟨m, hm, ρ, v₀, fun x a => ⟨fun z b => ?_, fun p τ => ?_⟩, ?_, fun m' σ h => ⟨((Pi.evalAlgHom ℂ (fun s : S => CoreArithmeticNs1920 s.1 ℂ)
    ⟨m', σ, h⟩).comp (Subalgebra.val _)).comp ((AlgEquiv.ofInjective Λ i).symm.toAlgHom.comp (Subalgebra.inclusion e.le)),
    fun x a => ?_⟩⟩
  · rw [sqrtNormIntegralDef x a, sqrtNormIntegralDef z b, sqrtNormIntegralDef _ (submodule_eq_lem_98 t.1.2.1 x a z b), ← map_mul, ← map_mul, ← map_sub]
    exact congrArg Λ (Subtype.ext (hb x a z b))
  · rw [sqrtNormIntegralDef _ (matrix_linear_mem_lem_378 τ a), ← map_pow, ← map_zero Λ]
    exact congrArg Λ (Subtype.ext (funext fun s => (s.2.2 x a).2 p τ))
  · rw [e]
    refine ⟨fun _ _ => trivial, ?_, fun v _ => ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; exact congrArg Λ (l1.1 h)
    · obtain ⟨a, h⟩ := l1.2 v; exact ⟨_, ⟨a, rfl⟩, h⟩
  · exact congrArg (fun a : Algebra.adjoin ℂ (j '' core_arithmetic_le_lem U) => a.1 ⟨m', σ, h⟩)
      ((AlgEquiv.ofInjective Λ i).symm_apply_eq.2 (Subtype.ext (sqrtNormIntegralDef x a) :
        Subalgebra.inclusion e.le ⟨_, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩ = AlgEquiv.ofInjective Λ i ⟨j x, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩))

end PureShimura.MatrixLinearNs1270
