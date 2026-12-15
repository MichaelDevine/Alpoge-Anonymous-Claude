import Proofs.CoreArithmetic.QCoreArithmeticMem
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq
import Proofs.PolynomialRings.ArtinGaloisNs1548PolynomialRingsNs1260
import Proofs.LinearRecurrence.LinearRecurrenceNs146ComplexAnalyticEq
import Proofs.MatrixLinear.MatrixLinearNs2288MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearExists
import Proofs.CoreArithmetic.MatrixLinearNs806LinearRecurrenceEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.MatrixLinear.MatrixLinearNs1610MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1796MatrixLinearIff
import Proofs.PolynomialRings.PolynomialRingsNs392CoreArithmetic352
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.ArtinGalois.FArtinGalois2266

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs646
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.LT.A (B artin_galois_eq_lem_5694 IsAbsPropPred2 coreArithmeticDef_2886 matrix_eq_lem_230 matrix_eq_lem_372 matrix_eq_zero_lem_264 matrix_eq_lem_2240 artin_galois_iff_lem_40)
open PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 (submodule_le_lem_38 matrix_linear_iff_lem_1016 linear_recurrence_eq_zero_lem_28 coreArithmeticDef_224)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_linear_eq_of_matrix_lem_974 matrix_inj_eq_lem_4 core_arithmetic_exists_lem_586 core_arithmetic_exists_lem_184 CoreArithmeticNs3214 MatrixLinearNs1490 Pair PolynomialRingsNs756 matrixLinearDef_486 card_abs_prod_le_lem artin_galois_eq_lem_6518)
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 core_arithmetic_eq_lem_19866)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear coeff_deg_sum_mem_lem)
open PureShimura.Top.U (matrix_linear_eq_of_matrix_lem_294)

variable {n m N p : ℕ} {L : MatrixMatrixSumStruct n}
section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, CoreArithmeticNs226 p → Prop}
theorem prime_eq_lem_202 (h : IsPrimeValExistsPred4 P) : PolynomialRingsNs402 fun p v => P p v.V := h.imp fun _ a => ⟨a.1, fun p b c V d _ => a.2 p b c V d⟩
theorem matrix_linear_eq_of_prime_lem_28 (h : PolynomialRingsNs402 R) (k : ∀ p v, p.Prime → R p v → R' p v) : PolynomialRingsNs402 R' :=
  h.imp fun _ a => ⟨a.1, fun p b c V d l => k p _ b (a.2 p b c V d l)⟩
theorem matrix_linear_eq_lem_9710 (h : PolynomialRingsNs402 R) (k : PolynomialRingsNs402 R') : PolynomialRingsNs402 fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem matrix_linear_eq_lem_5476 {ι : Type} [Finite ι] {R : ι → ∀ p, CoreArithmeticNs226 p → Prop} (h : ∀ i, PolynomialRingsNs402 (R i)) : PolynomialRingsNs402 fun p v => ∀ i, R i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem prime_coprime_val_eq_lem (h : 0 < N) : PolynomialRingsNs402 fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem prime_val_mem_of_coprime_lem {v : CoreArithmeticNs226 p} (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_eq_of_prime_lem_42 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem matrix_linear_mem_lem_848 {c : ℂ} (h : IsAlgebraic ℚ c) : PolynomialRingsNs402 fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine matrix_linear_eq_of_prime_lem_28 (prime_coprime_val_eq_lem (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, prime_val_mem_of_coprime_lem a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem matrix_linear_prop_of_prime_lem_28 {ι : Type} [Finite ι] {R : ι → ∀ p, CoreArithmeticNs226 p → Prop} (h : ∀ i, ComplexAnalyticNs6 (R i)) (k : PolynomialRingsNs402 R') {Q : ∀ p, CoreArithmeticNs226 p → Prop}
    (q : ∀ p v, p.Prime → (∀ i, R i p v) → R' p v → Q p v) : ComplexAnalyticNs6 Q := by
  choose K f a using h
  exact ⟨⨆ i, K i, inferInstance, matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_5476 a) k) fun p v b c s =>
    q p v b (fun i => c.1 i fun x t => s x (le_iSup K i t)) c.2⟩
end
theorem matrix_eq_lem_2252 (A B : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem (A * B) = coeff_deg_sum_mem_lem A * coeff_deg_sum_mem_lem B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_eq_lem_2004 (A B : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem (A - B) = coeff_deg_sum_mem_lem A - coeff_deg_sum_mem_lem B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem matrix_mem_lem_142 : coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem matrix_linear_lt_lem_400 (O : Subring ℂ) (i j : Fin n) : (1 : CoreArithmeticNs1920 n ℂ) i j ∈ O := by by_cases q : i = j <;> simp [one_apply, q]
def IsAbsIffPred30 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0
theorem IsAbsExistsPred256 {y : IsPolynomialRingsEqPred490 n ℂ} (h : ad L ℂ y ^ 3 = -ad L ℂ y) {a b : ℂ} (e : a ^ 2 + b ^ 2 = 2 * b) :
    MatrixLinearNs2814 L (1 + a • ad L ℂ y + b • ad L ℂ y ^ 2) := fun x => by
  have g1 := matrix_linear_eq_lem_1810 h x
  have g2 := matrix_linear_eq_lem_11942 h x
  simp only [add_mulVec, one_mulVec, smul_mulVec, pow_two, pow_three, ← mulVec_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_4996, mul_assoc] at h g1 g2 ⊢
  generalize ad L ℂ y = A at *
  generalize ad L ℂ x = X at *
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, h, g1, g2, mul_neg]
  match_scalars <;> first | ring1 | linear_combination e | linear_combination -e

theorem complex_analytic_eq_lem_252 (U : MatrixLinearNs1520 n) : ∃ P : CoreArithmeticNs1920 n ℤ, ∀ x, matrixMatrixDef_106 P *ᵥ x ∈ U ∧ (x ∈ U → matrixMatrixDef_106 P *ᵥ x = x) := by
  let f : IsPolynomialRingsEqPred490 n ℤ →ₗ[ℤ] IsPolynomialRingsEqPred490 n ℚ ⧸ U := U.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have k : ∀ a, f.rangeRestrict a = 0 ↔ submoduleDef_248 a ∈ U := fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  have : IsAddTorsionFree (IsPolynomialRingsEqPred490 n ℚ ⧸ U) := .of_isTorsionFree ℚ _
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun x => ?_⟩
  obtain ⟨d, a, -, d0, q, -⟩ := core_arithmetic_exists_lem_586 x x
  have d1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← U.smul_mem_iff d1, ← U.smul_mem_iff (x := x) d1, ← MatrixLinearNs806.matrix_linear_eq_of_ideal_lem d0, ← mulVec_smul, ← q, ← matrix_linear_eq_of_matrix_lem_974, ← k, ← k,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact ⟨sub_eq_zero.2 (LinearMap.congr_fun e _).symm, fun z => by rw [z, map_zero, sub_zero]; rfl⟩

structure MatrixLinearNs2632 where
  O : Subring ℂ
  I : AddSubgroup ℂ
  mul : ∀ a ∈ O, ∀ b ∈ I, a * b ∈ I
  le : ∀ a ∈ I, a ∈ O
def matrixLinearDef_1376 (O : Subring ℂ) (π : ℕ) : MatrixLinearNs2632 := ⟨O, O.toAddSubgroup.map (AddMonoidHom.mulLeft (π : ℂ)),
  by rintro a u _ ⟨w, v, rfl⟩; exact ⟨a * w, O.mul_mem u v, mul_left_comm _ _ _⟩, by rintro _ ⟨w, v, rfl⟩; exact mul_mem (natCast_mem O π) v⟩
def IsMatrixLinearLePred76 (V : ValuationSubring ℂ) : MatrixLinearNs2632 := ⟨V.toSubring, ⟨⟨⟨{a | V.valuation a < 1}, fun u v => V.valuation.map_add_lt u v⟩, by simp⟩,
  fun u => by simpa using u⟩, fun a u b v => (map_mul V.valuation a b).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 u)).trans_lt v), fun a u => (V.valuation_le_one_iff a).1 (le_of_lt u)⟩
def deriv_coeff_abs_mem_lem (p : ℕ) : Subring ℂ where
  carrier := {a | ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * a = z}
  mul_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, z * w, by rw [Int.cast_mul, ← e, ← f]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, p ^ l * z + p ^ k * w, by push_cast; rw [← e, ← f]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, z, e⟩ => ⟨k, -z, by rw [Int.cast_neg, ← e, mul_neg]⟩
theorem matrix_linear_iff_lem_632 (p0 : p ≠ 0) {α β : CoreArithmeticNs1920 n ℚ} : Eqv p N α β ↔ ∀ i j, (coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem β) i j ∈ (matrixLinearDef_1376 (deriv_coeff_abs_mem_lem p) N).I := by
  have p1 : ∀ k : ℕ, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Nat.cast_ne_zero.2 p0)
  refine ⟨fun ⟨k, A, e⟩ i j => ⟨A i j / p ^ k, ⟨k, _, mul_div_cancel₀ _ (p1 k)⟩, ?_⟩, fun h => ?_⟩
  · show (N : ℂ) * _ = _
    rw [← mul_div_assoc, div_eq_iff (p1 k), mul_comm _ (_ ^ k)]
    simpa using (congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)).symm
  have : ∀ i j, ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * (coeff_deg_sum_mem_lem α - coeff_deg_sum_mem_lem β) i j = N * z := fun i j =>
    let ⟨w, ⟨k, z, e⟩, f⟩ := h i j; ⟨k, z, by rw [← f, ← e]; exact mul_left_comm _ _ _⟩
  choose k z e using this
  obtain ⟨K, b⟩ := (Set.finite_range fun x : Fin n × Fin n => k x.1 x.2).bddAbove
  refine ⟨K, of fun i j => p ^ (K - k i j) * z i j, Matrix.ext fun i j => Rat.cast_injective (α := ℂ) ?_⟩
  have := congrArg ((p : ℂ) ^ (K - k i j) * ·) (e i j)
  simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (b ⟨(i, j), rfl⟩)] at this
  simpa [mul_assoc, mul_left_comm] using this
theorem matrix_eq_lem_2550 {k : ℕ} (A : CombinatoricsGraphNs978 m n ℤ) (A' : CombinatoricsGraphNs978 n k ℤ) : coreArithmeticDef_2886 (A * A') = coreArithmeticDef_2886 A * coreArithmeticDef_2886 A' := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem matrix_dvd_lem_16 (A : CoreArithmeticNs1920 n ℤ) : coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) = coreArithmeticDef_2886 A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem witt_subspace_ne_zero_lem_262 (A : CombinatoricsGraphNs978 m n ℤ) {x : IsPolynomialRingsEqPred490 n ℤ} {z : ℤ} (h : ∀ i, z ∣ x i) (i) : z ∣ (A *ᵥ x) i :=
  show z ∣ ∑ j, A i j * x j from Finset.dvd_sum fun j _ => (h j).mul_left _
theorem mvpoly_poly_eq_lem_1066 {φ : CombinatoricsGraphNs978 n m ℤ} {δ : CoreArithmeticNs1920 n ℚ} {δ₁ : CoreArithmeticNs1920 m ℚ} (e : δ * matrixMatrixDef_106 φ = matrixMatrixDef_106 φ * δ₁) : coeff_deg_sum_mem_lem δ * coreArithmeticDef_2886 φ = coreArithmeticDef_2886 φ * coeff_deg_sum_mem_lem δ₁ := by
  rw [← show Top.U.mvpolyPolyMvpolyDef_106 ℂ (matrixMatrixDef_106 φ) = coreArithmeticDef_2886 φ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (Top.U.matrix_eq_lem_2100 δ _).symm.trans ((congrArg (Top.U.mvpolyPolyMvpolyDef_106 ℂ) e).trans (Top.U.matrix_eq_lem_2100 _ δ₁))
theorem submodule_eq_lem_434 (k : ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : submoduleDef_248 (k • a) = (k : ℚ) • submoduleDef_248 a := funext fun _ => Int.cast_mul _ _
def IsAbsExistsPred10 (W : Submodule ℤ (IsPolynomialRingsEqPred490 n ℤ)) : MatrixLinearNs1520 n where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∃ a ∈ W, submoduleDef_248 a = (d : ℚ) • x}
  add_mem' := by
    rintro x y ⟨d, d0, a, u, e⟩ ⟨d', d1, a', u', e'⟩
    refine ⟨d * d', mul_pos d0 d1, (d' : ℤ) • a + (d : ℤ) • a', add_mem (W.smul_mem _ u) (W.smul_mem _ u'), ?_⟩
    rw [show submoduleDef_248 ((d' : ℤ) • a + (d : ℤ) • a') = submoduleDef_248 _ + submoduleDef_248 _ from funext fun _ => Int.cast_add _ _, submodule_eq_lem_434, submodule_eq_lem_434, e, e']
    push_cast; module
  zero_mem' := ⟨1, one_pos, 0, zero_mem _, by rw [MatrixLinearNs806.mvpoly_poly_iff_lem_62, smul_zero]⟩
  smul_mem' := by
    rintro q x ⟨d, d0, a, u, e⟩
    exact ⟨d * q.den, mul_pos d0 q.den_pos, q.num • a, W.smul_mem _ u, by
      rw [submodule_eq_lem_434, e, smul_smul, smul_smul, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, mul_comm]⟩
theorem matrix_linear_eq_lem_3098 (a : IsPolynomialRingsEqPred490 n ℤ) : coreArithmeticDef_2886 (ad L ℤ a) = ad L ℂ (IsAbsPropPred2 a) := MatrixLinearNs806.matrix_eq_lem_2750 L (Int.castRingHom ℂ) a
theorem matrix_linear_eq_lem_1700 (a : IsPolynomialRingsEqPred490 n ℤ) : LT.A.coeff_deg_sum_mem_lem (submoduleDef_248 a) = IsAbsPropPred2 a := funext fun _ => Rat.cast_intCast _
theorem matrix_linear_mem_lem_2686 (a b : IsPolynomialRingsEqPred490 n ℤ) : submoduleDef_248 (ad L ℤ a *ᵥ b) = ad L ℚ (submoduleDef_248 a) *ᵥ submoduleDef_248 b :=
  (matrix_linear_eq_of_matrix_lem_974 _ _).trans (congrArg (· *ᵥ submoduleDef_248 b) (MatrixLinearNs806.matrix_eq_lem_2750 L (Int.castRingHom ℚ) a))

namespace MatrixLinearNs2632
variable (J : MatrixLinearNs2632) {A : CombinatoricsGraphNs978 m n ℂ} {x : IsPolynomialRingsEqPred490 n ℂ}
theorem coreArithmeticDef_730 (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.O :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_mem (a i j) (b j)
theorem sum_mem_lem_736 (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.I) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => J.mul _ (a i j) _ (b j)
theorem matrixLinearDef_28 (a : ∀ i j, A i j ∈ J.I) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_comm (x j) _ ▸ J.mul _ (b j) _ (a i j)
theorem matrix_linear_mem_lem_1936 (A : CombinatoricsGraphNs978 m n ℤ) (i j) : coreArithmeticDef_2886 A i j ∈ J.O := intCast_mem _ _
theorem matrix_mem_lem_46 (b : ∀ i, x i ∈ J.O) (i j) : ad L ℂ x i j ∈ J.O := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (b k) (intCast_mem _ _)
theorem matrix_mem_lem_58 (b : ∀ i, x i ∈ J.I) (i j) : ad L ℂ x i j ∈ J.I := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => (mul_comm _ _).subst (motive := (· ∈ J.I)) (J.mul _ (intCast_mem _ (L.c k i j)) _ (b k))
variable (hN : (N : ℂ) ∈ J.I)
include hN
theorem val_iff_lem_160 {z : ℤ} (h : (N : ℤ) ∣ z) : (z : ℂ) ∈ J.I := by
  obtain ⟨w, rfl⟩ := h
  rw [mul_comm, Int.cast_mul, Int.cast_natCast]; exact J.mul _ (intCast_mem _ w) _ hN
theorem polynomial_rings_eq_lem_78 {A A' : CombinatoricsGraphNs978 m n ℤ} (h : MatrixLinearNs774 N A A') (i j) : (coreArithmeticDef_2886 A - coreArithmeticDef_2886 A') i j ∈ J.I := by
  have := J.val_iff_lem_160 hN (h i j); rwa [Matrix.sub_apply, Int.cast_sub] at this
theorem matrix_linear_mem_lem_2580 {u : CoreArithmeticNs1920 n ℤ} (h : ∀ a, MatrixLinearNs774 N (u * ad L ℤ a) (ad L ℤ (u *ᵥ a) * u)) (b : ∀ i, x i ∈ J.O) (i j) :
    (coreArithmeticDef_2886 u * ad L ℂ x - ad L ℂ (coreArithmeticDef_2886 u *ᵥ x) * coreArithmeticDef_2886 u) i j ∈ J.I := by
  let F := LinearMap.mulLeft ℂ (coreArithmeticDef_2886 u) ∘ₗ matrixDef_478 L ℂ - LinearMap.mulRight ℂ (coreArithmeticDef_2886 u) ∘ₗ matrixDef_478 L ℂ ∘ₗ (coreArithmeticDef_2886 u).mulVecLin
  show F x i j ∈ _
  rw [pi_eq_sum_univ' x, map_sum, Matrix.sum_apply]
  refine sum_mem fun k _ => ?_
  have := J.polynomial_rings_eq_lem_78 hN (h (Pi.single k 1)) i j
  rw [matrix_eq_lem_2550, matrix_eq_lem_2550, matrix_linear_eq_lem_3098, matrix_linear_eq_lem_3098, matrix_eq_lem_372, matrix_eq_zero_lem_264] at this
  rw [map_smul]
  exact J.mul _ (b k) _ this
end MatrixLinearNs2632

variable {D D₁ : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 U : MatrixLinearNs1520 D.n}
def CoreArithmeticNs3170 (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) (W : Submodule ℤ (IsPolynomialRingsEqPred490 D.n ℤ)) : Prop := (∀ x ∈ W, ∀ y ∈ W, ad D.L ℤ x *ᵥ y ∈ W) ∧
  (∀ a, (∀ y ∈ D.X, CoreArithmeticNs3214 D y (submoduleDef_248 a)) → a ∈ W) ∧ ∀ U h x, IsFinrankEqZeroPred c 𝔱 U → submoduleDef_248 h ∈ 𝔱 → submoduleDef_248 x ∈ U → ad D.L ℤ h *ᵥ x ∈ W
def GeneralPosition (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) (d : ℕ) : Prop := ∀ W, CoreArithmeticNs3170 c 𝔱 W → ∀ i, (d : ℤ) • (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℤ) ∈ W
theorem gen (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (b : ContainsSpecialLinear D c 𝔱) : ∃ d, 0 < d ∧ GeneralPosition c 𝔱 d := by
  let W₀ := sInf {W | CoreArithmeticNs3170 c 𝔱 W}
  have g : CoreArithmeticNs3170 c 𝔱 W₀ := ⟨fun x u y v => Submodule.mem_sInf.2 fun W k => k.1 x (Submodule.mem_sInf.1 u W k) y
    (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩
  have w : ∀ W, CoreArithmeticNs3170 c 𝔱 W → W₀ ≤ W := fun W k => sInf_le k
  clear_value W₀
  let U' := IsAbsExistsPred10 W₀
  have matrix_linear_le_of_matrix_lem_2 : ∀ {d d' : ℕ} {a a' x x'}, 0 < d → 0 < d' → submoduleDef_248 a = (d : ℚ) • x → submoduleDef_248 a' = (d' : ℚ) • x' → ad D.L ℤ a *ᵥ a' ∈ W₀ →
      ad D.L ℚ x *ᵥ x' ∈ U' := fun d0 d1 e e' u =>
    ⟨_, mul_pos d0 d1, _, u, by rw [matrix_linear_mem_lem_2686, e, e', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul, Nat.cast_mul]⟩
  obtain ⟨⟨U₀, matrix_linear_eq_of_matrix_lem_1332, ce, convexMeasureDef_126⟩, -⟩ := sp D
  have t : ⊤ ≤ U' := matrix_linear_eq_of_matrix_lem_1332.sup_eq_top.ge.trans (sup_le ((convexMeasureDef_126 c b.1.1).1.2 U' (fun x ⟨_, d0, a, u, e⟩ x' ⟨_, d1, a', u', e'⟩ =>
      matrix_linear_le_of_matrix_lem_2 d0 d1 e e' (g.1 a u a' u')) fun w k => by
    rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 b.1.1 k.2]
    refine Submodule.mem_comap.1 (b.2.2.trans (iSup₂_le (a := (matrixLinearDef_666 U').comap (ad D.L ℝ c).mulVecLin) fun U r x u =>
      matrix_linear_mem_of_submodule_lem_100 (fun h s x s' => submodule_iff_lem_144 ?_) c b.1.2.2 x u) (LinearMap.mem_range_self _ w) :)
    obtain ⟨d, a, a', d0, e, e'⟩ := core_arithmetic_exists_lem_586 h x
    exact matrix_linear_le_of_matrix_lem_2 d0 d0 e e' (g.2.2 U a a' r (e ▸ 𝔱.smul_mem _ s) (e' ▸ U.smul_mem _ s'))) fun x u =>
      let ⟨d, a, _, d0, e, _⟩ := core_arithmetic_exists_lem_586 x x; ⟨d, d0, a, g.2.1 a ((ce _).1 (e ▸ Submodule.smul_mem _ _ u)), e⟩)
  choose d d0 a u e using fun i => t (x := submoduleDef_248 (Pi.single i 1)) trivial
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => d0 i, fun W k i => ?_⟩
  obtain ⟨r, q⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [q, mul_comm, Nat.cast_mul, mul_smul, ← matrix_inj_eq_lem_4 ((e i).trans (submodule_eq_lem_434 (d i) _).symm)]
  exact W.smul_mem _ (w W k (u i))

section
variable (b : ContainsSpecialLinear D c 𝔱) (s : ∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U)
include b s
theorem matrix_linear_exists_lem_22 {W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} (h0 : core_arithmetic_le_lem 𝔱 ≤ W) (h1 : ∀ x ∈ core_arithmetic_le_lem U, x ≠ 0 →
    (∀ f : CoreArithmeticNs1920 D.n ℂ, (∀ t ∈ core_arithmetic_le_lem 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) → ∃ r : ℂ, r • x = f *ᵥ x) → x ∈ W) : core_arithmetic_le_lem U ≤ W := fun y u => by
  obtain ⟨I, _, β, χ, e, k⟩ := LinearRecurrenceNs146.IsFinrankHasSumSumExistsPred b.1 b.2.1
  refine LT.coeff_mem_of_mvpoly_poly_lem β fun j d => (k j).elim (@h0 _) fun z => h1 _ (LinearRecurrenceNs146.IsCoreArithmeticExistsPred22 β (fun i f => (z i f).elim fun t g => ⟨_, _, e t, g,
    fun _ => linear_recurrence_eq_zero_lem_28 (fun r r' w w' => matrix_eq_lem_2240 (L := D.L) r w ▸ matrix_linear_iff_lem_1016.2 (s r r' w w')) t.2⟩) u d) (β.ne_zero j) fun f cm => ?_
  exact Submodule.mem_span_singleton.1 (LT.coeff_mem_of_mvpoly_poly_lem β fun i q => by_contra fun o =>
    (z i fun w => o (w ▸ Submodule.mem_span_singleton_self _)).elim fun t g => g (LinearRecurrenceNs146.complex_analytic_eq_lem_226 β (e t) (by
      rw [artin_galois_eq_lem_5694, mulVec_mulVec, ← cm _ t.2, ← mulVec_mulVec, ← artin_galois_eq_lem_5694, e, mulVec_smul]) q).symm)
theorem core_arithmetic_prop_of_tendsto_lem_2 {f : CoreArithmeticNs1920 D.n ℂ} (cm : ∀ t ∈ core_arithmetic_le_lem 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) (z : ∀ t ∈ core_arithmetic_le_lem 𝔱, f *ᵥ t = 0) :
    ∀ x ∈ core_arithmetic_le_lem U, f *ᵥ x ∈ core_arithmetic_le_lem U :=
  matrix_linear_exists_lem_22 b s (W := (core_arithmetic_le_lem U).comap f.mulVecLin) (fun t u => (z t u).symm.subst (motive := (· ∈ core_arithmetic_le_lem U)) (zero_mem _)) fun _ u _ h =>
    let ⟨r, e⟩ := h f cm; e.subst (motive := (· ∈ core_arithmetic_le_lem U)) (Submodule.smul_mem _ r u)
variable {α : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs2814 D.L α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a)
include h f
omit b s in
theorem matrix_linear_eq_zero_lem_1428 : ∀ t ∈ core_arithmetic_le_lem 𝔱, (coeff_deg_sum_mem_lem α - 1) *ᵥ t = 0 ∧ (coeff_deg_sum_mem_lem α - 1) * ad D.L ℂ t = ad D.L ℂ t * (coeff_deg_sum_mem_lem α - 1) := fun t u => by
  have e : coeff_deg_sum_mem_lem α *ᵥ t = t := submodule_le_lem_38 (V := LinearMap.eqLocus (coeff_deg_sum_mem_lem α).mulVecLin .id).2 (fun a o => (matrix_linear_eq_of_matrix_lem_294 α a).trans (congrArg _ (f a o))) u
  have : coeff_deg_sum_mem_lem α * _ = ad D.L ℂ (coeff_deg_sum_mem_lem α *ᵥ t) * coeff_deg_sum_mem_lem α := Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ h t
  rw [sub_mulVec, e, one_mulVec, sub_self, sub_mul, mul_sub, this, e, one_mul, mul_one]
  exact ⟨rfl, rfl⟩
theorem abs_ne_zero_lem_140 {x} (u : x ∈ U) : α *ᵥ x ∈ U := by
  have := add_mem (core_arithmetic_prop_of_tendsto_lem_2 b s (fun t u => (matrix_linear_eq_zero_lem_1428 h f t u).2) (fun t u => (matrix_linear_eq_zero_lem_1428 h f t u).1) _ (matrix_linear_iff_lem_1016.2 u)) (matrix_linear_iff_lem_1016.2 u)
  rw [sub_mulVec, one_mulVec, sub_add_cancel] at this
  exact matrix_linear_iff_lem_1016.1 ((matrix_linear_eq_of_matrix_lem_294 α x).subst (motive := (· ∈ core_arithmetic_le_lem U)) this)
end

theorem combinatorics_graph_eq_of_matrix_sum_lem {v : CoreArithmeticNs226 p} (pp : p.Prime) (core_arithmetic_ne_zero_lem_70 : Nat.Coprime 3 p) (b : ContainsSpecialLinear D c 𝔱) {δ : CoreArithmeticNs1920 D.n ℚ} (t : SchemesCurvesNs588 v c 𝔱 δ) {a} (h : CoreArithmeticNs3214 D c a) :
    coeff_deg_sum_mem_lem δ *ᵥ LT.A.coeff_deg_sum_mem_lem a = LT.A.coeff_deg_sum_mem_lem a := by
  obtain ⟨⟨j, -, hm, β, -, -, i, -⟩, f, ⟨k, A, e⟩, ty⟩ := t
  let H := coreArithmeticDef_224 (LinearMap.ker (B D.L (mvpoly_poly_eq_lem_10 c)))
  have coreArithmeticDef_2596 : core_arithmetic_le_lem H ≤ LinearMap.ker (B D.L (mvpoly_poly_eq_lem_10 c)) := submodule_le_lem_38.2 fun _ u => u
  have s : ∀ t ∈ 𝔱, ∀ x ∈ H, ad D.L ℚ t *ᵥ x ∈ H := fun t u x (w : ad D.L ℂ (mvpoly_poly_eq_lem_10 c) *ᵥ LT.A.coeff_deg_sum_mem_lem x = 0) => by
    show B D.L (mvpoly_poly_eq_lem_10 c) (LT.A.coeff_deg_sum_mem_lem _) = 0
    rw [matrix_eq_lem_2240, artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, matrix_linear_eq_lem_128, w, show ad D.L ℂ (mvpoly_poly_eq_lem_10 c) *ᵥ LT.A.coeff_deg_sum_mem_lem t = 0 from LinearRecurrenceNs146.artin_galois_eq_zero_lem_244 b.2.1 (artin_galois_iff_lem_40.2 b.1.2.2) (matrix_linear_iff_lem_1016.2 u), sum_eq_zero_lem_176,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨P, hP⟩ := complex_analytic_eq_lem_252 H
  have PolynomialRingsNs244 : ∀ x, coeff_deg_sum_mem_lem (matrixMatrixDef_106 P) *ᵥ x ∈ core_arithmetic_le_lem H := LT.A.matrix_linear_mem_of_submodule_matrix_lem_24 fun j => by
    rw [← LT.A.matrix_mem_lem_142]; exact (matrix_linear_eq_of_matrix_lem_294 (matrixMatrixDef_106 P) _).symm.subst (motive := (· ∈ core_arithmetic_le_lem H)) (matrix_linear_iff_lem_1016.2 (hP _).1)
  have BinaryPolynomial : ∀ x ∈ core_arithmetic_le_lem H, coeff_deg_sum_mem_lem (matrixMatrixDef_106 P) *ᵥ x = x := submodule_le_lem_38 (V := LinearMap.eqLocus (coeff_deg_sum_mem_lem (matrixMatrixDef_106 P)).mulVecLin .id).2 fun a o =>
    (matrix_linear_eq_of_matrix_lem_294 _ a).trans (congrArg _ ((hP a).2 o))
  have q : ∀ x, coeff_deg_sum_mem_lem ((3 : ℚ)⁻¹ • ((δ - 1) * matrixMatrixDef_106 P)) *ᵥ x = (3 : ℂ)⁻¹ • ((coeff_deg_sum_mem_lem δ - 1) *ᵥ coeff_deg_sum_mem_lem (matrixMatrixDef_106 P) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, ← smul_mulVec, ← matrix_mem_lem_142, ← matrix_eq_lem_2004, ← matrix_eq_lem_2252]
    exact congrArg (· *ᵥ x) (Matrix.ext fun i j => by simp)
  have F := matrix_linear_eq_zero_lem_1428 hm.1 f
  have z := @LinearRecurrenceNs146.small D ((3 : ℚ)⁻¹ • ((δ - 1) * matrixMatrixDef_106 P)) p (MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) v pp k (A * P) (by
    rw [smul_comm, ← smul_mul_assoc, e, smul_mul_assoc, smul_smul]; simpa using matrix_eq_lem_1324 A P) fun r ⟨x, x0, w⟩ => by
    obtain rfl | abelianHeightsDef_526 := eq_or_ne r 0
    · simp
    rw [q] at w
    have u : x ∈ core_arithmetic_le_lem H := (Submodule.smul_mem_iff _ abelianHeightsDef_526).1 (w ▸ Submodule.smul_mem _ _
      (core_arithmetic_prop_of_tendsto_lem_2 b s (fun t u => (F t u).2) (fun t u => (F t u).1) _ (PolynomialRingsNs244 x)))
    rw [BinaryPolynomial x u, inv_smul_eq_iff₀ three_ne_zero, sub_mulVec, one_mulVec, sub_eq_iff_eq_add, smul_smul] at w
    replace w : coeff_deg_sum_mem_lem δ *ᵥ x = (3 * r + 1) • x := by rw [w, add_smul, one_smul]
    have n1 := LinearRecurrenceNs146.tensor_liouville_prop_lem_2 (s := 0) b.1.1 hm.1 i x0 w ((coreArithmeticDef_2596 u).trans (zero_smul _ _).symm)
    have polynomial_rings_not_lem_24 := ty x 0 _ x0 (by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 c) *ᵥ x = 0 from coreArithmeticDef_2596 u]; simp) w
    have convexMeasureDef_106 := norm_sub_le (3 * r + 1) 1
    rw [add_sub_cancel_right, n1, norm_mul, norm_one, Complex.norm_ofNat] at convexMeasureDef_106
    have polynomial_rings_le_lem_1608 := (v.V.valuation_le_one_iff _).2 (sub_mem ((v.V.valuation_le_one_iff _).1 (polynomial_rings_not_lem_24.trans (zpow_zero _)).le) (one_mem _))
    rw [add_sub_cancel_right, map_mul, show v.V.valuation 3 = 1 from prime_val_mem_of_coprime_lem pp core_arithmetic_ne_zero_lem_70, one_mul] at polynomial_rings_le_lem_1608
    exact ⟨(v.V.valuation_le_one_iff _).1 polynomial_rings_le_lem_1608, by linarith⟩
  have := matrix_linear_exists_lem_22 b s (W := LinearMap.ker (coeff_deg_sum_mem_lem δ - 1).mulVecLin) (fun t u => (F t u).1) (fun x u x0 k => by
    obtain ⟨r, w⟩ := k _ fun t u => (F t u).2
    have := z (b := 3⁻¹ * r) ⟨x, x0, by rw [q, BinaryPolynomial x u, ← w, smul_smul]⟩
    exact w.symm.trans (by rw [(mul_eq_zero.1 this).resolve_left (by norm_num), zero_smul]))
      (matrix_linear_iff_lem_1016 (u := a).2 ((LT.A.inj_eq_lem_266 c (matrix_linear_prop_of_prime_lem_26 a)).symm.trans ((congrArg mvpoly_poly_eq_lem_10 h).trans (funext fun _ => Complex.ofReal_zero))))
  rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this

def LinearRecurrenceNs142 (D : PolynomialRingsNs280) (E : CoreArithmeticNs1920 D.n ℂ) : Prop := E * E = E ∧ ∀ x, E * ad D.L ℂ x = ad D.L ℂ (E *ᵥ x) ∧ ad D.L ℂ x * E = ad D.L ℂ (E *ᵥ x)
theorem matrix_linear_iff_of_submodule_lem_24 (D : PolynomialRingsNs280) : ∃ E, LinearRecurrenceNs142 D E ∧ (∀ x, IsAbsIffPred30 D x ↔ E *ᵥ x = x) ∧ PolynomialRingsNs402 fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, matrix_linear_eq_lem_2184, al, -⟩ := MatrixLinearNs826.MatrixLinearNs1796.tensor_liouville_eq_lem MatrixLinearNs826.PolynomialRingsNs392.sum_ne_zero_of_abs_lem D
  obtain ⟨sq, matrix_linear_eq_lem_13958, -⟩ := MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_lem_10350 D e matrix_linear_eq_lem_2184
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have mvpoly_poly_eq_lem_1066 : ∀ y, r e *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (e *ᵥ y) := fun y => (matrix_linear_eq_of_matrix_lem_1158 e y).symm
  replace matrix_linear_eq_lem_13958 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := matrix_linear_eq_lem_13958
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, matrix_linear_eq_lem_7996, (matrix_linear_eq_lem_13958 x).1, (matrix_linear_eq_lem_13958 x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_5476 fun i => matrix_linear_eq_lem_5476 fun j => matrix_linear_mem_lem_848 ((al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))) fun p v _ h i j =>
      sub_mem (matrix_linear_lt_lem_400 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => matrix_linear_eq_zero_lem_210 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_lem_2184.1 y t, ← mvpoly_poly_eq_lem_1066, ← (matrix_linear_eq_lem_13958 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (matrix_linear_eq_lem_13958 x).2, ← mulVec_mulVec, show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [mvpoly_poly_eq_lem_10, q], mvpoly_poly_eq_lem_1066, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (h y t))) (matrix_linear_eq_lem_2184.2 _).1

theorem matrix_linear_prop_of_matrix_lem (J : MatrixLinearNs2632) (b : ContainsSpecialLinear D c 𝔱) {d : ℕ} (G : GeneralPosition c 𝔱 d) {u : CoreArithmeticNs1920 D.n ℤ} (hN : (N : ℂ) ∈ J.I)
    (wf : ∀ a, MatrixLinearNs774 N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧ ((∀ y ∈ D.X, CoreArithmeticNs3214 D y (submoduleDef_248 a)) → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i))
    {g E : CoreArithmeticNs1920 D.n ℂ} (hg : MatrixLinearNs2814 D.L g) (ce : LinearRecurrenceNs142 D E) (sumZmodDef_10 : ∀ i j, E i j ∈ J.O)
    (fx : ∀ a, (∀ y ∈ D.X, CoreArithmeticNs3214 D y (submoduleDef_248 a)) → E *ᵥ IsAbsPropPred2 a = IsAbsPropPred2 a ∧ g *ᵥ IsAbsPropPred2 a = IsAbsPropPred2 a)
    (mvpoly_poly_le_of_submodule_lem : ∀ U, IsFinrankEqZeroPred c 𝔱 U → ∀ x ∈ core_arithmetic_le_lem U, (∀ i, x i ∈ J.O) → E *ᵥ x = x → ∀ i, ((g - coreArithmeticDef_2886 u) *ᵥ x) i ∈ J.I) (i j) :
    d * ((g - coreArithmeticDef_2886 u) * E) i j ∈ J.I := by
  let W : Submodule ℤ (IsPolynomialRingsEqPred490 D.n ℤ) := (Submodule.pi .univ fun _ => AddSubgroup.toIntSubmodule J.I).comap
    (((g - coreArithmeticDef_2886 u) * E).mulVecLin.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℂ).compLeft _)
  have w : ∀ a, a ∈ W ↔ ∀ i, ((g - coreArithmeticDef_2886 u) *ᵥ E *ᵥ IsAbsPropPred2 a) i ∈ J.I := fun a => by
    rw [mulVec_mulVec]; exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  have o : ∀ a i, (E *ᵥ IsAbsPropPred2 a) i ∈ J.O := fun a => J.coreArithmeticDef_730 sumZmodDef_10 fun _ => intCast_mem _ _
  have hE : MatrixLinearNs2814 D.L E := fun x => by rw [← (ce.2 x).2, mul_assoc, ce.1, (ce.2 x).1, (ce.2 x).2]
  have := (w _).1 (G W ⟨fun x r y s => (w _).2 fun i => ?_, fun a r => (w _).2 fun i => ?_, fun U h x r s t => (w _).2
    (mvpoly_poly_le_of_submodule_lem U r _ ?_ (o _) (by rw [mulVec_mulVec, ce.1]))⟩ j) i
  · rwa [show IsAbsPropPred2 ((d : ℤ) • Pi.single j 1) = (d : ℂ) • IsAbsPropPred2 (Pi.single j 1) from funext fun _ => by simp [IsAbsPropPred2], matrix_eq_zero_lem_264, mulVec_mulVec,
      mulVec_smul, mulVec_single_one] at this
  · rw [w] at r s
    have h_step_hyp_9448 := o x
    have h_step_hyp_62362 := o y
    rw [matrix_eq_lem_230, artin_galois_eq_lem_5694, hE.matrix_linear_le_of_matrix_lem_2]
    generalize E *ᵥ IsAbsPropPred2 x = X at *
    generalize E *ᵥ IsAbsPropPred2 y = Y at *
    have gy : ∀ i, (g *ᵥ Y) i ∈ J.O := fun i => by
      simpa [sub_mulVec] using add_mem (J.le _ (s i)) (J.coreArithmeticDef_730 (J.matrix_linear_mem_lem_1936 u) h_step_hyp_62362 i)
    rw [show (g - coreArithmeticDef_2886 u) *ᵥ ad D.L ℂ X *ᵥ Y = ad D.L ℂ ((g - coreArithmeticDef_2886 u) *ᵥ X) *ᵥ g *ᵥ Y + ad D.L ℂ (coreArithmeticDef_2886 u *ᵥ X) *ᵥ (g - coreArithmeticDef_2886 u) *ᵥ Y -
      (coreArithmeticDef_2886 u * ad D.L ℂ X - ad D.L ℂ (coreArithmeticDef_2886 u *ᵥ X) * coreArithmeticDef_2886 u) *ᵥ Y by
        simp only [sub_mulVec, hg.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7996, mulVec_sub, ← mulVec_mulVec]; abel]
    exact sub_mem (add_mem (J.matrixLinearDef_28 (J.matrix_mem_lem_58 r) gy i) (J.sum_mem_lem_736 (J.matrix_mem_lem_46 (J.coreArithmeticDef_730 (J.matrix_linear_mem_lem_1936 u) h_step_hyp_9448)) s i)) (J.matrixLinearDef_28 (J.matrix_linear_mem_lem_2580 hN (fun a => (wf a).1) h_step_hyp_9448) h_step_hyp_62362 i)
  · rw [(fx a r).1, sub_mulVec, (fx a r).2, ← matrix_eq_lem_372]
    simpa [IsAbsPropPred2] using neg_mem (J.val_iff_lem_160 hN ((wf a).2 r i))
  · have k := matrix_linear_eq_lem_1700 h ▸ matrix_linear_iff_lem_1016.2 s
    rw [matrix_eq_lem_230, artin_galois_eq_lem_5694, mulVec_mulVec]
    exact core_arithmetic_prop_of_tendsto_lem_2 b r.2.1 (fun t q => by
      have := (matrix_linear_eq_lem_4996 (L := D.L) (IsAbsPropPred2 h) t).symm
      rw [show ad D.L ℂ (IsAbsPropPred2 h) *ᵥ t = 0 from LinearRecurrenceNs146.artin_galois_eq_zero_lem_244 b.2.1 k q, sum_eq_zero_lem_176, sub_eq_zero] at this
      rw [mul_assoc, this, ← mul_assoc, (ce.2 t).1, ← (ce.2 t).2, mul_assoc]) (fun t q => by
      rw [← mulVec_mulVec, show ad D.L ℂ (IsAbsPropPred2 h) *ᵥ t = 0 from LinearRecurrenceNs146.artin_galois_eq_zero_lem_244 b.2.1 k q, mulVec_zero]) _ (matrix_linear_eq_lem_1700 x ▸ matrix_linear_iff_lem_1016.2 t)

theorem matrix_linear_mem_lem_14 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_lem_368 : MatrixLinearNs806.IsMatrixLinearEqPred1664) {T₁ : MatrixLinearNs1490 D₁} {T : MatrixLinearNs1490 D} (p : Pair T₁ T) {U : MatrixLinearNs1520 D₁.n} {α : CombinatoricsGraphNs978 D.n D₁.n ℚ} {y₁ y σ u u₁}
    (matrix_linear_iff_lem_120 : PolynomialRingsNs756 D₁ D U α y₁ y) (m₁ : T₁.SchemesCurvesNs244 σ y₁ y₁ u₁) (m : T.SchemesCurvesNs244 σ y y u) (hN : 0 < N) {a A} (h : submoduleDef_248 a ∈ U) (q : submoduleDef_248 A = α *ᵥ submoduleDef_248 a) :
    ∃ b A', submoduleDef_248 b ∈ U ∧ submoduleDef_248 A' = α *ᵥ submoduleDef_248 b ∧ (∀ i, (N : ℤ) ∣ (u₁ N *ᵥ a - b) i) ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i := by
  obtain ⟨E, e, P, combinatorics_graph_eq_lem_5482, tensorLiouvilleDef_126, co⟩ := p
  obtain ⟨G, matrixLinearDef_1292⟩ := (MatrixLinearNs806.MatrixLinearNs1610.complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).1 U α
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := MatrixLinearNs806.ArtinGaloisNs1886.matrix_linear_prop_lem_760 MatrixLinearNs806.linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 MatrixLinearNs806.matrix_abs_lt_lem_2 MatrixLinearNs806.k matrix_linear_le_lem_368 co ((tensorLiouvilleDef_126 σ _ _ fun N => matrixLinearDef_486 e (u₁ N) (u N)).2
    ⟨_, _, _, _, _, _, m₁, m, rfl, rfl, fun _ _ => artin_galois_eq_lem_6518⟩) ((((MatrixLinearNs806.MatrixLinearNs1610.complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).2.2 _ _ G matrixLinearDef_1292).2.2 _ _).2 matrix_linear_iff_lem_120) N hN (card_abs_prod_le_lem e a A)
    ((matrixLinearDef_1292 _).2 ⟨submoduleDef_248 a, h, by rw [← q]; exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [card_abs_prod_le_lem, submoduleDef_248]⟩)
  obtain ⟨x, contDef_48, hx⟩ := (matrixLinearDef_1292 _).1 mvpoly_poly_eq_lem_1986
  obtain rfl : submoduleDef_248 (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [card_abs_prod_le_lem])
  exact ⟨_, fun i => b (e (.inr i)), contDef_48, funext fun i => (congrFun hx _).trans (by simp [card_abs_prod_le_lem]),
    fun i => by simpa [MatrixLinearNs806.matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp] using polynomial_rings_eq_lem_4406 (e (.inl i)),
    fun i => by simpa [MatrixLinearNs806.matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp] using polynomial_rings_eq_lem_4406 (e (.inr i))⟩
theorem matrix_eq_lem_190 {α : CombinatoricsGraphNs978 D.n D₁.n ℚ} {z} (l : Top.SchemesCurvesNs922 D₁ D α z) (y) : ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) * submoduleMatrixMatrixDef_2 α = submoduleMatrixMatrixDef_2 α * ad D₁.L ℝ y := by
  rw [matrix_linear_eq_lem_7480, Matrix.add_mul, l.cen.1, add_zero]; exact (Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℝ l.lie y).symm
theorem lin_indep_eq_lem_48 {α : CombinatoricsGraphNs978 D.n D₁.n ℚ} {z y} {U : MatrixLinearNs1520 D₁.n} (l : Top.SchemesCurvesNs922 D₁ D α z) (t : D₁.CoreArithmeticNs236 U y) : PolynomialRingsNs756 D₁ D U α y (submoduleMatrixMatrixDef_2 α *ᵥ y + z) :=
  ⟨t, l.mem y t.1.1, fun x _ => ⟨fun x' _ => by rw [mulVec_mulVec, l.lie, mulVec_mulVec],
    by rw [← matrix_eq_lem_1592, mulVec_mulVec, matrix_eq_lem_190 l, mulVec_mulVec]⟩⟩

end PureShimura.MatrixLinearNs832.MatrixLinearNs646
