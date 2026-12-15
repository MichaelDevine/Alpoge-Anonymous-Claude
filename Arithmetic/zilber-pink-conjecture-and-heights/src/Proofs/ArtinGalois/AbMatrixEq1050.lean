import Proofs.CoreArithmetic.BinaryPolynomialCoreArithmeticEq
import Proofs.ArtinGalois.MatrixLinearNs1270FinrankCardExists
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmetic1672
import Proofs.MatrixLinear.MatrixLinearNs1940MatrixMatrix208
import Proofs.MatrixLinear.MatrixLinearNs812NormExists136
import Proofs.MatrixLinear.MMvpolyPolySupp

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.Ab
open Matrix PureShimura.L PureShimura.MatrixLinearNs1270
open MatrixLinearNs2372 (AbelianHeightsNs14 toR combinatoricsGraphDef_32 artinGaloisDef_132)
open E (AlgClosureLoc10)
open ArtinGaloisNs880 (LinearRecurrenceNs94)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g : ℕ} {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}

lemma matrix_eq_lem_1050 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 D.n K) : (coreArithmeticDef_1672 ρ K x).map φ = ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp only [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    mul_comm (x _), ← Rat.smul_def, Function.comp_apply, mul_comm (φ _)]
lemma matrix_mem_lem_238 (h : Set.InjOn ρ U) : Set.InjOn (coreArithmeticDef_1672 ρ ℂ) (core_arithmetic_le_lem U) := fun x a z b e => sub_eq_zero.1 (funext fun j =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h (convex_measure_iff_lem_52.1 (sub_mem a b) φ) U.zero_mem (by
    rw [← matrix_eq_lem_1050, map_sub, e, sub_self, map_zero, Matrix.map_zero _ (map_zero φ)])) j)
lemma submodule_abs_mem_lem_60 {W : MatrixLinearNs2372.Lie g} {Y : AbelianHeightsNs14 g ℝ} (h : Y ∈ MatrixLinearNs2372.matrixLinearDef_666 W) (φ : ℝ →ₗ[ℚ] ℚ) : Y.map φ ∈ W := by
  induction h using Submodule.span_induction generalizing φ with
  | mem Y h =>
    obtain ⟨A, a, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => ((mul_comm _ _).trans ((φ.map_smul (A i j) 1).symm.trans
      (congrArg φ (Rat.smul_one_eq_cast ℝ _)))).symm) (W.smul_mem (φ 1) a)
  | zero => exact (Matrix.map_zero _ (map_zero φ)).symm ▸ W.zero_mem
  | add Y Z _ _ a b => exact (Matrix.map_add _ (map_add φ) Y Z).symm ▸ W.add_mem (a φ) (b φ)
  | smul c Y _ a => exact a (φ ∘ₗ LinearMap.mulLeft ℚ c)
lemma matrix_eq_lem_1416 {Y : AbelianHeightsNs14 g ℝ} {w : AbelianHeightsNs14 g ℚ} (h : Commute (toR w) Y) (φ : ℝ →ₗ[ℚ] ℚ) : w * Y.map φ = Y.map φ * w := Matrix.ext fun a b => by
  have := congrArg φ (congrFun (congrFun h.eq a) b)
  simp only [mul_apply, toR, map_apply, mul_comm (Y _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (φ _)] using this
lemma matrix_eq_lem_766 (a b : AbelianHeightsNs14 g ℚ) : toR (a * b) = toR a * toR b := Matrix.map_mul (f := Rat.castHom ℝ)
lemma artin_galois_eq_lem_220 {w : AbelianHeightsNs14 g ℚ} (h : ∀ u ∈ U, ρ u * w = w * ρ u) {x} (m : x ∈ matrixLinearDef_666 U) : Commute (toR w) (coreArithmeticDef_1672 ρ ℝ x) :=
  (submodule_iff_lem_198 (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (toR w) ∘ₗ coreArithmeticDef_1672 ρ ℝ) (LinearMap.mulRight ℝ (toR w) ∘ₗ coreArithmeticDef_1672 ρ ℝ))).2 (fun u a => by
    change toR w * coreArithmeticDef_1672 ρ ℝ _ = coreArithmeticDef_1672 ρ ℝ _ * toR w
    rw [matrix_linear_eq_lem_9902, ← toR, ← matrix_eq_lem_766, ← matrix_eq_lem_766, h u a]) m
def IsSubmoduleAbsExistsPred2 (r : Real D U ρ y τ) : MatrixLinearNs2372.Lie g := { U.map ρ with
  lie_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨_, r.1.1.2.1 a p b q, (r.2.2.2.1 a p).2 b q⟩ }
lemma artin_galois_mem_lem_1262 (r : Real D U ρ y τ) {x} (m : x ∈ matrixLinearDef_666 U) : coreArithmeticDef_1672 ρ ℝ x ∈ MatrixLinearNs2372.matrixLinearDef_666 (IsSubmoduleAbsExistsPred2 r) :=
  (submodule_iff_lem_198 (W := (MatrixLinearNs2372.matrixLinearDef_666 (IsSubmoduleAbsExistsPred2 r)).comap (coreArithmeticDef_1672 ρ ℝ))).2 (fun u a => Submodule.subset_span ⟨_, ⟨u, a, rfl⟩, (matrix_linear_eq_lem_9902 ρ u).symm⟩) m
lemma matrix_linear_eq_lem_10144 (r : Real D U ρ y τ) {x} (m : x ∈ matrixLinearDef_666 U) : artinGaloisDef_132 τ * coreArithmeticDef_1672 ρ ℝ x - coreArithmeticDef_1672 ρ ℝ x * artinGaloisDef_132 τ = (2 : ℝ) • coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨s, s1, s2⟩ := r.2.2.2.2
  obtain rfl : s = coreArithmeticDef_1672 ρ ℝ := LinearMap.ext fun x => (submodule_iff_lem_198 (W := LinearMap.eqLocus s (coreArithmeticDef_1672 ρ ℝ))).2
    (fun u _ => (s1 u).trans (matrix_linear_eq_lem_9902 ρ u).symm) matrix_linear_mem_lem_2534
  exact s2 x m
lemma artin_galois_eq_lem_8784 (l1 : MatrixLinearNs2372.coefficientNorm) (r : Real D U ρ y τ) : MatrixLinearNs2372.CoreArithmeticNs236 (IsSubmoduleAbsExistsPred2 r) τ := by
  have norm_sum_eq_lem_28 := matrix_linear_mem_of_submodule_lem_232 r.1.1.2.2
  refine ⟨⟨r.2.1, ?_, ?_⟩, fun W h => ?_⟩
  · rintro _ ⟨a, p, rfl⟩
    exact (r.2.2.2.1 a p).1
  · rintro _ ⟨a, p, rfl⟩
    rw [toR, ← matrix_linear_eq_lem_9902, matrix_linear_eq_lem_10144 r (submodule_iff_lem_144 p)]
    exact Submodule.smul_mem _ _ (artin_galois_mem_lem_1262 r (norm_sum_eq_lem_28 _ (submodule_iff_lem_144 p)))
  rintro _ ⟨a, p, rfl⟩
  refine (r.1.2 (U ⊓ W.toSubmodule.comap ρ) (fun a p b q => ⟨r.1.1.2.1 a p.1 b q.1, show ρ _ ∈ W from
    ((r.2.2.2.1 a p.1).2 b q.1).symm ▸ W.lie_mem p.2 q.2⟩) (fun x m => matrix_linear_iff_lem_1258.2 fun φ => ⟨matrix_linear_iff_lem_1258.1 m.1 φ, show ρ _ ∈ W from
      matrix_eq_lem_1050 φ x ▸ submodule_abs_mem_lem_60 (h ⟨artin_galois_mem_lem_1262 r m.1, ?_⟩) φ⟩) p).2
  have e1 := matrix_linear_eq_lem_10144 r m.1
  have e2 := congrArg ((2 : ℝ) • ·) (matrix_linear_eq_lem_10144 r (norm_sum_eq_lem_28 _ m.1))
  have j := ((l1 g).1 τ r.2.1).1
  simp only [smul_sub, ← mul_smul_comm, ← smul_mul_assoc _ _ (artinGaloisDef_132 τ), ← e1, matrix_linear_eq_lem_10982 r.1.1.1 m.2, map_neg] at e2
  change artinGaloisDef_132 τ * coreArithmeticDef_1672 ρ ℝ x + coreArithmeticDef_1672 ρ ℝ x * artinGaloisDef_132 τ = 0
  generalize artinGaloisDef_132 τ = J, coreArithmeticDef_1672 ρ ℝ x = X at j e2
  have matrix_linear_eq_lem_9940 : J * X * J = X := smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, j, neg_mul, one_mul, mul_neg, mul_one] at e2
    linear_combination (norm := module) -e2)
  rw [← congrArg (· * J) matrix_linear_eq_lem_9940, mul_assoc, j, mul_neg, mul_one, add_neg_cancel]
lemma abs_le_lem_1508 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (h : CoreArithmeticNs1252 y U ρ τ i) (d : D.deriv_sum_eq_of_coeff_lem U = U) (m : U ≤ D.submoduleDef_14 y) : IsSubmoduleAbsExistsPred2 h.re ≤ MatrixLinearNs2372.submoduleDef_14 τ := le_sInf fun W w => by
  have r := h.re
  obtain ⟨-, -, ⟨a, a1, a2⟩, core_arithmetic_le_lem_4224, -⟩ := core_arithmetic_le_lem_6338 D U y r.1.1
  let T := Subalgebra.centralizer ℚ (insert i (ρ '' U))
  let Z := T.toSubmodule ⊓ (Subalgebra.centralizer ℚ (T : Set (AbelianHeightsNs14 g ℚ))).toSubmodule
  have cm : ∀ w, (∀ u ∈ U, ρ u * w = w * ρ u) → i * w = w * i → Commute (toR w) ((2⁻¹ : ℝ) • artinGaloisDef_132 τ - coreArithmeticDef_1672 ρ ℝ a) := fun w p q =>
    ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h.artinGaloisDef_132 a a1 a2) (by
      rintro _ (rfl | rfl)
      exacts [artin_galois_eq_lem_220 p a1, (matrix_eq_lem_766 _ _).symm.trans ((congrArg toR q.symm).trans (matrix_eq_lem_766 _ _))])).smul_right _).sub_right (artin_galois_eq_lem_220 p a1)
  have matrix_linear_le_of_matrix_lem_2 : ∀ u ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ∀ v ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ρ (ad D.L ℚ u *ᵥ v) ∈ W := fun u p v q => by
    obtain ⟨s, s1, z, matrix_linear_mem_lem_1776, e⟩ := Submodule.mem_sup.1 p.2
    obtain ⟨t, t1, z', matrix_linear_ne_zero_lem_38, e'⟩ := Submodule.mem_sup.1 q.2
    have := W.lie_mem s1 t1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq e', sub_lie, lie_sub, lie_sub, show ⁅z, z'⁆ = 0 from sub_eq_zero.2 (matrix_linear_ne_zero_lem_38.2 z matrix_linear_mem_lem_1776.1),
      show ⁅ρ u, z'⁆ = 0 from sub_eq_zero.2 (matrix_linear_ne_zero_lem_38.1 _ (.inr ⟨u, p.1, rfl⟩)), show ⁅z, ρ v⁆ = 0 from
        sub_eq_zero.2 (matrix_linear_mem_lem_1776.1 _ (.inr ⟨v, q.1, rfl⟩)).symm, sub_zero, sub_zero, sub_zero] at this
    exact ((r.2.2.2.1 u p.1).2 v q.1).symm ▸ this
  have am : a ∈ matrixLinearDef_666 (U ⊓ (W.toSubmodule ⊔ Z).comap ρ) := matrix_linear_iff_lem_1258.2 fun φ => ⟨matrix_linear_iff_lem_1258.1 a1 φ, by
    change ρ _ ∈ W.toSubmodule ⊔ Z
    rw [← matrix_eq_lem_1050, ← sub_sub_cancel ((2⁻¹ : ℝ) • artinGaloisDef_132 τ) (coreArithmeticDef_1672 ρ ℝ a), Matrix.map_sub _ (map_sub φ)]
    refine sub_mem (Submodule.mem_sup_left (submodule_abs_mem_lem_60 (Submodule.smul_mem _ _ w) φ)) (Submodule.mem_sup_right ⟨?_, fun w p =>
      matrix_eq_lem_1416 (cm w (fun u q => p _ (.inr ⟨u, q, rfl⟩)) (p i (.inl rfl))) φ⟩)
    rintro _ (rfl | ⟨u, q, rfl⟩)
    · exact matrix_eq_lem_1416 (cm _ (fun u q => (h.im.2.2 u q).symm) rfl) φ
    refine matrix_eq_lem_1416 (sub_eq_zero.1 ?_) φ
    have e1 := matrix_linear_eq_lem_10144 r (submodule_iff_lem_144 q)
    have e2 : coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ a *ᵥ matrix_linear_prop_of_prime_lem_26 u) = coreArithmeticDef_1672 ρ ℝ a * toR (ρ u) - toR (ρ u) * coreArithmeticDef_1672 ρ ℝ a :=
      (submodule_iff_lem_198 (W := LinearMap.eqLocus (coreArithmeticDef_1672 ρ ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (matrix_linear_prop_of_prime_lem_26 u) ∘ₗ matrixDef_478 D.L ℝ) ((LinearMap.mulRight ℝ (toR (ρ u)) -
        LinearMap.mulLeft ℝ (toR (ρ u))) ∘ₗ coreArithmeticDef_1672 ρ ℝ))).2 (fun v p => by
          change coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ _ *ᵥ _) = coreArithmeticDef_1672 ρ ℝ _ * _ - _ * coreArithmeticDef_1672 ρ ℝ _
          rw [matrix_linear_eq_lem_6016, matrix_linear_eq_lem_9902, matrix_linear_eq_lem_9902, (r.2.2.2.1 v p).2 u q, ← toR, ← toR, ← matrix_eq_lem_766, ← matrix_eq_lem_766]
          exact Matrix.map_sub _ Rat.cast_sub _ _) a1
    rw [← sub_add_cancel y a, matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 a2 _ (submodule_iff_lem_144 q), neg_zero, zero_add, e2, matrix_linear_eq_lem_9902, ← toR] at e1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) -(2⁻¹ : ℝ) • e1⟩
  have le := m.trans (sInf_le (a := U ⊓ (W.toSubmodule ⊔ Z).comap ρ ⊔ D.cen U) ⟨fun x p x' q => by
    obtain ⟨u, u1, c, c1, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 q
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_linear_iff_lem_1120.1 c2 u u1.1, matrix_eq_lem_1910 c v, matrix_linear_iff_lem_1120.1 c1 v v1.1, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup ⟨r.1.1.2.1 u u1.1 v v1.1, Submodule.mem_sup_left (matrix_linear_le_of_matrix_lem_2 u u1 v v1)⟩ (core_arithmetic_le_lem_4224.2.1 c c1 c' c2), by
      rw [matrix_linear_eq_lem_5590, ← add_sub_cancel a y]; exact Submodule.add_mem_sup am a2⟩)
  rintro _ ⟨x, p, rfl⟩
  refine (d.ge.trans (Submodule.span_le (p := W.toSubmodule.comap ρ).2 ?_)) p
  rintro _ ⟨x, p, x', q, rfl⟩
  obtain ⟨u, u1, c, c1, e⟩ := Submodule.mem_sup.1 (le p)
  obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 (le q)
  rw [mulVec_add, matrix_linear_iff_lem_1120.1 c2 x p, add_zero, ← e, matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 c v, matrix_linear_iff_lem_1120.1 c1 v v1.1, neg_zero, add_zero]
  exact matrix_linear_le_of_matrix_lem_2 u u1 v v1

lemma IsAbsExistsPred10 {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℚ (κ → ℚ)) : ∃ P : Matrix κ κ ℤ,
    (∀ a, (fun k => ((P *ᵥ a) k : ℚ)) ∈ V) ∧ ∀ a : κ → ℤ, (fun k => (a k : ℚ)) ∈ V → P *ᵥ a = a := by
  let f := V.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft κ
  have : IsAddTorsionFree ((κ → ℚ) ⧸ V) := .of_module_rat _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun a => (Submodule.Quotient.mk_eq_zero V).1 (show f _ = 0 from ?_),
    fun a m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext ((Submodule.Quotient.mk_eq_zero V).2 m))).trans (map_zero s))
def matrix_linear_eq_of_matrix_lem_1332 (R : Type) [CommRing R] (a : IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n R := Int.castRingHom R ∘ a
lemma artin_galois_eq_lem_1086 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : IsPolynomialRingsEqPred490 n ℤ) : f ∘ matrix_linear_eq_of_matrix_lem_1332 R a = matrix_linear_eq_of_matrix_lem_1332 R' a :=
  funext fun _ => map_intCast f _
lemma submodule_iff_lem_12 (a : IsPolynomialRingsEqPred490 n ℤ) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) = matrix_linear_eq_of_matrix_lem_1332 ℂ a := funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_eq_of_matrix_lem_1332]
lemma submodule_iff_lem_14 {U : MatrixLinearNs1520 n} {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} : core_arithmetic_le_lem U ≤ W ↔ ∀ a, submoduleDef_248 a ∈ U → matrix_linear_eq_of_matrix_lem_1332 ℂ a ∈ W :=
  ⟨fun h a m => h (Submodule.subset_span ⟨_, m, submodule_iff_lem_12 a⟩), fun h => submodule_le_lem_38 fun x m => by
    obtain ⟨d, a, -, d0, e, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 x x
    have := h a (e ▸ U.smul_mem _ m)
    rwa [← submodule_iff_lem_12, e, show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 ((d : ℚ) • x)) = (d : ℂ) • mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this⟩

def IsPolynomialRingsEqPred380 (k : AlgClosureLoc10) : Subgroup LinearRecurrenceNs94 := ⟨⟨⟨{σ | ∀ a ∈ k, σ a = a}, fun {σ _} p q a m => (congrArg σ (q a m)).trans (p a m)⟩,
  fun _ _ => rfl⟩, fun {σ} p a m => σ.symm_apply_eq.2 (p a m).symm⟩
def CutOutInWeight {k : AlgClosureLoc10} (H : Subgroup (IsPolynomialRingsEqPred380 k)) (k' : AlgClosureLoc10) : Prop := FiniteDimensional ℚ k' ∧ ∀ σ : IsPolynomialRingsEqPred380 k, σ.1 ∈ IsPolynomialRingsEqPred380 k' → σ ∈ H
open Polynomial in
lemma finrank_exists_lem_72 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {k k₁ : AlgClosureLoc10} [FiniteDimensional ℚ k] {H : Subgroup (IsPolynomialRingsEqPred380 k)} (h0 : H.index ≠ 0) (c : CutOutInWeight H k₁) :
    ∃ k', k ≤ k' ∧ CutOutInWeight H k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * H.index := by
  classical
  have := c.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ k₁
  have pr : ∀ σ : LinearRecurrenceNs94, σ a = a → σ ∈ IsPolynomialRingsEqPred380 k₁ := fun σ e b m => by
    have : ∀ b ∈ IntermediateField.adjoin ℚ {a}, σ b.1 = b.1 := fun b m => by
      induction m using IntermediateField.adjoin_induction with
      | mem x h => exact h ▸ e
      | algebraMap x => simp
      | add x y _ _ p q => simp [p, q]
      | inv x _ p => simp [p]
      | mul x y _ _ p q => simp [p, q]
    exact this ⟨b, m⟩ (ha.ge trivial)
  obtain ⟨T, hT⟩ := (((minpoly ℚ a).rootSet_finite ℂ).subset (t := Set.range fun σ : H => σ.1.1 a) (by
    rintro _ ⟨σ, rfl⟩
    exact mem_rootSet.2 ⟨minpoly.ne_zero (.of_finite ℚ a), (aeval_algHom_apply (σ.1.1.toRingHom.toRatAlgHom.comp k₁.val) _ _).trans
      (by rw [minpoly.aeval, map_zero])⟩)).exists_finset
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ t ∈ T, (X - C t) := ⟨_, rfl⟩
  have fx : ∀ σ ∈ H, ∀ j, σ.1 (p.coeff j) = p.coeff j := fun σ m j => (coeff_map σ.1.toRingHom j).symm.trans (congrArg (coeff · j) (by
    have k : ∀ σ ∈ H, ∀ t ∈ T, σ.1 t ∈ T := fun σ m t q => ((hT t).1 q).elim fun s e => (hT _).2 ⟨(⟨σ, m⟩ : H) * s, congrArg σ.1 e⟩
    rw [hp, Polynomial.map_prod]
    exact Finset.prod_bij' (fun t _ => σ.1 t) (fun t _ => σ⁻¹.1 t) (k σ m) (k _ (inv_mem m)) (fun t _ => σ.1.symm_apply_apply t)
      (fun t _ => σ.1.apply_symm_apply t) fun t _ => by simp))
  have := Subgroup.fintypeOfIndexNeZero h0
  obtain ⟨k', f, le, d, m⟩ := f1 k _ (fun j : p.support => p.coeff j) (Finset.univ.image fun (q : IsPolynomialRingsEqPred380 k ⧸ H) j => q.out.1 (p.coeff j))
    fun σ s => Finset.mem_image.2 ⟨(⟨σ, s⟩ : IsPolynomialRingsEqPred380 k), Finset.mem_univ _, funext fun j => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, s⟩
      exact e ▸ congrArg σ (fx _ h.2 j)⟩
  refine ⟨k', le, ⟨f, fun σ s => ?_⟩, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm))⟩
  have e : p.map σ.1.toRingHom = p := Polynomial.ext fun j => (coeff_map _ j).trans (by
    by_cases z : j ∈ p.support
    exacts [s _ (m ⟨j, z⟩), by rw [notMem_support_iff.1 z, map_zero]])
  have r : ∀ z, p.eval z = 0 ↔ z ∈ T := fun z => by simp [hp, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨h, e'⟩ := (hT _).1 ((r (σ.1 a)).1 (e ▸ (eval_map_apply σ.1.toRingHom _).trans (by rw [(r a).2 ((hT a).2 ⟨1, rfl⟩), map_zero])))
  exact (H.mul_mem_cancel_left (inv_mem h.2)).1 (c.2 _ (pr _ (h.1.1.symm_apply_eq.2 e'.symm)))

section
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
variable (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) {σ : LinearRecurrenceNs94} {v w : ℕ → AbelianHeightsNs14 g ℤ}
include l1 sqrtNormIntegralDef
lemma artin_galois_eq_lem_7760 (m : SchemesCurvesNs244 σ τ τ v) (m' : SchemesCurvesNs244 σ τ τ w) (c : TensorLiouvilleNs68 3 (v 3) 1) (c' : TensorLiouvilleNs68 3 (w 3) 1) {N : ℕ} (MatrixLinearNs996 : 0 < N) :
    matrix_linear_exists_lem_470 N (w N) = matrix_linear_exists_lem_470 N (v N) := by
  obtain ⟨β, b, ⟨d, A, B, d0, hA, hB, l⟩, e⟩ := CoreArithmeticNs4000.core_arithmetic_eq_lem_14802 l1 sqrtNormIntegralDef g σ τ τ τ v w 1 (one_mem _) m (by rwa [((sqrtNormIntegralDef g).2.2.1 τ).1])
  obtain ⟨u, m₁, o⟩ := (CoreArithmeticNs4000.core_arithmetic_eq_lem_11216 l1 g σ τ τ v m).1
  obtain rfl : A = (d : ℤ) • 1 := CoreArithmeticNs4000.core_arithmetic_exists_lem_626 (by rw [hA, CoreArithmeticNs4000.matrix_eq_lem_1510, combinatoricsGraphDef_32, Matrix.map_one _ rfl rfl, Int.cast_natCast])
  have o' : ∀ N, 0 < N → matrix_linear_exists_lem_470 N (u N) * matrix_linear_exists_lem_470 N (v N) = 1 := fun N p => by rw [← map_mul, matrix_zmod_iff_lem_8.1 (o N p), map_one]
  choose B' e1 e2 using fun a b => MatrixLinearNs806.MatrixLinearNs1940.IsAbsExistsPred10 (f := fun N => (w N * u N) a b) (c := B a b) (fun N N' p q => matrix_zmod_iff_lem_8.2 (by
    rw [map_mul, map_mul, matrix_zmod_iff_lem_8.1 (m'.core_arithmetic_ne_zero_lem_468 N N' p q), matrix_zmod_iff_lem_8.1 (m₁.core_arithmetic_ne_zero_lem_468 N N' p q)]) a b) (Nat.cast_ne_zero.2 d0.ne') fun N p =>
      (matrix_zmod_iff_lem_8 (A := (d : ℤ) • (w N * u N))).2 (by
        rw [← smul_mul_assoc, ← mul_one (w N), ← mul_smul_comm, map_mul, matrix_zmod_iff_lem_8.1 (l N p), map_mul, mul_assoc,
          mul_eq_one_comm.1 (o' N p), mul_one]) a b
  have matrix_linear_eq_lem_9940 : ∀ N, 0 < N → matrix_linear_exists_lem_470 N (w N) = matrix_linear_exists_lem_470 N (of B') * matrix_linear_exists_lem_470 N (v N) := fun N p => by
    rw [← (matrix_zmod_iff_lem_8 (A := w N * u N) (B := of B')).1 fun a b => e2 a b N p, map_mul, mul_assoc, o' N p, mul_one]
  have matrix_linear_eq_lem_662 := matrix_linear_eq_lem_9940 3 three_pos
  rw [matrix_zmod_iff_lem_8.1 c, matrix_zmod_iff_lem_8.1 c', ← map_mul, mul_one] at matrix_linear_eq_lem_662
  choose T hT using matrix_zmod_iff_lem_8.2 matrix_linear_eq_lem_662.symm
  obtain rfl : β = combinatoricsGraphDef_32 (of B') := smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') (hB.symm.trans
    ((congrArg combinatoricsGraphDef_32 (Matrix.ext e1)).trans (CoreArithmeticNs4000.matrix_eq_lem_1510 d (of B'))))
  have matrix_linear_eq_lem_8308 : toR (combinatoricsGraphDef_32 (of B')) = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun a b => by
    refine ((Rat.cast_intCast _).trans (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT a b)))).trans ?_
    simp [one_apply]
  have z := _root_.CoreArithmeticNs192.MatrixLinearNs1270.core_arithmetic_exists_lem_600 ((l1 g).1 τ m.src).2.2.1 (of T) (by
    have k := congrArg toR (SymplecticGroup.mem_iff'.1 b)
    have k' := (CoreArithmeticNs4000.matrix_linear_eq_lem_13876 sqrtNormIntegralDef b m.src).2
    rw [matrix_eq_lem_766, matrix_eq_lem_766, show toR (J (Fin g) ℚ) = J (Fin g) ℝ from Matrix.ext (by
      rintro (a | a) (b | b) <;> simp [J, toR, one_apply, apply_ite (Rat.cast : ℚ → ℝ)])] at k
    rw [← e] at k'
    rw [← matrix_linear_eq_lem_8308, MatrixLinearNs2372.matrixMatrixDef_250, neg_mul, mul_neg, mul_assoc, ← k', ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * artinGaloisDef_132 τ)) k)
  rw [matrix_linear_eq_lem_9940 N MatrixLinearNs996, show of B' = 1 from sub_eq_zero.1 (Matrix.ext fun a b => (hT a b).trans
    ((congrArg (_ * ·) (congrFun (congrFun z a) b)).trans (mul_zero _))), map_one, one_mul]
open IntermediateField in
lemma artin_galois_exists_lem_250 (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : IsArtinGaloisExistsPred268) (cont_sum_eq_lem_2 : IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {k : E.AlgClosureLoc10} (o : Over k τ) {N : ℕ} (MatrixLinearNs996 : 0 < N) :
    ∃ k' : E.AlgClosureLoc10, FiniteDimensional ℚ k' ∧ ∀ σ ∈ IsPolynomialRingsEqPred380 k', ∃ v, SchemesCurvesNs244 σ τ τ v ∧ TensorLiouvilleNs68 3 (v 3) 1 ∧ TensorLiouvilleNs68 N (v N) 1 := by
  obtain ⟨M₀, h0, H⟩ := matrix_linear_eq_lem_3854 (base g 1 one_pos) (artin_galois_exists_lem_954 sqrtNormIntegralDef base a1 (CoreArithmeticNs4000.core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef) cont_sum_eq_lem_2 c2 g)
  have hM : 0 < 3 * N * M₀ := by positivity
  obtain ⟨⟨-, 𝒯, b⟩, coreArithmeticDef_2204⟩ := H _ hM (dvd_mul_left _ _)
  have d := dvd_mul_right (3 * N) M₀
  generalize 3 * N * M₀ = M at *
  obtain ⟨C, matrix_linear_lt_lem_352⟩ := finrank_card_exists_lem sqrtNormIntegralDef cont_sum_eq_lem_2 f1 b hM
  have := adjoin.finiteDimensional (((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top (A := ℚ))
  have := o.1
  obtain ⟨k₁, -, b, -⟩ := matrix_linear_lt_lem_352 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => (o.2 σ fun a m => s a (le_sup_right (b := k) m)).elim fun v x => ⟨τ, v, 1, x, Finset.mem_singleton.2 (by
      rw [(sqrtNormIntegralDef g).1]; exact (congrArg (artinGaloisDef_1512 · τ) (Matrix.map_one _ rfl rfl)).trans ((sqrtNormIntegralDef g).2.2.1 τ).1)⟩
  refine ⟨k₁, b.2.1, fun σ s => (coreArithmeticDef_2204 τ k₁ σ b s).imp fun v x => ?_⟩
  have k := fun N d => matrix_zmod_iff_lem_8.2 ((matrix_zmod_iff_lem_8.1 (x.1.core_arithmetic_ne_zero_lem_468 N M hM d)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 d x.2)))
  exact ⟨x.1, k _ ((dvd_mul_right _ _).trans d), k _ ((dvd_mul_left _ _).trans d)⟩
end

end PureShimura.BinaryPolynomial.Ab
