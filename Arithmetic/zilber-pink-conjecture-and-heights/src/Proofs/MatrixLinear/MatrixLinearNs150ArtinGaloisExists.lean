import Proofs.MatrixLinear.CoreArithmeticNs170Cont18
import Proofs.MatrixLinear.MatrixLinearNs150Abs436
import Proofs.MatrixLinear.MatrixLinearNs1048MatrixEq1014
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs150
open Matrix Finset CoreArithmeticNs170 PureShimura.L PureShimura.Top.U
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred Pair)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914)
variable {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {b c d m : ℕ}
theorem artin_galois_exists_lem_598 {κ : Type} [Fintype κ] {W : Submodule R (κ → R)} {x : κ → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, (fun i => (φ (x i) : R)) ∈ W) : x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ R
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : R) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem matrix_linear_mem_of_submodule_matrix_lem_34 (W : Submodule R (Matrix (Fin b) (Fin c) R)) {X : Matrix (Fin b) (Fin c) R} (h : ∀ φ : R →ₗ[ℚ] ℚ, mvpolyPolyMvpolyDef_106 R (X.map φ) ∈ W) : X ∈ W :=
  artin_galois_exists_lem_598 (W := W.comap (LinearEquiv.curry R R _ _).toLinearMap) (x := fun i : Fin b × Fin c => X i.1 i.2) h
theorem pm (φ : R →ₗ[ℚ] ℚ) (x : R) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem matrix_eq_lem_2338 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin c) (Fin d) ℚ) : (X * mvpolyPolyMvpolyDef_106 R A).map φ = X.map φ * A :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, mvpolyPolyMvpolyDef_106, map_sum, mul_comm (X i _), pm, mul_comm (φ _)]
theorem matrix_eq_lem_902 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin d) (Fin b) ℚ) : (mvpolyPolyMvpolyDef_106 R A * X).map φ = A * X.map φ :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, mvpolyPolyMvpolyDef_106, map_sum, pm]
theorem matrix_linear_eq_of_matrix_lem_968 (φ : R →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 b R) (A : Matrix (Fin d) (Fin b) ℚ) : φ ∘ (mvpolyPolyMvpolyDef_106 R A *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_apply, mvpolyPolyMvpolyDef_106, map_sum, pm]
theorem polynomial_rings_eq_lem_4618 (φ : R →ₗ[ℚ] ℚ) {X : CoreArithmeticNs1920 m R} {A : CoreArithmeticNs1920 m ℚ} (h : X * mvpolyPolyMvpolyDef_106 R A = mvpolyPolyMvpolyDef_106 R A * X) : X.map φ * A = A * X.map φ := by
  rw [← matrix_eq_lem_2338, h, matrix_eq_lem_902]
variable (R) in
def coeff_sum_mem_lem_80 : CoreArithmeticNs1920 m ℚ →ₐ[ℚ] CoreArithmeticNs1920 m R := (Algebra.ofId ℚ R).mapMatrix
theorem matrix_eq_lem_484 (A : CoreArithmeticNs1920 m ℚ) : mvpolyPolyMvpolyDef_106 R A = coeff_sum_mem_lem_80 R A := rfl
theorem matrix_mem_lem_174 (τ : R →+* R') (A : Matrix (Fin b) (Fin c) ℚ) : (mvpolyPolyMvpolyDef_106 R A).map τ = mvpolyPolyMvpolyDef_106 R' A := Matrix.ext fun _ _ => map_ratCast τ _
theorem matrix_linear_mem_lem_538 {a x : CoreArithmeticNs1920 m ℚ} (h : x ∈ Algebra.adjoin ℚ {a}) : mvpolyPolyMvpolyDef_106 R x ∈ Algebra.adjoin R {mvpolyPolyMvpolyDef_106 R a} :=
  Algebra.adjoin_le (S := ((Algebra.adjoin R {mvpolyPolyMvpolyDef_106 R a}).restrictScalars ℚ).comap (coeff_sum_mem_lem_80 R)) (Set.singleton_subset_iff.2
    (Algebra.self_mem_adjoin_singleton R _)) h
theorem matrix_linear_mem_lem_90 (φ : R →ₗ[ℚ] ℚ) {a : CoreArithmeticNs1920 m ℚ} {x : CoreArithmeticNs1920 m R} (h : x ∈ Algebra.adjoin R {mvpolyPolyMvpolyDef_106 R a}) : x.map φ ∈ Algebra.adjoin ℚ {a} := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [Polynomial.aeval_eq_sum_range, show ∀ x : CoreArithmeticNs1920 m R, x.map φ = φ.mapMatrix x from fun _ => rfl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [matrix_eq_lem_484, ← map_pow, show φ.mapMatrix (P.coeff i • coeff_sum_mem_lem_80 R (a ^ i)) = φ (P.coeff i) • a ^ i from Matrix.ext fun _ _ =>
    (congrArg φ (mul_comm _ _)).trans ((pm φ _ _).trans (mul_comm _ _))]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) _) _
theorem det_eq_of_matrix_lem_74 {S A : Type} [CommRing S] [Ring A] [Algebra S A] {a x : A} (h : x ∈ Algebra.adjoin S {a * a}) : x ∈ Algebra.adjoin S {a} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton S a) (Algebra.self_mem_adjoin_singleton S a))) h
theorem abs_eq_lem_298 {S : Type} [CommRing S] {ψ a x : CoreArithmeticNs1920 m S} (s : aᵀ * ψ = -(ψ * a)) (h : x ∈ Algebra.adjoin S {a * a}) : xᵀ * ψ = ψ * x := by
  induction h using Algebra.adjoin_induction with
  | mem x h => rw [h, transpose_mul, mul_assoc, s, mul_neg, ← mul_assoc, s, neg_mul, neg_neg, mul_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ u v => rw [transpose_add, add_mul, mul_add, u, v]
  | mul x y p q u v => rw [transpose_mul, mul_assoc, u, ← mul_assoc, v, mul_assoc, linear_recurrence_eq_of_matrix_lem_16 (linear_recurrence_eq_of_matrix_lem_16 rfl p).symm q]
variable (R) in
def prod_eq_of_mvpoly_poly_lem_28 (ρ : Fin b → CoreArithmeticNs1920 m ℚ) : IsPolynomialRingsEqPred490 b R →ₗ[R] CoreArithmeticNs1920 m R := Fintype.linearCombination R fun k => mvpolyPolyMvpolyDef_106 R (ρ k)
section
variable (ρ : Fin b → CoreArithmeticNs1920 m ℚ)
theorem sum_eq_lem_786 (u : IsPolynomialRingsEqPred490 b R) : prod_eq_of_mvpoly_poly_lem_28 R ρ u = ∑ k, u k • mvpolyPolyMvpolyDef_106 R (ρ k) := rfl
theorem matrix_sum_eq_lem_72 (x : IsPolynomialRingsEqPred490 b ℚ) : mvpolyPolyMvpolyDef_106 R (∑ k, x k • ρ k) = prod_eq_of_mvpoly_poly_lem_28 R ρ (polynomialRingsDef_1212 R x) := Matrix.ext fun i j => by simp [sum_eq_lem_786, mvpolyPolyMvpolyDef_106, polynomialRingsDef_1212, Matrix.sum_apply]
theorem matrix_sum_eq_lem_164 (φ : R →ₗ[ℚ] ℚ) (u : IsPolynomialRingsEqPred490 b R) : (prod_eq_of_mvpoly_poly_lem_28 R ρ u).map φ = ∑ k, φ (u k) • ρ k := Matrix.ext fun i j => by
  simp [sum_eq_lem_786, mvpolyPolyMvpolyDef_106, Matrix.sum_apply, mul_comm (u _), pm, mul_comm (φ _)]
theorem matrix_eq_lem_2130 (τ : R →+* R') (u : IsPolynomialRingsEqPred490 b R) : (prod_eq_of_mvpoly_poly_lem_28 R ρ u).map τ = prod_eq_of_mvpoly_poly_lem_28 R' ρ (τ ∘ u) := Matrix.ext fun i j => by simp [sum_eq_lem_786, mvpolyPolyMvpolyDef_106, Matrix.sum_apply]
theorem matrix_sum_eq_lem_106 (k) : prod_eq_of_mvpoly_poly_lem_28 R ρ (Pi.single k 1) = mvpolyPolyMvpolyDef_106 R (ρ k) := by simp [prod_eq_of_mvpoly_poly_lem_28]
theorem matrix_sum_eq_lem_82 (S : Matrix (Fin b) (Fin c) R) (x : IsPolynomialRingsEqPred490 c R) : prod_eq_of_mvpoly_poly_lem_28 R ρ (S *ᵥ x) = ∑ k, x k • prod_eq_of_mvpoly_poly_lem_28 R ρ (Sᵀ k) := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [mulVec, dotProduct, mul_comm]
variable {ρ} in
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {ρ' : Fin c → CoreArithmeticNs1920 d ℚ} {W : Matrix (Fin m) (Fin d) R} {S : Matrix (Fin b) (Fin c) R}
    (h : ∀ k, W * mvpolyPolyMvpolyDef_106 R (ρ' k) = prod_eq_of_mvpoly_poly_lem_28 R ρ (Sᵀ k) * W) (x : IsPolynomialRingsEqPred490 c R) : W * prod_eq_of_mvpoly_poly_lem_28 R ρ' x = prod_eq_of_mvpoly_poly_lem_28 R ρ (S *ᵥ x) * W := by
  simp only [matrix_sum_eq_lem_82, sum_eq_lem_786 ρ', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
variable (R) in
def mvpoly_poly_lin_indep_le_lem : Subalgebra R (CoreArithmeticNs1920 b R × CoreArithmeticNs1920 m R) where
  carrier := {x | ∀ u, prod_eq_of_mvpoly_poly_lem_28 R ρ (x.1 *ᵥ u) = x.2 * prod_eq_of_mvpoly_poly_lem_28 R ρ u}
  mul_mem' {x y} p q u := by rw [Prod.fst_mul, Prod.snd_mul, ← mulVec_mulVec, p, q, mul_assoc]
  add_mem' {x y} p q u := by rw [Prod.fst_add, Prod.snd_add, add_mulVec, map_add, p, q, add_mul]
  algebraMap_mem' r u := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {ρ} in
theorem matrix_sum_mem_lem_6 (τ : R →+* R') {X Y} (h : (X, Y) ∈ mvpoly_poly_lin_indep_le_lem R ρ) : (X.map τ, Y.map τ) ∈ mvpoly_poly_lin_indep_le_lem R' ρ := fun u => by
  rw [matrix_sum_eq_lem_82, sum_eq_lem_786, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← matrix_mem_lem_174 τ, ← Matrix.map_mul, ← matrix_sum_eq_lem_106, ← h, matrix_eq_lem_2130, mulVec_single_one]; rfl
variable {ρ} in
theorem matrix_linear_eq_lem_11058 {B : Fin b → CoreArithmeticNs1920 m ℚ} (h : ∑ k, ρ k * B k = 1) {x y : CoreArithmeticNs1920 m R} (e : ∀ u, x * prod_eq_of_mvpoly_poly_lem_28 R ρ u = y * prod_eq_of_mvpoly_poly_lem_28 R ρ u) : x = y := by
  rw [← mul_one x, ← mul_one y, ← matrix_eq_lem_1778, ← h]
  simp only [matrix_sum_eq_lem_100, matrix_eq_lem_2100, mul_sum, ← mul_assoc, ← matrix_sum_eq_lem_106, e]
end
variable {D : PolynomialRingsNs280} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ} {y v : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_mem_lem_2380 (φ : R →ₗ[ℚ] ℚ) {X : CoreArithmeticNs1920 D.n R} (h : X ∈ coeff_eq_lem_6 D.L R) : X.map φ ∈ IsMvpolyPolyExistsPred54 D := fun x => polynomial_rings_eq_lem_4618 φ (matrix_eq_lem_2538 (R := R) x ▸ mvpoly_poly_eq_lem_914.1 h _)
theorem matrix_linear_iff_lem_772 (h : MatrixLinearNs2128 D.L y v) (u) : u ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v := by rw [WittSubspaceNs26.matrix_linear_mem_lem_2632, h, mulVec_neg, dotProduct_neg, neg_neg]
theorem submodule_iff_lem_126 (h : y ∈ D.X) : v ∈ D.pp y ↔ MatrixLinearNs2128 D.L y v := ⟨fun k => matrix_linear_iff_lem_1210.2 (matrix_linear_eq_lem_10982 h k), fun k => ⟨-_, (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (matrix_linear_iff_lem_1210.1 k))⟩⟩
theorem matrix_linear_prop_of_submodule_lem_70 {T : CoreArithmeticNs1920 D.n ℝ} {r : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] CoreArithmeticNs1920 m ℝ} (matrix_linear_le_of_matrix_lem_2 : ∀ x y, r (ad D.L ℝ x *ᵥ y) = r x * r y - r y * r x) {E ζ : CoreArithmeticNs1920 m ℝ} (l : ℝ)
    (complexAnalyticDef_42 : E * E = E) (IsSumEqPred54 : ∀ x, T *ᵥ x = x → Commute (r x) E) (h_step_hyp_11952 : ∀ x, Commute (r x) ζ) (h_step_hyp_7094 : Commute E ζ) {𝔭 : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
    (j : ((l • r y + ζ) * E) ^ 3 = -((l • r y + ζ) * E)) {y'} (m : y' ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) 𝔭 𝔭))
    (f : T *ᵥ y = y) (f' : T *ᵥ y' = y') (h : ∀ v ∈ 𝔭, T *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0) :
    ∃ q : ℚ, l ^ 2 * (r y' * r y * E).trace = q := by
  have k : ∀ X, (∀ v ∈ 𝔭, Commute (r v) X) → Commute (r y') X ∧ (r y' * X).trace = 0 := fun X c => by
    clear f' h
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, p, w, q, rfl⟩ := m
      rw [matrix_linear_le_of_matrix_lem_2, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, ← (c v p).eq, mul_assoc, sub_self]
      exact ⟨((c v p).mul_left (c w q)).sub_left ((c w q).mul_left (c v p)), rfl⟩
    | zero => simp
    | add x y _ _ u v => rw [map_add, add_mul, trace_add, u.2, v.2]; exact ⟨u.1.add_left v.1, add_zero _⟩
    | smul c x _ u => rw [map_smul, smul_mul_assoc, trace_smul, u.2]; exact ⟨u.1.smul_left c, smul_zero _⟩
  have c1 : ∀ v ∈ 𝔭, Commute (r v) ((l • r (y - y') + ζ) * E) := fun v p => (((show Commute (r v) (r (y - y')) from sub_eq_zero.1 (by
    rw [← matrix_linear_le_of_matrix_lem_2, (h v p).2, map_zero])).smul_right l).add_right (h_step_hyp_11952 v)).mul_right (IsSumEqPred54 v (h v p).1)
  have c2 : Commute E ((l • r (y - y') + ζ) * E) :=
    (((IsSumEqPred54 _ (by rw [mulVec_sub, f, f'])).symm.smul_right l).add_right h_step_hyp_7094).mul_right (.refl E)
  have e1 : (l • r y + ζ) * E - (l • r (y - y') + ζ) * E = l • (r y' * E) := by
    rw [← sub_mul, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_cancel, smul_mul_assoc]
  refine (matrix_linear_eq_lem_1674 (eq_add_of_sub_eq e1 ▸ (((k _ c1).1.mul_left c2).smul_left l).add_left (.refl _)) j fun i => by
    rw [e1, smul_mul_assoc, mul_assoc, trace_smul, (k _ fun v p => (IsSumEqPred54 v (h v p).1).mul_right ((c1 v p).pow_right i)).2, smul_zero]).imp
    fun q e => ?_
  rw [← e, e1, smul_mul_assoc, mul_assoc _ E, ← mul_assoc E, (((IsSumEqPred54 y f).symm.smul_right l).add_right h_step_hyp_7094).eq, mul_assoc _ E, complexAnalyticDef_42, add_mul, mul_add,
    trace_smul, trace_add, (k _ fun v p => (h_step_hyp_11952 v).mul_right (IsSumEqPred54 v (h v p).1)).2, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_smul, pow_two, mul_assoc (r y'), smul_eq_mul]
variable (p : Pair D m ρ ψ a z t e)
include p
theorem matrix_linear_eq_zero_lem_1684 (x y : IsPolynomialRingsEqPred490 D.n R) : prod_eq_of_mvpoly_poly_lem_28 R ρ (ad D.L R x *ᵥ y) = prod_eq_of_mvpoly_poly_lem_28 R ρ x * prod_eq_of_mvpoly_poly_lem_28 R ρ y - prod_eq_of_mvpoly_poly_lem_28 R ρ y * prod_eq_of_mvpoly_poly_lem_28 R ρ x := sum_eq_of_matrix_lem_116 _ (fun i j => by
  simpa only [matrix_eq_lem_484, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (coeff_sum_mem_lem_80 R) (p.lie i j).1) x y
omit p in
theorem matrix_linear_eq_lem_13628 {x : CoreArithmeticNs1920 m ℚ} (h : xᵀ * ψ + ψ * x = 0) : (mvpolyPolyMvpolyDef_106 R x)ᵀ * mvpolyPolyMvpolyDef_106 R ψ = -(mvpolyPolyMvpolyDef_106 R ψ * mvpolyPolyMvpolyDef_106 R x) := eq_neg_of_add_eq_zero_left (by
  have := congrArg (coeff_sum_mem_lem_80 R) h
  rwa [map_add, map_mul, map_mul, map_zero] at this)
theorem matrix_linear_eq_lem_11754 (x : IsPolynomialRingsEqPred490 D.n R) : (prod_eq_of_mvpoly_poly_lem_28 R ρ x)ᵀ * mvpolyPolyMvpolyDef_106 R ψ = -(mvpolyPolyMvpolyDef_106 R ψ * prod_eq_of_mvpoly_poly_lem_28 R ρ x) := by
  simp only [sum_eq_lem_786, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg,
    fun k => matrix_linear_eq_lem_13628 (R := R) (p.lie k k).2.1]
theorem matrix_linear_exists_lem_314 (x : IsPolynomialRingsEqPred490 D.n R) : Commute (prod_eq_of_mvpoly_poly_lem_28 R ρ x) (mvpolyPolyMvpolyDef_106 R a) := sum_eq_lem_786 ρ x ▸ Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm (coeff_sum_mem_lem_80 R)) _
theorem hat : ∃ ω ∈ IsMvpolyPolyExistsPred54 D, (mvpolyPolyMvpolyDef_106 R ω, mvpolyPolyMvpolyDef_106 R a * mvpolyPolyMvpolyDef_106 R a) ∈ mvpoly_poly_lin_indep_le_lem R ρ ∧ ∀ X ∈ coeff_eq_lem_6 D.L R, ∃ Y ∈ Algebra.adjoin R {mvpolyPolyMvpolyDef_106 R a * mvpolyPolyMvpolyDef_106 R a}, (X, Y) ∈ mvpoly_poly_lin_indep_le_lem R ρ := by
  obtain ⟨ω, c, h, k⟩ := p.cm.2.2.2.2.2.2
  have : (mvpolyPolyMvpolyDef_106 R ω, mvpolyPolyMvpolyDef_106 R a * mvpolyPolyMvpolyDef_106 R a) ∈ mvpoly_poly_lin_indep_le_lem R ρ := fun u => by
    rw [matrix_sum_eq_lem_82, sum_eq_lem_786, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, ← matrix_eq_lem_2100, ← matrix_eq_lem_2100, ← h, matrix_sum_eq_lem_72]; rfl
  refine ⟨ω, c, this, fun X m => ?_⟩
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (matrix_linear_mem_of_submodule_matrix_lem_34 (Algebra.adjoin R {mvpolyPolyMvpolyDef_106 R ω}).toSubmodule fun φ => matrix_linear_mem_lem_538 (k (matrix_linear_mem_lem_2380 φ m)))
  exact ⟨_, Polynomial.aeval_mem_adjoin_singleton _ _, matrix_linear_mem_lem_2152 this P⟩
theorem matrix_linear_iff_lem_1178 (i) (u : IsPolynomialRingsEqPred490 D.n R) : mvpolyPolyMvpolyDef_106 R (t i) *ᵥ u = u ↔ Commute (prod_eq_of_mvpoly_poly_lem_28 R ρ u) (mvpolyPolyMvpolyDef_106 R (e i)) :=
  have k := (p.inv i).2.2.2.2.2.2
  ⟨fun h => artin_galois_exists_lem_598 (W := LinearMap.eqLocus (LinearMap.mulRight R (mvpolyPolyMvpolyDef_106 R (e i)) ∘ₗ prod_eq_of_mvpoly_poly_lem_28 R ρ) (LinearMap.mulLeft R (mvpolyPolyMvpolyDef_106 R (e i)) ∘ₗ prod_eq_of_mvpoly_poly_lem_28 R ρ)) fun φ =>
    (matrix_sum_eq_lem_72 (R := R) ρ (φ ∘ u) ▸ Commute.map ((k (φ ∘ u)).1 (by rw [← matrix_linear_eq_of_matrix_lem_968, h])) (coeff_sum_mem_lem_80 R) : Commute (prod_eq_of_mvpoly_poly_lem_28 R ρ _) _),
  fun h => artin_galois_exists_lem_598 (W := LinearMap.eqLocus (mvpolyPolyMvpolyDef_106 R (t i)).mulVecLin .id) fun φ => (matrix_linear_eq_of_matrix_lem_294 _ _).trans (congrArg (polynomialRingsDef_1212 R) ((k (φ ∘ u)).2
    (matrix_sum_eq_lem_164 ρ φ u ▸ polynomial_rings_eq_lem_4618 φ h)))⟩
theorem matrix_linear_lt_lem_138 (hy : y ∈ D.X) (f : ∀ i, coreArithmeticDef_224 (t i) y = y) : ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v →
    (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := by
  by_cases o : ∀ i, ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v → v = 0
  · exact ⟨1, one_pos, fun i v a b => by simp [o i v a b, combinatoricsGraphDef_26]⟩
  push Not at o
  obtain ⟨i, v₀, a0, matrix_linear_eq_lem_4104, c0⟩ := o
  obtain ⟨q, q0, h⟩ := p.prop
  suffices ∃ q' : ℚ, q = q' by obtain ⟨q, rfl⟩ := this; exact ⟨q, Rat.cast_pos.1 q0, fun i => h i y hy (f i)⟩
  replace h : ∀ v ∈ D.pp y, artin_galois_iff_lem_86 (t i) *ᵥ v = v → (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ v ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := h i y hy (f i)
  let 𝔭 := D.pp y ⊓ LinearMap.eqLocus (artin_galois_iff_lem_86 (t i)).mulVecLin .id
  have hT : MatrixLinearNs2814 D.L (artin_galois_iff_lem_86 (t i)) := submodule_abs_mem_lem_16 (p.inv i).1.2.2
  have hθ := matrix_linear_eq_lem_8440 (matrix_linear_mem_lem_2604 hy).1
  have polynomial_rings_eq_lem_7266 : artin_galois_iff_lem_86 (t i) *ᵥ y = y := f i
  have s : ∀ c, matrixDef_210 D.L y *ᵥ c = c → artin_galois_iff_lem_86 (t i) *ᵥ c = c → ∀ v ∈ 𝔭, ad D.L ℝ v *ᵥ c ∈ 𝔭 := fun c a b v m =>
    ⟨(submodule_iff_lem_126 hy).2 ((hθ.matrix_linear_le_of_matrix_lem_2 _ _).trans (by rw [a, (submodule_iff_lem_126 hy).1 m.1, matrix_linear_eq_lem_11984, neg_mulVec])), (hT.matrix_linear_le_of_matrix_lem_2 _ _).trans (by rw [b, show _ *ᵥ v = v from m.2]; rfl)⟩
  have IsSumEqPred54 := fun x => (matrix_linear_iff_lem_1178 (R := ℝ) p i x).1
  have k : ∀ x ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭), matrixDef_210 D.L y *ᵥ x = x ∧ artin_galois_iff_lem_86 (t i) *ᵥ x = x ∧
      (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ x * prod_eq_of_mvpoly_poly_lem_28 ℝ ρ y * artin_galois_iff_lem_86 (e i)).trace = q * (x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ y) := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, a, w, b, rfl⟩ := m
      refine ⟨(hθ.matrix_linear_le_of_matrix_lem_2 _ _).trans (by rw [(submodule_iff_lem_126 hy).1 a.1, (submodule_iff_lem_126 hy).1 b.1, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg, neg_neg]),
        (hT.matrix_linear_le_of_matrix_lem_2 _ _).trans (by rw [show _ *ᵥ v = v from a.2, show _ *ᵥ w = w from b.2]), ?_⟩
      have c := s y matrix_eq_lem_2460 polynomial_rings_eq_lem_7266 v a
      have IsMatrixSumEqPred2 : ∀ X, (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ v * X * artin_galois_iff_lem_86 (e i)).trace = (X * prod_eq_of_mvpoly_poly_lem_28 ℝ ρ v * artin_galois_iff_lem_86 (e i)).trace := fun X => by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (X * Y).trace) (IsSumEqPred54 v a.2).symm
      have s2 : (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ (ad D.L ℝ v *ᵥ y) * prod_eq_of_mvpoly_poly_lem_28 ℝ ρ w * artin_galois_iff_lem_86 (e i)).trace = (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ w * prod_eq_of_mvpoly_poly_lem_28 ℝ ρ (ad D.L ℝ v *ᵥ y) * artin_galois_iff_lem_86 (e i)).trace := by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ w * Y).trace) (IsSumEqPred54 _ c.2).symm
      have h1 := h _ (add_mem b c).1 (add_mem b c).2
      have h2 := h _ b.1 b.2
      have h3 := h _ c.1 c.2
      have h4 := congrArg (fun Y => (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ w * Y * artin_galois_iff_lem_86 (e i)).trace) (matrix_linear_eq_zero_lem_1684 p v y)
      have := IsMatrixSumEqPred2 (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ w * prod_eq_of_mvpoly_poly_lem_28 ℝ ρ y)
      simp only [map_add, pow_two, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, dotProduct_add, s2, matrix_linear_eq_lem_2948 _ w, mul_sub,
        sub_mul, trace_sub, ← mul_assoc] at h1 h2 h3 h4 this
      rw [matrix_eq_lem_1636, matrix_linear_eq_zero_lem_1684 p, sub_mul, sub_mul, trace_sub]
      linear_combination this - (h1 - h2 - h3) / 2 + h4
    | zero => simp
    | add x y _ _ u v => simp only [map_add, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, u, v, and_self]
    | smul c x _ u => simp only [map_smul, smul_mul_assoc, trace_smul, mulVec_smul, smul_dotProduct, u, mul_smul_comm, and_self]
  obtain ⟨y', m, o⟩ := proj (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy) (Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭)) y
  replace o : ∀ x ∈ _, (y - y') ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 := fun x m => neg_eq_zero.1 ((k x m).1 ▸ WittSubspaceNs26.matrix_linear_mem_lem_2632 _ x ▸ o x m)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := k y' m
  have c : ∀ v ∈ 𝔭, artin_galois_iff_lem_86 (t i) *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0 := fun v a => ⟨a.2, by_contra fun n => by
    have b := s (y - y') (by rw [mulVec_sub, matrix_eq_lem_2460, linear_recurrence_eq_lem_486]) (by rw [mulVec_sub, polynomial_rings_eq_lem_7266, linear_recurrence_eq_lem_500]) v a
    have := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).dotProduct_mulVec_pos n
    rw [star_trivial, matrix_linear_iff_lem_772 ((submodule_iff_lem_126 hy).1 b.1), matrix_eq_lem_1636, o _ (Submodule.subset_span ⟨_, a, _, b, rfl⟩), neg_zero] at this
    exact this.false⟩
  have matrix_linear_eq_lem_13958 := Commute.map (p.inv i).2.2.2.2.2.1.symm matrixDef_730
  have complexAnalyticDef_42 : artin_galois_iff_lem_86 (e i) * artin_galois_iff_lem_86 (e i) = artin_galois_iff_lem_86 (e i) := (map_mul matrixDef_730 _ _).symm.trans (congrArg matrixDef_730 (p.inv i).2.2.2.1)
  obtain ⟨witt_subspace_eq_lem_336, e1⟩ := matrix_linear_prop_of_submodule_lem_70 (matrix_linear_eq_zero_lem_1684 p) 2 complexAnalyticDef_42 IsSumEqPred54 (fun x => linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_exists_lem_314 p x) p.cm.2.2.2.2.2.1) (linear_recurrence_eq_of_matrix_lem_16 matrix_linear_eq_lem_13958 p.cm.2.2.2.2.2.1) (by
    have : Commute (matrixDef_326 ρ z y) (artin_galois_iff_lem_86 (e i)) := (matrix_linear_eq_lem_7920 p matrix_linear_eq_lem_13958 (IsSumEqPred54 y polynomial_rings_eq_lem_7266).symm).symm
    exact (this.mul_pow 3).trans (by
      rw [IsIdempotentElem.pow_succ_eq 2 complexAnalyticDef_42, pow_succ', mul_assoc, show matrixDef_326 ρ z y ^ 2 * _ = _ from (p.two i y hy (f i)).1, mul_neg]; rfl)) m polynomial_rings_eq_lem_7266 linear_recurrence_eq_lem_500 c
  obtain ⟨core_arithmetic_exists_lem_182, e2⟩ := matrix_linear_prop_of_submodule_lem_70 (r := matrixDef_478 D.L ℝ) matrix_linear_eq_lem_4996 1 (mul_one 1) (fun _ _ => .one_right _) (fun _ => .zero_right _) (.zero_right _)
    (by simpa [← matrix_linear_eq_lem_13338] using (matrix_linear_mem_lem_2604 hy).1) m polynomial_rings_eq_lem_7266 linear_recurrence_eq_lem_500 c
  rw [one_pow, one_mul, mul_one, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_12614] at e2
  refine ⟨witt_subspace_eq_lem_336 / 4 / core_arithmetic_exists_lem_182, ?_⟩
  push_cast
  rw [← e1, linear_recurrence_eq_lem_320, e2, eq_div_iff fun n => c0 ?_]
  · ring
  have : y' = 0 := by_contra fun n' => by
    have := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).dotProduct_mulVec_pos n'
    rw [star_trivial, WittSubspaceNs26.matrix_linear_mem_lem_2632, linear_recurrence_eq_lem_486, ← sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (o _ m)), matrix_linear_eq_lem_2948, e2, n, neg_zero] at this
    exact this.false
  have b := (c v₀ ⟨a0, matrix_linear_eq_lem_4104⟩).2
  rw [this, sub_zero] at b
  exact neg_eq_zero.1 ((matrix_linear_eq_lem_10982 hy a0).symm.trans (by rw [matrix_eq_lem_1910 y v₀, b, neg_zero, mulVec_zero]))
variable (k : MatrixLinearProductsNs ρ ψ z y)
include k
theorem mvpoly_poly_eq_lem_14 (a0 : a ≠ 0) {P : CoreArithmeticNs1920 m ℝ} {c : ℝ} (h : artin_galois_iff_lem_86 a * artin_galois_iff_lem_86 a * P = c • P) (n : P ≠ 0) : c < 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall.1 (mt ext_iff_mulVec.2 n)
  rw [zero_mulVec] at core_arithmetic_eq_lem_15176
  have k : (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z y).PosDef := k
  have h1 := k.dotProduct_mulVec_pos (x := artin_galois_iff_lem_86 a *ᵥ P *ᵥ v) fun e => core_arithmetic_eq_lem_15176 (mulVec_injective_of_isUnit
    ((polynomialRingsDef_528 p.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) a0).map matrixDef_730) (e.trans (mulVec_zero _).symm))
  rw [star_trivial, ← vecMul_transpose (artin_galois_iff_lem_86 a) (P *ᵥ v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ _ᵀ, ← mul_assoc, matrix_linear_eq_lem_2466 p, neg_mul,
    mul_assoc, (matrix_linear_mem_lem_486 p (.refl _) (matrix_linear_eq_lem_3282 p y).symm).eq, neg_mulVec, ← mul_assoc, ← mulVec_mulVec _ _ (artin_galois_iff_lem_86 a), mulVec_mulVec _ (artin_galois_iff_lem_86 a),
    mulVec_mulVec v, h, smul_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, neg_pos] at h1
  exact neg_of_mul_neg_left h1 (k.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176).le
theorem poly_deriv_ne_zero_of_inf_place_finrank_lem (s : ∀ c : CoreArithmeticNs1920 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}) (sumDef_200 : D.y₀ ≠ 0) :
    ∃ B : Fin D.n → CoreArithmeticNs1920 m ℚ, ∑ k, ρ k * B k = 1 := by
  let Φ : (Fin D.n → IsPolynomialRingsEqPred490 m ℚ) →ₗ[ℚ] IsPolynomialRingsEqPred490 m ℚ := ∑ k, (ρ k).mulVecLin ∘ₗ .proj k
  have hΦ : ∀ v, Φ v = ∑ k, ρ k *ᵥ v k := fun v => LinearMap.sum_apply _ _ _
  have h1 : ∀ i v, ρ i *ᵥ v ∈ LinearMap.range Φ := fun i v => ⟨Pi.single i v, by simp [hΦ, Pi.single_apply, apply_ite (mulVec _)]⟩
  rcases matrix_linear_mem_of_submodule_lem_140 p k s (LinearMap.range Φ) (by
    rintro _ ⟨v, rfl⟩
    rw [hΦ, mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_mulVec, (p.lie i i).2.2, ← mulVec_mulVec]; exact h1 _ _) fun i v _ => h1 i v with h | h
  · have r : ∀ i, ρ i = 0 := fun i => ext_iff_mulVec.2 fun v => (h.le (h1 i v)).trans (zero_mulVec _).symm
    have f : ∀ u, coreArithmeticDef_224 (t 0) u = u := fun u => (matrix_linear_iff_lem_1178 p 0 u).2 (by simp [sum_eq_lem_786, r, matrix_sum_eq_zero_lem_10])
    obtain ⟨q, q0, h⟩ := p.prop
    refine (sumDef_200 (matrix_linear_eq_zero_lem_210 D.mem (ext_iff_mulVec.2 fun w => (zero_mulVec w).symm ▸ by_contra fun n => ?_))).elim
    have := h 0 _ MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1022 (f _) _ ⟨w, rfl⟩ (f _)
    exact (mul_pos q0 ((WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1022).dotProduct_mulVec_pos n)).ne' ((congrArg _ (matrix_linear_iff_lem_772 (matrix_linear_eq_lem_5566 D.mem w) _)).trans
      (this.symm.trans (by simp [r, artin_galois_iff_lem_86])))
  choose v core_arithmetic_eq_lem_15176 using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨fun k => of fun i j => v j k i, Matrix.ext fun i j => by
    simpa [hΦ, Matrix.sum_apply, one_apply, Pi.single_apply, mul_apply, mulVec, dotProduct] using congrFun (core_arithmetic_eq_lem_15176 j) i⟩

end PureShimura.MatrixLinearNs1676.MatrixLinearNs150
