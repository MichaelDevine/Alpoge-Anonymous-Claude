import Proofs.MatrixLinear.CoreArithmeticNs3620ArtinGaloisExists
import Proofs.WittSubspace.AbPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs1070
import Proofs.CoreArithmetic.LPolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.CoreArithmeticNs3620
open Matrix Complex PureShimura.L PureShimura.MatrixLinearNs1270 W
open MatrixLinearNs2372 (AbelianHeightsNs14 toR artinGaloisDef_132)
open ArtinGaloisNs880 (LinearRecurrenceNs94)
open Lie (matrix_linear_le_of_matrix_lem_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g : ℕ} {L : MatrixMatrixSumStruct n} {ι κ K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
theorem artin_galois_mem_lem_616 (f : K →+* K') {s : Set (Matrix ι ι K)} {B : Subalgebra K' (Matrix ι ι K')} (h : ∀ a ∈ s, a.map f ∈ B) {x}
    (m : x ∈ Algebra.adjoin K s) : x.map f ∈ B := by
  change f.mapMatrix x ∈ B
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact Set.mem_of_eq_of_mem (Matrix.diagonal_map (map_zero f)) (B.algebraMap_mem (f r))
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_of_matrix_lem_748 [CharZero K] [CharZero K'] (f : K →+* K') (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) (x : IsPolynomialRingsEqPred490 n K) :
    (coreArithmeticDef_1672 ρ K x).map f = coreArithmeticDef_1672 ρ K' (f ∘ x) := by
  ext i j; simp [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem submodule_eq_lem_158 (f : K →+* K') (c : K) (x : κ → K) : f ∘ (c • x) = f c • (f ∘ x) := funext fun _ => map_mul f _ _
def polynomialRingsDef_2 (f : K →+* K') (W : Submodule K' (κ → K')) : Submodule K (κ → K) where
  carrier := {x | f ∘ x ∈ W}
  add_mem' {a b} p q := show f ∘ (a + b) ∈ W from (funext fun _ => map_add f _ _ : f ∘ (a + b) = f ∘ a + f ∘ b) ▸ add_mem p q
  zero_mem' := Set.mem_of_eq_of_mem (x := f ∘ (0 : κ → K)) (funext fun _ => map_zero f) W.zero_mem
  smul_mem' c x p := show f ∘ (c • x) ∈ W from submodule_eq_lem_158 f c x ▸ W.smul_mem _ p
theorem matrix_linear_mem_of_submodule_lem_238 {f : K →+* K'} {W : Submodule K' (κ → K')} {x z} (e : f ∘ x = z) (m : z ∈ W) : x ∈ polynomialRingsDef_2 f W := show f ∘ x ∈ W from e ▸ m
theorem matrix_linear_mem_lem_2814 [CharZero K] (f : K →+* ℂ) (x : IsPolynomialRingsEqPred490 n ℚ) : (f ∘ fun i => (x i : K)) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) :=
  funext fun _ => (map_ratCast f _).trans (ofReal_ratCast _).symm
theorem submodule_le_lem_112 {U : MatrixLinearNs1520 n} {x} (m : x ∈ U) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ core_arithmetic_le_lem U := Submodule.subset_span ⟨x, m, rfl⟩
theorem linear_recurrence_iff_lem_90 {U V : MatrixLinearNs1520 n} (h : U ≤ V) : core_arithmetic_le_lem U ≤ core_arithmetic_le_lem V := submodule_le_lem_38 fun _ m => submodule_le_lem_112 (h m)
theorem matrix_linear_eq_zero_lem_858 {M : Type} [AddCommGroup M] [Module ℂ M] {U V : MatrixLinearNs1520 n} (B : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ U, ∀ z ∈ V, B (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 z)) = 0) : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem V, B x z = 0 := fun x a _ b =>
  submodule_le_lem_38 (W := LinearMap.ker (B x)) (fun z b => submodule_le_lem_38 (W := LinearMap.ker (B.flip _)) (fun x a => h x a z b) a) b
variable (L) in
def matrixLinearDef_516 : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ := mulVecBilin ℂ ℂ ∘ₗ matrixDef_478 L ℂ
theorem matrix_linear_eq_zero_lem_1000 (x z : IsPolynomialRingsEqPred490 n ℚ) : ad L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 z) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (ad L ℚ x *ᵥ z)) := by rw [← matrix_linear_eq_lem_6016, matrix_eq_lem_2468, matrix_linear_le_of_matrix_lem_2]
theorem matrix_linear_eq_zero_lem_1242 {U V : MatrixLinearNs1520 n} (h : ∀ x ∈ U, ∀ z ∈ V, ad L ℚ z *ᵥ x = 0) : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem V, ad L ℂ x *ᵥ z = 0 :=
  matrix_linear_eq_zero_lem_858 (matrixLinearDef_516 L) fun x a z b => (matrix_linear_eq_zero_lem_1000 x z).trans (by rw [matrix_eq_lem_1910, h x a z b, neg_zero, matrix_eq_lem_1794]; exact funext fun _ => Rat.cast_zero)
theorem matrix_linear_eq_lem_9404 {V : CoreArithmeticNs3798 n ℂ} (h : MatrixLinearNs2734 L V) : LinearRecurrenceNs62 L V := ⟨h.1, fun I l s a => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  a x m _ (matrix_eq_lem_1910 (L := L) x y ▸ neg_mem (s y p x m))⟩

variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
theorem matrix_linear_mem_lem_1420 (h : ∀ x ∈ U, ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem U,
    coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ x *ᵥ z) = coreArithmeticDef_1672 ρ ℂ x * coreArithmeticDef_1672 ρ ℂ z - coreArithmeticDef_1672 ρ ℂ z * coreArithmeticDef_1672 ρ ℂ x := fun x a z b => sub_eq_zero.1
  (matrix_linear_eq_zero_lem_858 ((matrixLinearDef_516 D.L).compr₂ (coreArithmeticDef_1672 ρ ℂ) - LinearMap.compl₁₂ (LinearMap.mul ℂ (AbelianHeightsNs14 g ℂ) - (LinearMap.mul ℂ _).flip) (coreArithmeticDef_1672 ρ ℂ) (coreArithmeticDef_1672 ρ ℂ)) (fun x a z b =>
    sub_eq_zero.2 (by
      change coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ _ *ᵥ _) = coreArithmeticDef_1672 ρ ℂ _ * coreArithmeticDef_1672 ρ ℂ _ - coreArithmeticDef_1672 ρ ℂ _ * coreArithmeticDef_1672 ρ ℂ _
      rw [matrix_linear_eq_zero_lem_1000]; simp only [matrix_eq_lem_1794, matrix_eq_lem_1150, h x a z b]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) x a z b)
theorem matrix_linear_mem_lem_1952 [CharZero K] (f : K →+* ℂ) {Λ : AbelianHeightsNs14 g K} {w : IsPolynomialRingsEqPred490 D.n K} (h : ∀ x ∈ U, Λ * coreArithmeticDef_1672 ρ K (fun i => x i) -
    coreArithmeticDef_1672 ρ K (fun i => x i) * Λ = coreArithmeticDef_1672 ρ K (ad D.L K w *ᵥ fun i => x i)) : ∀ x ∈ core_arithmetic_le_lem U,
      Λ.map f * coreArithmeticDef_1672 ρ ℂ x - coreArithmeticDef_1672 ρ ℂ x * Λ.map f = coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ (f ∘ w) *ᵥ x) :=
  submodule_le_lem_38 (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ coreArithmeticDef_1672 ρ ℂ) (coreArithmeticDef_1672 ρ ℂ ∘ₗ matrixLinearDef_516 D.L (f ∘ w))) fun x m => by
    have := congrArg f.mapMatrix (h x m)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, matrix_linear_eq_of_matrix_lem_748, matrix_linear_eq_lem_8840, matrix_linear_mem_lem_2814] at this
    exact this
theorem matrix_linear_eq_zero_lem_1356 (φ : ℂ →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n ℂ) : φ ∘ (A.map (Rat.castHom ℂ) *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
theorem matrix_linear_iff_of_det_lem (h : y ∈ D.X) (t : ∀ b ∈ matrixLinearDef_666 U, ad D.L ℝ y *ᵥ b ∈ matrixLinearDef_666 U) (x : IsPolynomialRingsEqPred490 D.n ℂ) (p : ∀ b ∈ core_arithmetic_le_lem U, ad D.L ℂ b *ᵥ x = 0)
    (q : ∀ z, (∀ b ∈ core_arithmetic_le_lem U, ad D.L ℂ b *ᵥ z = 0) → (ad D.L ℂ x * ad D.L ℂ z).trace = 0) : x = 0 := by
  have k : ∀ z ∈ matrixLinearDef_666 (D.cen U), ad D.L ℝ y *ᵥ z ∈ matrixLinearDef_666 (D.cen U) := fun z m => matrix_linear_iff_lem_1038.2 fun b o => by
    rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1038.1 m b o, matrix_linear_iff_lem_1038.1 m _ (matrix_eq_lem_1910 (L := D.L) b y ▸ neg_mem (t b o)), mulVec_zero, add_zero]
  refine funext fun j => (Module.Basis.ofVectorSpace ℚ ℂ).ext_elem fun o => ?_
  change (Module.Basis.ofVectorSpace ℚ ℂ).coord o _ = (Module.Basis.ofVectorSpace ℚ ℂ).coord o 0
  generalize (Module.Basis.ofVectorSpace ℚ ℂ).coord o = φ
  have m : matrix_linear_prop_of_prime_lem_26 (φ ∘ x) ∈ matrixLinearDef_666 (D.cen U) := submodule_iff_lem_144 (matrix_linear_iff_lem_1120.2 fun b o => by
    rw [← matrix_linear_eq_zero_lem_1356, matrix_sum_eq_lem_132, show Rat.castHom ℂ ∘ b = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 b) from (matrix_eq_lem_1794 b).symm, p _ (submodule_le_lem_112 o)]; exact funext fun _ => map_zero φ)
  refine (Rat.cast_eq_zero (α := ℝ).1 (congrFun (by_contra fun n => (matrix_linear_lt_lem_334 h n).ne ?_ : matrix_linear_prop_of_prime_lem_26 (φ ∘ x) = 0) j)).trans (map_zero φ).symm
  refine (submodule_iff_lem_198 (W := LinearMap.ker (dotProductBilin ℝ ℝ (matrix_linear_prop_of_prime_lem_26 (φ ∘ x)) ∘ₗ (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin))).2 (fun w o => ?_)
    (matrix_linear_mem_lem_246 (y := y) _ ▸ add_mem m (Submodule.smul_mem _ _ (k _ (k _ m))))
  have := congrArg (fun c => (φ c : ℝ)) ((matrix_linear_eq_lem_12614 _ _).trans (q _ fun b u => (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2
    (matrix_linear_eq_zero_lem_1242 (fun x a z b => matrix_linear_iff_lem_1120.1 a z b) _ (submodule_le_lem_112 o) b u))))
  change matrix_linear_prop_of_prime_lem_26 (φ ∘ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 w = 0
  rw [show matrix_linear_mem_lem_2370 D.L ℂ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 w) = fun i => ((matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w) i : ℂ) by ext; simp [matrix_linear_mem_lem_2370, mulVec, dotProduct, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]] at this
  rw [show matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 w = fun i => ((matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w) i : ℝ) by ext; simp [matrix_linear_mem_lem_2370, mulVec, dotProduct, matrix_linear_prop_of_prime_lem_26]]
  rw [dotProduct_comm] at this ⊢
  simp only [dotProduct, ← Rat.smul_def, map_sum, map_smul, map_zero] at this
  simpa [dotProduct, matrix_linear_prop_of_prime_lem_26] using this
theorem matrix_linear_mem_lem_2728 (h : CoreArithmeticNs1252 y U ρ τ i) : ∀ x ∈ core_arithmetic_le_lem U, i.map Rat.cast * coreArithmeticDef_1672 ρ ℂ x = coreArithmeticDef_1672 ρ ℂ x * i.map Rat.cast := fun x m => sub_eq_zero.1
  ((matrix_linear_mem_lem_1952 (Rat.castHom ℂ) (w := 0) (fun x m => by
    rw [sum_eq_zero_lem_176, zero_mulVec, map_zero, matrix_eq_lem_1150]; exact sub_eq_zero.2 (h.im.2.2 x m)) x m).trans (by
      rw [show Rat.castHom ℂ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => map_zero _, sum_eq_zero_lem_176, zero_mulVec, map_zero]))
theorem matrix_linear_mem_lem_52 (h : CoreArithmeticNs1252 y U ρ τ i) {m : ℕ} {σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ} (s : PolynomialRingsNs272 y U σ) {S : Set (IsPolynomialRingsEqPred490 D.n ℂ)} (l : S ⊆ core_arithmetic_le_lem U) {x}
    (a : x ∈ core_arithmetic_le_lem U) (b : coreArithmeticDef_1672 ρ ℂ x ∈ Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' S ∪ {i.map Rat.cast})) : σ x ∈ Algebra.adjoin ℂ (σ '' S) := by
  have u := h.un m σ s 1
  rw [one_smul] at u
  set F := FreeAlgebra.lift ℂ fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)
  set F' := FreeAlgebra.lift ℂ fun x : U => σ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x))
  set j := i.map (Rat.cast : ℚ → ℂ)
  have k : ∀ x ∈ core_arithmetic_le_lem U, ∃ p, F p = coreArithmeticDef_1672 ρ ℂ x ∧ F' p = σ x := fun x a => (submodule_le_lem_38 (W := (LinearMap.range (F.toLinearMap.prod
    F'.toLinearMap)).comap ((coreArithmeticDef_1672 ρ ℂ).prod σ)) (fun x m => ⟨FreeAlgebra.ι ℂ ⟨x, m⟩, Prod.ext ((FreeAlgebra.lift_ι_apply _ _).trans
      ((congrArg _ (matrix_eq_lem_1794 x)).trans (matrix_eq_lem_1150 ρ ℂ x)).symm) (FreeAlgebra.lift_ι_apply _ _)⟩) a).imp fun _ => Prod.ext_iff.1
  have c : ∀ p, Commute (1 + I • j) (F p) := fun p => (Commute.one_left _).add_left (Commute.smul_left (by
    induction p with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← matrix_eq_lem_1150, ← matrix_eq_lem_1794]; exact matrix_linear_mem_lem_2728 h _ (submodule_le_lem_112 x.2)
    | mul a b p q => rw [map_mul]; exact p.mul_right q
    | add a b p q => rw [map_add]; exact p.add_right q) I)
  have combinatoricsGraphDef_306 : j * j = -1 := (map_mul (Rat.castHom ℂ).mapMatrix i i).symm.trans (by rw [h.im.1, map_neg, map_one])
  have z : ∀ b ∈ Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' S ∪ {j}), ∃ p, (1 + I • j) * b = (1 + I • j) * F p ∧ F' p ∈ Algebra.adjoin ℂ (σ '' S) :=
    fun b m => by
      induction m using Algebra.adjoin_induction with
      | mem x m =>
        obtain ⟨x, m, rfl⟩ | rfl := m
        · exact (k x (l m)).imp fun p e => ⟨by rw [e.1], Algebra.subset_adjoin ⟨x, m, by rw [e.2]⟩⟩
        · refine ⟨-I • 1, ?_, by rw [map_smul, map_one]; exact Subalgebra.smul_mem _ (one_mem _) _⟩
          rw [map_smul, map_one, mul_smul_comm, mul_one, add_mul, one_mul, smul_mul_assoc, combinatoricsGraphDef_306, smul_add, smul_smul, neg_mul, I_mul_I]; module
      | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes], by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p + q, by rw [map_add, mul_add, mul_add, a, a'], map_add F' p q ▸ add_mem b b'⟩
      | mul x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p * q, by rw [map_mul, ← mul_assoc, a, (c p).eq, mul_assoc, a', ← mul_assoc, ← (c p).eq, mul_assoc],
          map_mul F' p q ▸ mul_mem b b'⟩
  obtain ⟨p, e, o⟩ := z _ b
  obtain ⟨q, e1, e2⟩ := k x a
  rwa [← e2, sub_eq_zero.1 ((map_sub F' q p).symm.trans (u _ (by rw [map_sub, mul_sub, e1, e, sub_self])))]
theorem coeff_iff_lem_68 (h : y ∈ D.X) {x : IsPolynomialRingsEqPred490 D.n ℂ} : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔
    ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ x = x ∨ ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ x = -x := by
  have c := core_arithmetic_eq_lem_23454 (complex_analytic_mem_lem_156 h)
  rw [core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, matrix_linear_eq_zero_lem_1314, ← IsPolyCoeffNatDegNeZeroPred, or_comm]
  refine ⟨Or.imp (fun e => by conv_lhs => rw [← e, mulVec_mulVec, core_arithmetic_eq_lem_1734 c, e]) (CoreArithmeticNs3786.wt c), Or.imp (fun e => ?_) fun e => ?_⟩
  · rw [coreArithmeticDef_1290, smul_mulVec, add_mulVec, ← mulVec_mulVec, e, e]; module
  · rw [coreArithmeticDef_2384, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
def logHeightFinrankDef_2 {V : CoreArithmeticNs3798 n ℂ} (s : Lie.Sub L V) (σ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ x ∈ V, ∀ z ∈ V, σ (ad L ℂ x *ᵥ z) = σ x * σ z - σ z * σ x) : artin_galois_le_lem_2234 s →ₗ⁅ℂ⁆ Matrix ι ι ℂ :=
  ⟨σ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem matrix_linear_eq_lem_2282 {ω} (o : ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D) (z v : IsPolynomialRingsEqPred490 D.n ℂ) :
    ad D.L ℂ z *ᵥ ω.map (Rat.castHom ℂ) *ᵥ v = ω.map (Rat.castHom ℂ) *ᵥ ad D.L ℂ z *ᵥ v := by
  refine (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)
  refine submodule_le_lem_38 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulRight ℂ _ ∘ₗ matrixDef_478 D.L ℂ) (LinearMap.mulLeft ℂ _ ∘ₗ matrixDef_478 D.L ℂ))
    (fun q _ => ?_) (convex_measure_iff_lem_52.2 fun _ => trivial)
  change ad D.L ℂ _ * _ = _ * ad D.L ℂ _
  rw [← matrix_linear_mem_lem_2814 (Rat.castHom ℂ), ← matrix_sum_eq_lem_132, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [o]
theorem IsMatrixSumEqPred2 (t : LinearRecurrenceNs94) (x : IsPolynomialRingsEqPred490 n ℂ) : t ∘ t.symm ∘ x = x := funext fun _ => t.apply_symm_apply _
theorem convexMeasureDef_696 (hy : y ∈ D.X) (t : LinearRecurrenceNs94) (z : IsPolynomialRingsEqPred490 D.n ℂ) : matrix_linear_le_of_matrix_lem_2 D.L ℂ (t ∘ (I • mvpoly_poly_eq_lem_10 y)) (matrix_linear_le_of_matrix_lem_2 D.L ℂ (t ∘ (I • mvpoly_poly_eq_lem_10 y))
    (matrix_linear_le_of_matrix_lem_2 D.L ℂ (t ∘ (I • mvpoly_poly_eq_lem_10 y)) z)) = matrix_linear_le_of_matrix_lem_2 D.L ℂ (t ∘ (I • mvpoly_poly_eq_lem_10 y)) z := by
  have := congrArg (fun A => t ∘ (A *ᵥ (t.symm ∘ z))) (core_arithmetic_eq_lem_23454 (complex_analytic_mem_lem_156 hy))
  simp only [IsPolyCoeffNatDegNeZeroPred, ← matrix_linear_eq_zero_lem_1314, ← mulVec_mulVec] at this
  change t ∘ matrix_linear_le_of_matrix_lem_2 _ _ _ (matrix_linear_le_of_matrix_lem_2 _ _ _ (matrix_linear_le_of_matrix_lem_2 _ _ _ _)) = t ∘ matrix_linear_le_of_matrix_lem_2 _ _ _ _ at this
  simpa only [matrix_linear_eq_lem_9224, IsMatrixSumEqPred2] using this
theorem matrix_linear_eq_zero_lem_982 {Z E H V W : CoreArithmeticNs3798 D.n ℂ} (convexMeasureDef_372 : MatrixLinearNs2734 D.L V) (s : AbelianHeightsNs16 (𝔤 := G D.L ℂ) Z E H (artin_galois_le_lem_2234 convexMeasureDef_372.1)) (core_arithmetic_le_lem_5014 : core_arithmetic_le_lem U = Z ⊔ (E ⊔ V)) (t : LinearRecurrenceNs94)
    {l : List (CoreArithmeticNs1920 D.n ℂ)} (l1 : ∀ A ∈ l, ∃ Z ∈ core_arithmetic_le_lem U, ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z)
    (sqrtNormIntegralDef : ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) * l.prod⁻¹) *ᵥ w) ∈ W) : ∃ α α' : Module.End ℂ (G D.L ℂ),
    MatrixLinearNs974 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : CoreArithmeticNs3798 D.n ℂ) (artin_galois_le_lem_2234 convexMeasureDef_372.1) α ∧
    MatrixLinearNs974 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : CoreArithmeticNs3798 D.n ℂ) (artin_galois_le_lem_2234 convexMeasureDef_372.1) α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ W, matrix_linear_le_of_matrix_lem_2 D.L ℂ (α (t ∘ (I • mvpoly_poly_eq_lem_10 y))) w ∈ W := by
  have := convexMeasureDef_372.matrix_linear_mem_lem_2370
  let ψ : CoreArithmeticNs1920 D.n ℂ →* Module.End ℂ (G D.L ℂ) := (Matrix.toLinAlgEquiv' (R := ℂ)).toMonoidHom.comp (t : ℂ →+* ℂ).mapMatrix.toMonoidHom
  have k : ∀ x ∈ core_arithmetic_le_lem U, ad D.L ℂ x ^ 3 = 0 →
      MatrixLinearNs974 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : CoreArithmeticNs3798 D.n ℂ) (artin_galois_le_lem_2234 convexMeasureDef_372.1) (ψ (matrixLinearDef_1088 (ad D.L ℂ x))) := fun Z p q => by
    have q' : ad D.L ℂ (t ∘ Z) ^ 3 = 0 := (congrArg (· ^ 3) (matrix_sum_eq_lem_132 (t : ℂ →+* ℂ) Z)).symm.trans
      ((map_pow (t : ℂ →+* ℂ).mapMatrix _ 3).symm.trans (by rw [q, map_zero]))
    have e : ∀ z, ψ (matrixLinearDef_1088 (ad D.L ℂ Z)) z = matrixLinearDef_1088 (ad D.L ℂ (t ∘ Z)) *ᵥ z := fun z => congrArg (· *ᵥ z)
      (show (t : ℂ →+* ℂ).mapMatrix _ = _ by
        rw [matrixLinearDef_1088, matrixLinearDef_1088, map_add, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_pow, matrix_sum_eq_lem_132, map_inv₀, map_ofNat]; rfl)
    refine s.sum_eq_lem_2258 (core_arithmetic_le_lem_5014.le (matrix_linear_mem_lem_378 t p)) (fun z : IsPolynomialRingsEqPred490 D.n ℂ => ?_) (fun z : IsPolynomialRingsEqPred490 D.n ℂ => (e z).trans ?_) fun u v => ?_
    · have := congrArg (· *ᵥ z) q'
      simp only [pow_three, ← mulVec_mulVec, zero_mulVec] at this
      exact this
    · rw [matrixLinearDef_1088, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
    · rw [e, e, e]; exact (core_arithmetic_eq_lem_6198 q').matrix_linear_le_of_matrix_lem_2 u v
  obtain ⟨g', e, o, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := List.prod_induction (fun A => ∃ A', A * A' = 1 ∧ MatrixLinearNs2814 D.L A ∧
    MatrixLinearNs974 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : CoreArithmeticNs3798 D.n ℂ) (artin_galois_le_lem_2234 convexMeasureDef_372.1) (ψ A) ∧
    MatrixLinearNs974 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : CoreArithmeticNs3798 D.n ℂ) (artin_galois_le_lem_2234 convexMeasureDef_372.1) (ψ A'))
    (fun A B ⟨A', e, o, p, q⟩ ⟨B', e', o', p', q'⟩ => ⟨B' * A', by rw [mul_assoc, ← mul_assoc B, e', one_mul, e], o.mul o',
      map_mul ψ A B ▸ p.mul s.matrix_linear_eq_lem_120 p', map_mul ψ B' A' ▸ q'.mul s.matrix_linear_eq_lem_120 q⟩)
    ⟨1, mul_one _, fun x => by simp, map_one ψ ▸ MatrixLinearNs974.mvpoly_poly_eq_lem, map_one ψ ▸ MatrixLinearNs974.mvpoly_poly_eq_lem⟩ fun A u => by
      obtain ⟨Z, p, q, rfl⟩ := l1 A u
      exact ⟨_, core_arithmetic_eq_lem_2490 q, core_arithmetic_eq_lem_6198 q, k Z p q, matrix_linear_eq_lem_11984 (L := D.L) Z ▸ k _ (neg_mem p) (by rw [matrix_linear_eq_lem_11984, neg_pow, q, mul_zero])⟩
  refine ⟨_, _, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, by rw [← map_mul, e, map_one], by rw [← map_mul, mul_eq_one_comm.1 e, map_one], fun z p => ?_⟩
  have := sqrtNormIntegralDef _ ((IsMatrixSumEqPred2 t z).symm ▸ p)
  rw [inv_eq_right_inv e, IsPolyCoeffNatDegNeZeroPred, ← matrix_linear_eq_zero_lem_1314, ← o.matrix_linear_eq_lem_11628 e, ← matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_9224, IsMatrixSumEqPred2] at this
  exact Set.mem_of_eq_of_mem (congrArg (matrix_linear_le_of_matrix_lem_2 D.L ℂ · z) (sum_eq_lem_322 (t : ℂ →+* ℂ) _ _).symm) this
set_option maxHeartbeats 800000 in
theorem core_arithmetic_exists_of_log_surj_lem (fx : FinrankStruct108) (linear_recurrence_eq_lem_96 : ∀ c : ℂ, (∀ σ : LinearRecurrenceNs94, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {𝔢 : MatrixLinearNs1520 D.n} (d : CoreArithmeticNs518 y U 𝔢)
    (m : D.submoduleDef_14 y = submoduleDef_176 y ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) (ke : LinearRecurrenceNs62 D.L (core_arithmetic_le_lem 𝔢)) (det_eq_lem_170 : LinearRecurrenceNs62 D.L (core_arithmetic_le_lem U)) (h : CoreArithmeticNs1252 y U ρ τ i) {H : CoreArithmeticNs3798 D.n ℂ}
    (h1 : Lie.Sub D.L H) (h2 : H ≤ core_arithmetic_le_lem (D.submoduleDef_14 y))
    (rk : ∀ x ∈ 𝔢, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ Submodule.span ℂ {b | ∃ ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D, ∃ a ∈ H, b = ω.map (Rat.castHom ℂ) *ᵥ a})
    (ht : ∀ W ≤ core_arithmetic_le_lem (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)), (∀ a ∈ H, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : LinearRecurrenceNs94, ∃ l : List (CoreArithmeticNs1920 D.n ℂ),
      (∀ A ∈ l, ∃ Z ∈ core_arithmetic_le_lem (D.submoduleDef_14 y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) * l.prod⁻¹) *ᵥ w) ∈ W)
    (ar : ∀ (N : Submodule ℂ (AbelianHeightsNs14 g ℂ)) (B : Subalgebra ℂ (AbelianHeightsNs14 g ℂ)), 1 ∈ N → (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) →
      (∀ t : LinearRecurrenceNs94, ∀ a ∈ N, a.map t ∈ N) → (artinGaloisDef_132 τ).map ofReal ∈ N → (∀ Λ ∈ N, ∀ x ∈ H,
        (∀ z ∈ core_arithmetic_le_lem U, Λ * coreArithmeticDef_1672 ρ ℂ z - coreArithmeticDef_1672 ρ ℂ z * Λ = coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ x *ᵥ z)) → Λ ∈ B) → ∀ x ∈ core_arithmetic_le_lem U, coreArithmeticDef_1672 ρ ℂ x ∈ B) :
    ∀ 𝔰, 𝔰 = core_arithmetic_le_lem (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) ⊓ (H ⊔ core_arithmetic_le_lem (submoduleDef_176 y)) → LinearRecurrenceNs62 D.L 𝔰 ∧ 𝔰 ≤ H ∧
      (∀ a, ConvexMeasureCellNs6 D.L a (core_arithmetic_le_lem (submoduleDef_176 y) ⊔ core_arithmetic_le_lem 𝔢 ⊔ 𝔰) → ConvexMeasureCellNs6 D.L a (core_arithmetic_le_lem U)) ∧ ∀ m (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ), PolynomialRingsNs272 y U σ →
        ∀ x ∈ core_arithmetic_le_lem U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(core_arithmetic_le_lem U ⊓ (𝔰 ⊔ core_arithmetic_le_lem 𝔢))) := by
  have hy := d.2.1.1.1
  have matrix_linear_le_lem_562 : U ≤ D.submoduleDef_14 y := (le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)
  have zc : ∀ x ∈ submoduleDef_176 y, ∀ z ∈ D.submoduleDef_14 y, ad D.L ℚ z *ᵥ x = 0 := fun x u => matrix_linear_iff_lem_1120.1 u.2
  have core_arithmetic_le_lem_5014 : core_arithmetic_le_lem (D.submoduleDef_14 y) = core_arithmetic_le_lem (submoduleDef_176 y) ⊔ (core_arithmetic_le_lem 𝔢 ⊔ core_arithmetic_le_lem U) := by rw [← Ab.witt_subspace_eq_lem_3280, ← Ab.witt_subspace_eq_lem_3280, d.2.2.1, ← m]
  obtain ⟨w, abelianHeightsDef_260, a₀, a1, e0⟩ := Submodule.mem_sup.1 (show y ∈ matrixLinearDef_666 (submoduleDef_176 y ⊔ 𝔢) ⊔ matrixLinearDef_666 U by
    rw [← matrix_linear_eq_lem_5590, sup_assoc, d.2.2.1, ← m]; exact (matrix_linear_eq_lem_13516 hy).2.2)
  rw [← d.2.2.1, Ab.witt_subspace_eq_lem_3280] at ht ⊢
  rintro _ rfl
  have convexMeasureDef_372 := abs_lt_lem_292 det_eq_lem_170
  have := convexMeasureDef_372.matrix_linear_mem_lem_2370
  have s : AbelianHeightsNs16 (𝔤 := G D.L ℂ) (core_arithmetic_le_lem (submoduleDef_176 y)) (core_arithmetic_le_lem 𝔢) H (artin_galois_le_lem_2234 convexMeasureDef_372.1) := ⟨fun a p b q => matrix_linear_eq_zero_lem_1242 zc a p b (core_arithmetic_le_lem_5014.ge q),
    matrix_linear_eq_zero_lem_1242 fun x u z v => matrix_linear_iff_lem_1120.1 (d.2.2.2.1 u) z v, abs_lt_lem_292 ke, h1, h2.trans core_arithmetic_le_lem_5014.le⟩
  have hom := matrix_linear_mem_lem_1420 fun x a => (h.re.2.2.2.1 x a).2
  have inj := Ab.matrix_mem_lem_238 h.re.2.2.1
  have a2 : ∀ (t : LinearRecurrenceNs94) (r : ℂ), t ∘ (r • mvpoly_poly_eq_lem_10 a₀) ∈ core_arithmetic_le_lem U := fun t r => matrix_linear_mem_lem_378 t (Submodule.smul_mem _ r (matrix_linear_iff_lem_426.2 a1))
  have complexAnalyticDef_38 : ∀ (t : LinearRecurrenceNs94) (r : ℂ), t ∘ (r • mvpoly_poly_eq_lem_10 w) ∈ core_arithmetic_le_lem (submoduleDef_176 y) ⊔ core_arithmetic_le_lem 𝔢 ∧ t ∘ (r • mvpoly_poly_eq_lem_10 y) = t ∘ (r • mvpoly_poly_eq_lem_10 w) + t ∘ (r • mvpoly_poly_eq_lem_10 a₀) := fun t r =>
    ⟨Ab.witt_subspace_eq_lem_3280.le (matrix_linear_mem_lem_378 t (Submodule.smul_mem _ r (matrix_linear_iff_lem_426.2 abelianHeightsDef_260))), funext fun j => by simp [← congrFun e0 j, mvpoly_poly_eq_lem_10, mul_add]⟩
  have key : ∀ (t : LinearRecurrenceNs94) (r : ℂ), ∀ x ∈ core_arithmetic_le_lem U, ad D.L ℂ (t ∘ (r • mvpoly_poly_eq_lem_10 y)) *ᵥ x = ad D.L ℂ (t ∘ (r • mvpoly_poly_eq_lem_10 a₀)) *ᵥ x := fun t r x p =>
    (congrArg (ad D.L ℂ · *ᵥ x) (complexAnalyticDef_38 t r).2).trans (s.artinGaloisDef_98.eq (complexAnalyticDef_38 t r).1 p _)
  have sc : ∀ (t : LinearRecurrenceNs94) (r : ℂ), t ∘ (r • mvpoly_poly_eq_lem_10 a₀) = t (r * -I) • t ∘ (I • mvpoly_poly_eq_lem_10 a₀) := fun t r => funext fun j =>
    (congrArg t (show r * _ = r * -I * (I * _) by linear_combination r * mvpoly_poly_eq_lem_10 a₀ j * I_mul_I)).trans (map_mul t _ _)
  let a : LinearRecurrenceNs94 → artin_galois_le_lem_2234 convexMeasureDef_372.1 := fun t => ⟨_, a2 t I⟩
  have absDef_436 : ∀ t : LinearRecurrenceNs94, ∀ x (p : x ∈ core_arithmetic_le_lem U), D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔ ⁅a t, (⟨_, matrix_linear_mem_lem_378 t p⟩ : artin_galois_le_lem_2234 convexMeasureDef_372.1)⁆ = ⟨_, matrix_linear_mem_lem_378 t p⟩ ∨
      ⁅a t, (⟨_, matrix_linear_mem_lem_378 t p⟩ : artin_galois_le_lem_2234 convexMeasureDef_372.1)⁆ = -⟨_, matrix_linear_mem_lem_378 t p⟩ := fun t x p => by
    have e := (matrix_linear_eq_lem_9224 t _ _).trans (key t I _ (matrix_linear_mem_lem_378 t p))
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (coeff_iff_lem_68 hy).trans (or_congr (t.injective.comp_left.eq_iff.symm.trans e.congr_left)
      (t.injective.comp_left.eq_iff.symm.trans (Eq.congr e (funext fun _ => map_neg t _))))
  have sp : ∀ m (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ) (p : PolynomialRingsNs272 y U σ), ConvexMeasureNs1308 (Set.range a) (logHeightFinrankDef_2 convexMeasureDef_372.1 σ fun x u => (p x u).1) :=
    fun m σ p => Set.forall_mem_range.2 fun t x e => by
      obtain ⟨x, u, rfl⟩ : ∃ x', ∃ u : x' ∈ core_arithmetic_le_lem U, x = ⟨_, matrix_linear_mem_lem_378 t u⟩ := ⟨_, matrix_linear_mem_lem_378 t.symm x.2, Subtype.ext (IsMatrixSumEqPred2 t _).symm⟩
      exact (p x u).2 ((absDef_436 t x u).2 e) t
  let c : LinearRecurrenceNs94 → AbelianHeightsNs14 g ℂ := fun t => (artinGaloisDef_132 τ).map ((t : ℂ →+* ℂ).comp ofRealHom) - coreArithmeticDef_1672 ρ ℂ (t ∘ ((2 : ℂ) • mvpoly_poly_eq_lem_10 a₀))
  have c1 : ∀ t : LinearRecurrenceNs94, c t ∈ Algebra.adjoin ℂ {coreArithmeticDef_1672 ρ ℂ (t ∘ (I • mvpoly_poly_eq_lem_10 a₀)), i.map Rat.cast} := fun t => by
    have k : ∀ r : ℂ, coreArithmeticDef_1672 ρ ℂ (t ∘ (r • mvpoly_poly_eq_lem_10 a₀)) ∈ Algebra.adjoin ℂ {coreArithmeticDef_1672 ρ ℂ (t ∘ (I • mvpoly_poly_eq_lem_10 a₀)), i.map Rat.cast} := fun r => by
      rw [sc t r, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _
    refine sub_mem (artin_galois_mem_lem_616 _ ?_ (h.artinGaloisDef_132 a₀ a1 (sub_eq_of_eq_add e0.symm ▸ matrix_linear_iff_lem_238.2 (sup_le
      (fun x u => matrix_linear_iff_lem_1120.2 fun z v => zc x u z (matrix_linear_le_lem_562 v)) d.2.2.2.1) abelianHeightsDef_260))) (k 2)
    rintro _ (rfl | rfl)
    · exact Set.mem_of_eq_of_mem ((matrix_linear_eq_of_matrix_lem_748 _ ρ a₀).trans (by rw [one_smul]; rfl)) (k 1)
    · exact Algebra.subset_adjoin (Or.inr (Matrix.ext fun _ _ => map_ratCast ((t : ℂ →+* ℂ).comp ofRealHom) _))
  have c2 : ∀ t, ∀ x ∈ core_arithmetic_le_lem U, Commute (coreArithmeticDef_1672 ρ ℂ x) (c t) := fun t x p => by
    have := matrix_linear_mem_lem_1952 ((t : ℂ →+* ℂ).comp ofRealHom) (w := (2 : ℝ) • y) (fun x p => (Ab.matrix_linear_eq_lem_10144 h.re (submodule_iff_lem_144 p)).trans (by
      rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, map_smul]; rfl)) x p
    rw [show _ ∘ ((2 : ℝ) • y) = t ∘ ((2 : ℂ) • mvpoly_poly_eq_lem_10 y) from funext fun _ => congrArg t (by simp [mvpoly_poly_eq_lem_10]), key t 2 x p,
      hom _ (a2 t 2) x p] at this
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -this
  have coreArithmeticDef_2748 : ∀ x ∈ core_arithmetic_le_lem U, ∀ p ∈ Algebra.adjoin ℂ (Set.range c), Commute (coreArithmeticDef_1672 ρ ℂ x) p := fun x u p v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t => c2 t x u)
  have artinGaloisDef_92 : ∀ p ∈ Algebra.adjoin ℂ (Set.range c), ∀ q ∈ Algebra.adjoin ℂ (Set.range c), Commute p q := fun p u q v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
        rintro _ (rfl | rfl)
        · exact (coreArithmeticDef_2748 _ (a2 t I) p u).symm
        · exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (Set.forall_mem_range.2 fun t =>
            Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
              rintro _ (rfl | rfl)
              exacts [matrix_linear_mem_lem_2728 h _ (a2 t I), Commute.refl _]))).symm))
  refine And.elim (fun r1 r => ?_) (matrix_linear_prop_of_matrix_lem fx s ((submodule_le_lem_38 rk).trans (Submodule.span_le.2 fun _ ⟨ω, o, b, u, e⟩ =>
    Submodule.subset_span (M := G D.L ℂ) ⟨(ω.map (Rat.castHom ℂ)).mulVecLin, b, u, matrix_linear_eq_lem_2282 o, e⟩)) (μ := fun t : LinearRecurrenceNs94 => t ∘ (I • mvpoly_poly_eq_lem_10 y)) (a := a)
    (R := logHeightFinrankDef_2 convexMeasureDef_372.1 _ hom) (fun x z e => Subtype.ext (inj x.2 z.2 e)) (c := c)
    (fun t => ⟨Set.mem_of_eq_of_mem (sub_eq_of_eq_add (complexAnalyticDef_38 t I).2) (complexAnalyticDef_38 t I).1, convexMeasureDef_696 hy t⟩) (fun t => (ht _ inf_le_left
      (fun a p b q => (s.mvpoly_poly_lin_indep_le_lem a (le_sup_left (a := H) p) b q).1) t).elim fun _ l => matrix_linear_eq_zero_lem_982 convexMeasureDef_372 s core_arithmetic_le_lem_5014 t l.1 l.2)
    (fun t => ⟨c1 t, fun x => (c2 t _ x.2).symm⟩) (fun x => matrix_linear_mem_lem_2728 h _ x.2) (fun x => ar ((core_arithmetic_le_lem U).map (coreArithmeticDef_1672 ρ ℂ) ⊔
      (Algebra.adjoin ℂ (Set.range c)).toSubmodule) _ (Submodule.mem_sup_right (one_mem (Algebra.adjoin ℂ _))) (fun p u₀ q v₀ => ?_)
        (fun t p u₀ => ?_) ?_ (fun Λ u₀ z v e => ?_) _ x.2) (fun m σ p x q => ?_)
    (d.2.2.2.2.imp fun m ⟨σ, p, q⟩ => ⟨_, sp m σ p, fun x z e => Subtype.ext (q x.2 z.2 e)⟩) (fun W l b k x p => ?_)
    ⟨matrixDef_478 D.L ℂ, fun {x y} => matrix_linear_eq_lem_4996 x y⟩ fun x p q => matrix_linear_iff_of_det_lem (U := submoduleDef_176 y ⊔ 𝔢) hy (fun b u => matrix_linear_iff_lem_426.1 (matrix_eq_lem_2468 (L := D.L) y b ▸ Ab.witt_subspace_eq_lem_3280.ge
      (s.witt_subspace_eq_lem_2366.sup₂ s.polynomial_rings_mem_lem_312 _ (core_arithmetic_le_lem_5014.le (matrix_linear_iff_lem_426.2 (matrix_linear_eq_lem_13516 hy).2.2)) _ (Ab.witt_subspace_eq_lem_3280.le (matrix_linear_iff_lem_426.2 u))))) x (fun b u => p b (Ab.witt_subspace_eq_lem_3280.le u))
        fun z u => q z fun b v => u b (Ab.witt_subspace_eq_lem_3280.ge v))
  · exact ⟨matrix_linear_eq_lem_9404 ⟨fun a p b q => (s.mvpoly_poly_lin_indep_le_lem a p.2 b q).1, r1⟩, r.1, r.2.1, fun m σ p x u => Algebra.adjoin_mono
      (by rintro _ ⟨z, v, rfl⟩; exact ⟨z.1, ⟨z.2, v⟩, rfl⟩) (r.2.2 m _ (sp m σ p) ⟨x, u⟩)⟩
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨_, ⟨z, v, rfl⟩, q, v', rfl⟩ := Submodule.mem_sup.1 v₀
    refine Submodule.mem_sup_left ⟨_, convexMeasureDef_372.1 x u z v, (hom x u z v).trans ?_⟩
    linear_combination (norm := noncomm_ring) (coreArithmeticDef_2748 z v p u').eq - (coreArithmeticDef_2748 x u q v').eq - (artinGaloisDef_92 p u' q v').eq
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    refine Set.mem_of_eq_of_mem (map_add (t : ℂ →+* ℂ).mapMatrix _ _) (Submodule.add_mem_sup ⟨_, matrix_linear_mem_lem_378 t u, (matrix_linear_eq_of_matrix_lem_748 (t : ℂ →+* ℂ) ρ x).symm⟩
      (artin_galois_mem_lem_616 (t : ℂ →+* ℂ) (B := Algebra.adjoin ℂ (Set.range c)) (Set.forall_mem_range.2 fun t' => Algebra.subset_adjoin ⟨t'.trans t, ?_⟩) u'))
    exact (congrArg (_ - ·) (matrix_linear_eq_of_matrix_lem_748 (t : ℂ →+* ℂ) ρ _).symm).trans (map_sub (t : ℂ →+* ℂ).mapMatrix _ _).symm
  · exact Set.mem_of_eq_of_mem (add_sub_cancel _ _).symm (Submodule.add_mem_sup ⟨_, a2 1 2, rfl⟩ (Algebra.subset_adjoin ⟨1, rfl⟩))
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨b, o, q, o', rfl⟩ := Submodule.mem_sup.1 ((sup_assoc (core_arithmetic_le_lem (submoduleDef_176 y)) _ _).ge (core_arithmetic_le_lem_5014.le (h2 v)))
    have k : ∀ z ∈ core_arithmetic_le_lem U, ad D.L ℂ (x - q) *ᵥ z = 0 := fun z r => by
      rw [matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero]
      refine inj (convexMeasureDef_372.1 x u z r) (convexMeasureDef_372.1 q o' z r) ((hom x u z r).trans (.trans ?_ ((e z r).trans (congrArg _ (s.artinGaloisDef_98.eq o r q)))))
      linear_combination (norm := noncomm_ring) (coreArithmeticDef_2748 z r p u').eq
    obtain rfl := sub_eq_zero.1 (convexMeasureDef_372.2 _ (sub_mem u o') fun z r => by rw [k z r, mulVec_zero])
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨⟨x, u⟩, s.toh (le_sup_left (a := H) v) u
      (Set.mem_of_eq_of_mem (add_sub_cancel_right b x) o), rfl⟩)) (Algebra.adjoin_mono Set.subset_union_right u')
  · obtain ⟨σ', e⟩ := LinearMap.exists_extend (p := core_arithmetic_le_lem U) σ.toLinearMap
    replace e : ∀ x : artin_galois_le_lem_2234 convexMeasureDef_372.1, σ' x.1 = σ x := LinearMap.congr_fun e
    refine e x ▸ Algebra.adjoin_mono ?_ (matrix_linear_mem_lem_52 h (S := Subtype.val '' (s.complexAnalyticDef_2 : Set (artin_galois_le_lem_2234 convexMeasureDef_372.1))) (fun x u => ⟨fun z v => ?_, fun o t => ?_⟩)
      (fun _ ⟨z, _, r⟩ => r ▸ z.2) x.2 (Set.image_comp _ _ _ ▸ q))
    · rintro _ ⟨_, ⟨z, v, rfl⟩, rfl⟩
      exact ⟨z, v, (e z).symm⟩
    · rw [e ⟨x, u⟩, e ⟨z, v⟩]; exact (e ⁅⟨x, u⟩, ⟨z, v⟩⁆).trans (σ.map_lie _ _)
    · exact (congrArg (· ^ 2) (e ⟨_, matrix_linear_mem_lem_378 t u⟩)).trans (p _ ⟨t, rfl⟩ _ ((absDef_436 t x u).1 o))
  · have polynomial_rings_eq_lem := fun {x} => Submodule.mem_iInf (x := x) fun t : LinearRecurrenceNs94 => polynomialRingsDef_2 (κ := Fin D.n) (t : ℂ →+* ℂ) W
    refine polynomial_rings_eq_lem.1 (core_arithmetic_mem_lem_444 linear_recurrence_eq_lem_96 d.2.1 (fun u p v q => polynomial_rings_eq_lem.2 fun t => matrix_linear_mem_of_submodule_lem_238 (matrix_linear_eq_lem_9224 t u v) (b _ (l (polynomial_rings_eq_lem.1 p t)) _ (polynomial_rings_eq_lem.1 q t)))
      (fun t' u p => polynomial_rings_eq_lem.2 fun t => matrix_linear_mem_of_submodule_lem_238 (z := t'.trans t ∘ u) rfl (polynomial_rings_eq_lem.1 p (t'.trans t))) (fun u p => polynomial_rings_eq_lem.2 fun t => ?_) p) 1
    have r := matrix_linear_mem_lem_378 t (matrix_linear_iff_lem_426.2 (neg_mem (matrix_linear_mem_of_submodule_lem_232 d.2.1.1.2.2 u p.1)))
    refine matrix_linear_mem_of_submodule_lem_238 (.trans ?_ (key t 1 _ r)) (b.symm _ (Set.mem_of_eq_of_mem (sc t 1) (W.smul_mem _ (k t))) _ r)
    rw [one_smul, ← matrix_linear_le_of_matrix_lem_2, ← matrix_linear_eq_lem_9224, ← matrix_eq_lem_2468, mulVec_neg, matrix_linear_eq_lem_10982 hy p.2, neg_neg]; rfl

end PureShimura.BinaryPolynomial.CoreArithmeticNs3620
