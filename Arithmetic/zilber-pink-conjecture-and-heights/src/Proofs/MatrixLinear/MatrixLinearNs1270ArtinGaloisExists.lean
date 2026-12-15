import Proofs.MatrixLinear.MatrixLinearNs1270Matrix2
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearNs2716

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 Topology
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem artin_galois_exists_lem_670 {κ : Type} (t : κ → ℝ) {O : Set (κ → ℝ)} (h : O ∈ 𝓝 t) : ∃ φ : ℝ →ₗ[ℚ] ℚ, (fun k => (φ (t k) : ℝ)) ∈ O := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let F : (Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) → κ → ℝ := fun c k => (B.repr (t k)).sum fun j q => q • c j
  have c : Continuous F := continuous_pi fun k => continuous_finset_sum _ fun j _ => by fun_prop
  have e : F B = t := funext fun k => B.linearCombination_repr (t k)
  obtain ⟨q, a⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (c.continuousAt.preimage_mem_nhds (e ▸ h))
  refine ⟨B.constr ℚ q, ?_⟩
  convert a using 2 with k
  simp [F, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
omit [DecidableEq ι] in
theorem matrix_linear_eventually_of_matrix_lem_2 {H : Matrix ι ι ℝ} (h : H.PosDef) : ∀ᶠ A in 𝓝 H, Aᵀ = A → A.PosDef := by
  have := (isCompact_sphere (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := H)
    (P := fun A x => 0 < x ⬝ᵥ A *ᵥ x) fun x hx => (continuous_const.continuousAt.eventually_lt
      (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousAt
      (by simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))
  refine this.mono fun A a s => PosDef.of_dotProduct_mulVec_pos s fun x n => ?_
  have p := norm_pos_iff.2 n
  have := a (‖x‖⁻¹ • x) (by simp [norm_smul, p.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
theorem IsConvexMeasureExistsPred2 {g : ℕ} {X : AbelianHeightsNs14 g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have matrix_linear_eq_lem_9940 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : ArtinGaloisNs1088 g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at matrix_linear_eq_lem_9940; exact congrFun (congrFun matrix_linear_eq_lem_9940 k) l
  rw [artinGaloisDef_132, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp

def matrixMatrixDef_202 {R a b : Type} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (Q : Matrix a b R)
    (Q' : Matrix b a R) (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) : Matrix a a R →ₐ[R] Matrix b b R :=
  AlgHom.ofLinearMap
    { toFun x := Q' * x * Q
      map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    (by change Q' * (1 : Matrix a a R) * Q = 1; rw [Matrix.mul_one, h2]) fun x y => by
      change Q' * (x * y) * Q = Q' * x * Q * (Q' * y * Q)
      rw [Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
abbrev injDef_100 {a b : Type} (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) : Matrix a b R := A.map Rat.cast
theorem matrix_linear_eq_of_matrix_lem_1010 {a b c : Type} [Fintype b] (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) (B : Matrix b c ℚ) :
    injDef_100 R (A * B) = injDef_100 R A * injDef_100 R B := Matrix.map_mul (f := Rat.castHom R)
theorem matrix_eq_lem_186 {a : Type} [DecidableEq a] (R : Type) [Field R] [CharZero R] : injDef_100 R (1 : Matrix a a ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_eq_lem_2518 {a b : Type} (A : Matrix a b ℚ) : injDef_100 ℚ A = A := rfl
structure MatrixLinearNs2122 (S : Matrix ι ι ℚ) (G : ℕ) where
  Ψ : ∀ (R : Type) [Field R] [CharZero R], Matrix ι ι R →ₐ[R] AbelianHeightsNs14 G R
  map : ∀ (R : Type) [Field R] [CharZero R] x, injDef_100 R (Ψ ℚ x) = Ψ R (injDef_100 R x)
  inj : ∀ (R : Type) [Field R] [CharZero R], Function.Injective (Ψ R)
  sp : ∀ x, xᵀ * S + S * x = 0 → PolynomialRingsNs660 (Ψ ℚ x)
  pos : ∀ x, (-(injDef_100 ℝ S * x)).PosDef → (-(J (Fin G) ℝ * Ψ ℝ x)).PosDef
theorem matrix_linear_prop_of_matrix_lem_74 {K : Type} [Field K] [CharZero K] {P : Matrix ι ι K → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (h : ∀ (c : K) x, P (c • injDef_100 K x)) (x : Matrix ι ι K) : P x :=
  Matrix.induction_on' x (by simpa using h 0 0) add fun i j c => by
    convert h c (single i j 1); ext a b; simp [single_apply, apply_ite (Rat.cast : ℚ → K)]
theorem MatrixLinearNs2716.convex_measure_mem_lem_12 {a b K : Type} [Field K] [CharZero K] {x : Matrix a b ℚ} (h : MatrixLinearNs2716 x) (Γ : Subring K) (i : a) (j : b) :
    injDef_100 K x i j ∈ Γ := by
  obtain ⟨n, e⟩ := h i j
  change ((x i j : ℚ) : K) ∈ Γ
  rw [← e, eq_intCast, Rat.cast_intCast]; exact intCast_mem Γ n
theorem IsCoreArithmeticEqPred10 (S S' : Matrix ι ι ℚ) (z : MatrixLinearNs2716 S) (h : Sᵀ = -S) (hi : S' * S = 1) : ∃ E : MatrixLinearNs2122 S (4 * Fintype.card ι),
    ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K), ∀ x ∈ Γ.matrix, injDef_100 K S * x * injDef_100 K S' ∈ Γ.matrix → E.Ψ K x ∈ Γ.matrix := by
  obtain ⟨G, Q, Q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -, -, -, -, -, -, T, T', u, v, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩, polynomial_rings_eq_lem_2634⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_66 S S' z h hi
  obtain rfl : G = 4 * Fintype.card ι := by
    have t1 := trace_mul_comm Q Q'
    rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, trace_one, trace_one, Nat.cast_inj] at t1
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1
    omega
  have r1 : ∀ (R : Type) [Field R] [CharZero R], injDef_100 R Q * injDef_100 R Q' = 1 := fun R _ _ => by rw [← matrix_linear_eq_of_matrix_lem_1010, witt_subspace_eq_lem_336, matrix_eq_lem_186]
  let e := Equiv.refl (ι × MonoAbsStruct)
  have j : ∀ (R : Type) [Field R] [CharZero R] x, J _ R * (injDef_100 R Q' * matrixDef_2 e R x * injDef_100 R Q) =
      (injDef_100 R Q)ᵀ * matrixDef_2 e R (injDef_100 R S * x) * injDef_100 R Q := fun R _ _ x => by
    rw [← Matrix.map_J _ (Rat.castHom R), ← matrix_linear_ne_zero_lem_334, map_mul, ← matrix_lt_lem_38 e _ Rat.cast_zero]
    change injDef_100 R (Qᵀ * matrixDef_2 e ℚ S * Q) * _ = _
    rw [matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, Matrix.mul_assoc _ (injDef_100 R Q), ← Matrix.mul_assoc (injDef_100 R Q), ← Matrix.mul_assoc (injDef_100 R Q), r1,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]; rfl
  refine ⟨⟨fun R _ _ => (matrixMatrixDef_202 (injDef_100 R Q) (injDef_100 R Q') (r1 R) (by rw [← matrix_linear_eq_of_matrix_lem_1010, core_arithmetic_exists_lem_182, matrix_eq_lem_186])).comp (matrixDef_2 e R), fun R _ _ x => ?_,
    fun R _ _ x y a => matrix_det_inj_eq_lem_4 e (fun _ => .inl 0) ?_, fun x a => ?_, fun x a => ?_⟩, fun K _ _ Γ x a b => ?_⟩
  · change injDef_100 R (Q' * matrixDef_2 e ℚ x * Q) = injDef_100 R Q' * matrixDef_2 e R (injDef_100 R x) * injDef_100 R Q
    rw [matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, ← matrix_lt_lem_38 e _ Rat.cast_zero]
  · have := congrArg (injDef_100 R Q * · * injDef_100 R Q') (show injDef_100 R Q' * matrixDef_2 e R x * injDef_100 R Q = injDef_100 R Q' * matrixDef_2 e R y * injDef_100 R Q from a)
    simpa only [← Matrix.mul_assoc, r1, Matrix.one_mul, Matrix.mul_assoc _ (injDef_100 R Q), Matrix.mul_one] using this
  · change (injDef_100 ℚ Q' * matrixDef_2 e ℚ x * injDef_100 ℚ Q)ᵀ * _ + _ * (injDef_100 ℚ Q' * matrixDef_2 e ℚ x * injDef_100 ℚ Q) = 0
    have : (S * x)ᵀ = S * x := by rw [transpose_mul, h, mul_neg, neg_eq_of_add_eq_zero_right a]
    rw [add_eq_zero_iff_neg_eq, ← mul_neg, ← J_transpose, ← transpose_mul, j, transpose_mul, transpose_mul, matrix_card_eq_lem_4, matrix_eq_lem_2518 S, this,
      transpose_transpose, Matrix.mul_assoc]
  · change (-(_ * (injDef_100 ℝ Q' * matrixDef_2 e ℝ x * injDef_100 ℝ Q))).PosDef
    rw [j, ← Matrix.neg_mul, ← Matrix.mul_neg, ← map_neg]
    exact (matrix_eq_lem_86 e a).conjTranspose_mul_mul_same (Function.LeftInverse.injective (g := (injDef_100 ℝ Q').mulVec) fun v =>
      (mulVec_mulVec v _ (injDef_100 ℝ Q)).trans (by rw [← matrix_linear_eq_of_matrix_lem_1010, core_arithmetic_exists_lem_182, matrix_eq_lem_186, one_mulVec]))
  · have : injDef_100 K Q' * matrixDef_2 e K x * injDef_100 K Q = injDef_100 K T' * ((injDef_100 K S * x * injDef_100 K S') ⊗ₖ injDef_100 K u + x ⊗ₖ injDef_100 K v) * injDef_100 K T := by
      clear a b
      induction x using matrix_linear_prop_of_matrix_lem_74 with
      | add x y p q =>
        rw [map_add, Matrix.mul_add, Matrix.add_mul, p, q, ← Matrix.add_mul, ← Matrix.mul_add, mul_add, add_mul, add_kronecker,
          add_kronecker, add_add_add_comm]
      | h c x =>
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, ← smul_add]
        rw [← matrix_lt_lem_38 e _ Rat.cast_zero, ← matrix_linear_eq_of_matrix_lem_1010, ← matrix_linear_eq_of_matrix_lem_1010, show Q' * matrixDef_2 e ℚ x * Q = _ from polynomial_rings_eq_lem_2634 x, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, ← matrix_linear_eq_of_matrix_lem_1010 K S,
          ← matrix_linear_eq_of_matrix_lem_1010 K (S * x)]
        congr 3; ext; simp
    change injDef_100 K Q' * matrixDef_2 e K x * injDef_100 K Q ∈ _
    rw [this]
    exact fun i j => Γ.sum_mem fun k _ => Γ.mul_mem (Γ.sum_mem fun l _ => Γ.mul_mem (matrix_linear_ne_zero_lem_38.convex_measure_mem_lem_12 Γ _ _) (Γ.add_mem
      (Γ.mul_mem (b _ _) (matrix_linear_mem_lem_616.convex_measure_mem_lem_12 Γ _ _)) (Γ.mul_mem (a _ _) (polynomialRingsDef_754.convex_measure_mem_lem_12 Γ _ _)))) (matrix_linear_mem_lem_1776.convex_measure_mem_lem_12 Γ _ _)

end PureShimura.MatrixLinearNs1270
