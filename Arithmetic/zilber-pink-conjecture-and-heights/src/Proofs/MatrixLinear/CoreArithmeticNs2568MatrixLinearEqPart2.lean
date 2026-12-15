import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open E (AlgClosureLoc10)

section h_step_hyp_24398
variable {n n₁ : ℕ}

theorem matrix_linear_eq_lem_1186 (L : MatrixMatrixSumStruct n) (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem matrix_linear_iff_lem_644 (L : MatrixMatrixSumStruct n) {R : Type} [Field R] {T : CoreArithmeticNs1920 n R} :
    T ∈ cen L R ↔ ∀ i, T * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * T := by
  constructor
  · intro h i
    have h' : ∀ x, T * ad L R x = ad L R x * T := h
    have := h' (Pi.single i 1)
    rwa [matrix_linear_eq_lem_1186] at this
  · intro h
    show ∀ x, T * ad L R x = ad L R x * T
    intro x
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem matrix_linear_eq_lem_12590 (L : MatrixMatrixSumStruct n) {R : Type} [Field R] {T : CoreArithmeticNs1920 n R} (hT : T ∈ cen L R) (x : IsPolynomialRingsEqPred490 n R) :
    ad L R (T *ᵥ x) = T * ad L R x := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  calc ad L R (T *ᵥ x) *ᵥ y = -(ad L R y *ᵥ (T *ᵥ x)) := PureShimura.L.matrix_eq_lem_1910 _ _
    _ = -((ad L R y * T) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = -((T * ad L R y) *ᵥ x) := by rw [hT' y]
    _ = -(T *ᵥ (ad L R y *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = -(T *ᵥ (-(ad L R x *ᵥ y))) := by rw [PureShimura.L.matrix_eq_lem_1910 y x]
    _ = (T * ad L R x) *ᵥ y := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem matrix_linear_eq_lem_8220 {L : MatrixMatrixSumStruct n} {J₀ : IsPolynomialRingsEqPred490 n ℝ} (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) {R : Type} [Field R] [CharZero R]
    {T S : CoreArithmeticNs1920 n R} (hT : T ∈ cen L R) (hS : S ∈ cen L R) : T * S = S * T := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  have hS' : ∀ y, S * ad L R y = ad L R y * S := hS
  have hT'' : ∀ y M, T * (ad L R y * M) = ad L R y * (T * M) := fun y M => by rw [← mul_assoc, hT', mul_assoc]
  have hS'' : ∀ y M, S * (ad L R y * M) = ad L R y * (S * M) := fun y M => by rw [← mul_assoc, hS', mul_assoc]
  have hD : T * S - S * T ∈ cen L R := by
    show ∀ y, (T * S - S * T) * ad L R y = ad L R y * (T * S - S * T)
    intro y
    simp only [sub_mul, mul_sub, mul_assoc, hS', hT', hT'', hS'']
  have h0 : ∀ x, (T * S - S * T) *ᵥ x = 0 := fun x => PureShimura.L.matrix_linear_eq_zero_lem_210 h (by
    rw [matrix_linear_eq_lem_12590 L hD, sub_mul, mul_assoc, hS' x, ← mul_assoc, ← matrix_linear_eq_lem_12590 L hT, mul_assoc, ← matrix_linear_eq_lem_12590 L hT, hS',
      sub_self])
  exact sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, h0 x, map_zero, LinearMap.zero_apply]))

theorem matrix_linear_eq_of_matrix_lem_378 {a b c : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := (σ : ℂ →+* ℂ))

theorem matrix_eq_lem_2596 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A := by
  ext i j; simp

theorem matrix_linear_eq_of_matrix_lem_1308 {a b : Type} (σ : ℂ ≃+* ℂ) (z : ℂ) (A : Matrix a b ℂ) : (z • A).map σ = σ z • A.map σ := by
  ext i j; simp

theorem matrix_linear_eq_lem_9942 (L : MatrixMatrixSumStruct n) (σ : ℂ ≃+* ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) :
    (ad L ℂ x).map σ = ad L ℂ (fun i => σ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem matrix_linear_mem_of_matrix_lem_4 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℤ) : (matrixMatrixDef_208 ℂ A).map σ = matrixMatrixDef_208 ℂ A := by
  ext i j; simp [matrixMatrixDef_208]

theorem matrix_linear_mem_lem_1396 (L : MatrixMatrixSumStruct n) (σ : ℂ ≃+* ℂ) {T : CoreArithmeticNs1920 n ℂ} (hT : T ∈ cen L ℂ) : T.map σ ∈ cen L ℂ := by
  have hT' : ∀ y, T * ad L ℂ y = ad L ℂ y * T := hT
  show ∀ x, T.map σ * ad L ℂ x = ad L ℂ x * T.map σ
  intro x
  have e : ad L ℂ x = (ad L ℂ (fun i => σ.symm (x i))).map σ := by rw [matrix_linear_eq_lem_9942]; simp
  rw [e, ← matrix_linear_eq_of_matrix_lem_378, ← matrix_linear_eq_of_matrix_lem_378, hT']

structure MatrixLinearNs2416 (L : MatrixMatrixSumStruct n) (L₁ : MatrixMatrixSumStruct n₁) (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ)
    (ε : CoreArithmeticNs1920 n ℂ) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ cen L₁ ℂ
  e : ∀ ω ∈ cen L₁ ℂ, ∃ z : ℂ, ω * J = z • J
  f : ∀ x, ad L₁ ℂ (J *ᵥ x) = J * ad L ℂ x * J'
  g : ε ∈ cen L ℂ

variable {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ} {ε : CoreArithmeticNs1920 n ℂ}

theorem MatrixLinearNs2416.absDef_436 (h : MatrixLinearNs2416 L L₁ J J' ε) (σ : ℂ ≃+* ℂ) : MatrixLinearNs2416 L L₁ (J.map σ) (J'.map σ) (ε.map σ) where
  a := by rw [← matrix_linear_eq_of_matrix_lem_378, h.a]
  b := by rw [← matrix_linear_eq_of_matrix_lem_378, h.b]
  c := by rw [← matrix_linear_eq_of_matrix_lem_378, h.c]
  d := by rw [← matrix_linear_eq_of_matrix_lem_378]; exact matrix_linear_mem_lem_1396 L₁ σ h.d
  e ω hω := by
    obtain ⟨z, hz⟩ := h.e (ω.map σ.symm) (matrix_linear_mem_lem_1396 L₁ σ.symm hω)
    refine ⟨σ z, ?_⟩
    have h1 := congrArg (fun M => M.map σ) hz
    simp only [matrix_linear_eq_of_matrix_lem_378, matrix_eq_lem_2596, matrix_linear_eq_of_matrix_lem_1308] at h1
    exact h1
  f x := by
    have h1 := congrArg (fun M => M.map σ) (h.f (fun i => σ.symm (x i)))
    simp only [matrix_linear_eq_of_matrix_lem_378, matrix_linear_eq_lem_9942] at h1
    have e1 : (fun i => σ ((J *ᵥ fun i => σ.symm (x i)) i)) = J.map σ *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum]
    have e2 : (fun i => σ (σ.symm (x i))) = x := by ext i; simp
    rw [e1, e2] at h1
    exact h1
  g := matrix_linear_mem_lem_1396 L σ h.g

theorem MatrixLinearNs2416.matrix_eq_lem_168 (h : MatrixLinearNs2416 L L₁ J J' ε) : J' * (J * J') = J' := by rw [← Matrix.mul_assoc, h.a, h.c]

theorem MatrixLinearNs2416.matrix_eq_lem_1400 (h : MatrixLinearNs2416 L L₁ J J' ε) : J * J' * J = J := by rw [Matrix.mul_assoc, h.a, h.b]

theorem MatrixLinearNs2416.complexAnalyticDef_42 (h : MatrixLinearNs2416 L L₁ J J' ε) : ε * ε = ε := by
  calc ε * ε = (J' * J) * ε := by rw [h.a]
    _ = J' * (J * ε) := Matrix.mul_assoc _ _ _
    _ = ε := by rw [h.b, h.a]

theorem MatrixLinearNs2416.e' (h : MatrixLinearNs2416 L L₁ J J' ε) {y₁ : IsPolynomialRingsEqPred490 n₁ ℝ} (hL₁ : y₁ ∈ matrix_linear_nonempty_lem_12 L₁) {ω : CoreArithmeticNs1920 n₁ ℂ} (hω : ω ∈ cen L₁ ℂ) {z : ℂ}
    (hz : ω * J = z • J) : J' * ω = z • J' := by
  calc J' * ω = (J' * (J * J')) * ω := by rw [h.matrix_eq_lem_168]
    _ = J' * (ω * (J * J')) := by rw [Matrix.mul_assoc, matrix_linear_eq_lem_8220 hL₁ h.d hω]
    _ = J' * ((ω * J) * J') := by rw [Matrix.mul_assoc ω]
    _ = z • (J' * (J * J')) := by rw [hz, Matrix.smul_mul, Matrix.mul_smul]
    _ = z • J' := by rw [h.matrix_eq_lem_168]
end h_step_hyp_24398

section h_step_hyp_4442
variable {n n₁ : ℕ}

theorem matrix_linear_eq_lem_13426 (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (κ : K →+* ℂ) (x : IsPolynomialRingsEqPred490 n K) :
    (ad L K x).map κ = ad L ℂ (fun i => κ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem matrix_linear_mem_lem_456 (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (κ : K →+* ℂ) {T : CoreArithmeticNs1920 n K} (hT : T ∈ cen L K) :
    T.map κ ∈ cen L ℂ := by
  rw [matrix_linear_iff_lem_644] at hT ⊢
  intro i
  have h1 := congrArg (fun M => M.map κ) (hT i)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1

theorem matrix_linear_eq_lem_1054 (L : MatrixMatrixSumStruct n) {T : CoreArithmeticNs1920 n ℂ} (hT : T ∈ cen L ℂ) {M : CoreArithmeticNs1920 n ℂ}
    (hM : ∀ ω : CoreArithmeticNs1920 n ℚ, ω ∈ cen L ℚ → M * ω.map (Rat.cast : ℚ → ℂ) = ω.map (Rat.cast : ℚ → ℂ) * M) : M * T = T * M := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℂ → CoreArithmeticNs1920 n ℚ := fun b => T.map (fun z => B.repr z b)
  have key : ∀ b (z : ℂ) (m : ℤ), B.repr (z * (m : ℂ)) b = B.repr z b * m := fun b z m => by
    have : z * (m : ℂ) = ((m : ℚ)) • z := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul]; simp [mul_comm]
  have artin_galois_eq_lem_4406 : ∀ b (z : ℂ) (m : ℤ), B.repr ((m : ℂ) * z) b = m * B.repr z b := fun b z m => by
    rw [mul_comm, key, mul_comm]
  have hf : ∀ b, f b ∈ cen L ℚ := fun b => by
    rw [matrix_linear_iff_lem_644] at hT ⊢
    intro i
    ext p q
    have h1 := congrArg (fun M : CoreArithmeticNs1920 n ℂ => B.repr (M p q) b) (hT i)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, key, artin_galois_eq_lem_4406] at h1
    simpa [f, Matrix.mul_apply] using h1
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ) := Finset.univ.biUnion fun p : Fin n × Fin n => (B.repr (T p.1 p.2)).support
  have hT' : T = ∑ b ∈ S, (B b : ℂ) • (f b).map (Rat.cast : ℚ → ℂ) := by
    ext p q
    have hsub : (B.repr (T p q)).support ⊆ S := fun b hb => Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _, hb⟩
    have h1 := B.linearCombination_repr (T p q)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun i a => a • B i) (fun _ _ => zero_smul _ _)] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, f]
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  rw [hT', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM _ (hf b)]

theorem matrix_linear_mem_lem_430 {D : PolynomialRingsNs280} {O : CoreArithmeticNs1920 D.n ℤ} (h : E.IsMvpolyPolyExistsPred54 D ⊤ O) (R : Type) [Field R] : matrixMatrixDef_208 R O ∈ cen D.L R := by
  have IsConvexMeasureExistsPred82 : ∀ i, O * D.L.c i = D.L.c i * O := fun i => by
    ext p j
    have e0 : (D.L.c i).map (Int.cast : ℤ → ℤ) = D.L.c i := by ext; simp
    have h1 := (h (Pi.single i 1) Submodule.mem_top).2 (Pi.single j 1) Submodule.mem_top
    rw [matrix_linear_eq_lem_1186, e0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    have h2 := congrFun h1 p
    simpa [Matrix.col_apply, Matrix.transpose_apply] using h2
  rw [matrix_linear_iff_lem_644]
  intro i
  have e : (O * D.L.c i).map (Int.castRingHom R) = (D.L.c i * O).map (Int.castRingHom R) := by rw [IsConvexMeasureExistsPred82 i]
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

theorem matrix_linear_eq_of_matrix_lem_396 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    matrixMatrixDef_208 R (A * B) = matrixMatrixDef_208 R A * matrixMatrixDef_208 R B := Matrix.map_mul (f := Int.castRingHom R)

theorem matrix_linear_eq_of_matrix_lem_1028 (P O K' : CoreArithmeticNs1920 n₁ ℂ) (ι' h_matrix_hyp_24 : Matrix (Fin n₁) (Fin n) ℂ) (k : CoreArithmeticNs1920 n ℂ) (X : Matrix (Fin n) (Fin n₁) ℂ)
    (z : ℂ) (h_eq_hyp_4406 : P * O = O * P) (h_step_hyp_63158 : P * ι' = h_matrix_hyp_24) (hz : O * h_matrix_hyp_24 = z • h_matrix_hyp_24) (hK : K' * h_matrix_hyp_24 = h_matrix_hyp_24 * k) :
    P * (O * ι' * k * X) = K' * (P * (O * ι' * X)) := by
  calc P * (O * ι' * k * X) = (P * O) * ι' * k * X := by simp only [Matrix.mul_assoc]
    _ = O * (P * ι') * k * X := by rw [h_eq_hyp_4406]; simp only [Matrix.mul_assoc]
    _ = (O * h_matrix_hyp_24) * k * X := by rw [h_step_hyp_63158]
    _ = z • (h_matrix_hyp_24 * k * X) := by rw [hz]; simp only [Matrix.smul_mul]
    _ = z • (K' * h_matrix_hyp_24 * X) := by rw [hK]
    _ = K' * ((O * h_matrix_hyp_24) * X) := by rw [hz]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = K' * (O * (P * ι') * X) := by rw [h_step_hyp_63158]
    _ = K' * (P * (O * ι' * X)) := by
        rw [show P * (O * ι' * X) = O * (P * ι') * X by
          rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P O, h_eq_hyp_4406]; simp only [Matrix.mul_assoc]]
end h_step_hyp_4442

section h_step_hyp_25674
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)

theorem matrix_linear_eq_lem_7146 (hε : ε ∈ cen D.L ℂ) : MatrixLinearNs2416 D.L D₁.L b.J b.J' ε :=
  ⟨b.combinatoricsGraphDef_306.1, b.combinatoricsGraphDef_306.2.1, b.combinatoricsGraphDef_306.2.2.1, b.combinatoricsGraphDef_306.2.2.2.2.1, b.combinatoricsGraphDef_306.2.2.2.2.2.1, b.combinatoricsGraphDef_306.2.2.2.2.2.2, hε⟩

theorem matrix_linear_eq_lem_626 (σ : ℂ ≃+* ℂ) : b.J.map σ * b.J'.map σ * matrixMatrixDef_208 ℂ b.ι = b.J.map σ := by
  have h1 := congrArg (fun M => M.map σ) b.combinatoricsGraphDef_306.2.2.2.1
  simp only [matrix_linear_eq_of_matrix_lem_378, matrix_linear_mem_of_matrix_lem_4] at h1
  exact h1

theorem matrix_linear_eq_lem_10650 (hε : ε ∈ cen D.L ℂ) (σ : ℂ ≃+* ℂ) : b.J'.map σ * matrixMatrixDef_208 ℂ b.ι = ε.map σ := by
  have h := (matrix_linear_eq_lem_7146 b hε).absDef_436 σ
  calc b.J'.map σ * matrixMatrixDef_208 ℂ b.ι = (b.J'.map σ * (b.J.map σ * b.J'.map σ)) * matrixMatrixDef_208 ℂ b.ι := by rw [h.matrix_eq_lem_168]
    _ = b.J'.map σ * (b.J.map σ * b.J'.map σ * matrixMatrixDef_208 ℂ b.ι) := by simp only [Matrix.mul_assoc]
    _ = ε.map σ := by rw [matrix_linear_eq_lem_626, h.a]

theorem sum_eq_lem_1890 : ∑ i, matrixMatrixDef_208 ℂ (b.O i) * matrixMatrixDef_208 ℂ b.ι * matrixMatrixDef_208 ℂ (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, matrixMatrixDef_208] at h2 ⊢
  push_cast at h2
  exact h2

theorem sum_eq_lem_1856 (K : Type) [Field K] : ∑ i, matrixMatrixDef_208 K (b.O i * b.ι) * matrixMatrixDef_208 K (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → K)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, matrixMatrixDef_208] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

theorem matrix_linear_exists_lem_884 (ρ : ℂ ≃+* ℂ) : ∃ τ₀ ∈ b.s, CoreArithmeticNs3388 F ρ τ₀ ∧ (∀ t ∈ b.s, CoreArithmeticNs3388 F ρ t → t = τ₀) ∧ b.J.map ρ = b.J.map τ₀ ∧
    b.J'.map ρ = b.J'.map τ₀ ∧ ∀ τ ∈ b.s, τ ≠ τ₀ → b.J'.map ρ * b.J.map τ = 0 := by
  obtain ⟨τ₀, ⟨h0s, h_eq_hyp_4474⟩, hu⟩ := (b.rat.2.2.2.2.1 ρ).2
  refine ⟨τ₀, h0s, h_eq_hyp_4474, fun t ht ha => hu t ⟨ht, ha⟩, ?_, ?_, ?_⟩
  · ext i j; exact h_eq_hyp_4474 _ (b.rat.1 i j)
  · ext i j; exact h_eq_hyp_4474 _ (b.rat.2.1 i j)
  · intro τ hτ coeff_ne_zero_of_val_lem
    have hna : ¬ CoreArithmeticNs3388 F (τ.trans ρ.symm) (.refl ℂ) := fun h_le_hyp_8424 => coeff_ne_zero_of_val_lem (hu τ ⟨hτ, fun z hz => by
      have := h_le_hyp_8424 z hz
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      rw [show ρ z = ρ (ρ.symm (τ z)) by rw [this], RingEquiv.apply_symm_apply]⟩)
    have h1 := congrArg (fun M => M.map ρ) ((b.rat.2.2.2.2.1 (τ.trans ρ.symm)).1 hna)
    simp only [matrix_linear_eq_of_matrix_lem_378] at h1
    have e : (b.J.map (τ.trans ρ.symm)).map ρ = b.J.map τ := by ext; simp
    rw [e] at h1
    simpa using h1

theorem matrix_linear_eq_zero_lem_1340 {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) : ∀ τ ∈ b.s, τ ≠ σ → b.J'.map σ * b.J.map τ = 0 := by
  obtain ⟨τ₀, _, -, hu, -, -, ho⟩ := matrix_linear_exists_lem_884 b σ
  have e := hu σ hσ (fun _ _ => rfl)
  subst e
  exact ho
end h_step_hyp_25674

section sumDef_610
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)

def sumDef_610 (kf : (ℂ ≃+* ℂ) → CoreArithmeticNs1920 D.n ℂ) : CoreArithmeticNs1920 D₁.n ℂ := ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ

include b in
theorem matrix_mem_lem_246 : IsMatrixMemPred6 F ε := fun i j => by
  rw [← b.combinatoricsGraphDef_306.1, Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _ (b.rat.2.1 i r) (b.rat.1 r j)

variable (hε : ε ∈ cen D.L ℂ)
include hε

theorem sum_mem_lem_2056 (k : CoreArithmeticNs1920 D.n ℂ) (hk : ∀ T ∈ cen D.L ℂ, k * T = T * k) : b.ext ℂ k = sumDef_610 b fun _ => k := by
  have hs : ∑ σ ∈ b.s, (b.J * b.J').map σ = 1 := b.rat.2.2.2.2.2
  have convex_measure_exists_lem_240 : ∀ σ ∈ b.s, (b.J * b.J').map σ * b.ext ℂ k = b.J.map σ * k * b.J'.map σ := by
    intro σ _
    have h := (matrix_linear_eq_lem_7146 b hε).absDef_436 σ
    have hP : (b.J * b.J').map σ = b.J.map σ * b.J'.map σ := matrix_linear_eq_of_matrix_lem_378 _ _ _
    have hK : b.J.map σ * k * b.J'.map σ * b.J.map σ = b.J.map σ * k := by
      rw [Matrix.mul_assoc (b.J.map σ * k), h.a, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    have h_step_hyp_63158 := matrix_linear_eq_lem_626 b σ
    rw [hP]
    unfold MatrixLinearNs2072.ext
    rw [Matrix.mul_sum]
    have term : ∀ i, b.J.map σ * b.J'.map σ * (matrixMatrixDef_208 ℂ (b.O i * b.ι) * k * matrixMatrixDef_208 ℂ (b.X i)) =
        b.J.map σ * k * b.J'.map σ * (b.J.map σ * b.J'.map σ * (matrixMatrixDef_208 ℂ (b.O i) * matrixMatrixDef_208 ℂ b.ι * matrixMatrixDef_208 ℂ (b.X i))) := fun i => by
      obtain ⟨z, hz⟩ := h.e _ (matrix_linear_mem_lem_430 (b.one.2 i) ℂ)
      rw [matrix_linear_eq_of_matrix_lem_396]
      exact matrix_linear_eq_of_matrix_lem_1028 _ _ _ _ _ k _ z (matrix_linear_eq_lem_8220 D₁.mem h.d (matrix_linear_mem_lem_430 (b.one.2 i) ℂ)) h_step_hyp_63158 hz hK
    rw [Finset.sum_congr rfl fun i _ => term i, ← Matrix.mul_sum, ← Matrix.mul_sum, sum_eq_lem_1890, Matrix.mul_one,
      ← Matrix.mul_assoc, hK]
  calc b.ext ℂ k = (∑ σ ∈ b.s, (b.J * b.J').map σ) * b.ext ℂ k := by rw [hs, Matrix.one_mul]
    _ = sumDef_610 b (fun _ => k) := by rw [Matrix.sum_mul]; exact Finset.sum_congr rfl convex_measure_exists_lem_240

variable (kf : (ℂ ≃+* ℂ) → CoreArithmeticNs1920 D.n ℂ)

theorem matrix_exists_lem_80 {τ : ℂ ≃+* ℂ} (hτ : τ ∈ b.s) : sumDef_610 b kf * b.J.map τ = b.J.map τ * kf τ * ε.map τ := by
  unfold sumDef_610
  rw [Matrix.sum_mul, Finset.sum_eq_single τ]
  · rw [Matrix.mul_assoc (b.J.map τ * kf τ), ((matrix_linear_eq_lem_7146 b hε).absDef_436 τ).a]
  · intro σ hσ coeff_ne_zero_of_val_lem
    rw [Matrix.mul_assoc (b.J.map σ * kf σ), matrix_linear_eq_zero_lem_1340 b hσ τ hτ (Ne.symm coeff_ne_zero_of_val_lem), Matrix.mul_zero]
  · intro h; exact absurd hτ h

theorem matrix_linear_exists_lem_998 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) (ρ : ℂ ≃+* ℂ) :
    ∃ τ₀ ∈ b.s, CoreArithmeticNs3388 F ρ τ₀ ∧ b.J'.map ρ * sumDef_610 b kf = kf τ₀ * b.J'.map ρ := by
  obtain ⟨τ₀, h0, ha, -, matrix_eq_zero_lem_168, hJ', ho⟩ := matrix_linear_exists_lem_884 b ρ
  have h := (matrix_linear_eq_lem_7146 b hε).absDef_436 τ₀
  have h_lt_hyp_1338 : ε.map ρ = ε.map τ₀ := by ext i j; exact ha _ (matrix_mem_lem_246 b i j)
  refine ⟨τ₀, h0, ha, ?_⟩
  unfold sumDef_610
  rw [Matrix.mul_sum, Finset.sum_eq_single τ₀]
  · rw [hJ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.a, ← hk _ h0, Matrix.mul_assoc, h.c]
  · intro σ hσ coeff_ne_zero_of_val_lem
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho σ hσ coeff_ne_zero_of_val_lem, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd h0 h

theorem matrix_linear_eq_lem_12838 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) :
    b.J'.map σ * sumDef_610 b kf = kf σ * b.J'.map σ := by
  obtain ⟨τ₀, h0, ha, e⟩ := matrix_linear_exists_lem_998 b hε kf hk σ
  obtain ⟨t, -, -, hu, -⟩ := matrix_linear_exists_lem_884 b σ
  have e1 := hu σ hσ (fun _ _ => rfl)
  have e2 := hu τ₀ h0 ha
  rw [e, e2.trans e1.symm]

theorem matrix_eq_lem_442 {T : CoreArithmeticNs1920 D₁.n ℂ} (hT : T ∈ cen D₁.L ℂ) : T * sumDef_610 b kf = sumDef_610 b kf * T := by
  unfold sumDef_610
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (matrix_linear_eq_lem_7146 b hε).absDef_436 σ
  obtain ⟨z, hz⟩ := h.e T hT
  have hz' := h.e' D₁.mem hT hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.mul_assoc (b.J.map σ * kf σ) (b.J'.map σ) T, hz']
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem matrix_linear_eq_lem_11608 (kf' : (ℂ ≃+* ℂ) → CoreArithmeticNs1920 D.n ℂ) (hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ) :
    sumDef_610 b kf * sumDef_610 b kf' = sumDef_610 b (fun σ => kf σ * kf' σ) := by
  calc sumDef_610 b kf * sumDef_610 b kf' = ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ * sumDef_610 b kf' := Matrix.sum_mul _ _ _
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (b.J'.map σ * sumDef_610 b kf') := by simp only [Matrix.mul_assoc]
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (kf' σ * b.J'.map σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [matrix_linear_eq_lem_12838 b hε kf' hk' hσ]
    _ = sumDef_610 b (fun σ => kf σ * kf' σ) := by unfold sumDef_610; simp only [Matrix.mul_assoc]

theorem matrix_linear_eq_lem_6544 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ)
    (hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ) (y : IsPolynomialRingsEqPred490 D₁.n ℂ) :
    sumDef_610 b kf * ad D₁.L ℂ y = ad D₁.L ℂ (sumDef_610 b kf *ᵥ y) * sumDef_610 b kf := by
  have hy : y = ∑ τ ∈ b.s, b.J.map τ *ᵥ (b.J'.map τ *ᵥ y) := by
    conv_lhs => rw [← Matrix.one_mulVec y, ← b.rat.2.2.2.2.2]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [matrix_linear_eq_of_matrix_lem_378, ← Matrix.mulVec_mulVec]
  have one : ∀ τ ∈ b.s, ∀ a, sumDef_610 b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) =
      ad D₁.L ℂ (sumDef_610 b kf *ᵥ (b.J.map τ *ᵥ a)) * sumDef_610 b kf := by
    intro τ hτ a
    have h := (matrix_linear_eq_lem_7146 b hε).absDef_436 τ
    have core_arithmetic_eq_lem_15176 : sumDef_610 b kf *ᵥ (b.J.map τ *ᵥ a) = b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, matrix_exists_lem_80 b hε kf hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [core_arithmetic_eq_lem_15176]
    calc sumDef_610 b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) = b.J.map τ * kf τ * ε.map τ * ad D.L ℂ a * b.J'.map τ := by
          rw [h.f, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_exists_lem_80 b hε kf hτ]
      _ = b.J.map τ * (kf τ * ad D.L ℂ (ε.map τ *ᵥ a)) * b.J'.map τ := by
          simp only [matrix_linear_eq_lem_12590 D.L h.g, Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (kf τ * b.J'.map τ) := by
          rw [hH τ hτ]; simp only [Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (b.J'.map τ * sumDef_610 b kf) := by
          rw [matrix_linear_eq_lem_12838 b hε kf hk hτ]
      _ = ad D₁.L ℂ (b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a))) * sumDef_610 b kf := by
          simp only [h.f, Matrix.mul_assoc]
  rw [hy, PureShimura.L.sum_mem_lem_2116, Matrix.mulVec_sum, PureShimura.L.sum_mem_lem_2116, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => one τ hτ _

theorem matrix_linear_eq_lem_8510 (k : CoreArithmeticNs1920 D.n ℂ) (hk : ∀ T ∈ cen D.L ℂ, k * T = T * k) :
    sumDef_610 b (fun _ => k) * matrixMatrixDef_208 ℂ b.ι = matrixMatrixDef_208 ℂ b.ι * k := by
  calc sumDef_610 b (fun _ => k) * matrixMatrixDef_208 ℂ b.ι = ∑ σ ∈ b.s, b.J.map σ * k := by
        unfold sumDef_610
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := (matrix_linear_eq_lem_7146 b hε).absDef_436 σ
        rw [Matrix.mul_assoc (b.J.map σ * k), matrix_linear_eq_lem_10650 b hε, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    _ = (∑ σ ∈ b.s, (b.J * b.J').map σ) * matrixMatrixDef_208 ℂ b.ι * k := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [matrix_linear_eq_of_matrix_lem_378, matrix_linear_eq_lem_626]
    _ = matrixMatrixDef_208 ℂ b.ι * k := by rw [b.rat.2.2.2.2.2, Matrix.one_mul]
end sumDef_610

section matrixDef_790
variable {n n₁ : ℕ} {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ}
  {ε : CoreArithmeticNs1920 n ℂ}

def matrixDef_790 (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ) (ε : CoreArithmeticNs1920 n ℂ) (k : CoreArithmeticNs1920 n₁ ℂ) : CoreArithmeticNs1920 n ℂ :=
  J' * k * J + (1 - ε)

theorem MatrixLinearNs2416.matrix_eq_zero_lem_168 (h : MatrixLinearNs2416 L L₁ J J' ε) : J * (1 - ε) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.b, sub_self]
theorem MatrixLinearNs2416.matrix_eq_zero_lem_90 (h : MatrixLinearNs2416 L L₁ J J' ε) : (1 - ε) * J' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.c, sub_self]
theorem MatrixLinearNs2416.matrix_linear_eq_zero_lem_6 (h : MatrixLinearNs2416 L L₁ J J' ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h.complexAnalyticDef_42, sub_self, sub_zero]
theorem MatrixLinearNs2416.matrix_linear_eq_zero_lem_110 (h : MatrixLinearNs2416 L L₁ J J' ε) : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h.complexAnalyticDef_42, sub_self]
theorem MatrixLinearNs2416.matrix_linear_eq_lem_12664 (h : MatrixLinearNs2416 L L₁ J J' ε) : ∀ x, (1 - ε) * ad L ℂ x = ad L ℂ x * (1 - ε) := fun x => by
  rw [sub_mul, mul_sub, one_mul, mul_one, (h.g : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε) x]

variable (h : MatrixLinearNs2416 L L₁ J J' ε) {k : CoreArithmeticNs1920 n₁ ℂ} (primeZmodDef_58 : k * (J * J') = (J * J') * k)
include h

include primeZmodDef_58 in
theorem matrix_linear_eq_lem_6874 : J' * k = matrixDef_790 J J' ε k * J' := by
  calc J' * k = J' * (J * J') * k := by rw [h.matrix_eq_lem_168]
    _ = J' * (k * (J * J')) := by rw [primeZmodDef_58]; simp only [Matrix.mul_assoc]
    _ = matrixDef_790 J J' ε k * J' := by
        unfold matrixDef_790
        rw [Matrix.add_mul, h.matrix_eq_zero_lem_90, add_zero]
        simp only [Matrix.mul_assoc]

theorem matrix_eq_lem_542 : matrixDef_790 J J' ε k * (1 - ε) = 1 - ε := by
  unfold matrixDef_790
  rw [add_mul, Matrix.mul_assoc (J' * k) J (1 - ε), h.matrix_eq_zero_lem_168, Matrix.mul_zero, zero_add, h.matrix_linear_eq_zero_lem_6]

include primeZmodDef_58 in
theorem matrix_linear_eq_lem_4284 (k' : CoreArithmeticNs1920 n₁ ℂ) : matrixDef_790 J J' ε k * matrixDef_790 J J' ε k' = matrixDef_790 J J' ε (k * k') := by
  unfold matrixDef_790
  have e1 : J' * k * J * (J' * k' * J) = J' * (k * k') * J := by
    calc J' * k * J * (J' * k' * J) = J' * (k * (J * J')) * k' * J := by simp only [Matrix.mul_assoc]
      _ = J' * (J * J') * k * k' * J := by rw [primeZmodDef_58]; simp only [Matrix.mul_assoc]
      _ = J' * (k * k') * J := by rw [h.matrix_eq_lem_168]; simp only [Matrix.mul_assoc]
  have matrix_linear_eq_lem_13028 : J' * k * J * (1 - ε) = 0 := by rw [Matrix.mul_assoc (J' * k) J, h.matrix_eq_zero_lem_168, Matrix.mul_zero]
  have hz2 : (1 - ε) * (J' * k' * J) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.matrix_eq_zero_lem_90, Matrix.zero_mul, Matrix.zero_mul]
  rw [add_mul, mul_add, mul_add, e1, matrix_linear_eq_lem_13028, hz2, h.matrix_linear_eq_zero_lem_6, add_zero, zero_add]

theorem matrix_eq_lem_2260 : matrixDef_790 J J' ε 1 = 1 := by
  unfold matrixDef_790
  rw [Matrix.mul_one, h.a, add_sub_cancel]

include primeZmodDef_58 in
theorem matrix_linear_eq_lem_8718 (hH : ∀ a, k * ad L₁ ℂ a = ad L₁ ℂ (k *ᵥ a) * k) (a : IsPolynomialRingsEqPred490 n ℂ) :
    matrixDef_790 J J' ε k * ad L ℂ a = ad L ℂ (matrixDef_790 J J' ε k *ᵥ a) * matrixDef_790 J J' ε k := by
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have matrix_linear_eq_lem_12664 : (1 - ε) ∈ cen L ℂ := h.matrix_linear_eq_lem_12664
  set b' := J' *ᵥ (k *ᵥ (J *ᵥ a)) with hb'
  have h_step_hyp_15664 : matrixDef_790 J J' ε k *ᵥ a = b' + (1 - ε) *ᵥ a := by
    unfold matrixDef_790
    rw [Matrix.add_mulVec, hb']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h_eq_hyp_5164 : J *ᵥ b' = k *ᵥ (J *ᵥ a) := by
    have e : J * (J' * (k * J)) = k * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← primeZmodDef_58, Matrix.mul_assoc, h.matrix_eq_lem_1400]
    rw [hb']
    simp only [Matrix.mulVec_mulVec, e]
  have h_norm_hyp_96 : ε *ᵥ b' = b' := by
    rw [hb']
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.c]
  have h_step_hyp_47356 : ε * ad L ℂ b' = ad L ℂ b' := by rw [← matrix_linear_eq_lem_12590 L h.g, h_norm_hyp_96]
  have hAε : J * ad L ℂ a * ε = J * ad L ℂ a := by
    rw [Matrix.mul_assoc, ← hg a, ← Matrix.mul_assoc, h.b]
  have e1 : J * ad L ℂ b' * J' * k = k * J * ad L ℂ a * J' := by
    calc J * ad L ℂ b' * J' * k = ad L₁ ℂ (J *ᵥ b') * k := by rw [h.f]
      _ = ad L₁ ℂ (k *ᵥ (J *ᵥ a)) * k := by rw [h_eq_hyp_5164]
      _ = k * ad L₁ ℂ (J *ᵥ a) := (hH _).symm
      _ = k * J * ad L ℂ a * J' := by rw [h.f]; simp only [Matrix.mul_assoc]
  have key : ad L ℂ b' * (J' * k * J) = J' * k * J * ad L ℂ a := by
    calc ad L ℂ b' * (J' * k * J) = ε * ad L ℂ b' * (J' * k * J) := by rw [h_step_hyp_47356]
      _ = J' * (J * ad L ℂ b' * J' * k) * J := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * (k * J * ad L ℂ a * J') * J := by rw [e1]
      _ = J' * k * (J * ad L ℂ a * ε) := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * k * J * ad L ℂ a := by rw [hAε]; simp only [Matrix.mul_assoc]
  have h_eq_hyp_9456 : ad L ℂ b' * (1 - ε) = 0 := by
    calc ad L ℂ b' * (1 - ε) = ε * ad L ℂ b' * (1 - ε) := by rw [h_step_hyp_47356]
      _ = ad L ℂ b' * ε * (1 - ε) := by rw [hg b']
      _ = 0 := by rw [mul_assoc, h.matrix_linear_eq_zero_lem_110, mul_zero]
  have matrix_linear_le_lem_2088 : (1 - ε) * ad L ℂ a * (J' * k * J) = 0 := by
    rw [h.matrix_linear_eq_lem_12664 a, mul_assoc, ← Matrix.mul_assoc (1 - ε) (J' * k) J, ← Matrix.mul_assoc (1 - ε) J' k, h.matrix_eq_zero_lem_90,
      Matrix.zero_mul, Matrix.zero_mul, mul_zero]
  have matrix_linear_lt_lem_352 : (1 - ε) * ad L ℂ a * (1 - ε) = (1 - ε) * ad L ℂ a := by rw [h.matrix_linear_eq_lem_12664 a, mul_assoc, h.matrix_linear_eq_zero_lem_6]
  have h_step_hyp_16942 : ad L ℂ (matrixDef_790 J J' ε k *ᵥ a) = ad L ℂ b' + (1 - ε) * ad L ℂ a := by
    rw [h_step_hyp_15664, PureShimura.L.matrix_linear_eq_lem_7480, matrix_linear_eq_lem_12590 L matrix_linear_eq_lem_12664]
  rw [h_step_hyp_16942]
  show (J' * k * J + (1 - ε)) * ad L ℂ a = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε))
  calc (J' * k * J + (1 - ε)) * ad L ℂ a = J' * k * J * ad L ℂ a + (1 - ε) * ad L ℂ a := add_mul _ _ _
    _ = ad L ℂ b' * (J' * k * J) + ad L ℂ b' * (1 - ε) +
        ((1 - ε) * ad L ℂ a * (J' * k * J) + (1 - ε) * ad L ℂ a * (1 - ε)) := by
        rw [key, h_eq_hyp_9456, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, add_zero, zero_add]
    _ = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε)) := by rw [add_mul, mul_add, mul_add]

theorem matrix_linear_eq_lem_5924 {y₀ : IsPolynomialRingsEqPred490 n ℝ} (hL : y₀ ∈ matrix_linear_nonempty_lem_12 L) {y₁ : IsPolynomialRingsEqPred490 n₁ ℝ} (hL₁ : y₁ ∈ matrix_linear_nonempty_lem_12 L₁) {T : CoreArithmeticNs1920 n ℂ} (hT : T ∈ cen L ℂ) :
    ∃ z : ℂ, T * ε = z • ε := by
  have h_le_hyp_2678 : T * ε = ε * T := matrix_linear_eq_lem_8220 hL hT h.g
  have hT' : ∀ x, T * ad L ℂ x = ad L ℂ x * T := hT
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hP : ∀ x, J * J' * ad L₁ ℂ x = ad L₁ ℂ x * (J * J') := h.d
  have h_step_hyp_9322 : (1 - J * J') ∈ cen L₁ ℂ := fun x => by rw [sub_mul, mul_sub, one_mul, mul_one, hP x]
  have h_step_hyp_37808 : ∀ x, (1 - J * J') * ad L₁ ℂ x = ad L₁ ℂ x * (1 - J * J') := h_step_hyp_9322
  have matrix_linear_mem_lem_1776 : J * T * J' * (1 - J * J') = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc (J * T) J' (J * J'), h.matrix_eq_lem_168, sub_self]
  have matrix_linear_ne_zero_lem_38 : (1 - J * J') * (J * T * J') = 0 := by
    have e : J * J' * (J * T * J') = J * T * J' := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.matrix_eq_lem_1400]
    rw [sub_mul, one_mul, e, sub_self]
  have hc : ∀ c, J * T * J' * (J * ad L ℂ c * J') = J * ad L ℂ c * J' * (J * T * J') := fun c => by
    calc J * T * J' * (J * ad L ℂ c * J') = J * (T * (ε * ad L ℂ c)) * J' := by
          rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J * (ad L ℂ c * (ε * T)) * J' := by
          rw [hg c, ← mul_assoc, hT' c, mul_assoc, ← h_le_hyp_2678, h_le_hyp_2678]
      _ = J * ad L ℂ c * J' * (J * T * J') := by rw [← h.a]; simp only [Matrix.mul_assoc]
  have hT₁ : J * T * J' ∈ cen L₁ ℂ := by
    show ∀ y, J * T * J' * ad L₁ ℂ y = ad L₁ ℂ y * (J * T * J')
    intro y
    have hy : ad L₁ ℂ y = J * ad L ℂ (J' *ᵥ y) * J' + (1 - J * J') * ad L₁ ℂ y := by
      rw [← h.f, ← matrix_linear_eq_lem_12590 L₁ h_step_hyp_9322, ← PureShimura.L.matrix_linear_eq_lem_7480, Matrix.mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]
    rw [hy, mul_add, add_mul, hc, ← mul_assoc, matrix_linear_mem_lem_1776, zero_mul, h_step_hyp_37808 y, mul_assoc, matrix_linear_ne_zero_lem_38, mul_zero]
  obtain ⟨z, hz⟩ := h.e _ hT₁
  refine ⟨z, ?_⟩
  have e2 : J' * (J * T * J' * J) = T * ε := by
    calc J' * (J * T * J' * J) = (J' * J) * T * (J' * J) := by simp only [Matrix.mul_assoc]
      _ = T * ε := by rw [h.a, ← h_le_hyp_2678, mul_assoc, h.complexAnalyticDef_42]
  rw [← e2, hz, Matrix.mul_smul, h.a]

theorem matrix_linear_eq_lem_1588 {y₀ : IsPolynomialRingsEqPred490 n ℝ} (hL : y₀ ∈ matrix_linear_nonempty_lem_12 L) {y₁ : IsPolynomialRingsEqPred490 n₁ ℝ} (hL₁ : y₁ ∈ matrix_linear_nonempty_lem_12 L₁) {T : CoreArithmeticNs1920 n ℂ} (hT : T ∈ cen L ℂ) :
    T * matrixDef_790 J J' ε k = matrixDef_790 J J' ε k * T := by
  obtain ⟨z, hz⟩ := matrix_linear_eq_lem_5924 h hL hL₁ hT
  have h_le_hyp_2678 : T * ε = ε * T := matrix_linear_eq_lem_8220 hL hT h.g
  have h_step_hyp_32128 : T * J' = z • J' := by rw [← h.c, ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  have val_fld_6232 : J * T = z • J := by rw [← h.b, Matrix.mul_assoc, ← h_le_hyp_2678, hz, Matrix.mul_smul]
  unfold matrixDef_790
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h_le_hyp_2678, ← Matrix.mul_assoc T (J' * k) J,
    ← Matrix.mul_assoc T J' k, h_step_hyp_32128, Matrix.mul_assoc (J' * k) J T, val_fld_6232]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
end matrixDef_790

section h_step_hyp_26428
variable {n : ℕ}

theorem matrix_linear_iff_lem_1112 {L : MatrixMatrixSumStruct n} {R : Type} [CommRing R] {g : CoreArithmeticNs1920 n R} :
    PureShimura.L.MatrixLinearNs2814 L g ↔ ∀ i, g * (L.c i).map (Int.cast : ℤ → R) = ad L R (g *ᵥ Pi.single i 1) * g := by
  constructor
  · intro h i
    have h' : ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g := h
    have := h' (Pi.single i 1)
    rwa [matrix_linear_eq_lem_1186] at this
  · intro h
    show ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
    intro x
    have e1 : x = ∑ i, x i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc g * ad L R x = g * ad L R (∑ i, x i • Pi.single i 1) := by rw [← e1]
      _ = ∑ i, x i • (g * (L.c i).map (Int.cast : ℤ → R)) := by
          rw [PureShimura.L.sum_mem_lem_2116, Finset.mul_sum]; simp only [PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_1186, Matrix.mul_smul]
      _ = ∑ i, x i • (ad L R (g *ᵥ Pi.single i 1) * g) := by simp only [h]
      _ = ad L R (g *ᵥ ∑ i, x i • Pi.single i 1) * g := by
          rw [Matrix.mulVec_sum, PureShimura.L.sum_mem_lem_2116, Finset.sum_mul]
          simp only [Matrix.mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.smul_mul]
      _ = ad L R (g *ᵥ x) * g := by rw [← e1]

theorem matrix_linear_eq_lem_13084 {K : Type} [Field K] (κ : K →+* ℂ) (g : CoreArithmeticNs1920 n K) (i : Fin n) :
    (fun j => κ ((g *ᵥ Pi.single i 1) j)) = g.map κ *ᵥ Pi.single i 1 := by
  ext j
  rw [RingHom.map_mulVec]
  congr 1
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Pi.single_apply, hm]

theorem matrix_linear_prop_lem_738 {L : MatrixMatrixSumStruct n} {K : Type} [Field K] (κ : K →+* ℂ) {g : CoreArithmeticNs1920 n K}
    (h : ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ) : PureShimura.L.MatrixLinearNs2814 L g := by
  rw [matrix_linear_iff_lem_1112]
  intro i
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), matrix_linear_eq_lem_13426]
  have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e1, matrix_linear_eq_lem_13084, ← matrix_linear_eq_lem_1186 L ℂ i]
  exact h _

theorem matrix_linear_eq_lem_13826 {L : MatrixMatrixSumStruct n} {K : Type} [Field K] (κ : K →+* ℂ) {g : CoreArithmeticNs1920 n K} (h : PureShimura.L.MatrixLinearNs2814 L g) :
    ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ := by
  have hC : PureShimura.L.MatrixLinearNs2814 L (g.map κ) := by
    rw [matrix_linear_iff_lem_1112] at h ⊢
    intro i
    have h1 := congrArg (fun M => M.map κ) (h i)
    simp only [Matrix.map_mul (f := κ), matrix_linear_eq_lem_13426] at h1
    have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
    rw [e1, matrix_linear_eq_lem_13084] at h1
    exact h1
  exact hC

theorem matrix_linear_mem_lem_740 {L : MatrixMatrixSumStruct n} {K : Type} [Field K] (κ : K →+* ℂ) {g : CoreArithmeticNs1920 n K}
    (h : ∀ T ∈ cen L ℂ, T * g.map κ = g.map κ * T) : ∀ T ∈ cen L K, T * g = g * T := fun T hT =>
  Matrix.map_injective κ.injective (by simp only [Matrix.map_mul (f := κ)]; exact h _ (matrix_linear_mem_lem_456 L κ hT))

theorem matrix_linear_mem_lem_1796 (L : MatrixMatrixSumStruct n) (K : Type) [Field K] (κ : K →+* ℂ) {k : CoreArithmeticNs1920 n K}
    (hk : ∀ T ∈ cen L K, T * k = k * T) : ∀ T ∈ cen L ℂ, k.map κ * T = T * k.map κ := by
  haveI : CharZero K := RingHom.charZero κ
  intro T hT
  refine matrix_linear_eq_lem_1054 L hT fun ω hω => ?_
  have h_eq_hyp_6364 : ω.map (Rat.cast : ℚ → K) ∈ cen L K := by
    rw [matrix_linear_iff_lem_644] at hω ⊢
    intro i
    have h1 := congrArg (fun M => M.map (Rat.castHom K)) (hω i)
    simp only [Matrix.map_mul (f := Rat.castHom K)] at h1
    have e : ((L.c i).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (L.c i).map (Int.cast : ℤ → K) := by ext; simp
    rw [e] at h1
    exact h1
  have h1 := congrArg (fun M => M.map κ) (hk _ h_eq_hyp_6364)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : (ω.map (Rat.cast : ℚ → K)).map κ = ω.map (Rat.cast : ℚ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1.symm

theorem matrix_linear_mem_lem_38 {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) :
    PureShimura.L.MatrixLinearNs2814 L (g : CoreArithmeticNs1920 n K) ∧ PureShimura.L.MatrixLinearNs2814 L ((g⁻¹ : GL (Fin n) K) : CoreArithmeticNs1920 n K) ∧ (∀ T ∈ cen L K, T * (g : CoreArithmeticNs1920 n K) = g * T) ∧
      ∀ T ∈ cen L K, T * ((g⁻¹ : GL (Fin n) K) : CoreArithmeticNs1920 n K) = (g⁻¹ : GL (Fin n) K) * T := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a1, a2⟩ := (Submonoid.mem_units_iff _ _).1 h1
  obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a1, a2, Submonoid.mem_centralizer_iff.1 c1, Submonoid.mem_centralizer_iff.1 c2⟩

theorem matrix_linear_mem_lem_1246 {L : MatrixMatrixSumStruct n} {K : Type} [Field K] (g : GL (Fin n) K) (a1 : PureShimura.L.MatrixLinearNs2814 L (g : CoreArithmeticNs1920 n K))
    (a2 : PureShimura.L.MatrixLinearNs2814 L ((g⁻¹ : GL (Fin n) K) : CoreArithmeticNs1920 n K)) (c1 : ∀ T ∈ cen L K, T * (g : CoreArithmeticNs1920 n K) = g * T)
    (c2 : ∀ T ∈ cen L K, T * ((g⁻¹ : GL (Fin n) K) : CoreArithmeticNs1920 n K) = (g⁻¹ : GL (Fin n) K) * T) : g ∈ G L K :=
  Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨a1, a2⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 c1, Submonoid.mem_centralizer_iff.2 c2⟩⟩
end h_step_hyp_26428

section matrixLinearDef_366
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)

theorem matrix_eq_lem_1602 {K : Type} [Field K] (κ : K →+* ℂ) (k : CoreArithmeticNs1920 D.n K) : (b.ext K k).map κ = b.ext ℂ (k.map κ) := by
  ext p r
  simp only [MatrixLinearNs2072.ext, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, matrixMatrixDef_208, map_sum, map_mul, map_intCast]

theorem matrix_linear_eq_of_matrix_lem_452 {K : Type} [Field K] (κ : K →+* ℂ) {a c : Type} (A : Matrix a c ℤ) : (matrixMatrixDef_208 K A).map κ = matrixMatrixDef_208 ℂ A := by
  ext; simp [matrixMatrixDef_208]

theorem matrix_mem_lem_244 (K : Type) [Field K] : b.ext K 1 = 1 := by
  unfold MatrixLinearNs2072.ext
  simp only [Matrix.mul_one]
  exact sum_eq_lem_1856 b K

variable (hε : ε ∈ cen D.L ℂ) (K : Type) [Field K] (κ : K →+* ℂ)
include hε κ

theorem matrix_linear_eq_lem_3170 {k k' : CoreArithmeticNs1920 D.n K} (hk : ∀ T ∈ cen D.L K, T * k = k * T) (hk' : ∀ T ∈ cen D.L K, T * k' = k' * T) :
    b.ext K k * b.ext K k' = b.ext K (k * k') := by
  have c1 := matrix_linear_mem_lem_1796 D.L K κ hk
  have c2 := matrix_linear_mem_lem_1796 D.L K κ hk'
  have matrix_linear_eq_lem_12938 : ∀ T ∈ cen D.L ℂ, (k.map κ * k'.map κ) * T = T * (k.map κ * k'.map κ) := fun T hT => by
    rw [mul_assoc, c2 T hT, ← mul_assoc, c1 T hT, mul_assoc]
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), matrix_eq_lem_1602]
  rw [sum_mem_lem_2056 b hε _ c1, sum_mem_lem_2056 b hε _ c2, sum_mem_lem_2056 b hε _ matrix_linear_eq_lem_12938,
    matrix_linear_eq_lem_11608 b hε _ _ (fun σ _ => c2 _ ((matrix_linear_eq_lem_7146 b hε).absDef_436 σ).g)]

theorem matrix_linear_prop_lem_1826 {k : CoreArithmeticNs1920 D.n K} (hk : ∀ T ∈ cen D.L K, T * k = k * T) (hH : PureShimura.L.MatrixLinearNs2814 D.L k) :
    PureShimura.L.MatrixLinearNs2814 D₁.L (b.ext K k) :=
  matrix_linear_prop_lem_738 κ (fun y => by
    have c1 := matrix_linear_mem_lem_1796 D.L K κ hk
    rw [matrix_eq_lem_1602, sum_mem_lem_2056 b hε _ c1]
    exact matrix_linear_eq_lem_6544 b hε _ (fun σ _ => c1 _ ((matrix_linear_eq_lem_7146 b hε).absDef_436 σ).g) (fun σ _ => matrix_linear_eq_lem_13826 κ hH) y)

theorem matrix_linear_mem_lem_1832 {k : CoreArithmeticNs1920 D.n K} (hk : ∀ T ∈ cen D.L K, T * k = k * T) :
    ∀ T ∈ cen D₁.L K, T * b.ext K k = b.ext K k * T :=
  matrix_linear_mem_lem_740 κ (fun T hT => by
    rw [matrix_eq_lem_1602, sum_mem_lem_2056 b hε _ (matrix_linear_mem_lem_1796 D.L K κ hk)]
    exact matrix_eq_lem_442 b hε _ hT)

theorem matrix_linear_eq_lem_1196 {k : CoreArithmeticNs1920 D.n K} (hk : ∀ T ∈ cen D.L K, T * k = k * T) :
    b.ext K k * matrixMatrixDef_208 K b.ι = matrixMatrixDef_208 K b.ι * k := by
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), matrix_eq_lem_1602, matrix_linear_eq_of_matrix_lem_452]
  rw [sum_mem_lem_2056 b hε _ (matrix_linear_mem_lem_1796 D.L K κ hk)]
  exact matrix_linear_eq_lem_8510 b hε _ (matrix_linear_mem_lem_1796 D.L K κ hk)

theorem matrix_linear_eq_lem_5732 {k : CoreArithmeticNs1920 D.n K} (hk : ∀ T ∈ cen D.L K, T * k = k * T) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (b.ext K k).map κ = k.map κ * b.J'.map σ := by
  have c1 := matrix_linear_mem_lem_1796 D.L K κ hk
  rw [matrix_eq_lem_1602, sum_mem_lem_2056 b hε _ c1]
  obtain ⟨τ₀, -, -, e⟩ := matrix_linear_exists_lem_998 b hε (fun _ => k.map κ) (fun σ _ => c1 _ ((matrix_linear_eq_lem_7146 b hε).absDef_436 σ).g) σ
  exact e

def matrixLinearDef_366 : G D.L K →* G D₁.L K where
  toFun k := ⟨⟨b.ext K k.1.1, b.ext K (k⁻¹).1.1,
      by
        have e : k.1.1 * (k⁻¹).1.1 = 1 := k.1.mul_inv
        rw [matrix_linear_eq_lem_3170 b hε K κ (matrix_linear_mem_lem_38 k.2).2.2.1 (matrix_linear_mem_lem_38 k⁻¹.2).2.2.1, e, matrix_mem_lem_244],
      by
        have e : (k⁻¹).1.1 * k.1.1 = 1 := k.1.inv_mul
        rw [matrix_linear_eq_lem_3170 b hε K κ (matrix_linear_mem_lem_38 k⁻¹.2).2.2.1 (matrix_linear_mem_lem_38 k.2).2.2.1, e, matrix_mem_lem_244]⟩,
    matrix_linear_mem_lem_1246 _ (matrix_linear_prop_lem_1826 b hε K κ (matrix_linear_mem_lem_38 k.2).2.2.1 (matrix_linear_mem_lem_38 k.2).1)
      (matrix_linear_prop_lem_1826 b hε K κ (matrix_linear_mem_lem_38 k⁻¹.2).2.2.1 (matrix_linear_mem_lem_38 k⁻¹.2).1)
      (matrix_linear_mem_lem_1832 b hε K κ (matrix_linear_mem_lem_38 k.2).2.2.1) (matrix_linear_mem_lem_1832 b hε K κ (matrix_linear_mem_lem_38 k⁻¹.2).2.2.1)⟩
  map_one' := Subtype.ext (Units.ext (matrix_mem_lem_244 b K))
  map_mul' k k' := Subtype.ext (Units.ext (matrix_linear_eq_lem_3170 b hε K κ (matrix_linear_mem_lem_38 k.2).2.2.1 (matrix_linear_mem_lem_38 k'.2).2.2.1).symm)

theorem matrix_linear_eq_lem_6346 : ∃ Φ : G D.L K →* G D₁.L K, ∀ k, (Φ k).1.1 = b.ext K k.1.1 ∧
    (Φ k).1.1 * matrixMatrixDef_208 K b.ι = matrixMatrixDef_208 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ :=
  ⟨matrixLinearDef_366 b hε K κ, fun k => ⟨rfl, matrix_linear_eq_lem_1196 b hε K κ (matrix_linear_mem_lem_38 k.2).2.2.1,
    fun σ => matrix_linear_eq_lem_5732 b hε K κ (matrix_linear_mem_lem_38 k.2).2.2.1 σ⟩⟩
end matrixLinearDef_366

section h_step_hyp_43848
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q) (hε : ε ∈ cen D.L ℂ)
include hε

theorem matrix_linear_exists_lem_908 (σ : ℂ ≃+* ℂ) (k : GL (Fin D₁.n) ℂ) (hk : k ∈ G D₁.L ℂ) : ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ := by
  have h := (matrix_linear_eq_lem_7146 b hε).absDef_436 σ
  obtain ⟨a1, a2, c1, c2⟩ := matrix_linear_mem_lem_38 hk
  have primeZmodDef_58 : (k : CoreArithmeticNs1920 D₁.n ℂ) * (b.J.map σ * b.J'.map σ) = (b.J.map σ * b.J'.map σ) * (k : CoreArithmeticNs1920 D₁.n ℂ) :=
    (c1 _ h.d).symm
  have hkP' : ((k⁻¹ : GL (Fin D₁.n) ℂ) : CoreArithmeticNs1920 D₁.n ℂ) * (b.J.map σ * b.J'.map σ) =
      (b.J.map σ * b.J'.map σ) * ((k⁻¹ : GL (Fin D₁.n) ℂ) : CoreArithmeticNs1920 D₁.n ℂ) := (c2 _ h.d).symm
  let k₀ : GL (Fin D.n) ℂ := ⟨matrixDef_790 (b.J.map σ) (b.J'.map σ) (ε.map σ) (k : CoreArithmeticNs1920 D₁.n ℂ),
    matrixDef_790 (b.J.map σ) (b.J'.map σ) (ε.map σ) ((k⁻¹ : GL (Fin D₁.n) ℂ) : CoreArithmeticNs1920 D₁.n ℂ),
    by rw [matrix_linear_eq_lem_4284 h primeZmodDef_58, k.mul_inv, matrix_eq_lem_2260 h],
    by rw [matrix_linear_eq_lem_4284 h hkP', k.inv_mul, matrix_eq_lem_2260 h]⟩
  refine ⟨k₀, matrix_linear_mem_lem_1246 _ (fun a => matrix_linear_eq_lem_8718 h primeZmodDef_58 a1 a) (fun a => matrix_linear_eq_lem_8718 h hkP' a2 a)
    (fun T hT => matrix_linear_eq_lem_1588 h D.mem D₁.mem hT) (fun T hT => matrix_linear_eq_lem_1588 h D.mem D₁.mem hT), matrix_linear_eq_lem_6874 h primeZmodDef_58, matrix_eq_lem_542 h⟩
end h_step_hyp_43848

section matrix_linear_eq_lem_9480
open IntermediateField

theorem matrix_linear_eq_lem_5816 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (e : Algebra.adjoin A (Set.range ((↑) : t → ℂ)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → ℂ))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s, σ (algebraMap _ ℂ s) = algebraMap _ ℂ (e s) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

theorem matrix_linear_eq_lem_13116 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (α : A ≃+* A) : ∃ σ : ℂ ≃+* ℂ, ∀ a : A, σ (algebraMap A ℂ a) = algebraMap A ℂ (α a) := by
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv (↥t) α)).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := matrix_linear_eq_lem_5816 ht e
  refine ⟨σ, fun a => ?_⟩
  have h1 := hσ (algebraMap A _ a)
  have e1 : e (algebraMap A _ a) = algebraMap A _ (α a) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    try rfl
  rw [e1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

theorem mvpoly_poly_eq_lem_1142 {ι : Type} (A : Type) [CommRing A] (i₀ : ι) :
    ∃ φ : MvPolynomial ι A ≃ₐ[A] MvPolynomial ι A, φ (MvPolynomial.X i₀) = MvPolynomial.X i₀ + 1 := by
  classical
  let f : ι → MvPolynomial ι A := fun i => MvPolynomial.X i + if i = i₀ then 1 else 0
  let g : ι → MvPolynomial ι A := fun i => MvPolynomial.X i - if i = i₀ then 1 else 0
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g) ?_ ?_, ?_⟩
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · simp [f]

theorem matrix_linear_eq_lem_5496 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    {z : ℂ} (hz : z ∈ t) : ∃ σ : ℂ ≃+* ℂ, σ z = z + 1 := by
  obtain ⟨φ, hφ⟩ := mvpoly_poly_eq_lem_1142 (ι := t) A ⟨z, hz⟩
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans φ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := matrix_linear_eq_lem_5816 ht e
  refine ⟨σ, ?_⟩
  have hX : algebraMap _ ℂ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = z := by
    rw [ht.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have h1 := hσ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩))
  have e1 : e (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩ + 1) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hφ]
  rw [e1, hX] at h1
  simpa only [map_add, map_one, hX] using h1

theorem matrix_linear_ne_lem_132 {z : ℂ} (hz : IsAlgebraic ℚ z) (hr : ∀ r : ℚ, (r : ℂ) ≠ z) :
    ∃ α : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ,
      α ⟨z, mem_algebraicClosure_iff.2 hz⟩ ≠ ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
  classical
  set A := algebraicClosure ℚ ℂ
  set a : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have h_eq_hyp_2580 : IsIntegral ℚ z := hz.isIntegral
  have hm : minpoly ℚ a = minpoly ℚ z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ A ℂ) (algebraMap A ℂ).injective a).symm
  have IsPolyCoeffNatDegLePred6 : 2 ≤ (minpoly ℚ z).natDegree := by
    have h1 := minpoly.natDegree_pos h_eq_hyp_2580
    have h2 : (minpoly ℚ z).natDegree ≠ 1 := fun h => by
      obtain ⟨r, hr'⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hr r (by rw [← hr']; simp)
    omega
  have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible h_eq_hyp_2580).separable
  have h_step_hyp_47738 : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep h_step_hyp_47738
  have h_mem_hyp_2268 : z ∈ (minpoly ℚ z).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero h_eq_hyp_2580, minpoly.aeval ℚ z⟩
  obtain ⟨⟨z', hz'⟩, coeff_ne_zero_of_val_lem⟩ := Fintype.exists_ne_of_one_lt_card
    (by convert (show 1 < Fintype.card ↥((minpoly ℚ z).rootSet ℂ) by rw [hcard]; omega))
    (⟨z, h_mem_hyp_2268⟩ : ↥((minpoly ℚ z).rootSet ℂ))
  have hne' : z' ≠ z := fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)
  rw [Polynomial.mem_rootSet] at hz'
  have h_step_hyp_38294 : IsAlgebraic ℚ z' := ⟨minpoly ℚ z, hz'.1, hz'.2⟩
  set a' : A := ⟨z', mem_algebraicClosure_iff.2 h_step_hyp_38294⟩
  have h_mem_hyp_1394 : a' ∈ (minpoly ℚ a).aroots A := by
    rw [hm, Polynomial.mem_aroots]
    refine ⟨hz'.1, ?_⟩
    apply (algebraMap A ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hz'.2
  let ϕ : ℚ⟮a⟯ →ₐ[ℚ] A := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨a', h_mem_hyp_1394⟩
  let ψ : A →ₐ[ℚ] A := ϕ.liftNormal A
  have hψ : ψ a = a' := by
    have h1 := AlgHom.liftNormal_commutes ϕ A (AdjoinSimple.gen ℚ a)
    rw [AdjoinSimple.algebraMap_gen, algHomAdjoinIntegralEquiv_symm_apply_gen] at h1
    exact h1
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  refine ⟨(AlgEquiv.ofBijective ψ hbij).toRingEquiv, ?_⟩
  show ψ a ≠ a
  rw [hψ]
  intro h
  exact hne' (congrArg Subtype.val h)

theorem matrix_linear_eq_lem_9480 (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, (r : ℂ) = z := by
  by_contra hr
  push_neg at hr
  by_cases halg : IsAlgebraic ℚ z
  · obtain ⟨α, hα⟩ := matrix_linear_ne_lem_132 halg hr
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
    obtain ⟨σ, hσ⟩ := matrix_linear_eq_lem_13116 ht α
    have h1 := hσ ⟨z, mem_algebraicClosure_iff.2 halg⟩
    have e0 : algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, mem_algebraicClosure_iff.2 halg⟩ = z := rfl
    rw [e0, hz] at h1
    exact hα (Subtype.ext h1.symm)
  · have hT : Transcendental (algebraicClosure ℚ ℂ) z := Transcendental.algebraicClosure halg
    have hs : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (R := algebraicClosure ℚ ℂ)
        (x := fun i : ({z} : Set ℂ) => id (i : ℂ)) ⟨z, rfl⟩).2 hT
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := matrix_linear_eq_lem_5496 ht (hzt rfl)
    rw [hz] at hσ
    have h1 : (1 : ℂ) = 0 := by linear_combination -hσ
    exact one_ne_zero h1
end matrix_linear_eq_lem_9480

section h_step_hyp_47298
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)

noncomputable def IsMatrixLinearMemPred54 (ρ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := Classical.choose (matrix_linear_exists_lem_884 b ρ)

theorem matrix_linear_mem_lem_654 (ρ : ℂ ≃+* ℂ) : IsMatrixLinearMemPred54 b ρ ∈ b.s ∧ CoreArithmeticNs3388 F ρ (IsMatrixLinearMemPred54 b ρ) ∧ ∀ t ∈ b.s, CoreArithmeticNs3388 F ρ t → t = IsMatrixLinearMemPred54 b ρ :=
  have h := Classical.choose_spec (matrix_linear_exists_lem_884 b ρ)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem sum_mem_lem_1924 (M : CoreArithmeticNs1920 D₁.n ℂ) (hM : IsMatrixMemPred6 F M) (τ : ℂ ≃+* ℂ) :
    (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map σ := by
  have e1 : (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map (σ.trans τ) := by
    ext p r; simp [Matrix.sum_apply, map_sum]
  rw [e1]
  refine Finset.sum_nbij' (fun σ => IsMatrixLinearMemPred54 b (σ.trans τ)) (fun σ => IsMatrixLinearMemPred54 b (σ.trans τ.symm))
    (fun σ _ => (matrix_linear_mem_lem_654 b _).1) (fun σ _ => (matrix_linear_mem_lem_654 b _).1) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := matrix_linear_mem_lem_654 b (σ.trans τ)
    obtain ⟨-, -, hu⟩ := matrix_linear_mem_lem_654 b ((IsMatrixLinearMemPred54 b (σ.trans τ)).trans τ.symm)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := matrix_linear_mem_lem_654 b (σ.trans τ.symm)
    obtain ⟨-, -, hu⟩ := matrix_linear_mem_lem_654 b ((IsMatrixLinearMemPred54 b (σ.trans τ.symm)).trans τ)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ _
    obtain ⟨-, ha, -⟩ := matrix_linear_mem_lem_654 b (σ.trans τ)
    ext p r
    exact ha _ (hM p r)

theorem matrix_sum_mem_lem_8 {A₀ : CoreArithmeticNs1920 D.n ℂ} (hA : IsMatrixMemPred6 F A₀) : IsMatrixMemPred6 F (b.J * A₀ * b.J') := fun i j => by
  simp only [Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _
    (IntermediateField.sum_mem _ fun t _ => IntermediateField.mul_mem _ (b.rat.1 i t) (hA t r)) (b.rat.2.1 r j)

theorem sum_mem_lem_1712 (A₀ : CoreArithmeticNs1920 D.n ℂ) : sumDef_610 b (fun σ => A₀.map σ) = ∑ σ ∈ b.s, (b.J * A₀ * b.J').map σ := by
  unfold sumDef_610; simp only [matrix_linear_eq_of_matrix_lem_378]

theorem matrix_exists_lem_74 : sumDef_610 b (fun _ => 1) = 1 := by
  unfold sumDef_610
  rw [← b.rat.2.2.2.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_one, matrix_linear_eq_of_matrix_lem_378]

theorem matrix_linear_eq_lem_942 {n : ℕ} (Y : CoreArithmeticNs1920 n ℂ) (hY : ∀ τ : ℂ ≃+* ℂ, Y.map τ = Y) :
    ∃ h_matrix_eq_hyp_14 : CoreArithmeticNs1920 n ℚ, h_matrix_eq_hyp_14.map (Rat.cast : ℚ → ℂ) = Y := by
  choose f hf using fun p r => matrix_linear_eq_lem_9480 (Y p r) (fun τ => congrFun (congrFun (hY τ) p) r)
  exact ⟨Matrix.of f, by ext p r; exact hf p r⟩

variable (hε : ε ∈ cen D.L ℂ)
include hε

theorem matrix_linear_exists_lem_530 (A₀ : GL (Fin D.n) ℂ) (hA₀ : A₀ ∈ G D.L ℂ) (hF : IsMatrixMemPred6 F A₀.1) : ∃ A, b.CoreArithmeticNs3786 A A₀.1 := by
  obtain ⟨a1, a2, c1, c2⟩ := matrix_linear_mem_lem_38 hA₀
  set kf : (ℂ ≃+* ℂ) → CoreArithmeticNs1920 D.n ℂ := fun σ => A₀.1.map σ with hkf
  set kf' : (ℂ ≃+* ℂ) → CoreArithmeticNs1920 D.n ℂ := fun σ => (A₀⁻¹ : GL (Fin D.n) ℂ).1.map σ with h_step_hyp_3936
  have hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c1 ε hε)
    simp only [matrix_linear_eq_of_matrix_lem_378] at this
    exact this.symm
  have hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c2 ε hε)
    simp only [matrix_linear_eq_of_matrix_lem_378] at this
    exact this.symm
  have hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ := fun σ _ =>
    matrix_linear_eq_lem_13826 (σ : ℂ →+* ℂ) a1
  have hY : ∀ τ : ℂ ≃+* ℂ, (sumDef_610 b kf).map τ = sumDef_610 b kf := fun τ => by
    rw [hkf, sum_mem_lem_1712]; exact sum_mem_lem_1924 b _ (matrix_sum_mem_lem_8 b hF) τ
  obtain ⟨h_matrix_eq_hyp_14, h_step_hyp_10548⟩ := matrix_linear_eq_lem_942 _ hY
  have h_step_hyp_20876 : h_matrix_eq_hyp_14.map (Rat.castHom ℂ) = sumDef_610 b kf := h_step_hyp_10548
  have h_step_hyp_18690 : sumDef_610 b kf * sumDef_610 b kf' = 1 := by
    rw [matrix_linear_eq_lem_11608 b hε kf kf' hk']
    have e : (fun σ => kf σ * kf' σ) = fun _ => (1 : CoreArithmeticNs1920 D.n ℂ) := by
      funext σ
      rw [hkf, h_step_hyp_3936]
      simp only
      rw [← matrix_linear_eq_of_matrix_lem_378, show (A₀ : CoreArithmeticNs1920 D.n ℂ) * (A₀⁻¹ : GL (Fin D.n) ℂ) = 1 from A₀.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [e, matrix_exists_lem_74]
  have diff_det_eq_of_matrix_lem_6 : IsUnit h_matrix_eq_hyp_14.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det h_step_hyp_18690
    have hd : (h_matrix_eq_hyp_14.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) h_matrix_eq_hyp_14.det := (RingHom.map_det (Rat.castHom ℂ) h_matrix_eq_hyp_14).symm
    rw [Matrix.det_mul, Matrix.det_one, ← h_step_hyp_20876, hd, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h_le_hyp_6318 : PureShimura.L.MatrixLinearNs2814 D₁.L h_matrix_eq_hyp_14 := matrix_linear_prop_lem_738 (Rat.castHom ℂ) (fun y => by
    rw [h_step_hyp_20876]; exact matrix_linear_eq_lem_6544 b hε kf hk hH y)
  have prop_fld_860 : ∀ T ∈ cen D₁.L ℚ, T * h_matrix_eq_hyp_14 = h_matrix_eq_hyp_14 * T := matrix_linear_mem_lem_740 (Rat.castHom ℂ) (fun T hT => by
    rw [h_step_hyp_20876]; exact matrix_eq_lem_442 b hε kf hT)
  refine ⟨Matrix.nonsingInvUnit h_matrix_eq_hyp_14 diff_det_eq_of_matrix_lem_6, matrix_linear_mem_lem_1246 _ h_le_hyp_6318 (PureShimura.L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 h_le_hyp_6318 (Matrix.mul_nonsing_inv h_matrix_eq_hyp_14 diff_det_eq_of_matrix_lem_6)) prop_fld_860
    (fun T hT => ?_), ?_⟩
  · show T * h_matrix_eq_hyp_14⁻¹ = h_matrix_eq_hyp_14⁻¹ * T
    calc T * h_matrix_eq_hyp_14⁻¹ = h_matrix_eq_hyp_14⁻¹ * (h_matrix_eq_hyp_14 * T) * h_matrix_eq_hyp_14⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, one_mul]
      _ = h_matrix_eq_hyp_14⁻¹ * (T * h_matrix_eq_hyp_14) * h_matrix_eq_hyp_14⁻¹ := by rw [prop_fld_860 T   hT]
      _ = h_matrix_eq_hyp_14⁻¹ * T := by rw [mul_assoc, mul_assoc,               Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, mul_one]
  · show b.J' * h_matrix_eq_hyp_14.map (Rat.cast : ℚ → ℂ) = A₀.1 * b.J'
    rw [h_step_hyp_10548]
    obtain ⟨τ₀, -, ha, e⟩ := matrix_linear_exists_lem_998 b hε kf hk (RingEquiv.refl ℂ)
    have e1 : b.J'.map (RingEquiv.refl ℂ) = b.J' := by ext; simp
    have e2 : kf τ₀ = A₀.1 := by ext i j; exact (ha _ (hF i j)).symm
    rw [e1, e2] at e
    exact e
end h_step_hyp_47298

theorem polynomial_rings_eq_lem_372 : IsMatrixExistsPred210 := by
  unfold IsMatrixExistsPred210 IsPolynomialRingsEqPred1150
  intro D D₁ F ε q b hε
  exact ⟨fun K _ κ => matrix_linear_eq_lem_6346 b hε K κ, fun A₀ hA₀ hF => matrix_linear_exists_lem_530 b hε A₀ hA₀ hF,
    fun σ k hk => matrix_linear_exists_lem_908 b hε σ k hk⟩

end PureShimura.CoreArithmeticNs2568
