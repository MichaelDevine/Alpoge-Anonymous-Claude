import Mathlib
import Proofs.NumberField.NumberFieldPolyMatrix37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open E (AuxStruct297)

section h_step_21616
variable {n n₁ : ℕ}

theorem aux_eq_lem_1464 (L : MatrixSumStruct n) (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem aux_iff_lem_1071 (L : MatrixSumStruct n) {R : Type} [Field R] {T : aux_sym_5046 n R} :
    T ∈ aux_sym_5619 L R ↔ ∀ i, T * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * T := by
  constructor
  · intro h i
    have h' : ∀ x, T * ad L R x = ad L R x * T := h
    have := h' (Pi.single i 1)
    rwa [aux_eq_lem_1464] at this
  · intro h
    show ∀ x, T * ad L R x = ad L R x * T
    intro x
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem aux_eq_lem_14860 (L : MatrixSumStruct n) {R : Type} [Field R] {T : aux_sym_5046 n R} (hT : T ∈ aux_sym_5619 L R) (x : aux_sym_3583 n R) :
    ad L R (T *ᵥ x) = T * ad L R x := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  calc ad L R (T *ᵥ x) *ᵥ y = -(ad L R y *ᵥ (T *ᵥ x)) := aux_sym_6671.L.aux_eq_lem_10312 _ _
    _ = -((ad L R y * T) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = -((T * ad L R y) *ᵥ x) := by rw [hT' y]
    _ = -(T *ᵥ (ad L R y *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = -(T *ᵥ (-(ad L R x *ᵥ y))) := by rw [aux_sym_6671.L.aux_eq_lem_10312 y x]
    _ = (T * ad L R x) *ᵥ y := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem aux_eq_lem_9671 {L : MatrixSumStruct n} {J₀ : aux_sym_3583 n ℝ} (h : J₀ ∈ aux_sym_8060 L) {R : Type} [Field R] [CharZero R]
    {T S : aux_sym_5046 n R} (hT : T ∈ aux_sym_5619 L R) (hS : S ∈ aux_sym_5619 L R) : T * S = S * T := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  have hS' : ∀ y, S * ad L R y = ad L R y * S := hS
  have hT'' : ∀ y M, T * (ad L R y * M) = ad L R y * (T * M) := fun y M => by rw [← mul_assoc, hT', mul_assoc]
  have hS'' : ∀ y M, S * (ad L R y * M) = ad L R y * (S * M) := fun y M => by rw [← mul_assoc, hS', mul_assoc]
  have hD : T * S - S * T ∈ aux_sym_5619 L R := by
    show ∀ y, (T * S - S * T) * ad L R y = ad L R y * (T * S - S * T)
    intro y
    simp only [sub_mul, mul_sub, mul_assoc, hS', hT', hT'', hS'']
  have h0 : ∀ x, (T * S - S * T) *ᵥ x = 0 := fun x => aux_sym_6671.L.aux_eq_zero_lem_300 h (by
    rw [aux_eq_lem_14860 L hD, sub_mul, mul_assoc, hS' x, ← mul_assoc, ← aux_eq_lem_14860 L hT, mul_assoc, ← aux_eq_lem_14860 L hT, hS',
      sub_self])
  exact sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, h0 x, map_zero, LinearMap.zero_apply]))

theorem eq_of_matrix_ring_hom_lem_14 {a b c : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := (σ : ℂ →+* ℂ))

theorem eq_of_matrix_ring_hom_lem_35 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A := by
  ext i j; simp

theorem eq_of_matrix_ring_hom_lem_37 {a b : Type} (σ : ℂ ≃+* ℂ) (z : ℂ) (A : Matrix a b ℂ) : (z • A).map σ = σ z • A.map σ := by
  ext i j; simp

theorem complex_eq_of_ring_hom_lem_16 (L : MatrixSumStruct n) (σ : ℂ ≃+* ℂ) (x : aux_sym_3583 n ℂ) :
    (ad L ℂ x).map σ = ad L ℂ (fun i => σ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem complex_eq_of_matrix_ring_hom_lem {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℤ) : (aux_sym_7081 ℂ A).map σ = aux_sym_7081 ℂ A := by
  ext i j; simp [aux_sym_7081]

theorem complex_mem_of_ring_hom_lem_2 (L : MatrixSumStruct n) (σ : ℂ ≃+* ℂ) {T : aux_sym_5046 n ℂ} (hT : T ∈ aux_sym_5619 L ℂ) : T.map σ ∈ aux_sym_5619 L ℂ := by
  have hT' : ∀ y, T * ad L ℂ y = ad L ℂ y * T := hT
  show ∀ x, T.map σ * ad L ℂ x = ad L ℂ x * T.map σ
  intro x
  have e : ad L ℂ x = (ad L ℂ (fun i => σ.symm (x i))).map σ := by rw [complex_eq_of_ring_hom_lem_16]; simp
  rw [e, ← eq_of_matrix_ring_hom_lem_14, ← eq_of_matrix_ring_hom_lem_14, hT']

structure AuxNs5773 (L : MatrixSumStruct n) (L₁ : MatrixSumStruct n₁) (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ)
    (ε : aux_sym_5046 n ℂ) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ aux_sym_5619 L₁ ℂ
  e : ∀ ω ∈ aux_sym_5619 L₁ ℂ, ∃ z : ℂ, ω * J = z • J
  f : ∀ x, ad L₁ ℂ (J *ᵥ x) = J * ad L ℂ x * J'
  g : ε ∈ aux_sym_5619 L ℂ

variable {L : MatrixSumStruct n} {L₁ : MatrixSumStruct n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ} {ε : aux_sym_5046 n ℂ}

theorem AuxNs5773.aux_sym_8248 (h : AuxNs5773 L L₁ J J' ε) (σ : ℂ ≃+* ℂ) : AuxNs5773 L L₁ (J.map σ) (J'.map σ) (ε.map σ) where
  a := by rw [← eq_of_matrix_ring_hom_lem_14, h.a]
  b := by rw [← eq_of_matrix_ring_hom_lem_14, h.b]
  c := by rw [← eq_of_matrix_ring_hom_lem_14, h.c]
  d := by rw [← eq_of_matrix_ring_hom_lem_14]; exact complex_mem_of_ring_hom_lem_2 L₁ σ h.d
  e ω hω := by
    obtain ⟨z, hz⟩ := h.e (ω.map σ.symm) (complex_mem_of_ring_hom_lem_2 L₁ σ.symm hω)
    refine ⟨σ z, ?_⟩
    have h1 := congrArg (fun M => M.map σ) hz
    simp only [eq_of_matrix_ring_hom_lem_14, eq_of_matrix_ring_hom_lem_35, eq_of_matrix_ring_hom_lem_37] at h1
    exact h1
  f x := by
    have h1 := congrArg (fun M => M.map σ) (h.f (fun i => σ.symm (x i)))
    simp only [eq_of_matrix_ring_hom_lem_14, complex_eq_of_ring_hom_lem_16] at h1
    have e1 : (fun i => σ ((J *ᵥ fun i => σ.symm (x i)) i)) = J.map σ *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum]
    have e2 : (fun i => σ (σ.symm (x i))) = x := by ext i; simp
    rw [e1, e2] at h1
    exact h1
  g := complex_mem_of_ring_hom_lem_2 L σ h.g

theorem AuxNs5773.aux_eq_lem_764 (h : AuxNs5773 L L₁ J J' ε) : J' * (J * J') = J' := by rw [← Matrix.mul_assoc, h.a, h.c]

theorem AuxNs5773.aux_eq_lem_7579 (h : AuxNs5773 L L₁ J J' ε) : J * J' * J = J := by rw [Matrix.mul_assoc, h.a, h.b]

theorem AuxNs5773.aux_sym_2758 (h : AuxNs5773 L L₁ J J' ε) : ε * ε = ε := by
  calc ε * ε = (J' * J) * ε := by rw [h.a]
    _ = J' * (J * ε) := Matrix.mul_assoc _ _ _
    _ = ε := by rw [h.b, h.a]

theorem AuxNs5773.e' (h : AuxNs5773 L L₁ J J' ε) {y₁ : aux_sym_3583 n₁ ℝ} (hL₁ : y₁ ∈ aux_sym_8060 L₁) {ω : aux_sym_5046 n₁ ℂ} (hω : ω ∈ aux_sym_5619 L₁ ℂ) {z : ℂ}
    (hz : ω * J = z • J) : J' * ω = z • J' := by
  calc J' * ω = (J' * (J * J')) * ω := by rw [h.aux_eq_lem_764]
    _ = J' * (ω * (J * J')) := by rw [Matrix.mul_assoc, aux_eq_lem_9671 hL₁ h.d hω]
    _ = J' * ((ω * J) * J') := by rw [Matrix.mul_assoc ω]
    _ = z • (J' * (J * J')) := by rw [hz, Matrix.smul_mul, Matrix.mul_smul]
    _ = z • J' := by rw [h.aux_eq_lem_764]
end h_step_21616

section h_step_3899
variable {n n₁ : ℕ}

theorem complex_eq_of_ring_hom_lem_22 (L : MatrixSumStruct n) {K : Type} [Field K] (κ : K →+* ℂ) (x : aux_sym_3583 n K) :
    (ad L K x).map κ = ad L ℂ (fun i => κ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem complex_mem_of_ring_hom_lem (L : MatrixSumStruct n) {K : Type} [Field K] (κ : K →+* ℂ) {T : aux_sym_5046 n K} (hT : T ∈ aux_sym_5619 L K) :
    T.map κ ∈ aux_sym_5619 L ℂ := by
  rw [aux_iff_lem_1071] at hT ⊢
  intro i
  have h1 := congrArg (fun M => M.map κ) (hT i)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1

theorem eq_of_complex_lem_84 (L : MatrixSumStruct n) {T : aux_sym_5046 n ℂ} (hT : T ∈ aux_sym_5619 L ℂ) {M : aux_sym_5046 n ℂ}
    (hM : ∀ ω : aux_sym_5046 n ℚ, ω ∈ aux_sym_5619 L ℚ → M * ω.map (Rat.cast : ℚ → ℂ) = ω.map (Rat.cast : ℚ → ℂ) * M) : M * T = T * M := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℂ → aux_sym_5046 n ℚ := fun b => T.map (fun z => B.repr z b)
  have key : ∀ b (z : ℂ) (m : ℤ), B.repr (z * (m : ℂ)) b = B.repr z b * m := fun b z m => by
    have : z * (m : ℂ) = ((m : ℚ)) • z := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul]; simp [mul_comm]
  have aux_sym_4918 : ∀ b (z : ℂ) (m : ℤ), B.repr ((m : ℂ) * z) b = m * B.repr z b := fun b z m => by
    rw [mul_comm, key, mul_comm]
  have hf : ∀ b, f b ∈ aux_sym_5619 L ℚ := fun b => by
    rw [aux_iff_lem_1071] at hT ⊢
    intro i
    ext p q
    have h1 := congrArg (fun M : aux_sym_5046 n ℂ => B.repr (M p q) b) (hT i)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, key, aux_sym_4918] at h1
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

theorem aux_mem_lem_453 {D : AuxStruct54} {O : aux_sym_5046 D.n ℤ} (h : E.auxDef_2239 D ⊤ O) (R : Type) [Field R] : aux_sym_7081 R O ∈ aux_sym_5619 D.L R := by
  have aux_sym_5944 : ∀ i, O * D.L.c i = D.L.c i * O := fun i => by
    ext p j
    have e0 : (D.L.c i).map (Int.cast : ℤ → ℤ) = D.L.c i := by ext; simp
    have h1 := (h (Pi.single i 1) Submodule.mem_top).2 (Pi.single j 1) Submodule.mem_top
    rw [aux_eq_lem_1464, e0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    have h2 := congrFun h1 p
    simpa [Matrix.col_apply, Matrix.transpose_apply] using h2
  rw [aux_iff_lem_1071]
  intro i
  have e : (O * D.L.c i).map (Int.castRingHom R) = (D.L.c i * O).map (Int.castRingHom R) := by rw [aux_sym_5944 i]
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

theorem eq_of_matrix_lem_243 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    aux_sym_7081 R (A * B) = aux_sym_7081 R A * aux_sym_7081 R B := Matrix.map_mul (f := Int.castRingHom R)

theorem eq_of_matrix_complex_lem_219 (P O K' : aux_sym_5046 n₁ ℂ) (ι' h_step_23943 : Matrix (Fin n₁) (Fin n) ℂ) (k : aux_sym_5046 n ℂ) (X : Matrix (Fin n) (Fin n₁) ℂ)
    (z : ℂ) (h_step_25143 : P * O = O * P) (h_step_55941 : P * ι' = h_step_23943) (hz : O * h_step_23943 = z • h_step_23943) (hK : K' * h_step_23943 = h_step_23943 * k) :
    P * (O * ι' * k * X) = K' * (P * (O * ι' * X)) := by
  calc P * (O * ι' * k * X) = (P * O) * ι' * k * X := by simp only [Matrix.mul_assoc]
    _ = O * (P * ι') * k * X := by rw [h_step_25143]; simp only [Matrix.mul_assoc]
    _ = (O * h_step_23943) * k * X := by rw [h_step_55941]
    _ = z • (h_step_23943 * k * X) := by rw [hz]; simp only [Matrix.smul_mul]
    _ = z • (K' * h_step_23943 * X) := by rw [hK]
    _ = K' * ((O * h_step_23943) * X) := by rw [hz]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = K' * (O * (P * ι') * X) := by rw [h_step_55941]
    _ = K' * (P * (O * ι' * X)) := by
        rw [show P * (O * ι' * X) = O * (P * ι') * X by
          rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P O, h_step_25143]; simp only [Matrix.mul_assoc]]
end h_step_3899

section h_step_22686
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)

theorem of_complex_lem_440 (hε : ε ∈ aux_sym_5619 D.L ℂ) : AuxNs5773 D.L D₁.L b.J b.J' ε :=
  ⟨b.aux_sym_4775.1, b.aux_sym_4775.2.1, b.aux_sym_4775.2.2.1, b.aux_sym_4775.2.2.2.2.1, b.aux_sym_4775.2.2.2.2.2.1, b.aux_sym_4775.2.2.2.2.2.2, hε⟩

theorem complex_eq_of_ring_hom_lem_2 (σ : ℂ ≃+* ℂ) : b.J.map σ * b.J'.map σ * aux_sym_7081 ℂ b.ι = b.J.map σ := by
  have h1 := congrArg (fun M => M.map σ) b.aux_sym_4775.2.2.2.1
  simp only [eq_of_matrix_ring_hom_lem_14, complex_eq_of_matrix_ring_hom_lem] at h1
  exact h1

theorem complex_eq_of_ring_hom_lem_18 (hε : ε ∈ aux_sym_5619 D.L ℂ) (σ : ℂ ≃+* ℂ) : b.J'.map σ * aux_sym_7081 ℂ b.ι = ε.map σ := by
  have h := (of_complex_lem_440 b hε).aux_sym_8248 σ
  calc b.J'.map σ * aux_sym_7081 ℂ b.ι = (b.J'.map σ * (b.J.map σ * b.J'.map σ)) * aux_sym_7081 ℂ b.ι := by rw [h.aux_eq_lem_764]
    _ = b.J'.map σ * (b.J.map σ * b.J'.map σ * aux_sym_7081 ℂ b.ι) := by simp only [Matrix.mul_assoc]
    _ = ε.map σ := by rw [complex_eq_of_ring_hom_lem_2, h.a]

theorem complex_sum_eq_lem_63 : ∑ i, aux_sym_7081 ℂ (b.O i) * aux_sym_7081 ℂ b.ι * aux_sym_7081 ℂ (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, aux_sym_7081] at h2 ⊢
  push_cast at h2
  exact h2

theorem sum_eq_lem_651 (K : Type) [Field K] : ∑ i, aux_sym_7081 K (b.O i * b.ι) * aux_sym_7081 K (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → K)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, aux_sym_7081] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

theorem eq_zero_of_ring_hom_complex_lem_4 (ρ : ℂ ≃+* ℂ) : ∃ τ₀ ∈ b.s, aux_sym_9214 F ρ τ₀ ∧ (∀ t ∈ b.s, aux_sym_9214 F ρ t → t = τ₀) ∧ b.J.map ρ = b.J.map τ₀ ∧
    b.J'.map ρ = b.J'.map τ₀ ∧ ∀ τ ∈ b.s, τ ≠ τ₀ → b.J'.map ρ * b.J.map τ = 0 := by
  obtain ⟨τ₀, ⟨h0s, h_step_25672⟩, hu⟩ := (b.rat.2.2.2.2.1 ρ).2
  refine ⟨τ₀, h0s, h_step_25672, fun t ht ha => hu t ⟨ht, ha⟩, ?_, ?_, ?_⟩
  · ext i j; exact h_step_25672 _ (b.rat.1 i j)
  · ext i j; exact h_step_25672 _ (b.rat.2.1 i j)
  · intro τ hτ aux_sym_8036
    have hna : ¬ aux_sym_9214 F (τ.trans ρ.symm) (.refl ℂ) := fun h_step_30175 => aux_sym_8036 (hu τ ⟨hτ, fun z hz => by
      have := h_step_30175 z hz
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      rw [show ρ z = ρ (ρ.symm (τ z)) by rw [this], RingEquiv.apply_symm_apply]⟩)
    have h1 := congrArg (fun M => M.map ρ) ((b.rat.2.2.2.2.1 (τ.trans ρ.symm)).1 hna)
    simp only [eq_of_matrix_ring_hom_lem_14] at h1
    have e : (b.J.map (τ.trans ρ.symm)).map ρ = b.J.map τ := by ext; simp
    rw [e] at h1
    simpa using h1

theorem eq_zero_of_ring_hom_complex_lem_6 {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) : ∀ τ ∈ b.s, τ ≠ σ → b.J'.map σ * b.J.map τ = 0 := by
  obtain ⟨τ₀, _, -, hu, -, -, ho⟩ := eq_zero_of_ring_hom_complex_lem_4 b σ
  have e := hu σ hσ (fun _ _ => rfl)
  subst e
  exact ho
end h_step_22686

section ringHomComplexSumDef
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)

def ringHomComplexSumDef (kf : (ℂ ≃+* ℂ) → aux_sym_5046 D.n ℂ) : aux_sym_5046 D₁.n ℂ := ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ

include b in
theorem aux_lem_29104 : matrixComplexDef_135 F ε := fun i j => by
  rw [← b.aux_sym_4775.1, Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _ (b.rat.2.1 i r) (b.rat.1 r j)

variable (hε : ε ∈ aux_sym_5619 D.L ℂ)
include hε

theorem complex_eq_lem_718 (k : aux_sym_5046 D.n ℂ) (hk : ∀ T ∈ aux_sym_5619 D.L ℂ, k * T = T * k) : b.ext ℂ k = ringHomComplexSumDef b fun _ => k := by
  have hs : ∑ σ ∈ b.s, (b.J * b.J').map σ = 1 := b.rat.2.2.2.2.2
  have aux_sym_5201 : ∀ σ ∈ b.s, (b.J * b.J').map σ * b.ext ℂ k = b.J.map σ * k * b.J'.map σ := by
    intro σ _
    have h := (of_complex_lem_440 b hε).aux_sym_8248 σ
    have hP : (b.J * b.J').map σ = b.J.map σ * b.J'.map σ := eq_of_matrix_ring_hom_lem_14 _ _ _
    have hK : b.J.map σ * k * b.J'.map σ * b.J.map σ = b.J.map σ * k := by
      rw [Matrix.mul_assoc (b.J.map σ * k), h.a, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    have h_step_55941 := complex_eq_of_ring_hom_lem_2 b σ
    rw [hP]
    unfold aux_sym_7990.ext
    rw [Matrix.mul_sum]
    have term : ∀ i, b.J.map σ * b.J'.map σ * (aux_sym_7081 ℂ (b.O i * b.ι) * k * aux_sym_7081 ℂ (b.X i)) =
        b.J.map σ * k * b.J'.map σ * (b.J.map σ * b.J'.map σ * (aux_sym_7081 ℂ (b.O i) * aux_sym_7081 ℂ b.ι * aux_sym_7081 ℂ (b.X i))) := fun i => by
      obtain ⟨z, hz⟩ := h.e _ (aux_mem_lem_453 (b.one.2 i) ℂ)
      rw [eq_of_matrix_lem_243]
      exact eq_of_matrix_complex_lem_219 _ _ _ _ _ k _ z (aux_eq_lem_9671 D₁.mem h.d (aux_mem_lem_453 (b.one.2 i) ℂ)) h_step_55941 hz hK
    rw [Finset.sum_congr rfl fun i _ => term i, ← Matrix.mul_sum, ← Matrix.mul_sum, complex_sum_eq_lem_63, Matrix.mul_one,
      ← Matrix.mul_assoc, hK]
  calc b.ext ℂ k = (∑ σ ∈ b.s, (b.J * b.J').map σ) * b.ext ℂ k := by rw [hs, Matrix.one_mul]
    _ = ringHomComplexSumDef b (fun _ => k) := by rw [Matrix.sum_mul]; exact Finset.sum_congr rfl aux_sym_5201

variable (kf : (ℂ ≃+* ℂ) → aux_sym_5046 D.n ℂ)

theorem eq_of_ring_hom_complex_lem_21 {τ : ℂ ≃+* ℂ} (hτ : τ ∈ b.s) : ringHomComplexSumDef b kf * b.J.map τ = b.J.map τ * kf τ * ε.map τ := by
  unfold ringHomComplexSumDef
  rw [Matrix.sum_mul, Finset.sum_eq_single τ]
  · rw [Matrix.mul_assoc (b.J.map τ * kf τ), ((of_complex_lem_440 b hε).aux_sym_8248 τ).a]
  · intro σ hσ aux_sym_8036
    rw [Matrix.mul_assoc (b.J.map σ * kf σ), eq_zero_of_ring_hom_complex_lem_6 b hσ τ hτ (Ne.symm aux_sym_8036), Matrix.mul_zero]
  · intro h; exact absurd hτ h

theorem eq_of_ring_hom_complex_lem_71 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) (ρ : ℂ ≃+* ℂ) :
    ∃ τ₀ ∈ b.s, aux_sym_9214 F ρ τ₀ ∧ b.J'.map ρ * ringHomComplexSumDef b kf = kf τ₀ * b.J'.map ρ := by
  obtain ⟨τ₀, h0, ha, -, aux_sym_5952, hJ', ho⟩ := eq_zero_of_ring_hom_complex_lem_4 b ρ
  have h := (of_complex_lem_440 b hε).aux_sym_8248 τ₀
  have h_step_32970 : ε.map ρ = ε.map τ₀ := by ext i j; exact ha _ (aux_lem_29104 b i j)
  refine ⟨τ₀, h0, ha, ?_⟩
  unfold ringHomComplexSumDef
  rw [Matrix.mul_sum, Finset.sum_eq_single τ₀]
  · rw [hJ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.a, ← hk _ h0, Matrix.mul_assoc, h.c]
  · intro σ hσ aux_sym_8036
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho σ hσ aux_sym_8036, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd h0 h

theorem eq_of_ring_hom_complex_lem_100 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) :
    b.J'.map σ * ringHomComplexSumDef b kf = kf σ * b.J'.map σ := by
  obtain ⟨τ₀, h0, ha, e⟩ := eq_of_ring_hom_complex_lem_71 b hε kf hk σ
  obtain ⟨t, -, -, hu, -⟩ := eq_zero_of_ring_hom_complex_lem_4 b σ
  have e1 := hu σ hσ (fun _ _ => rfl)
  have e2 := hu τ₀ h0 ha
  rw [e, e2.trans e1.symm]

theorem eq_of_complex_lem_154 {T : aux_sym_5046 D₁.n ℂ} (hT : T ∈ aux_sym_5619 D₁.L ℂ) : T * ringHomComplexSumDef b kf = ringHomComplexSumDef b kf * T := by
  unfold ringHomComplexSumDef
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (of_complex_lem_440 b hε).aux_sym_8248 σ
  obtain ⟨z, hz⟩ := h.e T hT
  have hz' := h.e' D₁.mem hT hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.mul_assoc (b.J.map σ * kf σ) (b.J'.map σ) T, hz']
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem eq_of_ring_hom_complex_lem_88 (kf' : (ℂ ≃+* ℂ) → aux_sym_5046 D.n ℂ) (hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ) :
    ringHomComplexSumDef b kf * ringHomComplexSumDef b kf' = ringHomComplexSumDef b (fun σ => kf σ * kf' σ) := by
  calc ringHomComplexSumDef b kf * ringHomComplexSumDef b kf' = ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ * ringHomComplexSumDef b kf' := Matrix.sum_mul _ _ _
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (b.J'.map σ * ringHomComplexSumDef b kf') := by simp only [Matrix.mul_assoc]
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (kf' σ * b.J'.map σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [eq_of_ring_hom_complex_lem_100 b hε kf' hk' hσ]
    _ = ringHomComplexSumDef b (fun σ => kf σ * kf' σ) := by unfold ringHomComplexSumDef; simp only [Matrix.mul_assoc]

theorem complex_eq_lem_344 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ)
    (hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ) (y : aux_sym_3583 D₁.n ℂ) :
    ringHomComplexSumDef b kf * ad D₁.L ℂ y = ad D₁.L ℂ (ringHomComplexSumDef b kf *ᵥ y) * ringHomComplexSumDef b kf := by
  have hy : y = ∑ τ ∈ b.s, b.J.map τ *ᵥ (b.J'.map τ *ᵥ y) := by
    conv_lhs => rw [← Matrix.one_mulVec y, ← b.rat.2.2.2.2.2]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [eq_of_matrix_ring_hom_lem_14, ← Matrix.mulVec_mulVec]
  have one : ∀ τ ∈ b.s, ∀ a, ringHomComplexSumDef b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) =
      ad D₁.L ℂ (ringHomComplexSumDef b kf *ᵥ (b.J.map τ *ᵥ a)) * ringHomComplexSumDef b kf := by
    intro τ hτ a
    have h := (of_complex_lem_440 b hε).aux_sym_8248 τ
    have aux_sym_6589 : ringHomComplexSumDef b kf *ᵥ (b.J.map τ *ᵥ a) = b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, eq_of_ring_hom_complex_lem_21 b hε kf hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [aux_sym_6589]
    calc ringHomComplexSumDef b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) = b.J.map τ * kf τ * ε.map τ * ad D.L ℂ a * b.J'.map τ := by
          rw [h.f, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eq_of_ring_hom_complex_lem_21 b hε kf hτ]
      _ = b.J.map τ * (kf τ * ad D.L ℂ (ε.map τ *ᵥ a)) * b.J'.map τ := by
          simp only [aux_eq_lem_14860 D.L h.g, Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (kf τ * b.J'.map τ) := by
          rw [hH τ hτ]; simp only [Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (b.J'.map τ * ringHomComplexSumDef b kf) := by
          rw [eq_of_ring_hom_complex_lem_100 b hε kf hk hτ]
      _ = ad D₁.L ℂ (b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a))) * ringHomComplexSumDef b kf := by
          simp only [h.f, Matrix.mul_assoc]
  rw [hy, aux_sym_6671.L.sum_eq_of_finset_lem_161, Matrix.mulVec_sum, aux_sym_6671.L.sum_eq_of_finset_lem_161, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => one τ hτ _

theorem complex_eq_lem_458 (k : aux_sym_5046 D.n ℂ) (hk : ∀ T ∈ aux_sym_5619 D.L ℂ, k * T = T * k) :
    ringHomComplexSumDef b (fun _ => k) * aux_sym_7081 ℂ b.ι = aux_sym_7081 ℂ b.ι * k := by
  calc ringHomComplexSumDef b (fun _ => k) * aux_sym_7081 ℂ b.ι = ∑ σ ∈ b.s, b.J.map σ * k := by
        unfold ringHomComplexSumDef
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := (of_complex_lem_440 b hε).aux_sym_8248 σ
        rw [Matrix.mul_assoc (b.J.map σ * k), complex_eq_of_ring_hom_lem_18 b hε, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    _ = (∑ σ ∈ b.s, (b.J * b.J').map σ) * aux_sym_7081 ℂ b.ι * k := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [eq_of_matrix_ring_hom_lem_14, complex_eq_of_ring_hom_lem_2]
    _ = aux_sym_7081 ℂ b.ι * k := by rw [b.rat.2.2.2.2.2, Matrix.one_mul]
end ringHomComplexSumDef

section matrixComplexDef_171
variable {n n₁ : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ}
  {ε : aux_sym_5046 n ℂ}

def matrixComplexDef_171 (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ) (ε : aux_sym_5046 n ℂ) (k : aux_sym_5046 n₁ ℂ) : aux_sym_5046 n ℂ :=
  J' * k * J + (1 - ε)

theorem AuxNs5773.aux_sym_5952 (h : AuxNs5773 L L₁ J J' ε) : J * (1 - ε) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.b, sub_self]
theorem AuxNs5773.aux_sym_3155 (h : AuxNs5773 L L₁ J J' ε) : (1 - ε) * J' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.c, sub_self]
theorem AuxNs5773.aux_eq_lem_153 (h : AuxNs5773 L L₁ J J' ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h.aux_sym_2758, sub_self, sub_zero]
theorem AuxNs5773.aux_sym_1213 (h : AuxNs5773 L L₁ J J' ε) : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h.aux_sym_2758, sub_self]
theorem AuxNs5773.aux_sym_9943 (h : AuxNs5773 L L₁ J J' ε) : ∀ x, (1 - ε) * ad L ℂ x = ad L ℂ x * (1 - ε) := fun x => by
  rw [sub_mul, mul_sub, one_mul, mul_one, (h.g : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε) x]

variable (h : AuxNs5773 L L₁ J J' ε) {k : aux_sym_5046 n₁ ℂ} (aux_sym_10693 : k * (J * J') = (J * J') * k)
include h

include aux_sym_10693 in
theorem aux_eq_lem_8009 : J' * k = matrixComplexDef_171 J J' ε k * J' := by
  calc J' * k = J' * (J * J') * k := by rw [h.aux_eq_lem_764]
    _ = J' * (k * (J * J')) := by rw [aux_sym_10693]; simp only [Matrix.mul_assoc]
    _ = matrixComplexDef_171 J J' ε k * J' := by
        unfold matrixComplexDef_171
        rw [Matrix.add_mul, h.aux_sym_3155, add_zero]
        simp only [Matrix.mul_assoc]

theorem aux_eq_lem_2950 : matrixComplexDef_171 J J' ε k * (1 - ε) = 1 - ε := by
  unfold matrixComplexDef_171
  rw [add_mul, Matrix.mul_assoc (J' * k) J (1 - ε), h.aux_sym_5952, Matrix.mul_zero, zero_add, h.aux_eq_lem_153]

include aux_sym_10693 in
theorem eq_of_complex_lem_324 (k' : aux_sym_5046 n₁ ℂ) : matrixComplexDef_171 J J' ε k * matrixComplexDef_171 J J' ε k' = matrixComplexDef_171 J J' ε (k * k') := by
  unfold matrixComplexDef_171
  have e1 : J' * k * J * (J' * k' * J) = J' * (k * k') * J := by
    calc J' * k * J * (J' * k' * J) = J' * (k * (J * J')) * k' * J := by simp only [Matrix.mul_assoc]
      _ = J' * (J * J') * k * k' * J := by rw [aux_sym_10693]; simp only [Matrix.mul_assoc]
      _ = J' * (k * k') * J := by rw [h.aux_eq_lem_764]; simp only [Matrix.mul_assoc]
  have aux_sym_10234 : J' * k * J * (1 - ε) = 0 := by rw [Matrix.mul_assoc (J' * k) J, h.aux_sym_5952, Matrix.mul_zero]
  have hz2 : (1 - ε) * (J' * k' * J) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.aux_sym_3155, Matrix.zero_mul, Matrix.zero_mul]
  rw [add_mul, mul_add, mul_add, e1, aux_sym_10234, hz2, h.aux_eq_lem_153, add_zero, zero_add]

theorem aux_eq_lem_12378 : matrixComplexDef_171 J J' ε 1 = 1 := by
  unfold matrixComplexDef_171
  rw [Matrix.mul_one, h.a, add_sub_cancel]

include aux_sym_10693 in
theorem complex_eq_lem_467 (hH : ∀ a, k * ad L₁ ℂ a = ad L₁ ℂ (k *ᵥ a) * k) (a : aux_sym_3583 n ℂ) :
    matrixComplexDef_171 J J' ε k * ad L ℂ a = ad L ℂ (matrixComplexDef_171 J J' ε k *ᵥ a) * matrixComplexDef_171 J J' ε k := by
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have aux_sym_9943 : (1 - ε) ∈ aux_sym_5619 L ℂ := h.aux_sym_9943
  set b' := J' *ᵥ (k *ᵥ (J *ᵥ a)) with hb'
  have h_step_13826 : matrixComplexDef_171 J J' ε k *ᵥ a = b' + (1 - ε) *ᵥ a := by
    unfold matrixComplexDef_171
    rw [Matrix.add_mulVec, hb']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h_step_29992 : J *ᵥ b' = k *ᵥ (J *ᵥ a) := by
    have e : J * (J' * (k * J)) = k * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← aux_sym_10693, Matrix.mul_assoc, h.aux_eq_lem_7579]
    rw [hb']
    simp only [Matrix.mulVec_mulVec, e]
  have h_step_31990 : ε *ᵥ b' = b' := by
    rw [hb']
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.c]
  have h_step_41861 : ε * ad L ℂ b' = ad L ℂ b' := by rw [← aux_eq_lem_14860 L h.g, h_step_31990]
  have hAε : J * ad L ℂ a * ε = J * ad L ℂ a := by
    rw [Matrix.mul_assoc, ← hg a, ← Matrix.mul_assoc, h.b]
  have e1 : J * ad L ℂ b' * J' * k = k * J * ad L ℂ a * J' := by
    calc J * ad L ℂ b' * J' * k = ad L₁ ℂ (J *ᵥ b') * k := by rw [h.f]
      _ = ad L₁ ℂ (k *ᵥ (J *ᵥ a)) * k := by rw [h_step_29992]
      _ = k * ad L₁ ℂ (J *ᵥ a) := (hH _).symm
      _ = k * J * ad L ℂ a * J' := by rw [h.f]; simp only [Matrix.mul_assoc]
  have key : ad L ℂ b' * (J' * k * J) = J' * k * J * ad L ℂ a := by
    calc ad L ℂ b' * (J' * k * J) = ε * ad L ℂ b' * (J' * k * J) := by rw [h_step_41861]
      _ = J' * (J * ad L ℂ b' * J' * k) * J := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * (k * J * ad L ℂ a * J') * J := by rw [e1]
      _ = J' * k * (J * ad L ℂ a * ε) := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * k * J * ad L ℂ a := by rw [hAε]; simp only [Matrix.mul_assoc]
  have h_step_53993 : ad L ℂ b' * (1 - ε) = 0 := by
    calc ad L ℂ b' * (1 - ε) = ε * ad L ℂ b' * (1 - ε) := by rw [h_step_41861]
      _ = ad L ℂ b' * ε * (1 - ε) := by rw [hg b']
      _ = 0 := by rw [mul_assoc, h.aux_sym_1213, mul_zero]
  have aux_sym_9222 : (1 - ε) * ad L ℂ a * (J' * k * J) = 0 := by
    rw [h.aux_sym_9943 a, mul_assoc, ← Matrix.mul_assoc (1 - ε) (J' * k) J, ← Matrix.mul_assoc (1 - ε) J' k, h.aux_sym_3155,
      Matrix.zero_mul, Matrix.zero_mul, mul_zero]
  have aux_sym_8421 : (1 - ε) * ad L ℂ a * (1 - ε) = (1 - ε) * ad L ℂ a := by rw [h.aux_sym_9943 a, mul_assoc, h.aux_eq_lem_153]
  have h_step_14933 : ad L ℂ (matrixComplexDef_171 J J' ε k *ᵥ a) = ad L ℂ b' + (1 - ε) * ad L ℂ a := by
    rw [h_step_13826, aux_sym_6671.L.aux_sym_5935, aux_eq_lem_14860 L aux_sym_9943]
  rw [h_step_14933]
  show (J' * k * J + (1 - ε)) * ad L ℂ a = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε))
  calc (J' * k * J + (1 - ε)) * ad L ℂ a = J' * k * J * ad L ℂ a + (1 - ε) * ad L ℂ a := add_mul _ _ _
    _ = ad L ℂ b' * (J' * k * J) + ad L ℂ b' * (1 - ε) +
        ((1 - ε) * ad L ℂ a * (J' * k * J) + (1 - ε) * ad L ℂ a * (1 - ε)) := by
        rw [key, h_step_53993, aux_sym_9222, aux_sym_8421, add_zero, zero_add]
    _ = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε)) := by rw [add_mul, mul_add, mul_add]

theorem complex_eq_lem_323 {y₀ : aux_sym_3583 n ℝ} (hL : y₀ ∈ aux_sym_8060 L) {y₁ : aux_sym_3583 n₁ ℝ} (hL₁ : y₁ ∈ aux_sym_8060 L₁) {T : aux_sym_5046 n ℂ} (hT : T ∈ aux_sym_5619 L ℂ) :
    ∃ z : ℂ, T * ε = z • ε := by
  have h_step_9894 : T * ε = ε * T := aux_eq_lem_9671 hL hT h.g
  have hT' : ∀ x, T * ad L ℂ x = ad L ℂ x * T := hT
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hP : ∀ x, J * J' * ad L₁ ℂ x = ad L₁ ℂ x * (J * J') := h.d
  have h_step_8187 : (1 - J * J') ∈ aux_sym_5619 L₁ ℂ := fun x => by rw [sub_mul, mul_sub, one_mul, mul_one, hP x]
  have h_step_33389 : ∀ x, (1 - J * J') * ad L₁ ℂ x = ad L₁ ℂ x * (1 - J * J') := h_step_8187
  have aux_sym_7014 : J * T * J' * (1 - J * J') = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc (J * T) J' (J * J'), h.aux_eq_lem_764, sub_self]
  have aux_sym_619 : (1 - J * J') * (J * T * J') = 0 := by
    have e : J * J' * (J * T * J') = J * T * J' := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.aux_eq_lem_7579]
    rw [sub_mul, one_mul, e, sub_self]
  have hc : ∀ c, J * T * J' * (J * ad L ℂ c * J') = J * ad L ℂ c * J' * (J * T * J') := fun c => by
    calc J * T * J' * (J * ad L ℂ c * J') = J * (T * (ε * ad L ℂ c)) * J' := by
          rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J * (ad L ℂ c * (ε * T)) * J' := by
          rw [hg c, ← mul_assoc, hT' c, mul_assoc, ← h_step_9894, h_step_9894]
      _ = J * ad L ℂ c * J' * (J * T * J') := by rw [← h.a]; simp only [Matrix.mul_assoc]
  have hT₁ : J * T * J' ∈ aux_sym_5619 L₁ ℂ := by
    show ∀ y, J * T * J' * ad L₁ ℂ y = ad L₁ ℂ y * (J * T * J')
    intro y
    have hy : ad L₁ ℂ y = J * ad L ℂ (J' *ᵥ y) * J' + (1 - J * J') * ad L₁ ℂ y := by
      rw [← h.f, ← aux_eq_lem_14860 L₁ h_step_8187, ← aux_sym_6671.L.aux_sym_5935, Matrix.mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]
    rw [hy, mul_add, add_mul, hc, ← mul_assoc, aux_sym_7014, zero_mul, h_step_33389 y, mul_assoc, aux_sym_619, mul_zero]
  obtain ⟨z, hz⟩ := h.e _ hT₁
  refine ⟨z, ?_⟩
  have e2 : J' * (J * T * J' * J) = T * ε := by
    calc J' * (J * T * J' * J) = (J' * J) * T * (J' * J) := by simp only [Matrix.mul_assoc]
      _ = T * ε := by rw [h.a, ← h_step_9894, mul_assoc, h.aux_sym_2758]
  rw [← e2, hz, Matrix.mul_smul, h.a]

theorem eq_of_complex_lem_129 {y₀ : aux_sym_3583 n ℝ} (hL : y₀ ∈ aux_sym_8060 L) {y₁ : aux_sym_3583 n₁ ℝ} (hL₁ : y₁ ∈ aux_sym_8060 L₁) {T : aux_sym_5046 n ℂ} (hT : T ∈ aux_sym_5619 L ℂ) :
    T * matrixComplexDef_171 J J' ε k = matrixComplexDef_171 J J' ε k * T := by
  obtain ⟨z, hz⟩ := complex_eq_lem_323 h hL hL₁ hT
  have h_step_9894 : T * ε = ε * T := aux_eq_lem_9671 hL hT h.g
  have h_step_28332 : T * J' = z • J' := by rw [← h.c, ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  have aux_sym_10182 : J * T = z • J := by rw [← h.b, Matrix.mul_assoc, ← h_step_9894, hz, Matrix.mul_smul]
  unfold matrixComplexDef_171
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h_step_9894, ← Matrix.mul_assoc T (J' * k) J,
    ← Matrix.mul_assoc T J' k, h_step_28332, Matrix.mul_assoc (J' * k) J T, aux_sym_10182]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
end matrixComplexDef_171

section h_step_23379
variable {n : ℕ}

theorem aux_iff_lem_1806 {L : MatrixSumStruct n} {R : Type} [CommRing R] {g : aux_sym_5046 n R} :
    aux_sym_6671.L.aux_sym_10576 L g ↔ ∀ i, g * (L.c i).map (Int.cast : ℤ → R) = ad L R (g *ᵥ Pi.single i 1) * g := by
  constructor
  · intro h i
    have h' : ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g := h
    have := h' (Pi.single i 1)
    rwa [aux_eq_lem_1464] at this
  · intro h
    show ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
    intro x
    have e1 : x = ∑ i, x i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc g * ad L R x = g * ad L R (∑ i, x i • Pi.single i 1) := by rw [← e1]
      _ = ∑ i, x i • (g * (L.c i).map (Int.cast : ℤ → R)) := by
          rw [aux_sym_6671.L.sum_eq_of_finset_lem_161, Finset.mul_sum]; simp only [aux_sym_6671.L.aux_sym_8511, aux_eq_lem_1464, Matrix.mul_smul]
      _ = ∑ i, x i • (ad L R (g *ᵥ Pi.single i 1) * g) := by simp only [h]
      _ = ad L R (g *ᵥ ∑ i, x i • Pi.single i 1) * g := by
          rw [Matrix.mulVec_sum, aux_sym_6671.L.sum_eq_of_finset_lem_161, Finset.sum_mul]
          simp only [Matrix.mulVec_smul, aux_sym_6671.L.aux_sym_8511, Matrix.smul_mul]
      _ = ad L R (g *ᵥ x) * g := by rw [← e1]

theorem eq_of_ring_hom_complex_lem_101 {K : Type} [Field K] (κ : K →+* ℂ) (g : aux_sym_5046 n K) (i : Fin n) :
    (fun j => κ ((g *ᵥ Pi.single i 1) j)) = g.map κ *ᵥ Pi.single i 1 := by
  ext j
  rw [RingHom.map_mulVec]
  congr 1
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Pi.single_apply, hm]

theorem of_ring_hom_complex_lem_25 {L : MatrixSumStruct n} {K : Type} [Field K] (κ : K →+* ℂ) {g : aux_sym_5046 n K}
    (h : ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ) : aux_sym_6671.L.aux_sym_10576 L g := by
  rw [aux_iff_lem_1806]
  intro i
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), complex_eq_of_ring_hom_lem_22]
  have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e1, eq_of_ring_hom_complex_lem_101, ← aux_eq_lem_1464 L ℂ i]
  exact h _

theorem complex_eq_of_ring_hom_lem_24 {L : MatrixSumStruct n} {K : Type} [Field K] (κ : K →+* ℂ) {g : aux_sym_5046 n K} (h : aux_sym_6671.L.aux_sym_10576 L g) :
    ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ := by
  have hC : aux_sym_6671.L.aux_sym_10576 L (g.map κ) := by
    rw [aux_iff_lem_1806] at h ⊢
    intro i
    have h1 := congrArg (fun M => M.map κ) (h i)
    simp only [Matrix.map_mul (f := κ), complex_eq_of_ring_hom_lem_22] at h1
    have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
    rw [e1, eq_of_ring_hom_complex_lem_101] at h1
    exact h1
  exact hC

theorem eq_of_ring_hom_complex_lem_27 {L : MatrixSumStruct n} {K : Type} [Field K] (κ : K →+* ℂ) {g : aux_sym_5046 n K}
    (h : ∀ T ∈ aux_sym_5619 L ℂ, T * g.map κ = g.map κ * T) : ∀ T ∈ aux_sym_5619 L K, T * g = g * T := fun T hT =>
  Matrix.map_injective κ.injective (by simp only [Matrix.map_mul (f := κ)]; exact h _ (complex_mem_of_ring_hom_lem L κ hT))

theorem complex_eq_of_ring_hom_lem_13 (L : MatrixSumStruct n) (K : Type) [Field K] (κ : K →+* ℂ) {k : aux_sym_5046 n K}
    (hk : ∀ T ∈ aux_sym_5619 L K, T * k = k * T) : ∀ T ∈ aux_sym_5619 L ℂ, k.map κ * T = T * k.map κ := by
  haveI : CharZero K := RingHom.charZero κ
  intro T hT
  refine eq_of_complex_lem_84 L hT fun ω hω => ?_
  have h_step_36712 : ω.map (Rat.cast : ℚ → K) ∈ aux_sym_5619 L K := by
    rw [aux_iff_lem_1071] at hω ⊢
    intro i
    have h1 := congrArg (fun M => M.map (Rat.castHom K)) (hω i)
    simp only [Matrix.map_mul (f := Rat.castHom K)] at h1
    have e : ((L.c i).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (L.c i).map (Int.cast : ℤ → K) := by ext; simp
    rw [e] at h1
    exact h1
  have h1 := congrArg (fun M => M.map κ) (hk _ h_step_36712)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : (ω.map (Rat.cast : ℚ → K)).map κ = ω.map (Rat.cast : ℚ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1.symm

theorem aux_eq_lem_337 {L : MatrixSumStruct n} {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) :
    aux_sym_6671.L.aux_sym_10576 L (g : aux_sym_5046 n K) ∧ aux_sym_6671.L.aux_sym_10576 L ((g⁻¹ : GL (Fin n) K) : aux_sym_5046 n K) ∧ (∀ T ∈ aux_sym_5619 L K, T * (g : aux_sym_5046 n K) = g * T) ∧
      ∀ T ∈ aux_sym_5619 L K, T * ((g⁻¹ : GL (Fin n) K) : aux_sym_5046 n K) = (g⁻¹ : GL (Fin n) K) * T := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a1, a2⟩ := (Submonoid.mem_units_iff _ _).1 h1
  obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a1, a2, Submonoid.mem_centralizer_iff.1 c1, Submonoid.mem_centralizer_iff.1 c2⟩

theorem aux_mem_lem_1274 {L : MatrixSumStruct n} {K : Type} [Field K] (g : GL (Fin n) K) (a1 : aux_sym_6671.L.aux_sym_10576 L (g : aux_sym_5046 n K))
    (a2 : aux_sym_6671.L.aux_sym_10576 L ((g⁻¹ : GL (Fin n) K) : aux_sym_5046 n K)) (c1 : ∀ T ∈ aux_sym_5619 L K, T * (g : aux_sym_5046 n K) = g * T)
    (c2 : ∀ T ∈ aux_sym_5619 L K, T * ((g⁻¹ : GL (Fin n) K) : aux_sym_5046 n K) = (g⁻¹ : GL (Fin n) K) * T) : g ∈ G L K :=
  Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨a1, a2⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 c1, Submonoid.mem_centralizer_iff.2 c2⟩⟩
end h_step_23379

section auxDef_3062
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)

theorem complex_eq_of_ring_hom_lem_11 {K : Type} [Field K] (κ : K →+* ℂ) (k : aux_sym_5046 D.n K) : (b.ext K k).map κ = b.ext ℂ (k.map κ) := by
  ext p r
  simp only [aux_sym_7990.ext, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, aux_sym_7081, map_sum, map_mul, map_intCast]

theorem complex_eq_of_matrix_ring_hom_lem_2 {K : Type} [Field K] (κ : K →+* ℂ) {a c : Type} (A : Matrix a c ℤ) : (aux_sym_7081 K A).map κ = aux_sym_7081 ℂ A := by
  ext; simp [aux_sym_7081]

theorem aux_eq_lem_14475 (K : Type) [Field K] : b.ext K 1 = 1 := by
  unfold aux_sym_7990.ext
  simp only [Matrix.mul_one]
  exact sum_eq_lem_651 b K

variable (hε : ε ∈ aux_sym_5619 D.L ℂ) (K : Type) [Field K] (κ : K →+* ℂ)
include hε κ

theorem aux_eq_lem_3881 {k k' : aux_sym_5046 D.n K} (hk : ∀ T ∈ aux_sym_5619 D.L K, T * k = k * T) (hk' : ∀ T ∈ aux_sym_5619 D.L K, T * k' = k' * T) :
    b.ext K k * b.ext K k' = b.ext K (k * k') := by
  have c1 := complex_eq_of_ring_hom_lem_13 D.L K κ hk
  have c2 := complex_eq_of_ring_hom_lem_13 D.L K κ hk'
  have aux_sym_10146 : ∀ T ∈ aux_sym_5619 D.L ℂ, (k.map κ * k'.map κ) * T = T * (k.map κ * k'.map κ) := fun T hT => by
    rw [mul_assoc, c2 T hT, ← mul_assoc, c1 T hT, mul_assoc]
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), complex_eq_of_ring_hom_lem_11]
  rw [complex_eq_lem_718 b hε _ c1, complex_eq_lem_718 b hε _ c2, complex_eq_lem_718 b hε _ aux_sym_10146,
    eq_of_ring_hom_complex_lem_88 b hε _ _ (fun σ _ => c2 _ ((of_complex_lem_440 b hε).aux_sym_8248 σ).g)]

theorem aux_lem_24249 {k : aux_sym_5046 D.n K} (hk : ∀ T ∈ aux_sym_5619 D.L K, T * k = k * T) (hH : aux_sym_6671.L.aux_sym_10576 D.L k) :
    aux_sym_6671.L.aux_sym_10576 D₁.L (b.ext K k) :=
  of_ring_hom_complex_lem_25 κ (fun y => by
    have c1 := complex_eq_of_ring_hom_lem_13 D.L K κ hk
    rw [complex_eq_of_ring_hom_lem_11, complex_eq_lem_718 b hε _ c1]
    exact complex_eq_lem_344 b hε _ (fun σ _ => c1 _ ((of_complex_lem_440 b hε).aux_sym_8248 σ).g) (fun σ _ => complex_eq_of_ring_hom_lem_24 κ hH) y)

theorem aux_eq_lem_10762 {k : aux_sym_5046 D.n K} (hk : ∀ T ∈ aux_sym_5619 D.L K, T * k = k * T) :
    ∀ T ∈ aux_sym_5619 D₁.L K, T * b.ext K k = b.ext K k * T :=
  eq_of_ring_hom_complex_lem_27 κ (fun T hT => by
    rw [complex_eq_of_ring_hom_lem_11, complex_eq_lem_718 b hε _ (complex_eq_of_ring_hom_lem_13 D.L K κ hk)]
    exact eq_of_complex_lem_154 b hε _ hT)

theorem aux_eq_lem_1490 {k : aux_sym_5046 D.n K} (hk : ∀ T ∈ aux_sym_5619 D.L K, T * k = k * T) :
    b.ext K k * aux_sym_7081 K b.ι = aux_sym_7081 K b.ι * k := by
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), complex_eq_of_ring_hom_lem_11, complex_eq_of_matrix_ring_hom_lem_2]
  rw [complex_eq_lem_718 b hε _ (complex_eq_of_ring_hom_lem_13 D.L K κ hk)]
  exact complex_eq_lem_458 b hε _ (complex_eq_of_ring_hom_lem_13 D.L K κ hk)

theorem eq_of_ring_hom_complex_lem_42 {k : aux_sym_5046 D.n K} (hk : ∀ T ∈ aux_sym_5619 D.L K, T * k = k * T) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (b.ext K k).map κ = k.map κ * b.J'.map σ := by
  have c1 := complex_eq_of_ring_hom_lem_13 D.L K κ hk
  rw [complex_eq_of_ring_hom_lem_11, complex_eq_lem_718 b hε _ c1]
  obtain ⟨τ₀, -, -, e⟩ := eq_of_ring_hom_complex_lem_71 b hε (fun _ => k.map κ) (fun σ _ => c1 _ ((of_complex_lem_440 b hε).aux_sym_8248 σ).g) σ
  exact e

def auxDef_3062 : G D.L K →* G D₁.L K where
  toFun k := ⟨⟨b.ext K k.1.1, b.ext K (k⁻¹).1.1,
      by
        have e : k.1.1 * (k⁻¹).1.1 = 1 := k.1.mul_inv
        rw [aux_eq_lem_3881 b hε K κ (aux_eq_lem_337 k.2).2.2.1 (aux_eq_lem_337 k⁻¹.2).2.2.1, e, aux_eq_lem_14475],
      by
        have e : (k⁻¹).1.1 * k.1.1 = 1 := k.1.inv_mul
        rw [aux_eq_lem_3881 b hε K κ (aux_eq_lem_337 k⁻¹.2).2.2.1 (aux_eq_lem_337 k.2).2.2.1, e, aux_eq_lem_14475]⟩,
    aux_mem_lem_1274 _ (aux_lem_24249 b hε K κ (aux_eq_lem_337 k.2).2.2.1 (aux_eq_lem_337 k.2).1)
      (aux_lem_24249 b hε K κ (aux_eq_lem_337 k⁻¹.2).2.2.1 (aux_eq_lem_337 k⁻¹.2).1)
      (aux_eq_lem_10762 b hε K κ (aux_eq_lem_337 k.2).2.2.1) (aux_eq_lem_10762 b hε K κ (aux_eq_lem_337 k⁻¹.2).2.2.1)⟩
  map_one' := Subtype.ext (Units.ext (aux_eq_lem_14475 b K))
  map_mul' k k' := Subtype.ext (Units.ext (aux_eq_lem_3881 b hε K κ (aux_eq_lem_337 k.2).2.2.1 (aux_eq_lem_337 k'.2).2.2.1).symm)

theorem ring_hom_complex_eq_lem_15 : ∃ Φ : G D.L K →* G D₁.L K, ∀ k, (Φ k).1.1 = b.ext K k.1.1 ∧
    (Φ k).1.1 * aux_sym_7081 K b.ι = aux_sym_7081 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ :=
  ⟨auxDef_3062 b hε K κ, fun k => ⟨rfl, aux_eq_lem_1490 b hε K κ (aux_eq_lem_337 k.2).2.2.1,
    fun σ => eq_of_ring_hom_complex_lem_42 b hε K κ (aux_eq_lem_337 k.2).2.2.1 σ⟩⟩
end auxDef_3062

section h_step_38739
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q) (hε : ε ∈ aux_sym_5619 D.L ℂ)
include hε

theorem complex_eq_of_ring_hom_lem_12 (σ : ℂ ≃+* ℂ) (k : GL (Fin D₁.n) ℂ) (hk : k ∈ G D₁.L ℂ) : ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ := by
  have h := (of_complex_lem_440 b hε).aux_sym_8248 σ
  obtain ⟨a1, a2, c1, c2⟩ := aux_eq_lem_337 hk
  have aux_sym_10693 : (k : aux_sym_5046 D₁.n ℂ) * (b.J.map σ * b.J'.map σ) = (b.J.map σ * b.J'.map σ) * (k : aux_sym_5046 D₁.n ℂ) :=
    (c1 _ h.d).symm
  have hkP' : ((k⁻¹ : GL (Fin D₁.n) ℂ) : aux_sym_5046 D₁.n ℂ) * (b.J.map σ * b.J'.map σ) =
      (b.J.map σ * b.J'.map σ) * ((k⁻¹ : GL (Fin D₁.n) ℂ) : aux_sym_5046 D₁.n ℂ) := (c2 _ h.d).symm
  let k₀ : GL (Fin D.n) ℂ := ⟨matrixComplexDef_171 (b.J.map σ) (b.J'.map σ) (ε.map σ) (k : aux_sym_5046 D₁.n ℂ),
    matrixComplexDef_171 (b.J.map σ) (b.J'.map σ) (ε.map σ) ((k⁻¹ : GL (Fin D₁.n) ℂ) : aux_sym_5046 D₁.n ℂ),
    by rw [eq_of_complex_lem_324 h aux_sym_10693, k.mul_inv, aux_eq_lem_12378 h],
    by rw [eq_of_complex_lem_324 h hkP', k.inv_mul, aux_eq_lem_12378 h]⟩
  refine ⟨k₀, aux_mem_lem_1274 _ (fun a => complex_eq_lem_467 h aux_sym_10693 a1 a) (fun a => complex_eq_lem_467 h hkP' a2 a)
    (fun T hT => eq_of_complex_lem_129 h D.mem D₁.mem hT) (fun T hT => eq_of_complex_lem_129 h D.mem D₁.mem hT), aux_eq_lem_8009 h aux_sym_10693, aux_eq_lem_2950 h⟩
end h_step_38739

section complex_eq_of_ring_hom_lem_14
open IntermediateField

theorem ring_hom_alg_hom_eq_lem_24 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (e : Algebra.adjoin A (Set.range ((↑) : t → ℂ)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → ℂ))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s, σ (algebraMap _ ℂ s) = algebraMap _ ℂ (e s) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

theorem ring_hom_alg_hom_eq_lem_46 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (α : A ≃+* A) : ∃ σ : ℂ ≃+* ℂ, ∀ a : A, σ (algebraMap A ℂ a) = algebraMap A ℂ (α a) := by
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv (↥t) α)).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := ring_hom_alg_hom_eq_lem_24 ht e
  refine ⟨σ, fun a => ?_⟩
  have h1 := hσ (algebraMap A _ a)
  have e1 : e (algebraMap A _ a) = algebraMap A _ (α a) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    try rfl
  rw [e1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

theorem mvpoly_alg_hom_eq_lem_29 {ι : Type} (A : Type) [CommRing A] (i₀ : ι) :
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

theorem ring_hom_complex_eq_lem_12 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    {z : ℂ} (hz : z ∈ t) : ∃ σ : ℂ ≃+* ℂ, σ z = z + 1 := by
  obtain ⟨φ, hφ⟩ := mvpoly_alg_hom_eq_lem_29 (ι := t) A ⟨z, hz⟩
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans φ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := ring_hom_alg_hom_eq_lem_24 ht e
  refine ⟨σ, ?_⟩
  have hX : algebraMap _ ℂ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = z := by
    rw [ht.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have h1 := hσ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩))
  have e1 : e (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩ + 1) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hφ]
  rw [e1, hX] at h1
  simpa only [map_add, map_one, hX] using h1

theorem ring_hom_complex_ne_lem {z : ℂ} (hz : IsAlgebraic ℚ z) (hr : ∀ r : ℚ, (r : ℂ) ≠ z) :
    ∃ α : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ,
      α ⟨z, mem_algebraicClosure_iff.2 hz⟩ ≠ ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
  classical
  set A := algebraicClosure ℚ ℂ
  set a : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have h_step_14816 : IsIntegral ℚ z := hz.isIntegral
  have hm : minpoly ℚ a = minpoly ℚ z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ A ℂ) (algebraMap A ℂ).injective a).symm
  have aux_sym_8921 : 2 ≤ (minpoly ℚ z).natDegree := by
    have h1 := minpoly.natDegree_pos h_step_14816
    have h2 : (minpoly ℚ z).natDegree ≠ 1 := fun h => by
      obtain ⟨r, hr'⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hr r (by rw [← hr']; simp)
    omega
  have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible h_step_14816).separable
  have h_step_42239 : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep h_step_42239
  have h_step_29615 : z ∈ (minpoly ℚ z).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero h_step_14816, minpoly.aeval ℚ z⟩
  obtain ⟨⟨z', hz'⟩, aux_sym_8036⟩ := Fintype.exists_ne_of_one_lt_card
    (by convert (show 1 < Fintype.card ↥((minpoly ℚ z).rootSet ℂ) by rw [hcard]; omega))
    (⟨z, h_step_29615⟩ : ↥((minpoly ℚ z).rootSet ℂ))
  have hne' : z' ≠ z := fun h => aux_sym_8036 (Subtype.ext h)
  rw [Polynomial.mem_rootSet] at hz'
  have h_step_33817 : IsAlgebraic ℚ z' := ⟨minpoly ℚ z, hz'.1, hz'.2⟩
  set a' : A := ⟨z', mem_algebraicClosure_iff.2 h_step_33817⟩
  have h_step_16989 : a' ∈ (minpoly ℚ a).aroots A := by
    rw [hm, Polynomial.mem_aroots]
    refine ⟨hz'.1, ?_⟩
    apply (algebraMap A ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hz'.2
  let ϕ : ℚ⟮a⟯ →ₐ[ℚ] A := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨a', h_step_16989⟩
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

theorem complex_eq_of_ring_hom_lem_14 (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, (r : ℂ) = z := by
  by_contra hr
  push_neg at hr
  by_cases halg : IsAlgebraic ℚ z
  · obtain ⟨α, hα⟩ := ring_hom_complex_ne_lem halg hr
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
    obtain ⟨σ, hσ⟩ := ring_hom_alg_hom_eq_lem_46 ht α
    have h1 := hσ ⟨z, mem_algebraicClosure_iff.2 halg⟩
    have e0 : algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, mem_algebraicClosure_iff.2 halg⟩ = z := rfl
    rw [e0, hz] at h1
    exact hα (Subtype.ext h1.symm)
  · have hT : Transcendental (algebraicClosure ℚ ℂ) z := Transcendental.algebraicClosure halg
    have hs : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (R := algebraicClosure ℚ ℂ)
        (x := fun i : ({z} : Set ℂ) => id (i : ℂ)) ⟨z, rfl⟩).2 hT
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_lem_12 ht (hzt rfl)
    rw [hz] at hσ
    have h1 : (1 : ℂ) = 0 := by linear_combination -hσ
    exact one_ne_zero h1
end complex_eq_of_ring_hom_lem_14

section h_step_41814
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)

noncomputable def ringHomComplexDef_36 (ρ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := Classical.choose (eq_zero_of_ring_hom_complex_lem_4 b ρ)

theorem eq_of_ring_hom_complex_lem_23 (ρ : ℂ ≃+* ℂ) : ringHomComplexDef_36 b ρ ∈ b.s ∧ aux_sym_9214 F ρ (ringHomComplexDef_36 b ρ) ∧ ∀ t ∈ b.s, aux_sym_9214 F ρ t → t = ringHomComplexDef_36 b ρ :=
  have h := Classical.choose_spec (eq_zero_of_ring_hom_complex_lem_4 b ρ)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem sum_eq_of_ring_hom_complex_lem (M : aux_sym_5046 D₁.n ℂ) (hM : matrixComplexDef_135 F M) (τ : ℂ ≃+* ℂ) :
    (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map σ := by
  have e1 : (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map (σ.trans τ) := by
    ext p r; simp [Matrix.sum_apply, map_sum]
  rw [e1]
  refine Finset.sum_nbij' (fun σ => ringHomComplexDef_36 b (σ.trans τ)) (fun σ => ringHomComplexDef_36 b (σ.trans τ.symm))
    (fun σ _ => (eq_of_ring_hom_complex_lem_23 b _).1) (fun σ _ => (eq_of_ring_hom_complex_lem_23 b _).1) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := eq_of_ring_hom_complex_lem_23 b (σ.trans τ)
    obtain ⟨-, -, hu⟩ := eq_of_ring_hom_complex_lem_23 b ((ringHomComplexDef_36 b (σ.trans τ)).trans τ.symm)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := eq_of_ring_hom_complex_lem_23 b (σ.trans τ.symm)
    obtain ⟨-, -, hu⟩ := eq_of_ring_hom_complex_lem_23 b ((ringHomComplexDef_36 b (σ.trans τ.symm)).trans τ)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ _
    obtain ⟨-, ha, -⟩ := eq_of_ring_hom_complex_lem_23 b (σ.trans τ)
    ext p r
    exact ha _ (hM p r)

theorem of_complex_lem_322 {A₀ : aux_sym_5046 D.n ℂ} (hA : matrixComplexDef_135 F A₀) : matrixComplexDef_135 F (b.J * A₀ * b.J') := fun i j => by
  simp only [Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _
    (IntermediateField.sum_mem _ fun t _ => IntermediateField.mul_mem _ (b.rat.1 i t) (hA t r)) (b.rat.2.1 r j)

theorem sum_eq_of_complex_lem_76 (A₀ : aux_sym_5046 D.n ℂ) : ringHomComplexSumDef b (fun σ => A₀.map σ) = ∑ σ ∈ b.s, (b.J * A₀ * b.J').map σ := by
  unfold ringHomComplexSumDef; simp only [eq_of_matrix_ring_hom_lem_14]

theorem aux_eq_lem_3558 : ringHomComplexSumDef b (fun _ => 1) = 1 := by
  unfold ringHomComplexSumDef
  rw [← b.rat.2.2.2.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_one, eq_of_matrix_ring_hom_lem_14]

theorem complex_eq_of_ring_hom_lem_4 {n : ℕ} (Y : aux_sym_5046 n ℂ) (hY : ∀ τ : ℂ ≃+* ℂ, Y.map τ = Y) :
    ∃ h_step_35280 : aux_sym_5046 n ℚ, h_step_35280.map (Rat.cast : ℚ → ℂ) = Y := by
  choose f hf using fun p r => complex_eq_of_ring_hom_lem_14 (Y p r) (fun τ => congrFun (congrFun (hY τ) p) r)
  exact ⟨Matrix.of f, by ext p r; exact hf p r⟩

variable (hε : ε ∈ aux_sym_5619 D.L ℂ)
include hε

theorem exists_of_complex_lem_21 (A₀ : GL (Fin D.n) ℂ) (hA₀ : A₀ ∈ G D.L ℂ) (hF : matrixComplexDef_135 F A₀.1) : ∃ A, b.aux_sym_10408 A A₀.1 := by
  obtain ⟨a1, a2, c1, c2⟩ := aux_eq_lem_337 hA₀
  set kf : (ℂ ≃+* ℂ) → aux_sym_5046 D.n ℂ := fun σ => A₀.1.map σ with hkf
  set kf' : (ℂ ≃+* ℂ) → aux_sym_5046 D.n ℂ := fun σ => (A₀⁻¹ : GL (Fin D.n) ℂ).1.map σ with h_step_3461
  have hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c1 ε hε)
    simp only [eq_of_matrix_ring_hom_lem_14] at this
    exact this.symm
  have hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c2 ε hε)
    simp only [eq_of_matrix_ring_hom_lem_14] at this
    exact this.symm
  have hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ := fun σ _ =>
    complex_eq_of_ring_hom_lem_24 (σ : ℂ →+* ℂ) a1
  have hY : ∀ τ : ℂ ≃+* ℂ, (ringHomComplexSumDef b kf).map τ = ringHomComplexSumDef b kf := fun τ => by
    rw [hkf, sum_eq_of_complex_lem_76]; exact sum_eq_of_ring_hom_complex_lem b _ (of_complex_lem_322 b hF) τ
  obtain ⟨h_step_35280, h_step_9267⟩ := complex_eq_of_ring_hom_lem_4 _ hY
  have h_step_18468 : h_step_35280.map (Rat.castHom ℂ) = ringHomComplexSumDef b kf := h_step_9267
  have h_step_16517 : ringHomComplexSumDef b kf * ringHomComplexSumDef b kf' = 1 := by
    rw [eq_of_ring_hom_complex_lem_88 b hε kf kf' hk']
    have e : (fun σ => kf σ * kf' σ) = fun _ => (1 : aux_sym_5046 D.n ℂ) := by
      funext σ
      rw [hkf, h_step_3461]
      simp only
      rw [← eq_of_matrix_ring_hom_lem_14, show (A₀ : aux_sym_5046 D.n ℂ) * (A₀⁻¹ : GL (Fin D.n) ℂ) = 1 from A₀.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [e, aux_eq_lem_3558]
  have aux_sym_6395 : IsUnit h_step_35280.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det h_step_16517
    have hd : (h_step_35280.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) h_step_35280.det := (RingHom.map_det (Rat.castHom ℂ) h_step_35280).symm
    rw [Matrix.det_mul, Matrix.det_one, ← h_step_18468, hd, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_22721 : aux_sym_6671.L.aux_sym_10576 D₁.L h_step_35280 := of_ring_hom_complex_lem_25 (Rat.castHom ℂ) (fun y => by
    rw [h_step_18468]; exact complex_eq_lem_344 b hε kf hk hH y)
  have aux_sym_4296 : ∀ T ∈ aux_sym_5619 D₁.L ℚ, T * h_step_35280 = h_step_35280 * T := eq_of_ring_hom_complex_lem_27 (Rat.castHom ℂ) (fun T hT => by
    rw [h_step_18468]; exact eq_of_complex_lem_154 b hε kf hT)
  refine ⟨Matrix.nonsingInvUnit h_step_35280 aux_sym_6395, aux_mem_lem_1274 _ h_step_22721 (aux_sym_6671.L.aux_sym_10576.aux_decl_130 h_step_22721 (Matrix.mul_nonsing_inv h_step_35280 aux_sym_6395)) aux_sym_4296
    (fun T hT => ?_), ?_⟩
  · show T * h_step_35280⁻¹ = h_step_35280⁻¹ * T
    calc T * h_step_35280⁻¹ = h_step_35280⁻¹ * (h_step_35280 * T) * h_step_35280⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ aux_sym_6395, one_mul]
      _ = h_step_35280⁻¹ * (T * h_step_35280) * h_step_35280⁻¹ := by rw [aux_sym_4296 T   hT]
      _ = h_step_35280⁻¹ * T := by rw [mul_assoc, mul_assoc,               Matrix.mul_nonsing_inv _ aux_sym_6395, mul_one]
  · show b.J' * h_step_35280.map (Rat.cast : ℚ → ℂ) = A₀.1 * b.J'
    rw [h_step_9267]
    obtain ⟨τ₀, -, ha, e⟩ := eq_of_ring_hom_complex_lem_71 b hε kf hk (RingEquiv.refl ℂ)
    have e1 : b.J'.map (RingEquiv.refl ℂ) = b.J' := by ext; simp
    have e2 : kf τ₀ = A₀.1 := by ext i j; exact (ha _ (hF i j)).symm
    rw [e1, e2] at e
    exact e
end h_step_41814

theorem aux_lem_1774 : auxDef_10730 := by
  unfold auxDef_10730 auxDef_9744
  intro D D₁ F ε q b hε
  exact ⟨fun K _ κ => ring_hom_complex_eq_lem_15 b hε K κ, fun A₀ hA₀ hF => exists_of_complex_lem_21 b hε A₀ hA₀ hF,
    fun σ k hk => complex_eq_of_ring_hom_lem_12 b hε σ k hk⟩

end aux_sym_6671.aux_sym_6929
