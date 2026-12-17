import Proofs.Matrix.MatrixDetFinrankLe
import Mathlib.Analysis.Complex.Cardinality

namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem matrix_eq_lem_22 (he : e * e = e) :
    ∃ (r : ℕ) (A : Matrix (Fin r) κ ℤ) (B : Matrix κ (Fin r) ℤ), B * A = e ∧ A * B = 1 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range e.mulVecLin)
  let a : (κ → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.rangeRestrict
  let c : (Fin r → ℤ) →ₗ[ℤ] (κ → ℤ) := (LinearMap.range e.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : c ∘ₗ a = Matrix.toLin' e := by
      refine LinearMap.ext fun x => ?_
      simp [a, c, Matrix.toLin'_apply]
    rw [this, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have : e.mulVecLin.rangeRestrict (c x) = b.equivFun.symm x := by
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      refine Subtype.ext ?_
      change e *ᵥ (b.equivFun.symm x).1 = _
      rw [← hy, mulVecLin_apply, mulVec_mulVec, he]
    change b.equivFun (e.mulVecLin.rangeRestrict (c x)) = x
    rw [this, LinearEquiv.apply_symm_apply]

theorem aux_iff_lem_123 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ auxDef_170 Ω ↔ ∃ m : Fin g ⊕ Fin g → ℤ, matrixComplexDef_84 Ω *ᵥ (fun i => (m i : ℂ)) = z := Iff.rfl

omit [DecidableEq κ] in
theorem AuxNs5872.aux_lem_114 {P : Matrix (Fin g) κ ℂ} (p : AuxNs5872 P j) {ι : Type} {X Y : Matrix κ ι ℝ}
    (h : P * X.map ((↑) : ℝ → ℂ) = P * Y.map ((↑) : ℝ → ℂ)) : X = Y := by
  ext a b
  refine congrFun (p.2.1 (a₁ := fun i => X i b) (a₂ := fun i => Y i b) ?_) a
  funext c
  exact congrFun (congrFun h c) b

theorem AuxNs5872.aux_eq_lem_225 {P : Matrix (Fin g) κ ℂ} (p : AuxNs5872 P j) : j * j = -1 := by
  refine p.aux_lem_114 ?_
  have h1 : (j * j).map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * j.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : (-1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = -1 := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [h1, h2, ← Matrix.mul_assoc, p.1, Matrix.smul_mul, p.1, smul_smul]
  simp

theorem eq_of_matrix_complex_lem_80 {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {T : Matrix (Fin g) (Fin g) ℂ} (h : ∀ z, T *ᵥ z - z ∈ Λ) : T = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun z => ?_
  by_contra hz
  rw [one_mulVec, ← sub_eq_zero] at hz
  have inj : Function.Injective fun s : ℂ => s • (T *ᵥ z - z) := smul_left_injective ℂ hz
  have : (Set.univ : Set ℂ).Countable := by
    refine (c.preimage_of_injOn (f := fun s : ℂ => s • (T *ᵥ z - z)) inj.injOn).mono fun s _ => ?_
    have := h (s • z)
    rwa [mulVec_smul, ← smul_sub] at this
  exact not_countable_complex this

theorem eq_of_matrix_complex_lem_294 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (H : ∀ z, Q *ᵥ M *ᵥ z - z ∈ Λ) : Q * M = 1 :=
  eq_of_matrix_complex_lem_80 c fun z => mulVec_mulVec z Q M ▸ H z

section h_step_44663

variable {α β γ : Type} [Fintype β]

theorem aux_eq_lem_6163 (R : Type) [Ring R] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
    (X * Y).map ((↑) : ℤ → R) = X.map ((↑) : ℤ → R) * Y.map ((↑) : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem eq_of_matrix_lem_157 (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype β] in
theorem complex_eq_of_matrix_lem_69 (X : Matrix α β ℤ) : (X.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = X.map (↑) := by
  ext; simp

theorem complex_eq_of_matrix_lem_62 (X : Matrix α β ℤ) (x : β → ℝ) :
    X.map ((↑) : ℤ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

theorem eq_of_matrix_lem_692 (R : Type) [Ring R] (X : Matrix α β ℤ) (x : β → ℤ) :
    X.map ((↑) : ℤ → R) *ᵥ ((↑) ∘ x) = (↑) ∘ (X *ᵥ x) := by
  ext; simp [mulVec, dotProduct]

end h_step_44663

theorem AuxNs5872.of_matrix_complex_lem_43 {P : Matrix (Fin g) κ ℂ} {Λ : AddSubgroup (Fin g → ℂ)} (p : AuxNs5872 P j)
    (alt : Eᵀ = -E) (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) (aux_sym_5846 : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, P *ᵥ ((↑) ∘ m) = z)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    AuxNs5040 Λ k := by
  obtain ⟨Ω, M, C, h_step_54887, hM, hP, hE⟩ := matrix_det_ne_zero_lem_33 p alt pos
  have inj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM))
  refine ⟨Ω, M, h_step_54887, hM, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨m, hm⟩ := (aux_sym_5846 _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_692] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := aux_iff_lem_123.1 hz
    obtain ⟨x, hx⟩ := p.2.2 (M *ᵥ matrixComplexDef_84 Ω *ᵥ fun i => (m i : ℂ))
    obtain ⟨j', p', -⟩ := exists_of_matrix_complex_lem_16 h_step_54887
    have hx' : P *ᵥ (fun i => (x i : ℂ)) = M *ᵥ matrixComplexDef_84 Ω *ᵥ fun i => (m i : ℂ) := hx
    have hC : C.map ((↑) : ℤ → ℝ) *ᵥ x = (↑) ∘ m := by
      rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_62] at hx'
      refine p'.2.1 ?_
      simpa using inj hx'
    obtain ⟨w, hw⟩ := ker x ((Cᵀ * -J (Fin g) ℤ) *ᵥ m) (by
      rw [← hE, aux_eq_lem_6163, ← mulVec_mulVec x, hC, eq_of_matrix_lem_692])
    refine (aux_sym_5846 _).2 ⟨w, ?_⟩
    rw [← hx', ← mulVec_smul]
    congr 1
    funext i
    have := congrFun hw i
    simp only [Pi.smul_apply, nsmul_eq_mul, Function.comp_apply] at this ⊢
    exact_mod_cast this.symm

theorem AuxNs5872.complex_eq_of_matrix_lem_6 {Ω T : Matrix (Fin g) (Fin g) ℂ} {j} (p : AuxNs5872 (matrixComplexDef_84 Ω) j)
    (hT : ∀ z ∈ auxDef_170 Ω, T *ᵥ z ∈ auxDef_170 Ω) :
    ∃ e ∈ matrixSubringComapDef j, matrixComplexDef_84 Ω * e.map ((↑) : ℤ → ℂ) = T * matrixComplexDef_84 Ω := by
  choose m hm using fun a => aux_iff_lem_123.1 (hT _ (aux_iff_lem_123.2 ⟨Pi.single a 1, rfl⟩))
  have he : matrixComplexDef_84 Ω * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * matrixComplexDef_84 Ω := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  generalize (Matrix.of fun a b => m b a) = e at he
  refine ⟨e, Subring.mem_comap.2 (Subring.mem_centralizer_iff.2 fun x hx => ?_), he⟩
  obtain rfl : j = x := hx.symm
  change j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j
  refine p.aux_lem_114 ?_
  rw [eq_of_matrix_lem_157, eq_of_matrix_lem_157, complex_eq_of_matrix_lem_69, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem aux_lem_875 (sq : j * j = -1) (k₀ : k ≠ 0) (aux_sym_1035 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
  refine aux_sym_1035.posDef_iff_isUnit.2 (IsUnit.mul ?_ (mulVec_injective_iff_isUnit.1 ?_))
  · rw [isUnit_transpose]
    exact isUnit_of_mul_isUnit_left (sq ▸ isUnit_one.neg)
  · refine (injective_iff_map_eq_zero (E.map ((↑) : ℤ → ℝ)).mulVecLin).2 fun x hx => ?_
    funext i
    by_contra hi
    have hi' : x i ≠ 0 := hi
    have k' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    obtain ⟨z, hz⟩ := ker ((2 * k * x i)⁻¹ • x) 0 (by
      rw [mulVec_smul, ← mulVecLin_apply, hx]; ext; simp)
    have h := congrFun hz i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Function.comp_apply] at h
    have : (1 : ℝ) = 2 * z i := by rw [← h]; field_simp
    have : (1 : ℤ) = 2 * z i := by exact_mod_cast this
    omega

theorem of_matrix_complex_lem_68 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (h_step_43046 : Q * M = 1)
    (hQ : ∀ z ∈ auxDef_170 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ auxDef_170 Ω) {j}
    (p : AuxNs5872 (matrixComplexDef_84 Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ matrixSubringComapDef j, e * e = e → matrixDef_146 j e k) : AuxNs5040 Λ k := by
  obtain ⟨e, aux_sym_2758, he⟩ := p.complex_eq_of_matrix_lem_6 (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := matrixComplexDef_84 Ω with hP
  have h_step_53775 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_43046, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.aux_lem_114 ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [complex_eq_of_matrix_lem_69, complex_eq_of_matrix_lem_69, aux_eq_lem_6163, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, h_step_53775]
  obtain ⟨G, alt, aux_sym_10637, aux_sym_1035, ker⟩ := all e aux_sym_2758 idem
  obtain ⟨r, A, B, aux_sym_4949, AB⟩ := matrix_eq_lem_22 idem
  have eB : e * B = B := by rw [← aux_sym_4949, Matrix.mul_assoc, AB, Matrix.mul_one]
  have h_step_37178 : eᵀ * G = G := by
    have := congrArg transpose aux_sym_10637
    rwa [transpose_mul, alt, Matrix.mul_neg, neg_inj] at this
  have h_step_51584 : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← aux_eq_lem_6163, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have h_step_43420 : ∀ x : Fin r → ℝ, e.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = B.map ((↑) : ℤ → ℝ) *ᵥ x :=
    fun x => by rw [mulVec_mulVec, ← aux_eq_lem_6163, eB]
  have h_step_41532 : ∀ (x : Fin r → ℝ) (y : _ → ℤ), G.map (↑) *ᵥ B.map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => by
    obtain ⟨z, hz⟩ := ker _ y hy
    refine ⟨A *ᵥ z, ?_⟩
    rw [← eq_of_matrix_lem_692, ← hz, h_step_43420, mulVec_smul, h_step_51584]
  have aux_sym_5201 : AuxNs5872 (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [eq_of_matrix_lem_157, eq_of_matrix_lem_157, complex_eq_of_matrix_lem_69, complex_eq_of_matrix_lem_69, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← aux_eq_lem_6163, aux_sym_4949, h_step_53775, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← aux_eq_lem_6163, eB,
          ← mulVec_mulVec, complex_eq_of_matrix_lem_62]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← h_step_51584 x, ← h_step_51584 y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← complex_eq_of_matrix_lem_62, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← aux_eq_lem_6163, aux_sym_4949, h_step_53775,
        ← mulVec_mulVec, hy', mulVec_mulVec, h_step_43046, one_mulVec]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, aux_sym_4949, h_step_37178]
  have h_step_36003 : ∀ (x : Fin r → ℝ) (y : Fin r → ℤ), (Bᵀ * G * B).map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => h_step_41532 x (Aᵀ *ᵥ y) (by
    rw [mulVec_mulVec, ← aux_eq_lem_6163, ← AE, aux_eq_lem_6163, ← mulVec_mulVec x, hy, eq_of_matrix_lem_692])
  refine aux_sym_5201.of_matrix_complex_lem_43 (E := Bᵀ * G * B) ?_ (aux_lem_875 aux_sym_5201.aux_eq_lem_225 k₀ ?_ h_step_36003) (fun z => ?_) h_step_36003
  · rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := aux_sym_1035.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A), ← aux_eq_lem_6163, AE,
      aux_eq_lem_6163, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := aux_iff_lem_123.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← eq_of_matrix_lem_692, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← aux_eq_lem_6163, aux_sym_4949, h_step_53775,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, h_step_43046, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_692]
      exact hQ _ (aux_iff_lem_123.2 ⟨_, rfl⟩)

theorem AuxNs6634.of_matrix_complex_lem_43 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : AuxNs6634 Λ Ω) {j} (p : AuxNs5872 (matrixComplexDef_84 Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ matrixSubringComapDef j, e * e = e → matrixDef_146 j e k) : AuxNs5040 Λ k := by
  obtain ⟨-, M, Q, h_step_43046, hQ, hM⟩ := f
  exact of_matrix_complex_lem_68 h_step_43046 hQ hM p k₀ all

end AuxNs4304
