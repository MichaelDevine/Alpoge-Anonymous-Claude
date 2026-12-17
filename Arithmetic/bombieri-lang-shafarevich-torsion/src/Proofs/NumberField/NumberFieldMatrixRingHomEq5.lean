import Proofs.NumberField.NumberFieldMatrixTrace
import Proofs.General.AuxModule57

namespace AuxNs4304

open Matrix aux_sym_4240.aux_sym_7528 CategoryTheory

section
open AuxNs1944 AuxNs372 AuxNs2092.K AlgebraicGeometry

variable {K : AuxStruct297} {A B : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {U : A.X.left.Opens} {U' : B.X.left.Opens}
  {t : Fin (dim A) → Γ(A.X.left, U)} {t' : Fin (dim B) → Γ(B.X.left, U')}
  {u : (Fin (dim A) → ℂ) →+ AuxStruct232 A e} {u' : (Fin (dim B) → ℂ) →+ AuxStruct232 B e}

theorem matrix_complex_eq_lem_2 {φ : AuxStruct92 A →+ AuxStruct92 B} (h : AuxNs6412 φ) (x : RingHomComplexDerivStruct (U := U) t u)
    (x' : RingHomComplexDerivStruct (U := U') t' u') : ∃ T : Matrix _ _ ℂ, ∀ z, aux_sym_6736.ext h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := aux_sym_4240.aux_sym_4831.matrix_ring_hom_eq_lem_3 h ⟨U, t, fun σ => aux_lem_2354 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => aux_lem_2354 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem matrix_complex_eq_lem_23 {V} {s : Fin (dim A) → _} {v : _ →+ AuxStruct232 A e} (x : RingHomComplexDerivStruct (U := U) t u)
    (y : RingHomComplexDerivStruct (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (matrix_complex_eq_lem_2 (aux_lem_32448 A) x y).imp fun T h z => Eq.trans (aux_sym_3628.ext ?_) (h z)
  have : aux_sym_6736.aux_decl_92 (aux_lem_32448 A) = Limits.pullback.fst _ _ := aux_sym_6736.aux_lem_32278
    ((aux_sym_6736.alg_hom_eq_lem_343 _).trans Limits.pullback.condition.symm) fun P => (aux_sym_6736.ring_hom_eq_lem_92 _ P).trans (aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6 _ _ _).symm
  change _ = aux_sym_6736.aux_decl_349 e rfl (u z) ≫ aux_sym_6736.aux_decl_92 (aux_lem_32448 A)
  rw [this, aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6]

theorem eq_of_number_field_matrix_lem_3 [NumberField K] (x : RingHomComplexDerivStruct (U := U) t u) (x' : RingHomComplexDerivStruct (U := U') t' u')
    {T : Matrix (Fin (dim B)) (Fin (dim A)) ℂ} (k : ∀ z, u z = 0 → u' (T *ᵥ z) = 0) : ∃ φ : AuxStruct92 A →+ AuxStruct92 B,
      AuxNs6412 φ ∧ ∀ P z, aux_sym_3628.map A e rfl P = u z → aux_sym_3628.map B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, _, b⟩ := number_field_exists_lem A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := number_field_exists_lem B hε rfl
  obtain ⟨j, r, -⟩ := b.aux_sym_5420
  obtain ⟨j', r', -⟩ := b'.aux_sym_5420
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, aux_sym_5952⟩ := matrix_complex_eq_lem_23 y x
  obtain ⟨J', hJ'⟩ := matrix_complex_eq_lem_23 x' y'
  obtain ⟨f, hf⟩ : ∃ f : AuxStruct232 A e →+ AuxStruct232 B e, ∀ z, f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ := aux_lem_11204 f fun σ s => r.aux_decl_23 r' Y.aux_sym_5355 (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, aux_sym_5952, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem aux_eq_lem_2649 {φ ψ : AuxStruct92 A →+ AuxStruct92 B} (h : AuxNs6412 φ) (k : AuxNs6412 ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (aux_lem_2098 (h.add k.aux_sym_191) fun P p => add_neg_eq_zero.2 (z P p))

end

open SchemeGaloisNs

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem complex_eq_of_matrix_lem_28 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_complex_iff_lem (p : AuxNs5872 P j) (p' : AuxNs5872 P' j') {a : Matrix κ κ ℤ} :
    AuxNs246 j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ → ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [AuxNs246, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [complex_eq_of_matrix_lem_28]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← complex_eq_of_matrix_lem_28, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end AuxNs4304
