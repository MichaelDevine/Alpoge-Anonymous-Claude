import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixLinearNs726
import Proofs.CoreArithmetic.CoreArithmeticUnitPart43

namespace CoreArithmeticNs2522

open Matrix CoreArithmeticNs1650.CoreArithmeticNs2796 CategoryTheory

section
open ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K AlgebraicGeometry

variable {K : AlgClosureLoc10} {A B : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {U : A.X.left.Opens} {U' : B.X.left.Opens}
  {t : Fin (dim A) → Γ(A.X.left, U)} {t' : Fin (dim B) → Γ(B.X.left, U')}
  {u : (Fin (dim A) → ℂ) →+ CoreArithmeticNs2664 A e} {u' : (Fin (dim B) → ℂ) →+ CoreArithmeticNs2664 B e}

theorem schemes_curves_prop_lem_74 {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} (h : SchemesCurvesNs918 φ) (x : SchemesCurvesStruct78 (U := U) t u)
    (x' : SchemesCurvesStruct78 (U := U') t' u') : ∃ T : Matrix _ _ ℂ, ∀ z, ArtinGaloisNs1956.ext h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := CoreArithmeticNs1650.SchemesCurvesNs450.matrix_eq_lem_2392 h ⟨U, t, fun σ => schemes_curves_eq_lem_278 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => schemes_curves_eq_lem_278 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem schemes_curves_prop_lem_700 {V} {s : Fin (dim A) → _} {v : _ →+ CoreArithmeticNs2664 A e} (x : SchemesCurvesStruct78 (U := U) t u)
    (y : SchemesCurvesStruct78 (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (schemes_curves_prop_lem_74 (schemes_curves_eq_lem_3966 A) x y).imp fun T h z => Eq.trans (ArtinGaloisNs1088.ext ?_) (h z)
  have : ArtinGaloisNs1956.artinGaloisDef_16 (schemes_curves_eq_lem_3966 A) = Limits.pullback.fst _ _ := ArtinGaloisNs1956.schemes_curves_eq_lem_3946
    ((ArtinGaloisNs1956.schemes_curves_eq_lem_3386 _).trans Limits.pullback.condition.symm) fun P => (ArtinGaloisNs1956.schemes_curves_eq_lem_3652 _ P).trans (ArtinGaloisNs1956.schemes_curves_eq_lem_216 _ _ _).symm
  change _ = ArtinGaloisNs1956.coeffSumDef_2 e rfl (u z) ≫ ArtinGaloisNs1956.artinGaloisDef_16 (schemes_curves_eq_lem_3966 A)
  rw [this, ArtinGaloisNs1956.schemes_curves_eq_lem_216]

theorem schemes_curves_eq_of_matrix_lem_20 [NumberField K] (x : SchemesCurvesStruct78 (U := U) t u) (x' : SchemesCurvesStruct78 (U := U') t' u')
    {T : Matrix (Fin (dim B)) (Fin (dim A)) ℂ} (k : ∀ z, u z = 0 → u' (T *ᵥ z) = 0) : ∃ φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B,
      SchemesCurvesNs918 φ ∧ ∀ P z, ArtinGaloisNs1088.map A e rfl P = u z → ArtinGaloisNs1088.map B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, _, b⟩ := schemes_curves_exists_lem_18 A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := schemes_curves_exists_lem_18 B hε rfl
  obtain ⟨j, r, -⟩ := b.matrix_linear_eq_lem_6810
  obtain ⟨j', r', -⟩ := b'.matrix_linear_eq_lem_6810
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := schemes_curves_prop_lem_700 y x
  obtain ⟨J', hJ'⟩ := schemes_curves_prop_lem_700 x' y'
  obtain ⟨f, hf⟩ : ∃ f : CoreArithmeticNs2664 A e →+ CoreArithmeticNs2664 B e, ∀ z, f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ := artin_galois_mem_lem_454 f fun σ s => r.sum_eq_lem_4 r' Y.finrankDef_12 (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, matrix_eq_zero_lem_168, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem schemes_curves_eq_lem_598 {φ ψ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} (h : SchemesCurvesNs918 φ) (k : SchemesCurvesNs918 ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (schemes_curves_eq_zero_lem_10 (h.add k.mvpoly_poly_eq_lem_14) fun P p => add_neg_eq_zero.2 (z P p))

end

open SchemesCurvesGaloisNs4

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem schemes_curves_eq_of_matrix_lem_14 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_eq_lem_308 (p : MatrixLinearNs2484 P j) (p' : MatrixLinearNs2484 P' j') {a : Matrix κ κ ℤ} :
    CombinatoricsGraphNs14 j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ → ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [CombinatoricsGraphNs14, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [schemes_curves_eq_of_matrix_lem_14]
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
  · simp only [← schemes_curves_eq_of_matrix_lem_14, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end CoreArithmeticNs2522
