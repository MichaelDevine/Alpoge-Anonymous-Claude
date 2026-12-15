import Proofs.CoreArithmetic.CoreArithmeticUnitPart32
import Proofs.TensorLiouville.CoreArithmeticNs2522NormEqMatrix
import Proofs.ArtinGalois.CoreArithmeticNs2522IdealPrimeStruct24

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights MvPolynomial MeasureTheory

variable {g M : ℕ}

theorem polynomial_rings_prop_lem_1450 (hL : coreArithmeticDef_1530 g ≤ M) (h₂ : Even M) :
    IsMatrixDetNormLePred g M (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) :=
  fun _ h => det_norm_le_lem_6 hL h₂ h

theorem polynomial_rings_exists_lem_836 (hM : 0 < M) (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) :
    ∃ δ, IsMvpolyPolyMatrixLtPred16 g M hM δ := by
  obtain ⟨δ, h⟩ := mvpoly_poly_matrix_prop_lem hM hL h₄
  refine ⟨δ, fun τ hτ L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a => ?_⟩
  exact h τ hτ L i y hy F ρ hρ L'' K'' a (fun j => mvpolyPolyDef_894 hM ρ (a j)) fun _ => rfl

section
variable {L F : Type} [Field L] [Field F] [Algebra L F] {s : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M} {ε : CoreArithmeticNs3768 g M → ℂ}
  {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}

private theorem diff_prop_of_mvpoly_poly_lem_8 (h : Siegel τ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    Differentiable ℂ (mvpolyPolyDef_88 s τ σ ε P) := by
  unfold mvpolyPolyDef_88
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [eval₂_add] using hP.fun_add hQ
  | mul_X P c hP =>
    simpa only [eval₂_mul, eval₂_X] using hP.fun_mul ((diff_eq_lem_16 h (σ c)).const_mul (ε c))

private theorem mvpoly_poly_iff_lem_4 (ker : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) : ρ P = 0 ↔ mvpolyPolyDef_88 s τ σ ε P = 0 := by
  rw [← RingHom.mem_ker, ker, mvpolyPolyIdealDef_146, RingHom.mem_ker]
  refine Eq.congr_left (funext fun z => ?_)
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem polynomial_rings_ne_zero_lem_432 (h : Siegel τ) (ker : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {o : CoreArithmeticNs3768 g M} (ho : ρ (X o) ≠ 0) (c : CoreArithmeticNs3768 g M) : ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧
      ∀ z ∉ Z, ε o * matrixDef_362 M τ z (σ o) ≠ 0 → mvpolyPolyDef_1036 s τ σ ε ρ (ρ (X c) / ρ (X o)) z =
        ε c * matrixDef_362 M τ z (σ c) / (ε o * matrixDef_362 M τ z (σ o)) := by
  have e : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X o) = ρ PQ.1 / ρ PQ.2 := ⟨(X c, X o), ho, rfl⟩
  obtain ⟨p, q⟩ := e.choose_spec
  refine ⟨_, abs_eq_zero_of_diff_lem_4 (diff_prop_of_mvpoly_poly_lem_8 h e.choose.2) (mt (mvpoly_poly_iff_lem_4 ker _).2 p),
    fun z hz n => ?_⟩
  have := congrFun ((mvpoly_poly_iff_lem_4 ker (e.choose.1 * X o - X c * e.choose.2)).1 (by
    rw [map_sub, map_mul, map_mul, (div_eq_div_iff ho p).1 q, sub_self])) z
  rw [mvpolyPolyDef_1036, dite_eq_left e, div_eq_div_iff hz n, ← sub_eq_zero]
  simpa only [mvpolyPolyDef_88, eval₂_sub, eval₂_mul, eval₂_X, Pi.zero_apply] using this

end

theorem polynomial_rings_ne_zero_lem_334 (hM : 0 < M) (h₂ : Even M) : IsMvpolyPolyMatrixEqPred4 g M hM := by
  intro _ _ L _ _ _ _ _ F _ _ ρ _ s τ σ ε hτ hε ker
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  obtain ⟨Z, IsConvexMeasureExistsPred82, ne, sep⟩ := convex_measure_exists_lem_62 hτ hM.ne' h₂ (σ (IsMatrixLinearLtPred38 hM))
  have ho : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := fun e => convex_measure_ne_zero_lem_208 hτ (σ (IsMatrixLinearLtPred38 hM))
    (funext fun z => by simpa [mvpolyPolyDef_88, ε₀] using congrFun ((mvpoly_poly_iff_lem_4 ker _).1 e) z)
  choose W hW k using polynomial_rings_ne_zero_lem_432 hτ ker ho
  refine ⟨Z ∪ ⋃ c, W c, measure_union_null IsConvexMeasureExistsPred82 (measure_iUnion_null hW), ?_⟩
  rintro z ⟨⟨p, q, b, e⟩, m⟩ z' ⟨⟨p', q', b', e'⟩, m'⟩ o
  rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at m m'
  obtain ⟨c, hc⟩ := sep p q p' q' b b' z m.1 z' m'.1 e e' o
  obtain ⟨c, rfl⟩ := σ.surjective c
  refine ⟨c, fun f => hc ?_⟩
  rw [k c z (m.2 c) (mul_ne_zero (ε₀ _) (ne z m.1)), k c z' (m'.2 c) (mul_ne_zero (ε₀ _) (ne z' m'.1)),
    mul_div_mul_comm, mul_div_mul_comm] at f
  exact mul_left_cancel₀ (div_ne_zero (ε₀ _) (ε₀ _)) f

theorem polynomial_rings_exists_lem_702 (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (δ : ℕ) (b₀ : ℝ), 0 < b₀ ∧
    IsMatrixDetNormLePred g M b₀ ∧ IsMvpolyPolyMatrixLtPred16 g M hM δ ∧ IsMvpolyPolyMatrixEqPred4 g M hM := by
  refine ⟨4 * coreArithmeticDef_1530 g, by unfold coreArithmeticDef_1530; positivity, fun M hM hd => ?_⟩
  have hL : coreArithmeticDef_1530 g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  obtain ⟨δ, h⟩ := polynomial_rings_exists_lem_836 hM hL h₄
  exact ⟨δ, _, by positivity, polynomial_rings_prop_lem_1450 hL h₂, h, polynomial_rings_ne_zero_lem_334 hM h₂⟩

end CoreArithmeticNs2522
