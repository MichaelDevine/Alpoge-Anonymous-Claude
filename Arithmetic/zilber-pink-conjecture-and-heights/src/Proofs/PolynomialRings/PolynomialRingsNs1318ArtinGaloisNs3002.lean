import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.MatrixLinear.PolynomialRingsNs1318MvpolyPolyMvpoly
import Proofs.WittSubspace.KSumIff54
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura Matrix MvPolynomial Filter Topology PolynomialRingsNs1568.K
open W (deriv_eq_zero_lem coreArithmeticDef_224 matrix_eq_lem_36)
open MatrixLinearNs826 (IsMatrixLinearEventuallyPred26)
variable {D : PolynomialRingsNs280} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
variable (c : MatrixLinearNs1998 D β cd)
include c
omit c in
structure ArtinGaloisNs3002 (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (α : CoreArithmeticNs1920 D.n ℚ) (q : ℕ) (δ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  ne : (∀ y ∈ D.X, δ y ≠ 0 ∧ coreArithmeticDef_224 α y ∈ D.X) ∧ D.ComplexAnalyticNs154 δ ∧ ∀ f, D.ComplexAnalyticNs154 f → D.ComplexAnalyticNs154 fun x => f (coreArithmeticDef_224 α x)
  wr : ∀ s, (∀ j, D.ComplexAnalyticNs154 (s · j)) → ∀ y ∈ D.X, W.deriv_dvd_lem D β (fun x => s (coreArithmeticDef_224 α x)) y = δ y * W.deriv_dvd_lem D β s (coreArithmeticDef_224 α y)
  polynomial_rings_iff_lem_218 : ∀ M k f, D.ArtinGaloisNs1316 M k f → D.ArtinGaloisNs1316 (M * q) k fun y => δ y ^ k * f (coreArithmeticDef_224 α y)
variable {α : CoreArithmeticNs1920 D.n ℚ} {q : ℕ} {δ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
theorem core_arithmetic_eq_lem_134 (ja : PolynomialRingsNs1568.MvpolyPolyMatrixStruct36) (a : D.MatrixLinearNs62 D α) {N : ℕ} (n : ∀ i k, (α i k).den ∣ N) (p : 0 < N) :
    ∃ δ, ArtinGaloisNs3002 β α (N ^ 2 * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) δ := by
  obtain ⟨-, h, J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := ja D D α N β β a n p c.bs c.bs
  exact ⟨_, ⟨fun y m => ⟨mvpolyPolyDef_950 y m, a.2.2.2 y m⟩, core_arithmetic_eq_lem_9840, fun f h => (prop_fld_68 f h).1⟩, fun s h y m => Eq.trans (congrArg (absDef_16 _)
    (funext fun j => funext ((prop_fld_68 _ (h j)).2 y m))) (det_sum_eq_of_matrix_lem_6 (J y) (s (coreArithmeticDef_224 α y)) fun j k => matrix_eq_lem_36 D (β k) (s · j) (coreArithmeticDef_224 α y)),
      fun M k f h => mul_assoc M _ _ ▸ prop_fld_1064 M k f h⟩
omit c in
theorem matrix_linear_eq_zero_lem_334 : 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun e => L.det_ne_zero_lem_14 (R := ℝ) D.mem
  ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [e, Int.cast_zero]))
theorem polynomial_rings_eq_of_norm_lem_8 (ja : PolynomialRingsNs1568.MvpolyPolyMatrixStruct36) (a : D.MatrixLinearNs62 D α) (h : ArtinGaloisNs3002 β α q δ) (p : 0 < w) (ho : ∀ i, D.ComplexAnalyticNs154 (η · i))
    (im : ∀ y ∈ D.X, ∃ I, W.deriv_dvd_lem D β (fun x => η x ∘ I) y ≠ 0)
    (b : ∀ M j f, 0 < M → D.ArtinGaloisNs1316 M (w * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖η y‖ ^ j) :
    AbelianHeightsNs490 D w fun y i => δ y ^ w * η (coreArithmeticDef_224 α y) i := ⟨p, fun j f m => by
  obtain ⟨δ', h'⟩ := core_arithmetic_eq_lem_134 c ja (MatrixLinearNs1676.MatrixLinearNs2072.det_eq_lem_346 a) (N := ∏ x : _ × _, (α⁻¹ x.1 x.2).den)
    (fun i k => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, k))) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have e : ∀ x, coreArithmeticDef_224 α⁻¹ (coreArithmeticDef_224 α x) = x := fun x => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x)
    ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ((congrArg (Matrix.map · (Rat.castHom ℝ)) (mul_eq_one_comm.1 (MatrixLinearNs1676.MatrixLinearNs2072.artinGaloisDef_752 a))).trans
      (Matrix.map_one _ (map_zero _) (map_one _)))))).trans (one_mulVec x)
  refine (b _ j _ (mul_pos three_pos (mul_pos (Nat.pow_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)) matrix_linear_eq_zero_lem_334))
    (h'.polynomial_rings_iff_lem_218 3 _ f m)).imp fun C t y n => ?_
  obtain ⟨I, i⟩ := im y n
  have s := h.wr (fun x => η (coreArithmeticDef_224 α⁻¹ x) ∘ I) (fun j => h'.ne.2.2 _ (ho _)) y n
  rw [h'.wr (fun x => η x ∘ I) (fun j => ho _) _ (h.ne.1 y n).2] at s
  simp only [e] at s
  rw [← mul_assoc, right_eq_mul₀ i] at s
  have := mul_le_mul_of_nonneg_left (t _ (h.ne.1 y n).2) (norm_nonneg (δ y ^ (w * j)))
  rw [← norm_mul, ← mul_assoc, ← mul_pow, s, one_pow, one_mul, e, mul_left_comm, pow_mul, norm_pow, ← mul_pow, ← norm_smul] at this
  exact this⟩
theorem convex_measure_eq_lem_4656 (it : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) (h : ArtinGaloisNs3002 β α q δ) (m : y ∈ D.X) (fx : coreArithmeticDef_224 α y = y) (li : ∀ u a, IsMatrixLinearEventuallyPred26 D u y → u y ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y, u (coreArithmeticDef_224 α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y, u x = u y) (a : D.ComplexAnalyticNs154 f) (b : D.ComplexAnalyticNs154 g) (linear_recurrence_eq_lem_96 : f y ≠ 0) (matrixLinearDef_936 : g y ≠ 0)
    {ρ : ℂ} (e : ∀ x ∈ D.X, f (coreArithmeticDef_224 α x) * g x = ρ * (g (coreArithmeticDef_224 α x) * f x)) : ∀ x ∈ D.X, f x = f y / g y * g x := by
  have ho := fun f h => (it D f).1.1 h
  have n := (c.cont_eq_lem b y m).eventually_ne matrixLinearDef_936
  refine (it D f).2.2 (fun x => f y / g y * g x) D.X (fun x p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun x p => ⟨ho f a x p, ho _ ((submoduleMatrixDef D).smul_mem b _) x p⟩) y m ((n.and (li (fun x => f x / g x) ρ ?_ (div_ne_zero linear_recurrence_eq_lem_96 matrixLinearDef_936)
      ((n.and (((c.cont_eq_lem (h.ne.2.2 g b) y m).eventually_ne ((congrArg g fx).trans_ne matrixLinearDef_936)).and self_mem_nhdsWithin)).mono fun x t => ?_))).mono
        fun x t => (div_eq_iff t.1).1 t.2)
  · obtain ⟨φ, p1, p2⟩ := ho f a y m
    obtain ⟨ψ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ho g b y m
    exact ⟨_, p1.div witt_subspace_eq_lem_336 ((core_arithmetic_exists_lem_182.self_of_nhdsWithin m).symm.trans_ne matrixLinearDef_936), (p2.and core_arithmetic_exists_lem_182).mono fun x t => congrArg₂ (· / ·) t.1 t.2⟩
  · rw [← mul_div_assoc, div_eq_div_iff t.2.1 t.1, e x t.2.2]; ring
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
