import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually
import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRingsMvpoly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f : Fin n → X → ℂ} {h u H : X → ℂ}

def ArtinGaloisSpreadNs8 (U : MatrixLinearNs626 X n) (h φ : X → ℂ) : Prop :=
  ∃ (N : ℕ) (G : X → ℂ), U.MatrixLinearNs1264 G ∧ ∀ x ∈ U.Ω, h x ≠ 0 → G x = h x ^ N * φ x

private theorem ArtinGaloisSpreadNs8.norm_eq_lem_180 (hu : U.MatrixLinearNs1264 u) : ArtinGaloisSpreadNs8 U h u :=
  ⟨0, u, hu, fun x _ _ => by simp⟩

private theorem ArtinGaloisSpreadNs8.add {φ ψ : X → ℂ} (hh : U.MatrixLinearNs1264 h) (hφ : ArtinGaloisSpreadNs8 U h φ) (hψ : ArtinGaloisSpreadNs8 U h ψ) :
    ArtinGaloisSpreadNs8 U h fun x => φ x + ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, polynomial_rings_eq_lem_1602 (polynomial_rings_eq_lem_1782 (matrix_linear_eq_lem_12052 hh N') hG) (polynomial_rings_eq_lem_1782 (matrix_linear_eq_lem_12052 hh N) hG'),
    fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

private theorem ArtinGaloisSpreadNs8.mul {φ ψ : X → ℂ} (hφ : ArtinGaloisSpreadNs8 U h φ) (hψ : ArtinGaloisSpreadNs8 U h ψ) :
    ArtinGaloisSpreadNs8 U h fun x => φ x * ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, polynomial_rings_eq_lem_1782 hG hG', fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

theorem mvpoly_poly_eq_lem_1594 (hf : ∀ i, U.MatrixLinearNs1264 (f i)) (hh : U.MatrixLinearNs1264 h) (Q : MvPolynomial (Fin n) ℂ) :
    ArtinGaloisSpreadNs8 U h fun x => MvPolynomial.eval (fun i => f i x / h x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using ArtinGaloisSpreadNs8.norm_eq_lem_180 (polynomial_rings_eq_lem_2060 a)
  | add P Q hP hQ => simpa only [map_add] using hP.add hh hQ
  | mul_X P i hP =>
    have hi : ArtinGaloisSpreadNs8 U h fun x => f i x / h x := ⟨1, f i, hf i, fun x _ h₀ => by field_simp⟩
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul hi

theorem mvpoly_poly_eq_lem_1192 (hf : ∀ i, U.MatrixLinearNs1264 (f i)) (hh : U.MatrixLinearNs1264 h) (hu : U.MatrixLinearNs1264 u)
    (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ArtinGaloisSpreadNs8 U h fun x => Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (u x) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval₂_add] using hP.add hh hQ
  | monomial k P =>
    simpa only [Polynomial.eval₂_monomial] using
      (mvpoly_poly_eq_lem_1594 hf hh P).mul (ArtinGaloisSpreadNs8.norm_eq_lem_180 (matrix_linear_eq_lem_12052 hu k))

theorem mvpoly_poly_norm_exists_lem_20 (Q : Polynomial (MvPolynomial (Fin n) ℂ)) : ∃ (C : ℝ) (M : ℕ), 0 < C ∧
    ∀ (a : Space2 n) (s : ℂ), Q.eval₂ (MvPolynomial.eval a) s = 0 →
      ‖MvPolynomial.eval a Q.leadingCoeff‖ * ‖s‖ ≤ C * (1 + matrixNormSumDef a) ^ M := by
  choose B hB b using fun k => exp_norm_le_of_mvpoly_poly_lem (Q.coeff k)
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), B k, ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k).totalDegree,
    Finset.sum_pos (fun k _ => hB k) Finset.nonempty_range_add_one, fun a s hs => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range] at hs
  refine (norm_sum_le_lem_68 (c := fun k => MvPolynomial.eval a (Q.coeff k)) hs).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => (b k a).trans (mul_le_mul_of_nonneg_left ?_ (hB k).le)
  exact pow_le_pow_right₀ (norm_le_lem_202 a)
    (Finset.single_le_sum (f := fun k => (Q.coeff k).totalDegree) (fun _ _ => Nat.zero_le _) hk)

def IsPolynomialRingsPropPred54 (U : MatrixLinearNs626 X n) (H : X → ℂ) (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ) (t : Space2 n) (x : X) : Prop :=
  (∀ j, ‖MvPolynomial.eval t D‖ * ‖U.p x j‖ ≤ C * (1 + matrixNormSumDef t) ^ M) ∧
    ‖MvPolynomial.eval t D‖ * ‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖ ≤ C * (1 + matrixNormSumDef t) ^ M ∧
      ‖MvPolynomial.eval t D‖ * ‖(H x)⁻¹‖ ≤ C * (1 + matrixNormSumDef t) ^ M

omit [TopologicalSpace X] in
private theorem mvpoly_poly_norm_exists_lem_16 {ι : Type} [Fintype ι] {S : Set X} {t : X → Space2 n} {v : ι → X → ℂ}
    (core_arithmetic_eq_lem_15176 : ∀ i, ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ S,
      ‖MvPolynomial.eval (t x) P‖ * ‖v i x‖ ≤ C * (1 + matrixNormSumDef (t x)) ^ M) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ S, ∀ i,
      ‖MvPolynomial.eval (t x) D‖ * ‖v i x‖ ≤ C * (1 + matrixNormSumDef (t x)) ^ M := by
  classical
  choose P C M hP hC b using core_arithmetic_eq_lem_15176
  choose B hB b' using fun i => exp_norm_le_of_mvpoly_poly_lem (∏ j ∈ Finset.univ.erase i, P j)
  refine ⟨∏ i, P i, ∑ i, B i * C i, ∑ i, ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i),
    Finset.prod_ne_zero_iff.2 fun i _ => hP i, fun x hx i => ?_⟩
  have h₁ := norm_le_lem_202 (t x)
  have hBi := (hB i).le
  have hpos : ∀ j ∈ Finset.univ, 0 ≤ B j * C j := fun j _ => (mul_pos (hB j) (hC j)).le
  calc _ = ‖MvPolynomial.eval (t x) (∏ j ∈ Finset.univ.erase i, P j)‖ *
        (‖MvPolynomial.eval (t x) (P i)‖ * ‖v i x‖) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, norm_mul]; ring
    _ ≤ B i * (1 + matrixNormSumDef (t x)) ^ (∏ j ∈ Finset.univ.erase i, P j).totalDegree * (C i * (1 + matrixNormSumDef (t x)) ^ M i) :=
        mul_le_mul (b' i _) (b i x hx) (by positivity) (by positivity)
    _ = B i * C i * (1 + matrixNormSumDef (t x)) ^ ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i) := by ring
    _ ≤ _ := mul_le_mul (Finset.single_le_sum hpos (Finset.mem_univ i)) (pow_le_pow_right₀ h₁
        (Finset.single_le_sum (f := fun i => (∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (Finset.sum_nonneg hpos)

private theorem SchemesCurvesStruct218 (al : Algebraic2) (hU : U.IsMatrixLinearEqPred1430) (hf : ∀ i, U.MatrixLinearNs1264 (f i)) (hh : U.MatrixLinearNs1264 h)
    (hi : U.Indep f h) {g g' : X → ℂ} (hg : U.MatrixLinearNs1264 g) (hg' : U.MatrixLinearNs1264 g') (g₀ : ∃ x ∈ U.Ω, g' x ≠ 0) :
    ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 →
      ‖MvPolynomial.eval (fun i => f i x / h x) P‖ * ‖g x / g' x‖ ≤ C * (1 + matrixNormSumDef fun i => f i x / h x) ^ M := by
  obtain ⟨Q, hQ, x₀, -, -, -, hQ'⟩ := (al n X U h hU hh).2 f g g' hf hi hg hg' g₀
  obtain ⟨C, M, hC, b⟩ := mvpoly_poly_norm_exists_lem_20 Q
  refine ⟨Q.leadingCoeff, C, M, Polynomial.leadingCoeff_ne_zero.2 ?_, hC,
    fun x hx h₀ h₁ => b _ _ (hQ x hx h₀ h₁)⟩
  rintro rfl
  simp at hQ'

theorem mvpoly_poly_exists_lem_206 (al : Algebraic2) (hU : U.IsMatrixLinearEqPred1430) (hf : ∀ i, U.MatrixLinearNs1264 (f i)) (hh : U.MatrixLinearNs1264 h)
    (hi : U.Indep f h) (hH : U.MatrixLinearNs1264 H) (H₀ : ∃ x ∈ U.Ω, H x ≠ 0) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ U.Ω, h x ≠ 0 → H x ≠ 0 →
      IsPolynomialRingsPropPred54 U H D C M (fun i => f i x / h x) x := by
  have one : ∃ x ∈ U.Ω, (1 : ℂ) ≠ 0 := hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩
  obtain ⟨D, C, M, hD, b⟩ := mvpoly_poly_norm_exists_lem_16 (S := {x ∈ U.Ω | h x ≠ 0 ∧ H x ≠ 0}) (t := fun x i => f i x / h x)
    (v := Sum.elim (fun j x => U.p x j)
      (fun c : Bool => cond c (fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹) fun x => (H x)⁻¹)) (by
      rintro (j | _ | _)
      · obtain ⟨P, C, M, hP, hC, b⟩ := SchemesCurvesStruct218 al hU hf hh hi (mvpoly_poly_eq_lem_316 (.X j)) (polynomial_rings_eq_lem_2060 1) one
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 one_ne_zero⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := SchemesCurvesStruct218 al hU hf hh hi (polynomial_rings_eq_lem_2060 1) hH H₀
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 hx.2.2⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := SchemesCurvesStruct218 al hU hf hh hi (polynomial_rings_eq_lem_2060 1) (mvpoly_poly_eq_lem_316 U.Δ)
          (hU.2.nonempty.imp fun x hx => ⟨hx, hU.1.2.1 x hx⟩)
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 (hU.1.2.1 x hx.1)⟩)
  exact ⟨D, C, M, hD, fun x hx h₀ h₁ => ⟨fun j => b x ⟨hx, h₀, h₁⟩ (.inl j), b x ⟨hx, h₀, h₁⟩ (.inr true),
    b x ⟨hx, h₀, h₁⟩ (.inr false)⟩⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
