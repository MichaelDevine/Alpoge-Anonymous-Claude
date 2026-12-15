import Proofs.CoreArithmetic.SchemesCurvesNs592CoreArithmeticEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
variable {n l p c : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' : CoreArithmeticNs1920 n A}
theorem core_arithmetic_lt_lem_484 (h : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (σ : MatrixLinearNs1452.Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ CoreArithmeticNs1482 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, submoduleZmodDef_2⟩ := σ.core_arithmetic_le_lem_1712
  refine ⟨c + c', by omega, submoduleZmodDef_2 _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (submoduleZmodDef_2 _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := polynomial_rings_le_lem_838 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (IsAnalyticLtPred v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (IsAnalyticLtPred v) 1).1 (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 γ.two] at hk hk₁
  have t : ∀ {δ : CoreArithmeticNs1920 n ℤ} {g k : CoreArithmeticNs1920 n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (IsAnalyticLtPred (core_arithmetic_eq_lem_15074 v f)) _).1 (matrix_exists_lem_160 a f)).unique
    ⟨d, _, MatrixLinearNs1452.matrix_linear_eq_lem_10742 (γ.map f).two ▸ MatrixLinearNs1452.matrix_surj_le_lem f γ.two hk, t e⟩
    ⟨d₁, _, MatrixLinearNs1452.matrix_linear_eq_lem_10742 (γ.map f).two ▸ mul_mem (MatrixLinearNs1452.matrix_surj_le_lem f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toArtinGaloisNs636.matrix_linear_exists_lem_162 hk₁
  have : g = k' * k := matrix_eq_lem_2352 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem core_arithmetic_eq_lem_24838 (h : MatrixLinearNs1452.IsCoreArithmeticIffPred38) : IsIdealMemPred6 := fun _ _ _ σ => let (.intro (b := _) c ⟨c0, κ⟩) := core_arithmetic_lt_lem_484 h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_eq_of_prime_lem_112 hp hc j) a f').2 ((κ.matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_eq_of_prime_lem_112 hp hc j) a f).1 hf)⟩⟩
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
