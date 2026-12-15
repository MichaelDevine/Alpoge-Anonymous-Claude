import Proofs.CoreArithmetic.ArtinGaloisNs2186ArtinGaloisNs846
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticStruct346
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CoreArithmeticNs654)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
variable {O} {E E' E'' : Matrix (Fin n) b F}
variable {A A' g g' : CoreArithmeticNs1920 n F}
variable {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ}
def IsCoprimeExistsPred20 : Prop := CoreArithmeticNs1734.CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → ArtinGaloisNs636 H O.toSubring ∧ ∀ A A' : CoreArithmeticNs1920 n F, MatrixLinearNs2814 H.L A → A * A' = 1 →
    ArtinGaloisNs846 O (A * MatrixLinearNs342 F H μ 1 * A') → ArtinGaloisNs846 O (A * MatrixLinearNs342 F H (-μ) 1 * A') →
    ∃ m m', MatrixLinearNs2814 H.L m' ∧ m' * m = 1 ∧ m' ∈ PolynomialRingsNs1658 H F (polynomial_rings_eq_lem_776 ⊤ μ) ∧ ArtinGaloisNs846 O (A * m) ∧ ArtinGaloisNs846 O (m' * A')
theorem core_arithmetic_eq_lem_7884 : IsCoprimeExistsPred20 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := core_arithmetic_eq_lem_3226 n l H σ
  obtain ⟨c', h'⟩ := MatrixLinearNs2.CoreArithmeticStruct346 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := MatrixLinearNs2.core_arithmetic_exists_lem_974 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toArtinGaloisNs636, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact convexMeasureDef_422 γ w a e (matrix_linear_eq_lem_10742 (γ.map O.toSubring.subtype).two ▸ hk) (ArtinGaloisNs846.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
end PureShimura.ArtinGaloisNs1838.ArtinGaloisNs2186
