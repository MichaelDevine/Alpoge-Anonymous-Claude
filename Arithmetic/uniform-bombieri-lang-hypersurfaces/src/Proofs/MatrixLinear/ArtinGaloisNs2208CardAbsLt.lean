import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.MatrixLinear.MatrixLinearNs718MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs718PolynomialRingsMatrix
import Proofs.MatrixLinear.ArtinGaloisNs2208DetCardEq

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2208
open Submodule Set
open scoped Pointwise

theorem card_abs_lt_lem {k R τ κ : Type} [Field k] [Field R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → R) (D : τ ⊕ κ → Derivation k R R)
    (h : ∀ a b, D a (t b) = if a = .inl b then 1 else 0) (f : Option κ → R) (n0 : f none ≠ 0) :
    deriv_dvd_lem (D <| .inr ·) f = f none ^ (Fintype.card κ + 1) * MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_128 D (Sum.elim t fun b => f (some b) / f none) :=
  (det_card_eq_lem_16 (fun a => D (.inr a)) f n0).trans (congrArg (_ * ·) (det_eq_of_matrix_lem_80 (Matrix.of fun a b => D a (Sum.elim t (fun b => f (some b) / f none) b)) h).symm)

theorem sum_eq_lem_20 : UniformBounds.PolynomialRingsNs954 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M x θ e N a m l j J d finrankDef_12 ha hm hq matrix_eq_zero_lem_168 hN _ hl H
  obtain ⟨C₀, h₀⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p k Ω _ _ _ hp f₀
  have polynomial_rings_prop_of_matrix_det_lem_6 := MatrixLinearNs2160.MatrixLinearNs718.polynomial_rings_prop_of_matrix_det_lem_6 p k R _ _ _ hp fr C
  obtain ⟨q, eq⟩ : ∃ q, q = m * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  have E : IsMultiplicativeSpectrumPoint Ω (D <| .inr ·) x θ a 1 = span Ω {θ ^ a} * ArtinGaloisNs2734 Ω (D <| .inr ·) x * coreArithmeticDef_62 Ω x := by
    rw [IsMultiplicativeSpectrumPoint, pow_one, show a - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one]
  have E' : span Ω {θ ^ a} * ArtinGaloisNs2734 Ω (D <| .inr ·) x * coreArithmeticDef_62 Ω x = span Ω ({θ ^ a} * range (fun I : Option κ → Fin M => deriv_dvd_lem (D <| .inr ·) (x ∘ I)) * range x) := by
    rw [← span_mul_span, ← span_mul_span]; rfl
  intro h hh
  rw [E, E'] at hh
  rw [E]
  refine lead hC.lin (fun h m => ?_) h hh
  obtain ⟨_, m', _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m
  obtain ⟨_, m'', _, ⟨I, rfl⟩, rfl⟩ := Set.mem_mul.1 m'
  rw [mem_singleton_iff.1 m'']
  by_cases polynomial_rings_lt_lem_158 : deriv_dvd_lem (D <| .inr ·) (x ∘ I) = 0
  · exact ⟨0, zero_mem _, fun c => by rw [smul_zero, map_zero]; exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (mul_eq_zero_of_right _ polynomial_rings_lt_lem_158) _)).symm⟩
  obtain ⟨l', lt, d', md', P, P0, hP, coreArithmeticDef_660⟩ := H I polynomial_rings_lt_lem_158
  have n0 : (x ∘ I) none ≠ 0 := matrix_det_ne_zero_lem_12 (fun a => D (.inr a)) (x ∘ I) polynomial_rings_lt_lem_158
  have primeSpectrumIdealPrimeSpectrumDef_10 := card_abs_lt_lem (algebraMap Ω R ∘ t) D (fun a b => fr.dual a (.inl b)) (x ∘ I) n0
  obtain ⟨C', hC', polynomialRingsDef_244⟩ := polynomial_rings_prop_of_matrix_det_lem_6 _ hC (right_ne_zero_of_mul fun z => polynomial_rings_lt_lem_158 (primeSpectrumIdealPrimeSpectrumDef_10.trans z))
  have wittSubspaceDef_836 : ∀ i, x i ∈ coreArithmeticDef_62 Ω x := fun i => subset_span ⟨i, rfl⟩
  have matrix_linear_le_lem_368 := finrankDef_12.cert
  rw [add_assoc] at matrix_linear_le_lem_368
  exact matrix_linear_prop_of_matrix_lem hC'.lin (MatrixLinearNs2160.MatrixLinearNs718.coreArithmeticDef_1216 h₀ hC') hC.lin (top (MatrixLinearNs2160.MatrixLinearNs718.coreArithmeticDef_1216 h₀ hC)) polynomialRingsDef_244 matrix_linear_le_lem_368 ha hm eq matrix_eq_zero_lem_168 hN hl (fun b => (mul_div_cancel₀ _ n0).symm) (fun b => wittSubspaceDef_836 _) (wittSubspaceDef_836 i)
    (subset_span ⟨I, rfl⟩) primeSpectrumIdealPrimeSpectrumDef_10 lt md' P0 hP coreArithmeticDef_660
end UniformBounds.ArtinGaloisNs2208
