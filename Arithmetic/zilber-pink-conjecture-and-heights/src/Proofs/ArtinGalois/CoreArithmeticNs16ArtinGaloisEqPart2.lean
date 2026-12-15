import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16
open Polynomial

theorem artin_galois_eq_lem_454 (R : ℕ) (a : ℂ) (ha : PolynomialRingsNs410 R a) (σ : ℂ ≃+* ℂ) : (σ ^ R.factorial) a = a := by
  classical
  obtain ⟨P, p0, d, -, e⟩ := ha
  let S : Finset ℂ := (P.aroots ℂ).toFinset
  have mem : ∀ z, z ∈ S ↔ aeval z P = 0 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_aroots', ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int, p0,
      not_false_eq_true, true_and]
  have card : S.card ≤ R := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans d))
  refine PureShimura.TensorLiouvilleNs180.convex_measure_exists_lem_240 card (fun z m => ?_) ((mem a).2 e)
  rw [mem] at m ⊢
  have : σ (aeval z P) = aeval (σ z) P := (aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z P).symm
  rw [← this, m, map_zero]

theorem artin_galois_eq_lem_3156 : IsCoreArithmeticEqPred2760 := by
  intro R a ha σ x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  rw [map_div₀, PureShimura.TensorLiouvilleNs180.mvpoly_poly_supp_le_lem_98, PureShimura.TensorLiouvilleNs180.mvpoly_poly_supp_le_lem_98, artin_galois_eq_lem_454 R a ha σ]

end PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16
