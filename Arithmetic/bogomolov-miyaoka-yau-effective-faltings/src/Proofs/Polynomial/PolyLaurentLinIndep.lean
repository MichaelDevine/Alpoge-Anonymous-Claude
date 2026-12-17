import Proofs.Polynomial.PolyLaurentLinearMapEq
import Proofs.Polynomial.PolyLaurentMatrixEq5

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

private theorem AuxNs146.lin_indep_complex_lem_5 (hb : AuxNs146 φ b) (T : ℂ) :
    LinearIndependent ℂ fun (x : aux_sym_8060 φ T) (a : Fin k) => x.1 (b a) := by
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp _ (Subtype.val_injective (p := (· ∈ aux_sym_8060 φ T)))
  rw [linearIndependent_iff'] at hli ⊢
  refine fun s l hl => hli s l (LinearMap.ext fun y => ?_)
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ x ∈ s, l x * x.1 (b a) = 0 := fun a => by simpa using congrFun hl a
  have h2 : ∀ x : aux_sym_8060 φ T, x.1 y = ∑ a, (q a).eval T * x.1 (b a) := fun x => by rw [hq, aeval_eval_eq_of_poly_lem_22 x.2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem AuxNs146.aux_lem_6506 (hb : AuxNs146 φ b) (T : ℂ) : (aux_sym_8060 φ T).Finite :=
  (hb.lin_indep_complex_lem_5 T).finite

theorem AuxNs146.le_of_complex_lem_85 (hb : AuxNs146 φ b) (T : ℂ) : (aux_sym_8060 φ T).ncard ≤ k := by
  have := (hb.aux_lem_6506 T).fintype
  have h := (hb.lin_indep_complex_lem_5 T).fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at h

end aux_sym_5167.aux_sym_7962.AuxNs5282
