import Proofs.Measure.MeasureIntegralMvpoly7
import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs3968 AuxNs5282

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {D : ℂ[X]}

private theorem ne_zero_of_laurent_complex_lem_2 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : AuxNs2916 k y) :
    aux_sym_1508 y ≠ 0 ∧ (aux_sym_1508 y).order = -((k : ℤ) + 1) := by
  have hc : ∀ j : ℤ, (aux_sym_1508 y).coeff j = (j + 1) • y.coeff (j + 1) := fun j => by
    simp [aux_sym_1508, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h1 : (aux_sym_1508 y).coeff (-((k : ℤ) + 1)) ≠ 0 := by
    rw [hc, show -((k : ℤ) + 1) + 1 = -k by ring, hy.1]
    simpa using hk.ne'
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1,
    eq_of_laurent_coeff_lem_5 (fun j hj => by rw [hc, hy.2 _ (by omega), smul_zero]) h1⟩

private theorem poly_aeval_ne_zero_of_laurent_lem_3 {y : ℂ⸨X⸩} (hk : 0 < k) (hy : AuxNs2916 k y) (hD : D ≠ 0) :
    aeval y D ≠ 0 ∧ (aeval y D).order = -((D.natDegree * k : ℕ) : ℤ) := by
  have aux_sym_6589 : ∀ i ∈ Finset.range (D.natDegree + 1), AuxNs2916 (i * k) (y ^ i) := fun i _ => hy.pow i
  have hlt : ∀ i ∈ Finset.range (D.natDegree + 1), D.natDegree * k < i * k → D.coeff i = 0 := fun i _ hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_mul_lt_mul_right hi k.zero_le)
  have h1 : (aeval y D).coeff (-((D.natDegree * k : ℕ) : ℤ)) ≠ 0 := by
    rw [finset_coeff_eq_of_poly_lem_5 y D.natDegree.lt_succ_self, coeff_sum_eq_lem_7 (w := fun i => i * k)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk hij) aux_sym_6589 (Finset.self_mem_range_succ _) hlt]
    exact mt leadingCoeff_eq_zero.1 hD
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, eq_of_laurent_coeff_lem_5 ?_ h1⟩
  rw [finset_coeff_eq_of_poly_lem_5 y D.natDegree.lt_succ_self]
  exact sum_mem_lem_28 (w := fun i => i * k) aux_sym_6589 fun i hi h => hlt i hi (by exact_mod_cast h)

theorem AuxNs5071.aux_eq_zero_lem_13 {ω : ℂ⸨X⸩} (h : AuxNs5071 φ 0 D ω) (hk : 0 < k) (hφ : AuxNs2916 k φ.1) : ω = 0 := by
  have h2 := h.2
  rw [aeval_eq_lem_38, ZeroMemClass.coe_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (poly_aeval_ne_zero_of_laurent_lem_3 hk hφ h.1).1

theorem AuxNs5071.aux_iff_lem_851 {ω : ℂ⸨X⸩} (h : AuxNs5071 φ a D ω) (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (ha : a ≠ 0) {n : ℕ}
    (hn : a.1.order = -n) : (∀ j < 0, ω.coeff j = 0) ↔ n + k < k * D.natDegree := by
  have h2 := h.2
  rw [aeval_eq_lem_38] at h2
  obtain ⟨hd, hd'⟩ := ne_zero_of_laurent_complex_lem_2 hk hφ
  obtain ⟨he, aux_sym_7719⟩ := poly_aeval_ne_zero_of_laurent_lem_3 hk hφ h.1
  have ha' : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
  have hω : ω ≠ 0 := fun e => mul_ne_zero ha' hd (by rw [h2, e, mul_zero])
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul ha' hd, HahnSeries.order_mul he hω, hn, hd', aux_sym_7719] at ho
  rw [← HahnSeries.le_order_iff_forall hω, mul_comm k]
  omega

end aux_sym_5167.aux_sym_7962.aux_sym_3661
