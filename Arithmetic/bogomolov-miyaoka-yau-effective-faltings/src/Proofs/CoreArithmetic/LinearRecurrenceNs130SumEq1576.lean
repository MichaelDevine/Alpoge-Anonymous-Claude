import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmeticNs2444

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

private theorem sum_eq_lem_1576 (hA : CoreArithmeticEchelonNs A γ) (hφ : CoreArithmeticEchelonNs2 k φ.1) {n : Fin k → ℕ}
    (hb : ∀ a, CoreArithmeticEchelonNs2 (n a) (b a).1) (hn : ∀ (j : ℕ) (z : A), CoreArithmeticEchelonNs2 j z.1 → ∃ a e, e * k + n a = j) (m : ℕ)
    (y : A) (hy : CoreArithmeticEchelonNs4 (m - 1) y.1) : ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a := by
  classical
  induction m generalizing y with
  | zero => exact ⟨0, by simpa using hA.polynomial_rings_eq_zero_lem_8 y.2 (by simpa using hy)⟩
  | succ m ih =>
    replace hy : CoreArithmeticEchelonNs4 m y.1 := hy.mono (by omega)
    by_cases hc : y.1.coeff (-m) = 0
    · exact ih y (hy.abs_eq_lem_28 hc)
    obtain ⟨a, e, he⟩ := hn m ((y.1.coeff (-m))⁻¹ • y) (by
      rw [core_arithmetic_mem_lem_12]
      exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩)
    have hz : CoreArithmeticEchelonNs2 m (φ ^ e * b a).1 := he ▸ (hφ.pow e).mul (hb a)
    obtain ⟨q, hq⟩ := ih (y - y.1.coeff (-m) • (φ ^ e * b a)) (by
      rw [Subalgebra.coe_sub, core_arithmetic_mem_lem_12]
      exact hz.coeff_eq_lem_314 hy)
    refine ⟨q + Pi.single a (C (y.1.coeff (-m)) * X ^ e), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← hq]
    rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    simp [Algebra.smul_def, mul_assoc]

theorem core_arithmetic_exists_lem_422 (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) :
    ∃ (n : Fin k → ℕ) (b : Fin k → A), CoreArithmeticNs2444 n (fun a => (b a).1) ∧ LinearRecurrenceNs4 φ b := by
  classical
  have hex : ∀ a : Fin k, ∃ n : ℕ, n % k = a ∧ ∃ y : A, CoreArithmeticEchelonNs2 n y.1 := fun a =>
    ⟨a * (k + 1), by rw [Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2], f ^ (a : ℕ), hf.pow a⟩
  choose b hb using fun a => (Nat.find_spec (hex a)).2
  have hn : ∀ a, Nat.find (hex a) % k = a := fun a => (Nat.find_spec (hex a)).1
  have hg : CoreArithmeticNs2444 (fun a => Nat.find (hex a)) fun a => (b a).1 :=
    ⟨hb, fun a a' h => Fin.ext ((hn a).symm.trans (Eq.trans h (hn a')))⟩
  refine ⟨_, b, hg, fun y => existsUnique_of_exists_of_unique ?_ fun q q' hq hq' => ?_⟩
  · obtain ⟨m, hm⟩ := core_arithmetic_iff_lem_604 y.1
    refine sum_eq_lem_1576 hA hφ hb (fun j z hz => ?_) (m + 1) y (hm.mono (by omega))
    let a : Fin k := ⟨j % k, Nat.mod_lt j hk⟩
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' (Nat.find_min' (hex a) ⟨rfl, z, hz⟩)).1 (hn a)
    have hle : Nat.find (hex a) ≤ j := Nat.find_min' (hex a) ⟨rfl, z, hz⟩
    exact ⟨a, e, by rw [mul_comm, ← he, Nat.sub_add_cancel hle]⟩
  · refine sub_eq_zero.1 (hg.polynomial_rings_eq_zero_lem_8 hφ ?_)
    have h := congrArg Subtype.val (hq.symm.trans hq')
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, mvpoly_poly_exists_lem_72] at h
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
