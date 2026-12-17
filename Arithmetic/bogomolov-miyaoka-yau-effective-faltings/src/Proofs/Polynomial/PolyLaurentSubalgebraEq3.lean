import Proofs.Polynomial.PolyLaurentFilterDefs

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

private theorem poly_complex_eq_lem_17 (hA : AuxNs923 A γ) (hφ : AuxNs2916 k φ.1) {n : Fin k → ℕ}
    (hb : ∀ a, AuxNs2916 (n a) (b a).1) (hn : ∀ (j : ℕ) (z : A), AuxNs2916 j z.1 → ∃ a e, e * k + n a = j) (m : ℕ)
    (y : A) (hy : AuxNs3860 (m - 1) y.1) : ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a := by
  classical
  induction m generalizing y with
  | zero => exact ⟨0, by simpa using hA.aux_eq_zero_lem_13 y.2 (by simpa using hy)⟩
  | succ m ih =>
    replace hy : AuxNs3860 m y.1 := hy.mono (by omega)
    by_cases hc : y.1.coeff (-m) = 0
    · exact ih y (hy.aux_lem_478 hc)
    obtain ⟨a, e, he⟩ := hn m ((y.1.coeff (-m))⁻¹ • y) (by
      rw [laurent_eq_of_subalgebra_lem]
      exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩)
    have hz : AuxNs2916 m (φ ^ e * b a).1 := he ▸ (hφ.pow e).mul (hb a)
    obtain ⟨q, hq⟩ := ih (y - y.1.coeff (-m) • (φ ^ e * b a)) (by
      rw [Subalgebra.coe_sub, laurent_eq_of_subalgebra_lem]
      exact hz.coeff_lem_25 hy)
    refine ⟨q + Pi.single a (C (y.1.coeff (-m)) * X ^ e), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← hq]
    rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    simp [Algebra.smul_def, mul_assoc]

theorem aux_exists_lem_175 (hA : AuxNs923 A γ) (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) :
    ∃ (n : Fin k → ℕ) (b : Fin k → A), AuxNs4188 n (fun a => (b a).1) ∧ AuxNs146 φ b := by
  classical
  have hex : ∀ a : Fin k, ∃ n : ℕ, n % k = a ∧ ∃ y : A, AuxNs2916 n y.1 := fun a =>
    ⟨a * (k + 1), by rw [Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2], f ^ (a : ℕ), hf.pow a⟩
  choose b hb using fun a => (Nat.find_spec (hex a)).2
  have hn : ∀ a, Nat.find (hex a) % k = a := fun a => (Nat.find_spec (hex a)).1
  have hg : AuxNs4188 (fun a => Nat.find (hex a)) fun a => (b a).1 :=
    ⟨hb, fun a a' h => Fin.ext ((hn a).symm.trans (Eq.trans h (hn a')))⟩
  refine ⟨_, b, hg, fun y => existsUnique_of_exists_of_unique ?_ fun q q' hq hq' => ?_⟩
  · obtain ⟨m, hm⟩ := exists_of_laurent_lem_2 y.1
    refine poly_complex_eq_lem_17 hA hφ hb (fun j z hz => ?_) (m + 1) y (hm.mono (by omega))
    let a : Fin k := ⟨j % k, Nat.mod_lt j hk⟩
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' (Nat.find_min' (hex a) ⟨rfl, z, hz⟩)).1 (hn a)
    have hle : Nat.find (hex a) ≤ j := Nat.find_min' (hex a) ⟨rfl, z, hz⟩
    exact ⟨a, e, by rw [mul_comm, ← he, Nat.sub_add_cancel hle]⟩
  · refine sub_eq_zero.1 (hg.aux_eq_zero_lem_13 hφ ?_)
    have h := congrArg Subtype.val (hq.symm.trans hq')
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, aeval_eq_lem_38] at h
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]

end aux_sym_5167.aux_sym_7962.AuxNs5282
