import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_2578 : IsArtinGaloisEqPred2062 := by
  intro hP L Ω F _ _ _ _ _ b hb w z h
  have core_arithmetic_ne_zero_lem_632 := hP L Ω b hb
  have := hb.closed
  have h1 : ∀ p, w (aeval z p) = mvpolyPolySuppDef_90 b p := fun p => by
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => simp [(core_arithmetic_ne_zero_lem_632.zero 0).2 rfl]
    | unit u hu =>
      obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 hu
      rw [aeval_C, (h c).1, core_arithmetic_ne_zero_lem_632.const]
    | mul p q _ hq ih =>
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_pos_of_irreducible hq).ne'
      obtain ⟨u, rfl⟩ := dvd_iff_isRoot.2 hc
      obtain ⟨e, -, rfl⟩ := Polynomial.isUnit_iff.1 ((hq.isUnit_or_isUnit rfl).resolve_left (not_isUnit_X_sub_C c))
      simp only [map_mul, map_sub, aeval_X, aeval_C, core_arithmetic_ne_zero_lem_632.mul, core_arithmetic_ne_zero_lem_632.lin, core_arithmetic_ne_zero_lem_632.const, ih, (h c).2, (h e).1]
  have h2 : Transcendental Ω z := fun ⟨p, hp, h0⟩ => hp ((core_arithmetic_ne_zero_lem_632.zero p).1 (by rw [← h1, h0, map_zero]))
  refine ⟨h1, h2, fun J _ r => ?_⟩
  have one : ∀ r : Ω⟮z⟯, ∃ p q : Polynomial Ω, mvpolyPolySuppDef_90 b q = 1 ∧ (r : F) * aeval z q = aeval z p := fun r => by
    obtain ⟨p, q, hr⟩ := (mem_adjoin_simple_iff Ω r.1).1 r.2
    by_cases hq : q = 0
    · exact ⟨0, C 1, by rw [core_arithmetic_ne_zero_lem_632.const, map_one], by simp [hr, hq]⟩
    · obtain ⟨k, hk⟩ := core_arithmetic_ne_zero_lem_632.core_arithmetic_le_of_exp_norm_lem q
      have matrixLinearDef_936 : mvpolyPolySuppDef_90 b q ≠ 0 := fun h0 => hq ((core_arithmetic_ne_zero_lem_632.zero q).1 h0)
      have q0 : aeval z q ≠ 0 := fun h0 => h2 ⟨q, hq, h0⟩
      refine ⟨C (q.coeff k)⁻¹ * p, C (q.coeff k)⁻¹ * q,
        by rw [core_arithmetic_ne_zero_lem_632.mul, core_arithmetic_ne_zero_lem_632.const, map_inv₀, ← hk, inv_mul_cancel₀ matrixLinearDef_936], ?_⟩
      rw [hr, map_mul, map_mul]
      field_simp
  choose p q hq hr using one
  have := Fintype.ofFinite J
  have hQ : mvpolyPolySuppDef_90 b (∏ j, q (r j)) = 1 := by simp [← h1, map_prod, fun j => (h1 _).trans (hq (r j))]
  refine ⟨fun j => p (r j) * ∏ i ∈ Finset.univ.erase j, q (r i), _, hQ, fun j => ?_⟩
  have e : (r j : F) * aeval z (∏ j, q (r j)) = aeval z (p (r j) * ∏ i ∈ Finset.univ.erase j, q (r i)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, ← mul_assoc, hr]
  exact ⟨by rw [← h1, ← e, map_mul, h1, hQ, mul_one], e⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
