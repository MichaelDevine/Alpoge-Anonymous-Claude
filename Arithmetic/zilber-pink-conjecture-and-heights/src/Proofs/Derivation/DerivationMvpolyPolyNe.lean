import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace aux_sym_8266.aux_sym_6392.AuxNs1058

open aux_sym_8266.aux_sym_6392

variable {l : ℂ} (Λ : AuxNs420 l)

theorem aux_ne_lem_237 (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem aux_ne_lem_96 {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem aux_ne_lem_259 {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem mvpoly_eq_zero_lem_31 (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.aux_sym_2286 i (MvPolynomial.X k) = 0 := by
  simp only [AuxNs420.aux_sym_2286, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem mvpoly_poly_eq_lem_26 (j : Fin 4) (k : Fin 8) :
    Λ.aux_sym_2286 j (MvPolynomial.X k) = 2 * aux_sym_5721 j * (Pi.single (Fin.castAdd 4 j) (1 : aux_sym_7951) : Fin 8 → aux_sym_7951) k +
      Polynomial.aeval (aux_sym_1878 j) (Polynomial.derivative (Λ.aux_sym_3081 j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : aux_sym_7951) : Fin 8 → aux_sym_7951) k := by
  simp only [AuxNs420.aux_sym_2286, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem aux_eq_zero_lem_709 {i j : Fin 4} (h : i ≠ j) : Λ.aux_sym_2286 i (aux_sym_1878 j) = 0 :=
  mvpoly_eq_zero_lem_31 Λ i _ (aux_ne_lem_96 (Ne.symm h)) (aux_ne_lem_237 j i)

theorem aux_eq_zero_lem_921 {i j : Fin 4} (h : i ≠ j) : Λ.aux_sym_2286 i (aux_sym_5721 j) = 0 :=
  mvpoly_eq_zero_lem_31 Λ i _ (fun e => aux_ne_lem_237 i j e.symm) (aux_ne_lem_259 (Ne.symm h))

theorem mvpoly_eq_zero_lem_9 {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.aux_sym_2286 i (Λ.aux_sym_2286 j (MvPolynomial.X k)) = 0 := by
  have hx := aux_eq_zero_lem_709 Λ h
  have hy := aux_eq_zero_lem_921 Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.aux_sym_2286 i (Polynomial.aeval (aux_sym_1878 j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.aux_sym_2286 i (2 * aux_sym_5721 j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [mvpoly_poly_eq_lem_26]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem aux_eq_zero_lem_423 (i j : Fin 4) : ⁅Λ.aux_sym_2286 i, Λ.aux_sym_2286 j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, mvpoly_eq_zero_lem_9 Λ h k, mvpoly_eq_zero_lem_9 Λ (Ne.symm h) k, sub_zero]
    rfl

theorem of_complex_lem_83 (v w : Fin 4 → ℂ) : ⁅Λ.aux_sym_3308 v, Λ.aux_sym_3308 w⁆ = 0 := by
  simp only [AuxNs420.aux_sym_3308, sum_lie, lie_sum, smul_lie, lie_smul, aux_eq_zero_lem_423, smul_zero,
    Finset.sum_const_zero]

theorem complex_lem_256 (v w : Fin 4 → ℂ) :
    Commute (Λ.aux_sym_3308 v : Module.End ℂ aux_sym_7951) (Λ.aux_sym_3308 w : Module.End ℂ aux_sym_7951) := by
  have h := congrArg (fun D : Derivation ℂ aux_sym_7951 aux_sym_7951 => (D : Module.End ℂ aux_sym_7951)) (of_complex_lem_83 Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.aux_sym_3308 v : Module.End ℂ aux_sym_7951) * (Λ.aux_sym_3308 w : Module.End ℂ aux_sym_7951) -
      (Λ.aux_sym_3308 w : Module.End ℂ aux_sym_7951) * (Λ.aux_sym_3308 v : Module.End ℂ aux_sym_7951) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem eq_of_complex_lem_349 (v w : Fin 4 → ℂ) (c : ℂ) : Λ.aux_sym_3308 (v + c • w) = Λ.aux_sym_3308 v + c • Λ.aux_sym_3308 w := by
  simp only [AuxNs420.aux_sym_3308, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem complex_lem_132 (a : ℂ) (k : ℕ) (P : aux_sym_7951) :
    (⇑(Λ.aux_sym_3308 (Λ.aux_sym_3055 + a • Λ.aux_sym_2416)))^[k] P =
      ((a • (Λ.aux_sym_3308 Λ.aux_sym_2416 : Module.End ℂ aux_sym_7951) + (Λ.aux_sym_3308 Λ.aux_sym_3055 : Module.End ℂ aux_sym_7951)) ^ k) P := by
  have e : (Λ.aux_sym_3308 (Λ.aux_sym_3055 + a • Λ.aux_sym_2416) : Module.End ℂ aux_sym_7951) =
      a • (Λ.aux_sym_3308 Λ.aux_sym_2416 : Module.End ℂ aux_sym_7951) + (Λ.aux_sym_3308 Λ.aux_sym_3055 : Module.End ℂ aux_sym_7951) := by
    rw [eq_of_complex_lem_349, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem of_complex_lem_498 (D : Derivation ℂ aux_sym_7951 aux_sym_7951) (k : ℕ) (P : aux_sym_7951) :
    (⇑D)^[k] P = ((D : Module.End ℂ aux_sym_7951) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end aux_sym_8266.aux_sym_6392.AuxNs1058

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs1058

theorem aux_lem_21498 : aux_sym_8266.aux_sym_6392.A.mvpolyComplexAevalDef_14 := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ aux_sym_7951 := (Λ.aux_sym_3308 Λ.aux_sym_3055 : Module.End ℂ aux_sym_7951) with hA
  set B : Module.End ℂ aux_sym_7951 := (Λ.aux_sym_3308 Λ.aux_sym_2416 : Module.End ℂ aux_sym_7951) with hB
  have hAB : Commute A B := complex_lem_256 Λ Λ.aux_sym_3055 Λ.aux_sym_2416
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.aux_decl_421 ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have aux_sym_398 : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [complex_lem_132, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
    rw [← h0]
    simp only [Q, c, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.sum_apply, map_sum,
      smul_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.natCast_apply,
      map_nsmul, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul]
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (T + 1)).image (fun n : ℕ => (n : ℂ)))
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact aux_sym_398 a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have h_step_36023 := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h_step_36023
  rw [Finset.sum_eq_single (κ 1)] at h_step_36023
  · rw [if_pos rfl] at h_step_36023
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp h_step_36023).resolve_left hch
    simp only [c] at hc
    have aux_sym_9143 : k - κ 1 = κ 0 := by omega
    rw [aux_sym_9143, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [AuxNs420.aux_sym_7216, Function.comp_apply, of_complex_lem_498, of_complex_lem_498]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end aux_sym_8266.aux_sym_6392
