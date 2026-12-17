import Mathlib

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyIdealNs15

variable {L : Type} [Field L]

theorem eval_eq_lem_43 {G : MvPolynomial (Fin 3) L} {a : ℕ} (hG : G.IsHomogeneous a)
    (t : L) (x : Fin 3 → L) : eval (t • x) G = t ^ a * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hd]
  ring

theorem mvpoly_eq_lem_161 : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private noncomputable def mvpolyAlgHomAevalDef_2 : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 0 then 0 else X i

private noncomputable def mvpolyAlgHomAevalDef_37 : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then X i else 0

theorem mvpoly_ideal_le_lem_10 :
    3 ≤ (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)).height := by
  have hcomp : (mvpolyAlgHomAevalDef_37 (L := L)).comp mvpolyAlgHomAevalDef_2 = mvpolyAlgHomAevalDef_37 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [mvpolyAlgHomAevalDef_2, mvpolyAlgHomAevalDef_37]
  have aux_sym_398 : (aeval (0 : Fin 3 → L)).comp (mvpolyAlgHomAevalDef_37 (L := L)) = aeval 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [mvpolyAlgHomAevalDef_37]
  set aux_sym_918 : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (mvpolyAlgHomAevalDef_2 (L := L))
  set aux_sym_3199 : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (mvpolyAlgHomAevalDef_37 (L := L))
  have aux_sym_3145 : (⊥ : Ideal (MvPolynomial (Fin 3) L)) < aux_sym_918 := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨bot_le, X 0, ?_, ?_⟩
    · simp [aux_sym_918, mvpolyAlgHomAevalDef_2]
    · simp [X_ne_zero]
  have h12 : aux_sym_918 < aux_sym_3199 := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 1, ?_, ?_⟩
    · have hp' : mvpolyAlgHomAevalDef_2 p = 0 := hp
      show mvpolyAlgHomAevalDef_37 p = 0
      rw [← AlgHom.congr_fun hcomp p, AlgHom.comp_apply, hp', map_zero]
    · simp [aux_sym_3199, mvpolyAlgHomAevalDef_37]
    · simp [aux_sym_918, mvpolyAlgHomAevalDef_2, X_ne_zero]
  have h23 : aux_sym_3199 < vanishingIdeal L ({0} : Set (Fin 3 → L)) := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 2, ?_, ?_⟩
    · have hp' : mvpolyAlgHomAevalDef_37 p = 0 := hp
      rw [mem_vanishingIdeal_singleton_iff, ← AlgHom.congr_fun aux_sym_398 p, AlgHom.comp_apply, hp',
        map_zero]
    · simp
    · simp [aux_sym_3199, mvpolyAlgHomAevalDef_37, X_ne_zero]
  have : aux_sym_918.IsPrime := RingHom.ker_isPrime _
  have : aux_sym_3199.IsPrime := RingHom.ker_isPrime _
  have a1 := Ideal.height_add_one_le_of_lt_of_isPrime aux_sym_3145
  have a2 := Ideal.height_add_one_le_of_lt_of_isPrime h12
  have a3 := Ideal.height_add_one_le_of_lt_of_isPrime h23
  rw [Ideal.height_bot, zero_add] at a1
  calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ aux_sym_918.height + 1 + 1 := by gcongr
    _ ≤ aux_sym_3199.height + 1 := by gcongr
    _ ≤ _ := a3

theorem eval_eq_zero_of_mvpoly_lem_3 [IsAlgClosed L] {a b : ℕ} {G H : MvPolynomial (Fin 3) L} (ha : 0 < a)
    (hb : 0 < b) (hG : G.IsHomogeneous a) (hH : H.IsHomogeneous b) :
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0 := by
  classical
  by_contra hcon
  simp only [ne_eq, not_exists, not_and] at hcon
  set m0 : Ideal (MvPolynomial (Fin 3) L) := vanishingIdeal L ({0} : Set (Fin 3 → L)) with hm0
  set I : Ideal (MvPolynomial (Fin 3) L) :=
    Ideal.span ((({G, H} : Finset (MvPolynomial (Fin 3) L))) : Set (MvPolynomial (Fin 3) L))
    with hI
  have h_step_41509 : eval 0 G = 0 := by
    simpa [zero_pow ha.ne'] using eval_eq_lem_43 hG 0 0
  have h_step_8519 : eval 0 H = 0 := by
    simpa [zero_pow hb.ne'] using eval_eq_lem_43 hH 0 0
  have hIm : I ≤ m0 := by
    rw [hI, Ideal.span_le]
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> rw [hm0, SetLike.mem_coe, mem_vanishingIdeal_singleton_iff] <;>
      assumption
  have h_step_3470 : m0 ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    apply vanishingIdeal_anti_mono
    intro x hx
    rw [hI, zeroLocus_span] at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq_or_imp, forall_eq] at hx
    by_contra hx0
    exact hcon x hx0 hx.1 hx.2
  have aux_sym_2099 : m0 ∈ I.minimalPrimes :=
    ⟨⟨inferInstance, hIm⟩, fun q hq _ => le_trans h_step_3470 (hq.1.radical_le_iff.mpr hq.2)⟩
  have h2 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset aux_sym_2099
  have h3 := mvpoly_ideal_le_lem_10 (L := L)
  have hc : (({G, H} : Finset (MvPolynomial (Fin 3) L)).card : ℕ∞) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have := h3.trans (h2.trans hc)
  norm_num at this

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyIdealNs15
