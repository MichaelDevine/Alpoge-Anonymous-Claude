module
public import Proofs.NumberField.NumberFieldMvpolyPoly91

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open MvPolynomial AuxNs477 AuxNs5658

variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d) (β : F)

private theorem exists_of_mvpoly_aeval_lem_3 {j : ℕ} {a : AlgebraicClosure F}
    (h0 : aeval ![a, 1] (f.mvpolyDef_230 β j) = 0)
    (h1 : aeval ![a, 1] (pderiv 0 (f.mvpolyDef_230 β j)) ≠ 0) : ∃ τ, f.mvpolyAevalDef_30 β τ a := by
  classical
  have hex : ∃ s, aeval ![a, 1] (f.mvpolyDef_230 β s) = 0 := ⟨j, h0⟩
  obtain ⟨τ, h_step_31128, h_step_49853⟩ : ∃ τ, aeval ![a, 1] (f.mvpolyDef_230 β τ) = 0 ∧
      ∀ s < τ, aeval ![a, 1] (f.mvpolyDef_230 β s) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have h_step_51753 : τ ≤ j := not_lt.mp fun h => h_step_49853 j h h0
  refine ⟨τ, ⟨h_step_31128, h_step_49853⟩, fun aux_sym_6653 => h1 ?_⟩
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  set y : Fin 2 → AlgebraicClosure F := fun e => aeval ![a, 1] (f.mvpolyDef_14 τ e) with hy
  have h_step_48803 : y ≠ 0 := by rw [hy, aeval_eq_lem_121]; exact aux_ne_zero_lem_1086 f τ hx
  have h_step_52303 : y 0 = algebraMap F _ β * y 1 := by
    have := h_step_31128
    simp only [mvpolyDef_230, map_sub, map_mul, aeval_C] at this
    rw [sub_eq_zero] at this
    simpa only [hy] using this
  have hy1 : y 1 ≠ 0 := fun h => h_step_48803 (by funext e; fin_cases e <;> simp [h_step_52303, h])
  have hj : j = (j - τ) + τ := by omega
  have hT : aeval y (f.mvpolyDef_230 β (j - τ)) = 0 := by
    have := h0
    rwa [hj, aux_eq_lem_7918, aeval_bind₁] at this
  have hfac := (mvpoly_aeval_eq_lem_12 (Ψ := f.mvpolyDef_14 τ) (f.aux_lem_25367 β (j - τ))
    (x := ![a, 1]) (y := y) (fun e => rfl) hT).1
  have hW : y 1 * aeval ![a, 1] (pderiv 0 (f.mvpolyDef_14 τ 0)) -
      y 0 * aeval ![a, 1] (pderiv 0 (f.mvpolyDef_14 τ 1)) = 0 := by
    simp only [mvpolyDef_230, map_sub, pderiv_C_mul, map_mul, aeval_C] at aux_sym_6653
    rw [h_step_52303]
    linear_combination y 1 * aux_sym_6653
  rw [hW, mul_zero, ← aux_eq_lem_7918, ← hj] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hy1

private theorem aux_exists_lem_61 {j : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (hx1 : x 1 ≠ 0) (h : f.mvpolyAevalDef_74 β j x) : ∃ τ, f.mvpolyAevalDef_30 β τ (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.aux_lem_25367 β j
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_eq_of_mvpoly_lem_114 hG] at h0
  rw [hx, aeval_eq_of_mvpoly_lem_114 hG.pderiv] at hk
  have h_step_51736 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine exists_of_mvpoly_aeval_lem_3 f β h_step_51736 fun aux_sym_6653 => ?_
  have he := mvpoly_aeval_eq_lem_133 hG ![x 0 / x 1, 1]
  rw [h_step_51736, mul_zero, aux_sym_6653, mul_zero, zero_add] at he
  have aux_sym_7719 : aeval ![x 0 / x 1, 1] (pderiv 1 (f.mvpolyDef_230 β j)) = 0 := by simpa using he
  fin_cases k
  · exact hk (by simp [aux_sym_6653])
  · exact hk (by simp [aux_sym_7719])

private theorem aux_lem_14768 (τ : ℕ) : {a | f.mvpolyAevalDef_30 β τ a}.Finite := by
  by_cases hP : aux_sym_8476 (f.mvpolyDef_230 β τ) = 0
  · refine Set.finite_empty.subset fun a ha => ha.2 ?_
    rw [← aeval_eq_lem_45, ← mvpoly_poly_eq_lem, hP]
    simp
  · refine ((aux_sym_8476 (f.mvpolyDef_230 β τ)).rootSet_finite (AlgebraicClosure F)).subset fun a ha => ?_
    rw [Polynomial.mem_rootSet, aeval_eq_lem_45]
    exact ⟨hP, ha.1.1⟩

private theorem aux_exists_lem_250 (h_step_14909 : f.auxDef_6139 β) (L : ℕ) :
    ∃ i ≥ L, ∃ a, f.mvpolyAevalDef_30 β i a := by
  by_contra! hL
  have hsub : {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
      P.rep 1 = 0}.Subsingleton := by
    intro P hP Q hQ
    have h_step_17208 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by funext e; fin_cases e <;> simp_all)
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    funext e
    fin_cases e <;> simp_all
  have hinj : Set.InjOn
      (fun P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) =>
        P.rep 0 / P.rep 1)
      ({P | ∃ i, f.mvpolyAevalDef_74 β i P.rep} \ {P | P.rep 1 = 0}) := by
    intro P hP Q hQ hPQ
    have hP1 : P.rep 1 ≠ 0 := hP.2
    have h_step_8187 : Q.rep 1 ≠ 0 := hQ.2
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    simp only at hPQ
    rw [div_eq_div_iff hP1 h_step_8187] at hPQ
    funext e
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_eq_iff h_step_8187]
      linear_combination -hPQ
    · exact div_mul_cancel₀ _ h_step_8187
  refine ((h_step_14909.sdiff hsub.finite).image hinj) (((Set.finite_Iio L).biUnion
    fun τ _ => aux_lem_14768 f β τ).subset ?_)
  rintro _ ⟨P, ⟨⟨j, hj⟩, hP1⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := aux_exists_lem_61 f β hP1 hj
  refine Set.mem_biUnion (x := τ) ?_ hτ
  by_contra h
  exact hL τ (not_lt.mp h) _ hτ

private theorem aux_lem_6201 {s : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (h : f.mvpolyAevalDef_74 β (s + 1) x) : f.mvpolyAevalDef_74 β s (f.aevalDef_9 x) := by
  obtain ⟨h0, k, hk⟩ := h
  have hT : f.mvpolyDef_230 β (s + 1) = bind₁ f.form (f.mvpolyDef_230 β s) := by
    rw [aux_eq_lem_7918, aux_eq_lem_10156]
  have aux_sym_398 : ∀ G, aeval x (bind₁ f.form G) = aeval (f.aevalDef_9 x) G := fun G => by
    rw [aeval_bind₁]
    rfl
  refine ⟨by rw [← aux_sym_398, ← hT]; exact h0, ?_⟩
  by_contra! aux_sym_3246
  apply hk
  rw [hT, mvpoly_sum_eq_lem_8]
  simp [Fin.sum_univ_two, aux_sym_398, aux_sym_3246]

private theorem aux_lem_18234 {s : ℕ} (k : ℕ) {x : Fin 2 → AlgebraicClosure F}
    (h : f.mvpolyAevalDef_74 β (s + k) x) : f.mvpolyAevalDef_74 β s (f.aevalDef_9^[k] x) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (aux_lem_6201 f β h)

theorem aux_lem_2210 : numberFieldAevalDef := by
  intro F _ _ d f β _ h_step_14909 i
  obtain ⟨j, hj, a, ha⟩ := aux_exists_lem_250 f β h_step_14909 i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  refine ⟨f.aevalDef_9^[k] ![a, 1], aux_ne_zero_lem_1086 f k hx,
    aux_lem_18234 f β k ⟨ha.1.1, 0, ha.2⟩, fun s hs => ?_⟩
  rw [aeval_eq_lem_15]
  exact ha.1.2 _ (by omega)

end AuxNs3019.AuxNs1893
