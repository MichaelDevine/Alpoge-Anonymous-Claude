import Mathlib
import Proofs.NumberField.NumberFieldDerivationMvpoly12

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.DerivationMvpolyNs33

open MvPolynomial

noncomputable section

section AuxNs5078

variable {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem mvpoly_eval_eq_of_derivation_lem_3 (φ : R →+* aux_sym_9700) (η : Fin 10 → aux_sym_9700) (δ : Derivation ℚ aux_sym_9700 aux_sym_9700)
    (hφ : ∀ r, δ (φ r) = 0) (G : MvPolynomial (Fin 10) R) :
    δ (eval₂ φ η G) = ∑ m, eval₂ φ η (pderiv m G) * δ (η m) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [Finset.sum_congr rfl (fun m _ => by rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, add_mul])]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ m, eval₂ φ η p * eval₂ φ η (pderiv m (X k)) * δ (η m) = eval₂ φ η p * δ (η k) := by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [pderiv_X_of_ne hb.symm]; simp) (by simp)]
      simp
    rw [h2]
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => by ring)

omit [IsDomain R] [CharZero R] in
theorem mvpoly_eq_zero_of_finset_coeff_lem (S : Finset (Fin 10)) (G : MvPolynomial (Fin 10) R)
    (hS : ∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) (m : Fin 10) (hm : m ∉ S) : pderiv m G = 0 := by
  ext α
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : G.coeff (α + Finsupp.single m 1) = 0
  · rw [h, zero_mul]
  · have := hS _ h m hm
    simp at this

theorem mvpoly_coeff_ne_zero_of_derivation_lem_2 (φ : R →+* aux_sym_9700) (η : Fin 10 → aux_sym_9700) (S : Finset (Fin 10)) (δ : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700)
    (hφ : ∀ j ∈ S, ∀ r, δ j (φ r) = 0)
    (hη : ∀ j ∈ S, ∀ m ∈ S, δ j (η m) = if m = j then 1 else 0) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 10) R), G.totalDegree < n → G ≠ 0 →
      (∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) → eval₂ φ η G = 0 →
        ∃ α, G.coeff α ≠ 0 ∧ φ (G.coeff α) = 0 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ n ih =>
    intro G aux_sym_8921 hG hS aux_sym_398
    by_cases hj : ∃ j ∈ S, pderiv j G ≠ 0
    · obtain ⟨j, h_step_47315, hj0⟩ := hj
      have hsupp : ∀ α, (pderiv j G).coeff α ≠ 0 → G.coeff (α + Finsupp.single j 1) ≠ 0 := by
        intro α h h'
        rw [coeff_pderiv, h', zero_mul] at h
        exact h rfl
      have h_step_13311 : (pderiv j G).totalDegree < n := by
        obtain ⟨α0, hα0⟩ : ∃ α, (pderiv j G).coeff α ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hj0 (MvPolynomial.ext _ _ (fun α => by rw [hc α, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))
        have key : ∀ α, (pderiv j G).coeff α ≠ 0 → (α.sum fun _ e => e) < n := by
          intro α hα
          have h1 := le_totalDegree (mem_support_iff.mpr (hsupp α hα))
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
          omega
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (key α0 hα0)
        unfold totalDegree
        rw [Finset.sup_lt_iff (by simpa using hn)]
        intro α hα
        exact key α (mem_support_iff.mp hα)
      have hS' : ∀ α, (pderiv j G).coeff α ≠ 0 → ∀ m ∉ S, α m = 0 := by
        intro α hα m hm
        have := hS _ (hsupp α hα) m hm
        simp only [Finsupp.add_apply] at this
        omega
      have h_step_33668 : eval₂ φ η (pderiv j G) = 0 := by
        have h1 := mvpoly_eval_eq_of_derivation_lem_3 φ η (δ j) (hφ j h_step_47315) G
        rw [aux_sym_398, Derivation.map_zero, Finset.sum_eq_single j] at h1
        · rw [hη j h_step_47315 j h_step_47315, if_pos rfl, mul_one] at h1
          exact h1.symm
        · intro b _ hb
          by_cases h_step_23559 : b ∈ S
          · rw [hη j h_step_47315 b h_step_23559, if_neg hb, mul_zero]
          · rw [mvpoly_eq_zero_of_finset_coeff_lem S G hS b h_step_23559, eval₂_zero, zero_mul]
        · simp
      obtain ⟨α, hα, h_step_33254⟩ := ih _ h_step_13311 hj0 hS' h_step_33668
      refine ⟨α + Finsupp.single j 1, hsupp α hα, ?_⟩
      rw [coeff_pderiv, map_mul] at h_step_33254
      rcases mul_eq_zero.mp h_step_33254 with h | h
      · exact h
      · exfalso
        rw [map_add, map_natCast, map_one] at h
        exact (Nat.cast_add_one_ne_zero (α j)) h
    · push Not at hj
      have aux_sym_6647 : ∀ α, G.coeff α ≠ 0 → α = 0 := by
        intro α hα
        ext m
        by_cases hm : m ∈ S
        · by_contra aux_sym_8036
          simp only [Finsupp.coe_zero, Pi.zero_apply] at aux_sym_8036
          have h1 : (pderiv m G).coeff (α - Finsupp.single m 1) ≠ 0 := by
            rw [coeff_pderiv]
            have hle : Finsupp.single m 1 ≤ α :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr aux_sym_8036)
            rw [tsub_add_cancel_of_le hle]
            refine mul_ne_zero hα ?_
            have hm1 : (α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 = α m := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [show (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m : ℕ) : R) + 1 =
                (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 : ℕ) : R) by push_cast; ring, hm1]
            exact_mod_cast aux_sym_8036
          rw [hj m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact h1 rfl
        · simpa using hS α hα m hm
      have h0 : G.coeff 0 ≠ 0 := by
        by_contra hc
        apply hG
        ext α
        by_cases hα : G.coeff α = 0
        · rw [hα, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [aux_sym_6647 α hα] at hα; exact absurd hc hα
      refine ⟨0, h0, ?_⟩
      rw [eval₂_eq, Finset.sum_eq_single 0] at aux_sym_398
      · simpa using aux_sym_398
      · intro b hb aux_sym_989
        exact absurd (aux_sym_6647 b (mem_support_iff.mp hb)) aux_sym_989
      · intro h; exact absurd (mem_support_iff.mpr h0) h

end AuxNs5078

end

end aux_sym_8266.M.DerivationMvpolyNs33

namespace aux_sym_8266.M.DerivationMvpolyNs33

open MvPolynomial

noncomputable section

section Chain

variable {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700]

theorem aeval_eq_of_derivation_lem_2 (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (aux_sym_6666 : Fin 5 → aux_sym_9700)
    (hd : ∀ k, d (aux_sym_6666 k) = d (aux_sym_6666 0) * aeval aux_sym_6666 (D ℚ (X k))) (B : auxDef_8039 ℚ) :
    d (aeval aux_sym_6666 B) = d (aux_sym_6666 0) * aeval aux_sym_6666 (D ℚ B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hd k, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem aeval_eq_lem_146 (aux_sym_6666 : Fin 5 → aux_sym_9700) : aeval aux_sym_6666 (D ℚ (X 0)) = 1 := by
  simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

theorem aeval_eq_lem_126 (aux_sym_6666 : Fin 5 → aux_sym_9700) : aeval aux_sym_6666 (D ℚ (X 1)) = -(2 * aux_sym_6666 1 ^ 2 * (2 * aux_sym_6666 0 - 1)) := by
  simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

theorem aeval_eq_lem_140 (aux_sym_6666 : Fin 5 → aux_sym_9700) (k : Fin 5) : aeval aux_sym_6666 (D ℚ (X k)) = aeval aux_sym_6666 (D ℤ (X k)) := by
  fin_cases k <;> simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

theorem eq_of_derivation_aeval_lem (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (aux_sym_6666 : Fin 5 → aux_sym_9700) (h : aeval aux_sym_6666 (aux_sym_6612 ℤ) = 0) :
    d (aux_sym_6666 1) = d (aux_sym_6666 0) * (-(2 * aux_sym_6666 1 ^ 2 * (2 * aux_sym_6666 0 - 1))) := by
  have h1 : 2 * aux_sym_6666 0 * (aux_sym_6666 0 - 1) * aux_sym_6666 1 - 1 = 0 := by simpa [aux_sym_6612, aux_sym_6285, aux_sym_2453] using h
  have d2 : d (2 : aux_sym_9700) = 0 := by
    have := d.map_natCast 2
    simpa using this
  have h2 := congrArg d h1
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero, d2] at h2
  linear_combination aux_sym_6666 1 * h2 - d (aux_sym_6666 1) * h1

theorem aux_lem_5196 (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (aux_sym_6666 : Fin 5 → aux_sym_9700) (hr : aeval aux_sym_6666 (aux_sym_6612 ℤ) = 0)
    (hn : aux_decl_582 d aux_sym_6666 0) : ∀ k, d (aux_sym_6666 k) = d (aux_sym_6666 0) * aeval aux_sym_6666 (D ℚ (X k)) := by
  intro k
  fin_cases k
  · simp [aeval_eq_lem_146]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [eq_of_derivation_aeval_lem d aux_sym_6666 hr, aeval_eq_lem_126]
  · have := hn 0
    rw [aeval_eq_lem_140]
    simpa [auxDef_9338] using this
  · have := hn 1
    rw [aeval_eq_lem_140]
    simpa [auxDef_9338] using this
  · have := hn 2
    rw [aeval_eq_lem_140]
    simpa [auxDef_9338] using this

theorem aux_lem_21324 (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (aux_sym_6666 : Fin 5 → aux_sym_9700)
    (hd : ∀ k, d (aux_sym_6666 k) = d (aux_sym_6666 0) * aeval aux_sym_6666 (D ℚ (X k))) (aux_sym_6653 : d (aux_sym_6666 0) ≠ 0) (B : auxDef_8039 ℚ)
    (hB : aeval aux_sym_6666 B = 0) : ∀ j, aeval aux_sym_6666 ((D ℚ)^[j] B) = 0 := by
  intro j
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := aeval_eq_of_derivation_lem_2 d aux_sym_6666 hd ((D ℚ)^[j] B)
    rw [ih, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left aux_sym_6653

theorem aeval_eq_zero_of_derivation_mvpoly_lem (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (u : Fin 2 → aux_sym_9700) (hu : ∀ b, d (u b) = 0)
    (r : MvPolynomial (Fin 2) ℚ) : d (aeval u r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hu k, mul_zero, mul_zero,
      add_zero]

theorem transfer {F : Type*} [Field F] [CharZero F] (y q : Fin 5 → F) (ξ : Fin 10 → F)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700)
    (hx : ∀ i, aeval ξ (lam i) = aux_sym_8266.E.auxDef_2825 y q i)
    (hG : ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0) (B : auxDef_8039 ℚ)
    (hB : aeval (aux_sym_8266.E.auxDef_2285 lam η) B = 0) : aeval y B = 0 := by
  set L : Fin 5 → MvPolynomial (Fin 10) ℚ := fun k => map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 k))
  have e1 : aeval (aux_sym_8266.E.auxDef_2285 lam η) B = aeval η (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval η (L k)) = aux_sym_8266.E.auxDef_2285 lam η := by
      funext k
      simp only [L, aux_sym_8266.E.auxDef_2285, aeval_map_algebraMap]
    rw [this]
  have e2 : aeval y B = aeval ξ (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval ξ (L k)) = y := by
      funext k
      simp only [L, aeval_map_algebraMap, hx, aux_sym_8266.E.auxDef_2825, Fin.append_left]
    rw [this]
  rw [e2]
  exact hG _ (e1 ▸ hB)

end Chain

end

end aux_sym_8266.M.DerivationMvpolyNs33

namespace aux_sym_8266.M.DerivationMvpolyNs33

open MvPolynomial aux_sym_8266.E aux_sym_8266.G

noncomputable section

section Rel

theorem aux_lem_25841 {j : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (h : AuxNs5705 j p) :
    AuxNs5705 j (map (algebraMap ℤ ℚ) p) := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hsupp : (map (algebraMap ℤ ℚ) p).support = p.support := support_map_of_injective p hinj
  have aux_sym_8921 : (map (algebraMap ℤ ℚ) p).totalDegree = p.totalDegree := by
    unfold totalDegree; rw [hsupp]
  obtain ⟨⟨aux_sym_6589, hc⟩, hpos⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_of_injective _ hinj]; exact aux_sym_6589
  · rw [aux_sym_8921, coeff_map]
    intro h0
    apply hc
    exact hinj (by rw [h0, map_zero])
  · rw [aux_sym_8921]; exact hpos

theorem mvpoly_le_lem_341 (p : MvPolynomial (Fin 10) ℤ) :
    (map (algebraMap ℤ ℚ) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

def finsuppSumDef_10 (z' aux_sym_2730 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (aux_sym_2730 + 1)) : Fin 10 →₀ ℕ :=
  ∑ k : Fin z', Finsupp.single (⟨k.val, by omega⟩ : Fin 10) (ι (Sum.inr k)).val

def finsuppDef_59 {z' aux_sym_2730 : ℕ} (ι : Fin 2 ⊕ Fin z' → Fin (aux_sym_2730 + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ι (Sum.inl 0)).val + Finsupp.single 1 (ι (Sum.inl 1)).val

theorem aux_eq_lem_13241 (z' aux_sym_2730 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (aux_sym_2730 + 1)) (k : Fin z') :
    finsuppSumDef_10 z' aux_sym_2730 hz ι ⟨k.val, by omega⟩ = (ι (Sum.inr k)).val := by
  unfold finsuppSumDef_10
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp

theorem aux_eq_zero_lem_2141 (z' aux_sym_2730 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (aux_sym_2730 + 1)) (m : Fin 10)
    (hm : z' ≤ m.val) : finsuppSumDef_10 z' aux_sym_2730 hz ι m = 0 := by
  unfold finsuppSumDef_10
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Finsupp.single_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem sum_le_lem_196 (z' aux_sym_2730 : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (aux_sym_2730 + 1)) :
    ((finsuppSumDef_10 z' aux_sym_2730 hz ι).sum fun _ e => e) ≤ z' * aux_sym_2730 := by
  unfold finsuppSumDef_10
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  calc ∑ k : Fin z', (ι (Sum.inr k)).val ≤ ∑ _k : Fin z', aux_sym_2730 :=
        Finset.sum_le_sum (fun k _ => Nat.lt_succ_iff.mp (ι (Sum.inr k)).isLt)
    _ = z' * aux_sym_2730 := by simp

theorem aux_eq_lem_10000 {z' aux_sym_2730 : ℕ} (hz : z' ≤ 9) (ι ι' : Fin 2 ⊕ Fin z' → Fin (aux_sym_2730 + 1))
    (h1 : finsuppSumDef_10 z' aux_sym_2730 hz ι = finsuppSumDef_10 z' aux_sym_2730 hz ι') (h2 : finsuppDef_59 ι = finsuppDef_59 ι') : ι = ι' := by
  funext c
  rcases c with b | k
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f b) h2
    fin_cases b <;> simp [finsuppDef_59] at this <;> exact Fin.ext this
  · have := congrArg (fun f : Fin 10 →₀ ℕ => f ⟨k.val, by omega⟩) h1
    simp only [aux_eq_lem_13241] at this
    exact Fin.ext this

theorem aux_lt_lem_844 (z' δ P : ℕ) (hz : z' ≤ 9) (hδ : 1 ≤ δ) (hP : P ≤ δ ^ 10) :
    1 * P * ((z' + 2) * auxDef_13698 δ + 0 * 1 + 1) ^ (z' + 1) < (auxDef_13698 δ + 1) ^ (2 + z') := by
  set aux_sym_2730 := auxDef_13698 δ with h_step_3248
  have hk : aux_sym_2730 = 11 ^ 10 * δ ^ 10 := by rw [h_step_3248]; unfold auxDef_13698 aux_sym_7793; rfl
  have h1 : (z' + 2) * aux_sym_2730 + 0 * 1 + 1 ≤ (z' + 2) * (aux_sym_2730 + 1) := by nlinarith
  have h2 : (z' + 2) ^ (z' + 1) ≤ 11 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc 1 * P * ((z' + 2) * aux_sym_2730 + 0 * 1 + 1) ^ (z' + 1)
      ≤ δ ^ 10 * ((z' + 2) * (aux_sym_2730 + 1)) ^ (z' + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul hP (Nat.pow_le_pow_left h1 _)
    _ = δ ^ 10 * (z' + 2) ^ (z' + 1) * (aux_sym_2730 + 1) ^ (z' + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ δ ^ 10 * 11 ^ 10 * (aux_sym_2730 + 1) ^ (z' + 1) := by gcongr
    _ = aux_sym_2730 * (aux_sym_2730 + 1) ^ (z' + 1) := by rw [hk]; ring
    _ < (aux_sym_2730 + 1) * (aux_sym_2730 + 1) ^ (z' + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (aux_sym_2730 + 1) ^ (2 + z') := by ring

variable {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700]

theorem mvpoly_coeff_ne_zero_lem_3 (aux_sym_4384 : mvpolyPolyCardDef_6) (z' δ : ℕ) (hz : z' ≤ 9) (h_step_47370 : 1024 ≤ δ)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (h_step_35581 : AuxNs2322 (z' + 1) δ m)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (aux_sym_6910 : ∀ i, (lam i).IsHomogeneous 1)
    (η : Fin 10 → aux_sym_9700) (hm0 : ∀ j : Fin 10, z' + 1 ≤ j.val → aeval η (m j) = 0) (i : Fin 5) :
    ∃ G : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ), G ≠ 0 ∧
      (∀ α, G.coeff α ≠ 0 → ∀ m' : Fin 10, z' ≤ m'.val → α m' = 0) ∧
      (∀ α, (G.coeff α).totalDegree ≤ 2 * auxDef_13698 δ) ∧
      eval₂ (aeval (![auxDef_2285 lam η 0, auxDef_2285 lam η i] : Fin 2 → aux_sym_9700)).toRingHom η G = 0 := by
  set aux_sym_2730 := auxDef_13698 δ
  set I := Fin 2 ⊕ Fin z' → Fin (aux_sym_2730 + 1)
  set h_step_43083 : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 0))
  set aux_sym_7591 : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 i))
  let Ψ : I → MvPolynomial (Fin 10) ℚ := fun ι =>
    h_step_43083 ^ (ι (Sum.inl 0)).val * aux_sym_7591 ^ (ι (Sum.inl 1)).val * monomial (finsuppSumDef_10 z' aux_sym_2730 hz ι) 1
  let Rel : Fin 10 → Polynomial (MvPolynomial (Fin 10) ℚ) := fun j =>
    Polynomial.C (map (algebraMap ℤ ℚ) (m j))
  have hL : ∀ i', (map (algebraMap ℤ ℚ) (lam i')).totalDegree ≤ 1 := fun i' =>
    le_trans (mvpoly_le_lem_341 _) (aux_sym_6910 i').totalDegree_le
  have h_step_30704 : ∀ ι, (Ψ ι).totalDegree ≤ (z' + 2) * aux_sym_2730 := by
    intro ι
    have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
    have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
    have a3 := sum_le_lem_196 z' aux_sym_2730 hz ι
    calc (Ψ ι).totalDegree
        ≤ (h_step_43083 ^ (ι (Sum.inl 0)).val).totalDegree + (aux_sym_7591 ^ (ι (Sum.inl 1)).val).totalDegree +
            (monomial (finsuppSumDef_10 z' aux_sym_2730 hz ι) (1 : ℚ)).totalDegree :=
          le_trans (totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_mul _ _) _)
      _ ≤ (ι (Sum.inl 0)).val * 1 + (ι (Sum.inl 1)).val * 1 + ((finsuppSumDef_10 z' aux_sym_2730 hz ι).sum fun _ e => e) := by
          gcongr
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact totalDegree_monomial_le _ _
      _ ≤ (z' + 2) * aux_sym_2730 := by nlinarith
  have hP : (∏ j ∈ aux_sym_6156 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree) ≤ δ ^ 10 := by
    calc (∏ j ∈ aux_sym_6156 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree)
        ≤ δ ^ (aux_sym_6156 (n := 10) (z' + 1)).card := by
          apply Finset.prod_le_pow_card
          intro j hj
          have hj' : z' + 1 ≤ j.val := by simpa [aux_sym_6156] using hj
          simp only [Rel, Polynomial.coeff_C_zero]
          exact le_trans (mvpoly_le_lem_341 _) (h_step_35581 j hj').2.1
      _ ≤ δ ^ 10 := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hcard : Fintype.card I = (aux_sym_2730 + 1) ^ (2 + z') := by
    simp [I, Fintype.card_sum]
  obtain ⟨v, aux_sym_6589, A, -, hA⟩ := aux_sym_4384 10 (z' + 1) 1 0 ((z' + 2) * aux_sym_2730) Rel I Ψ
    (fun j hj => by simpa [Rel] using aux_lem_25841 (h_step_35581 j hj).1)
    (fun j _ i' hi' => by
      simp only [Rel, Polynomial.coeff_C, if_neg (show i' ≠ 0 by omega), totalDegree_zero]
      exact Nat.zero_le _)
    h_step_30704
    (by rw [hcard]; exact aux_lt_lem_844 z' δ _ hz (by omega) hP)
  have h_step_37854 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C, sub_eq_zero] at h_step_37854
  have aux_sym_6647 : aeval η (∑ ι, v ι • Ψ ι) = 0 := by
    rw [h_step_37854, map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : z' + 1 ≤ j.val := by simpa [aux_sym_6156] using hj
    rw [map_mul, aeval_map_algebraMap, hm0 j hj', mul_zero]
  let h_step_40511 : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ) :=
    ∑ ι, monomial (finsuppSumDef_10 z' aux_sym_2730 hz ι) (monomial (finsuppDef_59 ι) (v ι))
  have hcoeff : ∀ α, h_step_40511.coeff α =
      ∑ ι, if finsuppSumDef_10 z' aux_sym_2730 hz ι = α then monomial (finsuppDef_59 ι) (v ι) else 0 := by
    intro α
    simp only [h_step_40511, coeff_sum, coeff_monomial]
  refine ⟨h_step_40511, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h_step_55939, h_step_49950⟩ := Function.ne_iff.mp aux_sym_6589
    intro hG
    have h := congrArg (fun G => (G.coeff (finsuppSumDef_10 z' aux_sym_2730 hz h_step_55939)).coeff (finsuppDef_59 h_step_55939)) hG
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hcoeff, coeff_sum, Finset.sum_eq_single h_step_55939] at h
    · simp at h; exact h_step_49950 h
    · intro b _ hb
      by_cases h1 : finsuppSumDef_10 z' aux_sym_2730 hz b = finsuppSumDef_10 z' aux_sym_2730 hz h_step_55939
      · rw [if_pos h1, coeff_monomial, if_neg]
        exact fun h2 => hb (aux_eq_lem_10000 hz b h_step_55939 h1 h2)
      · rw [if_neg h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  · intro α hα m' hm'
    rw [hcoeff] at hα
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    by_cases h1 : finsuppSumDef_10 z' aux_sym_2730 hz ι = α
    · rw [← h1]; exact aux_eq_zero_lem_2141 z' aux_sym_2730 hz ι m' hm'
    · rw [if_neg h1] at hι; exact absurd rfl hι
  · intro α
    rw [hcoeff]
    unfold totalDegree
    apply Finset.sup_le
    intro s hs
    obtain ⟨ι, -, hι⟩ := Finset.mem_biUnion.mp (support_sum hs)
    by_cases h1 : finsuppSumDef_10 z' aux_sym_2730 hz ι = α
    · rw [if_pos h1] at hι
      have := support_monomial_subset hι
      rw [Finset.mem_singleton] at this
      subst this
      have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
      have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
      simp only [finsuppDef_59]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega
    · rw [if_neg h1] at hι; simp at hι
  · rw [← coe_eval₂Hom, map_sum]
    rw [map_sum] at aux_sym_6647
    rw [← aux_sym_6647]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [coe_eval₂Hom, eval₂_monomial]
    change aeval (![auxDef_2285 lam η 0, auxDef_2285 lam η i] : Fin 2 → aux_sym_9700) (monomial (finsuppDef_59 ι) (v ι)) * _ = _
    rw [aeval_monomial]
    simp only [finsuppDef_59]
    rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [Ψ, h_step_43083, aux_sym_7591, map_mul, map_pow, aeval_map_algebraMap, aeval_monomial, map_one,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, auxDef_2285, Algebra.smul_def, AlgHom.commutes]
    ring

end Rel

end

end aux_sym_8266.M.DerivationMvpolyNs33

namespace aux_sym_8266.M.DerivationMvpolyNs33

theorem aux_le_lem_2632 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * aux_sym_8266.E.auxDef_13698 δ ≤ δ ^ 14 := by
  unfold aux_sym_8266.E.auxDef_13698 aux_sym_8266.E.aux_sym_7793
  have h4 : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
  calc 2 * (11 ^ 10 * δ ^ 10) = (2 * 11 ^ 10) * δ ^ 10 := by ring
    _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ (by norm_num at h4 ⊢; omega)
    _ = δ ^ 14 := by ring

end aux_sym_8266.M.DerivationMvpolyNs33

namespace aux_sym_8266.M

open MvPolynomial aux_sym_8266.E aux_sym_8266.G

theorem aux_lem_18568 (aux_sym_4384 : aux_sym_8266.E.mvpolyPolyCardDef_6) : aux_sym_8266.M.aux_sym_9823 := by
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hz hst aux_sym_9700 _ _ η d hgen hr0 h_step_35907 w hw h_step_54001 hN
  obtain ⟨h_step_31806, aux_sym_8385, hx, h_step_35581, -⟩ := hst
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  set aux_sym_6666 := auxDef_2285 lam η with h_step_17688
  have hd : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, d j (aux_sym_6666 k) = d j (aux_sym_6666 0) * aeval aux_sym_6666 (D ℚ (X k)) :=
    fun j hj => DerivationMvpolyNs33.aux_lem_5196 (d j) aux_sym_6666 hr0 (hN j hj)
  have hwz : w.val < z' + 1 := by omega
  intro i hi
  obtain ⟨h_step_40511, h_step_41509, hS, h_step_21926, aux_sym_398⟩ := DerivationMvpolyNs33.mvpoly_coeff_ne_zero_lem_3 aux_sym_4384 z' δ (by omega) hδ m h_step_35581 lam
    (fun i => (aux_sym_8385.1 i).1) η hgen.2.2.2.1 i
  let S : Finset (Fin 10) := Finset.univ.filter (fun k => k.val < z')
  let δ' : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700 := fun j => d j - (d j (aux_sym_6666 0) / d w (aux_sym_6666 0)) • d w
  have h_step_22822 : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, δ' j (aux_sym_6666 k) = 0 := by
    intro j hj k
    simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hd j hj k, hd w hwz k, ← mul_assoc, div_mul_cancel₀ _ h_step_54001, sub_self]
  obtain ⟨α, hα, h_step_33254⟩ := DerivationMvpolyNs33.mvpoly_coeff_ne_zero_of_derivation_lem_2 (aeval (![aux_sym_6666 0, aux_sym_6666 i] : Fin 2 → aux_sym_9700)).toRingHom η S δ'
    (fun j hj r => by
      have hj' : j.val < z' := by simpa [S] using hj
      exact DerivationMvpolyNs33.aeval_eq_zero_of_derivation_mvpoly_lem (δ' j) ![aux_sym_6666 0, aux_sym_6666 i]
        (fun b => by fin_cases b <;> simp [h_step_22822 j (by omega)]) r)
    (fun j hj m' hm' => by
      have hj' : j.val < z' := by simpa [S] using hj
      have h_step_15273 : m'.val < z' := by simpa [S] using hm'
      have aux_sym_8036 : m' ≠ w := fun h => by rw [h] at h_step_15273; omega
      simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [h_step_35907 j (by omega) m' (by omega), h_step_35907 w hwz m' (by omega), if_neg aux_sym_8036, mul_zero, sub_zero])
    (h_step_40511.totalDegree + 1) h_step_40511 (Nat.lt_succ_self _) h_step_41509
    (fun α h m' hm' => hS α h m' (by simpa [S] using hm')) aux_sym_398
  refine ⟨h_step_40511.coeff α, hα, le_trans (h_step_21926 α) (DerivationMvpolyNs33.aux_le_lem_2632 δ hδ), fun j => ?_⟩
  apply DerivationMvpolyNs33.transfer y q ξ lam η hx hgen.2.2.2.2.2.2
  apply DerivationMvpolyNs33.aux_lem_21324 (d w) aux_sym_6666 (hd w hwz) h_step_54001
  have hc : aeval aux_sym_6666 (aeval (![X 0, X i] : Fin 2 → auxDef_8039 ℚ) (h_step_40511.coeff α)) =
      aeval (![aux_sym_6666 0, aux_sym_6666 i] : Fin 2 → aux_sym_9700) (h_step_40511.coeff α) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun b => aeval aux_sym_6666 ((![X 0, X i] : Fin 2 → auxDef_8039 ℚ) b)) = ![aux_sym_6666 0, aux_sym_6666 i] := by
      funext b
      fin_cases b <;> simp
    rw [this]
  rw [hc]
  exact h_step_33254

end aux_sym_8266.M
