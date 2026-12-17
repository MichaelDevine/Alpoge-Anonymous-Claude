import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly81

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

namespace AuxNs5968

open MvPolynomial aux_sym_8266.G

theorem aux_le_lem_8643 (p : MvPolynomial (Fin 10) ℤ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 10 := by
  classical
  have h := Finset.card_le_card_of_injOn
    (fun d : Fin 10 →₀ ℕ => fun i : Fin 10 => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
    (s := p.support) (t := Finset.univ) (fun _ _ => by simp) ?_
  · simpa [Finset.card_univ, Fintype.card_fun] using h
  · intro d hd d' hd' h_step_12493
    ext i
    have := congrFun h_step_12493 i
    simp only [Fin.mk.injEq] at this
    have h1 : d i ≤ D :=
      le_trans (AuxNs4928.sum_le_lem_198 d i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd)) hp)
    have h2 : d' i ≤ D :=
      le_trans (AuxNs4928.sum_le_lem_198 d' i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd')) hp)
    omega

theorem card_le_of_mvpoly_coeff_lem_4 (p : MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : ∀ mon, |p.coeff mon| ≤ (B : ℤ)) :
    aux_sym_1060 p ≤ p.support.card * B := by
  unfold aux_sym_1060
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun d _ => ?_
  have := hB d
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem aux_le_lem_6767 (δ n c : ℕ) (hc : c ≤ δ) : c * δ ^ n ≤ δ ^ (n + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ hc

theorem aux_le_lem_933 (δ : ℕ) (hδ : 1 ≤ δ) {a b : ℕ} (h : a ≤ b) : δ ^ a ≤ δ ^ b :=
  Nat.pow_le_pow_right hδ h

theorem aux_le_lem_173 (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    (δ ^ 14 * 3 + 1) * 10 + auxDef_11546 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * auxDef_13698 δ) + auxDef_11546 z δ 3) ≤
      δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have p1 : ∀ n, 1 ≤ δ ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  have hk : auxDef_13698 δ ≤ δ ^ 14 := by
    unfold auxDef_13698 aux_sym_7793
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have h_step_8262 : 4 * δ ^ 14 ≤ δ ^ 15 := aux_le_lem_6767 δ 14 4 (by omega)
  have hA2 : auxDef_13698 δ * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have aux_sym_5044 : (auxDef_13698 δ * 3 + 1) ^ z ≤ δ ^ 150 :=
    calc (auxDef_13698 δ * 3 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left hA2 z
      _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (p1 15) hz
      _ = δ ^ 150 := by rw [← pow_mul]
  have aux_sym_9466 : auxDef_13698 δ + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have aux_sym_1810 : (auxDef_13698 δ * 3 + 1) ^ z * (auxDef_13698 δ + 1) ≤ δ ^ 165 :=
    calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul aux_sym_5044 aux_sym_9466
      _ = δ ^ 165 := by rw [← pow_add]
  have h_step_55556 : δ ^ 14 * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have h_step_15758 : 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ δ ^ 151 :=
    calc 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ 10 * (δ ^ 15) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_step_55556 10)
      _ = 10 * δ ^ 150 := by rw [← pow_mul]
      _ ≤ δ ^ 151 := aux_le_lem_6767 δ 150 10 (by omega)
  have h_step_3933 : auxDef_11546 z δ 3 ≤ δ ^ 166 := by
    unfold auxDef_11546
    have a := aux_le_lem_933 δ h1 (show 151 ≤ 165 by norm_num)
    have b : 2 * δ ^ 165 ≤ δ ^ 166 := aux_le_lem_6767 δ 165 2 (by omega)
    omega
  have h_step_49435 : δ ^ 2 * 3 + 3 ≤ δ ^ 3 := by
    have := p1 2
    have : 6 * δ ^ 2 ≤ δ ^ 3 := aux_le_lem_6767 δ 2 6 (by omega)
    omega
  have h_step_51655 : (δ ^ 2 * 3 + 3) * auxDef_13698 δ ≤ δ ^ 17 :=
    calc _ ≤ δ ^ 3 * δ ^ 14 := Nat.mul_le_mul h_step_49435 hk
      _ = δ ^ 17 := by rw [← pow_add]
  have hS : 2 * ((δ ^ 2 * 3 + 3) * auxDef_13698 δ) + auxDef_11546 z δ 3 ≤ δ ^ 167 := by
    have a := aux_le_lem_933 δ h1 (show 17 ≤ 166 by norm_num)
    have b : 3 * δ ^ 166 ≤ δ ^ 167 := aux_le_lem_6767 δ 166 3 (by omega)
    omega
  have hE : auxDef_11546 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * auxDef_13698 δ) + auxDef_11546 z δ 3) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul h_step_3933 hS
      _ = δ ^ 333 := by rw [← pow_add]
  have hD : (δ ^ 14 * 3 + 1) * 10 ≤ δ ^ 16 := by
    have : 10 * δ ^ 15 ≤ δ ^ 16 := aux_le_lem_6767 δ 15 10 (by omega)
    have := h_step_55556
    nlinarith
  have a := aux_le_lem_933 δ h1 (show 16 ≤ 333 by norm_num)
  have b : 2 * δ ^ 333 ≤ δ ^ 334 := aux_le_lem_6767 δ 333 2 (by omega)
  have c := aux_le_lem_933 δ h1 (show 334 ≤ 20000 by norm_num)
  omega

theorem aux_eq_lem_4867 : aux_sym_6612 ℤ = C 2 * (X 0 * X 0 * X 1) + (C (-2) * (X 0 * X 1) + C (-1)) := by
  unfold aux_sym_6612 aux_sym_6285 aux_sym_2453
  simp only [map_neg, map_ofNat, map_one]
  ring

theorem aux_eq_lem_2334 {σ : Type} (i : σ) : aux_sym_1060 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, AuxNs4928.aux_eq_lem_10134]; rfl

theorem aux_le_lem_4511 : aux_sym_1060 (aux_sym_6612 ℤ) ≤ 5 := by
  rw [aux_eq_lem_4867]
  have hX : ∀ i : Fin 5, aux_sym_1060 (X i : MvPolynomial (Fin 5) ℤ) ≤ 1 := fun i => (aux_eq_lem_2334 i).le
  have m1 : aux_sym_1060 (X 0 * X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
    refine le_trans (AuxNs4928.aux_le_lem_3409 _ _) ?_
    refine le_trans (Nat.mul_le_mul (le_trans (AuxNs4928.aux_le_lem_3409 _ _)
      (Nat.mul_le_mul (hX 0) (hX 0))) (hX 1)) (by norm_num)
  have aux_sym_1112 : aux_sym_1060 (X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 :=
    le_trans (AuxNs4928.aux_le_lem_3409 _ _) (le_trans (Nat.mul_le_mul (hX 0) (hX 1)) (by norm_num))
  refine le_trans (AuxNs4928.aux_le_lem_10031 _ _) ?_
  refine le_trans (Nat.add_le_add (AuxNs4928.aux_le_lem_3409 _ _) (AuxNs4928.aux_le_lem_10031 _ _)) ?_
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul (le_of_eq (AuxNs4928.mvpoly_eq_lem_60 _)) m1)
    (Nat.add_le_add (AuxNs4928.aux_le_lem_3409 _ _) (le_of_eq (AuxNs4928.mvpoly_eq_lem_60 _)))) ?_
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul (le_of_eq (AuxNs4928.mvpoly_eq_lem_60 _)) aux_sym_1112) _) _) ?_
  norm_num

theorem mvpoly_le_lem_317 : (aux_sym_6612 ℤ).totalDegree ≤ 3 := by
  rw [aux_eq_lem_4867]
  refine le_trans (totalDegree_add _ _) (max_le ?_ (le_trans (totalDegree_add _ _) (max_le ?_ ?_)))
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
    simp [totalDegree_X]
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    simp [totalDegree_X]
  · simp

end AuxNs5968

open MvPolynomial aux_sym_8266.G AuxNs5968 in
theorem aux_lem_28084 (h5 : mvpolyCoeffAevalDef_5) : mvpolyAevalDef_57 := by
  classical
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hst h_step_28510 aux_sym_9700 _ _ η hgen
  obtain ⟨hz, aux_sym_2101, hx, h_step_35581, hm⟩ := hst
  have hdesc : ∀ G : MvPolynomial (Fin 10) ℤ, aeval η G = 0 → aeval ξ G = 0 := fun G h => by
    have := hgen.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G) (by rwa [aeval_map_algebraMap])
    rwa [aeval_map_algebraMap] at this
  have h_step_18130 : (fun i : Fin 5 => aeval ξ (lam (Fin.castAdd 5 i))) = y := by
    funext i; rw [hx]; exact Fin.append_left y q i
  have h_step_22643 : (fun i : Fin 5 => aeval ξ (lam (Fin.natAdd 5 i))) = q := by
    funext i; rw [hx]; exact Fin.append_right y q i
  have key : ∀ V : MvPolynomial (Fin 10) ℤ, V.totalDegree ≤ 3 → aux_sym_1060 V ≤ 2 ^ (δ ^ 2 * 3 + 3) →
      aeval ξ V = 0 → aeval η V = 0 := by
    intro V h_step_31238 h_step_49045 h_step_27327
    by_contra h_step_24977
    obtain ⟨b, aux_sym_989, hb, hsum⟩ := h5 F aux_sym_9700 z δ 3 (δ ^ 2 * 3 + 3) ξ m η V hz hδ (by norm_num)
      (by omega) h_step_35581 hgen h_step_31238 h_step_49045 h_step_24977
    have h1 : aeval η (∑ i : Fin (auxDef_13698 δ + 1), b i * V ^ (i : ℕ)) = 0 := by
      rw [map_sum]; simpa only [map_mul, map_pow] using hsum
    have h2 := hdesc _ h1
    rw [map_sum, Fin.sum_univ_succ] at h2
    simp only [map_mul, map_pow, h_step_27327, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero] at h2
    refine h_step_28510 (b 0) aux_sym_989 (hb 0).1 ⟨?_, ?_⟩ h2
    · unfold aux_sym_318
      exact le_trans (hb 0).2.1 (le_trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (show 14 ≤ 19999 by norm_num)))
        (by rw [mul_comm]; exact aux_le_lem_6767 δ 19999 3 (by omega)))
    · have hc := aux_le_lem_8643 (b 0) (δ ^ 14 * 3) (hb 0).2.1
      have hn := card_le_of_mvpoly_coeff_lem_4 (b 0) _ (hb 0).2.2
      have he := aux_le_lem_173 z δ hz hδ
      unfold auxDef_3150 at hn
      unfold aux_sym_318
      have aux_sym_5406 : (δ ^ 14 * 3 + 1) ^ 10 ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 10
      calc aux_sym_1060 (b 0) ≤ (δ ^ 14 * 3 + 1) ^ 10 * 2 ^ (auxDef_11546 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * auxDef_13698 δ) + auxDef_11546 z δ 3)) :=
            le_trans hn (Nat.mul_le_mul_right _ hc)
        _ ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) * 2 ^ (auxDef_11546 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * auxDef_13698 δ) + auxDef_11546 z δ 3)) := Nat.mul_le_mul_right _ aux_sym_5406
        _ ≤ 2 ^ (δ ^ 20000) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he
  have hbound : ∀ P : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, ∃ j, P i = lam j) →
      (bind₁ P (aux_sym_6612 ℤ)).totalDegree ≤ 3 ∧ aux_sym_1060 (bind₁ P (aux_sym_6612 ℤ)) ≤ 2 ^ (δ ^ 2 * 3 + 3) := by
    intro P hP
    have aux_sym_8921 : ∀ i, (P i).totalDegree ≤ 1 := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (aux_sym_2101.1 j).1.totalDegree_le
    have h_step_14260 : ∀ i, aux_sym_1060 (P i) ≤ 2 ^ (δ ^ 2) := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (aux_sym_2101.1 j).2
    obtain ⟨hs1, aux_sym_4074⟩ := aux_lem_28126 (Fin 5) (Fin 10) (aux_sym_6612 ℤ) P
    refine ⟨le_trans (aux_sym_4074 aux_sym_8921) mvpoly_le_lem_317, le_trans (hs1 _ Nat.one_le_two_pow h_step_14260) ?_⟩
    calc aux_sym_1060 (aux_sym_6612 ℤ) * (2 ^ (δ ^ 2)) ^ (aux_sym_6612 ℤ).totalDegree ≤ 8 * (2 ^ (δ ^ 2)) ^ 3 :=
          Nat.mul_le_mul (le_trans aux_le_lem_4511 (by norm_num))
            (Nat.pow_le_pow_right Nat.one_le_two_pow mvpoly_le_lem_317)
      _ = 2 ^ (δ ^ 2 * 3 + 3) := by rw [← pow_mul]; ring
  have hyr : aeval (auxDef_2285 lam η) (aux_sym_6612 ℤ) = 0 := by
    obtain ⟨aux_sym_1538, hn1⟩ := hbound (fun i => lam (Fin.castAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ aux_sym_1538 hn1 (by rw [aeval_bind₁, h_step_18130]; exact hy.1)
    rwa [aeval_bind₁] at this
  have hqr : aeval (mvpolyAevalDef_71 lam η) (aux_sym_6612 ℤ) = 0 := by
    obtain ⟨aux_sym_1538, hn1⟩ := hbound (fun i => lam (Fin.natAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ aux_sym_1538 hn1 (by rw [aeval_bind₁, h_step_22643]; exact hq.1)
    rwa [aeval_bind₁] at this
  refine ⟨hyr, hqr, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : aeval η (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) = 0 := by
      rw [map_sub]; exact h0
    have h2 := hdesc _ h1
    rw [map_sub, hx, hx] at h2
    apply ht
    have e1 : auxDef_2825 y q (Fin.natAdd 5 (0 : Fin 5)) = q 0 := Fin.append_right y q 0
    have e2 : auxDef_2825 y q (Fin.castAdd 5 (0 : Fin 5)) = y 0 := Fin.append_left y q 0
    rw [← e1, ← e2]; exact h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.castAdd 5 i)) (AuxNs261 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, h_step_18130] at h2
    exact hy.2 h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.natAdd 5 i)) (AuxNs261 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, h_step_22643] at h2
    exact hq.2 h2
  · intro h0
    have h2 := hdesc _ h0
    unfold AuxNs359 at h2
    rw [map_prod] at h2
    exact (Finset.prod_ne_zero_iff.mpr fun j hj => (hm j (Finset.mem_filter.mp hj).2).2) h2

end aux_sym_8266.E
