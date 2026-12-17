import Proofs.WittVector.WittMatrixPrimeIff2
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.General.AuxLemmas1399
import Proofs.General.AuxLemmas511

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

set_option maxHeartbeats 800000 in
theorem aux_lem_10400 : auxDef_14142 := by
  intro aux_sym_1167 house move aux_sym_1260 metric gram finish order swap full aux aux_sym_566 A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c aux_sym_7415 step
    aux_sym_8187 Y₁ hY lift Z aux_sym_662
  obtain ⟨y, ⟨fin, aux_sym_5829, hD⟩, rep⟩ := lift Z aux_sym_662
  obtain ⟨K, k, un⟩ : ∃ K k, AuxNs4601.AuxNs4519 L K k := ⟨_, _, AuxNs4601.aux_sym_9480 hN⟩
  obtain ⟨aux_sym_5923, aux_sym_9049, h_step_50741, errs, a, fact, aux_sym_10625, h_step_1952⟩ := AuxNs3618.aux_sym_9480 hN
  have M := aux_sym_1167 L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => aux_sym_7415.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o aux_sym_7415.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, h_step_18052, hT, below, -, -, -, aux_sym_3388⟩ := un.height
  obtain ⟨-, -, h_step_34740, space⟩ := un.aux_sym_5341
  obtain ⟨-, -, ex, x1, h_step_53784⟩ := un.range
  have h_step_48213 := hN.aux_sym_9825.1
  have h_step_24890 : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := aux_sym_7415.aux_sym_4293; omega)
  have aux_sym_1670 : ∑ β, o β ≤ L.U := le_of_add_le_left aux_sym_7415.sum
  have h_step_28996 : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 aux_sym_1670
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left aux_sym_7415.card
  have h_step_47251 := hN.aux_sym_10912.1
  have h_step_49238 := un.aux_sym_3494.1
  have aux_sym_3731 : 0 ≤ L.μ₁ := by linarith
  have aux_sym_5270 := L.S.fld_2906
  have h_step_53079 : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_step_24890 (by linarith))
  have aux_sym_1713 : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_step_24890 aux_sym_3731)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have aux_sym_425 : ∀ p, L.π ≤ p → L.S.AuxStruct302 Z p :=
      fun p hp P hP => ((aux_sym_1260 Z _ L.x aux_sym_662).1 L.S aux_sym_7415.aux_sym_7269 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.aux_sym_10912).trans hp)⟩
  have aux_sym_10740 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have aux_sym_8970 : aux_sym_1573 L.S (aux_sym_3699 (o ∘ Equiv.swap α γ)) 0 = aux_sym_1573 L.S (aux_sym_3699 o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, h_step_54103, -⟩ := un.norm (aux_sym_1573 L.S (aux_sym_3699 o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left aux_sym_5270 (by exact_mod_cast Nat.one_le_of_lt aux_sym_10740))
        (sq ▸ mul_le_mul_of_nonneg_right h_step_28996 aux_sym_5270)
  have obj : A.AuxNs12 L.ρ L.top y := ⟨fin, aux_sym_5829, hD.trans (below D c aux_sym_7415.ht (by linarith))⟩
  have aux_sym_8380 := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.AuxNs12 L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.AuxNs1402 x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans aux_sym_5923),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans aux_sym_9049)⟩
  have aux_sym_1626 : aux_sym_10349 (auxDef_1178 1 (aux_sym_387 id Z)) Z L.π :=
    le_trans (show aux_sym_297 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [aux_sym_1256.aux_sym_297]) h_step_47251.le
  have aux_sym_5285 : aux_sym_7624 id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, aux_sym_7052⟩ := aux_sym_8187 Z aux_sym_662
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have aux_sym_10356 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have aux_sym_5632 : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.AuxStruct209 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.AuxNs12 (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.aux_sym_347 0) ∧
            L.S.AuxNs5071 Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          aux_sym_3699 (o ∘ Equiv.swap α γ)) (C.aux_sym_347 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q aux_sym_9284 hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.AuxStruct4) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) aux_sym_9284).ne')
      ((house _ 0).2.1.trans ((house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : AuxNs265 P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.AuxStruct4) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (auxDef_2502 (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ aux_sym_1670)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, aux_sym_2424⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP aux_sym_7415.order).1 _ aux_sym_2424).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := aux_sym_7052 (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (aux_sym_10356 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ aux_sym_662.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP aux_sym_7415.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨h_step_53153, h_step_3035⟩ := hC 0 (by simpa using (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1 0 (2 * L.J)
                                                     (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.AuxStruct4, auxDef_653 (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.AuxStruct4)) w' = w' from
      fun w' => by funext β l; simp [auxDef_653]] at h_step_3035
    refine ⟨C, h_step_53153, M.mono (M.and h_step_3035 unit) (by linarith) fun P hP ⟨h, _, aux_sym_2424⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ aux_sym_2424).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have aux_sym_9102 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun aux_sym_3389 hb =>
    (mul_le_mul fact hb aux_sym_3389 (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, h_step_25601, aux_sym_4390⟩ := aux_sym_5632 1 one_pos
      (aux_sym_9102 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', aux_sym_2317⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) h_step_25601.1
    (h_step_25601.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) aux_sym_4390
        (aux_sym_425 _ le_rfl) aux_sym_662.1 aux_sym_1626 aux_sym_5285 card
    (weights.trans (sum' ▸ h_step_28996))
  have h_step_25962 : L.S.AuxNs1402 y := low ⟨fin, aux_sym_5829, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (aux_sym_425 _ (by linarith)) h_step_25962
      (low obj') rep aux_sym_2317 (by linarith)
  have h_step_26988 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (aux_sym_425 _ (by linarith)) (low obj')
      (low obj') aux_sym_2317 aux_sym_2317 (by linarith)).2.2.1
  rw [prods _ order', aux_sym_8970, abs_le] at prod
  rw [aux_sym_8970, abs_le] at h_step_26988
  rw [abs_le] at ny
  obtain ⟨q, h_step_48861, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c aux_sym_662
    ⟨aux_sym_7415.card, aux_sym_7415.aux_sym_7269, aux_sym_7415.order, aux_sym_7415.sum, le_trans (by simp) aux_sym_7415.ht,
        le_of_add_le_right aux_sym_7415.aux_sym_4293⟩
    (by have := aux_sym_7415.aux_sym_4293; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    aux_sym_7052 hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (aux_sym_10356 v) (by positivity)).trans (aux_sym_9102 (by positivity) ex)⟩) obj'
          (by linarith [h_step_26988.2])
    one_ne_zero (by simpa using (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans h_step_53784)))
  have aux_sym_1323 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have aux_sym_1305 : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' aux_sym_1305).2 (aux_sym_9102 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (aux_sym_1323.le.trans first) aux_sym_1323
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' aux_sym_1305] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' aux_sym_1305.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp aux_sym_1305).2 fact]
  have aux_sym_3042 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have h_step_13435 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨aux_sym_7714, aux_sym_3679⟩ := twist m m0
  obtain ⟨C, h_step_8363, h_step_3926⟩ := aux_sym_5632 ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.aux_sym_8652.1.aux_sym_5421 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (aux_sym_5829.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show aux_decl_476 C 0 ((q : ℕ) ^ 0) = C.aux_sym_347
      0 by rw [aux_decl_476, AuxStruct6.AuxStruct209.aux_sym_347, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have h_step_45172 : L.S.AuxNs1402 (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono aux_sym_5923, by
    rw [← A.aux_eq_lem_9841 _ 0, A.aux_sym_2338, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans aux_sym_9049⟩
  have aux_sym_6434 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (aux_sym_425 _ (by linarith))
      ⟨h_step_8363.1, h_step_8363.2.1.mono aux_sym_5923, h_step_8363.2.2.trans aux_sym_9049⟩
    h_step_45172 h_step_3926 (M.mono aux_sym_2317 le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at aux_sym_6434
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have aux_sym_864 : ∀ a : aux_sym_4202, A.D (a • y) = A.D y := fun a => A.aux_eq_lem_5493 a fin
  have total := aux_sym_566 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact aux_sym_3679 v
                   ((mul_le_mul_of_nonneg_right (aux_sym_10356 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) aux_sym_7714
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => aux_sym_864 _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - aux_sym_2804 y.aux_sym_2728 ^ 2 + 2 *
      (5 * (L.U * L.ε)) * aux_sym_2804 y.aux_sym_2728 ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast aux_sym_10740) aux_sym_5270
    rw [← sq] at drop
    generalize aux_sym_1573 L.S (aux_sym_3699 o) 0 = r at drop small h_step_54103 ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ aux_sym_2804 y.aux_sym_2728 by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have h_step_42786 := mul_le_mul_of_nonneg_right (show aux_sym_2804 y.aux_sym_2728 ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have h_step_55852 : L.S.aux_sym_79 ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.aux_sym_347 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.aux_sym_7170 + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket h_step_13435
    have b₂ := mul_le_mul_of_nonneg_right aux_sym_3042 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long aux_sym_5270
    have e : L.aux_sym_7170 = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [aux_sym_1884.aux_sym_7170]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, h_step_9069, h_step_29103⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) h_step_8363.1 height h_step_3926 (aux_sym_425 _ le_rfl) aux_sym_662.1
    aux_sym_1626 aux_sym_5285 card (weights.trans (sum' ▸ h_step_28996))
  refine ⟨x, h_step_9069, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_step_29103

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

variable {A : AuxStruct6} {n : ℕ}

private theorem aux_le_lem_8073 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have aux_sym_5406 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul aux_sym_5406 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem aux_sym_3746 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.h := by
  have := aux_le_lem_8073 hL
  unfold aux_sym_1884.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem aux_eq_lem_13891 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : L.aux_sym_7170 = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.aux_sym_9825.1; omega : 0 < L.U)
  unfold aux_sym_1884.aux_sym_7170 aux_sym_1884.h
  field_simp

private theorem aux_le_lem_10118 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.aux_sym_7170 := by
  rw [aux_eq_lem_13891 hL]
  exact mul_nonneg (by positivity) (aux_sym_3746 hL)

private theorem aux_le_lem_4394 (L : aux_sym_1884 A n) : 0 ≤ L.ε := by
  unfold aux_sym_1884.ε
  positivity

private theorem aux_le_lem_9047 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.aux_sym_5341.2.2.1

private theorem aux_le_lem_5080 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 2 * L.J ≤ L.μ₁ := by
  have aux_sym_5952 := aux_le_lem_8073 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have aux_sym_5406 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) aux_sym_5406
  linarith [hL.aux_sym_5341.2.2.1]

private theorem of_nnreal_lem_241 (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → auxDef_263} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.AuxNs5071 Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.AuxNs5071 Z w a y e' p' m' := by
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.aux_sym_10455)),
    fun P hP h_step_55255 => ⟨(hq P hP h_step_55255).1, fun E hE => ((hq P hP h_step_55255).2 E ?_).trans he⟩⟩
  unfold zmodDef_125 at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem of_card_lem_104 (hb : AuxNs6484) {L : aux_sym_1884 A n} (hL : L.AuxNs220) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → auxDef_263} {z : 𝒜 → ℝ} (aux_sym_5944 : AuxNs6477 Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.AuxStruct302 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have aux_sym_5406 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have aux_sym_6804 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.aux_sym_10912.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x aux_sym_5944).1 L.S hz P hP
  unfold zmodDef_125 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem aux_eq_lem_12745 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    aux_sym_3343 (aux_sym_3699 (n := n) o) (aux_sym_3699 o') = aux_sym_3699 (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : aux_sym_1884 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem aux_lem_17622 (hlb : AuxNs5493) (hL : L.AuxNs220) (hw : ∀ P, AuxNs6901 P w) :
    L.aux_sym_6479 z w 0 0 0 := by
  classical
  have h0 : aux_sym_3699 (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [aux_sym_3699]
  unfold aux_sym_1884.aux_sym_6479
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem aux_lem_3442 (hlb : AuxNs5493) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.aux_sym_6479 z w o D' c' := by
  classical
  unfold aux_sym_1884.aux_sym_6479 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.fld_2906
  have h2 := mul_le_mul_of_nonneg_right hc' (aux_le_lem_10118 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (aux_sym_3746 hL)
  linarith

private theorem aux_lem_18317 (hlb : AuxNs5493) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) :
    L.aux_sym_6479 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold aux_sym_1884.aux_sym_6479 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have aux_sym_5406 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right aux_sym_5406 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have h_step_17515 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.aux_sym_7170 := by
    unfold aux_sym_1884.aux_sym_7170
    rw [le_div_iff₀ h_step_17515]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [aux_sym_3746 hL]

private theorem aux_lem_12307 (hlb : AuxNs5493) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.aux_sym_6479 z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold aux_sym_1884.aux_sym_6479 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [aux_sym_3699, ho q.1 hq]

private theorem matrix_of_det_card_lem [DecidableEq σ] (aux_sym_1068 : auxDef_9707) (hb : AuxNs6484) (aux_sym_5150 : matrixDetDef_23)
    (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c) (g : Matrix σ σ A.AuxStruct4) (ho : ∀ α, o α ≤ n)
    (aux_sym_6395 : g.det ≠ 0) (aux_sym_5417 : aux_sym_4393 g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.aux_sym_6479 z (g * Matrix.of w) o D (c + 1) := by
  unfold aux_sym_1884.aux_sym_6479 aux_sym_1884.Lift AuxNs218.AuxNs5071 AuxNs218.AuxNs4076 at *
  intro Z aux_sym_5944
  obtain ⟨y, ⟨aux_sym_10730, h_step_42991, aux_sym_8322⟩, hr⟩ := h Z aux_sym_5944
  have aux_sym_9871 := of_card_lem_104 hb hL aux_sym_5944 hz hN
  refine ⟨y, ⟨aux_sym_10730, h_step_42991, ?_⟩, ?_⟩
  · push_cast
    linarith [aux_le_lem_10118 hL, aux_sym_3746 hL]
  · have hunit := (aux_sym_1068 L.S).unit g.det L.J aux_sym_6395 aux_sym_5417
    refine (aux_sym_1068 L.S).mono ((aux_sym_1068 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [aux_le_lem_5080 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_step_35869⟩ := aux_sym_9871 P hP
      refine ⟨(aux_sym_5150 L.S P w E₀ o g hP hfr h_step_35869.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(aux_sym_5150 L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [aux_le_lem_4394 L]

private theorem of_card_sum_lem_5 (hb : AuxNs6484) (hf : AuxNs182) (h_step_22105 : sumDef_146) (hL : L.AuxNs220)
    (h : L.aux_sym_6479 z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.AuxStruct4) (hf' : Function.Injective f) (hw : ∀ α v, aux_sym_198 w α v = aux_sym_198 w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.aux_sym_6479 (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨aux_sym_488, -, -, -, -, -, -, aux_sym_1449, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, aux_sym_1163⟩ := aux_sym_5167.E.aux_lem_24737
  unfold aux_sym_1884.aux_sym_6479 aux_sym_1884.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := aux_sym_1449 ∅ z
  have hV0 : AuxNs6477 V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, eq_zero_of_measure_lem_2])⟩
  have h_step_4081 : AuxNs6477 (V ∘ f) (z ∘ f) 0 := aux_sym_488 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := aux_sym_1163 (V ∘ f) Z' (z ∘ f) 0 0 h_step_4081 hZ'
  obtain ⟨y, ⟨aux_sym_10730, -, aux_sym_8322⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.aux_sym_7170 + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [aux_le_lem_10118 hL, aux_sym_3746 hL]
  have hrep : L.S.AuxNs5071 V w ((1 : ℝ≥0) • aux_sym_3699 o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact of_nnreal_lem_241 _ hr le_rfl (by linarith [hL.aux_sym_10912.1]) le_rfl
  have hoff : aux_sym_10349 (auxDef_1178 g (aux_sym_387 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold aux_sym_10349 at hg ⊢
    exact hg.trans (by linarith [hL.aux_sym_10912.1])
  have h_step_9494 : aux_sym_7624 (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (aux_sym_3699 o q : ℝ) ≤ L.U := (h_step_22105 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (aux_sym_3699 o) y g 1 _ _ _ one_pos aux_sym_10730 hD
    hrep (of_card_lem_104 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_step_9494 hcard hsum
  refine ⟨y', hy', of_nnreal_lem_241 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [aux_le_lem_4394 L]
  · push_cast
    linarith [aux_le_lem_9047 hL]

private theorem aux_lem_5942 (hlb : AuxNs5493) (hls : AuxNs5013) (hL : L.AuxNs220) (h : L.aux_sym_6479 z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.AuxStruct4} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.aux_sym_6479 z' w' o' D' c')
    (h_step_6258 : L.AuxNs149 (Sum.elim z z') (aux_sym_3699 (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.aux_sym_7170) (c + c')) :
    L.aux_sym_6479 (Sum.elim z z') (aux_sym_3491 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨aux_sym_488, -⟩ := aux_sym_5167.E.aux_lem_24737
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.aux_sym_9825.1; omega : 2 ≤ L.U)
  have h0 := aux_sym_3746 hL
  have aux_sym_8482 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.aux_sym_7170 / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [aux_eq_lem_13891 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_step_6258.aux_sym_4293
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_step_6258.aux_sym_4293
  unfold aux_sym_1884.aux_sym_6479 at *
  intro Z aux_sym_5944
  have h_step_40506 : AuxNs6477 (Z ∘ Sum.inl) z 0 := aux_sym_488 Z (Sum.elim z z') 0 aux_sym_5944 Function.Embedding.inl
  have h_step_28710 : AuxNs6477 (Z ∘ Sum.inr) z' 0 := aux_sym_488 Z (Sum.elim z z') 0 aux_sym_5944 Function.Embedding.inr
  obtain ⟨y₁, ⟨h_step_15927, -, h_step_31889⟩, -⟩ := h _ h_step_40506
  obtain ⟨y₂, ⟨h_step_20717, -, h_step_39583⟩, -⟩ := h' _ h_step_28710
  have n₁ := A.aux_sym_3481 h_step_15927
  have n₂ := A.aux_sym_3481 h_step_20717
  have hl₁ : L.Lift z w (aux_sym_3699 o) (L.S.κ * D + c * L.aux_sym_7170 + L.aux_sym_7170 / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [aux_le_lem_10118 hL]) le_rfl
  have hl₂ : L.Lift z' w' (aux_sym_3699 o') (L.S.κ * D' + c' * L.aux_sym_7170 + L.aux_sym_7170 / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [aux_le_lem_10118 hL]) le_rfl
  have e : L.S.κ * D + c * L.aux_sym_7170 + L.aux_sym_7170 / 2 + (L.S.κ * D' + c' * L.aux_sym_7170 + L.aux_sym_7170 / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.aux_sym_7170 := by
    push_cast
    ring
  have h_step_28227 := h_step_6258
  rw [← e, ← aux_eq_lem_12745 o o'] at h_step_28227
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [aux_sym_8482 c hc])
    (by linarith [aux_sym_8482 c' hc']) h_step_28227 hl₁ hl₂
  rw [e, aux_eq_lem_12745 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z aux_sym_5944
  push_cast
  linarith [aux_le_lem_10118 hL]

theorem aux_lem_21559 : auxDef_7938 := by
  intro aux_sym_1068 _ hb hf hlb hls h_step_22105 aux_sym_5150 A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨aux_lem_17622 hlb hL, fun h => ⟨fun _ _ hD hc => aux_lem_3442 hlb hL h hD hc,
    aux_lem_18317 hlb hL h,
    fun g ho aux_sym_6395 aux_sym_5417 hg hz hN => matrix_of_det_card_lem aux_sym_1068 hb aux_sym_5150 hL h g ho aux_sym_6395 aux_sym_5417 hg hz hN,
    fun f hf' ho => aux_lem_12307 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => of_card_sum_lem_5 hb hf h_step_22105 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_step_6258 h' => aux_lem_5942 hlb hls hL h h' h_step_6258⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
