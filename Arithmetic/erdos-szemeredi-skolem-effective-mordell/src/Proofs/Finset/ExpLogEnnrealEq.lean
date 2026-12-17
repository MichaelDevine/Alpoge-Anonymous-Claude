import Proofs.General.ExpLogEnnreal

open scoped ENNReal BigOperators

namespace aux_sym_5167.AuxNs2379

private lemma sum_eq_of_ennreal_nnreal_lem_18 (r : ℕ → Prop) [DecidablePred r] (n : ℕ) (a : ℝ≥0∞)
    (h : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  have hf : (fun c => if r c then a else 0) = fun c => if c < n then a else 0 := by
    funext c
    simp only [h c]
  rw [hf, tsum_eq_sum (s := Finset.range n) (fun c hc => by simp_all)]
  rw [Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private lemma sum_eq_of_ennreal_nnreal_lem_3 {γ : Type*} (r : γ → Prop) [DecidablePred r] (F : γ → ℝ≥0∞) :
    ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private lemma sum_eq_of_ennreal_nnreal_lem_12 {ι β : Type*} (g : ι × β → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑' x : ι × β × β, g (x.1, x.2.1) * h x.2.2 = (∑' x : ι × β, g x) * ∑' b, h b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.prodAssoc ι β β).tsum_eq fun x => g (x.1, x.2.1) * h x.2.2).symm

private lemma sum_of_ennreal_nnreal_lem_2 {ι β : Type*} (r : ι × β → Prop) [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [sum_eq_of_ennreal_nnreal_lem_3 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2]
  rw [← sum_eq_of_ennreal_nnreal_lem_12 (fun z : ι × β => if r z then w z.2 else 0) w]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

private lemma ennreal_nnreal_lt_lem_3 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) = ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => sum_eq_of_ennreal_nnreal_lem_18 _ (X - u a) (w a) fun c => by dsimp only; omega

private lemma sum_eq_of_ennreal_nnreal_lem_6 {β : Type*} (f g : β → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' aux_sym_1303 : β × β, f aux_sym_1303.1 * g aux_sym_1303.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private lemma ennreal_nnreal_le_lem_29 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' aux_sym_1303 : β × β, ((X + 1 - (u aux_sym_1303.1 + u aux_sym_1303.2) : ℕ) : ℝ≥0∞) * (w aux_sym_1303.1 * w aux_sym_1303.2) := by
  rw [sum_eq_of_ennreal_nnreal_lem_3 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun aux_sym_1303 =>
    sum_eq_of_ennreal_nnreal_lem_18 _ (X + 1 - (u aux_sym_1303.1 + u aux_sym_1303.2)) (w aux_sym_1303.1 * w aux_sym_1303.2) fun c => by
      dsimp only; omega

private lemma ennreal_nnreal_lt_lem {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a => sum_eq_of_ennreal_nnreal_lem_18 _ (u a - (Y + V)) (w a) fun s => by
      dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private lemma aux_le_lem_2047 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ expLogDef_7 m D i T := by
  unfold expLogDef_7
  have he : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hl : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have aux_sym_5417 : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg aux_sym_5417 (by positivity))

theorem aux_lem_10743 : auxDef_3891 := by
  intro h_step_47938 h_step_52772 q p m D i N T hq hp hT hm hi h_step_4520
  obtain ⟨h_step_1054, h_step_26268, μ, hμ0, hμ, hK⟩ := h_step_47938 p m T hp hT
  have h_step_31127 := h_step_52772 p m D i T hp hT hm hi
  set y := aux_sym_177 p m T with hy
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => y ^ AuxNs336 p a with hw
  set Z := aux_sym_134 p m T with aux_sym_5944
  have h_step_10824 : Z = ∑' a, w a := rfl
  set K := ∑' a, (aux_decl_293 p a : ℝ≥0∞) * w a with h_step_23840
  have hK' : K = ENNReal.ofReal μ * Z := hK
  set X := (D + i) * p ^ m with hX
  set A := ∑' a, ((X - aux_decl_293 p a : ℕ) : ℝ≥0∞) * w a with hA
  set aux_sym_10112 := ∑' z : (ℕ × ℕ) × (Fin m → ℕ),
    (if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < aux_decl_293 p z.2 then w z.2 else 0) with h_step_44554
  set R := ENNReal.ofReal ((p : ℝ) ^ m * expLogDef_7 m D i T) with hR
  have h_step_16022 : ∑' x : AuxNs1402 p m D i, y ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) = A * Z := by
    simp only [pow_add]
    exact (sum_of_ennreal_nnreal_lem_2 (fun z : ℕ × (Fin m → ℕ) => z.1 + aux_decl_293 p z.2 < X) w).trans
      (by rw [ennreal_nnreal_lt_lem_3]; rfl)
  have h_step_54536 : ∑' x : AuxNs6116 p m D i, y ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) = aux_sym_10112 * Z := by
    simp only [pow_add]
    exact sum_of_ennreal_nnreal_lem_2 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < aux_decl_293 p z.2) w
  have h_step_20599 : ∑' x : auxDef_13443 p m N, y ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) =
      ∑' aux_sym_1303 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (aux_decl_293 p aux_sym_1303.1 + aux_decl_293 p aux_sym_1303.2) : ℕ) : ℝ≥0∞) * (w aux_sym_1303.1 * w aux_sym_1303.2) := by
    simp only [pow_add]
    exact ennreal_nnreal_le_lem_29 (aux_decl_293 p) w (N * p ^ m)
  have h_step_53549 : A + K + aux_sym_10112 ≤ (X + R) * Z := by
    have h1 : A + K = X * Z + ∑' a, ((aux_decl_293 p a - X : ℕ) : ℝ≥0∞) * w a := by
      rw [h_step_10824, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast (show X - aux_decl_293 p a + aux_decl_293 p a = X + (aux_decl_293 p a - X) by omega)
    have hsplit := ennreal_nnreal_lt_lem (aux_decl_293 p) w (D * p ^ m) (i * p ^ m)
    rw [show D * p ^ m + i * p ^ m = X by rw [hX]; ring] at hsplit
    calc A + K + aux_sym_10112 = X * Z + (∑' a, ((aux_decl_293 p a - X : ℕ) : ℝ≥0∞) * w a + aux_sym_10112) := by
          rw [h1, add_assoc]
      _ ≤ X * Z + R * Z := by
          gcongr
          rw [h_step_44554, ← hsplit]
          exact h_step_31127
      _ = (X + R) * Z := by rw [add_mul]
  have h_step_38824 : (q : ℝ≥0∞) * (X + R) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
    have hpc := aux_le_lem_2047 m D i hT
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have aux_sym_5010 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have key : (q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * expLogDef_7 m D i T) ≤
        ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
      rw [hX]
      push_cast [Nat.cast_sub hq]
      unfold AuxNs1240 at h_step_4520
      have h1 := mul_le_mul_of_nonneg_right h_step_4520 hp0
      have h2 := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ q - 2 by linarith)
      linarith
    calc (q : ℝ≥0∞) * (X + R) = ENNReal.ofReal ((q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * expLogDef_7 m D i T)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) := ENNReal.ofReal_le_ofReal key
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hU : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤
      ∑' x : auxDef_13443 p m N, y ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) + (K * Z + Z * K) := by
    rw [h_step_20599, h_step_23840, h_step_10824, sum_eq_of_ennreal_nnreal_lem_6 w w, sum_eq_of_ennreal_nnreal_lem_6, sum_eq_of_ennreal_nnreal_lem_6,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun aux_sym_1303 => ?_
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) ≤
        ((N * p ^ m + 1 - (aux_decl_293 p aux_sym_1303.1 + aux_decl_293 p aux_sym_1303.2) : ℕ) : ℝ≥0∞) + aux_decl_293 p aux_sym_1303.1 + aux_decl_293 p aux_sym_1303.2 := by
      exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
    calc _ ≤ (((N * p ^ m + 1 - (aux_decl_293 p aux_sym_1303.1 + aux_decl_293 p aux_sym_1303.2) : ℕ) : ℝ≥0∞) + aux_decl_293 p aux_sym_1303.1 + aux_decl_293 p aux_sym_1303.2) *
          (w aux_sym_1303.1 * w aux_sym_1303.2) := by gcongr
      _ = _ := by ring
  have h_step_51392 : K * Z ≠ ⊤ := by
    rw [hK']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_step_26268) h_step_26268
  rw [h_step_16022, h_step_54536]
  have h1 : q * (A * Z + aux_sym_10112 * Z) + q * (K * Z) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + aux_sym_10112 * Z) + q * (K * Z) = q * ((A + K + aux_sym_10112) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ (((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal           μ) * (Z * Z) :=
          by gcongr
      _ = _ := by rw [hK']; ring
  have aux_sym_5010 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h2 : q * (A * Z + aux_sym_10112 * Z) + 2 * (K * Z) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := by
    have aux_sym_8036 : ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h_step_51392
    refine (ENNReal.add_le_add_iff_right aux_sym_8036).mp ?_
    calc _ = q * (A * Z + aux_sym_10112 * Z) + q * (K * Z) := by rw [aux_sym_5010]; ring
      _ ≤ _ := h1
  have h_step_25364 : ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_step_26268 h_step_26268)
  have h3 : q * (A * Z + aux_sym_10112 * Z) + 2 * (K * Z) <
      ∑' x : auxDef_13443 p m N, y ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) + 2 * (K * Z) :=
    calc _ ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := h2
      _ < ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right h_step_25364 (mul_ne_zero h_step_1054 h_step_1054)
      _ = ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
      _ ≤ _ := hU
      _ = _ := by ring
  exact lt_of_add_lt_add_right h3

end aux_sym_5167.AuxNs2379
