import Proofs.General.ExpLogEnnreal

open scoped ENNReal

namespace aux_sym_5167.AuxNs2379

private theorem sum_eq_of_ennreal_nnreal_lem_4 (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem sum_eq_of_ennreal_nnreal_lem_5 {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem sum_eq_of_ennreal_nnreal_lem_17 {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' aux_sym_1303 : β × γ, f aux_sym_1303.1 * g aux_sym_1303.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private theorem sum_of_ennreal_nnreal_lem {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [sum_eq_of_ennreal_nnreal_lem_5 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    sum_eq_of_ennreal_nnreal_lem_17,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

private theorem ennreal_nnreal_lt_lem_2 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => sum_eq_of_ennreal_nnreal_lem_4 _ (X - u a) (w a) fun c => by
    dsimp only; omega

private theorem ennreal_nnreal_le_lem_3 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' aux_sym_1303 : β × β, ((X + 1 - (u aux_sym_1303.1 + u aux_sym_1303.2) : ℕ) : ℝ≥0∞) * (w aux_sym_1303.1 * w aux_sym_1303.2) := by
  rw [sum_eq_of_ennreal_nnreal_lem_5 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun aux_sym_1303 =>
    sum_eq_of_ennreal_nnreal_lem_4 _ (X + 1 - (u aux_sym_1303.1 + u aux_sym_1303.2)) (w aux_sym_1303.1 * w aux_sym_1303.2) fun c => by
      dsimp only; omega

private theorem ennreal_nnreal_lt_lem_5 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      sum_eq_of_ennreal_nnreal_lem_4 _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private theorem ennreal_nnreal_le_lem_13 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (h_step_52772 : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  have h_step_38415 : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [h_step_38415, add_assoc, add_mul, ← ennreal_nnreal_lt_lem_5]
  gcongr

private theorem ennreal_nnreal_le_lem_15 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' aux_sym_1303 : β × β, ((M + 1 - (u aux_sym_1303.1 + u aux_sym_1303.2) : ℕ) : ℝ≥0∞) * (w aux_sym_1303.1 * w aux_sym_1303.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [sum_eq_of_ennreal_nnreal_lem_17 w w, sum_eq_of_ennreal_nnreal_lem_17, sum_eq_of_ennreal_nnreal_lem_17,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun aux_sym_1303 => ?_
  have h_step_40890 : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u aux_sym_1303.1 + u aux_sym_1303.2) : ℕ) : ℝ≥0∞) + u aux_sym_1303.1 + u aux_sym_1303.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u aux_sym_1303.1 + u aux_sym_1303.2) : ℕ) : ℝ≥0∞) + u aux_sym_1303.1 + u aux_sym_1303.2) * (w aux_sym_1303.1 * w aux_sym_1303.2) := by
        gcongr
    _ = _ := by ring

private theorem aux_le_lem_2047 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ expLogDef_7 m D i T := by
  unfold expLogDef_7
  have aux_sym_4200 : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have aux_sym_5417 : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) aux_sym_5417
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

private theorem ennreal_nnreal_le_lem_34 {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (h_step_4520 : AuxNs1240 q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * expLogDef_7 m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold AuxNs1240 at h_step_4520
  have hpc := aux_le_lem_2047 m D i hT
  have h_step_38824 : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * expLogDef_7 m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have aux_sym_5010 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right h_step_4520 (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr aux_sym_5010)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * expLogDef_7 m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal h_step_38824
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem lt_of_ennreal_nnreal_lem_5 {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (h_step_1054 : Z ≠ 0)
    (h_step_26268 : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (h_step_28198 : A + K + B ≤ (X + R) * Z)
    (h_step_4520 : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have h_step_51392 : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk h_step_26268) h_step_26268
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have h_step_18246 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h_step_13720 : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) h_step_51392)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [h_step_18246]; ring
      _ ≤ _ := hle
  have h_step_26855 : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_step_26268 h_step_26268)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := h_step_13720
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right h_step_26855 (mul_ne_zero h_step_1054 h_step_1054)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

theorem aux_lem_10743 : auxDef_3891 := by
  intro h_step_47938 h_step_52772 q p m D i N T hq hp hT hm hi h_step_4520
  obtain ⟨h_step_1054, h_step_26268, μ, hμ0, hμ, hK⟩ := h_step_47938 p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => aux_sym_177 p m T ^ AuxNs336 p a
  have h_step_16022 : ∑' x : AuxNs1402 p m D i, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - aux_decl_293 p a : ℕ) : ℝ≥0∞) * w a) * aux_sym_134 p m T := by
    simp only [pow_add]
    exact (sum_of_ennreal_nnreal_lem
      (fun z : ℕ × (Fin m → ℕ) => z.1 + aux_decl_293 p z.2 < (D + i) * p ^ m) w).trans
      (by rw [ennreal_nnreal_lt_lem_2]; rfl)
  have h_step_54536 : ∑' x : AuxNs6116 p m D i, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        aux_decl_293 p z.2 then w z.2 else 0) * aux_sym_134 p m T := by
    simp only [pow_add]
    exact sum_of_ennreal_nnreal_lem (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < aux_decl_293 p z.2) w
  have h_step_20599 : ∑' x : auxDef_13443 p m N, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) =
      ∑' aux_sym_1303 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (aux_decl_293 p aux_sym_1303.1 + aux_decl_293 p aux_sym_1303.2) : ℕ) : ℝ≥0∞) * (w aux_sym_1303.1 * w aux_sym_1303.2) := by
    simp only [pow_add]
    exact ennreal_nnreal_le_lem_3 (aux_decl_293 p) w (N * p ^ m)
  rw [h_step_16022, h_step_54536]
  refine lt_of_ennreal_nnreal_lem_5 hq h_step_1054 h_step_26268 ENNReal.ofReal_ne_top hK
    (ennreal_nnreal_le_lem_13 (aux_decl_293 p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (h_step_52772 p m D i T hp hT hm hi))
    (ennreal_nnreal_le_lem_34 hq hT hμ0 hμ h_step_4520) ?_
  rw [h_step_20599]
  exact ennreal_nnreal_le_lem_15 (aux_decl_293 p) w (N * p ^ m)

end aux_sym_5167.AuxNs2379
