module

public import Proofs.ZMod.ZmodNnreal12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs543

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ}

private theorem aux_eq_lem_1539 {r : ℕ} (i : Fin r) : aux_sym_10207.AuxNs829.aux_sym_7793 r i.castSucc = aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ + 1 := by
  simp only [aux_sym_10207.AuxNs829.aux_sym_7793]
  rw [show ((i.castSucc : Fin (r + 1)) : ℕ) = (i : ℕ) from rfl,
    show ((i.succ : Fin (r + 1)) : ℕ) = (i : ℕ) + 1 from rfl]
  push_cast
  ring

private theorem aux_le_lem_9102 {r : ℕ} {k : ℝ} (aux_sym_6142 : 0 ≤ k) (i : Fin r) :
    ((r : ℝ) / 2 + k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ).toNNReal ≤ ((r : ℝ) / 2 + k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.castSucc).toNNReal := by
  apply Real.toNNReal_le_toNNReal
  rw [aux_eq_lem_1539]
  have : k * (aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ + 1) = k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ + k := by ring
  linarith

private theorem aux_le_lem_7735 {r : ℕ} {k : ℝ} (aux_sym_6640 : k ≤ 1) (i : Fin r) :
    ((r : ℝ) / 2 + k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.castSucc).toNNReal ≤ ((r : ℝ) / 2 + k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ).toNNReal + 1 := by
  rw [aux_eq_lem_1539]
  have e : k * (aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ + 1) = k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ + k := by ring
  calc ((r : ℝ) / 2 + k * (aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ + 1)).toNNReal
      ≤ ((r : ℝ) / 2 + k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ + 1).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    _ ≤ ((r : ℝ) / 2 + k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ).toNNReal + (1 : ℝ).toNNReal := Real.toNNReal_add_le
    _ = ((r : ℝ) / 2 + k * aux_sym_10207.AuxNs829.aux_sym_7793 r i.succ).toNNReal + 1 := by rw [Real.toNNReal_one]

theorem of_nnreal_lem_253 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : AuxNs3837 p (a • nnrealDef_146 r b c) := by
  intro i j μ _
  simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_146]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h' zero_le) le_rfl) zero_le

theorem le_of_nnreal_lem_64 (r : ℕ) (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ) (i : Fin r) (l : ℕ) (μ : ℝ) :
    (a • nnrealDef_146 r b c) i.castSucc l μ ≤ (a • nnrealDef_146 r b c) i.succ l μ + μ.toNNReal := by
  simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_146]
  have e : ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) =
      ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1 := by
    have : r - (i : ℕ) = r - ((i : ℕ) + 1) + 1 := by have := i.2; omega
    exact_mod_cast this
  rw [e]
  rcases hb01 l μ with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    have h_step_51624 : a ≤ μ.toNNReal :=
      calc a = (a : ℝ).toNNReal := (Real.toNNReal_coe).symm
        _ ≤ μ.toNNReal := Real.toNNReal_le_toNNReal (hbs l μ (by rw [h1]; exact one_ne_zero))
    calc a * ((((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1) * 1 + c l μ)
        = a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + a := by ring
      _ ≤ a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + μ.toNNReal :=
        add_le_add le_rfl h_step_51624

theorem of_nnreal_lem_10 (r : ℕ) {n : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 n b)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1) (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ) : auxDef_13596 p ((3 * a) • nnrealDef_140 r a b c) := by
  have ha' : (0 : ℝ) < a := ha
  have hk : ∀ j μ, b j μ ≠ 0 → 0 ≤ 1 - 2 * μ / (3 * (a : ℝ)) ∧ 1 - 2 * μ / (3 * (a : ℝ)) ≤ 1 := by
    intro j μ aux_sym_8036
    obtain ⟨h1, h2⟩ := hbs j μ aux_sym_8036
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 2 * μ / (3 * (a : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
  have key : ∀ x y z w : ℝ≥0, 1 + x ≤ z → y ≤ w + 1 → x + y ≤ z + w := fun x y z w h1 h2 =>
    calc x + y ≤ x + (w + 1) := add_le_add le_rfl h2
      _ = (1 + x) + w := by ring
      _ ≤ z + w := add_le_add h1 le_rfl
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_140]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    rcases hb01 j μ with h0 | h1
    · rw [h0, mul_zero, mul_zero]
    · rw [h1, mul_one, mul_one]
      exact aux_le_lem_9102 (hk j μ (by rw [h1]; exact one_ne_zero)).1 i
  · simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_140]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases hb01 (j + 1) μ with h0 | h1
    · rw [h0, mul_zero, add_zero]
      exact (le_add_self.trans (hcb j μ)).trans le_self_add
    · have hbj : b j μ = 1 := by
        rcases hb01 j μ with h | h
        · have := hb.2.2.1 j μ
          rw [h1, h] at this
          exact absurd this (by norm_num)
        · exact h
      have hc' := hcb j μ
      rw [hbj] at hc'
      rw [h1, hbj, mul_one, mul_one]
      exact key _ _ _ _ hc' (aux_le_lem_7735 (hk (j + 1) μ (by rw [h1]; exact one_ne_zero)).2 i)

theorem aux_lem_29351 (n r : ℕ) : auxDef_3059 n (0 : aux_decl_584 r) :=
  fun _ => ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem aux_lem_26294 (r : ℕ) : AuxNs3837 p (0 : aux_decl_584 r) := fun _ _ _ _ => le_rfl

theorem aux_eq_zero_lem_1805 [Fact p.Prime] (n : ℕ) {r : ℕ} (σ : aux_decl_584 r) : primeDef_70 p n 0 σ = 0 := by
  simp [primeDef_70, primeSumDef, aux_sym_9833.Cone.aux_decl_156, aux_sym_9833.aux_sym_23, integralPrimeNnrealDef]

end aux_sym_10207.AuxNs214.AuxNs543

