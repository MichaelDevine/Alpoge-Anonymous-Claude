import Proofs.NumberField.NumberFieldMvpolyDet2

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module Height AuxNs3151.AuxNs963

private theorem card_lt_lem_16 {q : ℕ} (hq : 0 < q) (N : ℕ) : 0 < Fintype.card (AuxNs3235 q N) := by
  refine Fintype.card_pos_iff.mpr ⟨⟨fun i => if i = ⟨0, hq⟩ then Fin.last N else 0, ?_⟩⟩
  simp [apply_ite (fun x : Fin (N + 1) => (x : ℕ))]

private theorem of_mvpoly_lem_382 {K α π : Type} [Field K] {q m a N₀ : ℕ}
    {ω : α → MvPolynomial (Fin q) K} {l : π → MvPolynomial (Fin q) K} (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (mvpolyProdDef_5 ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

private theorem log_lem_35 {n q m a N₀ R : ℕ} (hq : 0 < q) :
    Real.log ((((2 * n + 1) ^ (2 * n) * q ^ m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) =
      (q * a * R : ℕ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) + (q * N₀ * R : ℕ) * Real.log (2 * q) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h₁ : ((2 * n + 1 : ℝ) ^ (2 * n) * (q : ℝ) ^ m) ≠ 0 := by positivity
  have h₂ : (2 * q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂), Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem aux_le_lem_2797 {q a k N₀ m R h aux_sym_4181 cH d C₁ C₂ : ℝ} (hD : 0 < N₀ + a * m) (hR : 0 < R)
    (hyp : (q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h ≤
      q * a * R * cH + (N₀ + a * m) * R * aux_sym_4181 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂)) :
    ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h ≤
      aux_sym_4181 + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂) := by
  have h_step_3064 : 0 < (N₀ + a * m) * R := mul_pos hD hR
  have e : ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h -
      (aux_sym_4181 + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂)) =
      ((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * aux_sym_4181 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R) := by
    field_simp
    ring
  have : (((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * aux_sym_4181 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h_step_3064.le
  linarith

theorem aux_lem_12977 : auxDef_10717 := by
  intro h_step_39162 h_step_40869 h_step_7093 h_step_49374 h_step_33728 h_step_6052 h_step_23787 h_step_5812 F ι τ _ _ _ n Λ ρ s z q y hq hcard hm hW hΛ h_step_26866
    h_step_37986 h_step_23585
  have hz : z ≠ 0 := by simpa using h_step_23585.ne_zero 0
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hz
  obtain ⟨N₀, hN₀⟩ := h_step_39162 F q s.m (Fin s.N) (aux_sym_6468 s z y b₀) (h_step_40869 F τ Λ s z q y b₀)
    (h_step_7093 F ι τ Λ ρ s z q y b₀ h_step_26866 h_step_37986 h_step_23585 hb₀)
  refine ⟨N₀, fun a ha => ?_⟩
  obtain ⟨hl, h_step_10157⟩ := h_step_49374 F τ q z y
  have h_step_26873 := h_step_33728 F q (Fin s.N) (τ × τ) (aux_sym_6468 s z y b₀) (aux_sym_4174 z y) s.m N₀ s.pos
    (h_step_40869 F τ Λ s z q y b₀) hl (h_step_10157 h_step_23585) hN₀ a
  obtain ⟨aux_sym_10991, aux_sym_9291⟩ := h_step_6052 F q (N₀ + a * s.m) ((Fin a → Fin s.N) × (Fin N₀ → τ × τ))
    (fun AB => mvpolyProdDef_5 (aux_sym_6468 s z y b₀) (aux_sym_4174 z y) AB.1 AB.2)
    (fun AB => of_mvpoly_lem_382 (h_step_40869 F τ Λ s z q y b₀) hl AB.1 AB.2) h_step_26873
  have hloc := fun v => h_step_23787 F ι τ v n Λ ρ s z q y b₀ a N₀ aux_sym_10991 hq hcard hm hW hΛ h_step_26866 h_step_37986 h_step_23585 hb₀
  set R := Fintype.card (AuxNs3235 q (N₀ + a * s.m))
  have hL : (1 : ℝ) ≤ ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := h_step_5812 F _ q (q * a * R * s.k + (N₀ + a * s.m) * R * (q + 1)) (q * a * R * (s.W + s.k)) (q * a * R)
    ((N₀ + a * s.m) * R) (2 * q * N₀ * R) τ (Σ i, (s.σ i).support)
    ((Fin (q + 1) → τ) × (Fin (q + 1) → τ)) τ _ (z b₀) z (fun p => (s.σ p.1).coeff p.2)
    (fun p => matrixDef_211 Λ z (Fin.cons z y) p.1 p.2) z hL aux_sym_9291 hb₀ hz (fun v _ => (hloc v).1)
    (fun v aux_sym_6589 => (hloc v).2 (AdmissibleAbsValues.isNonarchimedean v aux_sym_6589))
  rw [log_lem_35 hq] at key
  change _ ≤ _ * aux_decl_970 s.σ + _ * auxDef_12036 Λ z y + _ + _ at key
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (card_lt_lem_16 hq _)
  have hD : (0 : ℝ) < N₀ + a * s.m := by
    have : (0 : ℝ) < a * s.m := mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr s.pos)
    positivity
  push_cast at key
  exact aux_le_lem_2797 hD hR (by linarith)

end aux_sym_5167.AuxNs409.AuxNs952
