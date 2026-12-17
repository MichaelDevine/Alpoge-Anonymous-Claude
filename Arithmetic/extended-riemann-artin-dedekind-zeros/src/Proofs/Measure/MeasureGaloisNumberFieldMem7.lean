module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField183
public import Proofs.Measure.MeasureGaloisNumberField165
public import Proofs.Galois.GaloisNumberFieldAlgHom18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs4780
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
open aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasureGaloisNs101 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_zmod_mem_lem_3 {w : AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} (h_step_4520 : w.AuxNs3444 c sc g) (hc₂ : 2 ≤ c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)] {X : ∀ z, aux_sym_1797 → aux_sym_8728 w.D (q z)}
    (hX : AuxNs2909 fun o z => X z o) {x y : ι} (hxy : x ≠ y)
    (aux_sym_2965 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z) :
    ∀ P ∈ sc.ω.S, ∃ E : (aux_sym_1782 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (auxDef_1704 X x y γ)) := by
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_4520.1.2.2.2.1
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.aux_sym_7862 P hP).2
  have h_step_43771 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ auxDef_7490 q x y i := by
    rintro (γ | ⟨⟩)
    · exact aux_sym_2965 γ.1
    · exact aux_sym_2965 y
  have hU := aux_lem_8115 hX hxy
  intro P hP
  have hPs : P ∈ w.aux_sym_5458 := h_step_4520.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  set B : ℝ := g.β * sc.T with h_step_18648
  have hB : 100 ≤ B := by nlinarith
  set M : ℕ := ⌊B ^ 2⌋₊ with h_step_20107
  have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have h_step_52482 : (0 : ℝ) < M := by nlinarith
  have h_step_17019 : 0 < M := by exact_mod_cast h_step_52482
  have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_43576 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
  obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 hPs sc.n (q := auxDef_7490 q x y) ((P : ℕ) ^ sc.n * M)
    (Nat.le_mul_of_pos_right _ h_step_17019)
    (fun i => by
      have h₁ := h_step_43771 i
      have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _)
          (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) h_step_52482.le (pow_nonneg hY _)
      exact_mod_cast h₂.trans h₁)
    (auxDef_1704 X x y) hU
  refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
  have hτ : g.β⁻¹ ≤ sc.τ := h_step_4520.1.1.2
  push_cast
  rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_step_43576.ne',
    div_le_div_iff₀ h_step_52482 (by norm_num)]
  have h_step_45916 : 0 < g.β := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have hc := (AuxNs263.of_galois_number_field_lem_11 w.fld_2853 1).card_le
    have aux_sym_446 : w.aux_sym_9065 ≤ sc.T := by
      have h_step_42554 := h_step_4520.2.2.2
      have hc1 := (AuxNs263.of_galois_number_field_lem_11 w.fld_2853 1).one_le
      nlinarith [le_self_pow₀ hc1 (show (10 : ℕ) ≠ 0 by norm_num)]
    linarith
  have h_step_2030 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
    have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
      rw [h_step_18648]; field_simp
    rw [this]
    nlinarith
  calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := h_step_2030
    _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr h_step_45916])

def algHomExpLogDef_2 (w : AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 w.D (q z)) (x y : ι) (hxy : x ≠ y) (a : ι → aux_sym_4209 L)
    (τ : L ≃ₐ[ℚ] L) (aux_sym_998 : ℝ) (h_step_4520 : w.AuxNs3444 c sc g) (hc₂ : 2 ≤ c)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ sc.T) (h_step_23016 : ∀ z, aux_sym_4209.aux_sym_7508 g sc.n (a z))
    (h_step_5902 : g.β ≤ aux_sym_998) (h_step_32047 : aux_sym_998 ≤ g.β * sc.T ^ 2)
    (hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ)
    (aux_sym_3898 : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a x τ k μ : ℝ) - a y τ k μ) ∧ aux_sym_998 * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (hX : AuxNs2909 fun o z => X z o)
    (h_step_49716 : (Fintype.card (auxDef_5664 w q x y) : ℝ) ≤ Real.exp sc.T)
    (h_step_33525 : (Fintype.card (aux_sym_8728 w.D (q y)) : ℝ) ≤ Real.exp sc.T)
    (aux_sym_2965 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z ∧ (Fintype.card w.D : ℝ) * Real.log (q z) ≤ sc.T)
    (hN : (q y : ℝ) * sc.T ^ c ≤ q x) :
    AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w q x y) (aux_sym_8728 w.D (q y)) (q x) (auxDef_7490 q x y) where
  j := ()
  τ := τ
  card := by rw [Fintype.card_congr (aux_sym_6703 x y hxy)]; exact hcard
  a := fun i => a (aux_sym_6703 x y hxy i.1) i.2
  aux_sym_3831 := fun i => (h_step_23016 _ i.2).1
  fld_2634 := fun i => (h_step_23016 _ i.2).2.1
  le_one := fun i => (h_step_23016 _ i.2).2.2
  aux_sym_998 := aux_sym_998
  fld_529 := h_step_5902
  fld_901 := h_step_32047
  int := hint
  aux_sym_10411 := aux_sym_3898
  eq := heq
  X := X x
  T₀ := fun o γ => X γ.1 o
  T₁ := X y
  exp_card_fld := h_step_49716
  aux_sym_6761 := h_step_33525
  aux_sym_4795 := aux_lem_9246 hX hxy
  U := auxDef_1704 X x y
  fld_499 := fun i => aux_lem_33244 (aux_lem_8115 hX hxy) i
  fld_1426 := fun γ _ _ h => congrFun h γ
  fld_1194 := fun _ _ _ h => h
  log_card_fld_3 := by
    rintro (γ | ⟨⟩)
    · exact aux_sym_2965 γ.1
    · exact aux_sym_2965 y
  aux_sym_3530 := alg_hom_zmod_mem_lem_3 h_step_4520 hc₂ hX hxy fun z => (aux_sym_2965 z).1
  log_card_fld_4 := ⟨hN, (aux_sym_2965 x).2⟩

theorem aux_le_lem_7174 {d aux_sym_9065 T β τ Q Υ aux_sym_8252 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hτ : β⁻¹ ≤ τ) (hd : d ≤ T)
    (aux_sym_6653 : 0 ≤ d) (aux_sym_10160 : aux_sym_9065 ≤ T) (h_step_18879 : 1 ≤ aux_sym_9065) (hQ : 1 ≤ Q) (h_step_6099 : aux_sym_8252 ≤ aux_sym_9065 ^ 3 * T ^ 62 * Q + 1)
    (h_step_2954 : (β * T) ^ 80 ≤ Υ ^ 2) : d * aux_sym_8252 / (Q * Υ ^ 2) ≤ τ / 4 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_45916 : 0 < β := by linarith
  have h_step_54066 : 0 < Υ ^ 2 := lt_of_lt_of_le (by positivity) h_step_2954
  rw [div_le_iff₀ (by positivity)]
  have hc3 : aux_sym_9065 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) aux_sym_10160 3
  have h_step_4553 : 1 ≤ T ^ 65 * Q := by nlinarith [one_le_pow₀ (n := 65) aux_sym_9572]
  have hB1 : aux_sym_9065 ^ 3 * T ^ 62 * Q + 1 ≤ 2 * T ^ 65 * Q := by
    have : aux_sym_9065 ^ 3 * T ^ 62 * Q ≤ T ^ 3 * T ^ 62 * Q := by gcongr
    nlinarith
  have h1 : d * aux_sym_8252 ≤ 2 * T ^ 66 * Q := by
    calc d * aux_sym_8252 ≤ d * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_left (h_step_6099.trans hB1) aux_sym_6653
      _ ≤ T * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * T ^ 66 * Q := by ring
  have h_step_24143 : 8 ≤ T ^ 14 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num)))
  have h_step_15439 : β ≤ β ^ 80 := le_self_pow₀ hβ (by norm_num)
  have h2 : 2 * T ^ 66 * Q * (4 * β) ≤ Q * (β * T) ^ 80 := by
    have e : (β * T) ^ 80 = β ^ 80 * (T ^ 14 * T ^ 66) := by ring
    rw [e]
    have h_step_1384 : 0 ≤ T ^ 66 := by positivity
    have : 8 * β * T ^ 66 ≤ β ^ 80 * (T ^ 14 * T ^ 66) := by
      have := mul_le_mul h_step_15439 (mul_le_mul_of_nonneg_right h_step_24143 h_step_1384) (by positivity) (by positivity)
      linarith
    nlinarith
  calc d * aux_sym_8252 ≤ 2 * T ^ 66 * Q := h1
    _ = β⁻¹ / 4 * (2 * T ^ 66 * Q * (4 * β)) := by field_simp
    _ ≤ β⁻¹ / 4 * (Q * (β * T) ^ 80) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ τ / 4 * (Q * Υ ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h_step_2954 (by linarith)) (by positivity) (by
          have := inv_pos.mpr h_step_45916; linarith)

theorem eq_of_alg_hom_option_lem {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (a : ι → aux_sym_4209 L) (hxy : x ≠ y)
    (τ : L ≃ₐ[ℚ] L) (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (p : Option (aux_sym_1782 x y ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    a (aux_sym_6703 x y hxy (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).1)
        (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).2 =
      (if aux_sym_6703 x y hxy p.1 = x then a y else if aux_sym_6703 x y hxy p.1 = y then a x else a (aux_sym_6703 x y hxy p.1))
        p.2 := by
  obtain ⟨β, τ'⟩ := p
  have n0 : aux_sym_6703 x y hxy none = x := rfl
  have ny : aux_sym_6703 x y hxy (some (.inr ())) = y := rfl
  rcases β with _ | z | ⟨⟩
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny]
    · simp [Equiv.swap_apply_def, n0, hτ, heq τ' hτ]
  · have nz : aux_sym_6703 x y hxy (some (.inl z)) = z.1 := rfl
    simp [Equiv.swap_apply_def, nz, z.2.1, z.2.2]
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny, hxy.symm]
    · simp [Equiv.swap_apply_def, ny, hτ, hxy.symm, (heq τ' hτ).symm]

end aux_sym_10207.AuxNs4780

end
