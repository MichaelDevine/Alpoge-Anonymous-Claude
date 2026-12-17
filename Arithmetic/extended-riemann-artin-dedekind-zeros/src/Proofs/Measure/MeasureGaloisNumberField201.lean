module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasureGaloisNumberFieldLe226
public import Proofs.Measure.MeasureGaloisNumberFieldLe31
public import Proofs.Measure.MeasurableMeasureGaloisEq
public import Proofs.Measure.MeasureIntegrableIntegralEq51
public import Proofs.Measure.MeasureGaloisNumberFieldLe2
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero14
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n m F : ℕ) (f : ι → AuxNs2220 L) (Λ : ℝ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ n → n ≤ m → F ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ a τ j, f a τ j ≤ n) → (∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.aux_sym_7328) →
      (∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0) →
      (∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.auxDef_12773 x = E.auxDef_12773 y → x = y) →
      (∀ V, E.algHomFinsetSumDef_4 (sumDef_185 f) V ≤ F) → (∀ a τ j, f a τ j ≠ 0 → E.expDef_32 (j + 1) ≤ Λ) →
      (F : ℝ) * Λ / E.P ≤ E.A → 0 ≤ Λ →
      ∃ σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ, (∀ V j, 0 ≤ σ V j) ∧ (∀ V j, σ V j ≤ F * Λ / E.P) ∧
        aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_114 σ F)) ∧ E.AuxNs2658 m F (E.Z ^ k)⁻¹ (E.aux_sym_8338 (E.algHomDef_114 σ F)) ∧
        ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q), aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * F) q →
          (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
          (E.A : ℝ) * sumDef_210 m (E.aux_sym_8338 (E.algHomDef_114 σ F)) + E.AuxStruct7 (sumDef_185 f) -
              (Real.sqrt E.N₁)⁻¹ * ∑ a, ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328,
                aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f a τ j))) q X) * aux_sym_2804 (E.finsetDef_11 (σ (E.auxDef_12773 (τ, j))) F X) -
              E.g.β * (E.Z ^ k)⁻¹ ≤
            ∑ a, E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (f a)) q X) (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 σ F)) q X)) := by
  intro κ k
  obtain ⟨aux_sym_2847, hR⟩ := aux_exists_lem_6 hH k
  obtain ⟨aux_sym_6792, hP⟩ := alg_hom_exp_ne_zero_lem_2 hH (k + κ + 4)
  obtain ⟨cS, hS⟩ := alg_hom_dist_ne_zero_lem hH (k + κ + 4)
  obtain ⟨cN, hN⟩ := dist_eq_zero_lem_7 (L := L)
  refine ⟨max (max aux_sym_2847 aux_sym_6792) (max cS (max cN (k + 4))), ?_⟩
  intro E hE ι _ _ n m F f Λ hcard hn hnm h_step_6425 h_step_38147 hmn h_step_32633 hbelow hdisj aux_sym_3753 h_step_41141 aux_sym_10764 h_step_27993 hΛ
  classical
  have h : E.AlgHomStruct2 f n m F Λ :=
    ⟨hn, hnm, h_step_6425, h_step_38147, hmn, h_step_32633, hbelow, hdisj, aux_sym_3753, h_step_41141, aux_sym_10764, h_step_27993, hΛ⟩
  have hR' := hR E (hE.mono (le_max_of_le_left (le_max_left _ _))) f n m F Λ h
  have hu : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hu0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hT : E.Z ^ (k + 4) ≤ E.sc.T :=
    (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).2.1
  have hmem : ∀ τ j, j < E.aux_sym_7328 → E.auxDef_12773 (τ, j) ∈ E.auxDef_252 := by
    intro τ j hj
    unfold auxDef_252
    exact Finset.mem_image.2 ⟨(τ, j), by simp [hj], rfl⟩
  let σ' : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ := fun V => if V ∈ E.auxDef_252 then E.algHomDef_215 (sumDef_185 f) V else 0
  have h_step_26163 : ∀ V j, 0 ≤ σ' V j := by
    intro V j
    by_cases hV : V ∈ E.auxDef_252
    · simp only [σ', if_pos hV]
      exact aux_sym_141.aux_sym_239.aux_le_lem_2416 (fun i _ => E.le_of_alg_hom_lem_80 _ V i) j
    · simp only [σ', if_neg hV, Pi.zero_apply, le_refl]
  have h_step_24565 : ∀ V j, σ' V j ≤ F * Λ / E.P := by
    intro V j
    by_cases hV : V ∈ E.auxDef_252
    · simp only [σ', if_pos hV]
      exact E.le_of_alg_hom_lem_15 h hV j
    · simp only [σ', if_neg hV, Pi.zero_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ) (Nat.cast_nonneg _)
  have h_step_7003 : E.algHomDef_114 σ' F = E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F := by
    funext τ j l
    unfold algHomDef_114
    by_cases h1 : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ l < F
    · have hV : (τ, j) ∈ E.auxDef_252 := by
        have := hmem τ j h1.1
        rwa [h1.2.1] at this
      simp only [if_pos h1, σ', if_pos hV]
    · simp only [if_neg h1]
  refine ⟨σ', h_step_26163, h_step_24565, h_step_7003 ▸ hR'.1, h_step_7003 ▸ hR'.2, ?_⟩
  intro q _ X hadm h_step_24938 hq hX
  rw [h_step_7003]
  have h_step_19785 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328,
      aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f a τ j))) q X) * aux_sym_2804 (E.finsetDef_11 (σ' (E.auxDef_12773 (τ, j))) F X) =
        ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f a τ j))) q X) *
          aux_sym_2804 (E.finsetDef_11 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, j))) F X) := by
    intro a
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [σ', if_pos (hmem τ j (Finset.mem_range.1 hj))]
  simp only [h_step_19785]
  set Θ := E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F with hΘ
  set n0 := E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 Θ) q X) with aux_sym_1930
  have h_step_2247 : E.AuxNs2627 m (E.aux_sym_8338 Θ) q := ⟨le_trans hn hnm, hmn, h_step_38147, hR'.1, hadm⟩
  obtain ⟨hvol, hdist⟩ := hN E (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    m q (E.aux_sym_8338 Θ) X h_step_2247 hX
  have h_step_51285 : E.AuxNs421 m F q := E.aux_lem_6145 h_step_24938
  have aux_sym_9959 : (F : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F : ℝ) ≤ m := by exact_mod_cast h_step_6425
    have h2 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set x := E.g.β * (E.Z ^ (k + κ + 4))⁻¹ with hx
  have h_step_22216 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328,
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f a τ j))) q X) n0 - x ≤ E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (f a)) q X) n0 := by
    intro a
    exact hS E (hE.mono (le_max_of_le_right (le_max_left _ _))) m F q (f a) X n0 (le_trans hn hnm) aux_sym_9959
      (fun τ j => le_trans (h_step_32633 a τ j) hnm) (aux_sym_3753 a)
      (fun V => le_trans (E.le_of_alg_hom_lem_14 (fun τ j =>
        Finset.single_le_sum (f := fun b => f b τ j) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) V)
        (h_step_41141 V))
      (E.aux_lem_27419 (f a) (fun τ j => le_trans (h_step_32633 a τ j) hnm) (le_trans hn hnm) hmn h_step_38147 hadm)
      h_step_51285 hX hvol hdist
  have h_step_19583 : ∀ a τ j, E.auxDef_5233 * ∑ l ∈ Finset.range (f a τ j),
        E.algHomDef_200 (sumDef_185 f) (E.auxDef_12773 (τ, j)) (E.auxDef_2186 j) l -
      (Real.sqrt E.N₁)⁻¹ * (aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f a τ j))) q X) *
        aux_sym_2804 (E.finsetDef_11 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, j))) F X)) - x ≤
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ j (f a τ j))) q X) n0 := by
    intro a τ j
    by_cases hz : f a τ j = 0
    · rw [hz, E.eq_zero_of_alg_hom_lem_21, E.aux_eq_zero_lem_975, E.aux_eq_zero_lem_1145]
      have : 0 < x := by positivity
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      linarith
    · have := hP E (hE.mono (le_max_of_le_left (le_max_right _ _))) f n m F Λ q X a τ j h hz hadm h_step_24938 hq hX
      rw [← mul_assoc]
      exact this
  have h_step_39682 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range E.aux_sym_7328) => h_step_19583 a τ j
  have h_step_10244 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_step_22216 a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at h_step_39682 h_step_10244
  have hreg := E.finset_sum_mem_of_alg_hom_lem_2 h (fun V k l => E.algHomDef_200 (sumDef_185 f) V k l)
  have hst := E.finset_sum_le_lem_145 (sumDef_185 f) h_step_41141
  have h_step_42243 := E.finset_sum_eq_of_alg_hom_lem_3 σ' h_step_6425 h_step_26163 (fun V j => le_trans (h_step_24565 V j) h_step_27993)
  rw [h_step_7003] at h_step_42243
  have h_step_38663 : ∑ V ∈ E.auxDef_252, E.auxDef_5233 * ∑ j ∈ Finset.range F, σ' V j =
      E.auxDef_5233 * ∑ V ∈ E.auxDef_252, ∑ j ∈ Finset.range F, E.algHomDef_215 (sumDef_185 f) V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [σ', if_pos hV]
  rw [h_step_38663] at h_step_42243
  obtain ⟨hc1, aux_sym_514, h_step_17229, aux_sym_2961⟩ := E.alg_hom_card_le_lem_2 (ι := ι) κ hcard
  have key : ∀ (y : ℝ) (κ' j : ℕ), 0 ≤ y → y ≤ E.Z ^ κ' → y * (E.Z ^ (j + κ'))⁻¹ ≤ (E.Z ^ j)⁻¹ := by
    intro y κ' j hy0 hy
    rw [pow_add, mul_inv]
    calc y * ((E.Z ^ j)⁻¹ * (E.Z ^ κ')⁻¹) = (E.Z ^ j)⁻¹ * (y * (E.Z ^ κ')⁻¹) := by ring
      _ ≤ (E.Z ^ j)⁻¹ * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hy
      _ = (E.Z ^ j)⁻¹ := mul_one _
  have e1 : (Fintype.card ι : ℝ) * x ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have hc : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 2) := le_trans hcard (pow_le_pow_right₀ (by linarith) (by omega))
    have := key _ (κ + 2) (k + 2) (Nat.cast_nonneg _) hc
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)
        = E.g.β * ((Fintype.card ι : ℝ) * (E.Z ^ (k + κ + 4))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have e2 : (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.aux_sym_7328 : ℝ) * x)) ≤
      E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have := key _ (κ + 2) (k + 2) (by positivity) hc1
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.aux_sym_7328 : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)))
        = E.g.β * ((Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328 * (E.Z ^ (k + κ + 4))⁻¹) := by
          ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have aux_sym_6639 : ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) ≤ E.Z ^ 3 := by
    calc ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) ≤ ∑ _V ∈ E.auxDef_252, (F : ℝ) :=
          Finset.sum_le_sum fun V _ => by exact_mod_cast h_step_41141 V
      _ = (E.auxDef_252.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ E.Z ^ 2 * E.Z := by
          have h1 : (F : ℝ) ≤ E.Z := le_trans (by exact_mod_cast h_step_6425) h_step_38147
          exact mul_le_mul aux_sym_514 h1 (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ 3 := by ring
  have aux_sym_7858 : E.auxDef_5233 * (E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have aux_sym_4786 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hT
    have hs0 : 0 ≤ ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
      have h2 : E.g.β / E.sc.T ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h3 := key (∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ)) 3 (k + 1) hs0 aux_sym_6639
      rw [show k + 1 + 3 = k + 4 by ring] at h3
      calc E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ)
          ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hs0
        _ = E.g.β * ((∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ)) * (E.Z ^ (k + 4))⁻¹) := by ring
        _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
    have h4 : 0 ≤ E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) := by positivity
    calc E.auxDef_5233 * (E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ))
        ≤ 1 * (E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ)) :=
          mul_le_mul_of_nonneg_right aux_sym_2961 h4
      _ = E.g.β / E.sc.T * ∑ V ∈ E.auxDef_252, (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) := one_mul _
      _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := h1
  have aux_sym_755 : 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 1 := by rw [pow_one]; linarith
    have h1 := key 2 1 (k + 1) (by norm_num) hZ2
    rw [show k + 1 + 1 = k + 2 by ring] at h1
    have h3 : 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
      have h5 : (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ / 2 := by
        have := key 2 1 k (by norm_num) hZ2
        linarith
      have aux_sym_10106 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by linarith
      linarith
    calc 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹
        = E.g.β * (2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
  rw [hreg] at h_step_39682
  linarith

end aux_sym_10207.AuxNs3964

end
