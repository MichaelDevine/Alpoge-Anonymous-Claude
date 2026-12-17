module
public import Proofs.Measure.MeasurableMeasureMatrix8
public import Proofs.Measure.MeasureZmodPrime69

public import Proofs.Measure.MeasurePolyZmodEq4
public import Proofs.Measure.MeasurePolyZmod3
public import Proofs.Measure.MeasurableMeasureIntegralEq41
public import Proofs.Measure.MeasurableMeasurePolyLt
public import Proofs.Measure.MeasurableMeasureIntegrableLe49
public import Proofs.Measure.MeasureIntegralFilter7
public import Proofs.Measure.MeasurableMeasureMatrix8
public import Proofs.Measure.MeasureZmodPrime69

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs857

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

open Polynomial in
private theorem integral_nnreal_le_of_measurable_lem_2 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    {ε : ℝ} (hε : 0 < ε) {aux_sym_5807 : ℝ≥0} (h_step_21305 : 1 ≤ aux_sym_5807)
    {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * aux_sym_5807) (aux_sym_5807 : ℝ) ⊆ 𝒥) (h_step_41930 : 𝒥 ⊆ aux_decl_165 p)
    {U : Set ℝ} (hU : MeasurableSet U) (h_step_25699 : U ⊆ Set.Ioc (ε * aux_sym_5807) (aux_sym_5807 : ℝ))
    {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / aux_sym_5807) = e ∧ 0 < aux_sym_235 (μ / aux_sym_5807))
    {f g : (ZMod p)[X]} {e' : Fin 3 → ℕ} {t : AuxNs269} (h_step_7003 : AuxNs1219.auxDef_9977 p f g e' t)
    (aux_sym_7719 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * ((aux_sym_6382 f g : ℕ) : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ)) :
    aux_sym_5807 * r * κ * aux_sym_8858 p n (auxDef_13024 r U) + κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 * ∫ μ in U, aux_sym_235 (μ / aux_sym_5807) / μ ≤
      aux_sym_6129 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 Finset.univ fun k : Fin κ =>
               zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)))
        (zmodFinsetDef_9 S n (auxDef_13024 r U) Z t) := by
  have h_step_54652 : (0 : ℝ) < aux_sym_5807 := by
    have : (1 : ℝ) ≤ aux_sym_5807 := by exact_mod_cast h_step_21305
    linarith
  have h_step_16124 : U ⊆ aux_decl_165 p := fun μ hμ => h_step_41930 (hsub (h_step_25699 hμ))
  have hT := fun v : Fin 3 => AuxNs1219.measurable_nnreal_eq_zero_of_prime_lem (p := p) hrn h_step_6528 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v)
  have h_step_25907 : (fun x => aux_sym_4518 Finset.univ fun k : Fin κ =>
      zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 p x))) =
      fun x => zmodFinsetDef_9 S n (auxDef_280 r r (AuxNs1219.nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) (e' (zmodDef_246 p x)) 𝒥) +
        auxDef_280 r r (AuxNs1219.nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) (e' (zmodDef_246 p x)) 𝒥)) Z (aux_sym_115 (zmodDef_246 p x)) := by
    funext x
    rw [zmodFinsetDef_9, (hT (zmodDef_246 p x)).2.2.2.2.2.2.1]
  rw [h_step_25907]
  obtain ⟨-, -, aux_sym_4448, h_step_42243, hσ, h_step_5365⟩ := AuxNs1219.integral_eq_of_measurable_prime_lem_2 (n := n) hW hrn hU h_step_16124 (hT 0).2.2.2.2.2.2.2.1
  have hB := AuxNs1219.sum_le_of_zmod_lem_8 S hW hp hn aux_sym_5944 h_step_7003 hσ h_step_5365
    (fun v => auxDef_280 r r (AuxNs1219.nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥))
    (fun v => auxDef_280 r r (AuxNs1219.nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥))
    (fun v => (hT v).1) (fun v => (hT v).2.1) (fun v => (hT v).2.2.1) (fun v => (hT v).2.2.2.1)
    (fun v => (hT v).2.2.2.2.1) (fun v h => (hT v).2.2.2.2.2.1 h)
  refine le_trans ?_ hB
  have hg : ∀ v, primeSumDef p n (auxDef_280 r r (AuxNs1219.nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥)) (auxDef_13024 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + aux_sym_7106 r) / 2 *
        ∫ μ in U, (AuxNs1219.nnrealIndicatorDef_6 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (AuxNs1219.integral_eq_of_measurable_prime_lem_2 (n := n) hW hrn hU h_step_16124 (hT v).2.2.2.2.2.2.2.1).1
  have hG : ∀ v, primeDef_70 p n (auxDef_280 r r (AuxNs1219.nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥)) (auxDef_13024 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - aux_sym_7106 r) / 2 *
        ∫ μ in U, (AuxNs1219.nnrealIndicatorDef_10 (aux_sym_5807 * (aux_decl_274 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (AuxNs1219.integral_eq_of_measurable_prime_lem_2 (n := n) hW hrn hU h_step_16124 (hT v).2.2.2.2.2.2.2.2).2.1
  have h_step_3341 := AuxNs1219.aux_le_lem_782 (aux_sym_5807 := aux_sym_5807) (by exact_mod_cast h_step_54652) (b := ε * aux_sym_5807) (mul_pos hε h_step_54652) hU h_step_25699
    (fun μ hμ => hsub (h_step_25699 hμ)) he aux_sym_7719 hsum ((r : ℝ) * ((r : ℝ) * (r + 1) / 2)) (aux_sym_7106 r) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left h_step_3341 (Nat.cast_nonneg (α := ℝ) κ)
  simp only [hg, hG, aux_sym_4448, h_step_42243]
  convert hk using 1 <;> ring

theorem integral_nnreal_le_of_measurable_lem_3 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_step_42180 : 20 / ε < p) {aux_sym_5807 : ℝ≥0} (h_step_21305 : 1 ≤ aux_sym_5807)
    {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * aux_sym_5807) (aux_sym_5807 : ℝ) ⊆ 𝒥) (h_step_41930 : 𝒥 ⊆ aux_decl_165 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_25699 : U ⊆ Set.Ioc ((aux_sym_5807 : ℝ) / 2) aux_sym_5807) (hD : ∀ μ ∈ U, 0 < aux_sym_235 (μ / aux_sym_5807)) :
    aux_sym_5807 * r * κ * aux_sym_8858 p n (auxDef_13024 r U) + κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 * ∫ μ in U, aux_sym_235 (μ / aux_sym_5807) / μ ≤
      aux_sym_6129 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 Finset.univ fun k : Fin κ =>
               zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)))
        (zmodFinsetDef_9 S n (auxDef_13024 r U) Z (some 0)) := by
  have h_step_54652 : (0 : ℝ) < aux_sym_5807 := by
    have : (1 : ℝ) ≤ aux_sym_5807 := by exact_mod_cast h_step_21305
    linarith
  obtain ⟨h_step_7003, aux_sym_8921⟩ := AuxNs1219.zmod_eq_of_prime_lem_5 hp
  have h_step_32997 : U ⊆ Set.Ioc (ε * aux_sym_5807) (aux_sym_5807 : ℝ) := fun μ hμ =>
    ⟨lt_of_le_of_lt (by nlinarith) (h_step_25699 hμ).1, (h_step_25699 hμ).2⟩
  refine integral_nnreal_le_of_measurable_lem_2 S hW hp hn hrn aux_sym_5944 hε h_step_21305 h_step_6528 hsub h_step_41930 hU h_step_32997 (e := fun _ => 1) (fun μ hμ => ⟨?_, hD μ hμ⟩)
    h_step_7003 (fun _ => le_rfl) ?_
  · funext v
    apply aux_eq_lem_15930
    have h1 := (h_step_25699 hμ).1
    rw [lt_div_iff₀ h_step_54652]
    linarith
  · rw [aux_sym_8921]
    simp

theorem integral_nnreal_le_of_measurable_lem (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_step_42180 : 20 / ε < p) {aux_sym_5807 : ℝ≥0} (h_step_21305 : 1 ≤ aux_sym_5807)
    {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * aux_sym_5807) (aux_sym_5807 : ℝ) ⊆ 𝒥) (h_step_41930 : 𝒥 ⊆ aux_decl_165 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_25699 : U ⊆ Set.Ioc (ε * aux_sym_5807) (2 / 5 * aux_sym_5807)) {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / aux_sym_5807) = e)
    (hD : ∀ μ ∈ U, 0 < aux_sym_235 (μ / aux_sym_5807)) :
    ∃ t : AuxNs269, aux_sym_5807 * r * κ * aux_sym_8858 p n (auxDef_13024 r U) + κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 * ∫ μ in U, aux_sym_235 (μ / aux_sym_5807) / μ ≤
      aux_sym_6129 (aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 Finset.univ fun k : Fin κ =>
               zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0)))
        (zmodFinsetDef_9 S n (auxDef_13024 r U) Z t) := by
  have h_step_54652 : (0 : ℝ) < aux_sym_5807 := by
    have : (1 : ℝ) ≤ aux_sym_5807 := by exact_mod_cast h_step_21305
    linarith
  have h_step_32997 : U ⊆ Set.Ioc (ε * aux_sym_5807) (aux_sym_5807 : ℝ) := fun μ hμ =>
    ⟨(h_step_25699 hμ).1, le_trans (h_step_25699 hμ).2 (by nlinarith)⟩
  rcases Set.eq_empty_or_nonempty U with h_step_23455 | ⟨μ₀, hμ₀⟩
  · obtain ⟨h_step_7003, aux_sym_8921⟩ := AuxNs1219.zmod_eq_of_prime_lem_5 hp
    refine ⟨some 0, integral_nnreal_le_of_measurable_lem_2 S hW hp hn hrn aux_sym_5944 hε h_step_21305 h_step_6528 hsub h_step_41930 hU h_step_32997 (e := fun _ => 1)
      (fun μ hμ => by rw [h_step_23455] at hμ; exact absurd hμ (Set.notMem_empty μ)) h_step_7003 (fun _ => le_rfl) ?_⟩
    rw [aux_sym_8921]
    simp
  have hx : 0 < μ₀ / aux_sym_5807 := div_pos (lt_trans (mul_pos hε h_step_54652) (h_step_25699 hμ₀).1) h_step_54652
  have hex : ev (μ₀ / aux_sym_5807) = e := he μ₀ hμ₀
  have hA : ∀ v, 0 ≤ A v := fun v => by fin_cases v <;> norm_num [A]
  have hfl : ∀ v, 0 ≤ ⌊A v / (μ₀ / aux_sym_5807)⌋ := fun v => Int.floor_nonneg.2 (div_nonneg (hA v) hx.le)
  have he1 : ∀ v, 1 ≤ e v := by
    intro v
    rw [← hex]
    unfold ev
    have := Finset.sum_nonneg (s := Finset.univ.erase v) (fun v' _ => hfl v')
    linarith
  have heN : ∀ v, (((e v).toNat : ℕ) : ℤ) = e v := fun v => Int.toNat_of_nonneg (by linarith [he1 v])
  have hF0 : 0 ≤ ∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ := Finset.sum_nonneg fun v _ => hfl v
  have hd : (((∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ + 1).toNat : ℕ) : ℤ) = ∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have h_step_46680 : ∑ v, e v = 2 * ∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ + 3 := by rw [← hex]; exact sum_eq_lem_868 _
  have h_step_22641 : ∑ v, (e v).toNat = 2 * (∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ + 1).toNat + 1 := by
    have : ((∑ v, (e v).toNat : ℕ) : ℤ) = ((2 * (∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ + 1).toNat + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun v _ => heN v), h_step_46680, hd]
      ring
    exact_mod_cast this
  have h_step_16059 : ∀ v v', v ≠ v' → (∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ + 1).toNat < (e v).toNat + (e v').toNat := by
    intro v v' h
    have h1 := sum_lt_lem_6 hx h
    rw [hex] at h1
    have : (((∑ v, ⌊A v / (μ₀ / aux_sym_5807)⌋ + 1).toNat : ℕ) : ℤ) < (((e v).toNat + (e v').toNat : ℕ) : ℤ) := by
      push_cast
      rw [heN, heN, hd]
      exact h1
    exact_mod_cast this
  obtain ⟨f, g, e', t, h_step_7003, hle, hsum'⟩ := AuxNs1219.zmod_sum_le_of_prime_lem hp (fun v => (e v).toNat) _ h_step_22641 h_step_16059
  refine ⟨t, integral_nnreal_le_of_measurable_lem_2 S hW hp hn hrn aux_sym_5944 hε h_step_21305 h_step_6528 hsub h_step_41930 hU h_step_32997 (e := e)
    (fun μ hμ => ⟨he μ hμ, hD μ hμ⟩) h_step_7003 (fun v => ?_) ?_⟩
  · rw [← heN v]
    exact_mod_cast hle v
  · have h2 : ((∑ v, (e v).toNat + 2 * aux_sym_6382 f g + 1 : ℕ) : ℤ) ≤ ((2 * ∑ v, e' v : ℕ) : ℤ) := by
      exact_mod_cast hsum'
    push_cast at h2
    rw [Finset.sum_congr rfl (fun v _ => heN v)] at h2
    exact h2

end aux_sym_10207.Filter.AuxNs857
