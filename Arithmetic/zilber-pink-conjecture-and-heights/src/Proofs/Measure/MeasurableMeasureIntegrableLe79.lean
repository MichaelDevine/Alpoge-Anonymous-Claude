module
public import Proofs.Measure.MeasureIntegralZmod20
public import Proofs.Measure.MeasureIntegralMatrixEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem integral_zmod_le_of_prime_lem {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} (c : Core W) (D : AuxNs413 c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂measureEnnrealDef p ≤ 4 * l ^ 2)
    (h_step_41736 : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂))
    (z : Fin k → W.M.F) (E' : aux_sym_10033.AuxStruct29 W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = aux_sym_9362 _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (aux_sym_6080 : ∀ v : Fin k, dist (z v) (c.aux_decl_62 (D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).aux_sym_347 ((Q : aux_sym_7932 p), 1)) ≤ 1)
    (aux_sym_6589 : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7932 p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, aux_sym_6129 (z v) (h (-((v : ℕ) : ℤ))) - aux_sym_2804 (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (nnreal_aux_2 k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hp3 : 3 ≤ p := le_trans hk hkp
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hf' : aux_sym_5666 p (nnreal_aux_2 k f) := AuxNs5807.of_nnreal_lem_131 k hf
  have hr : aux_sym_5666 p (f - nnreal_aux_2 k f) := AuxNs5807.of_nnreal_lem_144 k hf
  have hm : D.m = measureEnnrealDef p := D.aux_sym_3515 hp3
  have h_step_39849 : ∀ v : Fin k, (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω := by
    intro v
    funext ω
    push_cast
    ring
  have h_step_42453 : ∀ s : ℤ, dist ((E'.h W.mass).aux_sym_347 ((s : aux_sym_7932 p), 1))
      ((k : ℝ≥0) • c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂)) ≤ k * δ + 1 := by
    intro s
    have h1 := dist_sum_le_lem_29 c hkp E' hg s fun v => D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω
    rw [hz] at h1
    have hsum : ∑ v : Fin k, dist (z v) (c.aux_decl_62 (D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤
        k * δ := by
      calc _ ≤ ∑ _v : Fin k, δ := Finset.sum_le_sum fun v _ => aux_sym_6080 v
        _ = k * δ := by simp
    have h_step_5652 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ := fun μ hμ => hfμ μ (by linarith [hμ.1])
    have h_step_28272 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 2 * l < μ → f μ = 0 := by
      intro μ _ hμ
      by_contra aux_sym_8036
      linarith [(hsupp μ aux_sym_8036).2]
    have h2 := zmod_dist_le_lem_25 D hk hkp hf h_step_5652 (show (0 : ℝ) ≤ 2 * l by linarith) h_step_28272 he s
    have h3 : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p ≤ 1 := by
      have : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p = 4 * k * l * √(Real.log p) / p := by ring
      linarith
    have h4 : dist (c.aux_decl_62 (aux_sym_5944 p (AuxNs284.aux_sym_118 k)
          (fun v => D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂)) ≤ 1 := by
      rw [← c.eq_of_nnreal_lem_250, c.aux_lem_6748.dist_eq]
      linarith
    linarith [dist_triangle ((E'.h W.mass).aux_sym_347 ((s : aux_sym_7932 p), 1)) (c.aux_decl_62 (aux_sym_5944 p (AuxNs284.aux_sym_118 k)
          (fun v => D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂))]
  have h_step_18966 : ∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂)) ≤ k * δ + 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with h_step_1917 | hs
    · rw [h_step_1917]
      linarith [dist_triangle (h Q) ((E'.h W.mass).aux_sym_347 ((Q : aux_sym_7932 p), 1))
        ((k : ℝ≥0) • c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (Q : ZMod p) * e₂ ω) ⊞₂
          D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂)), h_step_42453 Q]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [aux_sym_6589 v, h_step_42453 (-((v : ℕ) : ℤ)), dist_triangle (h (-((v : ℕ) : ℤ)))
        ((E'.h W.mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7932 p), 1))
        ((k : ℝ≥0) • c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ⊞₂
          D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂))]
  refine ⟨h_step_18966, ?_⟩
  obtain ⟨T, h_step_53689⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.aux_sym_2265 (nnreal_aux_2 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.aux_sym_2265 (f - nnreal_aux_2 k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  simp only [← h_step_53689] at h_step_18966
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) →
      Integrable (fun μ => (g μ : ℝ) ^ 2) (measureEnnrealDef p) := by
    intro g hgm hgf
    refine Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
    have h0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hfl μ]
  have aux_sym_7635 := hint _ hf'.1 (AuxNs5807.aux_sym_9584 k f)
  have aux_sym_4725 := hint _ hr.1 fun μ => (tsub_le_self : f μ - nnreal_aux_2 k f μ ≤ f μ)
  have hsq : ∫ μ, (nnreal_aux_2 k f μ : ℝ) ^ 2 ∂measureEnnrealDef p + ∫ μ, ((f - nnreal_aux_2 k f) μ : ℝ) ^ 2 ∂measureEnnrealDef p ≤ 4 * l ^ 2 := by
    rw [← integral_add aux_sym_7635 aux_sym_4725]
    refine le_trans (integral_mono (aux_sym_7635.add aux_sym_4725) (hint f hf.1 fun _ => le_rfl) fun μ => ?_) hf2
    have aux_sym_7719 := AuxNs5807.aux_sym_9584 k f μ
    have h0 : (0 : ℝ) ≤ nnreal_aux_2 k f μ := (nnreal_aux_2 k f μ).2
    have h1 : (nnreal_aux_2 k f μ : ℝ) ≤ f μ := by exact_mod_cast aux_sym_7719
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub aux_sym_7719]
    nlinarith
  have h_step_5918 : ∀ s : ℤ, aux_sym_2804 (T s) ^ 2 =
      ∫ μ, (nnreal_aux_2 k f μ : ℝ) ^ 2 ∂measureEnnrealDef p + ∫ μ, ((f - nnreal_aux_2 k f) μ : ℝ) ^ 2 ∂measureEnnrealDef p := by
    intro s
    rw [h_step_53689, MeasureIntegralNs3.integral_of_zmod_nnreal_lem_3 D he (s : ZMod p) hf' hr, hm]
  have h_step_29166 : ∀ s : ℤ, aux_sym_2804 (T s) ≤ 2 * l := by
    intro s
    have := h_step_5918 s
    nlinarith [aux_sym_6881 (T s)]
  have h_step_42654 : ∀ v : Fin k, aux_sym_2804 (c.aux_decl_62 (D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := by
    intro v
    rw [(c.aux_eq_lem_14581 _ 0).2, h_step_39849 v]
    have key : aux_sym_2804 (D.aux_sym_2265 f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ^ 2 ≤ 4 * l ^ 2 := by
      rw [← aux_sym_2604, D.aux_sym_4277 hf hf (MeasureIntegralNs3.aux_lem_14401 he ((((-((v : ℕ) : ℤ)) : ℤ) : ZMod p))).aux_decl_90, hm]
      calc ∫ μ, ((f μ : ℝ) * f μ) ∂measureEnnrealDef p = ∫ μ, (f μ : ℝ) ^ 2 ∂measureEnnrealDef p := by simp only [sq]
        _ ≤ 4 * l ^ 2 := hf2
    nlinarith [aux_sym_6881 (D.aux_sym_2265 f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω)]
  have h_step_29262 : ∀ v : Fin k, aux_sym_6129 (c.aux_decl_62 (D.aux_sym_2265 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.aux_decl_62 (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * nnreal_aux_2 k f μ) ∂measureEnnrealDef p := by
    intro v
    rw [eq_of_nnreal_lem_359, (c.aux_eq_lem_14581 _ _).1, h_step_39849 v, h_step_53689, MeasureIntegralNs3.integral_of_zmod_nnreal_lem_4 D he _ hf hf' hr, hm,
      NNReal.coe_natCast]
  have h_step_55190 : aux_sym_2804 ((k : ℝ≥0) • c.aux_decl_62 (T Q)) ^ 2 =
      (k : ℝ) ^ 2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ) ^ 2 ∂measureEnnrealDef p + ∫ μ, ((f - nnreal_aux_2 k f) μ : ℝ) ^ 2 ∂measureEnnrealDef p) := by
    rw [aux_eq_lem_14871, (c.aux_eq_lem_14581 _ 0).2, mul_pow, h_step_5918, NNReal.coe_natCast]
  have h_step_33814 : ∀ s : ℤ, aux_sym_2804 ((k : ℝ≥0) • c.aux_decl_62 (T s)) ≤ k * (2 * l) := by
    intro s
    rw [aux_eq_lem_14871, (c.aux_eq_lem_14581 _ 0).2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left (h_step_29166 s) (by positivity)
  have gen : ∀ (aux_sym_5578 hh X Y : W.M.F) (I : ℝ), aux_sym_6129 X Y = I → dist aux_sym_5578 X ≤ δ → dist hh Y ≤ k * δ + 2 →
      aux_sym_2804 X ≤ 2 * l → aux_sym_2804 Y ≤ k * (2 * l) →
      aux_sym_6129 aux_sym_5578 hh ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro aux_sym_5578 hh X Y I hI h_step_37400 h_step_37103 h_step_26643 h_step_25579
    have e1 := dist_le_lem_5 aux_sym_5578 hh Y
    have e2 := dist_le_lem_5 Y aux_sym_5578 X
    rw [aux_sym_876 Y aux_sym_5578, aux_sym_876 Y X] at e2
    have hnz : aux_sym_2804 aux_sym_5578 ≤ 2 * l + δ := by
      have : aux_sym_2804 aux_sym_5578 ≤ aux_sym_2804 X + dist aux_sym_5578 X := by
        unfold aux_sym_2804
        linarith [dist_triangle aux_sym_5578 X 0]
      linarith
    have p1 : aux_sym_2804 aux_sym_5578 * dist hh Y ≤ (2 * l + δ) * (k * δ + 2) :=
      mul_le_mul hnz h_step_37103 dist_nonneg (by linarith)
    have p2 : aux_sym_2804 Y * dist aux_sym_5578 X ≤ k * (2 * l) * δ :=
      mul_le_mul h_step_25579 h_step_37400 dist_nonneg (by positivity)
    linarith
  have aux_sym_10162 : ∀ hh Y : W.M.F, dist hh Y ≤ k * δ + 2 → aux_sym_2804 Y ≤ k * (2 * l) →
      aux_sym_2804 Y ^ 2 - aux_sym_2804 hh ^ 2 ≤ 2 * (k * δ + 2) * (k * (2 * l)) := by
    intro hh Y h_step_37103 h_step_25579
    have ha := aux_sym_6881 Y
    have hb := aux_sym_6881 hh
    have ht : aux_sym_2804 Y - aux_sym_2804 hh ≤ k * δ + 2 := by
      have : aux_sym_2804 Y ≤ aux_sym_2804 hh + dist Y hh := by
        unfold aux_sym_2804
        linarith [dist_triangle Y hh 0]
      rw [dist_comm] at this
      linarith
    have aux_sym_1323 := mul_le_mul_of_nonneg_left ht ha
    have aux_sym_1492 := mul_le_mul_of_nonneg_left h_step_25579 (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2))
    nlinarith [sq_nonneg (aux_sym_2804 Y - aux_sym_2804 hh)]
  have h_step_22192 : ∀ v : Fin k, -((v : ℕ) : ℤ) ∈
      insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
    fun v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have h_step_18220 : ∑ v : Fin k, aux_sym_6129 (z v) (h (-((v : ℕ) : ℤ))) ≤
      ∑ _v : Fin k, (k * ∫ μ, ((f μ : ℝ) * nnreal_aux_2 k f μ) ∂measureEnnrealDef p +
        ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ)) :=
    Finset.sum_le_sum fun v _ =>
      gen _ _ _ _ _ (h_step_29262 v) (aux_sym_6080 v) (h_step_18966 _ (h_step_22192 v)) (h_step_42654 v) (h_step_33814 _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_step_18220
  have h_step_22423 := aux_sym_10162 (h Q) _ (h_step_18966 Q (Finset.mem_insert_self _ _)) (h_step_33814 Q)
  rw [h_step_55190] at h_step_22423
  have h_step_8739 := integral_of_nnreal_lem k hf
  have hnum : (k : ℝ) * ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) + 2 * (k * δ + 2) * (k * (2 * l)) ≤
      20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
    have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by nlinarith
    have aux_sym_1323 : (k : ℝ) * (2 * l + δ) * (k * δ + 2) ≤ k * (2 * l + δ) * (k * (δ + 2)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have aux_sym_1492 : (k * δ + 2) * (2 * (k * (2 * l))) ≤ (k * (δ + 2)) * (2 * (k * (2 * l))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have aux_sym_4257 : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
      nlinarith
    have aux_sym_9620 := mul_le_mul_of_nonneg_left aux_sym_4257 (sq_nonneg (k : ℝ))
    nlinarith
  linarith

end aux_sym_9833
