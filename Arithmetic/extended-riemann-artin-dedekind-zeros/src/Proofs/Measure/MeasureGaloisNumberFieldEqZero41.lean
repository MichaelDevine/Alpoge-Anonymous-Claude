module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberField156
public import Proofs.Measure.MeasureGaloisNumberFieldLe83
public import Proofs.Measure.MeasureGaloisNumberFieldMem2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1539
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem aux_sym_3679 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X → j₁ < E.aux_sym_7328 → j₂ < E.aux_sym_7328 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∀ v : 𝓞 L, E.p.1.ι (τ • v) = 0 → E.p.1.ι (τ' • v) = 1 → NumberField.house (v : L) ≤ E.sc.T ^ 62 →
      dist (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => v * E.w.algHomDef_175 1 (X y) o))))
          (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) ≤ (E.Z ^ k)⁻¹ ∧
      dist (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => v * E.w.algHomDef_175 1 (X y) o))))
          (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => (1 : 𝓞 L) * E.w.algHomDef_175 1 (X y) o)))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨aux_sym_2847, hR⟩ := number_field_ring_hom_eq_zero_lem_4 hH κ
  obtain ⟨aux_sym_6769, hC⟩ := number_field_ring_hom_eq_zero_lem (L := L)
  refine ⟨aux_sym_2847 + aux_sym_6769 + (k + 1) + 1, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749 hle hQ hS1
    hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181 v aux_sym_10642 hv1 h_step_41484
  have h_step_1921 : ∀ c' : ℕ, c' ≤ aux_sym_2847 + aux_sym_6769 + (k + 1) + 1 → E.AuxNs149 c' := fun _ h => hE.mono h
  have h_step_34391 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  obtain ⟨C, _, _, c₀, v₁, ul, aux_sym_4223, h_step_44067, h_step_35666, h_step_20556, hinj, -, hneg, -, h_step_6378⟩ :=
    hC E (h_step_1921 aux_sym_6769 (by omega)) τ τ rfl
  obtain ⟨C', _, _, h_step_49064, v₁', h_step_1359, h_step_40644, h_step_494, h_step_19634, h_step_39854, h_step_21209, -, h_step_25078, -, h_step_26092⟩ :=
    hC E (h_step_1921 aux_sym_6769 (by omega)) τ' τ' rfl
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_step_32212 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_step_34073 : ∀ (f : AuxNs2220 L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.AuxNs2627 m (E.aux_sym_205 f) (q z) :=
    fun f z hf => E.aux_lem_27419 f hf hm1 hmn h_step_38147 (h_step_12497 z)
  have h_step_38089 : E.AuxNs421 m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, -, -, -, -, -, h_step_28888, -, -, -, h_step_18569, hDF, -, -, -, h_step_21839, -⟩ :=
    hR E (h_step_1921 aux_sym_2847 (by omega)) m i F (fun z => E.aux_sym_205 (F (t z).1)) x y Q q X τ j₁ C c₀ ul {τ • v} hcard hm1 h_step_38147 hmn
      hxy hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_step_40749]) hQ h_step_14307 hqz h_step_38089
      (fun z => h_step_34073 _ z (hbF _ (hle z).1)) (by simp only [h_step_40749]; exact h_step_34073 _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_step_34073 _ y (hbF (i + 1) hi)) aux_sym_5952 (by simp) aux_sym_4223 h_step_35666 h_step_20556 hinj hneg h_step_6378
  obtain ⟨G, -, -, -, -, -, h_step_9901, -, -, -, h_step_11019, h_step_52251, -, -, -, h_step_11651, -⟩ :=
    hR E (h_step_1921 aux_sym_2847 (by omega)) m j F' (fun z => E.aux_sym_205 (F' (t z).2)) x y Q q X τ' j₂ C' h_step_49064 h_step_1359 {τ' • v} hcard hm1
      h_step_38147 hmn hxy hj₂ h_step_28428 (h_step_32212 (j + 1) hj) (by simp only [htx]) (by simp only [h_step_40749]) hQ h_step_14307 hqz h_step_38089
      (fun z => h_step_34073 _ z (h_step_32212 _ (hle z).2)) (by simp only [h_step_40749]; exact h_step_34073 _ x (h_step_32212 j (by omega)))
      (by simp only [htx]; exact h_step_34073 _ y (h_step_32212 (j + 1) hj)) aux_sym_5952 (by simp) h_step_40644 h_step_19634 h_step_39854 h_step_21209 h_step_25078 h_step_26092
  have aux_sym_5417 : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
      Real.log (1 + NumberField.house (u : L)) ≤ (AuxStruct286.depth E.sc m).T ^ 2 := by
    intro u hu
    change Real.log (1 + NumberField.house (u : L)) ≤ E.sc.T ^ 2
    have h_step_49552 : (100 : ℝ) ≤ E.sc.T := le_trans h_step_34391 (le_trans (le_self_pow₀ (by linarith) (by omega))
      (h_step_1921 (k + 1) (by omega)).2.1)
    have h0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
    have hpos : 0 < 1 + NumberField.house (u : L) := by linarith
    have h_step_34886 : (1 : ℝ) ≤ E.sc.T ^ 62 := one_le_pow₀ aux_sym_9572
    calc Real.log (1 + NumberField.house (u : L)) ≤ Real.log (E.sc.T ^ 63) := by
          apply Real.log_le_log hpos
          have : E.sc.T ^ 63 = E.sc.T * E.sc.T ^ 62 := by ring
          rw [this]; nlinarith
      _ = 63 * Real.log E.sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * E.sc.T := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < E.sc.T); linarith
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have h_step_1806 : 4 * E.sc.T ^ (-9 : ℤ) + 4 * E.sc.T ^ (-9 : ℤ) ≤ (E.Z ^ k)⁻¹ := by
    have h_step_45489 : E.Z ^ (k + 1) ≤ E.sc.T := (h_step_1921 (k + 1) (by omega)).2.1
    have h_step_256 : E.sc.T ≤ E.sc.T ^ 9 := by simpa using pow_le_pow_right₀ aux_sym_9572 (show 1 ≤ 9 by norm_num)
    have hpos : 0 < E.sc.T ^ 9 := by positivity
    have aux_sym_6646 : 0 < E.Z ^ k := pow_pos h_step_1054 k
    rw [zpow_neg, zpow_ofNat, show 4 * (E.sc.T ^ 9)⁻¹ + 4 * (E.sc.T ^ 9)⁻¹ = 8 / E.sc.T ^ 9 by ring,
      div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ aux_sym_6646]
    calc 8 * E.Z ^ k ≤ E.Z * E.Z ^ k := by nlinarith
      _ = E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.T := h_step_45489
      _ ≤ E.sc.T ^ 9 := h_step_256
  have h_step_43265 : D.aux_sym_2174 = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have h_step_2180 : G.aux_sym_2174 = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have h_step_48805 : ∀ v', D.aux_sym_7877.τ • v ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply D.cur.fld_2816 v'
    rw [← h, hDF, h_step_28888]
    exact Finset.mem_singleton_self _
  obtain ⟨V₁, hV₁, h_step_37665, hx₁⟩ := h_step_21839 v h_step_41484
  have h1 := AuxNs316.aux_sym_2505.dist_le_of_number_field_log_lem (D := D) v h_step_48805 (aux_sym_5417 v h_step_41484) c₀
    (by rw [h_step_28888, h_step_18569, aux_sym_4223, _root_.smul_zero, map_zero]; exact aux_sym_10642) V₁ hV₁ h_step_37665 _ hx₁
  obtain ⟨V₂, hV₂, h_step_37140, hx₂⟩ := h_step_21839 (ul c₀) (h_step_6378 c₀)
  have h2 := AuxNs316.aux_sym_2505.dist_le_of_number_field_log_lem (D := D) (ul c₀) (by rw [← h_step_18569]; exact D.off c₀)
    (aux_sym_5417 _ (h_step_6378 c₀)) c₀ (by rw [h_step_18569]) V₂ hV₂ h_step_37140 _ hx₂
  rw [aux_sym_4223, (show (E.w.auxDef_6287 1 (X x) fun o => (0 : 𝓞 L) * E.w.algHomDef_175 1 (X y) o) = X x by
    funext o j; simp [auxDef_3892, zmodDef_268]), Function.update_eq_self] at h2
  have h_step_21812 : ∀ v', G.aux_sym_7877.τ • v ≠ (G.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply G.cur.fld_2816 v'
    rw [← h, h_step_52251, h_step_9901]
    exact Finset.mem_singleton_self _
  obtain ⟨V₃, hV₃, h_step_50537, hx₃⟩ := h_step_11651 v h_step_41484
  have h3 := AuxNs316.aux_sym_2505.dist_le_of_number_field_log_lem (D := G) v h_step_21812 (aux_sym_5417 v h_step_41484) v₁'
    (by rw [h_step_9901, h_step_11019, h_step_494, MulSemiringAction.smul_one, map_one]; exact hv1) V₃ hV₃ h_step_50537 _ hx₃
  obtain ⟨V₄, h_step_5678, h_step_7237, h_step_11152⟩ := h_step_11651 (h_step_1359 v₁') (h_step_26092 v₁')
  have h4 := AuxNs316.aux_sym_2505.dist_le_of_number_field_log_lem (D := G) (h_step_1359 v₁') (by rw [← h_step_11019]; exact G.off v₁')
    (aux_sym_5417 _ (h_step_26092 v₁')) v₁' (by rw [h_step_11019]) V₄ h_step_5678 h_step_7237 _ h_step_11152
  rw [h_step_494] at h4
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := dist_triangle _ (D.auxDef_261.aux_sym_347 (D.aux_sym_283 c₀)) _
      _ ≤ D.aux_sym_2174 + D.aux_sym_2174 := add_le_add (by rw [dist_comm]; exact h1) h2
      _ ≤ (E.Z ^ k)⁻¹ := by rw [h_step_43265]; exact h_step_1806
  · calc _ ≤ _ := dist_triangle _ (G.auxDef_261.aux_sym_347 (G.aux_sym_283 v₁')) _
      _ ≤ G.aux_sym_2174 + G.aux_sym_2174 := add_le_add (by rw [dist_comm]; exact h3) h4
      _ ≤ (E.Z ^ k)⁻¹ := by rw [h_step_2180]; exact h_step_1806

end aux_sym_10207.AuxNs3964.AuxNs1539

end
