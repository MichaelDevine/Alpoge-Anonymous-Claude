module
public import Proofs.Measure.MeasureGaloisNumberField364
public import Proofs.Measure.MeasureGaloisNumberFieldLe330
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero54
public import Proofs.Measure.MeasureGaloisNumberFieldLe356
public import Proofs.Measure.MeasureGaloisNumberField379
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasurableMeasureGaloisLe9
public import Proofs.Measure.MeasureIntegralEventually2
public import Proofs.Measure.MeasurableMeasureIntegralEq38
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasurableMeasureLogLe5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private lemma sum_le_of_finset_card_lem_3 {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : AuxNs26) (aux_sym_8606 : Θ → Nat.Primes → Prop)
    (aux_sym_4684 : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ => ¬ aux_sym_8606 θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if aux_sym_8606 θ P then aux_sym_4684 θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if aux_sym_8606 θ P then aux_sym_4684 θ P else K) ≤ (1 + K) * o := by
  have h_step_7190 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hc : ∀ P ∈ ω.S, ∑ θ, (if aux_sym_8606 θ P then aux_sym_4684 θ P else K) ≤ (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
    intro P hP
    have e1 : ∀ θ, (if aux_sym_8606 θ P then aux_sym_4684 θ P else K) =
        (if aux_sym_8606 θ P then aux_sym_4684 θ P else 0) + (if ¬ aux_sym_8606 θ P then K else 0) := by
      intro θ
      by_cases h : aux_sym_8606 θ P <;> simp [h]
    have e2 : ∑ θ, (if ¬ aux_sym_8606 θ P then K else 0) =
        ((Finset.univ.filter fun θ => ¬ aux_sym_8606 θ P).card : ℝ) * K := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun θ _ => e1 θ), Finset.sum_add_distrib, e2]
    have a1 := h1 P hP
    have a2 := h2 P hP
    rw [div_le_iff₀ h_step_7190] at a1 a2
    have a3 := mul_le_mul_of_nonneg_right a1 hK
    nlinarith
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if aux_sym_8606 θ P then aux_sym_4684 θ P else K) ≤ ∑ h_step_12181 : Θ, (1 + K) * o := by
    have aux_sym_7858 : ∑ h_step_12181 : Θ, (1 + K) * o = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [aux_sym_7858, Finset.sum_comm]
    calc ∑ P ∈ ω.S, ∑ θ, ω.w P * (if aux_sym_8606 θ P then aux_sym_4684 θ P else K)
        = ∑ P ∈ ω.S, ω.w P * ∑ θ, (if aux_sym_8606 θ P then aux_sym_4684 θ P else K) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o)) :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hc P hP) (ω.nonneg P)
      _ = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by rw [← Finset.sum_mul, ω.aux_sym_7409, one_mul]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩

set_option maxHeartbeats 800000 in
theorem AuxNs1686.log_of_measurable_nnreal_lem (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {V : Fin 2 → aux_sym_1797 → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (aux_sym_5024 : w.finsetDef_399 ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (h_step_27350 : t₀ ≤ lam)
    (aux_sym_6910 : lam ≤ G)
    (hσ : 1 ≤ σ) (h_step_23319 : σ ≤ S) (h_step_38948 : Real.log Hn ≤ S) (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : AuxNs5949 i₀ om) (h_step_43260 : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (aux_sym_3898 : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : w.AuxNs5212 ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (aux_sym_7719 : e' ≤ 3 / 2)
    (h : w.AuxNs3528 ω S n (fun _ => ![om, om]) V B e') :
    w.AuxNs3528 ω S n (fun _ => ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om]) V
      (B + S ^ 30 + 4 * w.aux_sym_9065 * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn))
      (e' + 2 / S) := by
  classical
  have hq := hreg.1
  obtain ⟨h_step_4953, h_step_50900, h_step_46111, h_step_29810⟩ := hq
  have hω : w.AuxStruct101 ω := hreg.2.1
  have h_step_13127 : w.aux_sym_9065 ≤ S := hreg.aux_sym_5715
  have hc0 : 0 ≤ w.aux_sym_9065 := le_trans (Nat.cast_nonneg _) w.card_le_lem_138
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have aux_sym_4939 : 1 ≤ G := by
    have : (1 : ℝ) ≤ S ^ 50 := one_le_pow₀ hS1
    linarith
  have h_step_41509 : 0 < G := by linarith
  obtain ⟨y, f, hy, aux_sym_706, h_step_36914, hf⟩ := h
  set ρ₀ : ℝ := 40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 with h_step_21960
  have h_step_47575 : 0 ≤ Real.log (σ * G ^ 2) := Real.log_nonneg (by nlinarith)
  have h_step_5499 : 4 ≤ ρ₀ := by nlinarith
  have h_step_27055 : ρ₀ ≤ 200 * S ^ 2 := aux_sym_9833.MeasurableMeasureNs89.aux_le_lem_4449 h_step_4953 aux_sym_4939 h_step_46111 hσ h_step_23319
  have ht' : w.AuxNs5212 ω S n (fun _ => ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om]) V :=
    MeasurableMeasureNs122.of_measurable_nnreal_lem_33 w h_step_23577 hγ he₀ hi₀ hom h_step_43260 ht
  obtain ⟨Θ, _, _, D, hD⟩ := aux_sym_5024 om hom (fun i μ => by linarith [h_step_43260 i μ]) aux_sym_3898 hlip
  have h_step_9502 : ∀ P ∈ ω.S, ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V ∧
      (∑ θ, if (D θ).aux_sym_8606 P then
          dist ((D θ).aux_sym_8408 P (w.A.res P) (w.aux_sym_345.aux_decl_413 P n ![om, om] E))
            (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] E)
        else 0) / Fintype.card Θ ≤ o := fun P hP => (hD P hP).2
  choose! aux_sym_6966 h_step_11403 using h_step_9502
  set K : ℝ := S ^ 3 + ρ₀ + 5 + S ^ 2 with h_step_23840
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨θ, hθ⟩ := sum_le_of_finset_card_lem_3 ω (fun θ P => (D θ).aux_sym_8606 P)
    (fun θ P => dist ((D θ).aux_sym_8408 P (w.A.res P) (w.aux_sym_345.aux_decl_413 P n ![om, om] (aux_sym_6966 P)))
      (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] (aux_sym_6966 P))) hK0 (fun P hP => (hD P hP).1)
    (fun P hP => (h_step_11403 P hP).2)
  set h_step_55857 := D θ with h_step_25945
  have h_step_53925 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    linarith
  have h_step_21500 : 0 < t₀ := by linarith
  have h_step_41741 : 0 < lam := by linarith
  have aux_sym_7550 : (h_step_55857.k : ℝ) * t₀ = lam := h_step_55857.fld_2061
  have aux_sym_6142 : 0 < (h_step_55857.k : ℝ) := by
    by_contra hc
    have : (h_step_55857.k : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, zero_mul] at aux_sym_7550
    linarith
  have aux_sym_6640 : 1 ≤ h_step_55857.k := by exact_mod_cast aux_sym_6142
  have h_step_515 : (h_step_55857.k : ℝ) ≤ G := by
    have : (h_step_55857.k : ℝ) ≤ lam := by
      calc (h_step_55857.k : ℝ) = h_step_55857.k * 1 := by ring
        _ ≤ h_step_55857.k * t₀ := by gcongr
        _ = lam := aux_sym_7550
    linarith
  have h_step_12313 : 1 ≤ Hn := by
    have aux_sym_3145 := h_step_55857.read ⟨0, aux_sym_6640⟩
    have hle := h_step_55857.aux_sym_7599 ⟨0, aux_sym_6640⟩ 0 1
    by_contra hc
    have h_step_8519 : Hn = 0 := by omega
    have h_step_42189 : (Hn : ℝ) = 0 := by exact_mod_cast h_step_8519
    have hz : NumberField.house ((h_step_55857.aux_sym_9587 ⟨0, aux_sym_6640⟩ 0 1 : 𝓞 L) : L) = 0 :=
      le_antisymm (by linarith) (NumberField.house_nonneg _)
    have hz' : ((h_step_55857.aux_sym_9587 ⟨0, aux_sym_6640⟩ 0 1 : 𝓞 L) : L) = 0 := by
      unfold NumberField.house at hz
      rw [norm_eq_zero] at hz
      exact (map_eq_zero_iff _ (NumberField.canonicalEmbedding_injective L)).mp hz
    exact aux_sym_3145 (by exact_mod_cast hz')
  obtain ⟨y', hy', h_step_32968⟩ := w.dist_log_le_lem_8 hreg h_step_515 hσ h_step_23319 h_step_55857.aux_sym_8746 h_step_55857.fld_1515 h_step_55857.plus
    h_step_55857.aux_sym_9458 hy le_rfl hB
  set B' : ℝ := B + 2 * w.aux_sym_9065 * (σ + 1) + 40 * w.aux_sym_9065 * (S ^ 3 + ρ₀ + 1) * Real.log G with h_step_9051
  have h_step_51423 : ((t₀.toNNReal : ℝ≥0) : ℝ) = t₀ := Real.coe_toNNReal _ h_step_21500.le
  have h_step_18678 : t₀.toNNReal ≠ 0 := by
    intro h0
    rw [h0] at h_step_51423
    simp at h_step_51423
    linarith
  set ℓ : Fin h_step_55857.k → w.W.M.F := fun v => t₀.toNNReal • y' v with h_step_46911
  have hℓ : ∀ v, w.IsRat (ℓ v) (t₀ * (S ^ 3 + ρ₀)) (t₀ * B') := by
    intro v
    have := IsRat.aux_sym_7795 (hy' v).1 t₀.toNNReal
    rw [h_step_51423] at this
    exact this
  have h_step_37640 : ∀ v a, y.step (a / t₀ + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) ≤ (ℓ v).step a ∧
      (ℓ v).step a ≤ y.step (a / t₀ - (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) := by
    intro v a
    have := (hy' v).2.aux_sym_10291 h_step_18678 a
    rw [h_step_51423] at this
    exact this
  obtain ⟨aux_sym_7114, h_step_2080, hδ1, h_step_52386, h_step_28315, -⟩ := aux_sym_9833.MeasurableMeasureNs89.aux_le_lem_2327 h_step_4953 h_step_50900 h_step_46111 hσ h_step_23319 h_step_38948 aux_sym_6142.le h_step_515
    h_step_53925 aux_sym_7550 aux_sym_6910 h_step_5499 h_step_27055 hB₀ hB
  have h_step_50351 : lam * B' ≤ G ^ 3 :=
    MeasurableMeasureNs122.log_le_lem_226 h_step_4953 h_step_50900 h_step_46111 hσ h_step_23319 hc0 h_step_13127 h_step_41741.le aux_sym_6910 h_step_5499 h_step_27055 hB₀ hB
  have h_step_36804 : (1 : ℝ) ≤ 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 := by linarith
  have h_step_23733 : ∑ _v : Fin h_step_55857.k, t₀ * B' ≤ G ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, aux_sym_7550]
    exact h_step_50351
  have hΛ : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans h_step_29810
  have h_step_29035 : w.aux_sym_9065 ≤ G ^ 3 := by
    have : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) h_step_50900
    have : G ≤ G ^ 3 := le_self_pow₀ aux_sym_4939 (by norm_num)
    linarith
  obtain ⟨w₁, hw₁, h_step_48758⟩ := dist_log_eq_zero_of_matrix_lem_2 w ω aux_sym_7114 hω h_step_29035 h_step_2080 hδ1 aux_sym_6640 h_step_55857.aux_sym_9587 h_step_55857.det_eq
    (fun v v' hvv' => sub_ne_zero.mpr (h_step_55857.aux_sym_6434 hvv')) h_step_12313 h_step_55857.aux_sym_7599 h_step_52386 h_step_55857.read hy.fin hy.range h_step_53925
    h_step_36804 hℓ h_step_37640 h_step_28315 h_step_23733 hΛ
  have h_step_45268 : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, Real.coe_toNNReal _ h_step_41741.le]
  have h_step_20039 : 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 + 1 = ρ₀ := by rw [h_step_21960]; ring
  have hk' : (h_step_55857.k : ℝ) = lam / t₀ := by rw [eq_div_iff h_step_21500.ne']; exact aux_sym_7550
  set w₂ : w.W.M.F := lam.toNNReal⁻¹ • w₁ with h_step_35024
  have hw₂ : w.IsRat w₂ (S ^ 3 + ρ₀ + 5)
      (B + S ^ 30 + 4 * w.aux_sym_9065 * lam * ρ₀ ^ 2 * Real.log (2 * Hn)) := by
    have h2 := IsRat.aux_sym_7795 hw₁ lam.toNNReal⁻¹
    rw [h_step_45268, h_step_20039] at h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine ⟨h2.fin, h2.mean, aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_1710 h2.range ?_, h2.ht.trans ?_⟩
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * (S ^ 3 + ρ₀) + 3) + 2 * (lam / t₀)) = S ^ 3 + ρ₀ + 5 / t₀ := by
        field_simp; ring
      rw [heq]
      have : 5 / t₀ ≤ 5 := div_le_self (by norm_num) h_step_53925
      linarith
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * B') + 4 * w.aux_sym_9065 * (lam / t₀ * t₀ * ρ₀) ^ 2 * Real.log (2 * Hn) +
          w.aux_sym_9065 * (lam / t₀ * t₀) * (S ^ 3 + 8 * ρ₀) * Real.log (48 * (lam / t₀ * t₀) * ρ₀)) =
          B' + 4 * w.aux_sym_9065 * lam * ρ₀ ^ 2 * Real.log (2 * Hn) +
            w.aux_sym_9065 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
        have : lam / t₀ * t₀ = lam := by field_simp
        rw [this]; field_simp
      rw [heq]
      have := MeasurableMeasureNs122.log_le_lem_618 h_step_4953 hc0 h_step_13127 aux_sym_4939 h_step_46111 hσ h_step_23319 (by linarith) aux_sym_6910 h_step_5499 h_step_27055
      rw [h_step_9051]
      linarith
  have h_step_31128 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
  have aux_sym_4384 : ∀ P ∈ ω.S, w.AuxNs1163 P n (4 * aux_sym_358 S) (aux_sym_6966 P) V := fun P hP =>
    ⟨(h_step_11403 P hP).1.1, fun α => ((h_step_11403 P hP).1.2 α).trans (by linarith)⟩
  set c : Nat.Primes → ℝ := fun P => if h_step_55857.aux_sym_8606 P then
      dist (h_step_55857.aux_sym_8408 P (w.A.res P) (w.aux_sym_345.aux_decl_413 P n ![om, om] (aux_sym_6966 P)))
        (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] (aux_sym_6966 P))
    else K with h_step_47321
  have hc0 : ∀ P, 0 ≤ c P := by
    intro P; simp only [h_step_47321]; split_ifs
    · exact dist_nonneg
    · exact hK0
  obtain ⟨h_step_45004, h_step_29987, h_step_41736, h_step_46763⟩ := aux_sym_9833.MeasurableMeasureNs89.aux_le_lem_7803 (k := (h_step_55857.k : ℝ)) h_step_4953 h_step_50900 ho ht₀ h_step_27350 aux_sym_6142.le
    h_step_515 h_step_5499 h_step_27055
  have h_step_42243 : aux_sym_4249.aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
  have h_step_35071 : ∀ P ∈ ω.S, aux_sym_2804 (w.aux_sym_27 P w₂) ≤ S ^ 3 + ρ₀ + 5 := fun P hP => by
    rw [(w.aux_eq_lem_16468 (hω hP) w₂).2]
    exact AuxNs6519.aux_le_lem_1753 h_step_42243 (by positivity) hw₂.range
  have h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P =>
      dist (w.aux_sym_27 P w₂) (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] (aux_sym_6966 P)) ≤
        (f P + c P) + S⁻¹ ^ 2 := by
    refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω h_step_32968 h_step_48758) h_step_29987 ?_
    rintro P hP ⟨h1, h2⟩
    have hSp : P ∈ w.aux_sym_5458 := hω hP
    by_cases h_step_52168 : h_step_55857.aux_sym_8606 P
    · set nd := h_step_55857.aux_sym_118 P with h_step_22977
      have hinj : Function.Injective nd := h_step_52168.1
      have h_step_27781 : ∀ a, w.auxDef_1775 P a = w.ι P hSp a := fun a => by simp [AuxNs1686.auxDef_1775, hSp]
      have aux_sym_10077 : ∀ v, matrixRingHomDef_4 (w.ι P hSp) (h_step_55857.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
        intro v
        simp only [h_step_22977, AuxNs966.aux_sym_118, h_step_27781]
        split_ifs with h_step_44196
        · simp [matrixRingHomDef_4, aux_sym_10033.aux_sym_283, h_step_44196]
        · simp [matrixRingHomDef_4, aux_sym_10033.aux_sym_283]
          field_simp
          ring
      have hs : ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) ∉ Set.range nd := by
        rintro ⟨v, aux_sym_6589⟩
        exact h_step_52168.2 v aux_sym_6589
      have aux_sym_2202 : (aux_sym_10033.aux_sym_283 ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))).1 = 0 := by simp [aux_sym_10033.aux_sym_283]
      have aux_sym_6080 : ∀ (aux_sym_10258 : Fin h_step_55857.k → (w.A.res P).M.F) v,
          (fun x => if h : ∃ v, nd v = x then aux_sym_10258 h.choose else 0) (nd v) = aux_sym_10258 v := by
        intro aux_sym_10258 v
        have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
        simp only [dif_pos hex]
        exact congrArg aux_sym_10258 (hinj hex.choose_spec)
      set mm := w.aux_sym_345.aux_decl_413 P n ![om, om] (aux_sym_6966 P) with h_step_15100
      set L₁ : Fin h_step_55857.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((w.aux_sym_27 P y ⊞₂ (w.A.res P).F (h_step_55857.aux_sym_8746 v)) ⊞₂ (w.A.res P).F (h_step_55857.fld_1515 v)) with h_step_52960
      set L₂ : Fin h_step_55857.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((mm ⊞₂ (w.A.res P).F (h_step_55857.aux_sym_8746 v)) ⊞₂ (w.A.res P).F (h_step_55857.fld_1515 v)) with h_step_49346
      set z₁ : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₁ h.choose else 0 with h_step_44187
      set z₂ : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₂ h.choose else 0 with h_step_24860
      have h_step_18404 : ∀ v, z₁ (nd v) = L₁ v := aux_sym_6080 L₁
      have h_step_28157 : ∀ v, z₂ (nd v) = L₂ v := aux_sym_6080 L₂
      have h_step_14348 : h_step_55857.aux_sym_8408 P (w.A.res P) mm =
          lam.toNNReal⁻¹ • aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := rfl
      have h_step_23817 := h2 hSp nd hinj aux_sym_10077 _ hs aux_sym_2202 z₁
      have hA : ∑ v, dist (w.aux_sym_27 P (ℓ v)) (z₁ (nd v)) ≤ ∑ _v : Fin h_step_55857.k, t₀ * (4 * G⁻¹ ^ 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [h_step_18404 v]
        simp only [h_step_46911, h_step_52960, AuxNs1686.aux_sym_925, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_51423]
        exact mul_le_mul_of_nonneg_left (h1 v) h_step_21500.le
      have hB0 : ∑ v, (z₁ (nd v)).aux_sym_181 = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [h_step_18404 v]
        simp only [h_step_52960, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_lem_2289, (w.aux_eq_lem_16468 hSp y).1, hy.mean,
          (AuxStruct53.aux_eq_zero_lem_665 (w.A.res P) (h_step_55857.plus v).1).1, (AuxStruct53.aux_eq_zero_lem_665 (w.A.res P) (h_step_55857.plus v).2).1]
        simp
      have hC : dist (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z₁ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
          (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤
          ∑ _v : Fin h_step_55857.k, t₀ * f P := by
        refine (dist_sum_le_lem_6 _ _ z₁ z₂ _).trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [h_step_18404 v, h_step_28157 v]
        simp only [h_step_52960, h_step_49346]
        refine (aux_sym_10020.dist_eq_of_nnreal_lem t₀.toNNReal _ _).le.trans ?_
        rw [h_step_51423]
        refine mul_le_mul_of_nonneg_left ?_ h_step_21500.le
        refine (dist_lem_19 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (dist_lem_19 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        exact hf P hP (aux_sym_6966 P) (h_step_11403 P hP).1
      have h_step_39682 : ∑ _v : Fin h_step_55857.k, t₀ * (4 * G⁻¹ ^ 2) = lam * (4 * G⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, aux_sym_7550]
      have h_step_10244 : ∑ _v : Fin h_step_55857.k, t₀ * f P = lam * f P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, aux_sym_7550]
      rw [hB0, abs_zero] at h_step_23817
      have aux_sym_1538 : dist (w.aux_sym_27 P w₁)
          (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤
          lam * (4 * G⁻¹ ^ 2) + 2 * h_step_55857.k + S⁻¹ ^ 10 + lam * f P := by
        have := dist_triangle (w.aux_sym_27 P w₁)
          (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z₁ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
          (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
        linarith
      have aux_sym_5488 : dist (w.aux_sym_27 P w₂) (h_step_55857.aux_sym_8408 P (w.A.res P) mm) =
          lam⁻¹ * dist (w.aux_sym_27 P w₁)
            (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) := by
        rw [h_step_35024, AuxNs1686.aux_sym_925, h_step_14348, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_45268]
      have h_step_56180 : lam⁻¹ * (lam * (4 * G⁻¹ ^ 2) + 2 * h_step_55857.k + S⁻¹ ^ 10 + lam * f P) =
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hk']
        field_simp
      have h_step_44035 : dist (w.aux_sym_27 P w₂) (h_step_55857.aux_sym_8408 P (w.A.res P) mm) ≤
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [aux_sym_5488, ← h_step_56180]
        exact mul_le_mul_of_nonneg_left aux_sym_1538 (inv_nonneg.mpr h_step_41741.le)
      have h_step_48520 : c P = dist (h_step_55857.aux_sym_8408 P (w.A.res P) mm)
          (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] (aux_sym_6966 P)) := by
        simp only [h_step_47321]
        exact if_pos h_step_52168
      have := dist_triangle (w.aux_sym_27 P w₂) (h_step_55857.aux_sym_8408 P (w.A.res P) mm)
        (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] (aux_sym_6966 P))
      rw [h_step_48520]
      linarith
    · have hm := w.le_of_zmod_nnreal_lem_38 ht' hP (h_step_11403 P hP).1.1
      have hd : dist (w.aux_sym_27 P w₂) (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] (aux_sym_6966 P)) ≤
          aux_sym_2804 (w.aux_sym_27 P w₂) + aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] (aux_sym_6966 P)) := by
        unfold aux_sym_2804
        exact (dist_triangle _ 0 _).trans (le_of_eq (by congr 1; exact dist_comm _ _))
      have h_step_48520 : c P = K := by simp only [h_step_47321, h_step_52168, if_false]
      have := h_step_35071 P hP
      have := aux_sym_706 P
      have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
      rw [h_step_48520, h_step_23840]
      linarith
  have aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    have hsplit : ∑ P ∈ ω.S, ω.w P * (f P + c P) =
        ∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * c P := by
      rw [← Finset.sum_add_distrib]; congr 1; ext P; ring
    rw [hsplit]
    have : ∑ P ∈ ω.S, ω.w P * c P ≤ (1 + K) * o := hθ
    have h_step_7753 : (1 + K) * o ≤ 1 / S := by rw [h_step_23840]; exact h_step_45004
    linarith
  have h_step_19886 : e' + 1 / S ≤ S + 1 := by
    have : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
    linarith
  have hfin := w.of_zmod_dist_lem_12 hreg ht' hw₂ h_step_46763 aux_sym_6966 aux_sym_4384 (fun P => add_nonneg (aux_sym_706 P) (hc0 P)) h_step_19886 aux_sym_1561 h_step_18966
  convert hfin using 1
  ring

end aux_sym_9833.Field.AuxNs305
