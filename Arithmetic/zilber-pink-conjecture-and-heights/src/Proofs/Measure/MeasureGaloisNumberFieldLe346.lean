module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureGaloisNumberFieldEq120
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero63
public import Proofs.Measure.MeasureGaloisNumberField268
public import Proofs.Measure.MeasureGaloisNumberFieldLe351
public import Proofs.Measure.MeasureGaloisNumberField300
public import Proofs.Measure.MeasureGaloisNumberFieldLe322
public import Proofs.Metric.DistNnrealLe7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_10493 {Y κ' υ d A aux_sym_4373 aux_sym_3254 h_step_41578 e h_step_37520 aux_sym_5427 aux_sym_2464 : ℝ} (aux_sym_6653 : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * h_step_41578 + 2 * (50 * e) * (aux_sym_4373 + aux_sym_3254)) (hcap : Y ≤ κ' - υ + 0 + d * A + h_step_37520 * aux_sym_4373)
    (he0 : 0 ≤ e) (h_step_36880 : aux_sym_4373 + aux_sym_3254 ≤ 3 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2) (hP : aux_sym_4373 ≤ 2 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2)
    (hA : A ≤ aux_sym_5427) (h_step_37854 : 0 ≤ A) (he : 100 * e * (3 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2) ≤ aux_sym_2464)
    (h_step_10650 : h_step_37520 * (2 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2) ≤ aux_sym_2464) (h_step_43263 : 0 ≤ h_step_37520) :
    Y ≤ κ' - υ + aux_sym_5427 * √(2 * h_step_41578 + aux_sym_2464) + aux_sym_2464 := by
  have h1 : 2 * (50 * e) * (aux_sym_4373 + aux_sym_3254) ≤ 100 * e * (3 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2) := by
    have := mul_le_mul_of_nonneg_left h_step_36880 (by positivity : (0 : ℝ) ≤ 100 * e)
    linarith
  have hds : d ≤ √(2 * h_step_41578 + aux_sym_2464) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d * A ≤ aux_sym_5427 * √(2 * h_step_41578 + aux_sym_2464) := by
    calc d * A ≤ √(2 * h_step_41578 + aux_sym_2464) * aux_sym_5427 := mul_le_mul hds hA h_step_37854 (Real.sqrt_nonneg _)
      _ = aux_sym_5427 * √(2 * h_step_41578 + aux_sym_2464) := mul_comm _ _
  have h3 : h_step_37520 * aux_sym_4373 ≤ aux_sym_2464 := le_trans (mul_le_mul_of_nonneg_left hP h_step_43263) h_step_10650
  linarith

theorem aux_sym_229 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172), aux_sym_3172 ≤ (sc.T ^ 5)⁻¹ →
      K.algHomNnrealDef_10 aux_sym_4014 a → (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 →
    ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun o γ => X γ o) → aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.aux_sym_7570 fun α => aux_sym_4014 (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AuxNs2909 (fun o => ((fun γ => X γ o), (fun α => W α o))) → aux_sym_1974 p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * aux_sym_4014 (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hpos fun α => X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ h_step_41578 υ : ℝ, 0 ≤ h_step_41578 →
      aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) u ≤ aux_sym_6129 u (w.auxDef_6224 p (Λ.aux_sym_283 (auxDef_5517 w X pos W))) + h_step_41578 →
      υ ≤ aux_sym_6129 u (nnrealDef_53 w p X pos t) →
      aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (nnrealDef_53 w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          aux_sym_5427 * √(2 * h_step_41578 + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c₁, h₁⟩ := AuxNs1830.alg_hom_dist_eq_zero_lem_3 hH
  obtain ⟨c₂, h₂⟩ := AuxNs1830.alg_hom_dist_eq_zero_lem hH
  obtain ⟨c₃, h₃⟩ := AuxNs1830.alg_hom_nnreal_le_lem_5 (L := L)
  refine ⟨max 1000 (max c₁ (max c₂ c₃)), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ h_step_33009 h_step_6258 hν X hX hΦ pos hinj hpos ω _ W h_step_16836 h_step_43731
    h_step_41287 u hu t ht h_step_41578 υ h_step_48948 h_step_241 h_step_11329
  have hG : AuxNs1830.AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W := ⟨h_step_33009, h_step_6258, hν, hX, hΦ, hinj, h_step_16836, h_step_43731, h_step_41287⟩
  obtain ⟨k, aux_sym_6369, aux_sym_7144, hk, h_step_4176, hBX, h_step_41714, h_step_3508, h_step_34770⟩ := AuxNs1830.aux_lem_21050 hG
  obtain ⟨aux_sym_8175, h_step_28484, hdy, h_step_1474, h_step_44705, h_step_32025⟩ :=
    h₁ c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 hk h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770
  obtain ⟨huF, h_step_23177, hdu, huX, h_step_38457, h_step_51652⟩ :=
    h₂ c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 hk h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770 hpos u hu
  obtain ⟨hFn, han, he, h_step_26612⟩ :=
    h₃ c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG aux_sym_7144 h_step_41714 t ht
  obtain ⟨aux_sym_3576, aux_sym_9400, C, aux_sym_10051, hC, hκ, h_step_33275, h_step_9076, h_step_44035, hFa⟩ := AuxNs1830.ring_hom_dist_le_of_alg_hom_lem hG hk h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770 t ht
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F => k • z) := isometry_smul _ k
  have aux_sym_903 : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' => by
    simp only [AuxStruct53.aux_eq_lem_22]; exact AuxStruct53.aux_eq_lem_10995 _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [AuxStruct53.aux_eq_lem_22]; exact AuxStruct53.aux_sym_4690 _ k
  have h_step_55817 := AuxNs1830.aux_lem_4859 (w.A.res p.1.P) aux_sym_7144
  have h_step_40781 := AuxNs1830.aux_lem_4859 (w.A.res p.1.P) aux_sym_6369
  have h_step_41594 : aux_sym_6440.AuxNs5301 (aux_sym_7144.top (w.A.res p.1.P)) (aux_sym_7144.aux_sym_191 (w.A.res p.1.P)) 0 := by
    rw [h_step_55817.aux_sym_6701]; simp
  have h_step_11373 : aux_sym_6440.aux_sym_9799 (0 : (w.A.res p.1.P).M.F) 0 := by unfold aux_sym_6440.aux_sym_9799; simp
  have h_step_31066 : aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) u ≤ aux_sym_6129 u (k • w.auxDef_6224 p (Λ.aux_sym_283 X)) + h_step_41578 := by rw [h_step_1474]; exact h_step_241
  have hdist := AuxNs6869.dist_le_lem_248 (fun z => k • z) hg aux_sym_903 h0 h_step_55817 aux_sym_8175 huF aux_sym_3576 h_step_28484 h_step_23177 hdy hdu h_step_31066
  have h_step_22711 := AuxNs1830.aux_lem_13110 _ aux_sym_6369 (AuxNs1830.aux_lem_13110 _ aux_sym_6369 h_step_44705 huX) h_step_9076
  have hC' : aux_sym_9400 ⊞₂ C = 0 ⊞₂ aux_sym_7144.top (w.A.res p.1.P) := by rw [aux_sym_3680]; exact hC
  have hcap := AuxNs6869.dist_le_lem_45 (fun z => k • z) hg aux_sym_903 h0 (H := 0) (υ := υ) h_step_55817 aux_sym_8175 huF aux_sym_3576 h_step_40781 h_step_22711 h_step_33275
    h_step_44035 hC' h_step_41594 h_step_11373 hFa (h_step_32025 C aux_sym_10051) (h_step_38457 C aux_sym_10051) (by simp) (by simp) h_step_28484.le h_step_23177.le hκ (by simp) h_step_11329
  have h_step_30095 : (0 : ℝ) ≤ aux_sym_5427 := by linarith [K.fld_1559]
  have h_step_40754 : aux_sym_2804 (w.auxDef_6224 p (Λ.aux_sym_283 X)) ≤ aux_sym_5427 ^ 3 := by
    rw [(w.aux_eq_lem_3563 p (Λ.aux_sym_283 X)).2]
    have h_step_51736 : 0 ≤ aux_sym_2804 (Λ.aux_sym_283 X) := by simp [aux_sym_2804]
    exact (pow_le_pow_iff_left₀ h_step_51736 (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have nb : ∀ x y : (w.A.res p.1.P).M.F, aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := fun x y => by
    have h := dist_triangle (x ⊞₂ y) x 0
    rw [dist_comm (x ⊞₂ y) x, dist_eq_lem_127] at h
    have e1 : aux_sym_2804 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
    have e2 : aux_sym_2804 x = dist x 0 := rfl
    linarith
  have hP1 := nb (w.auxDef_6224 p (Λ.aux_sym_283 X) ⊞₂ u) (aux_sym_7144.top (w.A.res p.1.P))
  have hP2 := nb (w.auxDef_6224 p (Λ.aux_sym_283 X)) u
  have he0 : 0 ≤ sc.e := by linarith [dist_nonneg.trans hdy]
  have h_step_43263 : 0 ≤ (Fintype.card κ : ℝ) * (2 * aux_sym_2300 (sc.τ / 4) sc.T) := by unfold aux_sym_2300; positivity
  have h_step_40954 : 0 ≤ aux_sym_2804 u := by simp [aux_sym_2804]
  exact aux_le_lem_10493 dist_nonneg hdist hcap he0 (by nlinarith) (by nlinarith) han (by simp [aux_sym_2804]) he h_step_26612 h_step_43263

end aux_sym_9833.Field.AuxNs305.AuxNs6869
