module
public import Proofs.Measure.MeasureGaloisNumberField329
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberField314
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero49
public import Proofs.Measure.MeasureGaloisNumberFieldEq158
public import Proofs.Measure.MeasureGaloisNumberFieldLe349
public import Proofs.Measure.MeasureGaloisNumberField254
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Measure.MeasureFilterDistEqZero4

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

open Classical in
theorem alg_hom_finset_le_lem_6 (hH : expNnrealDef_4 L) : ∃ h_step_9426 : ℕ, 10 ≤ h_step_9426 ∧ ∀ c₂ : ℕ, h_step_9426 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
      σ = 1 →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ p (hp : p ∈ Ps),
      algHomNnrealDef_11 w J X V U.lv.aux_sym_4990 s p ≤ expLogCardDef sc g iA Θ s p := by
  obtain ⟨h_step_9426, h_step_42554, hG⟩ := AuxNs3867.alg_hom_finset_le_lem_3 hH
  refine ⟨h_step_9426, h_step_42554, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨h_step_24267, hG'⟩ := hG c₂ hc₂ cF hcF
  clear hG
  obtain ⟨h_step_53454, hN⟩ := AuxNs3867.alg_hom_finset_le_lem_16 (L := L) c₂ cF
  refine ⟨max (max h_step_24267 h_step_53454) 10, fun c hc => ?_⟩
  have hcg : h_step_24267 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have aux_sym_7077 : h_step_53454 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_step_25428 : 10 ≤ c := le_trans (le_max_right _ _) hc
  intro w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hC hσ U p hp
  letI := U.lv.h_step_30265
  have h_step_50869 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_14260 : aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ≤ sc.T ^ 3 := by
    have h2 := hN c aux_sym_7077 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hC hσ U
    have h0 : 0 ≤ aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) := aux_sym_6881 _
    by_contra hcon
    push_neg at hcon
    have : (sc.T ^ 3) ^ 2 < aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ^ 2 := by
      have h3 : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  clear hN
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_54648 : sc.T ^ c ≤ g.β := hC.aux_sym_7415.1.2.2.2.1
  have hβ : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 h_step_25428) h_step_54648
  have h_step_45916 : (0 : ℝ) < g.β := lt_of_lt_of_le (by positivity) hβ
  have aux_sym_10464 : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  have h_step_5023 := (aux_iff_lem_1763 (E := fun α o => (X α o, V α o))).1 hC.aux_sym_4795
  have h_step_45997 : ∀ α, AuxNs2909 (X α) := fun α => AuxNs2909.aux_decl_90 (h_step_5023.1 α)
  have h_step_33693 : AuxNs2970 X := aux_sym_9833.aux_lem_30452 h_step_5023.2 (fun α (x : aux_sym_8728 w.D (q α) × Θ α) => x.1)
  have hX : AuxNs2909 fun o α => X α o := aux_iff_lem_1763.2 ⟨h_step_45997, h_step_33693⟩
  obtain ⟨s', hs'⟩ : ∃ s' : κ → ℝ≥0, s' = fun α => (s α p).toNNReal := ⟨_, rfl⟩
  have h_step_15084 : ∀ α, (s' α : ℝ) = s α p := fun α => by
    rw [hs']; exact Real.coe_toNNReal _ (hC.weights α p).1
  obtain ⟨aux_sym_3442, h_step_10875⟩ : ∃ m : ℝ≥0, m = Finset.univ.sup s' := ⟨_, rfl⟩
  have hle : ∀ α, s' α ≤ aux_sym_3442 := fun α => h_step_10875 ▸ Finset.le_sup (Finset.mem_univ α)
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ≥0, t = fun α => s' α / aux_sym_3442 := ⟨_, rfl⟩
  have hst : s' = aux_sym_3442 • t := by
    funext α
    rw [ht, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : aux_sym_3442 = 0
    · have : s' α = 0 := le_antisymm (h0 ▸ hle α) (by positivity)
      rw [this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  have aux_sym_799 : ∀ α, t α ≤ 1 := fun α => by rw [ht]; exact div_le_one_of_le₀ (hle α) (by positivity)
  have h_step_25114 : (aux_sym_3442 : ℝ) ≤ g.β * sc.T := by
    have : aux_sym_3442 ≤ (g.β * sc.T).toNNReal :=
      h_step_10875 ▸ Finset.sup_le fun α _ => by rw [hs']; exact Real.toNNReal_le_toNNReal (hC.weights α p).2
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  have h_step_13266 := AuxNs3867.of_alg_hom_finset_lem_6 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hC U p
  have aux_sym_10764 := AuxNs3867.le_of_nnreal_lem_93 w p X hX (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) s' t aux_sym_3442 hst
  have h_step_3722 := hG' c hcg w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hC hσ U p hp t aux_sym_799
  clear hG'
  have h_step_11926 : nnrealDef_53 w p U.lv.aux_sym_1614 Sum.inl t = aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (X α)) t := by
    have hE : ∀ α, auxDef_7175 p (U.lv.aux_sym_1614 (Sum.inl α)) = auxDef_7175 p (X α) := fun α => by rw [U.lv.fld_1334]; rfl
    unfold nnrealDef_53
    exact congrArg (fun F => aux_sym_4646 (w.A.res p.1.P) F t) (funext hE)
  rw [h_step_11926] at h_step_3722
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) :=
    AuxNs3867.ring_hom_card_eq_lem p fun a => by
      have := (hC.aux_sym_5528 p hp).1 a
      rwa [hσ, one_smul] at this
  rw [hcard] at h_step_3722
  have h_step_46732 : aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728 ≤ sc.T ^ 3 := le_trans (aux_sym_6440.aux_le_lem_2853 (aux_sym_3844.aux_sym_10508.trans w.W.mass) _) h_step_14260
  have aux_sym_4735 : U.sc₂.T ^ (-10 : ℤ) ≤ ((sc.T ^ 4)⁻¹) ^ 2 := by
    rw [aux_sym_10464, show ((sc.T ^ 30) ^ (-10 : ℤ)) = (sc.T ^ 300)⁻¹ by rw [zpow_neg, zpow_ofNat, ← pow_mul], inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_4308 : 0 ≤ U.sc₂.T ^ (-10 : ℤ) := by rw [aux_sym_10464]; positivity
  have hsq : √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 4)⁻¹ := by
    calc √(U.sc₂.T ^ (-10 : ℤ)) ≤ √(((sc.T ^ 4)⁻¹) ^ 2) := Real.sqrt_le_sqrt aux_sym_4735
      _ = (sc.T ^ 4)⁻¹ := Real.sqrt_sq (by positivity)
  have h_step_53876 : U.sc₂.T ^ (-10 : ℤ) ≤ (sc.T ^ 8)⁻¹ := by
    calc _ ≤ ((sc.T ^ 4)⁻¹) ^ 2 := aux_sym_4735
      _ = (sc.T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_step_38681 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (sc.T ^ 3)⁻¹ := by
    have h1 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 3)⁻¹ := by
      calc sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ sc.T * (sc.T ^ 4)⁻¹ := by gcongr
        _ = (sc.T ^ 3)⁻¹ := by field_simp
    have h2 : (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
    linarith
  have h_step_40556 : 0 ≤ sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by positivity
  have hsum : (aux_sym_3442 : ℝ) * ∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← h_step_15084 α, hst, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hs0 : (0 : ℝ) ≤ aux_sym_3442 := aux_sym_3442.2
  have hb : (w.aux_sym_195 p).b (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ((w.aux_sym_195 p).aux_sym_344 (nnrealDef_101 w p X s')) ≤
      ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) + g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * sc.T ^ 3 := by
    refine aux_sym_10764.trans ?_
    have hm : (aux_sym_3442 : ℝ) * aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (X α)) t) ≤
        (aux_sym_3442 : ℝ) * (∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) +
          (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hs0
      linarith [h_step_3722]
    have aux_sym_3668 : (aux_sym_3442 : ℝ) * (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ)) ≤ g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) :=
      mul_le_mul h_step_25114 h_step_38681 h_step_40556 (by positivity)
    rw [mul_add, hsum] at hm
    linarith
  have h_step_30306 : s' = fun α => (s α p).toNNReal := hs'
  rw [h_step_30306] at hb
  have hR : expLogCardDef sc g iA Θ s p = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
      g.β / sc.T := by
    simp only [expLogCardDef, mul_add, Finset.sum_add_distrib]
    ring
  have hη : 0 ≤ g.η := le_trans (by positivity) hC.eta
  have h_step_56032 : 0 ≤ Real.log (g.β * sc.T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ aux_sym_9572) hβ) aux_sym_9572)
  have h_step_12352 : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) := by
    refine Finset.sum_nonneg fun α _ => ?_
    have := (hC.weights α p).1
    positivity
  have h_step_41736 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * (2 * sc.T ^ 3) ≤ g.β / sc.T := by
    have e1 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) = 2 * g.β / sc.T ^ 2 := by field_simp
    have a1 : 2 * g.β / sc.T ^ 2 ≤ g.β / (2 * sc.T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ g.β * sc.T * (sc.T - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have aux_sym_10106 : (8 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    have h_step_35297 : 8 * sc.T ^ 4 ≤ sc.T ^ 10 := by
      calc 8 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
        _ = sc.T ^ 10 := by ring
    have a2 : 2 * (2 * sc.T ^ 3) ≤ g.β / (2 * sc.T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have a3 : g.β / (2 * sc.T) + g.β / (2 * sc.T) = g.β / sc.T := by field_simp; ring
    rw [e1]
    linarith
  have aux_sym_9278 : 0 ≤ sc.T ^ 3 := by positivity
  rw [hR]
  linarith [h_step_13266, hb, h_step_41736, h_step_12352]

end aux_sym_9833.Field.AuxNs305.AuxNs6869
