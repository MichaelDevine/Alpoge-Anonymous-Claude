module
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureZmodDist12
public import Proofs.Measure.MeasureNnrealLe
public import Proofs.Measure.MeasureZmodDistEq9
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureNnreal6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

theorem aux_le_lem_9725 {t h e o : ℝ} (c₁ : ℕ) (ht : 100 ≤ t) (aux_sym_8602 : 0 ≤ h) (hh : h ≤ t ^ 2)
    (he : e ≤ (t ^ (2 * c₁ + 3))⁻¹) (ho : o ≤ (t ^ (2 * c₁ + 3))⁻¹) :
    e + √(2 * o + 2 * e * √h) ≤ (t ^ c₁)⁻¹ / 2 := by
  have aux_sym_9449 : 0 < t := by linarith
  have aux_sym_799 : 1 ≤ t := by linarith
  have hx0 : 0 < (t ^ c₁)⁻¹ := by positivity
  have hx1 : (t ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_799)
  have hs0 : 0 < t⁻¹ := by positivity
  have hs1 : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ aux_sym_9449.ne'
  have hε : (t ^ (2 * c₁ + 3))⁻¹ = (t ^ c₁)⁻¹ ^ 2 * t⁻¹ ^ 3 := by
    rw [show 2 * c₁ + 3 = c₁ * 2 + 3 by ring, pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  rw [hε] at he ho
  set x := (t ^ c₁)⁻¹ with hx
  set s := t⁻¹ with hs
  have hsq : √h ≤ t := by
    calc √h ≤ √(t ^ 2) := Real.sqrt_le_sqrt hh
      _ = t := Real.sqrt_sq aux_sym_9449.le
  have h_step_45126 := Real.sqrt_nonneg h
  have hε0 : 0 ≤ x ^ 2 * s ^ 3 := by positivity
  have aux_sym_7472 : 2 * o + 2 * e * √h ≤ (2 * x * s) ^ 2 := by
    have h1 : e * √h ≤ x ^ 2 * s ^ 3 * t := by
      calc e * √h ≤ x ^ 2 * s ^ 3 * √h := mul_le_mul_of_nonneg_right he h_step_45126
        _ ≤ x ^ 2 * s ^ 3 * t := mul_le_mul_of_nonneg_left hsq hε0
    have h2 : x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 := by
      calc x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 * (s * t) := by ring
        _ = x ^ 2 * s ^ 2 := by rw [hst, mul_one]
    have h3 : x ^ 2 * s ^ 3 ≤ x ^ 2 * s ^ 2 := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
    nlinarith
  have aux_sym_5102 : √(2 * o + 2 * e * √h) ≤ 2 * x * s := by
    calc √(2 * o + 2 * e * √h) ≤ √((2 * x * s) ^ 2) := Real.sqrt_le_sqrt aux_sym_7472
      _ = 2 * x * s := Real.sqrt_sq (by positivity)
  have h4 : x ^ 2 * s ^ 3 ≤ x * s := by
    have hxs : 0 ≤ x * s := by positivity
    have : x * s ^ 2 ≤ 1 := by nlinarith
    calc x ^ 2 * s ^ 3 = (x * s) * (x * s ^ 2) := by ring
      _ ≤ (x * s) * 1 := mul_le_mul_of_nonneg_left this hxs
      _ = x * s := mul_one _
  have h5 : x * s ≤ x / 100 := by
    calc x * s ≤ x * (1 / 100) := mul_le_mul_of_nonneg_left hs1 hx0.le
      _ = x / 100 := by ring
  linarith

theorem log_nnreal_le_lem_26 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : AuxStruct286) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.AuxNs3805 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → AuxNs1240 c₀ sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      auxDef_2464 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
      AuxNs207.aux_sym_7087 (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N)
        (auxDef_11928 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u N) ((sc.T ^ c₁)⁻¹ / 2) := by
  obtain ⟨aux_sym_1945, hcu⟩ := AuxNs6707.zmod_dist_le_lem_10 hS (2 * c₁ + 3)
  obtain ⟨cf, hcf⟩ := AuxNs6707.nnreal_le_lem_31 hS (2 * c₁ + 3)
  refine ⟨max aux_sym_1945 cf, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ hR₂ hQ₂ h_step_44939 aux_sym_3898 Z aux_sym_5944
  have h_step_7486 : aux_sym_1945 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_23791 : cf ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨B', hB', h_step_55531⟩ := aux_lem_9289 (Box Q) aux_sym_5944.1
  have h_step_10233 : AuxNs2909 (aux_sym_352 B' Z) := aux_sym_3104.2 ⟨hB', aux_sym_5944, h_step_55531⟩
  obtain ⟨D, hD, h_step_15352⟩ := aux_lem_9289 (Box Q₂) h_step_10233.1
  have h_step_13365 : AuxNs2909 (aux_sym_352 D (aux_sym_352 B' Z)) := aux_sym_3104.2 ⟨hD, h_step_10233, h_step_15352⟩
  have hU : AuxNs2909 fun o => (B' o, Z o, D o) :=
    AuxNs2909.comp h_step_13365 (f := fun p : Box Q₂ × (Box Q × Box N) => (p.2.1, p.2.2, p.1))
      (aux_lem_18682
        { toFun := fun p => (p.2.1, p.2.2, p.1), invFun := fun p => (p.2.2, p.1, p.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  let ι : Box Q → Box Q₂ := fun b α => ((b α).val : ZMod (Q₂ α))
  have h_step_21804 : AuxNs2909 (aux_sym_352 (fun o => D o + ι (B' o)) Z) := by
    obtain ⟨h_step_54856, -, hind⟩ := aux_sym_3104.1 (AuxNs2909.aux_lem_5600 h_step_13365 (fun p => ι p.1))
    exact aux_sym_3104.2 ⟨h_step_54856, aux_sym_5944, hind.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_step_28003 : (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z =
      aux_decl_921 Z ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 B') := by
    rw [auxDef_11928, AuxStruct302.aux_eq_lem_10801 _ B' Z h_step_10233]
    show aux_decl_921 Z ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => B' o) = _
    rw [one_smul]
  have h_step_84 : (auxDef_11928 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u N).Y Z =
      aux_decl_921 Z ((zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (D o + ι (B' o)) (Z o)) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 (fun o => D o + ι (B' o))) := by
    rw [auxDef_11928, AuxStruct302.aux_eq_lem_10801 _ _ Z h_step_21804]
    show aux_decl_921 Z ((zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (D o + ι (B' o)) (Z o)) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => D o + ι (B' o)) = _
    rw [one_smul]
  have hX₁ : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := AuxNs2909.comp h_step_10233 aux_lem_29417
  have hX₂ : AuxNs2909 fun o => zmodDef_292 (D o + ι (B' o)) (Z o) := AuxNs2909.comp h_step_21804 aux_lem_29417
  have aux_sym_8343 := aux_sym_34.mono ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).fix _ hX₁)
    (Z' := aux_sym_352 B' Z) (fun _ _ h => by rw [show B' _ = B' _ from congrArg Prod.fst h,
      show Z _ = Z _ from congrArg Prod.snd h])
  have h_step_13395 := aux_sym_34.mono ((zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).fix _ hX₂)
    (Z' := aux_sym_352 (fun o => D o + ι (B' o)) Z) (fun _ _ h => by
      rw [show D _ + ι (B' _) = D _ + ι (B' _) from congrArg Prod.fst h, show Z _ = Z _ from congrArg Prod.snd h])
  have hd := hcu c h_step_7486 w sc g hR hG e st m l L q₀ N Q H h_step_10179 J u hu sc₂ Q₂ J₂ hω hn hlo hY hT he hG₂ hτ
    (max aux_sym_1945 cf) (le_max_left _ _) hR₂ hQ₂ h_step_44939 aux_sym_3898 B' Z D hU
  have hip := hcf c h_step_23791 w sc g hR hG e st m l L q₀ N Q H h_step_10179 J u hu B' Z h_step_10233
  have hs := aux_sym_10207.AuxNs204.dist_sqrt_le_lem w.A hU ι ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).mean _ hX₁) aux_sym_8343
    ((zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).mean _ hX₂) h_step_13395 hd hip
  have h_step_29535 := MeasureZmodNs107.log_sum_eq_lem_31 aux_sym_5944
  have h_step_14151 := MeasureZmodNs107.log_sum_eq_lem_31 hB'
  have aux_sym_1264 := MeasureZmodNs107.le_of_nnreal_lem_130 h_step_10179 aux_sym_5944 hB'
  have aux_sym_6804 : 0 ≤ ∑ α, Real.log (N α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  have h_step_17208 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  rw [h_step_28003, h_step_84]
  refine hs.2.1.trans (aux_le_lem_9725 c₁ sc.aux_sym_5686 ?_ ?_ le_rfl le_rfl)
  · rw [h_step_14151]; exact h_step_17208
  · rw [h_step_29535] at aux_sym_1264; linarith

end aux_sym_10207.AuxNs124
