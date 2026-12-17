module
public import Proofs.Galois.GaloisNumberFieldIdeal15
public import Proofs.Galois.GaloisNumberFieldDistLe38
public import Proofs.Measure.MeasureGaloisNumberFieldLe305
public import Proofs.NumberField.NumberFieldIdealZmod3
public import Proofs.Ideal.IdealDistLog2
public import Proofs.Galois.GaloisNumberFieldAlgHom39

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

namespace GaloisNumberFieldNs106

theorem aux_le_lem_6867 {τ L L' : ℝ} (hτ : 0 ≤ τ) (h_step_14446 : L ≤ L') : aux_sym_2300 τ L ≤ aux_sym_2300 τ L' := by
  unfold aux_sym_2300
  apply Real.sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left h_step_14446 hτ]

theorem aux_le_lem_259 {T c D q Ω aux_sym_3464 h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (h_step_14040 : c ≤ T) (h_step_35570 : 1 ≤ aux_sym_3464)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (h_step_54887 : T ^ 50 * aux_sym_3464 ≤ Ω)
    (h_step_11005 : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + aux_sym_3464) / D + aux_sym_3464 / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_13364 : 0 < T ^ 45 := pow_pos aux_sym_4786 45
  have h_step_31637 : 0 < T ^ 40 := pow_pos aux_sym_4786 40
  have h_step_28278 : 0 < T ^ 50 := pow_pos aux_sym_4786 50
  have h_step_16064 : 0 < Ω := lt_of_lt_of_le (by positivity) h_step_54887
  have aux_sym_2439 : 0 < q := lt_of_lt_of_le (by have : 0 < h := lt_of_lt_of_le h_step_31637 hh; positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ aux_sym_2439, inv_mul_eq_div, le_div_iff₀ h_step_13364]
    have a : T * T ^ 45 ≤ T ^ 3 * h * T ^ 41 := by
      calc T * T ^ 45 = T ^ 46 := by ring
        _ ≤ T ^ 84 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
        _ = T ^ 3 * T ^ 40 * T ^ 41 := by ring
        _ ≤ T ^ 3 * h * T ^ 41 := by gcongr
    have b : T * D * T ^ 45 ≤ T ^ 3 * h * D * T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a hD0.le
      linarith [show T * D * T ^ 45 = T * T ^ 45 * D by ring, show T ^ 3 * h * D * T ^ 41 = T ^ 3 * h * T ^ 41 * D by ring]
    linarith
  have h_step_39393 : aux_sym_3464 ≤ Ω := by
    have : aux_sym_3464 ≤ T ^ 50 * aux_sym_3464 := le_mul_of_one_le_left (by linarith) (one_le_pow₀ aux_sym_9572)
    linarith
  have e2 : T * (Ω + aux_sym_3464) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_step_13364]
    have a : T * (Ω + aux_sym_3464) * T ^ 45 ≤ 2 * Ω * T ^ 46 := by
      have := mul_le_mul_of_nonneg_right (show Ω + aux_sym_3464 ≤ 2 * Ω by linarith) (pow_pos aux_sym_4786 46).le
      linarith [show T * (Ω + aux_sym_3464) * T ^ 45 = (Ω + aux_sym_3464) * T ^ 46 by ring, show 2 * Ω * T ^ 46 = 2 * Ω * T ^ 46 by ring]
    have b : 2 * T ^ 46 ≤ T ^ 50 := by
      have : T ^ 50 = T ^ 4 * T ^ 46 := by ring
      have h4 : (2 : ℝ) ≤ T ^ 4 := by nlinarith [one_le_pow₀ (n := 3) aux_sym_9572, pow_succ T 3]
      nlinarith [pow_pos aux_sym_4786 46]
    have c := mul_le_mul_of_nonneg_left b h_step_16064.le
    linarith [show Ω * (2 * T ^ 46) = 2 * Ω * T ^ 46 by ring]
  have aux_sym_7858 : aux_sym_3464 / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ h_step_16064, inv_mul_eq_div, le_div_iff₀ h_step_13364]
    have : T ^ 45 ≤ T ^ 50 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    nlinarith
  have h_step_21260 : c ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by linarith) h_step_14040 5
  have hs : 0 ≤ T * D / q + T * (Ω + aux_sym_3464) / D + aux_sym_3464 / Ω := by positivity
  have k : T ^ 5 * (T ^ 45)⁻¹ = (T ^ 40)⁻¹ := by
    field_simp
  calc 10 * c ^ 5 * (T * D / q + T * (Ω + aux_sym_3464) / D + aux_sym_3464 / Ω)
      ≤ 10 * T ^ 5 * (T * D / q + T * (Ω + aux_sym_3464) / D + aux_sym_3464 / Ω) := by gcongr
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by gcongr; linarith
    _ = 30 * (T ^ 5 * (T ^ 45)⁻¹) := by ring
    _ = 30 * (T ^ 40)⁻¹ := by rw [k]

end GaloisNumberFieldNs106

open GaloisNumberFieldNs106

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem finset_card_le_of_log_lem_4 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) (hc : w.aux_sym_9065 ≤ sc.T)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (π : 𝓞 L) (h_step_29517 : p.1.ι π = 0) (aux_sym_5293 : π ≠ 0) (h_step_36673 : NumberField.house (π : L) ≤ sc.T)
    (h_step_16268 : NumberField.house ((π : L)⁻¹) ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (h_step_32601 : 𝔫 ≠ ⊥) (h_step_42977 : 𝔫 ≤ Ideal.span {π})
    (Ω : σ → ℕ) (h_step_12600 : ∀ α, 1 ≤ Ω α)
    (h_step_54887 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α)
    (h_step_11005 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α)
    {h_step_2921 : σ → Type} [∀ α, Fintype (h_step_2921 α)] [∀ α, Nonempty (h_step_2921 α)] [∀ α, DecidableEq (h_step_2921 α)]
    (aux_sym_6589 : ∀ α, Real.log (Fintype.card (h_step_2921 α)) ≤ z)
    (X : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) (Rx : aux_sym_1797 → ∀ α, h_step_2921 α) (G : aux_sym_1797 → ST.AuxNs4832)
    (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α)) (X'' : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α))
    (hU : AuxNs2909 (aux_sym_352 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (Y₀ ω α))) :
    (w.aux_sym_195 p).b (w.nnrealFinsetDef J fun α ω => X ω α)
        ((w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          nnrealDef_171 ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.aux_sym_5316.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.aux_sym_195 p).b (w.nnrealFinsetDef J fun α ω => X ω α)
        ((w.aux_sym_195 p).aux_sym_344 ((aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.W
          (fun ω => (Ideal.Quotient.mk 𝔫 (w.algHomDef_175 aux_sym_5829 (fun o => X o α) ω), auxDef_12181 (Ω α) (X ω α), Rx ω α))) ⊞₂
          nnrealDef_171 ST s₀ G)) := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  set b := w.aux_decl_33 aux_sym_5829 with h_step_48490
  have hb : AuxNs2825 b w.aux_sym_9065 := w.fld_2853.of_galois_number_field_lem_11 aux_sym_5829
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set aux_sym_3464 : ℝ := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) with h_step_11261
  have h_step_35570 : 1 ≤ aux_sym_3464 := by
    apply Real.one_le_rpow _ (by positivity)
    have : Ideal.absNorm 𝔫 ≠ 0 := fun h0 => h_step_32601 (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have aux_sym_8118 : AuxNs2909 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 hU
  have hG : AuxNs2909 G := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hU
  have h_step_4069 : ∀ α, AuxNs2909 (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113
      (((aux_iff_lem_1763 (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp aux_sym_8118).1 α)
  let e : (∀ α, (aux_sym_8728 w.D (q α) × aux_sym_8728 w.D (ST.D α)) × h_step_2921 α) ≃
      (∀ α, aux_sym_8728 w.D (q α)) × (∀ α, aux_sym_8728 w.D (ST.D α) × h_step_2921 α) :=
    { toFun := fun f => (fun α => (f α).1.1 - zmodDef_268 b (q α) (π * aux_sym_1850 b (f α).1.2), fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + zmodDef_268 b (q α) (π * aux_sym_1850 b (g.2 α).1), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_step_36681 : AuxNs2909 fun ω α => X ω α := by
    have h2 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 aux_sym_8118 e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        aux_sym_352 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, aux_sym_352, hX, b]
    rw [h3] at h2
    exact aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 h2
  have h_step_6166 : ∀ α, AuxNs2909 fun ω => X ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => X ω α)).mp h_step_36681).1 α
  have h_step_8070 : ∀ α, ∃ (C : aux_sym_1797 → ℕ) (Y' : aux_sym_1797 → aux_sym_8728 w.D (ST.D α)),
      auxDef_10189 C (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) ∧ Indep C (fun ω => X'' ω α) ∧
      auxDef_10189 Y' (aux_sym_352 (fun ω => X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α))) (fun ω => Y₀ ω α)) ∧
      auxDef_10189 (fun ω => Y₀ ω α) (aux_sym_352 (fun ω => X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α))) Y') ∧
      AuxNs2909 (aux_sym_352 (fun ω => X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α))) Y') ∧
      ∃ (f : aux_sym_8728 w.D (q α) × ℕ → ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × aux_sym_8728 w.D (ST.D α))
        (g : ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × aux_sym_8728 w.D (ST.D α) → aux_sym_8728 w.D (q α) × ℕ),
        aux_sym_297 (fun ω => f (X'' ω α, C ω) ≠ (idealDef_99 b 𝔫 (Ω α) (X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α))), Y' ω)) ≤
          10 * w.aux_sym_9065 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + aux_sym_3464) / ST.D α + aux_sym_3464 / Ω α) ∧
        aux_sym_297 (fun ω => g (idealDef_99 b 𝔫 (Ω α) (X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α))), Y' ω) ≠ (X'' ω α, C ω)) ≤
          10 * w.aux_sym_9065 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + aux_sym_3464) / ST.D α + aux_sym_3464 / Ω α) :=
    fun α => of_number_field_ideal_lem hb aux_sym_5293 h_step_32601 h_step_42977 le_rfl h_step_35570 h_step_36673 h_step_16268 (h_step_12600 α) (h_step_4069 α)
  choose C Y' hCf h_step_38903 h_step_30774 h_step_1729 h_step_8798 cf cg hcf hcg using h_step_8070
  have hτ : ∀ α, 10 * w.aux_sym_9065 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + aux_sym_3464) / ST.D α + aux_sym_3464 / Ω α) ≤
      30 * (sc.T ^ 40)⁻¹ := fun α =>
    aux_le_lem_259 hT hb.one_le hc h_step_35570
      ((pow_le_pow_right₀ aux_sym_9572 (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.fld_2143)) (ST.fld_813 α) (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_54887 α) (h_step_11005 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have h_step_31128 : 0 ≤ 30 * (sc.T ^ 40)⁻¹ := by positivity
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_step_19598 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_step_12366 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.fld_813 α
    have h_step_23650 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ aux_sym_9572).trans ST.fld_2143
    have a1 : (1 : ℝ) ≤ sc.T ^ 3 * ST.h * sc.T ^ 41 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_9572) h_step_23650) (one_le_pow₀ aux_sym_9572)
    have : (ST.D α : ℝ) ≤ sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a1 (h_step_19598 α).le
      linarith [show sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 = sc.T ^ 3 * ST.h * sc.T ^ 41 * ST.D α by ring]
    linarith
  have aux_sym_6653 : 0 ≤ d := by positivity
  have h_step_31768 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_step_54504 : ∀ α, 0 ≤ Real.log (ST.D α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have aux_sym_5417 : ∀ α, d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (h_step_19598 α) (h_step_12366 α)
    have a' := mul_le_mul_of_nonneg_left a aux_sym_6653
    linarith [hq α]
  let aux_sym_6202 : ∀ α, aux_sym_1797 → (𝓞 L ⧸ 𝔫) × (w.D → ℕ) := fun α ω =>
    (Ideal.Quotient.mk 𝔫 (aux_sym_1850 b (X ω α)), auxDef_12181 (Ω α) (X ω α))
  have hφ : ∀ α, dist (aux_sym_9505 w.W (aux_sym_352 (fun ω => X'' ω α) (C α))) (aux_sym_9505 w.W (aux_sym_352 (aux_sym_6202 α) (Y' α))) ≤
      2 * aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have hcd := ideal_dist_le_lem w.W b 𝔫 π (h_step_4069 α) (C α) (Y' α) (hCf α) (h_step_30774 α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    have h_step_37614 : aux_sym_6202 α = fun ω => (Ideal.Quotient.mk 𝔫 (aux_sym_1850 b (X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α)))),
        auxDef_12181 (Ω α) (X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α)))) := by
      funext ω; simp only [aux_sym_6202, hX, b]
    rw [h_step_37614]
    refine hcd.trans (mul_le_mul_of_nonneg_left (aux_le_lem_6867 h_step_31128 (aux_sym_5417 α)) (by norm_num))
  have h_step_7751 : w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => X ω α) = w.nnrealFinsetDef J (fun α ω => X ω α) := by
    simp only [AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
  have h_step_34066 : w.nnrealFinsetDef_6 J (fun _ => 1) (fun α ω => X ω α) = w.nnrealFinsetDef J (fun α ω => X ω α) := by
    simp only [AuxNs1686.nnrealFinsetDef_6, AuxNs1686.nnrealFinsetDef, one_smul]
  have hy0 : AuxNs3846 (w.nnrealFinsetDef J (fun α ω => X ω α)) := h_step_34066 ▸ w.of_nnreal_lem_455 J (fun _ => 1) h_step_36681
  have hy : aux_sym_34 (fun ω α => X ω α) (w.nnrealFinsetDef J (fun α ω => X ω α)) := h_step_34066 ▸ w.of_nnreal_lem_291 J (fun _ => 1) h_step_36681
  have h_step_14260 : aux_sym_2804 (w.nnrealFinsetDef J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    le_of_log_nnreal_lem_3 ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz (fun α ω => X ω α) h_step_36681
  have h_step_6475 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.aux_sym_5316.e * sc.T := by
    rw [ST.e'']; positivity
  have aux_sym_1661 : w.aux_sym_9065 ≤ ST.aux_sym_5316.T := by rw [ST.fld_1516.2.2.2.2]; linarith
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.aux_sym_5316.e * sc.T) ≤
      aux_sym_6129 (w.nnrealFinsetDef J (fun α ω => X ω α)) (aux_sym_9505 w.W (C α)) := by
    intro α
    have h_step_46249 : Loc (C α) := (h_step_4069 α).1.aux_decl_1006 (hCf α)
    have hH : H (C α) ≤ ST.aux_sym_5316.T := by
      have a1 := aux_le_lem_9674 (h_step_4069 α).1 (hCf α)
      have a2 := (h_step_4069 α).H
      rw [a2] at a1
      rw [ST.fld_1516.2.2.2.2]
      have a3 : Real.log (Fintype.card (aux_sym_8728 w.D (q α) × aux_sym_8728 w.D (ST.D α)) : ℝ) =
          d * Real.log (q α) + d * Real.log (ST.D α) := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Nat.cast_mul, Nat.cast_pow]
        rw [Real.log_mul (pow_ne_zero _ (h_step_27044 α).ne') (pow_ne_zero _ (h_step_19598 α).ne'), Real.log_pow, Real.log_pow]
      have := aux_sym_5417 α
      linarith
    have := w.card_le_of_nnreal_lem_7 ST.aux_sym_2506 aux_sym_1661 (fun α ω => X ω α) h_step_6166 (C α) h_step_46249 hH
    rw [h_step_7751, ST.fld_1516.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (of_nnreal_lem_212 ST s₀).2 G hG
  have hI : distDef_18 w.toAuxStruct6 := aux_lem_15449 w.toAuxStruct6
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α)) :=
    fun α => funext fun ω => hX ω α
  have hXY : ∀ α, AuxNs2909 (aux_sym_352 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact h_step_8798 α
  have h_step_12171 : ∀ α, auxDef_10189 (aux_sym_352 (fun ω => X ω α) (Y' α)) (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], h_step_30774 α ω ω' ?_⟩
    simp only [aux_sym_352, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_step_11379 : ∀ α, auxDef_10189 (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (aux_sym_352 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := h_step_1729 α ω ω' (by
      simp only [aux_sym_352, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω α)) := by rw [hX]; abel
      _ = X ω' α + zmodDef_268 b (q α) (π * aux_sym_1850 b (Y₀ ω' α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; abel
  have h_step_41553 : ∀ α, auxDef_10189 (aux_sym_6202 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [aux_sym_6202] at h ⊢
    simp only [h]
  have key := card_le_of_dist_nnreal_lem hI p (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C aux_sym_6202 G hU hCf h_step_38903 hXY h_step_12171 h_step_11379 h_step_41553 hφ hy0 hy h_step_6475 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have h_step_14397 : aux_sym_4646 w.W (fun α => aux_sym_352 (aux_sym_6202 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.W
        (fun ω => (Ideal.Quotient.mk 𝔫 (w.algHomDef_175 aux_sym_5829 (fun o => X o α) ω), auxDef_12181 (Ω α) (X ω α), Rx ω α)) := by
    unfold aux_sym_4646
    congr 1; funext α; congr 1
    exact aux_eq_lem_12077 (fun ω ω' h => by simp only [aux_sym_352, aux_sym_6202, Prod.mk.injEq, AuxNs1686.algHomDef_175, b] at h ⊢; tauto)
      (fun ω ω' h => by simp only [aux_sym_352, aux_sym_6202, Prod.mk.injEq, AuxNs1686.algHomDef_175, b] at h ⊢; tauto)
  rw [h_step_14397] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_step_14260 hK
  linarith

end aux_sym_9833.Field.AuxNs305
