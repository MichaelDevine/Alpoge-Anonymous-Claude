module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogNnreal7
public import Proofs.Measure.MeasureLogSqrt20
public import Proofs.Measure.MeasureZmodPrimeLe75

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def distLogSqrtDef : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ →
    sc.T ^ C * aux_sym_4692 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log aux_sym_4692 → h_step_38513 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
        ∀ (v : Fin 3) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
          AuxNs2909 (fun o => (B' o, Z o)) →
            dist ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y
                  (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
              ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤
              C * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))

theorem dist_le_lem_89 {w : aux_sym_9833.AuxNs1686} (s o F : w.A.M.F) {eA eB aux_sym_2158 : ℝ}
    (hA : aux_sym_2804 o ^ 2 ≤ aux_sym_2804 s ^ 2 + eA) (hB : aux_sym_2804 s ^ 2 - eB ≤ aux_sym_6129 (o ⊞₂ F) s) (hC : aux_sym_6129 s F ≤ aux_sym_2158) :
    dist (s ⊞₂ F) (o ⊞₂ F) ^ 2 ≤ eA + 2 * eB + 2 * aux_sym_2158 := by
  have h1 := dist_lem (s ⊞₂ F) (o ⊞₂ F)
  have h2 := aux_eq_lem_15214 s F
  have h3 := aux_eq_lem_15214 o F
  have h4 := aux_lem_27896 (o ⊞₂ F) s F
  have h5 := aux_lem_27896 F o F
  have aux_sym_10106 := aux_sym_876 (s ⊞₂ F) (o ⊞₂ F)
  have h7 := aux_sym_876 (o ⊞₂ F) F
  have h_step_21241 := aux_sym_2604 F
  have h_step_256 := aux_sym_876 o F
  linarith

theorem aux_lem_26738 : distLogSqrtDef := by
  obtain ⟨c₁, C₁, h₁⟩ := AuxNs6849.aux_lem_31971
  obtain ⟨c₂, C₂, h₂⟩ := AuxNs6849.aux_lem_2337
  obtain ⟨c₃, C₃, h₃⟩ := AuxNs6849.aux_lem_3897
  set C' : ℝ := |C₁| + 2 * |C₂| + 2 * |C₃| with hC'
  refine ⟨max c₁ (max c₂ c₃), max (Real.sqrt C') (max C₁ (max C₂ C₃)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ hN hR h_step_31429 hq₁ hQ hY hl₁ hl₂ h_step_894 h_step_52479 h_step_214 h_step_10529
    J ζ hζ v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR₂ := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have h_step_44588 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hl₂' : Real.log aux_sym_3342 ≤ US := by
    have := Real.log_nonneg aux_sym_9572
    have := Real.log_nonneg ((one_le_pow₀ aux_sym_9572).trans hR.env.aux_sym_10381)
    linarith
  have hQi : ∀ aux_sym_1212 : ℝ, aux_sym_1212 ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) → sc.T ^ aux_sym_1212 * (aux_sym_4692 : ℝ) ≤ Q := fun aux_sym_1212 hi =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hi) (Nat.cast_nonneg _)) hQ
  have hQ₁ := hQi C₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hQ₂ := hQi C₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_step_43372 := hQi C₃ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := h₁ hN hR₁ h_step_31429 hq₁ hQ₁ hY hl₁ hl₂' h_step_894 h_step_52479 h_step_214 h_step_10529 J ζ hζ v B' Z hU
  have hB := h₂ hN hR₂ h_step_31429 hq₁ hQ₂ hY hl₁ hl₂ h_step_894 h_step_52479 h_step_214 h_step_10529 J ζ hζ v B' Z hU
  have hC := h₃ hN h_step_44588 h_step_31429 hq₁ h_step_43372 hY hl₁ hl₂' h_step_894 h_step_52479 h_step_214 h_step_10529 J ζ hζ v B' Z hU
  clear hY
  have hsq := dist_le_lem_89 _ _ _ hA hB hC
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with hM
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  have h_step_45233 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := mul_nonneg (sq_nonneg _) aux_sym_7333
  have aux_sym_9176 : 0 ≤ C' := by positivity
  have key : ∀ d : ℝ, 0 ≤ d →
      d ^ 2 ≤ C₁ * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M + 2 * (C₂ * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M) + 2 * (C₃ * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M) →
      d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M := by
    intro d aux_sym_6653 hd
    have k₁ : C₁ * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M ≤ |C₁| * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_45233
    have k₂ : C₂ * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M ≤ |C₂| * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_45233
    have k₃ : C₃ * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M ≤ |C₃| * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_45233
    have hK : (Real.sqrt C' * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M) ^ 2 = C' * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt aux_sym_9176, Real.sq_sqrt aux_sym_7333]
    have hK0 : 0 ≤ Real.sqrt C' * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M := by positivity
    have aux_sym_5488 : d ^ 2 ≤ (Real.sqrt C' * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M) ^ 2 := by
      have hsplit : (|C₁| + 2 * |C₂| + 2 * |C₃|) * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M = |C₁| * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M +
          2 * (|C₂| * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M) + 2 * (|C₃| * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M) := by ring
      rw [hK, hC', hsplit]; linarith [k₁, k₂, k₃, hd]
    have h_step_2288 : d ≤ Real.sqrt C' * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt M := by
      nlinarith [aux_sym_5488, aux_sym_6653, hK0]
    exact h_step_2288.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_24773)
      (Real.sqrt_nonneg _))
  exact key _ dist_nonneg hsq

end aux_sym_10207.AuxNs200
