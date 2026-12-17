module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrtLe7
public import Proofs.Measure.MeasureLogNnreal12
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Measure.MeasureZmodFilter32
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureFilterNnrealLe9
public import Proofs.Measure.MeasureZmodFilterMem
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422.MeasureDistNs13

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_17280 {Γ : Type} [Fintype Γ] {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (h' : aux_sym_7087 y' y'' e') : aux_sym_7087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_lem_22123 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e) (he : e ≤ e') :
    aux_sym_7087 y y' e' := fun X hX => (h X hX).trans he

theorem aux_sym_670 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • aux_sym_4518 s x = aux_sym_4518 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [aux_sym_10020.aux_sym_7451, ih]

theorem of_nnreal_lem_100 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : AuxNs234 f) (G : ∀ α, AuxStruct302 w (Γ α)) :
    aux_sym_7087 (AuxStruct302.smul c (aux_sym_254 f hf (AuxStruct302.aux_decl_151 G))) (aux_sym_254 f hf (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul c (G α))) 0 := by
  intro X _
  show dist (c • aux_sym_4518 Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (aux_sym_4518 Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [aux_sym_670, dist_self]

theorem of_nnreal_lem_342 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : AuxNs234 f) (z : Fin k → AuxStruct302 w Γ) :
    aux_sym_7087 (AuxNs207.aux_sym_5632 hν pt t R fun v => aux_sym_254 f hf (z v)) (aux_sym_254 f hf (AuxNs207.aux_sym_5632 hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

end aux_sym_10207.AuxNs200.AuxNs1422.MeasureDistNs13

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem sqrt_nnreal_le_lem_3 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q : ℕ} [NeZero aux_sym_3342] [NeZero Q] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η))
      (aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)
          ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) →
        aux_sym_7087 (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
          (AuxNs207.aux_sym_254 (auxDef_13167 β r Φ Q) (AuxNs207.aux_lem_18682 _)
            (AuxStruct302.aux_decl_151 fun α => aux_sym_7739 h η β r k₀ Q aux_sym_2506 α)) (aux_sym_7357.aux_decl_302 sc 6) := by
  obtain ⟨aux_sym_2291, h_step_21458⟩ := sqrt_nnreal_exists_lem_2
  refine ⟨max aux_sym_2291 1, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q _ _ R₀ hN hR hS hR₀ h_step_30549 J aux_sym_2506 aux_sym_5952
  obtain ⟨-, -, -, h_step_2299⟩ := h_step_21458 hN (hR.mono (le_max_left aux_sym_2291 1)) hS J
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_18911 : (2 : ℝ) ≤ (aux_sym_3513 β r : ℝ) := by
    have : 2 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; have := hN.fld_2639; omega
    exact_mod_cast this
  have h_step_6216 : sc.T ≤ h := by
    have h1 : sc.T ^ (max aux_sym_2291 1) ≤ h := hR.env.aux_sym_10381
    have h2 : sc.T ≤ sc.T ^ (max aux_sym_2291 1) := le_self_pow₀ aux_sym_9572 (by omega)
    linarith
  have aux_sym_9449 : 0 ≤ aux_sym_9400 h * aux_sym_3513 β r := by unfold aux_sym_9400; have := hN.h_pos; positivity
  have aux_sym_6778 : ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) = aux_sym_9400 h * aux_sym_3513 β r := Real.coe_toNNReal _ aux_sym_9449
  have h_step_23726 : sc.T ≤ ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) := by
    rw [aux_sym_6778]; unfold aux_sym_9400; nlinarith
  have h_step_12154 : (0 : ℝ≥0) < Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) := by
    have : (0 : ℝ) < ((Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) : ℝ≥0) : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ≥0 := Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) with h_step_40009
  have h_step_41314 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast h_step_12154
  have hG₀ : sc.G ^ 2 ≤ (R₀ : ℝ) / t := by
    rw [le_div_iff₀ h_step_41314, aux_sym_6778]; nlinarith [sq_nonneg sc.G]
  have hGK : sc.G ^ 2 ≤ (auxDef_1987 h β r sc : ℝ) / t := by
    rw [le_div_iff₀ h_step_41314, aux_sym_6778]
    have hc := Nat.le_ceil (aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2)
    have : (auxDef_1987 h β r sc : ℝ) = (⌈aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2⌉₊ : ℝ) + 2 := by
      unfold auxDef_1987; push_cast; ring
    rw [this]; nlinarith
  set M : ℕ := Fintype.card (aux_sym_4585 Φ β r) with h_step_20107
  have h_step_17673 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.aux_sym_2731
  have hK1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_18645 : Fintype.card (Φ × Fin (r + 1)) ≤ M :=
    Fintype.card_le_of_surjective Prod.fst fun a => ⟨(a, 0), rfl⟩
  have hz : ∀ (v : Fin 3) (α : Φ × Fin (r + 1)), AuxNs5581 (AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
      (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_3342) (2 * r : ℝ≥0) fun b => aux_sym_2506 (α, b.2))))
      ((auxDef_1987 h β r sc : ℝ) / t) (aux_sym_7357.aux_decl_302 sc 5) := by
    intro v α
    haveI : Nonempty Φ := ⟨α.1⟩
    have h_step_40155 : aux_sym_637 β r + 2 * r + 1 ≤ M := by
      have e : M = Fintype.card Φ * (r + 1) * (aux_sym_637 β r + 1) := by
        rw [h_step_20107]; simp only [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card Φ := Fintype.card_pos
      have h2 : 1 ≤ aux_sym_637 β r := Nat.ceil_pos.2 (by have := hN.fld_2271; have := hN.fld_2639; positivity)
      rw [e]
      calc aux_sym_637 β r + 2 * r + 1 ≤ (r + 1) * (aux_sym_637 β r + 1) := by
            nlinarith [Nat.le_mul_of_pos_right r h2]
        _ ≤ Fintype.card Φ * (r + 1) * (aux_sym_637 β r + 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1
    have h_step_31557 : ((aux_sym_637 β r : ℝ) + 2 * r + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have : ((aux_sym_637 β r : ℝ) + 2 * r + 1) ≤ (M : ℝ) := by exact_mod_cast h_step_40155
      linarith
    have aux_sym_6589 : ∀ u : ℤ, some (auxDef_8627 v) = some u → |u| ≤ 2 := by
      intro u hu
      fin_cases v <;> simp [auxDef_8627] at hu <;> subst hu <;> norm_num
    have h_step_20786 : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have : (1 : ℝ≥0) ≤ (aux_sym_3513 β r : ℝ≥0) := by
        have : (2 : ℝ≥0) ≤ (aux_sym_3513 β r : ℝ≥0) := by exact_mod_cast h_step_18911
        exact le_trans (by norm_num) this
      exact_mod_cast inv_le_one_of_one_le₀ this
    have hρ : (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (aux_sym_637 β r : ℕ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      push_cast at h_step_20786 ⊢
      linarith
    have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
      have hs := hS.2.2.2.2
      have h_step_55097 : 0 ≤ sc.τ * Q := mul_nonneg sc.aux_sym_3445.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 (10 * sc.Y ^ sc.n) with ha | ha
      · nlinarith
      · nlinarith
    have h_step_2166 : (Q : ℝ) ≤ aux_sym_3342 := by
      have hs := hS.1
      have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ (aux_sym_637 β r + 1 : ℝ) := by linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _)]
      have aux_sym_10106 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
      have h7 : (1 : ℝ) ≤ (4 : ℝ) ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h5) aux_sym_10106
      nlinarith
    have aux_sym_5417 : Real.log aux_sym_3342 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have := Real.log_le_log h_step_18664 h_step_2166
      linarith [hS.2.2.2.1]
    have hnm : (Fintype.card (Unit × Fin (aux_sym_637 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    exact AuxNs200.MeasureNnrealNs5.aux_lem_6665
      (aux_sym_86.of_log_nnreal_lem_12 (Q := fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_3342)
        (Q' := fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) aux_sym_9897 (some (auxDef_8627 v)) aux_sym_6589 (2 * r : ℝ≥0)
        ((aux_sym_3513 β r : ℝ≥0)⁻¹) hρ (fun b => aux_sym_2506 (α, b.2)) (fun _ => hQ') (fun _ => aux_sym_5417) hnm) hGK
  have h_step_3829 : ∀ i : Fin 3, aux_sym_7087 (aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 i)) Q
      (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
      (aux_sym_254 (auxDef_13167 β r Φ Q) (AuxNs207.aux_lem_18682 _) (AuxStruct302.aux_decl_151 fun α =>
        AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
          (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0)
            (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_3342) (2 * r : ℝ≥0) fun b => aux_sym_2506 (α, b.2)))))
      (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M) := by
    intro i
    have e1 := aux_sym_7087.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
      (aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0) aux_sym_5952)
    have e2 := aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : aux_sym_4585 Φ β r => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0)
      (aux_sym_142.AuxNs1618.of_zmod_lem_51 (q := fun _ : aux_sym_4585 Φ β r => aux_sym_3342)
        (fun x => AuxStruct302.smul (((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (aux_sym_2506 x).toAuxStruct96.toAuxStruct302))
    have aux_sym_7858 := aux_sym_86.of_zmod_nnreal_lem_60 (q := fun _ : aux_sym_4585 Φ β r => aux_sym_3342) (q' := fun _ : aux_sym_4585 Φ β r => Q)
      (some (auxDef_8627 i)) (2 * r : ℝ≥0) (fun α => AuxStruct302.aux_decl_151 fun b : Unit × Fin (aux_sym_637 β r + 1) =>
        AuxStruct302.smul (((aux_sym_637 β r - (b.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (aux_sym_2506 (α, b.2)).toAuxStruct96.toAuxStruct302)
    have aux_sym_755 := aux_sym_7087.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹) (MeasureDistNs13.aux_lem_17280 e2 aux_sym_7858)
    have aux_sym_6595 := MeasureDistNs13.of_nnreal_lem_100 ((aux_sym_3513 β r : ℝ≥0)⁻¹) _
      (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : aux_sym_4585 Φ β r => Q))
      (fun α => aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_3342) (2 * r : ℝ≥0) fun b => aux_sym_2506 (α, b.2)))
    refine MeasureDistNs13.aux_lem_22123 (MeasureDistNs13.aux_lem_17280 (MeasureDistNs13.aux_lem_17280 e1 aux_sym_755) aux_sym_6595) ?_
    have h_step_22640 : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by linarith
    push_cast
    field_simp
    simp
  have c1 := of_nnreal_lem_19 aux_injective_lem_52 aux_lem_33314 (by norm_num) h_step_12154
    (le_max_left R₀ (Fintype.card (Φ × Fin (r + 1)) * auxDef_1987 h β r sc))
    (fun i => aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 i)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
    (o := 2 * aux_sym_7357.aux_decl_302 sc 5) fun i => AuxNs200.MeasureNnrealNs5.aux_lem_6665 (h_step_2299 i) hG₀
  have c2 := aux_sym_7087.aux_sym_5632 aux_injective_lem_52 aux_lem_33314 (by norm_num) h_step_12154
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * auxDef_1987 h β r sc)) h_step_3829
  have aux_sym_10146 := MeasureDistNs13.of_nnreal_lem_342 aux_injective_lem_52 (0, 1) t
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * auxDef_1987 h β r sc)) (auxDef_13167 β r Φ Q) (AuxNs207.aux_lem_18682 _)
    fun i => AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
      (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (aux_sym_637 β r + 1) => Q) (some (auxDef_8627 i)) (2 * r : ℝ≥0)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_3342) (2 * r : ℝ≥0) fun b => aux_sym_2506 (α, b.2)))
  have aux_sym_10046 := aux_sym_7087.aux_sym_254 (AuxNs207.aux_lem_18682 (auxDef_13167 β r Φ Q))
    (card_of_nnreal_lem_3 aux_injective_lem_52 aux_lem_33314 (by norm_num) h_step_12154
      (le_max_right R₀ (Fintype.card (Φ × Fin (r + 1)) * auxDef_1987 h β r sc)) _ hz)
  refine MeasureDistNs13.aux_lem_22123
    (MeasureDistNs13.aux_lem_17280 c1 (MeasureDistNs13.aux_lem_17280 c2 (MeasureDistNs13.aux_lem_17280 aux_sym_10146 aux_sym_10046))) ?_
  obtain ⟨aux_sym_7089, aux_sym_8407, -, -, -, -⟩ := aux_sym_86.AuxNs4733.aux_le_lem_1936 aux_sym_9897
  have h_step_6506 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    rw [aux_sym_86.AuxNs4733.aux_eq_lem_6541, aux_sym_86.AuxNs4733.aux_eq_lem_6541]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_10686 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    rw [aux_sym_86.AuxNs4733.aux_eq_lem_6541, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by rw [aux_sym_86.AuxNs4733.aux_eq_lem_6541]; exact Real.rpow_nonneg (by linarith) _
  have aux_sym_6565 : 1 / (t : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le aux_sym_4786 h_step_23726
  set K := sc.T ^ (1 / 1000 : ℝ) with h_step_23840
  have hsq : Real.sqrt M ≤ K := by
    have hs0 := Real.sqrt_nonneg (M : ℝ)
    have aux_sym_4074 := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    nlinarith
  have hB : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ K := by
    have : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ M := by exact_mod_cast h_step_18645
    linarith
  have hB0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have h_step_33713 : aux_sym_7357.aux_decl_302 sc 5 ≤ K * aux_sym_7357.aux_decl_302 sc 5 := by
    have := mul_le_mul_of_nonneg_right hK1 h_step_18935
    linarith
  have aux_sym_5336 : aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 :=
    calc aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M ≤ aux_sym_7357.aux_decl_302 sc 5 * K := mul_le_mul h_step_6506 hsq (Real.sqrt_nonneg _) h_step_18935
      _ = K * aux_sym_7357.aux_decl_302 sc 5 := mul_comm _ _
      _ ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 := aux_sym_7089
  have aux_sym_5555 : 2 * aux_sym_7357.aux_decl_302 sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ 2 * (aux_sym_7357.aux_decl_302 sc 6 / 200) := by
    have h1 : aux_sym_7357.aux_decl_302 sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ aux_sym_7357.aux_decl_302 sc 5 * K := mul_le_mul_of_nonneg_left hB h_step_18935
    have h2 : aux_sym_7357.aux_decl_302 sc 5 * K = K * aux_sym_7357.aux_decl_302 sc 5 := mul_comm _ _
    have h3 : 2 * aux_sym_7357.aux_decl_302 sc 5 * Fintype.card (Φ × Fin (r + 1)) =
        2 * (aux_sym_7357.aux_decl_302 sc 5 * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have aux_sym_3657 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ 22 * (aux_sym_7357.aux_decl_302 sc 6 / 200) := by
    have h1 : 1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ aux_sym_7357.aux_decl_302 sc 5 * K :=
      mul_le_mul (aux_sym_6565.trans h_step_10686) hB hB0 h_step_18935
    have h2 : aux_sym_7357.aux_decl_302 sc 5 * K = K * aux_sym_7357.aux_decl_302 sc 5 := mul_comm _ _
    have h3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) =
        22 * (1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have aux_sym_9236 : 4 * (2 * aux_sym_7357.aux_decl_302 sc 5) ≤ 8 * (aux_sym_7357.aux_decl_302 sc 6 / 200) := by linarith
  have aux_sym_4183 : 4 / (t : ℝ) + 2 / (t : ℝ) ≤ 6 * (aux_sym_7357.aux_decl_302 sc 6 / 200) := by
    have h3 : 4 / (t : ℝ) + 2 / (t : ℝ) = 6 * (1 / (t : ℝ)) := by ring
    rw [h3]
    linarith
  have hfin : 4 * (2 * aux_sym_7357.aux_decl_302 sc 5) + (4 / (t : ℝ) + 2 / (t : ℝ)) + aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt M +
      2 * aux_sym_7357.aux_decl_302 sc 5 * Fintype.card (Φ × Fin (r + 1)) + 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤
      aux_sym_7357.aux_decl_302 sc 6 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  ring

end aux_sym_10207.AuxNs200.AuxNs1422
