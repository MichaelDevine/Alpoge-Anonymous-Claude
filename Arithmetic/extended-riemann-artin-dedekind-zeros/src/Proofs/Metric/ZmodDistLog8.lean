module

public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureIntegralDistLe4
public import Proofs.Measure.MeasureZmodSqrtEq
public import Proofs.Measure.MeasureNnrealFinsetEq4
public import Proofs.Measure.MeasureDistNnreal
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistSqrt3
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

open Classical

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs6246

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ}

def split (Φ : Type) (r N : ℕ) : Fin N × (Φ × Fin (r + 1)) ≃ (Φ × Fin N) × Fin (r + 1) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun β := (β.1.2, (β.1.1, β.2))
  left_inv _ := rfl
  right_inv _ := rfl

def aux_sym_1260 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ (i : Fin N) (α : Φ × Fin (r + 1)), Γ ((α.1, i), α.2) where
  toFun X i α := X ((α.1, i), α.2)
  invFun Y β := Y β.1.2 (β.1.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl

def auxDef_11046 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ p : Fin N × (Φ × Fin (r + 1)), Γ (split Φ r N p) where
  toFun X p := X (split Φ r N p)
  invFun Y β := Y ((split Φ r N).symm β)
  left_inv _ := rfl
  right_inv _ := rfl

theorem aux_eq_lem_662 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} [∀ β, Fintype (Γ β)] (G : ∀ β, AuxStruct302 w (Γ β))
    (X : aux_sym_1797 → ∀ β, Γ β) (hX : AuxNs2909 X) :
    (AuxStruct302.aux_decl_151 G).Y X = (AuxStruct302.aux_decl_151 fun i : Fin N => AuxStruct302.aux_decl_151 fun α : Φ × Fin (r + 1) => G ((α.1, i), α.2)).Y
      fun o => aux_sym_1260 (X o) := by
  rw [aux_sym_10207.AuxNs200.AuxNs5531.aux_eq_lem_1052 (split Φ r N) G X hX]
  exact aux_sym_10207.AuxNs200.AuxNs5531.aux_eq_lem_11172 (fun p => G (split Φ r N p)) _
    (aux_lem_24513 (AuxNs207.aux_lem_18682 auxDef_11046) X hX)

theorem aux_lem_26843 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : AuxNs234 fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem aux_lem_33379 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ aux_sym_444 : AuxStruct302 w Γ}
    {y y' : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, AuxNs2909 X → aux_sym_444.Y X = ξ.Y X)
    (hy : ∀ X, AuxNs2909 X → y'.Y X = y.Y X) : Le act aux_sym_444 y' δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have hA : AuxNs2909 A := aux_lem_24513 aux_lem_22755 _ h_step_34477
  have hX : AuxNs2909 X := aux_lem_24513 aux_lem_22134 _ h_step_34477
  have hB : AuxNs2909 fun o => act (A o) (X o) := aux_lem_24513 (aux_lem_26843 h.1) _ h_step_34477
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_step_34477

theorem aux_le_lem_6106 {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) : 0 ≤ aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem sqrt_sum_eq_lem (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

theorem card_eq_lem_37 (Φ : Type) [Fintype Φ] (r N : ℕ) :
    ((N * Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) = Fintype.card ((Φ × Fin N) × Fin (r + 1)) := by
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring

end AuxNs6246

open AuxNs6246 in
theorem AuxNs5245.aux_sym_5050 {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ} {S S₁ h_step_27043 : ℝ} (hr : AuxStruct74 S S₁ h_step_27043) (N : ℕ) (hN1 : 1 ≤ N)
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (I : AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ aux_sym_10453 h_step_45206 em) :
    ∃ I' : AuxNs5245 w sc h η β r (Φ × Fin N) q q₁ (fun α => h_step_51540 (α.1.1, α.2)) k₀
        (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
        (Real.sqrt N * o + 1 / S₁) (Real.sqrt N * ν) lo U δ δ₁ aux_sym_10453 (N * h_step_45206)
        (N * em),
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), ZmodDistLogStruct2 w sc q ((h_step_51540 α).aux_sym_3831 h η)) (e' : ℝ), 0 ≤ e' →
        aux_sym_7087 I.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e' →
          aux_sym_7087 I'.y (AuxStruct302.aux_decl_151 fun α : (Φ × Fin N) × Fin (r + 1) => (ζ (α.1.1, α.2)).toAuxStruct302)
            (Real.sqrt N * e') := by
  have hbx := AuxNs207.aux_lem_18682 (aux_sym_1260 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q))
  set y' : AuxStruct302 w (aux_sym_5838.Box fun _ : (Φ × Fin N) × Fin (r + 1) => q) :=
    aux_sym_254 (aux_sym_1260 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q)) hbx (AuxStruct302.aux_decl_151 fun _ : Fin N => I.y)
    with hy'
  have hM : ∀ c : ℝ, 0 ≤ c → Real.sqrt (∑ _i : Fin N, (c * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2) =
      c * Real.sqrt (Fintype.card ((Φ × Fin N) × Fin (r + 1))) := by
    intro c hc
    rw [aux_sym_10207.AuxNs200.AuxNs5531.sqrt_sum_eq_lem_3 N _ (mul_nonneg hc (Real.sqrt_nonneg _)), card_eq_lem_37]
  refine ⟨{
    fld_1735 := fun α j k => I.fld_1735 (α.1.1, α.2) j k
    fld_497 := fun α j k => I.fld_497 (α.1.1, α.2) j k
    fld_2099 := fun α j k hk => I.fld_2099 (α.1.1, α.2) j k hk
    fld_1798 := fun α j k hk => I.fld_1798 (α.1.1, α.2) j k hk
    y := y'
    rat := aux_lem_9576 hbx (AuxNs207.log_sqrt_lem_5 hr hR hN₁ hD I.rat I.aux_sym_9458 hN h1)
    aux_sym_9458 := ?_
    abv := ?_
    upper := ?_
    mod := aux_lem_29905 hbx (aux_sym_10207.AuxNs200.AuxNs1923.aux_lem_9926 fun _ => I.mod)
    fld_1934 := I.fld_1934 }, ?_⟩
  ·
    by_cases hX : ∃ X : aux_sym_1797 → aux_sym_5838.Box (fun _ : (Φ × Fin N) × Fin (r + 1) => q), AuxNs2909 X
    · obtain ⟨X, hX⟩ := hX
      rw [aux_eq_lem_14495 _ X hX]
      have aux_sym_5944 : AuxNs2909 fun o => aux_sym_1260 (Γ := fun _ => ZMod q) (X o) := aux_lem_24513 hbx X hX
      have h0 : aux_sym_7087 I.y (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)) (aux_sym_1607 I.y) := by
        intro Z hZ'
        rw [aux_eq_lem_14495 I.y Z hZ']
        exact le_of_eq rfl
      have h2 := aux_sym_7087.aux_decl_151 (F := fun _ : Fin N => I.y) (F' := fun _ => AuxNs207.aux_sym_256) (e := fun _ => aux_sym_1607 I.y)
        (fun _ => h0) _ aux_sym_5944
      have hz : (AuxStruct302.aux_decl_151 fun _ : Fin N => (AuxNs207.aux_sym_256 : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q))).Y
          (fun o => aux_sym_1260 (Γ := fun _ => ZMod q) (X o)) = 0 :=
        aux_sym_4249.aux_sym_1256.AuxNs2796.eq_zero_of_finset_lem_6 fun _ _ => rfl
      rw [hz, sqrt_sum_eq_lem N (aux_le_lem_6106 I.y)] at h2
      calc aux_sym_2804 (y'.Y X) = dist ((AuxStruct302.aux_decl_151 fun _ : Fin N => I.y).Y fun o => aux_sym_1260 (Γ := fun _ => ZMod q) (X o)) 0 :=
            rfl
        _ ≤ Real.sqrt N * aux_sym_1607 I.y := h2
        _ ≤ Real.sqrt N * ν := mul_le_mul_of_nonneg_left I.aux_sym_9458 (Real.sqrt_nonneg _)
    · rw [aux_sym_1607, dif_neg hX]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_trans (aux_le_lem_6106 I.y) I.aux_sym_9458)
  ·
    intro Q _ hQ hlo J
    have hi : ∀ i : Fin N, Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α : Φ × Fin (r + 1) => (J ((α.1, i), α.2)).toAuxStruct96.toAuxStruct302) I.y
        (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.abv (fun α => Q ((α.1, i), α.2)) (fun α => hQ _) (fun α => hlo _) (fun α => J ((α.1, i), α.2))
    have h2 := aux_lem_28672 (sqrt_sum_lem_2 (act := fun _ => zmodDef_292) hi) hbx
    have h3 := aux_lem_17874 h2 (aux_sym_1260 (Φ := Φ) (r := r) (N := N) (Γ := fun β => ZMod (Q β)))
    have h4 := aux_lem_33379 (act := zmodDef_292) (aux_sym_444 := AuxStruct302.aux_decl_151 fun β => (J β).toAuxStruct96.toAuxStruct302) (y' := y') h3
      (fun X hX => aux_eq_lem_662 _ X hX) (fun _ _ => rfl)
    rw [hM δ hδ] at h4
    exact h4
  ·
    intro ζ₁ hG
    have hi : ∀ i : Fin N, Le zmodDef_292 I.y (AuxStruct302.aux_decl_151 fun α : Φ × Fin (r + 1) => (ζ₁ ((α.1, i), α.2)).toAuxStruct302)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.upper (fun α => ζ₁ ((α.1, i), α.2)) fun α => hG _
    have h2 := aux_lem_17874 (sqrt_sum_lem_2 (act := fun _ => zmodDef_292) hi) (aux_sym_1260 (Φ := Φ) (r := r) (N := N)
      (Γ := fun _ => ZMod q))
    have h3 := aux_lem_28672 h2 (AuxNs207.aux_lem_18682 (aux_sym_1260 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q₁)))
    have h4 := aux_lem_33379 (act := zmodDef_292) (aux_sym_444 := y') (y' := AuxStruct302.aux_decl_151 fun β => (ζ₁ β).toAuxStruct302) h3
      (fun _ _ => rfl) (fun X hX => aux_eq_lem_662 _ X hX)
    rw [hM δ₁ hδ₁] at h4
    exact h4
  ·
    intro ζ e' he h_step_55853 X hX
    have h2 := aux_sym_7087.aux_decl_151 (F := fun _ : Fin N => I.y) (F' := fun _ => AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (e := fun _ => e')
      (fun _ => h_step_55853)
    have h3 := aux_sym_7087.aux_sym_254 hbx h2 X hX
    rw [sqrt_sum_eq_lem N he] at h3
    rw [aux_eq_lem_662 _ X hX]
    exact h3

end aux_sym_10207.AuxNs259
