module

public import Proofs.ZMod.ZmodLogNnreal3
public import Proofs.Measure.MeasureZmodNnrealEq5

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 ZmodNnrealNs6

variable {w : AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → AuxNs38 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem eq_of_zmod_lem_182 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] {v v' : ZMod (h ^ 2)}
    {y y' : ZMod D}
    (he : ((v.val * D + y.val : ℕ) : ZMod (D * h ^ 2)) = ((v'.val * D + y'.val : ℕ) : ZMod (D * h ^ 2))) :
    v = v' ∧ y = y' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have := MeasureZmodNs130.eq_of_zmod_lem_20 (MeasureZmodNs130.aux_lt_lem_786 (ZMod.val_lt v) y.val_lt)
    (MeasureZmodNs130.aux_lt_lem_786 (ZMod.val_lt v') y'.val_lt) he
  obtain ⟨h1, h2⟩ := MeasureZmodNs130.aux_lem_33434 hD y.val_lt y'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem eq_of_zmod_lem_76 {h D : ℕ} [NeZero h] [NeZero D] {a a' : ZMod h} {l l' : ZMod D} (y : ZMod D)
    (he : ((a.val * D + l.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D)) =
      ((a'.val * D + l'.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D))) : a = a' ∧ l = l' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have aux_sym_7719 := sub_left_inj.1 he
  have hlt : ∀ {b x : ℕ}, b < h → x < D → b * D + x < h * D := fun hb hx => by
    rw [mul_comm h]; exact MeasureZmodNs130.aux_lt_lem_786 hb hx
  have := MeasureZmodNs130.eq_of_zmod_lem_20 (hlt a.val_lt l.val_lt) (hlt a'.val_lt l'.val_lt) aux_sym_7719
  obtain ⟨h1, h2⟩ := MeasureZmodNs130.aux_lem_33434 hD l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem aux_lem_18519 (ST : AuxNs4477 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (U : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h) (L : aux_sym_1797 → ∀ α, ZMod (ST.D α))
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀))) :
    AuxNs2909 (fun ω α => (X ω α, zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.aux_sym_2186 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.aux_sym_2186 α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.1 α).val * ST.D α + (p.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))),
      (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, aux_sym_4028, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_27179, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_step_269, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ aux_sym_4028 α = h_step_27179 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := eq_of_zmod_lem_182 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_step_51869 : aux_sym_4028 = h_step_27179 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_step_269 hl hx h_step_51869 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 aux_sym_6589 (Equiv.ofBijective f hf))

private theorem aux_lem_10806 (ST : AuxNs4477 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (U : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h) (L : aux_sym_1797 → ∀ α, ZMod (ST.D α))
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀))) :
    AuxNs2909 (fun ω α => (auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀) ω α,
      U ω α - ((P * (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀ ω α).val : ℕ) : ZMod (ST.aux_sym_2186 α)),
      zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let aux_sym_5721 : ∀ α, ZMod (ST.h ^ 2) → ZMod (ST.D α) → ZMod (ST.D α * ST.h ^ 2) := fun α a b =>
    ((a.val * ST.D α + b.val : ℕ) : ZMod (ST.D α * ST.h ^ 2))
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.aux_sym_2186 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.aux_sym_2186 α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α)))) := fun p =>
    (fun α => (p.1.1 α + ((P * (aux_sym_5721 α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (q α)) -
        (((p.2.1.1 α).val : ℕ) : ZMod (q α)),
      p.2.1.1 α - ((P * (aux_sym_5721 α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (ST.aux_sym_2186 α)),
      aux_sym_5721 α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, aux_sym_4028, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_27179, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, h_step_269, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ aux_sym_4028 α = h_step_27179 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, aux_sym_1384, aux_sym_7699⟩ := e
        obtain ⟨e1, e2⟩ := eq_of_zmod_lem_182 aux_sym_7699
        rw [e1, e2] at eZ aux_sym_1384
        have aux_sym_538 := sub_left_inj.1 aux_sym_1384
        rw [aux_sym_538] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), aux_sym_538, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have h_step_51869 : aux_sym_4028 = h_step_27179 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr h_step_269 hl hx hu h_step_51869 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 aux_sym_6589 (Equiv.ofBijective f hf))

private theorem aux_lem_31229 (ST : AuxNs4477 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (U : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h) (L : aux_sym_1797 → ∀ α, ZMod (ST.D α))
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀))) :
    AuxNs2909 (fun ω α => (X ω α, zmodDef_74 (fun _ => ST.h) ST.D H L Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.aux_sym_2186 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.h * ST.D α)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.aux_sym_2186 α)) ×
        ((∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.2.1 α).val * ST.D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, aux_sym_4028, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_27179, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_step_51869, hy⟩ := he
      subst hr hu h_step_51869 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := eq_of_zmod_lem_76 (y α) e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_step_28323 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx h_step_28323 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 aux_sym_6589 (Equiv.ofBijective f hf))

theorem aux_lem_16974 (ST : AuxNs4477 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (U : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h) (L : aux_sym_1797 → ∀ α, ZMod (ST.D α))
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀))) :
    let aux_sym_3093 := zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U aux_sym_3093
    let U₀ : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α) := fun ω α => U ω α - ((P * (aux_sym_3093 ω α).val : ℕ) : ZMod (ST.aux_sym_2186 α))
    AuxNs2909 (fun ω α => (Z ω α, U₀ ω α, aux_sym_3093 ω α)) ∧ AuxNs2909 U₀ ∧
      (∀ α, auxDef_10189 (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, aux_sym_3093 ω α))) ∧
      (∀ α, AuxNs2909 (aux_sym_352 (fun ω => X ω α) (fun ω => aux_sym_3093 ω α))) ∧
      ∀ α, aux_sym_297 (fun ω => aux_sym_1850 (fun ω => X ω α) ω ≠ aux_sym_1850 (fun ω => Z ω α) ω + aux_sym_1850 (fun ω => U₀ ω α) ω) ≤
        4 * (sc.T ^ 40)⁻¹ := by
  intro aux_sym_3093 Z U₀
  have hT : AuxNs2909 (fun ω α => (Z ω α, U₀ ω α, aux_sym_3093 ω α)) := aux_lem_10806 ST X Rx U V₀ H L Y₀ aux_sym_6589
  have hXY : AuxNs2909 (fun ω α => (X ω α, aux_sym_3093 ω α)) := aux_lem_18519 ST X Rx U V₀ H L Y₀ aux_sym_6589
  have h_step_2229 : AuxNs2909 U := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 aux_sym_6589))
  have k : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (aux_sym_3093 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [Z, auxDef_10241]
    ring
  refine ⟨hT, ?_, ?_, fun α => (aux_iff_lem_1763.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ZMod (q α) × ZMod (ST.aux_sym_2186 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.aux_sym_2186 α)) × (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, aux_sym_1384, aux_sym_7699⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + ((P * (aux_sym_3093 ω α).val : ℕ) : ZMod (ST.aux_sym_2186 α)) := (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + ((P * (aux_sym_3093 ω' α).val : ℕ) : ZMod (ST.aux_sym_2186 α)) := (sub_add_cancel _ _).symm
      rw [h1, h2, aux_sym_1384, aux_sym_7699]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, aux_sym_7699]
  · intro α
    have h_step_23105 : AuxNs2909 (fun ω => Z ω α) := aux_sym_1069.aux_sym_9113 ((aux_iff_lem_1763.1 hT).1 α)
    have h_step_4069 : AuxNs2909 (fun ω => U ω α) := (aux_iff_lem_1763.1 h_step_2229).1 α
    have hPN : (0 : ℝ) < (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast P.2.pos) (by exact_mod_cast NeZero.pos _)
    have aux_sym_2439 : (0 : ℝ) ≤ ST.aux_sym_2186 α := Nat.cast_nonneg _
    have h1 : (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ 40)⁻¹ * ST.aux_sym_2186 α :=
      calc (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ 4 * (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by linarith
        _ ≤ ST.sc'.τ * ST.aux_sym_2186 α := ST.fld_524 α
        _ ≤ (sc.T ^ 40)⁻¹ * ST.aux_sym_2186 α := mul_le_mul_of_nonneg_right ST.τ''.2.2.2 aux_sym_2439
    have hpos : 0 < sc.T ^ 40 := by
      rcases (show (0 : ℝ) ≤ sc.T ^ 40 by positivity).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, inv_zero, zero_mul] at h1
        linarith
    have h2 : (ST.aux_sym_2186 α : ℝ) ≤ (sc.T ^ 40)⁻¹ * q α := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact ST.fld_2897 α
    have hb := MeasureZmodNs130.zmod_le_lem_20 (P := (P : ℕ)) (Y := fun ω => aux_sym_3093 ω α) h_step_23105 h_step_4069 (fun ω => k ω α) h1 h2
    have hi : (0 : ℝ) ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.2 hpos.le
    exact hb.trans (by linarith)

theorem aux_le_lem_9111 (ST : AuxNs4477 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (U : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h) (L : aux_sym_1797 → ∀ α, ZMod (ST.D α))
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀))) :
    AuxNs2909 (zmodDef_16 ST V₀ H L) ∧ ∀ α, aux_sym_297 (fun ω => zmodDef_116 (fun _ => ST.h) ST.D (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀)
      (zmodDef_74 (fun _ => ST.h) ST.D H L Y₀) ω α ≠ zmodDef_16 ST V₀ H L ω α) ≤ 2 / ST.h := by
  have hG : AuxNs2909 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 aux_sym_6589)
  refine ⟨MeasureZmodNs130.zmod_lem_90 hG, fun α => ?_⟩
  have h_step_6760 : AuxNs2909 H := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 (aux_sym_1069.aux_sym_10511 hG))
  have hH : AuxNs2909 (fun ω => H ω α) := (aux_iff_lem_1763.1 h_step_6760).1 α
  have hb := MeasureZmodNs130.zmod_le_lem_41 (D := ST.D α) (V₀ := fun ω => V₀ ω α) (L := fun ω => L ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)

theorem aux_le_lem_3657 (ST : AuxNs4477 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (U : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h) (L : aux_sym_1797 → ∀ α, ZMod (ST.D α))
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) Y₀)))
    (h_step_457 : auxDef_4947)
    (h_step_28405 : aux_decl_574 h_step_457 (auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀)) =
      auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀))
    (h_step_21001 : aux_decl_574 h_step_457 U = U) (h_step_27321 : aux_decl_574 h_step_457 (zmodDef_74 (fun _ => ST.h) ST.D H L Y₀) = zmodDef_74 (fun _ => ST.h) ST.D H L Y₀)
    (h_step_53145 : aux_decl_574 h_step_457 (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀) =
      zmodDef_116 (fun _ => ST.h) ST.D (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀) (zmodDef_74 (fun _ => ST.h) ST.D H L Y₀)) :
    AuxNs2909 (fun ω α => (X ω α, zmodDef_74 (fun _ => ST.h) ST.D H L Y₀ ω α)) ∧
      ∀ α, aux_sym_297 (fun ω => aux_decl_574 h_step_457 X ω α ≠ aux_sym_76 (fun ω => X ω α)
        (fun ω => -((P : ℤ) * ((zmodDef_74 (fun _ => ST.h) ST.D H L Y₀ ω α).val : ℤ))) ω) ≤ 1 / ST.h := by
  refine ⟨aux_lem_31229 ST X Rx U V₀ H L Y₀ aux_sym_6589, fun α => ?_⟩
  have h_step_41870 : AuxNs2909 (fun ω => zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    aux_sym_1069.aux_sym_10511 ((aux_iff_lem_1763.1 (aux_lem_18519 ST X Rx U V₀ H L Y₀ aux_sym_6589)).1 α)
  set aux_sym_3093 := zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀ with h_step_4577
  set W := zmodDef_74 (fun _ => ST.h) ST.D H L Y₀ with hW
  set Z := auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U aux_sym_3093 with aux_sym_5944
  have k : ∀ ω, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (aux_sym_3093 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω
    rw [aux_sym_5944]
    simp only [auxDef_10241]
    ring
  have hX' : ∀ ω, aux_decl_574 h_step_457 X ω α = X ω α + (((P : ℕ) * (aux_sym_3093 ω α).val : ℕ) : ZMod (q α)) -
      (((P : ℕ) * (aux_sym_3093 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))).val : ℕ) : ZMod (q α)) := by
    intro ω
    have eZ : Z (h_step_457.1.symm ω) α = Z ω α := congrFun (congrFun h_step_28405 ω) α
    have aux_sym_1384 : U (h_step_457.1.symm ω) α = U ω α := congrFun (congrFun h_step_21001 ω) α
    have aux_sym_7699 : aux_sym_3093 (h_step_457.1.symm ω) α = aux_sym_3093 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun h_step_53145 ω) α
    show X (h_step_457.1.symm ω) α = _
    rw [k (h_step_457.1.symm ω), eZ, aux_sym_1384, aux_sym_7699, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := MeasureZmodNs130.aux_le_lem_3038 (X := fun ω => X ω α) (X' := fun ω => aux_decl_574 h_step_457 X ω α)
    (W := fun ω => W ω α) h_step_41870 hX' hM
  convert hb using 6
  push_cast
  ring

end aux_sym_9833
