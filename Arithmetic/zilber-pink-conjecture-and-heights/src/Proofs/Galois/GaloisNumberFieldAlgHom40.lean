module
public import Proofs.Galois.GaloisNumberFieldIdeal15
public import Proofs.ZMod.ZmodFinsetCard32
public import Proofs.ZMod.ZmodFinsetCardLe16
public import Proofs.ZMod.ZmodFinsetCardLe14
public import Proofs.ZMod.ZmodFinsetCardEq15
public import Proofs.ZMod.ZmodFinsetCardEq7
public import Proofs.Galois.GaloisNumberFieldAlgHomLe67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field ZmodFinsetNs

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem aux_lem_16974 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (h_step_36673 : NumberField.house (π : L) ≤ sc.T) (hW : w.aux_sym_9065 ^ 10 ≤ sc.T) {h_step_2921 : σ → Type} [∀ α, Fintype (h_step_2921 α)]
    (X : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) (Rx : aux_sym_1797 → ∀ α, h_step_2921 α) (U : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D ST.h)
    (Lt : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α))
    (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt))) Y₀))) :
    let aux_sym_3093 := zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := auxDef_10241 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π) X U aux_sym_3093
    let U₀ : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α) := fun ω α =>
      U ω α - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω α))
    AuxNs2909 (fun ω α => (Z ω α, U₀ ω α, aux_sym_3093 ω α)) ∧ AuxNs2909 U₀ ∧
      (∀ α, auxDef_10189 (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, aux_sym_3093 ω α))) ∧
      (∀ α, AuxNs2909 (aux_sym_352 (fun ω => X ω α) (fun ω => aux_sym_3093 ω α))) ∧
      ∀ α, aux_sym_297 (fun ω => w.algHomDef_175 aux_sym_5829 (fun ω => X ω α) ω ≠
        w.algHomDef_175 aux_sym_5829 (fun ω => Z ω α) ω + w.algHomDef_175 aux_sym_5829 (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro aux_sym_3093 Z U₀
  have hT : AuxNs2909 (fun ω α => (Z ω α, U₀ ω α, aux_sym_3093 ω α)) :=
    AuxNs1593.aux_lem_10806 (w.aux_decl_33 aux_sym_5829) π X Rx U V₀ H Lt Y₀ aux_sym_6589
  have hXY : AuxNs2909 (fun ω α => (X ω α, aux_sym_3093 ω α)) := AuxNs1593.aux_lem_18519 X Rx U V₀ H Lt Y₀ aux_sym_6589
  have h_step_2229 : AuxNs2909 U := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 aux_sym_6589))
  have k : ∀ ω α, X ω α = Z ω α + zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (U ω α)) -
      zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω α)) := by
    intro ω α
    simp only [Z, auxDef_10241]
    ring
  refine ⟨hT, ?_, ?_, fun α => (aux_iff_lem_1763.1 hXY).1 α, ?_⟩
  · let e : (∀ α, aux_sym_8728 w.D (q α) × aux_sym_8728 w.D (ST.aux_sym_2186 α) × aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α)) × (∀ α, aux_sym_8728 w.D (q α) × aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_lem_17925 hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, aux_sym_1384, aux_sym_7699⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, aux_sym_1384, aux_sym_7699]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, aux_sym_7699]
  · intro α
    obtain ⟨B, hB, hnum⟩ := GaloisNumberFieldNs71.card_le_of_number_field_lem_3 ST h_step_36673 hW α
    have h_step_23105 : AuxNs2909 (fun ω => Z ω α) := aux_sym_1069.aux_sym_9113 ((aux_iff_lem_1763.1 hT).1 α)
    have h_step_4069 : AuxNs2909 (fun ω => U ω α) := (aux_iff_lem_1763.1 h_step_2229).1 α
    exact le_trans (AuxNs4668.card_le_lem_392 (w.aux_decl_33 aux_sym_5829) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω α)) h_step_23105 h_step_4069 (fun ω => k ω α)
      (fun ω => hB (aux_sym_3093 ω α))) hnum

theorem aux_le_lem_9111 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) {h_step_2921 : σ → Type} [∀ α, Fintype (h_step_2921 α)]
    (X : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) (Rx : aux_sym_1797 → ∀ α, h_step_2921 α) (U : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α))
    (V₀ : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D (ST.h ^ 2)) (H : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D ST.h)
    (Lt : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α))
    (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt))) Y₀))) :
    AuxNs2909 (zmodDef_16 ST V₀ H Lt) ∧ ∀ α, aux_sym_297 (fun ω => zmodDef_116 (fun _ => ST.h) ST.D
      (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀) (zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ zmodDef_16 ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : AuxNs2909 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt))) := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 aux_sym_6589)
  refine ⟨AuxNs1593.zmod_lem_29 (n := ST.D) hG, fun α => ?_⟩
  have h_step_6760 : AuxNs2909 H := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 (aux_sym_1069.aux_sym_10511 hG))
  have hH : AuxNs2909 (fun ω => H ω α) := (aux_iff_lem_1763.1 h_step_6760).1 α
  have hb := AuxNs4668.zmod_card_le_lem_17 (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem aux_le_lem_3657 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) {π : 𝓞 L} {h_step_2921 : σ → Type}
    [∀ α, Fintype (h_step_2921 α)] (X : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) (Rx : aux_sym_1797 → ∀ α, h_step_2921 α)
    (U : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α)) (V₀ : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D (ST.h ^ 2))
    (H : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D ST.h) (Lt : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α)) (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α))
    (aux_sym_6589 : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt))) Y₀))) (h_step_457 : auxDef_4947)
    (h_step_28405 : aux_decl_574 h_step_457 (auxDef_10241 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π) X U
        (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀)) =
      auxDef_10241 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π) X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀))
    (h_step_21001 : aux_decl_574 h_step_457 U = U)
    (h_step_27321 : aux_decl_574 h_step_457 (zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀) = zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀)
    (h_step_53145 : aux_decl_574 h_step_457 (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀) =
      zmodDef_116 (fun _ => ST.h) ST.D (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀) (zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀)) :
    AuxNs2909 (fun ω α => (X ω α, zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, aux_sym_297 (fun ω => aux_decl_574 h_step_457 X ω α ≠ w.auxDef_6287 aux_sym_5829 (fun ω => X ω α)
        (fun ω => -(π * w.algHomDef_175 aux_sym_5829 (fun ω => zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨AuxNs1593.aux_lem_31229 X Rx U V₀ H Lt Y₀ aux_sym_6589, fun α => ?_⟩
  have h_step_41870 : AuxNs2909 (fun ω => zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    aux_sym_1069.aux_sym_10511 ((aux_iff_lem_1763.1 (AuxNs1593.aux_lem_18519 X Rx U V₀ H Lt Y₀ aux_sym_6589)).1 α)
  set aux_sym_3093 := zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀ with h_step_4577
  set W := zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := auxDef_10241 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π) X U aux_sym_3093 with aux_sym_5944
  have k : ∀ ω, X ω α = Z ω α + zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (U ω α)) -
      zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω α)) := by
    intro ω
    rw [aux_sym_5944]
    simp only [auxDef_10241]
    ring
  have hX' : ∀ ω, aux_decl_574 h_step_457 X ω α = X ω α + zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω α)) -
      zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829)
        (fun j => aux_sym_3093 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (h_step_457.1.symm ω) α = Z ω α := congrFun (congrFun h_step_28405 ω) α
    have aux_sym_1384 : U (h_step_457.1.symm ω) α = U ω α := congrFun (congrFun h_step_21001 ω) α
    have aux_sym_7699 : aux_sym_3093 (h_step_457.1.symm ω) α = fun j => aux_sym_3093 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun h_step_53145 ω) α
    show X (h_step_457.1.symm ω) α = _
    rw [k (h_step_457.1.symm ω), eZ, aux_sym_1384, aux_sym_7699, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := AuxNs4668.card_le_of_zmod_lem_3 (w.aux_decl_33 aux_sym_5829) π (X := fun ω => X ω α) (X' := fun ω => aux_decl_574 h_step_457 X ω α)
    (Y := fun ω => aux_sym_3093 ω α) (W := fun ω => W ω α) h_step_41870 hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end aux_sym_9833.Field.AuxNs305
