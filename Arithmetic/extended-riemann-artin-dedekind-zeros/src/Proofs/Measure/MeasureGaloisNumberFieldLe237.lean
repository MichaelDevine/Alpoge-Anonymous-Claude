module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Measure.MeasureGaloisNumberField11
public import Proofs.Measure.MeasureGaloisNumberField224

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs208
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field
open aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_card_le_lem_5 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (c₁ c₀ : aux_sym_4209 L) (c : ν → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ν → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.AuxNs2627 m c₁ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m c₀ (E.P ^ e) → E.AuxNs2627 m c₀ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.AuxNs2627 m (c z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ c₁ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ c₀ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 c₁ _ X ⊞₂ E.ℛ.aux_sym_3555 c₀ _ Y ⊞₂ E.finsetDef_88 c (fun _ => E.P ^ e) T))
        (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 c₁ _ X ⊞₂ E.ℛ.aux_sym_3555 c₀ _ (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) ⊞₂
          E.finsetDef_88 c (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c', hM⟩ := dist_card_le_lem_8 (L := L) (κ + 1) k
  refine ⟨k', c', fun E hE ν _ _ m r e c₁ c₀ cc X Y H T hν hr aux_sym_8919 hf1 aux_sym_706 h_step_9686 hfc hR1 h_step_12408 h_step_44942 hS0 hS2 aux_sym_2784 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have aux_sym_6653 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ aux_sym_8919
  have h_step_44035 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right aux_sym_6653 _
  have hres : E.aux_sym_81 r (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) = E.aux_sym_81 r Y := by
    funext o j
    rw [AuxNs1393.zmod_eq_lem_137 E r h_step_44035]
    simp only [AuxNs3964.zmodDef_105, map_natCast]
    push_cast
    have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  let aux_sym_6313 : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → aux_sym_8728 E.w.D (E.P ^ e)) →+ aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × (ν → aux_sym_8728 E.w.D (E.P ^ e)) :=
    AddMonoidHom.mk' (fun x => (x.1, x.2.1, x.2.2.2)) (fun _ _ => rfl)
  have hfp : Function.Surjective aux_sym_6313 := by
    rintro ⟨x, y, t⟩
    exact ⟨(x, y, 0, t), rfl⟩
  have h_step_22555 : AuxNs2909 (fun o => (X o, Y o, fun z => T z o)) := AuxNs2909.comp hU (aux_lem_30302 aux_sym_6313 hfp)
  have aux_sym_5952 : E.auxDef_4480 (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X Y T) := AuxNs2492.aux_lem_20858 E X Y T h_step_22555
  let aux_sym_1782 : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → aux_sym_8728 E.w.D (E.P ^ e)) := fun ω => (X ω, fun z => T z ω)
  let e₁ : (aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → aux_sym_8728 E.w.D (E.P ^ e))) ≃ (aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → aux_sym_8728 E.w.D (E.P ^ e))) :=
    { toFun := fun x => ((x.2.1, x.2.2.1), (x.1, x.2.2.2)),
      invFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : AuxNs2909 (aux_sym_352 (aux_sym_352 Y H) aux_sym_1782) := aux_lem_17925 hU e₁
  obtain ⟨h_step_46316, hR, hI⟩ := aux_sym_3104.1 h0
  have hrp := MeasureGaloisNs145.aux_lem_5862 E r aux_sym_6653 Y H h_step_46316
  have h_step_55675 : auxDef_10189 (aux_sym_352 (E.aux_sym_81 r Y) H) (aux_sym_352 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.aux_sym_81 r Y ω = E.aux_sym_81 r Y ω' := by
      funext j
      rw [AuxNs1393.zmod_eq_lem_172, AuxNs1393.zmod_eq_lem_172, h1]
    show (E.aux_sym_81 r Y ω, H ω) = (E.aux_sym_81 r Y ω', H ω')
    rw [h3, h2]
  have h1 : AuxNs2909 (aux_sym_352 (aux_sym_352 (E.aux_sym_81 r Y) H) aux_sym_1782) := aux_sym_3104.2 ⟨hrp, hR, hI.mono h_step_55675 (aux_lem_22342 _)⟩
  have h3 := AuxNs2492.zmod_lem_87 E aux_sym_8919 (E.aux_sym_81 r Y) H X T h1
  have hJ' : E.auxDef_4480 (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) T) :=
    AuxNs2492.aux_lem_20858 E X (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) T h3
  have h_step_34073 : ∀ i, E.AuxNs2627 m (AuxNs2492.aux_sym_10778 c₁ c₀ cc i)
      (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, aux_sym_706, hfc z]
  have h_step_9430 : ∀ i, E.AuxNs2627 m (AuxNs2492.aux_sym_10778 c₁ c₀ cc i)
      (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_step_9686, hfc z]
  have h_step_31698 : ∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (AuxNs2492.aux_sym_10778 c₁ c₀ cc i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, h_step_12408, h_step_44942 z]
  have h_step_51285 : ∀ i, E.AuxNs421 m r (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_step_41836 : ∀ i, E.AuxNs421 m r
      (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, aux_sym_2784, hS0]
  have hpr : ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X Y T i) o ≠
      E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) ≤
      E.sc.τ / 8 := by
    intro i
    have h0 : aux_sym_297 (fun o => E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X Y T i) o ≠
        E.aux_sym_81 r (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) = 0 := by
      rcases i with _ | _ | z
      · show aux_sym_297 (fun o => E.aux_sym_81 r X o ≠ E.aux_sym_81 r X o) = 0
        simp [aux_sym_297]
      · show aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) o) = 0
        rw [hres]
        simp [aux_sym_297]
      · show aux_sym_297 (fun o => E.aux_sym_81 r (T z) o ≠ E.aux_sym_81 r (T z) o) = 0
        simp [aux_sym_297]
    rw [h0]
    have := E.sc.aux_sym_3445
    linarith
  have key := hM E hE m r (AuxNs2492.aux_sym_10778 c₁ c₀ cc)
    (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e))
    (AuxNs2492.aux_sym_9137 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e))
    (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X Y T)
    (AuxNs2492.aux_sym_10491 (q := fun _ => E.P ^ e) X (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) T)
    (AuxNs2492.aux_lem_451 E hν) h_step_34073 h_step_9430 h_step_31698 h_step_51285 h_step_41836 aux_sym_5952 hJ' hpr
  rw [AuxNs2492.aux_lem_33504 E m c₁ c₀ cc _ _ _ X Y T h_step_34073 aux_sym_5952,
    AuxNs2492.aux_lem_33504 E m c₁ c₀ cc _ _ _ X (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) T h_step_9430 hJ']
  exact key

end aux_sym_10207.AuxNs3964.MeasureGaloisNs208

end
