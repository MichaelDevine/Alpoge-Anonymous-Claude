module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Measure.MeasureGaloisNumberFieldEq111
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero42
public import Proofs.Measure.MeasureFilterNnreal14
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6825
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_14577 (E : AuxNs3964 L) (F : E.AuxNs1635) (o : aux_sym_1797) (c : E.w.D) :
    (F.X.X 0 o c).val = F.S.Ω * (F.X.V o c).val + (F.X.aux_sym_1535 o c).val := by
  have h_step_51372 : (F.X.aux_sym_1535 o c).val < F.S.Ω := ZMod.val_lt _
  have hV : (F.X.V o c).val < F.S.aux_sym_2654 := ZMod.val_lt _
  have hlt : F.S.Ω * (F.X.V o c).val + (F.X.aux_sym_1535 o c).val < F.S.N 0 := by
    rw [aux_sym_141.AuxNs5544.AuxNs6424.aux_sym_4848]
    nlinarith
  have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.aux_sym_1535 o c).val : ℕ) : ZMod (F.S.N 0)) := by
    simp [aux_sym_141.AuxNs5544.AuxNs4832.X, aux_sym_141.AuxNs5544.AuxNs4832.aux_sym_7132, aux_sym_141.AuxNs5544.AuxNs4832.T,
      aux_sym_141.AuxNs5544.aux_sym_6061]
  rw [hX, ZMod.val_natCast_of_lt hlt]

theorem aux_le_lem_4518 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      aux_sym_6129 (E.S.aux_sym_27 F.B) (E.S.aux_sym_27 (aux_sym_9505 E.w.W F.X.V)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k', c₁, h₁⟩ := aux_sym_10207.AuxNs3964.card_le_lem_402 (L := L) 6 k
  obtain ⟨c₂, h₂⟩ := aux_sym_10207.AuxNs3964.log_nnreal_le_lem_2 (L := L) 6
  obtain ⟨c₃, h₃⟩ := dist_eq_zero_lem_8 (L := L)
  refine ⟨k', max c₁ (max c₂ c₃), fun E hE F hR => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have aux_sym_3652 : E.AuxNs149 c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, -, -, hVn, -, -⟩ := h₃ E aux_sym_3652 F
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have h_step_1304 : AuxNs2909 (aux_sym_352 F.X.aux_sym_1535 F.X.V) := by
    let f : aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) →+ aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact AuxNs2909.comp F.X.aux_sym_4795 (aux_lem_30302 f hf)
  have hV : AuxNs2909 F.X.V := (aux_sym_3104.mp h_step_1304).2.1
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h := F.X.aux_lem_18355 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → aux_sym_8728 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) →+
        aux_sym_8728 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact AuxNs2909.comp h (aux_lem_30302 g hg)
  have : NeZero (E.P ^ F.r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ F.r ∣ F.S.Ω := by
    unfold aux_sym_141.AuxNs5544.AuxNs6424.Ω
    rw [F.aux_sym_5281, F.r_eq]
    exact dvd_mul_right _ _
  have h_step_16064 : ((F.S.Ω : ℕ) : ZMod (E.P ^ F.r)) = 0 := (CharP.cast_eq_zero_iff (ZMod (E.P ^ F.r)) _ _).2 hdvd
  have hres : ∀ o, E.aux_sym_81 F.r (F.X.X 0) o = E.aux_sym_81 F.r F.X.aux_sym_1535 o := fun o => by
    funext j
    rw [MeasureGaloisNs145.aux_lem_823, MeasureGaloisNs145.aux_lem_823, aux_eq_lem_14577 E F o j]
    push_cast
    rw [h_step_16064, zero_mul, zero_add]
  have h_step_41553 : AuxNs2909 (fun ω => ((fun _ : Unit => E.aux_sym_81 F.r (F.X.X 0) ω), F.X.V ω)) := by
    have h0 : AuxNs2909 (aux_sym_352 (E.aux_sym_81 F.r F.X.aux_sym_1535) F.X.V) :=
      MeasureGaloisNs145.aux_lem_5862 E F.r hdvd F.X.aux_sym_1535 F.X.V h_step_1304
    let f : aux_sym_8728 E.w.D (E.P ^ F.r) × aux_sym_8728 E.w.D F.S.aux_sym_2654 →+ (Unit → aux_sym_8728 E.w.D (E.P ^ F.r)) × aux_sym_8728 E.w.D F.S.aux_sym_2654 :=
      { toFun := fun p => (fun _ => p.1, p.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨(y.1 (), y.2), Prod.ext (funext fun _ => rfl) rfl⟩
    have e : (fun ω => ((fun _ : Unit => E.aux_sym_81 F.r (F.X.X 0) ω), F.X.V ω)) =
        fun ω => f (aux_sym_352 (E.aux_sym_81 F.r F.X.aux_sym_1535) F.X.V ω) := by
      funext ω
      rw [hres ω]
      rfl
    rw [e]
    exact AuxNs2909.comp h0 (aux_lem_30302 f hf)
  have aux_sym_5952 : E.auxDef_4480 (fun _ : Unit => F.X.X 0) := by
    let g : aux_sym_8728 E.w.D (F.S.N 0) →+ (Unit → aux_sym_8728 E.w.D (F.S.N 0)) :=
      { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := fun y => ⟨y (), funext fun _ => rfl⟩
    exact AuxNs2909.comp h_step_54353 (aux_lem_30302 g hg)
  have aux_sym_5417 : Real.log (Fintype.card (aux_sym_8728 E.w.D F.S.aux_sym_2654)) ≤ E.Z ^ 6 := by
    rw [← log_card_eq_lem_20 E F.X.V hV]
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (aux_sym_6881 _) hVn 2
  have aux_sym_3753 : (Fintype.card Unit : ℝ) ≤ E.Z ^ 6 := by
    rw [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ aux_sym_1266
  have hT := h₂ E aux_sym_2947 (ν := Unit) (μ := Unit) F.m (fun _ => E.aux_sym_8338 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => aux_sym_8728 E.w.D F.S.aux_sym_2654) (fun _ => F.X.V) (fun _ => 0) (fun _ => 1) aux_sym_3753 aux_sym_3753
    (fun _ => F.aux_sym_10919) (fun _ => h_step_54353) (fun _ => hV) (fun _ => aux_sym_5417) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [Finset.univ_unique, aux_sym_7945.aux_eq_lem_1467, aux_sym_7945.aux_eq_lem_1467, aux_sym_10020.zero_smul',
    one_smul, aux_sym_10020.aux_sym_3680] at hT
  have h_step_38548 : aux_sym_34 F.X.V (aux_sym_9505 E.w.W F.X.V) := aux_sym_9660 hV.1
  have hm : (F.m : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.aux_sym_2600) F.fld_2145
  have hr : (F.r : ℝ) ≤ E.Z ^ 3 :=
    le_trans (le_trans (by exact_mod_cast F.r_le) F.fld_2145) (le_self_pow₀ aux_sym_1266 (by norm_num))
  have h_step_37827 : aux_sym_2804 (aux_sym_9505 E.w.W F.X.V) ≤ E.Z ^ 6 := hVn.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
  have hpr : ∀ i : Unit, aux_sym_297 (fun ω => (fun _ : Unit => E.aux_sym_81 F.r (F.X.X 0)) i ω ≠
      E.aux_sym_81 F.r ((fun _ : Unit => F.X.X 0) i) ω) ≤ E.sc.τ / 8 := fun _ => by
    have h0 : (fun ω => E.aux_sym_81 F.r (F.X.X 0) ω ≠ E.aux_sym_81 F.r (F.X.X 0) ω) = fun _ => False :=
      funext fun ω => by simp
    show aux_sym_297 (fun ω => E.aux_sym_81 F.r (F.X.X 0) ω ≠ E.aux_sym_81 F.r (F.X.X 0) ω) ≤ E.sc.τ / 8
    rw [h0]
    have hp0 : aux_sym_297 (fun _ : aux_sym_1797 => False) = 0 := by simp [aux_sym_297]
    rw [hp0]
    exact div_nonneg E.sc.aux_sym_3445.le (by norm_num)
  have h := h₁ E aux_sym_4735 (ν := Unit) F.m F.r (fun _ => E.aux_sym_8338 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0)
    (fun _ => E.aux_sym_81 F.r (F.X.X 0)) F.X.V (aux_sym_9505 E.w.W F.X.V) aux_sym_3753 hm hr (fun _ => F.aux_sym_10919) (fun _ => hR)
    (fun _ => F.side 0 (Nat.zero_le _)) aux_sym_5952 h_step_41553 hpr hT h_step_37827 h_step_38548
  have hs : E.finsetDef_88 (fun _ : Unit => E.aux_sym_8338 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0) = F.B := by
    unfold AuxNs3964.finsetDef_88
    rw [Finset.univ_unique, aux_sym_7945.aux_eq_lem_1467]
    rfl
  rwa [hs] at h

end aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6825

end
