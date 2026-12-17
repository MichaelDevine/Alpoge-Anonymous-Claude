module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe271
public import Proofs.NumberField.NumberFieldZmodFinsetEq2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe27
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.Measure.MeasureGaloisNumberFieldLe53
public import Proofs.Measure.MeasureGaloisNumberField216
public import Proofs.Measure.MeasureGaloisNumberFieldLe197
public import Proofs.Measure.MeasureGaloisNumberFieldLe8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1137
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9117 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (f : AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs423 m r f →
      E.distDef_7 m r (E.Z ^ k)⁻¹ (E.aux_sym_205 f) := by
  intro k
  obtain ⟨k', c₁, h_step_46538⟩ := AuxNs3964.aux_sym_4734 (L := L) 3 k
  obtain ⟨c₂, cF, hIp⟩ := AuxNs1752.aux_le_lem_2987 hH k'
  obtain ⟨c₃, h_step_2275⟩ := AuxNs1752.dist_sqrt_le_lem_2 (L := L) k'
  obtain ⟨c₄, hB⟩ := AuxNs1752.aux_le_lem_598 (L := L) cF
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r f h1 h_step_38147 hmn hr hch => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hδ : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos aux_sym_1266) _)
  obtain ⟨F, hF, rfl⟩ := hch
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · intro _ X H _
    have h0 : E.aux_sym_205 (F 0) = 0 := by
      rw [hF.1]
      funext τ j μ
      simp [AuxNs3964.aux_sym_205]
    simp only [h0, AuxNs3964.aux_sym_74, E.ℛ.zero, dist_self]
    exact hδ.le
  · obtain ⟨K⟩ := hB E h_step_27359 m r F h1 h_step_38147 hmn hr1 hr hF
    have hn : K.G.n = r := K.n_eq
    have h_step_25315 : r ≤ ⌈E.Z ^ 5⌉₊ := by
      have h_step_18467 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
      exact_mod_cast (hr.trans h_step_18467).trans (Nat.le_ceil _)
    set A : Fin 2 → aux_sym_1797 → aux_sym_8728 E.w.D E.top := fun j ω =>
      zmodDef_268 (E.w.aux_decl_33 1) E.top (E.w.algHomDef_175 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (K.H j) ω) with hA
    have h_step_16059 : ∀ j : Fin 2, AuxNs2909 fun ω => (K.Ê ω, K.H j ω) := by
      intro j
      have hU := K.aux_sym_4795
      fin_cases j
      · exact aux_sym_1069.aux_sym_9113 (E' := fun ω => (K.H 1 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (aux_sym_1069.aux_lem_17925 hU
            { toFun := fun x => ((x.1, x.2.1), x.2.2), invFun := fun y => (y.1.1, y.1.2, y.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
      · exact aux_sym_1069.aux_sym_9113 (E' := fun ω => (K.H 0 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (aux_sym_1069.aux_lem_17925 hU
            { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)),
              invFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hD : ∀ j : Fin 2, AuxNs2909 (A j) ∧ ∀ ω, E.w.algHomDef_175 1 (A j) ω =
        E.w.algHomDef_175 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (K.H j) ω :=
      fun j => AuxNs1752.aux_lem_16860 E h_step_25315 K.Ê (K.H j) (h_step_16059 j)
    have h_step_30175 : ∀ j : Fin 2, aux_sym_297 (fun ω => E.w.algHomDef_175 1 (A j) ω ≠
        E.w.algHomDef_175 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (K.H j) ω) ≤ E.sc.τ / 4 := by
      intro j
      have aux_sym_398 : (fun ω => E.w.algHomDef_175 1 (A j) ω ≠
          E.w.algHomDef_175 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (K.H j) ω) = fun _ => False :=
        funext fun ω => by simp [(hD j).2 ω]
      have h0 : aux_sym_297 (fun _ : aux_sym_1797 => False) = 0 := by simp [aux_sym_297]
      rw [aux_sym_398, h0]
      exact div_nonneg E.sc.aux_sym_3445.le (by norm_num)
    have hip : ∀ j : Fin 2, aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r)) - (E.Z ^ k')⁻¹ ≤
        aux_sym_6129 (E.S.aux_sym_27 (AuxNs316.finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) (E.aux_sym_74 (E.aux_sym_205 (F r)) E.top (A j)) := by
      intro j
      refine hIp E h_step_26162 m r F h1 h_step_38147 hmn hr1 hr hF cF le_rfl K j (A j) (hD j).1 ?_
      have e : (fun ω => E.w.algHomDef_175 1 (A j) ω ≠
          E.w.algHomDef_175 1 (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) ω) =
          fun ω => E.w.algHomDef_175 1 (aux_decl_574 (K.g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) ω ≠
            E.w.algHomDef_175 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (K.H j) ω := by
        funext ω
        rw [(hD j).2 ω, ne_comm]
      rw [e]
      exact K.agree j
    have hpre : ∀ s ≤ r, E.AuxNs232 m s F := fun s hs =>
      ⟨hF.1, fun i hi => hF.2.1 i (lt_of_lt_of_le hi hs), fun i hi => hF.2.2 i (le_trans hi hs)⟩
    have h_step_23016 : ∀ s ≤ r, aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_205 (F s)) := fun s hs => aux_lem_30752 E ⟨F, hpre s hs, rfl⟩
    have h_step_20527 : ∀ i : {k : Fin K.G.n // 1 ≤ k.1}, E.AuxNs2627 m (K.C.aux_sym_8338 (K.G.n - i.1.1)) (K.G.aux_sym_10933 i.1.1) := by
      intro i
      refine ⟨h1, hmn, h_step_38147, ?_, (K.adm i.1.1 i.1.2).1⟩
      rw [K.fld_2869 _ (Nat.sub_le _ _)]
      exact h_step_23016 _ (le_trans (Nat.sub_le _ _) hn.le)
    have hcard : (Fintype.card {k : Fin K.G.n // 1 ≤ k.1} : ℝ) ≤ E.Z ^ 3 := by
      refine le_trans ?_ hr
      have hc := Fintype.card_subtype_le (fun k : Fin K.G.n => 1 ≤ k.1)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc.trans hn.le
    exact h_step_46538 E h_step_20940 m r (E.aux_sym_205 (F r)) (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.aux_sym_8338 (K.G.n - i.1.1))
      (fun i => K.G.aux_sym_10933 i.1.1) (fun i => K.G.X i.1.1) K.Ê (K.H 0) (K.H 1) (A 0) (A 1)
      (E.S.aux_sym_27 (AuxNs316.finsetDef_332 E.ℛ K.G K.C.aux_sym_8338)) hcard h1 h_step_38147 hmn (h_step_23016 r le_rfl) hr h_step_20527 K.aux_sym_4795 (hD 0).1 (hD 1).1
      (h_step_30175 0) (h_step_30175 1) (h_step_2275 E h_step_29921 m r F h1 h_step_38147 hmn hr1 hr hF cF K) (hip 0) (hip 1)

end aux_sym_10207.AuxNs1137

end
