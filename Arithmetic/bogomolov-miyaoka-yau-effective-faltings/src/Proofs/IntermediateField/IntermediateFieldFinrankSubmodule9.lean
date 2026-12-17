import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Galois.GaloisIntermediateFieldSubmoduleMem

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField AuxNs5801
open scoped NNReal

theorem aux_lem_3054 : auxDef_3689 := by
  intro hA h_step_26205 h_step_5210 h_step_15261 h_step_23787
  unfold finrankSubmoduleDef_8 algHomNnrealDef_9
  intro L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  obtain ⟨h_step_48618, h_step_47998, h_step_40226, h_step_18088, h_step_21624, h_step_43331⟩ := h_step_15261 L Ω t hB N σ V V' r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have h_step_32982 : AuxNs46 (auxDef_11864 N σ) := (h_step_26205 L Ω t hB N).1 σ hT.aux_sym_8187
  obtain ⟨N', hNN', -, hG⟩ := hM.level N ∅
  obtain ⟨h_step_30644, h_step_45054⟩ := h_step_43331 N' hNN' hG
  have hσ : ∀ c ∈ N.1, σ c ∈ N'.1 := fun c hc => mem_of_galois_alg_hom_lem hNN' hG σ hc
  have hloc := h_step_23787 L Ω t hB N σ V V' r j ν ν' e hT
  have aux_sym_3815 := hA.degree L Ω t hB (V × V') V V
  have aux_sym_5796 := hA.degree L Ω t hB V V' V
  have h_step_52418 := hA.degree L Ω t hB V' V V
  have hμ : AuxNs1126 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) ∧
      aux_sym_2348 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) =
        aux_sym_2348 ν (.span Ω (Set.range e)) + aux_sym_2348 ν' (.span Ω (Set.range (j ∘ e))) :=
    aux_sym_5796.prod ν ν' _ _ hT.fld_761 h_step_47998
  have hP : AuxNs1126 (aux_sym_1470 N σ j ν ν' e) (both Ω j e) := by
    refine ⟨fun b => (hloc b).2.1, N', r + r, auxDef_7006 j e, submodule_eq_lem_37 j e,
      of_submodule_lin_indep_lem_3 hNN' hσ hT.aux_sym_1933 hT.ind h_step_48618 h_step_30644 h_step_45054 fun b => (hloc b).1, ?_⟩
    obtain ⟨-, -, -, h₁⟩ := aux_sym_5796.basis ν r e hT.fld_761 hT.ind
    obtain ⟨-, -, -, h₂⟩ := h_step_52418.basis ν' r (j ∘ e) h_step_47998 h_step_48618
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (hM.both _ _ h₁ h₂) h_step_32982.2
    refine ⟨c, hc, fun b hb => ?_⟩
    obtain ⟨⟨hb₁, hb₂⟩, h_step_49465⟩ := hp b hb
    refine (of_valuation_nnreal_lem_6 hb₁ hb₂).congr fun p hp => ?_
    rw [submodule_eq_lem_37] at hp
    obtain ⟨-, -, -, hle⟩ := hloc b
    refine le_antisymm (hle p hp).1 ?_
    have h := (hle p hp).2
    rw [h_step_49465, neg_zero, Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have h_step_31071 : (fun b => drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (aux_sym_1470 N σ j ν ν' e b) (both Ω j e)) =
      fun b => (r : ℝ) * auxDef_11864 N σ b := funext fun b => (hloc b).2.2.1
  have aux_sym_4595 : aux_sym_181 (fun b => (r : ℝ) * auxDef_11864 N σ b) = r * aux_sym_181 (auxDef_11864 N σ) :=
    hM.fld_1035.smul (r : ℝ) _ h_step_32982
  have hde := (aux_sym_3815.drop_eq _ _ _ hμ.1 hP).2
  rw [h_step_31071] at hde
  refine ⟨hP, by linarith [hμ.2], ?_⟩
  intro J aux_sym_5952 a ha
  have h_step_18341 := aux_sym_3815.sub _ _ J hμ.1 aux_sym_5952
  have h_step_11957 := aux_sym_3815.drop_eq _ _ J h_step_18341 (aux_sym_3815.sub _ _ J hP aux_sym_5952)
  have hfb := finrank_eq_of_lin_indep_lem_3 hT.ind h_step_48618
  have aux_sym_2202 : ∀ b, ((finrank Ω J : ℝ) - r) * auxDef_11864 N σ b ≤
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (aux_sym_1470 N σ j ν ν' e b) J := by
    intro b
    obtain ⟨-, h_step_6662, hdb, hle⟩ := hloc b
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-auxDef_11864 N σ b) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos, hc]
      exact Real.exp_pos _
    have hlg : aux_sym_6360 c = auxDef_11864 N σ b := by simp only [aux_sym_6360, hc, Real.log_exp, neg_neg]
    have hcle : ∀ p ∈ both Ω j e, c * aux_sym_1470 N σ j ν ν' e b p ≤ ν b p.1 ⊔ ν' b p.2 := fun p hp => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hc]
      exact (hle p hp).2
    have hds := (hA.norm Ω (V × V') V b.1).nnreal_fld (fun p : V × V' => ν b p.1 ⊔ ν' b p.2)
      (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) J c (hμ.1.1 b) h_step_6662 aux_sym_5952 hc0 hcle
    rw [hdb, hfb, hlg] at hds
    push_cast at hds
    have he1 : ((finrank Ω J : ℝ) - r) * auxDef_11864 N σ b =
        r * auxDef_11864 N σ b - ((r : ℝ) + r - finrank Ω J) * auxDef_11864 N σ b := by ring
    rw [he1]
    exact hds
  have aux_sym_9897 : AuxNs46 fun b => ((finrank Ω J : ℝ) - r) * auxDef_11864 N σ b :=
    AuxNs46.map₂ hM.both (fun x _ => ((finrank Ω J : ℝ) - r) * x) (by simp) h_step_32982 h_step_32982
  have hmono := hM.fld_1035.mono hM.both aux_sym_9897 h_step_11957.1 aux_sym_2202
  have h_step_40036 : aux_sym_181 (fun b => ((finrank Ω J : ℝ) - r) * auxDef_11864 N σ b) =
      ((finrank Ω J : ℝ) - r) * aux_sym_181 (auxDef_11864 N σ) :=
    hM.fld_1035.smul _ _ h_step_32982
  have h_step_26491 := (h_step_5210 L Ω t hB (V × V') _ J h_step_18341).2.2.1 a fun p hp hp0 => by
    have hpb : p ∈ (Submodule.span Ω (Set.range e)).prod (Submodule.span Ω (Set.range (j ∘ e))) := aux_sym_5952 hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_prod.mp hpb
    have h_step_32383 := (aux_sym_3815.line _ _ p hμ.1 (aux_sym_5952 hp) hp0).1
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      have hw : j.symm p.2 ∈ Submodule.span Ω (Set.range e) :=
        (h_step_18088 _).mpr (by rwa [AddEquiv.apply_symm_apply])
      have hw0 : j.symm p.2 ≠ 0 := fun h => h2 (by simpa using congrArg j h)
      have aux_sym_6589 := h_step_21624 _ hw hw0
      rw [AddEquiv.apply_symm_apply] at aux_sym_6589
      have aux_sym_7560 := (h_step_52418.line ν' _ p.2 h_step_47998 hp2 h2).1
      have hm := hM.fld_1035.mono hM.both h_step_32383 aux_sym_7560 fun b =>
        aux_sym_6850 (lt_of_valuation_submodule_lem (h_step_47998.1 b) hp2 h2) le_sup_right
      exact hm.trans (aux_sym_6589.le.trans (ha _ hw hw0))
    · have aux_sym_2961 := (aux_sym_5796.line ν _ p.1 hT.fld_761 hp1 h1).1
      have hm := hM.fld_1035.mono hM.both h_step_32383 aux_sym_2961 fun b =>
        aux_sym_6850 (lt_of_valuation_submodule_lem (hT.fld_761.1 b) hp1 h1) le_sup_left
      exact hm.trans (ha _ hp1 h1)
  linarith [h_step_11957.2]

end aux_sym_5167.AuxNs6291.Pair
