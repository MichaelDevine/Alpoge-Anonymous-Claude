module
public import Proofs.Measure.MeasureSubgroupZmod9
public import Proofs.ZMod.ZmodNnrealFinsetLe2
public import Proofs.General.ExpLogSqrtLe19
public import Proofs.Measure.MeasureZmodPrime177
public import Proofs.Measure.MeasureZmodLogLe16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem aux_lem_17950 (Y N' : ℕ) (i : Fin 2) : auxDef_10189 (auxDef_7976 Y N' i) (aux_sym_9859 (finsetDef_12 Y N')) := by
  intro a b hab
  have h0 : a (aux_sym_225 Y 0) = b (aux_sym_225 Y 0) := congrFun hab ⟨aux_sym_225 Y 0, by simp [finsetDef_12]⟩
  have h1 : a (aux_sym_225 N' 1) = b (aux_sym_225 N' 1) := congrFun hab ⟨aux_sym_225 N' 1, by simp [finsetDef_12]⟩
  have h2 : a (aux_sym_225 N' 2) = b (aux_sym_225 N' 2) := congrFun hab ⟨aux_sym_225 N' 2, by simp [finsetDef_12]⟩
  fin_cases i <;> simp [auxDef_7976, auxDef_3995, auxDef_10829, aux_sym_1850, aux_sym_1256.aux_sym_271, h0, h1, h2]

theorem zmod_eventually_exists_of_log_lem (aux_sym_9860 : aux_sym_10109 D) (hw : auxDef_5356) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : NnrealStruct4 t lam e S k i₀ n om) {Y N' : ℕ} {δ ζ : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (aux_sym_5173 : Y ≤ p)
    (hQ : p ^ (n + 1) ≤ Y * N') (h_step_13302 : p ^ n ≤ N') (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S)
    (hnp : n * Real.log p ≤ S) (aux_sym_5417 : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) (ht : 1 ≤ t) (aux_sym_2871 : 0 < AuxNs4950.aux_decl_114 Y S) (h_step_55150 : AuxNs4950.aux_decl_114 Y S ≤ Y)
    (aux_sym_4677 : (p : ℝ) - Y ≤ ζ * AuxNs4950.aux_decl_114 Y S) (hζ : ζ ≤ 1) (aux_sym_4691 : 0 ≤ ζ)
    (aux_sym_3941 : 4 * AuxNs4950.aux_decl_114 Y S + k ≤ p) (aux_sym_9068 : 3 ≤ k) (aux_sym_7550 : k * t ≤ p)
    (hτ : AuxNs4950.aux_decl_515 p n N' ≤ 1 / 8) (h_step_20004 : AuxNs4950.auxDef_10820 S p n Y N' ≤ 1) (aux_sym_6897 : AuxNs4950.aux_decl_786 S p n N' ≤ δ ^ 2 / 4)
    (aux_sym_6355 : δ ^ 2 / 4 + 2 * AuxNs4950.logSqrtDef_3 S p n Y N' + AuxNs4950.aux_decl_880 S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1)
    (aux_sym_6035 : 0 < δ) :
    ∃ h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n), AuxNs1163 (AuxNs4950.aux_decl_515 p n N') ![h_step_36706, h_step_26997] (auxDef_7976 Y N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I)],
        Nonempty (AuxNs6371 aux_sym_9860 n h_step_36706 h_step_26997 t lam e S k i₀ om (finsetDef_12 Y N') (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I)
          Y N' (AuxNs4950.aux_decl_114 Y S) (AuxNs4950.aux_decl_880 S k) (1 / k) δ S (AuxNs4950.logSqrtDef_3 S p n Y N') (δ ^ 2 / 4) ζ) := by
  have hp : p.Prime := Fact.out
  have hm : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  obtain ⟨E₁, E₂, hU, hi, h₁, h₂⟩ := zmod_le_lem_15 (m := p ^ n) hY hN hm h_step_13302
  have e₀ : 2 * ((p ^ n : ℕ) : ℝ) / N' = AuxNs4950.aux_decl_515 p n N' := by simp [AuxNs4950.aux_decl_515]
  rw [e₀] at h₁ h₂
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_step_42043 : 0 ≤ AuxNs4950.aux_decl_880 S k := by unfold AuxNs4950.aux_decl_880; positivity
  have aux_sym_1041 : AuxNs1163 (AuxNs4950.aux_decl_515 p n N') ![E₁, E₂] (auxDef_7976 Y N') := by
    refine ⟨?_, ?_⟩
    · have e : (fun o (α : Fin 2) => (![E₁, E₂] : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) α o) = fun o => ![E₁ o, E₂ o] := by
        funext o α
        fin_cases α <;> rfl
      rw [e]
      exact AuxNs1555.of_zmod_lem_192 hU
    · intro α
      fin_cases α
      · exact h₁
      · exact h₂
  refine ⟨E₁, E₂, aux_sym_1041, ?_⟩
  have h_step_32633 : ∀ i, DependsOn (auxDef_7976 Y N' i) ((finsetDef_12 Y N' : Finset aux_sym_247) : Set aux_sym_247) := fun i =>
    aux_sym_1069.aux_lem_12682 (aux_sym_1069.of_finset_lem_354 _) (aux_lem_17950 Y N' i)
  have h_step_2350 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_step_36042 := log_sqrt_of_zmod_lem_2 aux_sym_9860 h_step_32633 aux_sym_1041 hτ h_step_2350
  have hHN : zmodNnrealFinsetDef_9 aux_sym_9860 n (finsetDef_12 Y N') ![E₁, E₂] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_step_36042 a c ha hc ha' hc' v).mono aux_sym_6897
  obtain ⟨h_step_29166, aux_sym_6924, -⟩ := log_sqrt_le_lem_35 W hY hN
  have h_step_33908 : aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 (finsetDef_12 Y N'))) + 1 ≤ S := by linarith
  have aux_sym_2575 : ∀ v : ℤ, aux_sym_2804 (aux_sym_9505 W (auxDef_13368 Y N' v)) ≤ S := fun v => by
    have := aux_sym_6924 v
    linarith
  have h_step_45108 : 0 ≤ AuxNs4950.auxDef_10820 S p n Y N' := by unfold AuxNs4950.auxDef_10820 AuxNs4950.aux_decl_515; positivity
  have edges : ∀ v : ℤ, |v| ≤ AuxNs4950.aux_decl_114 Y S → |v + p - Y| ≤ 2 * AuxNs4950.aux_decl_114 Y S →
      Nonempty (AuxNs5255 W n v E₁ E₂ (finsetDef_12 Y N') (auxDef_13368 Y N' v) (auxDef_13368 Y N' (v + p))
        (AuxNs4950.logSqrtDef_3 S p n Y N')) := by
    intro v aux_sym_6589 hv'
    obtain ⟨L⟩ := nonempty_of_zmod_prime_lem (H' := AuxNs4950.aux_decl_114 Y S) hY hN aux_sym_5173 aux_sym_6589 hv' hQ hU hi h₁ h₂
    exact AuxNs5480.log_nonempty_of_zmod_lem hY hN aux_sym_5173 aux_sym_6589 hv' h_step_55150 hQ hU h_step_45108 h_step_20004 L W
  have h_step_8109 : (zmodFinsetDef_16 p (AuxNs4950.aux_decl_114 Y S) k).card = k := by
    classical
    unfold zmodFinsetDef_16
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact AuxNs5259.card_eq_lem_19 (by omega)
  have h_step_23905 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := card_nonempty_of_zmod_log_lem aux_sym_9860 hw h hU (N' := zmodFinsetDef_16 p (AuxNs4950.aux_decl_114 Y S) k) (by omega) h_step_23905 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((zmodFinsetDef_16 p (AuxNs4950.aux_decl_114 Y S) k).card : ℝ)⁻¹ + 1 / k) = AuxNs4950.aux_decl_880 S k := by
    rw [h_step_8109]
    simp [AuxNs4950.aux_decl_880, one_div]
  rw [eT] at T
  have aux_sym_5513 : 1 / (k : ℝ) ≤ AuxNs4950.aux_decl_880 S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 aux_sym_6142.le
    simp only [AuxNs4950.aux_decl_880, one_div]
    nlinarith
  have aux_sym_398 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I)
        (aux_decl_921 (aux_sym_9859 (finsetDef_12 Y N')) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) E₁ E₂
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W (finsetDef_12 Y N')))
        (aux_decl_921 (aux_sym_9859 (finsetDef_12 Y N')) (aux_decl_921 (aux_sym_9859 (finsetDef_12 Y N')) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n)
          (nnrealDef_130 t lam e om n) E₁ E₂ (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W (finsetDef_12 Y N'))) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.eventually_filter_le_lem_116 (aux_sym_1069.of_finset_lem_390 _) _ (by positivity)
  filter_upwards [aux_sym_398] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      aux_sym_4795 := hU
      T := T
      aux_sym_5513 := aux_sym_5513
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      aux_sym_4066 := h_step_33908
      aux_sym_2575 := aux_sym_2575
      ht := ht
      hH := hHN
      edges := edges
      aux_sym_5173 := aux_sym_5173
      aux_sym_4677 := aux_sym_4677
      hζ := hζ
      aux_sym_3941 := aux_sym_3941
      aux_sym_9068 := aux_sym_9068
      aux_sym_7550 := aux_sym_7550
      hG := fun g hg => hg.1
      hpr := hI
      hη := by unfold AuxNs4950.logSqrtDef_3; positivity
      aux_sym_6897 := by positivity
      aux_sym_6355 := aux_sym_6355
      hδ1 := hδ1
      aux_sym_6035 := aux_sym_6035.le
      aux_sym_6898 := h_step_23905.le
      aux_sym_4691 := aux_sym_4691
      aux_sym_2871 := aux_sym_2871 }

end aux_sym_9833
