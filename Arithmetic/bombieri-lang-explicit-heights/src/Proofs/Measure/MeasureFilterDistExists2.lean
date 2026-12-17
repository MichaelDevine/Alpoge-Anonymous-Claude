module

public import Proofs.Measure.MeasureIntegrableIntegralEq20
import Proofs.Measure.MeasureIntegrableIntegralLe8
import Proofs.Finset.FinsetIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

theorem Loc.aux_lem_3492 {Z : aux_sym_1797 → Γ} (h : Loc Z) : ∃ I, aux_sym_384.aux_sym_7508 (Setoid.ker Z) I :=
  h.imp fun _ => iff_of_finset_lem_54.1
theorem aux_le_lem_491 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem aux_eq_lem_16368 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : Setoid.ker (aux_sym_352 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem eq_of_finset_lem_335 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : aux_sym_384.aux_sym_7508 (Setoid.ker Z) I) : aux_sym_6188 I (Setoid.ker Z) = H Z :=
  (eq_of_finset_lem_281 (iff_of_finset_lem_54.2 h)).symm
theorem aux_eq_lem_8788 (g : auxDef_4947) {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : g • W.F x = W.F (x.move g.1) := W.aux_eq_lem_11722 g h

theorem aux_lem_15041 {Z : aux_sym_1797 → Γ} (h : Loc Z) : (aux_sym_1917.F (Setoid.ker Z)).AuxNs392 := h.aux_lem_3492.imp fun _ => aux_sym_1917.aux_lem_28911
theorem aux_sym_7913 (g : auxDef_4947) {Z : aux_sym_1797 → Γ} (h : Loc Z) : g • aux_sym_9505 W Z = aux_sym_9505 W (aux_decl_574 g Z) := by
  rw [aux_sym_9505, aux_sym_9505, aux_eq_lem_8788 g (aux_lem_15041 h), aux_sym_1917.aux_eq_lem_14042, aux_eq_lem_11065]
theorem aux_eq_lem_12077 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z Z') (h' : auxDef_10189 Z' Z) : aux_sym_9505 W Z = aux_sym_9505 W Z' := by
  rw [aux_sym_9505, aux_sym_9505, le_antisymm (aux_le_lem_491 h') (aux_le_lem_491 h)]
theorem aux_sym_9660 {Z : aux_sym_1797 → Γ} (h : Loc Z) : aux_sym_34 Z (aux_sym_9505 W Z) := fun g hg => by rw [aux_sym_7913 g h, hg]
theorem aux_lem_13833 [Fintype Γ] : Eqv (aux_sym_9505 W : (aux_sym_1797 → Γ) → W.M.F) := fun g _ hE => aux_sym_7913 g hE.1
theorem aux_eq_zero_lem_579 (c : Γ) : aux_sym_9505 W (fun _ => c) = 0 := by
  rw [aux_sym_9505, show Setoid.ker (fun _ : aux_sym_1797 => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.aux_sym_7334
private theorem norm_eq_lem_100 {Z : aux_sym_1797 → Γ} (h : Loc Z) : (aux_sym_1917.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.aux_lem_3492
  rw [(aux_sym_1917.aux_lem_28911 hI).norm_eq_lem_3, (aux_sym_1917.aux_eq_lem_10505 hI le_rfl).2, eq_of_finset_lem_335 hI]
theorem aux_eq_lem_12151 {Z : aux_sym_1797 → Γ} (h : Loc Z) : (aux_sym_9505 W Z).aux_decl_3 = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (aux_sym_1917.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [aux_sym_9505, aux_sym_3844.aux_eq_lem_4150, W.aux_eq_lem_13720 (aux_lem_15041 h), auxDef_3573, ← norm_eq_lem_100 h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem aux_eq_lem_12804 {Z : aux_sym_1797 → Γ} (h : Loc Z) : aux_sym_2804 (aux_sym_9505 W Z) ^ 2 = H Z := by
  rw [aux_sym_9505, (W.aux_eq_zero_lem_665 (aux_lem_15041 h)).2, norm_eq_lem_100 h]
theorem aux_eq_lem_981 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) :
    aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9505 W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.aux_lem_3492
  have chain := aux_sym_1917.aux_eq_lem_10505 hI (aux_le_lem_491 h')
  rw [aux_sym_9505, aux_sym_9505, W.eq_of_finset_lem_213 chain.1, chain.2, eq_of_finset_lem_335 (hI.trans (aux_le_lem_491 h'))]
theorem dist_eq_lem_110 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ^ 2 = H Z - H Z' := by
  rw [dist_lem, aux_eq_lem_12804 h, aux_eq_lem_12804 (h.aux_decl_1006 h'), aux_eq_lem_981 h h']
  ring
theorem dist_le_lem_249 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ √(H (aux_sym_352 Z Z') - H Z') + √(H (aux_sym_352 Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.aux_sym_352 h').aux_lem_3492
  have h₁ : aux_sym_384.aux_sym_7508 (Setoid.ker Z) I := hI.trans ((aux_eq_lem_16368 Z Z').le.trans inf_le_left)
  have h₂ : aux_sym_384.aux_sym_7508 (Setoid.ker Z') I := hI.trans ((aux_eq_lem_16368 Z Z').le.trans inf_le_right)
  rw [← eq_of_finset_lem_335 hI, ← eq_of_finset_lem_335 h₁, ← eq_of_finset_lem_335 h₂, aux_eq_lem_16368]
  exact W.dist_le_lem_59 h₁ h₂
theorem aux_sym_9780 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') :
    aux_sym_9505 W (aux_sym_352 Z Z') = aux_sym_9505 W Z ⊞₂ aux_sym_9505 W Z' ∧ aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9505 W Z') = 0 := by
  have loc := h.1.aux_sym_352 h.2.1
  obtain ⟨I, hI⟩ := loc.aux_lem_3492
  have h₁ : aux_sym_384.aux_sym_7508 (Setoid.ker Z) I := hI.trans ((aux_eq_lem_16368 Z Z').le.trans inf_le_left)
  have h₂ : aux_sym_384.aux_sym_7508 (Setoid.ker Z') I := hI.trans ((aux_eq_lem_16368 Z Z').le.trans inf_le_right)
  have aux_sym_8686 : aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9505 W Z') = 0 := by
    have sq : dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ^ 2 = _ := W.dist_eq_of_finset_lem_3 h₁ h₂
      (.inr (.inr (by rw [← aux_eq_lem_16368, eq_of_finset_lem_335 hI, eq_of_finset_lem_335 h₁, eq_of_finset_lem_335 h₂, h.H])))
    rw [← aux_eq_lem_16368, eq_of_finset_lem_335 hI, eq_of_finset_lem_335 h₁, eq_of_finset_lem_335 h₂, h.H, dist_lem, aux_eq_lem_12804 h.1, aux_eq_lem_12804 h.2.1] at sq
    linarith
  have sum : aux_sym_2804 (aux_sym_9505 W Z ⊞₂ aux_sym_9505 W Z') ^ 2 = H Z + H Z' := by
    rw [aux_eq_lem_15214, aux_eq_lem_12804 h.1, aux_eq_lem_12804 h.2.1, aux_sym_8686, mul_zero, add_zero]
  refine ⟨aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 ?_) ?_, aux_sym_8686⟩
  · rw [sum, aux_eq_lem_12804 loc, h.H]
  · rw [sum, aux_eq_lem_981 loc fun _ _ e => congrArg Prod.fst e, aux_eq_lem_981 loc fun _ _ e => congrArg Prod.snd e]

theorem aux_eq_lem_2011 (g : auxDef_4947) (y : W.M.F) : (g • y).aux_decl_3 = y.aux_decl_3 ∧ (g • y).aux_sym_181 = y.aux_sym_181 :=
  ⟨aux_sym_6440.aux_eq_lem_5424 _ (W.fld_1840 g Unit) (W.act.hom g).aux_eq_lem_15408 y, W.aux_eq_lem_14757 g y⟩
theorem aux_lem_9745 (g : auxDef_4947) {n n' y : W.M.F} (h : aux_sym_6440.AuxNs5301 n n' y) : aux_sym_6440.AuxNs5301 (g • n) (g • n') (g • y) := fun a => by
  have ind : aux_sym_6440.aux_sym_294 ((g • y).step a) = g • aux_sym_6440.aux_sym_294 (y.step a) :=
    (aux_sym_6440.aux_eq_lem_1166 _ (W.fld_1840 g Unit) (W.act.hom g).aux_eq_lem_15408 _).symm
  rw [aux_sym_6440.AuxNs6352, ind, aux_sym_5245, aux_sym_5245]
  exact h a
theorem aux_lem_5979 (g : auxDef_4947) {n n' : W.M.F} (h : aux_sym_6440.aux_sym_9799 n n') : aux_sym_6440.aux_sym_9799 (g • n) (g • n') := by
  rw [aux_sym_6440.aux_sym_9799, ← aux_sym_5795, h, aux_sym_9332]

end aux_sym_4249.aux_sym_1256
