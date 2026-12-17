module

public import Proofs.Measure.MeasureIntegrableIntegralEq68
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Finset.FinsetIff3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

theorem Loc.aux_lem_3492 {Z : aux_sym_1797 → Γ} (h : Loc Z) : ∃ I, aux_sym_384.aux_sym_7508 (Setoid.ker Z) I :=
  h.imp fun _ => iff_of_finset_lem_54.mp

theorem aux_le_lem_491 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem aux_eq_lem_16368 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) :
    Setoid.ker (aux_sym_352 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem eq_of_finset_lem_335 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : aux_sym_384.aux_sym_7508 (Setoid.ker Z) I) :
    aux_sym_6188 I (Setoid.ker Z) = H Z := (eq_of_finset_lem_281 (iff_of_finset_lem_54.mpr h)).symm

theorem aux_eq_lem_8788 (g : auxDef_4947) {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : g • W.F x = W.F (x.move g.1) :=
  AuxStruct53.aux_eq_lem_11722 _ g h

theorem aux_lem_15041 {Z : aux_sym_1797 → Γ} (h : Loc Z) : (aux_sym_1917.F (Setoid.ker Z)).AuxNs392 :=
  (Loc.aux_lem_3492 h).imp fun _ => aux_sym_1917.aux_lem_28911

theorem aux_sym_7913 (g : auxDef_4947) {Z : aux_sym_1797 → Γ} (h : Loc Z) : g • aux_sym_9505 W Z = aux_sym_9505 W (aux_decl_574 g Z) := by
  rw [aux_sym_9505, aux_sym_9505, aux_eq_lem_8788 g (aux_lem_15041 h), aux_sym_1917.aux_eq_lem_14042, aux_eq_lem_11065]

theorem aux_eq_lem_12077 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z Z') (h' : auxDef_10189 Z' Z) :
    aux_sym_9505 W Z = aux_sym_9505 W Z' := by rw [aux_sym_9505, aux_sym_9505, le_antisymm (aux_le_lem_491 h') (aux_le_lem_491 h)]

theorem aux_sym_9660 {Z : aux_sym_1797 → Γ} (h : Loc Z) : aux_sym_34 Z (aux_sym_9505 W Z) := fun g hg => by rw [aux_sym_7913 g h, hg]

theorem aux_lem_13833 [Fintype Γ] : Eqv (aux_sym_9505 W : (aux_sym_1797 → Γ) → W.M.F) := fun g _ hE => aux_sym_7913 g hE.1

theorem aux_eq_zero_lem_579 (c : Γ) : aux_sym_9505 W (fun _ => c) = 0 := by
  rw [aux_sym_9505, show Setoid.ker (fun _ : aux_sym_1797 => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.aux_sym_7334

theorem aux_eq_lem_981 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) :
    aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9505 W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.aux_lem_3492 h
  obtain ⟨hc, hi⟩ := aux_sym_1917.aux_eq_lem_10505 hI (aux_le_lem_491 h')
  rw [aux_sym_9505, aux_sym_9505, W.eq_of_finset_lem_213 hc, hi, eq_of_finset_lem_335 (le_trans hI (aux_le_lem_491 h'))]

theorem aux_eq_lem_12804 {Z : aux_sym_1797 → Γ} (h : Loc Z) : aux_sym_2804 (aux_sym_9505 W Z) ^ 2 = H Z :=
  (aux_sym_10020.aux_sym_2604 _).symm.trans (aux_eq_lem_981 h fun _ _ e => e)

private theorem aux_lem_32893 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, aux_sym_384.aux_sym_7508 (Setoid.ker Z) I ∧ aux_sym_384.aux_sym_7508 (Setoid.ker Z') I ∧
      aux_sym_384.aux_sym_7508 (Setoid.ker (aux_sym_352 Z Z')) I :=
  (Loc.aux_lem_3492 (h.aux_sym_352 h')).imp fun _ hI =>
    ⟨le_trans hI (aux_le_lem_491 (aux_sym_1069.aux_sym_10186 Z Z')),
      le_trans hI (aux_le_lem_491 (aux_sym_1069.aux_sym_2975 Z Z')), hI⟩

theorem aux_eq_lem_12151 {Z : aux_sym_1797 → Γ} (h : Loc Z) :
    (aux_sym_9505 W Z).aux_decl_3 = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
  show _ = aux_sym_3844.aux_sym_6360 _
  rw [← aux_eq_lem_12804 (W := W) h, aux_sym_9505, (W.aux_eq_zero_lem_665 (aux_lem_15041 h)).2, W.aux_eq_lem_13720 (aux_lem_15041 h), auxDef_3573,
    show {z : ℝ | a ≤ (aux_sym_1917.F (Setoid.ker Z)).norm * z} =
      ((aux_sym_1917.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]

theorem dist_eq_lem_110 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ^ 2 = H Z - H Z' := by
  have hip := aux_eq_lem_981 (W := W) h h'
  unfold aux_sym_10020.aux_sym_6129 at hip; rw [aux_eq_lem_12804 h, aux_eq_lem_12804 (h.aux_decl_1006 h')] at hip; linarith

theorem dist_le_lem_249 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ √(H (aux_sym_352 Z Z') - H Z') + √(H (aux_sym_352 Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := aux_lem_32893 h h'
  have e := W.dist_le_lem_59 h₁ h₂
  rwa [← aux_eq_lem_16368, eq_of_finset_lem_335 h₁, eq_of_finset_lem_335 h₂, eq_of_finset_lem_335 h₃] at e

theorem aux_sym_9780 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') :
    aux_sym_9505 W (aux_sym_352 Z Z') = aux_sym_9505 W Z ⊞₂ aux_sym_9505 W Z' ∧ aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9505 W Z') = 0 := by
  have hp := h.1.aux_sym_352 h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := aux_lem_32893 h.1 h.2.1
  have hs := W.dist_eq_of_finset_lem_3 h₁ h₂
  rw [← aux_eq_lem_16368, eq_of_finset_lem_335 h₁, eq_of_finset_lem_335 h₂, eq_of_finset_lem_335 h₃, h.H] at hs
  have h_step_6597 : aux_sym_10020.aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9505 W Z') = 0 := by
    unfold aux_sym_10020.aux_sym_6129; rw [aux_eq_lem_12804 h.1, aux_eq_lem_12804 h.2.1, aux_sym_9505, aux_sym_9505, hs (Or.inr (Or.inr rfl))]; ring
  have hb := aux_sym_10020.aux_eq_lem_15214 (aux_sym_9505 W Z) (aux_sym_9505 W Z')
  rw [h_step_6597, aux_eq_lem_12804 h.1, aux_eq_lem_12804 h.2.1] at hb
  refine ⟨aux_sym_10020.aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _)).1
    (by rw [aux_eq_lem_12804 hp, h.H, hb]; linarith)) ?_, h_step_6597⟩
  rw [hb, aux_eq_lem_981 hp (aux_sym_1069.aux_sym_10186 Z Z'),
    aux_eq_lem_981 hp (aux_sym_1069.aux_sym_2975 Z Z')]
  linarith

theorem aux_eq_lem_2011 (g : auxDef_4947) (y : W.M.F) : (g • y).aux_decl_3 = y.aux_decl_3 ∧ (g • y).aux_sym_181 = y.aux_sym_181 :=
  ⟨aux_sym_3844.aux_eq_lem_3425 _ (W.fld_1840 g Unit) y, W.aux_eq_lem_14757 g y⟩

theorem aux_lem_9745 (g : auxDef_4947) {n n' y : W.M.F} (h : aux_sym_6440.AuxNs5301 n n' y) :
    aux_sym_6440.AuxNs5301 (g • n) (g • n') (g • y) := fun a => by
  have e : g • aux_sym_6440.aux_sym_294 (y.step a) = aux_sym_6440.aux_sym_294 ((g • y).step a) :=
    (aux_sym_6440.aux_eq_lem_1166 _ _ _ _ : aux_sym_3844.aux_decl_926 (W.act.hom g) (W.fld_1840 g Unit) (aux_sym_6440.aux_sym_294 (y.step a)) = _)
  have aux_sym_6129 : ∀ x z : W.M.F, aux_sym_10020.aux_sym_6129 (g • x) (g • z) = aux_sym_10020.aux_sym_6129 x z := W.aux_eq_lem_13580 g
  simpa only [aux_sym_6440.AuxNs6352, ← e, aux_sym_6129] using h a

theorem aux_lem_5979 (g : auxDef_4947) {n n' : W.M.F} (h : aux_sym_6440.aux_sym_9799 n n') : aux_sym_6440.aux_sym_9799 (g • n) (g • n') :=
  aux_sym_3844.aux_lem_8935 _ (W.fld_1840 g Unit) h

end aux_sym_4249.aux_sym_1256
