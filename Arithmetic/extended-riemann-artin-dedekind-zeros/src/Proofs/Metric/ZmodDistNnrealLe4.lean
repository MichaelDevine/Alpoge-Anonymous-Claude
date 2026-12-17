module

public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureZmodDistEq5
public import Proofs.Measure.MeasureFilterNnrealEq6
public import Proofs.Measure.MeasureFilterDist21
public import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.ZmodDistNs10

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem dist_le_lem_360 (x x' : w.A.M.F) : aux_sym_2804 x ≤ dist x x' + aux_sym_2804 x' := by
  rw [← aux_sym_7357.AuxNs1747.dist_eq_lem_53 x, ← aux_sym_7357.AuxNs1747.dist_eq_lem_53 x']
  exact dist_triangle _ _ _

theorem nnreal_le_lem_54 {Γ : Type} [Fintype Γ] (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 (1 / 2) ((1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X)) ≤ 0 := by
  have key := AuxNs77.MeasureFilterNs11.of_nnreal_lem_58 (w := w) (1 / 2) (1 / 2) (by norm_num) le_rfl
    (aux_sym_256 : AuxStruct302 w Γ) X hX
  have e1 : (aux_sym_1960 (1 / 2) (nnreal_aux (1 / 2) id (aux_sym_256 : AuxStruct302 w Γ))).Y X =
      aux_sym_23 w.A.toAuxStruct53 (1 / 2) ((1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X) := by
    show aux_sym_23 w.A.toAuxStruct53 (1 / 2) ((0 : w.A.M.F) ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) = _
    rw [aux_sym_4249.aux_sym_10020.aux_sym_3680]
    rfl
  have e2 : aux_sym_2804 ((nnreal_aux (1 / 2 - 1 / 2) id (aux_sym_256 : AuxStruct302 w Γ)).Y X) ≤ 0 := by
    show aux_sym_2804 ((0 : w.A.M.F) ⊞₂ (1 / 2 - 1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) ≤ 0
    rw [aux_sym_4249.aux_sym_10020.aux_sym_3680, tsub_self, aux_eq_lem_14871]
    simp
  rw [e1] at key
  have h3 := dist_le_lem_360 (aux_sym_23 w.A.toAuxStruct53 (1 / 2) ((1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X))
    ((nnreal_aux (1 / 2 - 1 / 2) id (aux_sym_256 : AuxStruct302 w Γ)).Y X)
  linarith

theorem zmod_le_lem_44 (V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : AuxNs2909 V) :
    aux_sym_2804 ((aux_sym_7357.zmod_nnreal_aux (1 / 2) q' (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α)))).Y V) ≤ 0 := by
  have hP : AuxNs2909 (aux_sym_352 (fun o => (V o).1) (fun o => (V o).2)) := hV
  obtain ⟨aux_sym_5944, hX', hI⟩ := aux_sym_3104.1 hP
  set u : w.A.M.F := (1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) with hu
  have hfix : aux_sym_34 (fun o => (V o).2) u := by
    have h := of_nnreal_lem_225 (1 / 2) id (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [aux_sym_256, aux_sym_4249.aux_sym_10020.aux_sym_3680, id] using h
  have h_step_47938 : u.aux_sym_181 = 0 := by
    have h := eq_zero_of_nnreal_lem_34 (1 / 2) id (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [aux_sym_256, aux_sym_4249.aux_sym_10020.aux_sym_3680, id] using h
  have hinj : Function.Injective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (a.1, a.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h_step_13266 : (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 (1 / 2) q' (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α))))).Y V =
      (0 : w.A.M.F) ⊞₂ u :=
    eq_of_nnreal_lem_395 2 hinj _ V hV hI (aux_sym_7357.aux_sym_7504.aux_sym_10174 _) hfix aux_eq_zero_lem_312 h_step_47938 rfl
  have h_step_26491 : (aux_sym_7357.zmod_nnreal_aux (1 / 2) q' (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α)))).Y V =
      aux_sym_23 w.A.toAuxStruct53 (1 / 2) ((1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ u) := by
    show aux_sym_23 w.A.toAuxStruct53 (1 / 2) ((aux_sym_314 2 Prod.fst Prod.snd
      (zmodNnrealDef_21 (1 / 2) q' (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α))))).Y V ⊞₂
        (1 / 2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1) = _
    rw [h_step_13266, aux_sym_4249.aux_sym_10020.aux_sym_3680, aux_sym_4249.aux_sym_10020.aux_sym_7494]
  rw [h_step_26491, eq_of_nnreal_lem_38 aux_sym_5944 hI hfix le_rfl, tsub_self]
  refine (aux_sym_7357.aux_sym_7504.aux_le_lem_3726 _ _).trans ?_
  rw [aux_eq_lem_14871]
  have := nnreal_le_lem_54 (w := w) (fun o => (V o).2) hX'
  simp only [NNReal.coe_zero, zero_mul, zero_add]
  exact this

theorem le_of_zmod_lem_45 (y : AuxStruct302 w (∀ α, ZMod (q α))) : aux_sym_1607 (aux_sym_7357.zmod_nnreal_aux (1 / 2) q' y) ≤ aux_sym_1607 y := by
  by_cases hex : ∃ V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)), AuxNs2909 V
  · obtain ⟨V, hV⟩ := hex
    have hN : aux_sym_7087 y (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α))) (aux_sym_1607 y) := by
      intro X hX
      change dist (y.Y X) 0 ≤ aux_sym_1607 y
      rw [aux_sym_7357.AuxNs1747.dist_eq_lem_53, aux_eq_lem_14495 y X hX]
    have hS := aux_sym_7357.aux_sym_7087.zmod_nnreal_aux (1 / 2) (q' := q') hN V hV
    rw [aux_eq_lem_14495 _ V hV]
    have h1 := dist_le_lem_360 ((aux_sym_7357.zmod_nnreal_aux (1 / 2) q' y).Y V)
      ((aux_sym_7357.zmod_nnreal_aux (1 / 2) q' (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α)))).Y V)
    have h2 := zmod_le_lem_44 (w := w) (q := q) (q' := q') V hV
    linarith
  · have h0 : aux_sym_1607 (aux_sym_7357.zmod_nnreal_aux (1 / 2) q' y) = 0 := by
      unfold aux_sym_1607
      rw [dif_neg hex]
    have h1 : 0 ≤ aux_sym_1607 y := by
      unfold aux_sym_1607
      split_ifs
      · exact aux_sym_6881 _
      · exact le_rfl
    rw [h0]
    exact h1

end aux_sym_10207.AuxNs259.ZmodDistNs10
