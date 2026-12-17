module
public import Proofs.Measure.MeasureGaloisNumberField329
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField378
public import Proofs.Ideal.IdealRingHomDistLe
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Finset.LogNnrealFinsetEq4
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs38
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833

theorem eq_zero_of_nnreal_lem_28 {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, aux_sym_1797 → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (aux_sym_4646 W Z t).aux_sym_181 = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.aux_sym_181 = 0) → (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold aux_sym_4646 aux_sym_4518
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [aux_sym_6440.aux_sym_1080, aux_sym_9833.aux_eq_zero_lem_1234 W (hL j), mul_zero]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs38

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem le_of_nnreal_lem_93 (w : AuxNs1686 L) (p : aux_sym_360 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : AuxNs2909 fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (aux_sym_3442 : ℝ≥0)
    (hst : s = aux_sym_3442 • t) :
    (w.aux_sym_195 p).b y ((w.aux_sym_195 p).aux_sym_344 (nnrealDef_101 w p X s)) ≤
      aux_sym_3442 * aux_sym_6129 (w.auxDef_6224 p y) (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (X α)) t) + 2 * aux_sym_2804 y.aux_sym_2728 := by
  have hU := aux_iff_lem_1763.mp hX
  have hL : ∀ α, Loc (auxDef_7175 p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) x)
  have hC : AuxNs2970 fun α => auxDef_7175 p (X α) := aux_lem_30452 hU.2 fun _ x => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) x)
  have hs : nnrealDef_101 w p X s = aux_sym_3442 • nnrealDef_101 w p X t := by
    rw [hst]
    exact eq_of_nnreal_lem_318 w.W aux_sym_3442 t
  have h_step_23599 : w.auxDef_6224 p (nnrealDef_101 w p X t) = aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (X α)) t :=
    eq_of_nnreal_lem_132 w p hC hL t
  have hm : (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (X α)) t).aux_sym_181 = 0 :=
    MeasureGaloisNs38.eq_zero_of_nnreal_lem_28 _ hL t
  have h_step_42243 : aux_sym_4249.aux_sym_127 ((w.A.res p.1.P).M.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (aux_sym_9833.Field.AuxNs281.le_of_nnreal_lem_67 (w.res p) y (nnrealDef_101 w p X t) aux_sym_3442).trans (le_of_eq ?_)
  change aux_sym_3442 * aux_sym_6129 (w.auxDef_6224 p y).aux_sym_2728 (w.auxDef_6224 p (nnrealDef_101 w p X t)).aux_sym_2728 + 2 * aux_sym_2804 y.aux_sym_2728 = _
  rw [h_step_23599, aux_sym_6440.aux_eq_lem_6867 h_step_42243, hm, mul_zero, sub_zero]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
