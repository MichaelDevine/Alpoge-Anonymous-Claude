module

public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Galois.GaloisNumberFieldNnrealEq
public import Proofs.General.CardEq
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Galois.GaloisNumberFieldNnrealEq2
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3275

theorem aux_sym_2044 (w : AuxNs305.AuxNs1686 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : aux_sym_1797 → Γ} {T' : aux_sym_1797 → Δ}
    (hT : AuxNs2909 (aux_sym_352 T T')) {x y z : w.W.M.F} (hx : aux_sym_34 T x) (hy : aux_sym_34 T y) (hz : aux_sym_34 T' z)
    (h_step_14239 : AuxNs3846 x) (h_step_18367 : AuxNs3846 y) (h_step_46842 : AuxNs3846 z) (h0 : AuxNs3846 (0 : w.W.M.F)) :
    (x ⊞₂ z) ⊞₂ y = x ⊞₂ (y ⊞₂ z) := by
  have aux_sym_1305 : aux_sym_34 T' (0 : w.W.M.F) := fun g _ => aux_sym_9332 g
  have e1 := (aux_sym_10207.AuxNs4135.aux_lem_10403 w hT hx hy hz aux_sym_1305 h_step_14239 h_step_18367 h_step_46842 h0).1
  have e2 := (aux_sym_10207.AuxNs4135.aux_lem_10403 w hT hx hy aux_sym_1305 hz h_step_14239 h_step_18367 h0 h_step_46842).1
  rw [aux_sym_4274, aux_sym_4274] at e1
  rw [aux_sym_4274, aux_sym_3680] at e2
  rw [e1, ← e2]

theorem aux_lem_19591 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : aux_sym_1797 → A} {b : aux_sym_1797 → B}
    {c : aux_sym_1797 → C} (h : AuxNs2909 fun ω => (a ω, b ω, c ω)) : AuxNs2909 (aux_sym_352 a c) := by
  let e : A × (B × C) ≃ (A × C) × B :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : AuxNs2909 (aux_sym_352 (aux_sym_352 a c) b) := h.comp (aux_lem_18682 e)
  exact AuxNs2909.aux_decl_90 h2

theorem eq_of_nnreal_lem_305 (h : AuxStruct6 L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : ι → Type}
    [∀ j, Fintype (Γ j)] [∀ j, Fintype (Δ j)] (Z : ∀ j, aux_sym_1797 → Γ j) (Z' : ∀ j, aux_sym_1797 → Δ j)
    (aux_sym_5944 : AuxNs2909 (aux_sym_352 (fun ω j => Z j ω) (fun ω j => Z' j ω))) (t : ι → ℝ≥0) :
    aux_sym_9833.aux_sym_4646 h.W (fun j => aux_sym_352 (Z j) (Z' j)) t = aux_sym_9833.aux_sym_4646 h.W Z t ⊞₂ aux_sym_9833.aux_sym_4646 h.W Z' t := by
  let e : ((∀ j, Γ j) × (∀ j, Δ j)) ≃ ∀ j, Γ j × Δ j :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : AuxNs2909 fun ω j => aux_sym_352 (Z j) (Z' j) ω := aux_sym_5944.comp (aux_lem_18682 e)
  have hP' := aux_iff_lem_1763.1 hP
  exact aux_sym_9833.Field.AuxNs305.eq_of_nnreal_lem_532 Z Z' hP'.2 (fun j => AuxNs2909.aux_lem_150 (hP'.1 j)) t

end AuxNs3275

namespace AuxNs3275

theorem aux_eq_lem_7485 (E : AuxNs3964 L) (F : E.AuxNs1635) :
    (aux_sym_5034 F ⊞₂ finsetDef_253 F) ⊞₂ finsetDef_158 F = (aux_sym_5034 F ⊞₂ F.finsetDef_305) ⊞₂ finsetDef_158 F := by
  have hfr := F.X.aux_lem_18355 F.S.r le_rfl
  have h_step_36681 : AuxNs2909 (aux_sym_352 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.X.U) := aux_lem_19591 hfr
  let κ : (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) → ∀ j : Fin F.S.r, aux_sym_8728 E.w.D (F.S.N j) :=
    fun u j => -aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (u j)
  have hZU : AuxNs2909 (aux_sym_352 (fun ω (j : Fin F.S.r) => aux_sym_9732 F j ω) F.X.U) := by
    have h := h_step_36681.aux_lem_5600 κ
    have e : (fun ω (j : Fin F.S.r) => aux_sym_9732 F j ω) =
        fun ω => (fun j : Fin F.S.r => F.X.X' j ω) + κ (F.X.U ω) := by
      funext ω j
      simp only [aux_sym_9732, κ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact h
  have h_step_7259 := hZU.swap
  have hUX := h_step_36681.swap
  have aux_sym_8118 : ∀ j : Fin F.S.r, AuxNs2909 fun ω => F.X.U ω j := (aux_iff_lem_1763.1 hUX.aux_decl_90).1
  have aux_sym_1266 : ∀ j : Fin F.S.r, AuxNs2909 (aux_sym_9732 F j) := (aux_iff_lem_1763.1 hZU.aux_decl_90).1
  have hX1 : ∀ j : Fin F.S.r, AuxNs2909 (F.X.X' j) := (aux_iff_lem_1763.1 h_step_36681.aux_decl_90).1
  have h_step_7475 := Ext.aux_lem_1820 E.w.toExt
  have h0 : AuxNs3846 (0 : E.w.W.M.F) := by
    have h := aux_lem_13361 (W := E.w.W) (Loc.aux_decl_1006 hUX.aux_decl_90.1 (Z' := fun _ : aux_sym_1797 => ()) (fun _ _ _ => rfl))
    rwa [aux_eq_zero_lem_579] at h
  have h_step_1813 : AuxNs5943 {x : E.w.W.M.F | AuxNs3846 x} :=
    ⟨h0, fun c x hx => h_step_7475.2.2 c x hx, fun x hx y hy => h_step_7475.2.1 x y hx hy⟩
  have h_step_56071 := (aux_lem_5172 (X := E.w.W.M.F) F.X.U).1
  have h_step_55391 := (aux_lem_5172 (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => aux_sym_9732 F j ω).1
  have h_step_7874 := (aux_lem_5172 (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => F.X.X' j ω).1
  have hfU : aux_sym_34 F.X.U (finsetDef_158 F) := h_step_56071.aux_sym_4518 fun j _ =>
    h_step_56071.smul _ _ (aux_sym_34.mono (aux_sym_9660 (aux_sym_8118 j).1) fun ω ω' h => congrFun h j)
  have h_step_25206 : AuxNs3846 (finsetDef_158 F) := h_step_1813.aux_sym_4518 fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (aux_sym_8118 j).1)
  have h_step_4797 : aux_sym_34 (fun ω (j : Fin F.S.r) => aux_sym_9732 F j ω) (finsetDef_253 F) := h_step_55391.aux_sym_4518 fun j _ =>
    h_step_55391.smul _ _ (aux_sym_34.mono (aux_sym_9660 (aux_sym_1266 j).1) fun ω ω' h => congrFun h j)
  have h_step_13948 : AuxNs3846 (finsetDef_253 F) := h_step_1813.aux_sym_4518 fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (aux_sym_1266 j).1)
  have hfX : aux_sym_34 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.finsetDef_305 := h_step_7874.aux_sym_4518 fun j _ =>
    h_step_7874.smul _ _ (aux_sym_34.mono (aux_sym_9660 (hX1 j).1) fun ω ω' h => congrFun h j)
  have h_step_42654 : AuxNs3846 F.finsetDef_305 := h_step_1813.aux_sym_4518 fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (hX1 j).1)
  have hm1 : 1 ≤ F.m' := le_trans F.fld_1701 F.aux_sym_2600
  have h_step_32598 : ∀ j, aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs2764.AuxNs1879.aux_lem_20776 F j⟩
  have hfu : aux_sym_34 F.X.U (aux_sym_5034 F) := h_step_56071.smul _ _ (h_step_56071.aux_sym_4518 fun j _ =>
    aux_sym_34.mono (E.ℛ.fix (fun ω => F.X.U ω j) (h_step_32598 j) F.fld_755 (aux_sym_8118 j)) fun ω ω' h => congrFun h j)
  have h_step_13830 : AuxNs3846 (aux_sym_5034 F) := h_step_1813.smul _ _ (h_step_1813.aux_sym_4518 fun j _ =>
    E.ℛ.aux_sym_3123 (fun ω => F.X.U ω j) (h_step_32598 j) F.fld_755 (aux_sym_8118 j))
  have eL : (aux_sym_5034 F ⊞₂ finsetDef_253 F) ⊞₂ finsetDef_158 F = aux_sym_5034 F ⊞₂ (finsetDef_158 F ⊞₂ finsetDef_253 F) :=
    aux_sym_2044 E.w h_step_7259 hfu hfU h_step_4797 h_step_13830 h_step_25206 h_step_13948 h0
  have aux_sym_3783 : (aux_sym_5034 F ⊞₂ F.finsetDef_305) ⊞₂ finsetDef_158 F = aux_sym_5034 F ⊞₂ (finsetDef_158 F ⊞₂ F.finsetDef_305) :=
    aux_sym_2044 E.w hUX hfu hfU hfX h_step_13830 h_step_25206 h_step_42654 h0
  let t : Fin F.S.r → ℝ≥0 := fun j => (F.σ j).toNNReal
  have hk : ∀ j : Fin F.S.r, aux_sym_9505 E.w.W (aux_sym_352 (fun ω => F.X.U ω j) (aux_sym_9732 F j)) =
      aux_sym_9505 E.w.W (aux_sym_352 (fun ω => F.X.U ω j) (F.X.X' j)) := by
    intro j
    unfold aux_sym_9505
    congr 2
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.ker_def, aux_sym_352, Prod.mk.injEq, aux_sym_9732]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, sub_left_inj.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have mZ := eq_of_nnreal_lem_305 E.w.toAuxStruct6 (fun j ω => F.X.U ω j) (aux_sym_9732 F) h_step_7259 t
  have aux_sym_1718 := eq_of_nnreal_lem_305 E.w.toAuxStruct6 (fun j ω => F.X.U ω j) (fun j : Fin F.S.r => F.X.X' j) hUX t
  have aux_sym_6829 : aux_sym_9833.aux_sym_4646 E.w.W (fun j => aux_sym_352 (fun ω => F.X.U ω j) (aux_sym_9732 F j)) t =
      aux_sym_9833.aux_sym_4646 E.w.W (fun j : Fin F.S.r => aux_sym_352 (fun ω => F.X.U ω j) (F.X.X' j)) t := by
    unfold aux_sym_9833.aux_sym_4646
    congr 1
    funext j
    rw [hk j]
  have aux_sym_8077 : finsetDef_158 F ⊞₂ finsetDef_253 F = finsetDef_158 F ⊞₂ F.finsetDef_305 :=
    calc finsetDef_158 F ⊞₂ finsetDef_253 F = aux_sym_9833.aux_sym_4646 E.w.W (fun j => aux_sym_352 (fun ω => F.X.U ω j) (aux_sym_9732 F j)) t := mZ.symm
      _ = aux_sym_9833.aux_sym_4646 E.w.W (fun j : Fin F.S.r => aux_sym_352 (fun ω => F.X.U ω j) (F.X.X' j)) t := aux_sym_6829
      _ = finsetDef_158 F ⊞₂ F.finsetDef_305 := aux_sym_1718
  rw [eL, aux_sym_3783, aux_sym_8077]

end AuxNs3275

theorem aux_le_lem_3948 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 ((AuxNs2213.aux_sym_5034 F ⊞₂ AuxNs2213.finsetDef_253 F) ⊞₂ AuxNs2213.finsetDef_158 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 ((AuxNs2213.aux_sym_5034 F ⊞₂ F.finsetDef_305) ⊞₂ AuxNs2213.finsetDef_158 F)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [AuxNs3275.aux_eq_lem_7485 E F]
  have hβ : 0 ≤ E.g.β := E.g.fld_2271.le
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2213

end
