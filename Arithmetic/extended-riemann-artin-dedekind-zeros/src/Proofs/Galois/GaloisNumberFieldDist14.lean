module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureGaloisNumberField131

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs4092

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824 aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_nnreal_finset_lem_9 {h : Ext L} {I : Finset aux_sym_247} {x : h.W.M.F} (c : ℝ≥0) (hx : AuxNs6681 I x) :
    AuxNs6681 I (c • x) := by
  intro g I' hg hd
  have e : h.W.aux_sym_192 g x = x := hx g I' hg hd
  show h.W.aux_sym_192 g (c • x) = c • x
  rw [h.W.eq_of_nnreal_lem_290, e]

theorem of_finset_lem_323 {h : Ext L} {I : Finset aux_sym_247} {x x' : h.W.M.F} (hx : AuxNs6681 I x)
    (hx' : AuxNs6681 I x') : AuxNs6681 I (x ⊞₂ x') := by
  intro g I' hg hd
  have e : h.W.aux_sym_192 g x = x := hx g I' hg hd
  have e' : h.W.aux_sym_192 g x' = x' := hx' g I' hg hd
  show h.W.aux_sym_192 g (x ⊞₂ x') = x ⊞₂ x'
  rw [h.W.aux_eq_lem_10995, e, e']

theorem dist_eq_lem_149 {h : Ext L} (g : aux_sym_4202 aux_sym_247) (x x' : h.W.M.F) : dist (g • x) (g • x') = dist x x' :=
  (h.W.aux_lem_11934 g).dist_eq x x'

theorem aux_eq_lem_16304 {h : Ext L} (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  show dist (h.W.aux_sym_192 g x) 0 = dist x 0
  calc dist (h.W.aux_sym_192 g x) 0 = dist (h.W.aux_sym_192 g x) (h.W.aux_sym_192 g 0) := by rw [h.W.aux_sym_4690]
    _ = dist x 0 := (h.W.aux_lem_11934 g).dist_eq x 0

theorem aux_eq_lem_6344 {h : Ext L} (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : (g • x).aux_sym_181 = x.aux_sym_181 := h.W.aux_eq_lem_14757 g x

theorem eq_of_nnreal_lem_47 {h : Ext L} (g : aux_sym_4202 aux_sym_247) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  show h.W.aux_sym_192 g (c • (a ⊞₂ b)) = c • (h.W.aux_sym_192 g a ⊞₂ h.W.aux_sym_192 g b)
  rw [h.W.eq_of_nnreal_lem_290, h.W.aux_eq_lem_10995]

theorem eq_of_nnreal_lem_405 {h : Ext L} (g : aux_sym_4202 aux_sym_247) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) :=
  h.W.eq_of_nnreal_lem_290 g c a

theorem finset_mem_lem_15 {h : Ext L} (l : List h.W.M.F) (H : ∀ x ∈ l, ∃ I : Finset aux_sym_247, AuxNs6681 I x) :
    ∃ J₀ : Finset aux_sym_247, ∀ x ∈ l, AuxNs6681 J₀ x := by
  induction l with
  | nil => exact ⟨∅, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Ia, ha⟩ := H a (by simp)
    obtain ⟨J₀, aux_sym_5952⟩ := ih fun x hx => H x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono Finset.subset_union_left
    · exact (aux_sym_5952 x hx).mono Finset.subset_union_right

theorem aux_lem_28342 {h : AuxStruct6 L} {p : aux_sym_360 L} (s : AuxNs343 h p) (σ : aux_sym_4202 aux_sym_247)
    (hσ : (h.aux_sym_2198 p).aux_decl_812 σ s.aux_sym_283 = s.aux_sym_283) (Y X : h.W.M.F) :
    (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 s.aux_sym_283 (σ • Y) ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R s.aux_sym_283 (σ • X)) =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 s.aux_sym_283 Y ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R s.aux_sym_283 X) := by
  have h_step_45986 : (h.aux_sym_2198 p).aux_decl_812 σ (aux_sym_7026 (h.aux_sym_7739 p) s.aux_sym_283 X) = aux_sym_7026 (h.aux_sym_7739 p) s.aux_sym_283 (h.W.aux_sym_192 σ X) := by
    rw [aux_eq_lem_12628 (h.aux_sym_7739 p) (h.aux_sym_2198 p) (⟨h.W.act, h.W.fld_1840⟩ : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) h.W.M)
      (h.aux_sym_8677 p) σ s.aux_sym_283 X, hσ] <;> rfl
  have e1 := MeasureGaloisNs222.aux_sym_1591 h p σ Y (aux_sym_7026 (h.aux_sym_7739 p) s.aux_sym_283 X)
  have e2 := MeasureGaloisNs222.aux_sym_1591 h p σ Y s.aux_sym_283
  rw [h_step_45986] at e1
  rw [hσ] at e2
  show (h.aux_sym_195 p).b (h.W.aux_sym_192 σ Y) (aux_sym_7026 (h.aux_sym_7739 p) s.aux_sym_283 (h.W.aux_sym_192 σ X)) - (h.aux_sym_195 p).b (h.W.aux_sym_192 σ Y) s.aux_sym_283 =
    (h.aux_sym_195 p).b Y (aux_sym_7026 (h.aux_sym_7739 p) s.aux_sym_283 X) - (h.aux_sym_195 p).b Y s.aux_sym_283
  rw [e1, e2]

theorem aux_lem_16621 {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type} {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0}
    {ρ o : ℝ} (U : AuxStruct10 h p ℓ A ρ o) {y u : h.W.M.F} (h_step_241 : (y, u) ∈ aux_decl_482 h.toExt ℓ o)
    {z w : h.W.M.F} (hz : aux_sym_270 h.toExt ρ z) (hw : aux_sym_270 h.toExt ρ w)
    (hap : AuxNs2807 h.toExt {u} {z, w}) :
    ∃ (i : ι) (u₁ z₁ w₁ : h.W.M.F) (J : Finset aux_sym_247), AuxNs3832 J ∧ AuxNs6681 J z₁ ∧ AuxNs6681 J w₁ ∧
      auxDef_1821 u₁ ∧ auxDef_1821 z₁ ∧ auxDef_1821 w₁ ∧ aux_sym_2804 z₁ ≤ ρ ∧ aux_sym_2804 w₁ ≤ ρ ∧
      dist u₁ ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) ≤ U.θ ∧ aux_sym_2804 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) ≤ ρ ∧
      U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (A • (u ⊞₂ w))) - U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (A • w)) =
        (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 z₁ ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 (A • (u₁ ⊞₂ w₁))) -
          (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 z₁ ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 (A • w₁)) := by
  obtain ⟨-, hu0, i, g, -, hdu⟩ := h_step_241
  have h_step_42436 : u.aux_sym_181 = 0 := hu0
  have h_step_23945 : dist u (g • (ℓ i).2) ≤ o := hdu
  obtain ⟨k, I, J, h_step_35628, -, h_step_54914, h_step_50299⟩ := aux_lem_31689 h.toExt hap g⁻¹ U.I₀
  have hku := h_step_54914 u (Set.mem_singleton u)
  have h_step_49685 : AuxNs6681 J (k • z) := h_step_50299 z (by simp)
  have h_step_20801 : AuxNs6681 J (k • w) := h_step_50299 w (by simp)
  obtain ⟨g1, hg1⟩ := (auxDef_8594 h.toExt).spec (I ∪ J ∪ U.I₀)
  have h_step_13270 : I ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have h_step_29777 : J ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have s0 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right
  have h_step_11021 : (auxDef_8594 h.toExt).φ (k • u) = g1 • (k • u) := hg1 _ (hku.2.mono h_step_13270)
  have h_step_47166 : (auxDef_8594 h.toExt).φ (k • z) = g1 • (k • z) := hg1 _ (h_step_49685.mono h_step_29777)
  have hφw : (auxDef_8594 h.toExt).φ (k • w) = g1 • (k • w) := hg1 _ (h_step_20801.mono h_step_29777)
  have h_step_51650 : (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2 = g1 • (U.aux_sym_3989 i).2 := hg1 _ ((U.aux_sym_1635 i).2.mono s0)
  have hφ1 : (auxDef_8594 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((auxDef_8594 h.toExt).φ (k • u) ⊞₂ (auxDef_8594 h.toExt).φ (k • w)) := by
    rw [hg1 _ (of_nnreal_finset_lem_9 A (of_finset_lem_323 (hku.2.mono h_step_13270) (h_step_20801.mono h_step_29777))), h_step_11021, hφw, eq_of_nnreal_lem_47]
  have hφ2 : (auxDef_8594 h.toExt).φ (A • (k • w)) = A • (auxDef_8594 h.toExt).φ (k • w) := by
    rw [hg1 _ (of_nnreal_finset_lem_9 A (h_step_20801.mono h_step_29777)), hφw, eq_of_nnreal_lem_405]
  obtain ⟨J₀, hJ₀⟩ := finset_mem_lem_15 U.s.aux_sym_9445 fun x hx => (U.s.aux_sym_3399 x hx).imp fun _ hI => hI.2
  obtain ⟨σ, h_step_17473, h_step_37952, aux_sym_2506, h_step_54295, -, h_step_21542⟩ := finset_eq_lem_78 U.s J₀ hJ₀ h_step_35628.symm
  have hσ := aux_lem_28342 U.s σ h_step_17473
  have hk : ∀ x, U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 x) = U.s.auxDef_274.b (k • z) (U.s.auxDef_274.aux_sym_344 (k • x)) := by
    intro x
    rw [aux_sym_10207.AuxNs2966.aux_sym_3378, aux_sym_10207.AuxNs2966.aux_sym_1591]
  have hB : ∀ x, U.s.auxDef_274.b (k • z) (U.s.auxDef_274.aux_sym_344 x) =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (k • z))
        ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ x)) := by
    intro x
    rw [AuxNs343.aux_eq_lem_13128 U.s (k • z) (m := U.s.auxDef_274.aux_sym_344 x) (U.s.auxDef_274.aux_sym_195.dist_nnreal_eq_zero_lem x x).2.1,
      AuxNs343.aux_eq_lem_4694] <;> rfl
  refine ⟨i, σ • (auxDef_8594 h.toExt).φ (k • u), σ • (auxDef_8594 h.toExt).φ (k • z),
    σ • (auxDef_8594 h.toExt).φ (k • w), aux_sym_2506, h_step_54295, h_step_21542 _ h_step_49685, h_step_21542 _ h_step_20801, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ • (auxDef_8594 h.toExt).φ (k • u)).aux_sym_181 = 0
    rw [h_step_11021, aux_eq_lem_6344, aux_eq_lem_6344, aux_eq_lem_6344]
    exact h_step_42436
  · show (σ • (auxDef_8594 h.toExt).φ (k • z)).aux_sym_181 = 0
    rw [h_step_47166, aux_eq_lem_6344, aux_eq_lem_6344, aux_eq_lem_6344]
    exact hz.1
  · show (σ • (auxDef_8594 h.toExt).φ (k • w)).aux_sym_181 = 0
    rw [hφw, aux_eq_lem_6344, aux_eq_lem_6344, aux_eq_lem_6344]
    exact hw.1
  · rw [h_step_47166, aux_eq_lem_16304, aux_eq_lem_16304, aux_eq_lem_16304]
    exact hz.2
  · rw [hφw, aux_eq_lem_16304, aux_eq_lem_16304, aux_eq_lem_16304]
    exact hw.2
  · rw [← h_step_37952 _ (U.aux_sym_1635 i).2, dist_eq_lem_149, h_step_11021, h_step_51650, dist_eq_lem_149, hku.1]
    have e : dist (g⁻¹ • u) (U.aux_sym_3989 i).2 = dist u (g • (U.aux_sym_3989 i).2) := by
      rw [← dist_eq_lem_149 g, smul_inv_smul]
    rw [e]
    have t := dist_triangle u (g • (ℓ i).2) (g • (U.aux_sym_3989 i).2)
    rw [dist_eq_lem_149] at t
    have aux_sym_6544 := (U.aux_sym_3679 i).2
    rw [dist_comm] at aux_sym_6544
    linarith
  · rw [h_step_51650, aux_eq_lem_16304]
    exact (U.norm_le i).2
  · calc U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (A • (u ⊞₂ w))) - U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (A • w))
        = U.s.auxDef_274.b (k • z) (U.s.auxDef_274.aux_sym_344 (A • (k • u ⊞₂ k • w))) -
            U.s.auxDef_274.b (k • z) (U.s.auxDef_274.aux_sym_344 (A • (k • w))) := by
          rw [hk (A • (u ⊞₂ w)), hk (A • w), eq_of_nnreal_lem_47 k A u w, eq_of_nnreal_lem_405 k A w]
      _ = (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (k • z))
            ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (A • (k • u ⊞₂ k • w)))) -
          (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (k • z))
            ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (A • (k • w)))) := by
          rw [hB, hB]
      _ = (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (k • z))
            ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283
              (A • ((auxDef_8594 h.toExt).φ (k • u) ⊞₂ (auxDef_8594 h.toExt).φ (k • w)))) -
          (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (k • z))
            ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 (A • (auxDef_8594 h.toExt).φ (k • w))) := by
          rw [hφ1, hφ2]
      _ = _ := by
          rw [← eq_of_nnreal_lem_47 σ A, ← eq_of_nnreal_lem_405 σ A, hσ, hσ]

end aux_sym_10207.AuxNs1824.AuxNs4092
