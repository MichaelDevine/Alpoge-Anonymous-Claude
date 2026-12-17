module
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Measure.MeasureIntegralGalois19
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem of_finset_lem_378 {p : h.W.M.F} (hp : aux_sym_6945 p) (I : Finset aux_sym_247) : (aux_sym_788.aux_decl_51 I).aux_sym_10349 h.W p := by
  haveI := h.aux_lem_6289
  have h0 : AuxNs6681 (∅ : Finset aux_sym_247) p := fun g _ _ _ => hp g
  have := h0.aux_sym_90 (W := h.W) (Finset.disjoint_empty_right I)
  simpa [aux_sym_788.aux_sym_10349, aux_sym_788.aux_decl_51] using this

theorem of_finset_lem_64 {I J : Finset aux_sym_247} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : AuxNs6681 J u) :
    (aux_sym_788.aux_decl_51 I).aux_sym_10349 h.W u := by
  haveI := h.aux_lem_6289
  have := hu.aux_sym_90 (W := h.W) hIJ
  simpa [aux_sym_788.aux_sym_10349, aux_sym_788.aux_decl_51] using this

theorem of_finset_lem_105 {I : Finset aux_sym_247} {u : h.W.M.F} (hu : AuxNs6681 I u) : (aux_sym_788.aux_decl_51 I).aux_sym_7508 u := by
  simpa [aux_sym_788.aux_sym_7508, aux_sym_788.aux_decl_51] using hu

theorem of_finset_lem_92 (I : Finset aux_sym_247) :
    AuxNs5943 {y : h.W.M.F | AuxNs3846 y ∧ (aux_sym_788.aux_decl_51 I).aux_sym_7508 y} := by
  have hc := (aux_sym_6925 (X := h.W.M.F) (aux_sym_788.aux_decl_51 I)).1
  obtain ⟨_, hb, hs⟩ := h.aux_lem_1820
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem aux_lem_30734 : AuxNs938 {y : h.W.M.F | aux_sym_6945 y} := by
  have hc := (aux_lem_2902 (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [aux_sym_876, (h.dist_eq_lem_15 z hz x y).1, aux_sym_876 x z, aux_sym_876 y z]

theorem eq_of_finset_lem_410 {I : Finset aux_sym_247} {x : h.W.M.F} (hx : AuxNs6681 I x) :
    h.aux_sym_267 x ∈ {y : h.W.M.F | AuxNs3846 y ∧ (aux_sym_788.aux_decl_51 I).aux_sym_7508 y} ∧ aux_sym_6945 (aux_sym_10645 x) ∧ x = h.aux_sym_267 x ⊞₂ aux_sym_10645 x :=
  ⟨⟨(h.dist_eq_lem_33 x).1, h.of_finset_lem_105 ((h.of_finset_lem_27 x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.eq_of_nnreal_lem_22 x x 0 1).1, (h.dist_eq_lem_33 x).2.1⟩

theorem aux_decl_263 (I J : Finset aux_sym_247) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : AuxNs6681 I x)
    (hx' : AuxNs6681 I x') (hu : AuxNs6681 J u) (hu' : AuxNs6681 J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ aux_sym_6129 x u = aux_sym_6129 (aux_sym_10645 x) (aux_sym_10645 u) ∧
      aux_sym_6129 (x ⊞₂ u) (x' ⊞₂ u') = aux_sym_6129 x x' + aux_sym_6129 u u' + aux_sym_6129 (aux_sym_10645 x) (aux_sym_10645 u') + aux_sym_6129 (aux_sym_10645 x') (aux_sym_10645 u) := by
  haveI := h.aux_lem_6289
  have hJI : Disjoint J I := hIJ.symm
  set finsetDef_324 := {y : h.W.M.F | AuxNs3846 y ∧ (aux_sym_788.aux_decl_51 I).aux_sym_7508 y}
  set h_step_29621 := {y : h.W.M.F | AuxNs3846 y ∧ (aux_sym_788.aux_decl_51 J).aux_sym_7508 y}
  have aux_sym_2016 : AuxNs5943 finsetDef_324 := h.of_finset_lem_92 I
  have aux_sym_2291 : AuxNs5943 h_step_29621 := h.of_finset_lem_92 J
  have aux_sym_1400 : ∀ y ∈ finsetDef_324, AuxNs3846 y ∧ (aux_sym_788.aux_decl_51 I).aux_sym_7508 y := fun y hy => hy
  have aux_sym_8643 : ∀ y ∈ h_step_29621, AuxNs3846 y ∧ (aux_sym_788.aux_decl_51 J).aux_sym_7508 y := fun y hy => hy
  obtain ⟨h_step_43076, h_step_40716, ex⟩ := h.eq_of_finset_lem_410 hx
  obtain ⟨h_step_27997, h_step_15097, ex'⟩ := h.eq_of_finset_lem_410 hx'
  obtain ⟨h_step_31020, h_step_413, aux_sym_538⟩ := h.eq_of_finset_lem_410 hu
  obtain ⟨h_step_11396, h_step_28704, h_step_23204⟩ := h.eq_of_finset_lem_410 hu'
  set aux_sym_10513 := h.aux_sym_267 x
  set h_step_36112 := h.aux_sym_267 x'
  set aux_sym_5652 := h.aux_sym_267 u
  set h_step_5855 := h.aux_sym_267 u'
  set aux_sym_3843 := aux_sym_10645 x
  set h_step_14252 := aux_sym_10645 x'
  set pu := aux_sym_10645 u
  set pu' := aux_sym_10645 u'
  have h_step_7243 := fun {p : h.W.M.F} (hp : aux_sym_6945 p) => h.of_finset_lem_378 hp I
  have aux_sym_2487 := fun {p : h.W.M.F} (hp : aux_sym_6945 p) => h.of_finset_lem_378 hp J
  have h_step_2427 := (of_finset_lem_292 (W := h.W) (aux_sym_788.aux_decl_51 I).I).1
  have h_step_18761 := (of_finset_lem_292 (W := h.W) (aux_sym_788.aux_decl_51 J).I).1
  have h_step_40513 : ∀ y y' : h.W.M.F, (aux_sym_788.aux_decl_51 I).aux_sym_10349 h.W y → (aux_sym_788.aux_decl_51 I).aux_sym_10349 h.W y' →
      (aux_sym_788.aux_decl_51 I).aux_sym_10349 h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [aux_sym_788.aux_sym_10349, aux_sym_788.aux_decl_51, inv_one, one_smul] at hy hy' ⊢
    exact h_step_2427.box y hy y' hy'
  have h_step_2413 : ∀ y y' : h.W.M.F, (aux_sym_788.aux_decl_51 J).aux_sym_10349 h.W y → (aux_sym_788.aux_decl_51 J).aux_sym_10349 h.W y' →
      (aux_sym_788.aux_decl_51 J).aux_sym_10349 h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [aux_sym_788.aux_sym_10349, aux_sym_788.aux_decl_51, inv_one, one_smul] at hy hy' ⊢
    exact h_step_18761.box y hy y' hy'
  have h_step_25668 := h.of_finset_lem_64 hIJ hu
  have h_step_55242 := h.of_finset_lem_64 hIJ hu'
  have F := h.aux_lem_30734
  have h_step_3143 : ∀ a b : h.W.M.F, aux_sym_6945 a → aux_sym_6945 b → aux_sym_6945 (a ⊞₂ b) := fun a b ha hb =>
    (aux_lem_2902 (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = aux_sym_10513 ⊞₂ (aux_sym_3843 ⊞₂ u) := by
    rw [(dist_eq_lem_138 h_step_43076.1 h_step_43076.2 (h_step_7243 h_step_40716) h_step_25668).2, ← ex]
  have A2 : x' ⊞₂ u' = h_step_36112 ⊞₂ (h_step_14252 ⊞₂ u') := by
    rw [(dist_eq_lem_138 h_step_27997.1 h_step_27997.2 (h_step_7243 h_step_15097) h_step_55242).2, ← ex']
  have B := dist_eq_lem_41 aux_sym_2016 aux_sym_1400 h_step_43076 h_step_27997 (h_step_40513 _ _ (h_step_7243 h_step_40716) h_step_25668) (h_step_40513 _ _ (h_step_7243 h_step_15097) h_step_55242)
  rw [← A1, ← A2] at B
  have C := dist_eq_lem_41 aux_sym_2016 aux_sym_1400 h_step_43076 h_step_27997 (h_step_7243 h_step_40716) (h_step_7243 h_step_15097)
  rw [← ex, ← ex'] at C
  have D1 : aux_sym_3843 ⊞₂ u = aux_sym_5652 ⊞₂ (pu ⊞₂ aux_sym_3843) := by
    rw [(dist_eq_lem_138 h_step_31020.1 h_step_31020.2 (aux_sym_2487 h_step_413) (aux_sym_2487 h_step_40716)).2, ← aux_sym_538, aux_sym_7494]
  have D2 : h_step_14252 ⊞₂ u' = h_step_5855 ⊞₂ (pu' ⊞₂ h_step_14252) := by
    rw [(dist_eq_lem_138 h_step_11396.1 h_step_11396.2 (aux_sym_2487 h_step_28704) (aux_sym_2487 h_step_15097)).2, ← h_step_23204, aux_sym_7494]
  have D := dist_eq_lem_41 aux_sym_2291 aux_sym_8643 h_step_31020 h_step_11396 (aux_sym_2487 (h_step_3143 _ _ h_step_413 h_step_40716)) (aux_sym_2487 (h_step_3143 _ _ h_step_28704 h_step_15097))
  rw [← D1, ← D2] at D
  have E := dist_eq_lem_41 aux_sym_2291 aux_sym_8643 h_step_31020 h_step_11396 (aux_sym_2487 h_step_413) (aux_sym_2487 h_step_28704)
  rw [← aux_sym_538, ← h_step_23204] at E
  have h_step_4414 : aux_sym_6129 (pu ⊞₂ aux_sym_3843) (pu' ⊞₂ h_step_14252) = aux_sym_6129 pu pu' + aux_sym_6129 pu h_step_14252 + (aux_sym_6129 aux_sym_3843 pu' + aux_sym_6129 aux_sym_3843 h_step_14252) := by
    rw [F.add _ h_step_28704 _ h_step_15097 _ (h_step_3143 _ _ h_step_413 h_step_40716), aux_sym_876 (pu ⊞₂ aux_sym_3843) pu', aux_sym_876 (pu ⊞₂ aux_sym_3843) h_step_14252,
      F.add _ h_step_413 _ h_step_40716 _ h_step_28704, F.add _ h_step_413 _ h_step_40716 _ h_step_15097, aux_sym_876 pu' pu, aux_sym_876 pu' aux_sym_3843,
      aux_sym_876 h_step_14252 pu, aux_sym_876 h_step_14252 aux_sym_3843]
    ring
  have h_step_18643 : (pu ⊞₂ aux_sym_3843) ⊞₂ (pu' ⊞₂ h_step_14252) = (pu ⊞₂ pu') ⊞₂ (aux_sym_3843 ⊞₂ h_step_14252) := by
    rw [AuxNs938.aux_lem_58 F h_step_413 h_step_40716 (h_step_3143 _ _ h_step_28704 h_step_15097), ← AuxNs938.aux_lem_58 F h_step_40716 h_step_28704 h_step_15097,
      aux_sym_7494 aux_sym_3843 pu', AuxNs938.aux_lem_58 F h_step_28704 h_step_40716 h_step_15097, ← AuxNs938.aux_lem_58 F h_step_413 h_step_28704 (h_step_3143 _ _ h_step_40716 h_step_15097)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have h_step_45497 := aux_sym_2016.box _ h_step_43076 _ h_step_27997
    have h_step_40120 := aux_sym_2291.box _ h_step_31020 _ h_step_11396
    rw [B.2.2, C.2.2, (dist_eq_lem_138 h_step_45497.1 h_step_45497.2 (h_step_7243 (h_step_3143 _ _ h_step_40716 h_step_15097))
        (h_step_40513 _ _ h_step_25668 h_step_55242)).2.symm]
    congr 1
    rw [D.2.2, h_step_18643, aux_sym_7494 (aux_sym_3843 ⊞₂ h_step_14252), E.2.2,
      (dist_eq_lem_138 h_step_40120.1 h_step_40120.2 (aux_sym_2487 (h_step_3143 _ _ h_step_413 h_step_28704)) (aux_sym_2487 (h_step_3143 _ _ h_step_40716 h_step_15097))).2]
  ·
    have aux_sym_8407 := (dist_eq_lem_41 aux_sym_2016 aux_sym_1400 h_step_43076 aux_sym_2016.zero (h_step_7243 h_step_40716) h_step_25668).2.1
    rw [← ex, aux_sym_3680, aux_eq_zero_lem_235, zero_add] at aux_sym_8407
    have aux_sym_6691 := (dist_eq_lem_41 aux_sym_2291 aux_sym_8643 h_step_31020 aux_sym_2291.zero (aux_sym_2487 h_step_413) (aux_sym_2487 h_step_40716)).2.1
    rw [← aux_sym_538, aux_sym_3680, aux_eq_zero_lem_235, zero_add] at aux_sym_6691
    rw [aux_sym_8407, aux_sym_876 aux_sym_3843 u, aux_sym_6691, aux_sym_876 pu aux_sym_3843]
  ·
    rw [B.2.1, D.2.1, h_step_4414, C.2.1, E.2.1, aux_sym_876 h_step_14252 pu]
    ring

end Ext

end aux_sym_9833.Field
