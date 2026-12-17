module
public import Proofs.Measure.MeasurableMeasureZmod27
public import Proofs.Measure.MeasurableMeasureZmod41
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Measure.MeasureMatrixDet30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs2358

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem of_measurable_list_lem (hW : auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) (L : NnrealStruct2 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (u : ℕ → AuxNs269) (l : List ℕ) (hl : l.Nodup) :
    AuxNs3846 ((l.map fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons k l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    refine of_measurable_lem_12 S hW aux_sym_5944 (measurable_lem_78 _ hB k)
      ⟨_, u k, AuxNs4331.of_measurable_lem_25 L hB k, of_nnreal_lem_135 _ _ _ _ k, rfl⟩ ?_ (ih hnd.2)
    refine eq_zero_of_list_lem_17 S _ (fun e => AuxNs4331.of_measurable_lem_25 L hB e) u _ l fun j hj => ?_
    have hjk : j ≠ k := fun h => hnd.1 (h ▸ hj)
    exact aux_lem_22016 (aux_lem_20469 _ B hjk).subset_compl_right (of_nnreal_lem_135 _ _ _ _ j)

theorem of_measurable_lem_3 (hW : auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) (L : NnrealStruct2 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (s : AuxNs269) (u : ℕ → AuxNs269) : AuxNs3846 (zmodDef_156 S L B Z s u) ∧ aux_sym_34 Z (zmodDef_156 S L B Z s u) := by
  have h_step_43937 : AuxNs3846 (aux_sym_4518 (finsetDef_406 L.a L.lo) fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) :=
    of_measurable_list_lem S hW aux_sym_5944 L hB u (finsetDef_406 (L.a : ℝ) L.lo).toList (Finset.nodup_toList _)
  have h_step_33896 : ∀ J : Set ℝ, (∀ e ∈ finsetDef_406 (L.a : ℝ) L.lo, auxDef_12375 L.a B e ⊆ J) →
      (aux_sym_4518 (finsetDef_406 L.a L.lo) fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) = 0 ∨
        AuxInd (zmodDef_283 S n Z J) (aux_sym_4518 (finsetDef_406 L.a L.lo) fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) :=
    fun J aux_sym_5952 => eq_zero_of_list_lem_17 S _ (fun e => AuxNs4331.of_measurable_lem_25 L hB e) u J (finsetDef_406 (L.a : ℝ) L.lo).toList fun e he =>
      aux_lem_22016 (aux_sym_5952 e (Finset.mem_toList.1 he)) (of_nnreal_lem_135 _ _ _ _ e)
  have h_step_44942 : ∀ e ∈ finsetDef_406 (L.a : ℝ) L.lo, auxDef_12375 L.a B e ⊆ (iUnionDef_2 L.a L.lo B)ᶜ := fun e he μ hμ => by
    simp only [iUnionDef_2, compl_compl]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hμ⟩)
  have h_step_51876 : auxDef_1974 (L.a : ℝ) ⊆ (iUnionDef_2 L.a L.lo B)ᶜ := fun μ hμ => by
    simp only [iUnionDef_2, compl_compl]
    exact Set.mem_union_left _ hμ
  have hhi : zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s ∈ zmodDef_283 S n Z (auxDef_1974 L.a) :=
    ⟨_, s, AuxNs4331.aux_lem_10648 L, of_nnreal_lem_232 _ _ _, rfl⟩
  have hcst : zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s ∈ zmodDef_283 S n Z (iUnionDef_2 L.a L.lo B) :=
    ⟨_, s, AuxNs4331.of_measurable_lem_18 L hB, of_nnreal_lem_447 _ _ _ _ _, rfl⟩
  have h1 := of_measurable_lem_12 S hW aux_sym_5944 (measurable_lem_5 _) hhi
    (h_step_33896 _ fun e _ μ hμ => hμ.1.2) h_step_43937
  have hy : AuxInd (zmodDef_283 S n Z (iUnionDef_2 L.a L.lo B)ᶜ) (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s ⊞₂
      aux_sym_4518 (finsetDef_406 L.a L.lo) fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) := by
    have h_step_49114 := aux_subset_lem_90 S h_step_51876 hhi
    rcases h_step_33896 _ h_step_44942 with h | h
    · rw [h, aux_sym_4274]
      exact AuxInd.pt h_step_49114
    · exact AuxInd.box (AuxInd.pt h_step_49114) h
  have h2 := of_measurable_lem_12 S hW aux_sym_5944 (measurable_lem_48 _ _ hB) hcst (Or.inr hy) h1
  refine ⟨?_, ?_⟩
  · unfold zmodDef_156
    rw [aux_sym_7494 _ (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s)]
    exact h2
  · exact aux_lem_26458 (aux_lem_1015 S aux_sym_5944 hy) (aux_lem_4526 S (AuxNs4331.of_measurable_lem_18 L hB) aux_sym_5944 s)

theorem eq_of_zmod_lem_164 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (g : auxDef_4947) {E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (hE : AuxNs2909 E) (v : AuxNs269) : g • zmodDef_159 S n a E v = zmodDef_159 S n a (aux_decl_574 g E) v := by
  cases v with
  | none => exact (aux_sym_9833.Cone.aux_lem_11819 S (fun i => ha _)).eqv g E hE
  | some w => exact (aux_sym_9833.Cone.aux_lem_11819 S ha).eqv g _ (AuxNs1417.of_zmod_lem_269 hE _)

theorem zmod_of_measurable_lem (L : NnrealStruct2 p n) {B : Set ℝ} (hB : MeasurableSet B) (s : AuxNs269) (u : ℕ → AuxNs269) :
    Eqv fun Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n) => zmodDef_156 S L B Z s u := by
  intro g E hE
  show g • zmodDef_156 S L B E s u = zmodDef_156 S L B (aux_decl_574 g E) s u
  have hk : ∀ e v, g • zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) E v = zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) (aux_decl_574 g E) v :=
    fun e v => eq_of_zmod_lem_164 S (AuxNs4331.of_measurable_lem_25 L hB e) g hE v
  simp only [zmodDef_156, aux_sym_5795, eq_of_finset_lem_52, hk, eq_of_zmod_lem_164 S (AuxNs4331.aux_lem_10648 L) g hE,
    eq_of_zmod_lem_164 S (AuxNs4331.of_measurable_lem_18 L hB) g hE]

end aux_sym_10207.AuxNs4689.AuxNs2358

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

theorem zmod_lem_148 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {B : Set ℝ} (hB : measurableDef L B) (s : AuxNs269) (u : ℕ → AuxNs269) :
    (∀ Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 Z → AuxNs3846 (zmodDef_156 S L B Z s u) ∧ aux_sym_34 Z (zmodDef_156 S L B Z s u)) ∧
      Eqv fun Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n) => zmodDef_156 S L B Z s u :=
  ⟨fun _ aux_sym_5944 => AuxNs2358.of_measurable_lem_3 S hW aux_sym_5944 L hB.1 s u, AuxNs2358.zmod_of_measurable_lem S L hB.1 s u⟩

end aux_sym_10207.AuxNs4689
