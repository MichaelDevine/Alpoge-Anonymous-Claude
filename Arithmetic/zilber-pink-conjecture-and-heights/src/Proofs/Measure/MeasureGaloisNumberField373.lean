module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureIntegralFilterLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (p : aux_sym_360 L)

namespace MeasureGaloisNs31

def nnrealDef_70 (ξ : ℝ≥0) (x : aux_sym_1917 aux_sym_247) : aux_sym_1917 aux_sym_247 := if ξ = 0 then aux_sym_1917.aux_sym_256 else x.aux_sym_226 (ξ : ℝ)

variable {K : Type} [Field K] (M : AuxStruct53 K)

theorem eq_of_nnreal_lem_155 (ξ : ℝ≥0) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) : M.F (nnrealDef_70 ξ x) = ξ • M.F x := by
  unfold nnrealDef_70
  split_ifs with hξ
  · subst hξ
    rw [M.aux_sym_7334, aux_sym_10020.nnreal_eq_zero_lem_2]
  · exact M.scale ξ x hξ hx

theorem of_nnreal_finset_lem_8 (ξ : ℝ≥0) {x : aux_sym_1917 aux_sym_247} {J : Finset aux_sym_247} (hx : x.AuxNs392) (aux_sym_5952 : x.AuxNs6217 J) :
    (nnrealDef_70 ξ x).AuxNs392 ∧ (nnrealDef_70 ξ x).AuxNs6217 J := by
  unfold nnrealDef_70
  split_ifs with hξ
  · exact ⟨aux_sym_10855.zero, aux_sym_1917.aux_lem_14245⟩
  · have h0 : (0 : ℝ) < (ξ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hξ)
    exact ⟨aux_sym_10855.scale hx h0, aux_sym_5952.aux_sym_226 h0⟩

theorem eq_of_list_lem_39 {ι : Type} (g : aux_sym_4202 aux_sym_247) (l : List ι) (v : ι → M.M.F) :
    (l.map fun i => g • v i).foldr (· ⊞₂ ·) 0 = g • (l.map v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.foldr_nil, AuxStruct53.aux_eq_lem_22, M.aux_sym_4690]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    simp only [AuxStruct53.aux_eq_lem_22]
    rw [M.aux_eq_lem_10995]

theorem i_union_eq_of_finset_list_lem {ι : Type} [DecidableEq ι] (I : ι → Finset aux_sym_247) (l : List ι) (x : ι → aux_sym_1917 aux_sym_247) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).AuxNs392 ∧ (x i).AuxNs6217 (I i)) :
    (aux_sym_1917.listDef_84 (l.map x)).AuxNs392 ∧ (aux_sym_1917.listDef_84 (l.map x)).AuxNs6217 (l.toFinset.biUnion I) ∧
      (l.map fun i => M.F (x i)).foldr (· ⊞₂ ·) 0 = M.F (aux_sym_1917.listDef_84 (l.map x)) := by
  induction l with
  | nil => exact ⟨aux_sym_10855.zero, aux_sym_1917.aux_lem_14245, M.aux_sym_7334.symm⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
      (fun i hi => hx i (List.mem_cons_of_mem a hi))
    have hxa := hx a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hnd.1 (he ▸ hj'))
    have e : aux_sym_1917.listDef_84 ((a :: l).map x) = (x a).add (aux_sym_1917.listDef_84 (l.map x)) := rfl
    rw [e, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨aux_sym_10855.add hxa.1 ih'.1 hxa.2 ih'.2.1 hd, hxa.2.add ih'.2.1 hd, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [ih'.2.2, M.add _ _ _ _ hxa.2 ih'.2.1 hd]

theorem eq_zero_of_finset_list_lem {ι : Type} [DecidableEq ι] (I : ι → Finset aux_sym_247) (l : List ι) (x y : ι → aux_sym_1917 aux_sym_247) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).AuxNs392 ∧ (x i).AuxNs6217 (I i))
    (hy : ∀ i ∈ l, (y i).AuxNs392 ∧ (y i).AuxNs6217 (I i)) (hxy : ∀ i ∈ l, M.F (x i) ⊞₂ M.F (y i) = 0) :
    M.F (aux_sym_1917.listDef_84 (l.map x)) ⊞₂ M.F (aux_sym_1917.listDef_84 (l.map y)) = 0 := by
  induction l with
  | nil => rw [show aux_sym_1917.listDef_84 (([] : List ι).map x) = aux_sym_1917.aux_sym_256 from rfl,
      show aux_sym_1917.listDef_84 (([] : List ι).map y) = aux_sym_1917.aux_sym_256 from rfl, M.aux_sym_7334, aux_sym_4274]
  | cons a l ih =>
    have h_step_320 := List.nodup_cons.mp hnd
    have h_step_41812 : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j) :=
      fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij
    have hx' : ∀ i ∈ l, (x i).AuxNs392 ∧ (x i).AuxNs6217 (I i) := fun i hi => hx i (List.mem_cons_of_mem a hi)
    have hy' : ∀ i ∈ l, (y i).AuxNs392 ∧ (y i).AuxNs6217 (I i) := fun i hi => hy i (List.mem_cons_of_mem a hi)
    have ih' := ih h_step_320.2 h_step_41812 hx' hy' (fun i hi => hxy i (List.mem_cons_of_mem a hi))
    have aux_sym_10903 := i_union_eq_of_finset_list_lem M I l x h_step_320.2 h_step_41812 hx'
    have aux_sym_4960 := i_union_eq_of_finset_list_lem M I l y h_step_320.2 h_step_41812 hy'
    have hxa := hx a List.mem_cons_self
    have hya := hy a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => h_step_320.1 (he ▸ hj'))
    rw [show aux_sym_1917.listDef_84 ((a :: l).map x) = (x a).add (aux_sym_1917.listDef_84 (l.map x)) from rfl,
      show aux_sym_1917.listDef_84 ((a :: l).map y) = (y a).add (aux_sym_1917.listDef_84 (l.map y)) from rfl,
      M.add _ _ _ _ hxa.2 aux_sym_10903.2.1 hd, M.add _ _ _ _ hya.2 aux_sym_4960.2.1 hd, aux_sym_7494 (M.F (x a)), aux_sym_7494 (M.F (y a))]
    have p1 : aux_sym_10020.aux_sym_5591 (M.F (x a)) (M.F (y a)) (M.F (aux_sym_1917.listDef_84 (l.map x))) := by
      unfold aux_sym_10020.aux_sym_5591
      rw [M.eq_zero_of_finset_lem_58 aux_sym_10903.2.1 hxa.2 hd.symm, M.eq_zero_of_finset_lem_58 aux_sym_10903.2.1 hya.2 hd.symm, add_zero]
    have p2 : aux_sym_10020.aux_sym_5591 (M.F (x a)) (M.F (y a)) (M.F (aux_sym_1917.listDef_84 (l.map y))) := by
      unfold aux_sym_10020.aux_sym_5591
      rw [M.eq_zero_of_finset_lem_58 aux_sym_4960.2.1 hxa.2 hd.symm, M.eq_zero_of_finset_lem_58 aux_sym_4960.2.1 hya.2 hd.symm, add_zero]
    exact (aux_lem_24100 (hxy a List.mem_cons_self) ih' p1 p2).1

theorem eq_of_nnreal_finset_lem (c : ℝ≥0) (g : auxDef_4947) (J : Finset aux_sym_247) :
    c • (aux_sym_788.mk g J).top M = g • M.F (nnrealDef_70 c (aux_sym_1917.F (aux_sym_3124 J))) := by
  have hp : (aux_sym_1917.F (aux_sym_3124 J)).AuxNs392 := by
    have := aux_lem_15041 (aux_sym_1069.of_finset_lem_390 J)
    rwa [eq_of_finset_lem_348] at this
  rw [aux_sym_788.aux_sym_155, eq_of_nnreal_lem_155 M c hp]
  show c • (g • M.F (aux_sym_1917.F (Setoid.ker (aux_sym_9859 J)))) = _
  rw [eq_of_finset_lem_348]
  exact (nnreal_eq_lem_4 M g c _).symm

theorem eq_of_nnreal_finset_lem_2 (c : ℝ≥0) (g : auxDef_4947) (J : Finset aux_sym_247) :
    c • (aux_sym_788.mk g J).aux_sym_191 M = g • M.F (nnrealDef_70 c (aux_sym_1917.aux_sym_8411 ⊤ J)) := by
  rw [eq_of_nnreal_lem_155 M c (of_finset_lem_193 J)]
  exact (nnreal_eq_lem_4 M g c _).symm

theorem eq_zero_of_nnreal_finset_lem_3 (c : ℝ≥0) (J : Finset aux_sym_247) :
    M.F (nnrealDef_70 c (aux_sym_1917.F (aux_sym_3124 J))) ⊞₂ M.F (nnrealDef_70 c (aux_sym_1917.aux_sym_8411 ⊤ J)) = 0 := by
  rw [eq_of_nnreal_lem_155 M c (aux_lem_15041 (aux_sym_1069.of_finset_lem_390 J) |> fun h => by rwa [eq_of_finset_lem_348] at h), eq_of_nnreal_lem_155 M c (of_finset_lem_193 J)]
  exact aux_sym_6440.aux_sym_9799.smul (M.of_finset_lem_219 J) c

end MeasureGaloisNs31

theorem of_nnreal_finset_lem_2 {ι : Type} (s : Finset ι) (g : auxDef_4947) (I : ι → Finset aux_sym_247)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    aux_sym_6440.aux_sym_9799 (h.auxDef_6224 p (aux_sym_4518 s fun i => c i • (aux_sym_788.mk g (I i)).top h.W))
      (h.auxDef_6224 p (aux_sym_4518 s fun i => c i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have h_step_38071 : ∀ J : Finset aux_sym_247, (aux_sym_1917.F (aux_sym_3124 J)).AuxNs392 := fun J => by
    have := aux_lem_15041 (aux_sym_1069.of_finset_lem_390 J)
    rwa [eq_of_finset_lem_348] at this
  have hT : ∀ i ∈ s.toList, (MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.F (aux_sym_3124 (I i)))).AuxNs392 ∧
      (MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.F (aux_sym_3124 (I i)))).AuxNs6217 (I i) := fun i _ =>
    MeasureGaloisNs31.of_nnreal_finset_lem_8 (c i) (h_step_38071 (I i)) (aux_sym_1917.aux_lem_28911 le_rfl)
  have hN : ∀ i ∈ s.toList, (MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.aux_sym_8411 ⊤ (I i))).AuxNs392 ∧
      (MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.aux_sym_8411 ⊤ (I i))).AuxNs6217 (I i) := fun i _ =>
    MeasureGaloisNs31.of_nnreal_finset_lem_8 (c i) (of_finset_lem_193 (I i)) (aux_sym_1917.aux_lem_19386 le_top)
  have h_step_34083 := MeasureGaloisNs31.i_union_eq_of_finset_list_lem h.W I s.toList _ hnd hdis hT
  have aux_sym_1581 := MeasureGaloisNs31.i_union_eq_of_finset_list_lem h.W I s.toList _ hnd hdis hN
  have eT : (aux_sym_4518 s fun i => c i • (aux_sym_788.mk g (I i)).top h.W) =
      g • h.W.F (aux_sym_1917.listDef_84 (s.toList.map fun i => MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.F (aux_sym_3124 (I i))))) := by
    unfold aux_sym_4518
    rw [show (fun i => c i • (aux_sym_788.mk g (I i)).top h.W) =
        fun i => g • h.W.F (MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.F (aux_sym_3124 (I i)))) from
        funext fun i => MeasureGaloisNs31.eq_of_nnreal_finset_lem h.W (c i) g (I i), MeasureGaloisNs31.eq_of_list_lem_39, h_step_34083.2.2]
  have aux_sym_2971 : (aux_sym_4518 s fun i => c i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W) =
      g • h.W.F (aux_sym_1917.listDef_84 (s.toList.map fun i => MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.aux_sym_8411 ⊤ (I i)))) := by
    unfold aux_sym_4518
    rw [show (fun i => c i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W) =
        fun i => g • h.W.F (MeasureGaloisNs31.nnrealDef_70 (c i) (aux_sym_1917.aux_sym_8411 ⊤ (I i))) from
        funext fun i => MeasureGaloisNs31.eq_of_nnreal_finset_lem_2 h.W (c i) g (I i), MeasureGaloisNs31.eq_of_list_lem_39, aux_sym_1581.2.2]
  rw [eT, aux_sym_2971]
  unfold aux_sym_6440.aux_sym_9799
  simp only [AuxStruct53.aux_eq_lem_22]
  rw [h.aux_lem_31005 p, h.aux_lem_31005 p, h.aux_eq_lem_9831 p _ h_step_34083.1, h.aux_eq_lem_9831 p _ aux_sym_1581.1, ← AuxStruct53.aux_eq_lem_10995,
    MeasureGaloisNs31.eq_zero_of_finset_list_lem (h.A.res p.1.P) I s.toList _ _ hnd hdis hT hN
      (fun i _ => MeasureGaloisNs31.eq_zero_of_nnreal_finset_lem_3 (h.A.res p.1.P) (c i) (I i)), AuxStruct53.aux_sym_4690]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2698
