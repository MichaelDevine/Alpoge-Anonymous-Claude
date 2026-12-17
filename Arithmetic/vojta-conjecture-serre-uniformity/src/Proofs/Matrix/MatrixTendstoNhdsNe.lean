module

public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixEnnrealCardLe
public import Proofs.Topology.TendstoNhdsFilterLe6

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs5586
open AuxStruct26 AuxStruct26.Sub aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem aux_ne_lem_109 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨aux_ne_lem_189 hS, (T.fin _ (aux_mem_lem_1060 φ (T.aux_sym_2712 ι))).2⟩)
    (T.aux_le_lem_7259 _ _ _)

theorem aux_le_lem_3613 (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.aux_sym_3447 S φ ≤ T.aux_sym_3447 S' φ :=
  ENNReal.toReal_mono (aux_ne_lem_109 hS' φ) (T.aux_le_lem_5168 h _)

theorem aux_le_lem_3545 (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.aux_sym_332 S ≤ T.aux_sym_332 S' := aux_le_lem_3613 hS' h 1

theorem aux_lem_24490 (hS : T.AuxNs94 S) : T.aux_decl_279 S = S :=
  le_antisymm (aux_lem_10835 hS.1 hS le_rfl) (tendsto_nhds_le_lem_5 hS.1 hS.2.1).2.1

theorem le_of_matrix_lem_27 (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (aux_lem_91 t h).trans (le_of_matrix_lem_94 t T.o)

theorem aux_le_lem_427 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.aux_sym_3447 S φ ≤ (T.rel S (T.aux_sym_3054 φ S')).toReal + T.aux_sym_3447 S' φ := by
  have h := T.aux_le_lem_7259 S (T.aux_sym_3054 φ S') (T.aux_sym_9569 φ (T.o.pow ι))
  rw [aux_sym_3054, T.aux_eq_lem_15046] at h
  have fin : T.rel S (T.aux_sym_3054 φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (aux_ne_lem_109 hS φ) (T.aux_le_lem_9646 S le_sup_right)
  rw [aux_sym_3447, aux_sym_3447, ← ENNReal.toReal_add fin (aux_ne_lem_109 hS' φ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, aux_ne_lem_109 hS' φ⟩) h

theorem tendsto_nhds_of_filter_lem_3 {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.AuxNs94 (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.aux_sym_3447 (A x) φ) l (𝓝 (T.aux_sym_3447 S φ))) :
    T.AuxNs94 S ∧ Tendsto (fun x => T.aux_sym_332 (A x)) l (𝓝 (T.aux_sym_332 S)) := by
  refine ⟨(aux_iff_lem_1072 hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, h 1⟩
  exact ((h 1).const_mul φ).congr fun x => ((aux_iff_lem_1072 (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm

theorem tendsto_nhds_le_lem_13 {A : ℕ → T.Sub ι} (hA : ∀ n, T.AuxNs94 (A n)) (mono : Monotone A) :
    ∃ S, T.AuxNs94 S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.aux_sym_332 (A n)) atTop (𝓝 (T.aux_sym_332 S)) := by
  obtain ⟨⟨hS, le, lub⟩, lim⟩ := tendsto_nhds_of_nnreal_lem_14 (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun _ => (hA _).1)
    (mono.comp Nat.floor_mono) aux_mem_lem_2553 fun _ => (hA _).2.1
  set S := T.auxDef_54 (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have le' : ∀ n, A n ≤ S := fun n => le _ ⟨n, by simp⟩
  have ho : S ≤ T.o.pow ι := lub _ aux_mem_lem_2553 (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, le', h.2⟩) (tendsto_nhds_of_filter_lem_3 hA hS ho fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel S (T.aux_sym_3054 φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim'.const_sub (T.aux_sym_3447 S φ)) tendsto_const_nhds
    (fun n => ?_) fun n => aux_le_lem_3613 hS (le' n) φ
  exact sub_le_iff_le_add'.2 (aux_le_lem_427 hS (hA n).1 φ)

theorem tendsto_nhds_le_lem_15 {A : ℕ → T.Sub ι} (hA : ∀ n, T.AuxNs94 (A n)) (anti : Antitone A) :
    ∃ S, T.AuxNs94 S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.aux_sym_332 (A n)) atTop (𝓝 (T.aux_sym_332 S)) := by
  obtain ⟨⟨hS, le, -⟩, lim⟩ := tendsto_nhds_lem_95 (A := fun t : ℝ => A ⌊t⌋₊) (fun _ => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.aux_sym_9910 (Set.range fun t : ℝ => A ⌊t⌋₊)
  have le' : ∀ n, S ≤ A n := fun n => le _ ⟨n, by simp⟩
  refine (fun h => ⟨S, h.1, le', h.2⟩) (tendsto_nhds_of_filter_lem_3 hA hS ((le' 0).trans (hA 0).2.1) fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel (A n) (T.aux_sym_3054 φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim'.add_const (T.aux_sym_3447 S φ))
    (fun n => aux_le_lem_3613 (hA n).1 (le' n) φ) fun n => aux_le_lem_427 (hA n).1 hS φ

variable (T ι) in
def auxDef_6777 : Type := {S : T.Sub ι // T.AuxNs94 S}

def auxDef_7512 (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : auxDef_6777 T ι := ⟨T.aux_decl_279 S, (tendsto_nhds_le_lem_5 hS ho).1⟩

instance : SemilatticeInf (auxDef_6777 T ι) := Subtype.semilatticeInf fun _ _ => AuxNs94.aux_decl_208

theorem aux_le_lem_2404 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (auxDef_7512 S hS ho).1 := (tendsto_nhds_le_lem_5 hS ho).2.1

instance : Lattice (auxDef_6777 T ι) where
  sup X Y := auxDef_7512 (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (aux_le_lem_2404 _ _)
  le_sup_right _ _ := le_sup_right.trans (aux_le_lem_2404 _ _)
  sup_le X Y Z h h' := aux_lem_10835 ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (auxDef_6777 T ι))

theorem aux_eq_lem_15020 (X Y : auxDef_6777 T ι) : T.aux_sym_332 (X ⊔ Y).1 + T.aux_sym_332 (X ⊓ Y).1 = T.aux_sym_332 X.1 + T.aux_sym_332 Y.1 := by
  have e := aux_eq_lem_11492 X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [aux_lem_24490 X.2, aux_lem_24490 Y.2, aux_lem_24490 (X.2.aux_decl_208 Y.2)] at e

theorem aux_lem_4141 : StrictMono fun X : auxDef_6777 T ι => T.aux_sym_332 X.1 := fun X Y h =>
  lt_of_not_ge fun h' => h.ne (Subtype.ext (X.2.aux_eq_lem_154 Y.2 h.le h'))

instance : AuxStruct315 (auxDef_6777 T ι) where
  val X := T.aux_sym_332 X.1
  aux_sym_4634 := aux_eq_lem_15020
  strict := aux_lem_4141
  up A h _ := (tendsto_nhds_le_lem_13 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (tendsto_nhds_le_lem_15 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def auxDef_7856 (t : Matrix κ ι ℤ) (X : auxDef_6777 T ι) : auxDef_6777 T κ :=
  auxDef_7512 (X.1.map t) (T.matrix_fld_28 t _ X.2.1) (le_of_matrix_lem_27 t X.2.2.1)

theorem mono_of_matrix_lem (t : Matrix κ ι ℤ) : Monotone (auxDef_7856 (T := T) t) := fun X Y h =>
  aux_lem_10835 (T.matrix_fld_28 t _ X.2.1) (auxDef_7856 t Y).2 ((aux_lem_91 t h).trans (aux_le_lem_2404 _ _))

theorem eq_of_matrix_lem_746 (hS : T.AuxNs94 S) (t : Matrix κ ι ℤ) :
    T.aux_sym_332 S = T.aux_sym_332 (T.aux_decl_279 (S.map t)) + T.aux_sym_332 (S ⊓ aux_sym_254 t ⊥) := by
  have e := eq_of_matrix_lem_511 t hS.1 hS.2.1
  rwa [aux_lem_24490 hS, aux_lem_24490 (hS.aux_sym_1331 t aux_lem_25738.1)] at e

theorem le_of_matrix_lem_180 (t : Matrix κ ι ℤ) (X Y : auxDef_6777 T ι) : AuxStruct315.aux_decl_247 (auxDef_7856 t X) (auxDef_7856 t Y) ≤ AuxStruct315.aux_decl_247 X Y := by
  refine AuxStruct315.aux_le_lem_8386 (mono_of_matrix_lem t) (fun X Y h => ?_) X Y
  have h' : T.aux_sym_332 (Y.1 ⊓ aux_sym_254 t ⊥) ≤ T.aux_sym_332 (X.1 ⊓ aux_sym_254 t ⊥) :=
    aux_le_lem_3545 (X.2.aux_sym_1331 t aux_lem_25738.1).1 (inf_le_inf_right _ h)
  change T.aux_sym_332 (T.aux_decl_279 (X.1.map t)) - T.aux_sym_332 (T.aux_decl_279 (Y.1.map t)) ≤ T.aux_sym_332 X.1 - T.aux_sym_332 Y.1
  linarith [eq_of_matrix_lem_746 X.2 t, eq_of_matrix_lem_746 Y.2 t]

end AuxNs5586
end aux_sym_4249
