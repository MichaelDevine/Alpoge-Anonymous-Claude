module
public import Proofs.Topology.TendstoNhdsFilter26
public import Proofs.Topology.FilterEnnrealNnrealMem
public import Proofs.Topology.TendstoNhdsFilterEq10
import Proofs.Measure.MeasureMatrixTendstoMem3
import Proofs.Measure.MeasureIntegrableIntegralEqZero9
import Proofs.Measure.MeasureMatrixSubmoduleIff2
import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5924

open aux_sym_4249 aux_sym_10207.AuxNs1824 aux_sym_10207.AuxNs1824.aux_sym_223

section AuxNs4561

variable {L : Type*} [Lattice L] [AuxNs3889 L]

theorem aux_mono_lem_159 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ AuxNs3889.shift s a) :
    Monotone fun r : ℝ => AuxNs3889.shift r a := by
  intro r r' hr
  show AuxNs3889.shift r a ≤ AuxNs3889.shift r' a
  have e : AuxNs3889.shift r' a = AuxNs3889.shift r (AuxNs3889.shift (r' - r) a) := by
    rw [← AuxNs3889.shift_add, show r + (r' - r) = r' by ring]
  rw [e]
  exact (AuxNs3889.shift r).monotone (ha _ (sub_nonneg.2 hr))

theorem integrable_lem_28 {p b c : L} {E : ℝ} (hb : ∀ s, 0 ≤ s → b ≤ AuxNs3889.shift s b)
    (hcb : c ≤ AuxNs3889.shift E b)
    (hi : IntegrableOn (fun r => AuxStruct315.rel (AuxNs3889.shift E p) (AuxNs3889.shift r c)) (Set.Ioi 0)) :
    IntegrableOn (fun r => AuxStruct315.rel p (AuxNs3889.shift r b)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => AuxStruct315.rel p (AuxNs3889.shift r b) :=
      fun r r' hr => AuxStruct315.aux_le_lem_9646 p (aux_mono_lem_159 hb hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (AuxStruct315.aux_le_lem_9282 _ _)]
    calc AuxStruct315.rel p (AuxNs3889.shift r b)
        = AuxStruct315.rel (AuxNs3889.shift E p) (AuxNs3889.shift E (AuxNs3889.shift r b)) :=
          (AuxNs3889.aux_eq_lem_7064 E _ _).symm
      _ ≤ AuxStruct315.rel (AuxNs3889.shift E p) (AuxNs3889.shift r c) := by
          refine AuxStruct315.aux_le_lem_9646 _ ?_
          rw [AuxNs3889.aux_eq_lem_10226]
          exact (AuxNs3889.shift r).monotone hcb

theorem integrable_lem_53 {p b c : L} {E : ℝ} (hp : ∀ s, 0 ≤ s → p ≤ AuxNs3889.shift s p)
    (hbc : b ≤ AuxNs3889.shift E c)
    (hi : IntegrableOn (fun r => AuxStruct315.rel c (AuxNs3889.shift r (AuxNs3889.shift (-E) p))) (Set.Ioi 0)) :
    IntegrableOn (fun r => AuxStruct315.rel b (AuxNs3889.shift r p)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => AuxStruct315.rel b (AuxNs3889.shift r p) :=
      fun r r' hr => AuxStruct315.aux_le_lem_9646 b (aux_mono_lem_159 hp hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (AuxStruct315.aux_le_lem_9282 _ _)]
    calc AuxStruct315.rel b (AuxNs3889.shift r p) ≤ AuxStruct315.rel (AuxNs3889.shift E c) (AuxNs3889.shift r p) :=
          AuxStruct315.aux_le_lem_5168 hbc _
      _ = AuxStruct315.rel (AuxNs3889.shift (-E) (AuxNs3889.shift E c)) (AuxNs3889.shift (-E) (AuxNs3889.shift r p)) :=
          (AuxNs3889.aux_eq_lem_7064 (-E) _ _).symm
      _ = AuxStruct315.rel c (AuxNs3889.shift r (AuxNs3889.shift (-E) p)) := by
          rw [AuxNs3889.aux_eq_lem_9899, AuxNs3889.aux_eq_lem_10226]

end AuxNs4561

variable {T : aux_sym_223} {Λ : T.Sub Unit}

theorem aux_mem_lem_2553 : T.o ∈ T.C Unit := by
  have h := T.fld_1412 Unit (T.aux_sym_2712 Unit)
  rwa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] at h

theorem aux_eq_lem_10383 (E : ℝ) (A : T.L Unit) : (T.shift E Unit A).1 = T.aux_sym_9569 (-E) A.1 := by
  rw [T.fld_178 (-E) A, neg_neg]

theorem aux_sym_10791 (h : AuxNs311 T Λ) (a b : T.L Unit) :
    AuxStruct315.rel (L := ↥((T.aux_sym_4025 Λ h).L Unit)) a b = AuxStruct315.rel a b := by
  have e1 := AuxStruct262.ennreal_eq_lem_27 (N := (T.aux_sym_4025 Λ h).toAuxStruct262) (ι := Unit) a b
  have e2 := AuxStruct262.ennreal_eq_lem_27 (N := T.toAuxStruct262) (ι := Unit) a b
  exact (ENNReal.ofReal_eq_ofReal_iff (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _)).mp (e1.symm.trans e2)

theorem aux_eq_lem_8285 (h : AuxNs311 T Λ) (r : ℝ) (b : T.L Unit) :
    AuxNs3889.shift (L := ↥(T.L Unit)) r b = AuxNs3889.shift (L := ↥((T.aux_sym_4025 Λ h).L Unit)) r b :=
  (@id (AuxNs3889.shift (L := ↥(T.L Unit)) r b = T.shift r Unit b) rfl).trans
    (@id (AuxNs3889.shift (L := ↥((T.aux_sym_4025 Λ h).L Unit)) r b = T.shift r Unit b) rfl).symm

theorem aux_lem_3998 (h : AuxNs311 T Λ) (a b : T.L Unit) (r : ℝ) :
    AuxStruct315.rel (L := ↥(T.L Unit)) a (AuxNs3889.shift (L := ↥(T.L Unit)) r b) =
      AuxStruct315.rel (L := ↥((T.aux_sym_4025 Λ h).L Unit)) a (AuxNs3889.shift (L := ↥((T.aux_sym_4025 Λ h).L Unit)) r b) :=
  (congrArg (AuxStruct315.rel (L := ↥(T.L Unit)) a) (aux_eq_lem_8285 h r b)).trans
    (aux_sym_10791 h a (AuxNs3889.shift (L := ↥((T.aux_sym_4025 Λ h).L Unit)) r b)).symm

theorem aux_le_lem_898 (h : AuxNs311 T Λ) {E : ℝ} (hb : T.aux_sym_388 Λ E) :
    (⟨Λ.pow Unit, aux_mem_lem_358 h Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨T.o.pow Unit, T.aux_sym_2712 Unit⟩ := by
  show Λ.pow Unit ≤ (T.shift E Unit ⟨T.o.pow Unit, T.aux_sym_2712 Unit⟩).1
  rw [aux_eq_lem_10383]
  show Λ.pow Unit ≤ T.aux_sym_9569 (-E) (T.o.pow Unit)
  rw [aux_sym_4249.aux_sym_223.aux_eq_lem_16223, aux_sym_4249.aux_sym_223.aux_eq_lem_16223]
  exact hb.2

theorem aux_le_lem_10632 (h : AuxNs311 T Λ) {E : ℝ} (hb : T.aux_sym_388 Λ E) :
    (⟨T.o.pow Unit, T.aux_sym_2712 Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨Λ.pow Unit, aux_mem_lem_358 h Unit⟩ := by
  show T.o.pow Unit ≤ (T.shift E Unit ⟨Λ.pow Unit, aux_mem_lem_358 h Unit⟩).1
  rw [aux_eq_lem_10383]
  show T.o.pow Unit ≤ T.aux_sym_9569 (-E) (Λ.pow Unit)
  rw [aux_sym_4249.aux_sym_223.aux_eq_lem_16223, aux_sym_4249.aux_sym_223.aux_eq_lem_16223]
  have h_step_10594 : T.o ∈ T.C Unit := aux_mem_lem_2553
  have h_step_55480 : Λ ∈ T.C Unit := T.fld_1412 Unit h.1
  have e : T.aux_sym_9569 (-E) (T.aux_sym_9569 E T.o) = T.o := by
    rw [← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ h_step_10594, neg_add_cancel, aux_sym_4249.aux_sym_223.aux_eq_lem_845 h_step_10594]
  calc T.o = T.aux_sym_9569 (-E) (T.aux_sym_9569 E T.o) := e.symm
    _ ≤ T.aux_sym_9569 (-E) Λ := (aux_sym_4249.aux_sym_223.aux_sym_4375 (-E) (T.aux_sym_7336 E _ h_step_10594) h_step_55480).mpr hb.1

end aux_sym_10207.AuxNs1824.AuxNs5924

namespace aux_sym_10207.AuxNs1824.aux_sym_223

open aux_sym_4249 aux_sym_10207.AuxNs1824.AuxNs5924

variable {T : aux_sym_223} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

def aux_sym_2926 (h : AuxNs311 T Λ) : ℝ := max 0 h.2.choose

theorem aux_le_lem_885 (h : AuxNs311 T Λ) : 0 ≤ aux_sym_2926 h := le_max_left _ _

theorem aux_lem_4337 (h : AuxNs311 T Λ) : T.aux_sym_388 Λ (aux_sym_2926 h) := by
  have h_step_10594 : T.o ∈ T.C Unit := aux_mem_lem_2553
  obtain ⟨h1, h2⟩ := h.2.choose_spec
  exact And.intro ((aux_sym_4249.aux_sym_223.aux_sym_9837 (le_max_right 0 _) h_step_10594).trans h1)
    (h2.trans (aux_sym_4249.aux_sym_223.aux_sym_9837 (neg_le_neg (le_max_right 0 _)) h_step_10594))

theorem integrable_lem_27 (h : AuxNs311 T Λ) (x : (T.aux_sym_4025 Λ h).toAuxStruct262.X) :
    IntegrableOn (fun r => AuxStruct315.rel (⟨x.pt.1, x.pt.2⟩ : T.L Unit)
      (AuxNs3889.shift r (AuxNs3889.base : T.L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => AuxStruct315.rel (AuxNs3889.base : T.L Unit)
      (AuxNs3889.shift r (⟨x.pt.1, x.pt.2⟩ : T.L Unit))) (Set.Ioi 0) := by
  have hb := aux_lem_4337 h
  constructor
  · refine integrable_lem_28 (E := aux_sym_2926 h) (c := (AuxNs3889.base : (T.aux_sym_4025 Λ h).L Unit))
      (fun s hs => AuxNs3889.fld_2838 s hs) (aux_le_lem_898 h hb) ?_
    exact (AuxNs423.integrable_lem_89 (aux_sym_2926 h) x).1.congr_fun (by intro r _; exact aux_sym_10791 h _ _) measurableSet_Ioi
  · refine integrable_lem_53 (E := aux_sym_2926 h) (c := (AuxNs3889.base : (T.aux_sym_4025 Λ h).L Unit))
      (fun s hs => x.chain s hs) (aux_le_lem_10632 h hb) ?_
    exact (AuxNs423.integrable_lem_89 (-aux_sym_2926 h) x).2.congr_fun (by intro r _; exact aux_sym_10791 h _ _) measurableSet_Ioi

theorem aux_lem_20445 (h : AuxNs311 T Λ) (x : T.toAuxStruct262.X) :
    IntegrableOn (fun r => AuxStruct315.rel (⟨x.pt.1, x.pt.2⟩ : (T.aux_sym_4025 Λ h).L Unit)
      (AuxNs3889.shift r (AuxNs3889.base : (T.aux_sym_4025 Λ h).L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => AuxStruct315.rel (AuxNs3889.base : (T.aux_sym_4025 Λ h).L Unit)
      (AuxNs3889.shift r (⟨x.pt.1, x.pt.2⟩ : (T.aux_sym_4025 Λ h).L Unit))) (Set.Ioi 0) := by
  have hb := aux_lem_4337 h
  constructor
  · refine integrable_lem_28 (E := aux_sym_2926 h) (c := (AuxNs3889.base : T.L Unit))
      (fun s hs => AuxNs3889.fld_2838 s hs) (aux_le_lem_10632 h hb) ?_
    exact (AuxNs423.integrable_lem_89 (aux_sym_2926 h) x).1.congr_fun (by intro r _; exact (aux_sym_10791 h _ _).symm)
      measurableSet_Ioi
  · refine integrable_lem_53 (E := aux_sym_2926 h) (c := (AuxNs3889.base : T.L Unit))
      (fun s hs => x.chain s hs) (aux_le_lem_898 h hb) ?_
    exact (AuxNs423.integrable_lem_89 (-aux_sym_2926 h) x).2.congr_fun (by intro r _; exact (aux_sym_10791 h _ _).symm)
      measurableSet_Ioi

def auxDef_12979 (h : AuxNs311 T Λ) (x : (T.aux_sym_4025 Λ h).toAuxStruct262.X) : T.toAuxStruct262.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrable_lem_27 h x).1, (integrable_lem_27 h x).2⟩

def auxDef_2881 (h : AuxNs311 T Λ) (x : T.toAuxStruct262.X) : (T.aux_sym_4025 Λ h).toAuxStruct262.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (aux_lem_20445 h x).1, (aux_lem_20445 h x).2⟩

theorem aux_lem_2633 (h : AuxNs311 T Λ) : Isometry (auxDef_12979 h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have key : ∀ (u v : (T.aux_sym_4025 Λ h).toAuxStruct262.X) (r : ℝ),
      AuxNs423.aux_sym_3447 (auxDef_12979 h u) (auxDef_12979 h v) r = AuxNs423.aux_sym_3447 u v r := fun u v r =>
    calc AuxNs423.aux_sym_3447 (auxDef_12979 h u) (auxDef_12979 h v) r
        = AuxStruct315.rel (L := ↥(T.L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (AuxNs3889.shift (L := ↥(T.L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) := rfl
      _ = AuxStruct315.rel (L := ↥((T.aux_sym_4025 Λ h).L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (AuxNs3889.shift (L := ↥((T.aux_sym_4025 Λ h).L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) :=
          aux_lem_3998 h _ _ r
      _ = AuxNs423.aux_sym_3447 u v r := rfl
  rw [AuxNs423.integral_dist_eq_lem_3, AuxNs423.integral_dist_eq_lem_3]
  simp only [key]

theorem aux_eq_lem_7252 (h : AuxNs311 T Λ) (x : (T.aux_sym_4025 Λ h).toAuxStruct262.X) : (auxDef_12979 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((auxDef_12979 h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

theorem aux_eq_lem_12075 (h : AuxNs311 T Λ) (x : T.toAuxStruct262.X) : (auxDef_2881 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((auxDef_2881 h x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.aux_sym_4025 Λ h).L Unit)) rfl)

theorem aux_eq_lem_10956 (h : AuxNs311 T Λ) (x : (T.aux_sym_4025 Λ h).toAuxStruct262.X) : auxDef_2881 h (auxDef_12979 h x) = x :=
  AuxNs423.ext (Subtype.ext ((aux_eq_lem_12075 h (auxDef_12979 h x)).trans (aux_eq_lem_7252 h x)))

theorem aux_eq_lem_861 (h : AuxNs311 T Λ) (x : T.toAuxStruct262.X) : auxDef_12979 h (auxDef_2881 h x) = x :=
  AuxNs423.ext (Subtype.ext ((aux_eq_lem_7252 h (auxDef_2881 h x)).trans (aux_eq_lem_12075 h x)))

def aux_sym_79 (h : AuxNs311 T Λ) : (T.aux_sym_4025 Λ h).toAuxStruct262.X ≃ᵢ T.toAuxStruct262.X where
  toFun := auxDef_12979 h
  invFun := auxDef_2881 h
  left_inv := aux_eq_lem_10956 h
  right_inv := aux_eq_lem_861 h
  isometry_toFun := aux_lem_2633 h

@[simp] theorem aux_eq_lem_5090 (h : AuxNs311 T Λ) (x : (T.aux_sym_4025 Λ h).toAuxStruct262.X) : (aux_sym_79 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((aux_sym_79 h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

@[simp] theorem aux_eq_lem_16575 (h : AuxNs311 T Λ) (x : T.toAuxStruct262.X) : ((aux_sym_79 h).symm x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id (((aux_sym_79 h).symm x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.aux_sym_4025 Λ h).L Unit)) rfl)

theorem aux_eq_lem_1187 (h : AuxNs311 T Λ) : (aux_sym_79 h AuxNs423.o).pt.1 = Λ :=
  (aux_eq_lem_5090 h AuxNs423.o).trans (aux_sym_4249.aux_sym_223.aux_eq_lem_16223 Λ)

def auxDef_10758 (h : AuxNs311 T Λ) (S : T.Sub ι) : T.Sub ι := Λ.pow ι ⊓ T.aux_sym_9569 (-aux_sym_2926 h) S

theorem aux_eq_lem_14340 (h : AuxNs311 T Λ) {S : T.Sub ι} (hS : T.AuxNs94 S) {E : ℝ} (hE : aux_sym_2926 h ≤ E) :
    Λ.pow ι ⊓ T.aux_sym_9569 (-E) S = auxDef_10758 h S := by
  have hSC : S ∈ T.C ι := hS.1
  have h_step_10594 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
  have hle : Λ.pow ι ≤ T.aux_sym_9569 (-aux_sym_2926 h) (T.o.pow ι) := by
    rw [aux_sym_4249.aux_sym_223.aux_lem_31648 _ aux_mem_lem_2553]
    exact aux_sym_4249.AuxStruct26.Sub.aux_lem_22845 (aux_lem_4337 h).2
  have key : T.aux_sym_9569 (-E) S ⊓ T.aux_sym_9569 (-aux_sym_2926 h) (T.o.pow ι) = T.aux_sym_9569 (-aux_sym_2926 h) S := by
    have e := congrArg (T.aux_sym_9569 (-E)) (hS.2.2 (E - aux_sym_2926 h) (sub_nonneg.2 hE))
    rw [aux_sym_4249.aux_sym_223.aux_eq_lem_5686 _ hSC (T.aux_sym_7336 _ _ h_step_10594), ← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ h_step_10594, ← aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ hSC,
      show -E + (E - aux_sym_2926 h) = -aux_sym_2926 h by ring] at e
    exact e
  unfold auxDef_10758
  calc Λ.pow ι ⊓ T.aux_sym_9569 (-E) S = (Λ.pow ι ⊓ T.aux_sym_9569 (-aux_sym_2926 h) (T.o.pow ι)) ⊓ T.aux_sym_9569 (-E) S := by
        rw [inf_eq_left.2 hle]
    _ = Λ.pow ι ⊓ (T.aux_sym_9569 (-E) S ⊓ T.aux_sym_9569 (-aux_sym_2926 h) (T.o.pow ι)) := by
        rw [inf_assoc, inf_comm (T.aux_sym_9569 (-aux_sym_2926 h) (T.o.pow ι))]
    _ = Λ.pow ι ⊓ T.aux_sym_9569 (-aux_sym_2926 h) S := by rw [key]

theorem aux_le_lem_1005 (h : AuxNs311 T Λ) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (hle : S ≤ S') :
    auxDef_10758 h S ≤ auxDef_10758 h S' := by
  exact inf_le_inf_left _ ((aux_sym_4249.aux_sym_223.aux_sym_4375 _ hS hS').mpr hle)

theorem aux_eq_lem_14824 (h : AuxNs311 T Λ) {S : T.Sub ι} (hS : T.AuxNs94 S) :
    (T.aux_sym_4025 Λ h).AuxNs94 (auxDef_10758 (T := T) h S) ∧ (T.aux_sym_4025 Λ h).aux_sym_332 (auxDef_10758 (T := T) h S) = T.aux_sym_332 S := by
  exact aux_eq_lem_5127 h (aux_le_lem_885 h) (aux_lem_4337 h) hS

theorem aux_eq_lem_13762 (h : AuxNs311 T Λ) {S : T.Sub ι} (hS : T.AuxNs94 S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.aux_sym_4025 Λ h).aux_sym_6907 (auxDef_10758 (T := T) h S) n = T.aux_sym_6907 S n - T.aux_sym_6907 S Λ := by
  exact aux_eq_lem_3704 h (aux_le_lem_885 h) (aux_lem_4337 h) hS hn

theorem aux_eq_lem_16164 (h : AuxNs311 T Λ) {κ : Type} [Fintype κ] {S : T.Sub ι} {S' : T.Sub κ} (hS : T.AuxNs94 S)
    (hS' : T.AuxNs94 S') : auxDef_10758 h (S.aux_sym_6126 S') = (auxDef_10758 h S).aux_sym_6126 (auxDef_10758 h S') := by
  unfold auxDef_10758
  rw [aux_sym_4249.aux_sym_223.aux_eq_lem_5407 _ hS.1 hS'.1, aux_sym_4249.AuxStruct26.Sub.aux_eq_lem_568, aux_sym_4249.AuxStruct26.Sub.aux_eq_lem_6102]

end aux_sym_10207.AuxNs1824.aux_sym_223
