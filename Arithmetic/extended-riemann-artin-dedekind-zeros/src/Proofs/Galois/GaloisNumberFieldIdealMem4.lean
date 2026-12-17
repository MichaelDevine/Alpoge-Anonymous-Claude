module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Convex.ConvexIdealDist
public import Proofs.Ideal.IdealFilterContinuousLe
public import Proofs.Matrix.MatrixIdealRingHom
public import Proofs.Galois.GaloisNumberField2
public import Proofs.Finset.FinsetMod30
public import Proofs.Galois.GaloisNumberFieldNnrealLe3
public import Proofs.Galois.GaloisNumberFieldDistEq9
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureIntegrableGalois
public import Proofs.Measure.MeasureFilterNnrealLe7

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

namespace GaloisNumberFieldNs80

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓}

theorem aux_mem_lem_1446 : (AuxNs423.o : B.T.toAuxStruct262.X) ∈ auxDef_11215 B := by
  have h_step_31796 : B.T.o.pow Unit ∈ B.T.L Unit := B.T.aux_sym_2712 Unit
  have h_step_10594 : B.T.o ∈ B.T.C Unit := by
    have := B.T.fld_1412 Unit h_step_31796
    rwa [aux_sym_223.aux_eq_lem_16223] at this
  refine ⟨B.aux_sym_195.aux_eq_zero_lem_1065, h_step_31796, 0, ?_⟩
  show B.T.aux_sym_9569 0 B.T.o ≤ B.T.o.pow Unit ∧ B.T.o.pow Unit ≤ B.T.aux_sym_9569 (-0) B.T.o
  rw [neg_zero, aux_sym_223.aux_eq_lem_845 h_step_10594, aux_sym_223.aux_eq_lem_16223]
  exact ⟨le_rfl, le_rfl⟩

theorem aux_mem_lem_377 {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) {z : M.F} (hz : auxDef_9217 z) :
    aux_sym_7026 B n z ∈ auxDef_11215 B := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨by rw [aux_eq_lem_2056 hn.2]; exact hn.1, aux_lem_4752 hn.2 ha⟩

theorem mem_of_list_lem_48 {aux_sym_9445 : List M.F} (hb : ∀ z ∈ aux_sym_9445, auxDef_9217 z) {n : B.T.toAuxStruct262.X}
    (hn : n ∈ auxDef_11215 B) : aux_sym_9445.foldl (aux_sym_7026 B) n ∈ auxDef_11215 B := by
  induction aux_sym_9445 generalizing n with
  | nil => exact hn
  | cons z aux_sym_9445 ih =>
    rw [List.foldl_cons]
    exact ih (fun w hw => hb w (List.mem_cons_of_mem z hw))
      (aux_mem_lem_377 hn (hb z List.mem_cons_self))

theorem dist_sum_le_lem_13 {aux_sym_9445 : List M.F} (hc : ∀ z ∈ aux_sym_9445, auxDef_1821 z) (hb : ∀ z ∈ aux_sym_9445, auxDef_9217 z)
    {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) :
    dist (aux_sym_9445.foldl (aux_sym_7026 B) n) AuxNs423.o ≤ dist n AuxNs423.o + (aux_sym_9445.map aux_sym_2804).sum := by
  induction aux_sym_9445 generalizing n with
  | nil => simp
  | cons z aux_sym_9445 ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (aux_mem_lem_377 hn (hb z List.mem_cons_self))
    have h2 := dist_triangle (aux_sym_7026 B n z) n AuxNs423.o
    have h3 := dist_eq_lem_76 hn (hc z List.mem_cons_self)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

theorem sum_le_of_list_lem_7 {aux_sym_9445 : List M.F} (hc : ∀ z ∈ aux_sym_9445, auxDef_1821 z) (hb : ∀ z ∈ aux_sym_9445, auxDef_9217 z)
    {y : M.F} (hy : auxDef_1821 y) (c : ℝ) (hip : ∀ z ∈ aux_sym_9445, -(c * aux_sym_2804 z) ≤ aux_sym_6129 y z)
    {n : B.T.toAuxStruct262.X} (hn : n ∈ auxDef_11215 B) :
    B.aux_sym_195.b y n - c * (aux_sym_9445.map aux_sym_2804).sum ≤ B.aux_sym_195.b y (aux_sym_9445.foldl (aux_sym_7026 B) n) := by
  induction aux_sym_9445 generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, sub_zero]; exact le_rfl
  | cons z aux_sym_9445 ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (fun w hw => hip w (List.mem_cons_of_mem z hw))
      (aux_mem_lem_377 hn (hb z List.mem_cons_self))
    have h2 := aux_le_lem_8508 hn hy (hc z List.mem_cons_self)
    have h3 := hip z List.mem_cons_self
    have e : B.aux_sym_195.b y (List.foldl (aux_sym_7026 B) n (z :: aux_sym_9445)) =
        B.aux_sym_195.b y (List.foldl (aux_sym_7026 B) (aux_sym_7026 B n z) aux_sym_9445) := rfl
    rw [e, List.map_cons, List.sum_cons]
    linarith

theorem sum_le_of_list_lem_12 {aux_sym_9445 : List M.F} (hc : ∀ z ∈ aux_sym_9445, auxDef_1821 z) (hb : ∀ z ∈ aux_sym_9445, auxDef_9217 z)
    {y : M.F} (hy : auxDef_1821 y) (c : ℝ) (hip : ∀ z ∈ aux_sym_9445, -(c * aux_sym_2804 z) ≤ aux_sym_6129 y z) :
    -(c * (aux_sym_9445.map aux_sym_2804).sum) ≤ B.aux_sym_195.b y (aux_sym_9445.foldl (aux_sym_7026 B) AuxNs423.o) :=
  calc -(c * (aux_sym_9445.map aux_sym_2804).sum) = B.aux_sym_195.b y AuxNs423.o - c * (aux_sym_9445.map aux_sym_2804).sum := by
        rw [B.aux_sym_195.aux_eq_zero_lem_492]; ring
    _ ≤ _ := sum_le_of_list_lem_7 hc hb hy c hip aux_mem_lem_1446

end Block

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_5466 (h : AuxStruct6 L) : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) h.W.M := ⟨h.W.act, h.W.fld_1840⟩

theorem eq_of_finset_lem_165 {h : AuxStruct6 L} (g : aux_sym_4202 aux_sym_247) {z : h.W.M.F} (hz : ∃ I : Finset aux_sym_247, AuxNs3832 I ∧ AuxNs6681 I z) :
    (aux_sym_5466 h).aux_sym_4638 (aux_sym_240 g) z = z := by
  obtain ⟨I, hI, h_step_21010⟩ := hz
  obtain ⟨J, aux_sym_5952⟩ := g.2
  have h_step_55918 : Renaming (aux_sym_240 g).1 (J.image (aux_sym_247.aux_sym_240 0)) := of_finset_lem_131 aux_sym_5952
  have hd : Disjoint I (J.image (aux_sym_247.aux_sym_240 0)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hI _ hn m rfl
  exact h_step_21010 (aux_sym_240 g) _ h_step_55918 hd

theorem eq_of_list_lem_124 {h : AuxStruct6 L} {p : aux_sym_360 L} (g : aux_sym_4202 aux_sym_247) {aux_sym_9445 : List h.W.M.F}
    (hz : ∀ z ∈ aux_sym_9445, (aux_sym_5466 h).aux_sym_4638 g z = z) {n : (h.aux_sym_7739 p).T.toAuxStruct262.X} (hn : (h.aux_sym_2198 p).aux_decl_812 g n = n) :
    (h.aux_sym_2198 p).aux_decl_812 g (aux_sym_9445.foldl (aux_sym_7026 (h.aux_sym_7739 p)) n) = aux_sym_9445.foldl (aux_sym_7026 (h.aux_sym_7739 p)) n := by
  induction aux_sym_9445 generalizing n with
  | nil => exact hn
  | cons z aux_sym_9445 ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_
    rw [aux_eq_lem_12628 (h.aux_sym_7739 p) (h.aux_sym_2198 p) (aux_sym_5466 h) (h.aux_sym_8677 p), hn, hz z List.mem_cons_self]

theorem aux_eq_lem_10629 (h : Ext L) (y : h.W.M.F) : ((auxDef_8594 h).φ y).aux_sym_181 = y.aux_sym_181 := by
  show (auxDef_12312 (aux_lem_7224 h) y).aux_sym_181 = y.aux_sym_181
  simp only [auxDef_12312, aux_sym_6440.aux_sym_181, aux_sym_3844.aux_eq_lem_3425]

theorem eq_zero_of_finset_lem_44 (h : Ext L) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) {z : h.W.M.F}
    (hz : ∃ J : Finset aux_sym_247, AuxNs3832 J ∧ AuxNs6681 J z) : aux_sym_6129 ((auxDef_8594 h).φ (h.W.F x)) z = 0 := by
  haveI := h.aux_lem_6289
  obtain ⟨J, aux_sym_5952, hzJ⟩ := hz
  obtain ⟨I, hI⟩ := hx
  have h_step_21010 : AuxNs6681 I (h.W.F x) := of_finset_lem_295 (W := h.W) hI
  obtain ⟨g, hg⟩ := eq_of_finset_lem_406 (aux_lem_7224 h) I
  have heq : (auxDef_8594 h).φ (h.W.F x) = g • h.W.F x := hg _ h_step_21010
  have hN : AuxNs3846 ((auxDef_8594 h).φ (h.W.F x)) := by
    intro q hq
    rw [heq, ← hq g, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, h.W.aux_eq_lem_13580]
    exact aux_lem_3602 (W := h.W) ⟨I, hI⟩ q hq
  have hd : Disjoint (I.image (aux_sym_247.aux_sym_240 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact aux_sym_5952 _ hn' m rfl
  exact eq_zero_of_finset_lem_24 (W := h.W) hd hN (of_finset_lem_69 (aux_lem_7224 h) h_step_21010) hzJ

end Host

end GaloisNumberFieldNs80

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure AuxNs343 (h : AuxStruct6 L) (p : aux_sym_360 L) where
  aux_sym_9445 : List h.W.M.F
  aux_sym_2999 : ∀ z ∈ aux_sym_9445, auxDef_1821 z
  bdd : ∀ z ∈ aux_sym_9445, auxDef_9217 z
  aux_sym_3399 : ∀ z ∈ aux_sym_9445, ∃ I : Finset aux_sym_247, AuxNs3832 I ∧ AuxNs6681 I z

namespace AuxNs343

variable {h : AuxStruct6 L} {p : aux_sym_360 L} (s : AuxNs343 h p)

def aux_sym_283 : (h.aux_sym_7739 p).T.toAuxStruct262.X := s.aux_sym_9445.foldl (aux_sym_7026 (h.aux_sym_7739 p)) AuxNs423.o

def aux_sym_272 : ℝ := (s.aux_sym_9445.map aux_sym_2804).sum

theorem aux_sym_596 : 0 ≤ s.aux_sym_272 :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact dist_nonneg

theorem aux_lem_10371 : s.aux_sym_283 ∈ auxDef_11215 (h.aux_sym_7739 p) :=
  GaloisNumberFieldNs80.mem_of_list_lem_48 s.bdd GaloisNumberFieldNs80.aux_mem_lem_1446

theorem aux_sym_35 (g : aux_sym_4202 aux_sym_247) : (h.aux_sym_2198 p).app (aux_sym_240 g) s.aux_sym_283.pt.1 = s.aux_sym_283.pt.1 :=
  congrArg (fun n : (h.aux_sym_7739 p).T.toAuxStruct262.X => n.pt.1)
    (GaloisNumberFieldNs80.eq_of_list_lem_124 (aux_sym_240 g) (fun z hz => GaloisNumberFieldNs80.eq_of_finset_lem_165 g (s.aux_sym_3399 z hz)) ((h.aux_sym_2198 p).aux_eq_lem_13819 (aux_sym_240 g)))

theorem dist_le_lem_123 : dist s.aux_sym_283 AuxNs423.o ≤ s.aux_sym_272 := by
  have := GaloisNumberFieldNs80.dist_sum_le_lem_13 s.aux_sym_2999 s.bdd (GaloisNumberFieldNs80.aux_mem_lem_1446 (B := h.aux_sym_7739 p))
  rw [dist_self, zero_add] at this
  exact this

theorem aux_le_lem_10426 {y : h.W.M.F} (hy : y.aux_sym_181 = 0) :
    -(aux_sym_2804 (aux_sym_10645 y) * s.aux_sym_272) ≤ (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ y) s.aux_sym_283 := by
  have hc : auxDef_1821 ((auxDef_8594 h.toExt).φ y) := (GaloisNumberFieldNs80.aux_eq_lem_10629 h.toExt y).trans hy
  exact GaloisNumberFieldNs80.sum_le_of_list_lem_12 s.aux_sym_2999 s.bdd hc (aux_sym_2804 (aux_sym_10645 y)) fun z hz => by
    obtain ⟨J, aux_sym_5952, hzJ⟩ := s.aux_sym_3399 z hz
    exact AuxNs5086.le_of_finset_lem_78 h.toExt hy (s.aux_sym_2999 z hz) aux_sym_5952 hzJ

theorem aux_le_lem_6456 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392)
    (h_step_19063 : aux_sym_6440.aux_sym_9799 (h.W.F x) (h.W.F x')) (n : (h.aux_sym_195 p).T.toAuxStruct262.X) (hn : (h.aux_sym_195 p).aux_sym_10069 n = 0) :
    (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ (h.W.F x)) n + (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ (h.W.F x')) n ≤ 0 := by
  haveI := h.aux_lem_6289
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  obtain ⟨g, hg⟩ := eq_of_finset_lem_406 (aux_lem_7224 h.toExt) (I ∪ I')
  have e1 : (auxDef_8594 h.toExt).φ (h.W.F x) = h.W.aux_sym_192 g (h.W.F x) :=
    hg _ ((of_finset_lem_295 (W := h.W) hI).mono Finset.subset_union_left)
  have e2 : (auxDef_8594 h.toExt).φ (h.W.F x') = h.W.aux_sym_192 g (h.W.F x') :=
    hg _ ((of_finset_lem_295 (W := h.W) hI').mono Finset.subset_union_right)
  obtain ⟨n', rfl⟩ : ∃ n' : (h.aux_sym_7739 p).T.toAuxStruct262.X, n' = n := ⟨n, rfl⟩
  have hvol : (h.aux_sym_195 p).aux_sym_10069 ((h.aux_sym_2198 p).aux_decl_812 g⁻¹ n') = 0 := by
    rw [← hn]
    exact (h.aux_sym_2198 p).aux_sym_10069 g⁻¹ n'.pt.2
  have k := GaloisNumberFieldNs24.aux_le_lem_6751 h p ⟨I, hI⟩ ⟨I', hI'⟩ h_step_19063 _ hvol
  have e : (h.aux_sym_2198 p).aux_decl_812 g ((h.aux_sym_2198 p).aux_decl_812 g⁻¹ n') = n' := by
    rw [← (h.aux_sym_2198 p).aux_eq_lem_12260, mul_inv_cancel, (h.aux_sym_2198 p).aux_eq_lem_14918]
  have aux_sym_5336 := h.aux_sym_1591 p g (h.W.F x) ((h.aux_sym_2198 p).aux_decl_812 g⁻¹ n')
  have aux_sym_5555 := h.aux_sym_1591 p g (h.W.F x') ((h.aux_sym_2198 p).aux_decl_812 g⁻¹ n')
  rw [e] at aux_sym_5336 aux_sym_5555
  rw [e1, e2, aux_sym_5336, aux_sym_5555]
  exact k

theorem aux_le_lem_8015 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392)
    (h_step_19063 : aux_sym_6440.aux_sym_9799 (h.W.F x) (h.W.F x')) :
    0 ≤ (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ (h.W.F x)) s.aux_sym_283 +
      (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ (h.W.F x')) s.aux_sym_283 := by
  have key : ∀ {u : aux_sym_1917 aux_sym_247}, u.AuxNs392 → 0 ≤ (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ (h.W.F u)) s.aux_sym_283 := by
    intro u hu
    have hc : auxDef_1821 ((auxDef_8594 h.toExt).φ (h.W.F u)) :=
      (GaloisNumberFieldNs80.aux_eq_lem_10629 h.toExt _).trans (h.W.aux_eq_zero_lem_665 hu).1
    have := GaloisNumberFieldNs80.sum_le_of_list_lem_12 (B := h.aux_sym_7739 p) s.aux_sym_2999 s.bdd hc 0
      (fun z hz => by rw [GaloisNumberFieldNs80.eq_zero_of_finset_lem_44 h.toExt hu (s.aux_sym_3399 z hz)]; simp)
    rw [zero_mul, neg_zero] at this
    exact this
  exact add_nonneg (key hx) (key hx')

end AuxNs343

end aux_sym_10207.AuxNs1824
