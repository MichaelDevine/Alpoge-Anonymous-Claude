module

public import Proofs.Measure.MeasureFilterDist20
public import Proofs.Measure.MeasurePolyMatrixDefs6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs478
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} (c : aux_sym_10033.AuxNs66 M)

theorem aux_lem_13120 (x : M.F) : aux_sym_6440.AuxNs5301 c.z c.z' (c.aux_sym_10573.aux_sym_4638 x) := fun a => c.aux_lem_19189 (x.step a)

theorem aux_eq_lem_16593 {x : M.F} (h : aux_sym_6440.AuxNs5301 c.z c.z' x) : c.aux_sym_10573.aux_sym_4638 x = x :=
  aux_sym_6440.ext (funext fun a => c.aux_eq_lem_15472 (h a))

theorem of_nnreal_lem_110 {x : M.F} {B : ℝ} (hx : aux_sym_6440.AuxNs381 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : aux_sym_6440.AuxNs5301 c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := aux_le_lem_4296 hx (Λ • c.z) s
  rw [aux_sym_6440.aux_sym_10291 h₀] at lo hi
  have aux_sym_10411 : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine aux_lem_27556 c.aux_sym_2786 fun a => ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

theorem eq_of_nnreal_lem_148 {x : M.F} {B : ℝ} (hx : aux_sym_6440.AuxNs381 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.aux_sym_10573.aux_sym_4638 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := aux_eq_lem_16593 c c.aux_sym_2786.aux_sym_5519
  rw [← aux_eq_lem_16593 c (of_nnreal_lem_110 c hx h₀ hΛ), aux_eq_lem_12456, eq_of_nnreal_lem_454, hz]
  rw [eq_of_nnreal_lem_454, hz, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, c.aux_eq_lem_11726]

theorem eq_of_nnreal_lem_244 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z'))
    {x : M.F} {B : ℝ≥0} (hx : aux_sym_6440.AuxNs381 x B) (hip : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 c.z) = aux_sym_6129 x c.z)
    (hk : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z') (d.aux_sym_4638 x)) : d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 x) = d.aux_sym_4638 x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := aux_eq_lem_854 d hd (aux_lem_13120 c x)
  have e := congrArg d.aux_sym_4638 (eq_of_nnreal_lem_148 c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [aux_eq_lem_12456 d (by rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, kin.2.1]),
    aux_eq_lem_12456 d (by rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, hip]), eq_of_nnreal_lem_454] at e
  exact (hd.smul Λ).aux_lem_114 (hd.of_nnreal_lem_149 kin.1 Λ) (hd.of_nnreal_lem_149 hk Λ) e

theorem aux_eq_lem_10121 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z')) {x : M.F}
    (hip : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 c.z) ≤ aux_sym_6129 x c.z)
    (hk : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z') (d.aux_sym_4638 x)) : d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 x) = d.aux_sym_4638 x := by
  have lim : Tendsto (fun n : ℕ => x.aux_decl_133 n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using aux_sym_6440.tendsto_nhds_lem_263 x)
  have e (n : ℕ) : d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 (x.aux_decl_133 n)) = d.aux_sym_4638 (x.aux_decl_133 n) := by
    have hs := of_nnreal_lem_341 (n : ℝ≥0) x
    refine eq_of_nnreal_lem_244 c d hd (aux_sym_6440.of_nnreal_lem_371 x n) ?_ ((hs.aux_sym_10573 d).aux_sym_10934 hd hk)
    rw [aux_sym_876, hs.aux_eq_lem_11726 d (by rwa [aux_sym_876, aux_sym_876 c.z]), aux_sym_876]
  have l₁ := (((aux_lem_23895 d).continuous.comp (aux_lem_23895 c.aux_sym_10573).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((aux_lem_23895 d).continuous.tendsto x).comp lim)

theorem aux_eq_lem_10913 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (h : a.aux_sym_4638 g c.z = c.z)
    (h' : a.aux_sym_4638 g c.z' = c.z') (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.aux_sym_10573.aux_sym_8744 ι ((a.hom g).app ι S) = (a.hom g).app ι (c.aux_sym_10573.aux_sym_8744 ι S) := by
  have aux_sym_4711 (A : M.Sub Unit) : (a.hom g).app ι (aux_sym_10033.aux_sym_3244 fun _ : ι => A) =
      aux_sym_10033.aux_sym_3244 fun _ => (a.hom g).app Unit A := by
    rw [aux_sym_10033.aux_sym_3244, aux_sym_10033.aux_sym_3244, ← AuxStruct26.AuxStruct247.aux_eq_lem_3662, OrderIso.map_iInf]
    exact iInf_congr fun j => (a.hom g).matrix_fld_24 _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (aux_sym_6440.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (aux_sym_6440.step · m) h'
  show c.aux_decl_958 ι _ = a.toAuxStruct247.auxDef_201 g ι (c.aux_decl_958 ι S)
  simp only [aux_sym_10033.AuxNs66.aux_decl_958, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    AuxStruct26.AuxStruct247.aux_eq_lem_3662, aux_sym_4711, hz, hz']

structure AuxNs1819 (b b' : M.F) (k : ℕ) (c : aux_sym_10033.AuxNs66 M) : Prop where
  z : c.z = aux_sym_10033.aux_decl_664 (k * k) ((k : ℝ≥0) • b)
  aux_sym_10934 : ∀ x, aux_sym_6440.AuxNs5301 b b' x → aux_sym_6440.AuxNs5301 c.z c.z' x

theorem aux_exists_lem_210 {b b' : M.F} (h : aux_sym_6440.aux_sym_9799 b b') {k : ℕ} (hk : k ≠ 0) :
    ∃ c, AuxNs1819 b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := aux_sym_10033.aux_lem_32137 h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, aux_sym_6440.aux_eq_lem_6083], fun x hx a => hk' _ (hx a)⟩

private theorem aux_eq_lem_3182 {x : M.F} {y : N.F} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) (R : ℕ) (a : ℝ) :
    (aux_sym_10033.aux_decl_664 R y).step a = f ((aux_sym_10033.aux_decl_664 R x).step a) := by
  simp only [aux_sym_10033.aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, h]
  split_ifs <;> simp [ht, hb]

theorem aux_eq_lem_4551 (d : aux_sym_3844.AuxStruct334 M N) (R : ℕ) (x : M.F) :
    d.aux_sym_4638 (aux_sym_10033.aux_decl_664 R x) = aux_sym_10033.aux_decl_664 R (d.aux_sym_4638 x) :=
  aux_sym_6440.ext (funext fun a => (aux_eq_lem_3182 _ (d.aux_sym_6579 Unit) d.aux_eq_lem_2362 (fun _ => rfl) R a).symm)

namespace AuxNs1819
variable {c} {b b' : M.F} {k : ℕ} (hc : AuxNs1819 b b' k c) (h : aux_sym_6440.aux_sym_9799 b b') (hk : k ≠ 0)
include hc hk

theorem aux_decl_694 : AuxNs3912 c.z b := fun a => by
  rw [hc.z]
  simp only [aux_sym_10033.aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, aux_sym_6440.aux_sym_10291 (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem aux_le_lem_87 : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.aux_sym_127 / k + dist b (b.aux_decl_133 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have aux_sym_3679 : dist ((k : ℝ≥0)⁻¹ • c.z) (b.aux_decl_133 k) ≤ √M.aux_sym_127 / k := by
    rw [← inv_smul_smul₀ hk' (b.aux_decl_133 k), aux_sym_10020.dist_eq_of_nnreal_lem, hc.z, aux_sym_10033.aux_decl_664, Nat.cast_mul,
      eq_of_nnreal_lem_310 hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((aux_sym_6440.dist_le_lem_299 one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.aux_decl_133 k) b, dist_comm b (b.aux_decl_133 k)]

omit hk in
include h in
theorem aux_sym_4773 : aux_sym_6440.AuxNs5301 b b' c.z ∧ aux_sym_6440.AuxNs5301 b b' c.z' :=
  aux_lem_12258 h c.aux_sym_2786 (hc.aux_sym_10934 b h.aux_sym_5519) (hc.aux_sym_10934 b' h.aux_lem_6816)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_eq_lem_84 h (c.aux_sym_2786.smul _) (h.aux_sym_5039 (hc.aux_sym_4773 h).2 _)
    (c.aux_sym_2786.of_nnreal_lem_149 (hc.aux_sym_10934 b h.aux_sym_5519) _)

theorem aux_sym_10573 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 b) (d.aux_sym_4638 b')) :
    ∃ e, AuxNs1819 (d.aux_sym_4638 b) (d.aux_sym_4638 b') k e ∧ e.z = d.aux_sym_4638 c.z ∧ e.z' = d.aux_sym_4638 c.z' := by
  have aux_sym_8706 := aux_eq_lem_854 d hd (hc.aux_sym_4773 (aux_lem_12181 d hd)).2
  obtain ⟨e, he⟩ := aux_exists_lem_210 hd hk
  have aux_sym_3994 : e.z = d.aux_sym_4638 c.z := by rw [he.z, hc.z, aux_eq_lem_4551, eq_of_nnreal_lem_454]
  refine ⟨e, he, aux_sym_3994, (aux_eq_lem_12471 e.aux_sym_2786 ?_ (he.aux_sym_10934 _ aux_sym_8706.1)).symm⟩
  rw [aux_sym_3994]
  exact aux_lem_2215 d c.aux_sym_2786 (by rw [aux_sym_876, (hc.aux_decl_694 hk).aux_eq_lem_11726 d aux_sym_8706.2.1.le, aux_sym_876])

theorem aux_eq_lem_10121 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 b) (d.aux_sym_4638 b')) {x : M.F}
    (hip : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 b) ≤ aux_sym_6129 x b) (hx : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 b) (d.aux_sym_4638 b') (d.aux_sym_4638 x)) :
    d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 x) = d.aux_sym_4638 x := by
  obtain ⟨e, he, aux_sym_3994, h_step_11545⟩ := hc.aux_sym_10573 hk d hd
  have ho := e.aux_sym_2786
  have hk' := he.aux_sym_10934 _ hx
  rw [aux_sym_3994, h_step_11545] at ho hk'
  exact AuxNs478.aux_eq_lem_10121 c d ho ((hc.aux_decl_694 hk).aux_eq_lem_11726 d hip).le hk'

omit hk in
include h in
theorem aux_decl_66 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (hb : a.aux_sym_4638 g b = b)
    (hb' : a.aux_sym_4638 g b' = b') : a.aux_sym_4638 g c.z = c.z ∧ a.aux_sym_4638 g c.z' = c.z' := by
  have aux_sym_1352 : a.aux_sym_4638 g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [AuxStruct247.aux_sym_4638, aux_sym_10195, ← AuxStruct247.aux_sym_4638, hb]
  have hz : a.aux_sym_4638 g c.z = c.z := by
    rw [hc.z]
    exact aux_sym_6440.ext (funext fun s => (aux_eq_lem_3182 _ (AuxStruct26.Hom.aux_eq_lem_15408 _) (AuxStruct26.Hom.aux_sym_7875 _)
      (fun t => (congrArg (aux_sym_6440.step · t) aux_sym_1352).symm) _ s).symm)
  have hw := (aux_lem_13510 (a.hom g) (a.aux_sym_6360 g Unit)).2 (hc.aux_sym_4773 h).2
  rw [← AuxStruct247.aux_sym_4638, ← AuxStruct247.aux_sym_4638, ← AuxStruct247.aux_sym_4638, hb, hb'] at hw
  refine ⟨hz, aux_eq_lem_12471 c.aux_sym_2786 ?_ (hc.aux_sym_10934 _ hw)⟩
  rw [← hz]
  exact (aux_lem_8935 (a.hom g) (a.aux_sym_6360 g Unit)).2 c.aux_sym_2786

end AuxNs1819

end aux_sym_4249.aux_sym_1256.AuxNs478
