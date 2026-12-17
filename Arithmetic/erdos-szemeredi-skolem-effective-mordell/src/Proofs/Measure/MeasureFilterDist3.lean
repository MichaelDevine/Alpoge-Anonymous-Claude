module

public import Proofs.Measure.MeasureFilterDist2
public import Proofs.Measure.MeasurePolyMatrixDefs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs478
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} (c : aux_sym_10033.AuxNs66 M)

theorem aux_lem_13120 (x : M.F) : aux_sym_6440.AuxNs5301 c.z c.z' (c.aux_sym_10573.aux_sym_4638 x) := fun _ => c.aux_lem_19189 _
theorem aux_eq_lem_16593 {x : M.F} (h : aux_sym_6440.AuxNs5301 c.z c.z' x) : c.aux_sym_10573.aux_sym_4638 x = x :=
  aux_sym_6440.ext (funext fun a => c.aux_eq_lem_15472 (h a))

theorem of_nnreal_lem_110 {x : M.F} {B : ℝ} (hx : aux_sym_6440.AuxNs381 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    aux_sym_6440.AuxNs5301 c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := aux_le_lem_4296 hx (Λ • c.z) s
  rw [aux_sym_6440.aux_sym_10291 h₀] at low high
  refine aux_lem_27556 c.aux_sym_2786 fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem eq_of_nnreal_lem_148 {x : M.F} {B : ℝ} (hx : aux_sym_6440.AuxNs381 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.aux_sym_10573.aux_sym_4638 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.aux_sym_10573.aux_sym_4638 (Λ • c.z) = Λ • c.z := by rw [c.aux_sym_10573.eq_of_nnreal_lem_300, aux_eq_lem_16593 c c.aux_sym_2786.aux_sym_5519]
  rw [← aux_eq_lem_16593 c (of_nnreal_lem_110 c hx h₀ hΛ), c.aux_sym_10573.aux_eq_lem_15705, fix]
  rw [fix, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, c.aux_eq_lem_11726]

theorem eq_of_nnreal_lem_244 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z')) {x : M.F} {B : ℝ≥0}
    (hx : aux_sym_6440.AuxNs381 x B) (hip : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 c.z) = aux_sym_6129 x c.z)
    (hk : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z') (d.aux_sym_4638 x)) : d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 x) = d.aux_sym_4638 x := by
  obtain ⟨aux_sym_4773, h_step_45571, -⟩ := aux_eq_lem_854 d hd (aux_lem_13120 c x)
  have box : ∀ (Λ : ℝ≥0) {y}, aux_sym_6129 (d.aux_sym_4638 y) (d.aux_sym_4638 c.z) = aux_sym_6129 y c.z →
      d.aux_sym_4638 (y ⊞₂ Λ • c.z) = d.aux_sym_4638 y ⊞₂ Λ • d.aux_sym_4638 c.z := fun Λ y hy => by
    rw [d.aux_eq_lem_15705, d.eq_of_nnreal_lem_300]
    rw [d.eq_of_nnreal_lem_300, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, hy]
  refine (hd.smul (2 * B + 1)).aux_lem_114 (hd.of_nnreal_lem_149 aux_sym_4773 _) (hd.of_nnreal_lem_149 hk _) ?_
  rw [← box _ hip, ← box _ h_step_45571, eq_of_nnreal_lem_148 c hx (by positivity) (by push_cast; linarith)]

theorem aux_eq_lem_10121 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z')) {x : M.F}
    (hip : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 c.z) ≤ aux_sym_6129 x c.z) (hk : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 c.z) (d.aux_sym_4638 c.z') (d.aux_sym_4638 x)) :
    d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 x) = d.aux_sym_4638 x := by
  have clip : ∀ A : ℝ≥0, d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 (x.aux_decl_133 A)) = d.aux_sym_4638 (x.aux_decl_133 A) := fun A => by
    refine eq_of_nnreal_lem_244 c d hd (aux_sym_6440.of_nnreal_lem_371 x A) ?_ (((of_nnreal_lem_341 A x).aux_sym_10573 d).aux_sym_10934 hd hk)
    rw [aux_sym_876, aux_sym_876 (x.aux_decl_133 A)]
    exact (of_nnreal_lem_341 A x).aux_eq_lem_11726 d (by rwa [aux_sym_876, aux_sym_876 c.z])
  have lim := aux_sym_6440.tendsto_nhds_lem_256 x
  exact tendsto_nhds_unique ((((d.aux_lem_6366.continuous.comp c.aux_sym_10573.aux_lem_6366.continuous).tendsto x).comp lim).congr clip)
    ((d.aux_lem_6366.continuous.tendsto x).comp lim)

theorem aux_eq_lem_10913 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (h : a.aux_sym_4638 g c.z = c.z) (h' : a.aux_sym_4638 g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.aux_sym_10573.aux_sym_8744 ι ((a.hom g).app ι S) = (a.hom g).app ι (c.aux_sym_10573.aux_sym_8744 ι S) := by
  have sum : ∀ {y : M.F}, a.aux_sym_4638 g y = y → ∀ t,
      (a.hom g).app ι (aux_sym_10033.aux_sym_3244 fun _ => y.step t) = aux_sym_10033.aux_sym_3244 fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toAuxStruct247.auxDef_201 g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).matrix_fld_24 _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toAuxStruct247.auxDef_201 g ι) _).symm
  rw [AuxStruct26.AuxStruct247.aux_eq_lem_3662, (a.hom g).aux_eq_lem_2067, (a.hom g).aux_sym_1511, (a.hom g).aux_eq_lem_2067, sum h, sum h, sum h']

structure AuxNs1819 (b b' : M.F) (k : ℕ) (c : aux_sym_10033.AuxNs66 M) : Prop where
  z : c.z = aux_sym_10033.aux_decl_664 (k * k) ((k : ℝ≥0) • b)
  aux_sym_10934 : ∀ x, aux_sym_6440.AuxNs5301 b b' x → aux_sym_6440.AuxNs5301 c.z c.z' x

theorem aux_exists_lem_210 {b b' : M.F} (h : aux_sym_6440.aux_sym_9799 b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, AuxNs1819 b b' k c := by
  obtain ⟨c, -, hz, aux_sym_10934⟩ := aux_sym_10033.aux_lem_32137 h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, aux_sym_6440.aux_eq_lem_6083] at hz
  exact ⟨c, hz, fun x hx a => aux_sym_10934 _ (hx a)⟩

theorem aux_eq_lem_4551 (d : aux_sym_3844.AuxStruct334 M N) (R : ℕ) (x : M.F) : d.aux_sym_4638 (aux_sym_10033.aux_decl_664 R x) = aux_sym_10033.aux_decl_664 R (d.aux_sym_4638 x) :=
  congrArg (aux_sym_6440.aux_decl_82 1 0 one_pos) (aux_sym_6440.eq_of_nnreal_lem_240 _ _ _ R x)

namespace AuxNs1819
variable {c} {b b' : M.F} {k : ℕ} (hc : AuxNs1819 b b' k c) (h : aux_sym_6440.aux_sym_9799 b b') (hk : k ≠ 0)
include hc hk

theorem aux_decl_694 : AuxNs3912 c.z b := fun a => by
  rw [hc.z, aux_sym_10033.aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem aux_le_lem_87 : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.aux_sym_127 / k + dist b (b.aux_decl_133 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.aux_decl_133 k) ≤ √M.aux_sym_127 / k := by
    have := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos ((k : ℝ≥0) • b.aux_decl_133 k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.aux_decl_133 k)]
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, hc.z, aux_sym_10033.aux_decl_664, Nat.cast_mul, eq_of_nnreal_lem_310 hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.aux_decl_133 k)]

omit hk in
include h in
theorem aux_sym_4773 : aux_sym_6440.AuxNs5301 b b' c.z ∧ aux_sym_6440.AuxNs5301 b b' c.z' :=
  aux_lem_12258 h c.aux_sym_2786 (hc.aux_sym_10934 b h.aux_sym_5519) (hc.aux_sym_10934 b' h.aux_lem_6816)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_eq_lem_84 h (c.aux_sym_2786.smul _) (h.aux_sym_5039 (hc.aux_sym_4773 h).2 _) (c.aux_sym_2786.of_nnreal_lem_149 (hc.aux_sym_10934 b h.aux_sym_5519) _)

theorem aux_sym_10573 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 b) (d.aux_sym_4638 b')) :
    ∃ e, AuxNs1819 (d.aux_sym_4638 b) (d.aux_sym_4638 b') k e ∧ e.z = d.aux_sym_4638 c.z ∧ e.z' = d.aux_sym_4638 c.z' := by
  obtain ⟨e, he⟩ := aux_exists_lem_210 hd hk
  have hz : e.z = d.aux_sym_4638 c.z := by rw [he.z, hc.z, aux_eq_lem_4551, d.eq_of_nnreal_lem_300]
  obtain ⟨aux_sym_4773, hip, -⟩ := aux_eq_lem_854 d hd (hc.aux_sym_4773 (aux_lem_12181 d hd)).2
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 c.z') (d.aux_sym_4638 c.z) :=
    aux_lem_2215 d c.aux_sym_2786.symm ((hc.aux_decl_694 hk).aux_eq_lem_11726 d hip.le).le
  exact ⟨e, he, hz, (aux_eq_lem_12471 e.aux_sym_2786 (hz ▸ aux_sym_2786.symm) (he.aux_sym_10934 _ aux_sym_4773)).symm⟩

theorem aux_eq_lem_10121 (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 b) (d.aux_sym_4638 b')) {x : M.F}
    (hip : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 b) ≤ aux_sym_6129 x b) (hx : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 b) (d.aux_sym_4638 b') (d.aux_sym_4638 x)) :
    d.aux_sym_4638 (c.aux_sym_10573.aux_sym_4638 x) = d.aux_sym_4638 x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.aux_sym_10573 hk d hd
  exact AuxNs478.aux_eq_lem_10121 c d (hz ▸ hz' ▸ e.aux_sym_2786) ((hc.aux_decl_694 hk).aux_eq_lem_11726 d hip).le (hz ▸ hz' ▸ he.aux_sym_10934 _ hx)

omit hk in
include h in
theorem aux_decl_66 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (hb : a.aux_sym_4638 g b = b) (hb' : a.aux_sym_4638 g b' = b') :
    a.aux_sym_4638 g c.z = c.z ∧ a.aux_sym_4638 g c.z' = c.z' := by
  have hz : a.aux_sym_4638 g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (aux_sym_6440.aux_decl_82 1 0 one_pos) ((aux_eq_lem_10418 _ _ _ _).trans (congrArg _ (aux_sym_10195 _ _ _ _)))
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (a.aux_sym_4638 g c.z) (a.aux_sym_4638 g c.z') := (aux_lem_8935 _ _).2 c.aux_sym_2786
  have aux_sym_4773 : aux_sym_6440.AuxNs5301 (a.aux_sym_4638 g b) (a.aux_sym_4638 g b') (a.aux_sym_4638 g c.z') := (aux_lem_13510 _ _).2 (hc.aux_sym_4773 h).2
  rw [hz] at aux_sym_2786
  rw [hb, hb'] at aux_sym_4773
  exact ⟨hz, aux_eq_lem_12471 c.aux_sym_2786 aux_sym_2786 (hc.aux_sym_10934 _ aux_sym_4773)⟩
end AuxNs1819

end aux_sym_4249.aux_sym_1256.AuxNs478
