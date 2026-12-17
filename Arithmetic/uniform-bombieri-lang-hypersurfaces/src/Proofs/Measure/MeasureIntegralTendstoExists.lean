module

public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Convex.ConvexFilterNnrealLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace AuxNs6375
variable (m : AuxNs6375 aux_sym_247)
theorem aux_exists_lem_246 : ∃ (J : auxDef_6965 aux_sym_247) (Δ : ℕ → auxDef_6965 aux_sym_247), m.AuxNs424 J ∧ AuxNs6188 aux_sym_1917.AuxNs392 J Δ :=
  ⟨_, _, fun _ _ => (AuxNs6875.filter_lem_15 m).tendsto, AuxNs6875.filter_lem_22 m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def aux_sym_5624 (f : auxDef_6965 aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (ϑ : ℝ) : ℝ :=
  (f (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (f (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)

private theorem dist_of_finset_lem {I I' : Finset aux_sym_247} {x y x' y' : aux_sym_1917 aux_sym_247} (aux_sym_822 : x.AuxNs423) (aux_sym_1371 : y.AuxNs423)
    (h_step_7673 : x'.AuxNs423) (h_step_24022 : y'.AuxNs423) (hx : x.AuxNs6217 I) (hy : y.AuxNs6217 I) (hx' : x'.AuxNs6217 I') (hy' : y'.AuxNs6217 I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : aux_sym_1917 aux_sym_247} (hz : z.AuxNs423) => (m.rep.aux_sym_5814 aux_lem_12115 m.aux_lem_7770 hz).1
  rw [m.add I I' x x' aux_sym_822 h_step_7673 hx hx' hd, m.add I I' y y' aux_sym_1371 h_step_24022 hy hy' hd]
  exact aux_sym_3844.Indep.dist_eq_lem_39 (m.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) m.mass
    (fun a => .gen ⟨x, a, aux_sym_822, hx, rfl⟩) (fun a => .gen ⟨x', a, h_step_7673, hx', rfl⟩) (fun a => .gen ⟨y, a, aux_sym_1371, hy, rfl⟩)
    (fun a => .gen ⟨y', a, h_step_24022, hy', rfl⟩) ((mean aux_sym_822).trans (mean aux_sym_1371).symm)

private theorem mem_of_finset_lem_96 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} {h_step_8403 ϱ : ℝ}
    (h : AuxNs6875.AuxNs5983 h_step_8403 I fun b : Bool => if b then x' else x) (h_step_2350 : h_step_8403 ≤ ϱ) (ϑ : ℝ) :
    integralCardDef m.F (aux_sym_10109.aux_sym_352 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integralCardDef m.F (aux_sym_10109.aux_sym_352 (x.lift h_step_8403 I) (x'.lift h_step_8403 I) ϑ) - ϑ) := by
  have low := m.aux_lem_7770.aux_sym_8186.sum_le_lem_324 _ (fun _ => true)
    (AuxNs6875.aux_sym_10654 (h.chain ϱ h_step_2350 false) (h.chain ϱ h_step_2350 true) ϑ) fun _ _ => rfl
  have h_step_29159 := AuxNs6875.aux_lem_7952 m (s := aux_sym_10109.aux_sym_352 x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici h_step_2350 h_step_2350
  simp only [AuxNs6875.aux_eq_lem_5988] at h_step_29159
  exact ⟨sub_nonneg.2 (by simpa [aux_sym_10109.aux_sym_352] using low), sub_le_sub_right h_step_29159 ϑ⟩

variable {m} {J : auxDef_6965 aux_sym_247} {Δ : ℕ → auxDef_6965 aux_sym_247} (aux_sym_5952 : m.AuxNs424 J) (h : AuxNs6188 aux_sym_1917.AuxNs392 J Δ)
  {M : aux_sym_3844.{0} ℚ} {F : aux_sym_1917 aux_sym_247 → M.F} (r : aux_sym_96 aux_sym_1917.AuxNs392 J M F)

include aux_sym_5952 in
private theorem AuxNs424.tendsto_nhds_of_finset_lem_7 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => integralCardDef m.F (aux_sym_10109.aux_sym_352 (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (aux_sym_10109.aux_sym_352 x x' ϑ))) := by
  simpa only [AuxNs6875.aux_eq_lem_5988] using aux_sym_5952 _ I (AuxNs6875.aux_sym_10654 ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (AuxNs6875.aux_lem_32893 hx hx' ϑ)

include aux_sym_5952 h r
theorem AuxNs424.tendsto_nhds_lem_268 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨h_step_8403, start⟩ := AuxNs6875.aux_exists_lem_98 (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : AuxNs6875.AuxNs5983 h_step_8403 I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ h_step_2350 => by
      rintro (_ | _)
      exacts [start.chain ϱ h_step_2350 true, start.chain ϱ h_step_2350 false]⟩
  have formula := fun ϱ h_step_2350 =>
    m.rep.dist_lem aux_lem_12115 m.aux_lem_7770 (start.chain ϱ h_step_2350 false) (start.chain ϱ h_step_2350 true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, aux_sym_5624 (integralCardDef m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, aux_sym_5624 J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (aux_sym_5624 (integralCardDef m.F) (x.lift h_step_8403 I) (x'.lift h_step_8403 I))
      ((eventually_ge_atTop h_step_8403).mono fun ϱ h_step_2350 => (formula ϱ h_step_2350).1.aestronglyMeasurable)
      ((eventually_ge_atTop h_step_8403).mono fun ϱ h_step_2350 => .of_forall fun ϑ => ?_) (formula h_step_8403 le_rfl).1
      (.of_forall fun ϑ => ((aux_sym_5952.tendsto_nhds_of_finset_lem_7 hx hx' ϑ).sub_const ϑ).add ((aux_sym_5952.tendsto_nhds_of_finset_lem_7 hx' hx ϑ).sub_const ϑ))
    have left := m.mem_of_finset_lem_96 start h_step_2350 ϑ
    have right := m.mem_of_finset_lem_96 start' h_step_2350 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, aux_sym_5624 J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.dist_lem aux_sym_10855 h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop h_step_8403).mono fun ϱ h_step_2350 => ?_)
  exact (congrArg _ (formula ϱ h_step_2350).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem AuxNs424.aux_sym_5311 (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := aux_sym_5952.tendsto_nhds_lem_268 h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.aux_eq_lem_207, hx'.aux_eq_lem_207] at lim
  exact tendsto_nhds_unique lim ((aux_sym_5952.tendsto_nhds_lem_268 h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem AuxNs424.dist_of_finset_lem {I I' : Finset aux_sym_247} {x y x' y' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hy : y.AuxNs6217 I)
    (hx' : x'.AuxNs6217 I') (hy' : y'.AuxNs6217 I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((aux_sym_5952.tendsto_nhds_lem_268 h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((aux_sym_5952.tendsto_nhds_lem_268 h r hx hy).pow 2).add ((aux_sym_5952.tendsto_nhds_lem_268 h r hx' hy').pow 2))
  filter_upwards [hx.eventually_filter_lem_13, hy.eventually_filter_lem_13, hx'.eventually_filter_lem_13,
    hy'.eventually_filter_lem_13, eventually_ge_atTop 0] with ϱ aux_sym_822 aux_sym_1371 h_step_7673 h_step_24022 h_step_2350
  rw [aux_sym_1917.aux_lem_11425 hx hx' hd h_step_2350, aux_sym_1917.aux_lem_11425 hy hy' hd h_step_2350]
  exact m.dist_of_finset_lem aux_sym_822 aux_sym_1371 h_step_7673 h_step_24022 (hx.lift h_step_2350) (hy.lift h_step_2350) (hx'.lift h_step_2350) (hy'.lift h_step_2350) hd

private theorem AuxNs424.dist_nnreal_eq_of_finset_lem {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := aux_sym_5952.dist_of_finset_lem h r hx (hx.aux_sym_226 (ξ := (2 : ℝ≥0)) (by norm_num)) hx' aux_sym_1917.aux_lem_14245 hd
  have aux_sym_6434 := aux_sym_5952.dist_of_finset_lem h r hx aux_sym_1917.aux_lem_14245 aux_sym_1917.aux_lem_14245 hx' hd
  have aux_sym_7026 : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using aux_sym_10020.dist_nnreal_fld 1 2 (F x)
  rw [aux_sym_1917.aux_sym_627, r.aux_sym_4900 aux_sym_10855 h ⟨I, hx⟩ two_ne_zero, aux_sym_7026, r.zero] at double
  rw [aux_sym_1917.aux_sym_627, aux_sym_1917.add_comm', aux_sym_1917.aux_sym_627, r.zero, dist_comm 0] at aux_sym_6434
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans aux_sym_6434.symm)

theorem AuxNs424.add (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  eq_of_dist_nnreal_lem (aux_sym_5952.dist_nnreal_eq_of_finset_lem h r hx hx' hd)
    (by rw [aux_sym_1917.add_comm', aux_sym_5952.dist_nnreal_eq_of_finset_lem h r hx' hx hd.symm, dist_comm])

omit aux_sym_5952 in
private theorem eq_of_finset_lem_291 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (hc : aux_sym_1917.AuxNs6159 I x x') :
    aux_sym_6129 (F x) (F x') = aux_sym_1917.aux_sym_4755 I x x' := by
  rw [aux_sym_6129, (r.aux_sym_5814 aux_sym_10855 h ⟨I, hc.1⟩).2, (r.aux_sym_5814 aux_sym_10855 h ⟨I, hc.2.1⟩).2,
    r.dist_eq_of_finset_lem aux_sym_10855 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, aux_sym_1917.aux_eq_lem_11929 hc.1 hc.2.1, hc.1.norm_eq_lem_3, hc.2.1.norm_eq_lem_3]
  ring

theorem AuxNs424.lift (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) :
    F (x.lift ϱ I) = (ϱ • F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ F x := by
  have top : (aux_sym_1917.F (aux_sym_3124 I)).AuxNs6217 I := aux_sym_1917.aux_lem_28911 le_rfl
  have up : (x.lift ϱ I).AuxNs6217 I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs6217 I → aux_sym_2804 (F z) ^ 2 = aux_sym_1917.aux_sym_4755 I z z := fun hz => by
    rw [(r.aux_sym_5814 aux_sym_10855 h ⟨I, hz⟩).2, hz.norm_eq_lem_3]
  have up_top := eq_of_finset_lem_291 h r (hx.aux_lem_21446 ϱ.coe_nonneg le_rfl).2.1
  have h_step_9643 := eq_of_finset_lem_291 h r (hx.aux_lem_21446 ϱ.coe_nonneg le_rfl).1
  have h_step_47672 := eq_of_finset_lem_291 h r (hx.aux_lem_21446 le_rfl le_rfl).2.1
  rw [hx.aux_sym_26] at h_step_9643 h_step_47672
  have expand := fun {z : aux_sym_1917 aux_sym_247} (hz : z.AuxNs6217 I) => aux_sym_1917.aux_eq_lem_15994 hx hz ϱ.coe_nonneg
  have self : aux_sym_2804 (F (x.lift ϱ I)) ^ 2 =
      aux_sym_6129 (F (x.lift ϱ I)) (ϱ • F (aux_sym_1917.F (aux_sym_3124 I))) + aux_sym_6129 (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, eq_of_nnreal_lem_359, up_top, h_step_9643, aux_sym_1917.eq_of_finset_lem_175 I _ (x.lift ϱ I),
      aux_sym_1917.eq_of_finset_lem_175 I x]
  have box : aux_sym_2804 (ϱ • F (aux_sym_1917.F (aux_sym_3124 I)) ⊞₂ F x) ^ 2 = aux_sym_2804 (F (x.lift ϱ I)) ^ 2 := by
    rw [self, aux_eq_lem_15214, aux_eq_lem_14871, mul_pow, sq top, sq hx, aux_sym_1725, eq_of_nnreal_lem_359, aux_sym_876 _ (F x), h_step_47672, up_top,
      h_step_9643, expand top, expand hx, aux_sym_1917.eq_of_finset_lem_175 I x (aux_sym_1917.F _)]
    ring
  exact aux_eq_lem_16131 ((sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 box).ge (box.trans self).le
end AuxNs6375

end aux_sym_4249
