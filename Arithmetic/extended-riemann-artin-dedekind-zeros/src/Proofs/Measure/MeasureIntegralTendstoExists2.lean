module
public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Convex.ConvexFilterNnrealLe2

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
theorem aux_exists_lem_246 : ∃ (J : auxDef_6965 aux_sym_247) (Δ : ℕ → auxDef_6965 aux_sym_247), m.AuxNs424 J ∧ AuxNs6188 aux_sym_1917.AuxNs392 J Δ := by
  refine ⟨_, _, ?_, AuxNs6875.filter_lem_22 m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on => (AuxNs6875.filter_lem_15 m).tendsto hs on

private theorem aux_eq_lem_12093 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {w a b : X}
    (hn : aux_sym_2804 w ^ 2 = aux_sym_2804 (a ⊞₂ b) ^ 2) (hi : aux_sym_6129 w a + aux_sym_6129 w b = aux_sym_2804 (a ⊞₂ b) ^ 2) : w = a ⊞₂ b :=
  aux_eq_lem_16131 ((pow_le_pow_iff_left₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 hn.le) hi.ge

private theorem mem_of_finset_lem_96 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} {h_step_8403 ϱ : ℝ} (h0 : 0 ≤ h_step_8403)
    (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) (hc : ∀ ϱ, h_step_8403 ≤ ϱ → (x.lift ϱ I).AuxNs423 ∧ (x'.lift ϱ I).AuxNs423)
    (h_step_2350 : h_step_8403 ≤ ϱ) (ϑ : ℝ) :
    integralCardDef m.F (aux_sym_10109.aux_sym_352 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integralCardDef m.F (aux_sym_10109.aux_sym_352 (x.lift h_step_8403 I) (x'.lift h_step_8403 I) ϑ) - ϑ) := by
  have hf : AuxNs6875.AuxNs5983 h_step_8403 I (aux_sym_10109.aux_sym_352 x x' ϑ).x :=
    ⟨h0, fun b => by cases b <;> simpa [aux_sym_10109.aux_sym_352],
      fun t ht b => by cases b <;> simp [aux_sym_10109.aux_sym_352, hc t ht]⟩
  have aux_sym_6589 : matrixDef_298 (aux_sym_10109.aux_sym_352 x x' ϑ).v := fun _ => ⟨true, fun _ => by simp [aux_sym_10109.aux_sym_352]⟩
  have le := AuxNs6875.aux_lem_7952 m hf aux_sym_6589 (Set.mem_Ici.2 le_rfl) h_step_2350 h_step_2350
  simp only [AuxNs6875.aux_eq_lem_5988] at le
  refine ⟨?_, by linarith⟩
  rw [m.rep.aux_lem_28390 aux_lem_12115 m.aux_lem_7770 (hc ϱ h_step_2350).1 (hc ϱ h_step_2350).2, add_sub_cancel_left]
  exact integral_nonneg fun _ => le_max_right _ _

private theorem dist_eq_of_finset_lem_2 {I I' : Finset aux_sym_247} {x y x' y' : aux_sym_1917 aux_sym_247} (aux_sym_822 : x.AuxNs423) (aux_sym_1371 : y.AuxNs423)
    (h_step_7673 : x'.AuxNs423) (h_step_24022 : y'.AuxNs423) (hx : x.AuxNs6217 I) (hy : y.AuxNs6217 I) (hx' : x'.AuxNs6217 I') (hy' : y'.AuxNs6217 I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have w : ∀ {z : aux_sym_1917 aux_sym_247} {K : Finset aux_sym_247}, z.AuxNs423 → z.AuxNs6217 K →
      ∀ a, (m.F z).step a ∈ {S | AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs423 m.F K) Unit S} :=
    fun c o a => AuxStruct26.AuxNs457.gen ⟨_, a, c, o, rfl⟩
  have mean : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs423 → (m.F z).aux_sym_181 = 0 :=
    fun c => (m.rep.aux_sym_5814 aux_lem_12115 m.aux_lem_7770 c).1
  rw [m.add I I' x x' aux_sym_822 h_step_7673 hx hx' hd, m.add I I' y y' aux_sym_1371 h_step_24022 hy hy' hd]
  exact aux_sym_3844.Indep.dist_eq_lem_39 (m.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) m.mass
    (w aux_sym_822 hx) (w h_step_7673 hx')
    (w aux_sym_1371 hy) (w h_step_24022 hy') ((mean aux_sym_822).trans (mean aux_sym_1371).symm)

variable {m} {J : auxDef_6965 aux_sym_247} {Δ : ℕ → auxDef_6965 aux_sym_247} (aux_sym_5952 : m.AuxNs424 J) (h : AuxNs6188 aux_sym_1917.AuxNs392 J Δ)
  {M : aux_sym_3844.{0} ℚ} {F : aux_sym_1917 aux_sym_247 → M.F} (r : aux_sym_96 aux_sym_1917.AuxNs392 J M F)

include aux_sym_5952 h r
theorem AuxNs424.tendsto_nhds_lem_268 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨h_step_8403, h_step_54613⟩ := eventually_atTop.1
    ((hx.eventually_filter_lem_13.and hx'.eventually_filter_lem_13).and (eventually_ge_atTop (0 : ℝ)))
  have hc : ∀ ϱ, h_step_8403 ≤ ϱ → (x.lift ϱ I).AuxNs423 ∧ (x'.lift ϱ I).AuxNs423 := fun ϱ h_step_2350 => (h_step_54613 ϱ h_step_2350).1
  have h0 : 0 ≤ h_step_8403 := (h_step_54613 h_step_8403 le_rfl).2
  have aux_sym_7449 := fun ϱ (h_step_2350 : h_step_8403 ≤ ϱ) =>
    m.rep.dist_lem aux_lem_12115 m.aux_lem_7770 (hc ϱ h_step_2350).1 (hc ϱ h_step_2350).2
  have lim : ∀ {y y' : aux_sym_1917 aux_sym_247}, y.AuxNs6217 I → y'.AuxNs6217 I → ∀ ϑ : ℝ,
      Tendsto (fun ϱ : ℝ => integralCardDef m.F (aux_sym_10109.aux_sym_352 (y.lift ϱ I) (y'.lift ϱ I) ϑ)) atTop
        (𝓝 (J (aux_sym_10109.aux_sym_352 y y' ϑ))) :=
    fun hy hy' ϑ => (aux_sym_5952 (aux_sym_10109.aux_sym_352 _ _ ϑ) I (AuxNs6875.aux_sym_10654 ⟨I, hy⟩ ⟨I, hy'⟩ ϑ)
      (AuxNs6875.aux_lem_32893 hy hy' ϑ)).congr fun ϱ => by rw [← AuxNs6875.aux_eq_lem_5988]
  have hsq : Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    have hint : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0,
        (integralCardDef m.F (aux_sym_10109.aux_sym_352 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ +
          (integralCardDef m.F (aux_sym_10109.aux_sym_352 (x'.lift ϱ I) (x.lift ϱ I) ϑ) - ϑ))) atTop
        (𝓝 (∫ ϑ in Set.Ioi 0, (J (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ + (J (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (aux_sym_7449 h_step_8403 le_rfl).1 ?_
      · filter_upwards [eventually_ge_atTop h_step_8403] with ϱ h_step_2350 using (aux_sym_7449 ϱ h_step_2350).1.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop h_step_8403] with ϱ h_step_2350
        refine Eventually.of_forall fun ϑ => ?_
        have a := mem_of_finset_lem_96 m h0 hx hx' hc h_step_2350 ϑ
        have b := mem_of_finset_lem_96 m h0 hx' hx (fun t ht => (hc t ht).symm) h_step_2350 ϑ
        rw [Real.norm_of_nonneg (by linarith [a.1, b.1])]
        linarith [a.2, b.2]
      · exact Eventually.of_forall fun ϑ =>
          ((lim hx hx' ϑ).sub_const ϑ).add ((lim hx' hx ϑ).sub_const ϑ)
    rw [(r.dist_lem aux_sym_10855 h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine (hint.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop h_step_8403] with ϱ h_step_2350 using (aux_sym_7449 ϱ h_step_2350).2.symm
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem AuxNs424.aux_sym_5311 (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have shift := (aux_sym_5952.tendsto_nhds_lem_268 h r hx hx').comp
    (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)
  refine tendsto_nhds_unique (aux_sym_5952.tendsto_nhds_lem_268 h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)) ?_
  exact shift.congr fun t => by simp only [Function.comp, id, hx.aux_eq_lem_207, hx'.aux_eq_lem_207]

omit aux_sym_5952 in
private theorem eq_of_finset_lem_291 {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (hc : aux_sym_1917.AuxNs6159 I x x') :
    aux_sym_6129 (F x) (F x') = aux_sym_1917.aux_sym_4755 I x x' := by
  have n : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs6217 I → aux_sym_2804 (F z) ^ 2 = aux_sym_1917.aux_sym_4755 I z z := fun hz => by
    rw [(r.aux_sym_5814 aux_sym_10855 h ⟨I, hz⟩).2, hz.norm_eq_lem_3]
  have e := dist_lem (F x) (F x')
  rw [n hc.1, n hc.2.1, r.dist_eq_of_finset_lem aux_sym_10855 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc,
    aux_sym_1917.aux_eq_lem_11929 hc.1 hc.2.1] at e
  linarith

private theorem AuxNs424.dist_of_finset_lem {I I' : Finset aux_sym_247} {x y x' y' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I)
    (hy : y.AuxNs6217 I) (hx' : x'.AuxNs6217 I') (hy' : y'.AuxNs6217 I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((aux_sym_5952.tendsto_nhds_lem_268 h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((aux_sym_5952.tendsto_nhds_lem_268 h r hx hy).pow 2).add ((aux_sym_5952.tendsto_nhds_lem_268 h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.eventually_filter_lem_13, hy.eventually_filter_lem_13,
    hx'.eventually_filter_lem_13, hy'.eventually_filter_lem_13] with ϱ h0 c c' d d'
  rw [aux_sym_1917.aux_lem_11425 hx hx' hd h0, aux_sym_1917.aux_lem_11425 hy hy' hd h0]
  exact dist_eq_of_finset_lem_2 m c c' d d' (hx.lift h0) (hy.lift h0) (hx'.lift h0) (hy'.lift h0) hd

theorem AuxNs424.add (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have z : (aux_sym_1917.aux_sym_256 : aux_sym_1917 aux_sym_247).AuxNs6217 I := aux_sym_1917.aux_lem_14245
  have z' : (aux_sym_1917.aux_sym_256 : aux_sym_1917 aux_sym_247).AuxNs6217 I' := aux_sym_1917.aux_lem_14245
  have sq := fun {y y' : aux_sym_1917 aux_sym_247} (hy : y.AuxNs6217 I) (hy' : y'.AuxNs6217 I') =>
    aux_sym_5952.dist_of_finset_lem h r hx hy hx' hy' hd
  have d0 := sq z z'
  have d1 := sq hx z'
  have d2 := sq z hx'
  have d3 := aux_sym_5952.dist_of_finset_lem h r hx z z' hx' hd
  have aux_sym_6799 : aux_sym_1917.aux_sym_256.add x' = x' := by rw [aux_sym_1917.add_comm', aux_sym_1917.aux_sym_627]
  simp only [aux_sym_1917.aux_sym_627, aux_sym_6799, r.zero, dist_self, ← aux_sym_2804.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  have e1 := dist_lem (F (x.add x')) (F x)
  have e2 := dist_lem (F (x.add x')) (F x')
  have aux_sym_7858 := dist_lem (F x) (F x')
  refine aux_eq_lem_12093 ?_ ?_ <;> rw [aux_eq_lem_15214] <;> linarith

theorem AuxNs424.lift (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) :
    F (x.lift ϱ I) = (ϱ • F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ F x := by
  have hL : (x.lift ϱ I).AuxNs6217 I := hx.lift ϱ.coe_nonneg
  have aux_sym_9065 := hx.aux_lem_21446 ϱ.coe_nonneg ϱ.coe_nonneg
  have c0 := hx.aux_lem_21446 ϱ.coe_nonneg le_rfl
  have c1 := hx.aux_lem_21446 le_rfl le_rfl
  rw [hx.aux_sym_26] at c0 c1
  have hT : (aux_sym_1917.F (aux_sym_3124 I)).AuxNs6217 I := aux_sym_9065.2.1.2.1
  have n : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs6217 I → aux_sym_2804 (F z) ^ 2 = aux_sym_1917.aux_sym_4755 I z z := fun hz => by
    rw [(r.aux_sym_5814 aux_sym_10855 h ⟨I, hz⟩).2, hz.norm_eq_lem_3]
  have n1 := n hL
  have aux_sym_6544 := n hT
  have aux_sym_1186 := n hx
  have aux_sym_4725 := eq_of_finset_lem_291 h r aux_sym_9065.2.1
  have aux_sym_5959 := eq_of_finset_lem_291 h r c0.1
  have aux_sym_8537 := eq_of_finset_lem_291 h r c1.2.1.symm
  have l1 := aux_sym_1917.aux_eq_lem_15994 hx hL ϱ.coe_nonneg
  have aux_sym_1247 := aux_sym_1917.aux_eq_lem_15994 hx hT ϱ.coe_nonneg
  have aux_sym_2187 := aux_sym_1917.aux_eq_lem_15994 hx hx ϱ.coe_nonneg
  have aux_sym_5336 := aux_sym_1917.eq_of_finset_lem_175 I (aux_sym_1917.F (aux_sym_3124 I)) (x.lift ϱ I)
  have aux_sym_5555 := aux_sym_1917.eq_of_finset_lem_175 I x (x.lift ϱ I)
  have aux_sym_3657 := aux_sym_1917.eq_of_finset_lem_175 I x (aux_sym_1917.F (aux_sym_3124 I))
  refine aux_eq_lem_12093 ?_ ?_ <;>
    rw [aux_eq_lem_15214, aux_eq_lem_14871, aux_sym_1725] <;> try rw [eq_of_nnreal_lem_359]
  · linear_combination n1 + l1 + (ϱ : ℝ) * aux_sym_5336 + aux_sym_5555 + (ϱ : ℝ) * aux_sym_1247 + aux_sym_2187 + (ϱ : ℝ) * aux_sym_3657
      - (ϱ : ℝ) ^ 2 * aux_sym_6544 - aux_sym_1186 - 2 * (ϱ : ℝ) * aux_sym_8537
  · linear_combination (ϱ : ℝ) * aux_sym_4725 + aux_sym_5959 + (ϱ : ℝ) * aux_sym_1247 + aux_sym_2187 + (ϱ : ℝ) * aux_sym_3657
      - (ϱ : ℝ) ^ 2 * aux_sym_6544 - aux_sym_1186 - 2 * (ϱ : ℝ) * aux_sym_8537
end AuxNs6375

end aux_sym_4249
