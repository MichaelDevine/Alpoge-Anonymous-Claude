module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594Part2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem ConvexMeasureNs2062.convex_measure_exists_lem_68 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ :=
    core_arithmetic_exists_lem_18 dir ne ⟨val x, forall_mem_image.2 fun _ hn => convex_measure_le_lem_2072 (h.1 hn)⟩
  obtain rfl := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := core_arithmetic_eq_lem_15176.exists_between (sub_lt_self (val b) hε)
  exact ⟨n, hn, by linarith⟩

namespace Closed2
variable {T : Closed2}

structure CoreArithmeticNs50 (T : Closed2) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.Bounded2 n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  tensorPower : ∀ n ∈ P, ∀ ϑ, T.tensorPower ϑ n ∈ P
  ne : P.Nonempty

theorem convex_measure_mem_lem_450 : T.o ∈ T.L Unit := matrix_mem_lem_262 T.o ▸ T.matrix_mem_lem_52 Unit
theorem convex_measure_le_lem_1412 : T.o ∈ T.C Unit := T.prop_fld_1106 Unit convex_measure_mem_lem_450

theorem Bounded2.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded2 n φ) (le : φ ≤ φ') :
    T.Bounded2 n φ' :=
  ⟨(convex_measure_le_lem_3892 le convex_measure_le_lem_1412).trans h.1, h.2.trans (convex_measure_le_lem_3892 (neg_le_neg le) convex_measure_le_lem_1412)⟩

theorem convex_measure_eq_lem_4124 {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι)
    (hS' : S' ∈ T.L ι) (h : S' ≤ S) :
    (T.rel S S').toReal = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' := by
  rw [ConvexMeasureNs1682.matrix_eq_zero_lem_186 (N := T.toConvexMeasureNs1682) (⟨S, hS⟩ : T.L ι) ⟨S', hS'⟩, T.convex_measure_eq_zero_lem_766 h,
    ENNReal.toReal_zero, sub_zero]

theorem convex_measure_mem_lem_274 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.tensorPower (-s) x.pt.1 := by
  rw [T.prop_fld_156, neg_neg]; rfl

theorem ConvexMeasureNs1594.convex_measure_eq_lem_6054 {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) (g : Γ) {I ι : Type} [Fintype ι]
    {f : I → T.Sub ι} {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι)
    (h : IsLUB (Set.range f) n) (h' : IsLUB (Set.range fun i => a.app g (f i)) n') :
    n' = a.app g n := by
  have hm := a.mem g⁻¹ n' hn'
  refine le_antisymm (h'.2 (forall_mem_range.2 fun i => (a.val_iff_lem g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  have up : n ≤ a.app g⁻¹ n' := h.2 <| forall_mem_range.2 fun i => by
    rw [← a.val_iff_lem g (hf i) hm, a.convex_measure_iff_lem_10 g hn']; exact h'.1 ⟨i, rfl⟩
  exact ((a.val_iff_lem g hn hm).2 up).trans_eq (a.convex_measure_iff_lem_10 g hn')

namespace CoreArithmeticNs50
variable {P : Set (T.Sub Unit)} (h : T.CoreArithmeticNs50 P)
include h

private theorem convex_measure_eq_zero_lem_962 {n : T.Sub Unit} (hn : n ∈ P) : ∃ x : T.X, x.pt.1 = n :=
  let ⟨_, hb⟩ := h.bdd n hn
  mvpoly_poly_ne_zero_lem_8 (h.mem n hn) hb

theorem abs_mem_lem {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.tensorPower (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, hn₀, h_le_hyp_12506⟩ := ne
  obtain ⟨ψ, hψ⟩ := h.bdd n₀ hn₀
  set D : Set (T.L Unit) := {m | m.1 ∈ P ∧ m ≤ x.pt}
  have dir : DirectedOn (· ≤ ·) D := fun m hm m' hm' =>
    ⟨m ⊔ m', ⟨h.sup _ hm.1 _ hm'.1, sup_le hm.2 hm'.2⟩, le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := ⟨fun _ hm => hm.2, fun b hb =>
    lub b fun n hn le => hb (a := ⟨n, h.mem n hn⟩) ⟨hn, le⟩⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hR : 0 < |φ| + |ψ| + 1 := by positivity
  set R := |φ| + |ψ| + 1
  have bdd : ∀ z : T.X, n₀ ≤ z.pt.1 → z.pt.1 ≤ x.pt.1 → T.Bounded2 z.pt.1 R := fun z lo hi =>
    ⟨(hψ.mono (by linarith [le_abs_self ψ, abs_nonneg φ])).1.trans lo,
      (hi.trans hφ).trans (convex_measure_le_lem_3892 (by linarith [le_abs_self φ, abs_nonneg ψ]) convex_measure_le_lem_1412)⟩
  obtain ⟨m, hm, lt⟩ := ConvexMeasureNs2062.convex_measure_exists_lem_68 dir ⟨⟨n₀, h.mem n₀ hn₀⟩, hn₀, h_le_hyp_12506⟩ isLUB
    (div_pos (pow_pos hε 2) (mul_pos four_pos hR))
  obtain ⟨y, hy⟩ := h.convex_measure_eq_zero_lem_962 (h.sup _ hm.1 _ hn₀)
  have le : y.pt.1 ≤ x.pt.1 := hy ▸ sup_le hm.2 h_le_hyp_12506
  have sq := convex_measure_le_lem_736 x y (bdd x h_le_hyp_12506 le_rfl) (bdd y (hy ▸ le_sup_right) le)
  rw [convex_measure_eq_lem_4124 x.pt.2 y.pt.2 le, T.convex_measure_eq_zero_lem_766 le, ENNReal.toReal_zero, add_zero] at sq
  have my := ConvexMeasureNs2062.convex_measure_le_lem_2072 (show m ≤ y.pt from show m.1 ≤ y.pt.1 from hy ▸ le_sup_left)
  change _ ≤ 4 * R * (val x.pt - val y.pt) at sq
  have e : 4 * R * (ε ^ 2 / (4 * R)) = ε ^ 2 := by field_simp
  refine ⟨y, show y.pt.1 ∈ P from hy ▸ h.sup _ hm.1 _ hn₀,
    (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  nlinarith

theorem abs_mem_lem_198 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : polynomial_rings_eq_lem_2166 x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := Chain2.convex_measure_eq_lem_5340 x x' hτ
  have term : ∀ s, (ConvexMeasureNs1242.shift (τ * s) x.pt ⊓ ConvexMeasureNs1242.shift (-(1 - τ) * s) x'.pt).1 ∈ P :=
    fun s => h.inf _ (convex_measure_mem_lem_274 (τ * s) x ▸ h.tensorPower _ hx _) _
      (convex_measure_mem_lem_274 (-(1 - τ) * s) x' ▸ h.tensorPower _ hx' _)
  have down : ∀ (z : T.X) {s : ℝ}, s ≤ 0 → ConvexMeasureNs1242.shift s z.pt ≤ z.pt := fun z s hs =>
    (z.mono_eq_lem_100 hs).trans_eq (ConvexMeasureNs1242.convex_measure_eq_lem_4136 _)
  have up : (polynomial_rings_eq_lem_2166 x x' τ).pt ≤ x.pt ⊔ x'.pt := lub.2 <| forall_mem_range.2 fun s => by
    rcases le_total 0 s with hs | hs
    · exact inf_le_right.trans ((down x' (by nlinarith [hτ.2])).trans le_sup_right)
    · exact inf_le_left.trans ((down x (by nlinarith [hτ.1])).trans le_sup_left)
  have hM : (polynomial_rings_eq_lem_2166 x x' τ).pt.1 ≤ T.tensorPower (-max φ φ') T.o :=
    (show _ ≤ x.pt.1 ⊔ x'.pt.1 from up).trans <|
      sup_le (hφ.mono (le_max_left _ _)).2 (hφ'.mono (le_max_right _ _)).2
  exact h.abs_mem_lem hM ⟨_, term 0, lub.1 ⟨0, rfl⟩⟩
    fun b hb => lub.2 (forall_mem_range.2 fun s => hb _ (term s) (lub.1 ⟨s, rfl⟩))

theorem abs_mem_lem_244 : ConvexMeasureNs650 (closure {x : T.X | x.pt.1 ∈ P}) where
  closed := isClosed_closure
  convex y hy y' hy' τ hτ := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, mvpoly_poly_tot_deg_le_lem_236⟩ := Metric.mem_closure_iff.1 hy (ε / 3) (by positivity)
    obtain ⟨z', hz', h_step_hyp_31694⟩ := Metric.mem_closure_iff.1 hy' (ε / 3) (by positivity)
    obtain ⟨w, hw, abs_lt_lem_58⟩ :=
      Metric.mem_closure_iff.1 (h.abs_mem_lem_198 hz hz' hτ) (ε / 3) (by positivity)
    refine ⟨w, hw, (dist_triangle _ (polynomial_rings_eq_lem_2166 z z' τ) _).trans_lt ?_⟩
    have := convex_measure_le_lem_1080 y y' z z' hτ
    have a₁ := mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_236.le (sub_nonneg.2 hτ.2)
    have a₂ := mul_le_mul_of_nonneg_left h_step_hyp_31694.le hτ.1
    linarith
  ne := let ⟨y, hy⟩ := h.convex_measure_eq_zero_lem_962 h.ne.some_mem
    ⟨y, subset_closure (show y.pt.1 ∈ P from hy ▸ h.ne.some_mem)⟩

theorem abs_eq_zero_lem_294 {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P})
    (h0 : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x'.pt.1 = 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.1 hx ε hε
  have rank : ConvexMeasureNs1242.rank (T.L Unit) = 1 := Nat.cast_one
  have convex_measure_eq_lem_7024 := Chain2.card_abs_eq_lem_18 (-y.convex_measure_eq_lem_7024) y
  have sq := Chain2.convex_measure_eq_lem_2162 (-y.convex_measure_eq_lem_7024) y x
  rw [rank, mul_one, add_neg_cancel] at convex_measure_eq_lem_7024
  rw [rank, show x.convex_measure_eq_lem_7024 = 0 from h0, dist_comm, dist_comm y x] at sq
  refine ⟨y.shift (-y.convex_measure_eq_lem_7024), ⟨(convex_measure_mem_lem_274 _ y ▸ h.tensorPower _ hy _ :), convex_measure_eq_lem_7024⟩, ?_⟩
  nlinarith [dist_nonneg (x := x) (y := y.shift (-y.convex_measure_eq_lem_7024)), dist_nonneg (x := x) (y := y)]

end CoreArithmeticNs50

end Closed2
end PlacedTensorLiouville
