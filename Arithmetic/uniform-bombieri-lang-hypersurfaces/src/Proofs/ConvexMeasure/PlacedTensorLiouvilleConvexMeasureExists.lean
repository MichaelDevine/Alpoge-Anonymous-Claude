module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem ConvexMeasureNs2062.convex_measure_exists_lem_68 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs2062.core_arithmetic_exists_lem_18 dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => ConvexMeasureNs2062.convex_measure_le_lem_2072 (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := core_arithmetic_eq_lem_15176.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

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

theorem Bounded2.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded2 n φ) (le : φ ≤ φ') : T.Bounded2 n φ' :=
  ⟨(convex_measure_le_lem_3892 le convex_measure_le_lem_1412).trans h.1, h.2.trans (convex_measure_le_lem_3892 (neg_le_neg le) convex_measure_le_lem_1412)⟩

theorem convex_measure_eq_lem_4124 {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' := by
  rw [← convex_measure_eq_lem_4834 hS hS', IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 h, ENNReal.toReal_zero, sub_zero]

theorem convex_measure_mem_lem_274 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.tensorPower (-s) x.pt.1 := by
  rw [T.prop_fld_156, neg_neg]
  rfl

theorem ConvexMeasureNs1594.convex_measure_eq_lem_6054 {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.val_iff_lem g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.val_iff_lem g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.val_iff_lem g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace CoreArithmeticNs50
variable {P : Set (T.Sub Unit)} (h : T.CoreArithmeticNs50 P)
include h

theorem abs_mem_lem {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.tensorPower (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, h_le_hyp_12506⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, h_step_hyp_21456, hψ, h_step_hyp_51394⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.Bounded2 n ψ := fun n h₁ h₂ =>
    ⟨(convex_measure_le_lem_3892 h_step_hyp_51394 convex_measure_le_lem_1412).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (convex_measure_le_lem_3892 (neg_le_neg hψ) convex_measure_le_lem_1412)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le h_le_hyp_12506⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have val_fld_120 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, h_le_hyp_12506⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    ConvexMeasureNs2062.convex_measure_exists_lem_68 dir val_fld_120 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := mvpoly_poly_ne_zero_lem_8 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (convex_measure_le_lem_736 x x' (bdd _ h_le_hyp_12506 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.convex_measure_eq_zero_lem_766 up, convex_measure_eq_lem_4124 x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem abs_mem_lem_198 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    polynomial_rings_eq_lem_2166 x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := Chain2.convex_measure_eq_lem_5340 x x' hτ
  have mem : ∀ s : ℝ, (ConvexMeasureNs1242.shift (τ * s) x.pt ⊓ ConvexMeasureNs1242.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (convex_measure_mem_lem_274 (τ * s) x ▸ h.tensorPower _ hx _) _ (convex_measure_mem_lem_274 (-(1 - τ) * s) x' ▸ h.tensorPower _ hx' _)
  refine h.abs_mem_lem (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, tendsto_mem_lem_8 _ convex_measure_mem_lem_450⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.mono_eq_lem_100 (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ConvexMeasureNs1242.convex_measure_eq_lem_4136] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.mono_eq_lem_100 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ConvexMeasureNs1242.convex_measure_eq_lem_4136] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem abs_mem_lem_244 : ConvexMeasureNs650 (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, h_step_hyp_59574⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', h_step_hyp_15970⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendsto_eq_lem_56 h_step_hyp_59574 h_step_hyp_15970 tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.abs_mem_lem_198 (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := mvpoly_poly_ne_zero_lem_8 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem abs_eq_zero_lem_294 {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ConvexMeasureNs1242.rank (T.L Unit) = 1 := Nat.cast_one
  have convex_measure_eq_lem_7024 : Tendsto (fun i => (a i).convex_measure_eq_lem_7024) atTop (𝓝 0) := h0 ▸ (Chain2.cont_eq_lem_156.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).convex_measure_eq_lem_7024)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using convex_measure_eq_lem_7024.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, Chain2.convex_measure_eq_lem_2162, rank]
    simp
  · exact (convex_measure_mem_lem_274 _ _ ▸ h.tensorPower _ (ha i) _ :)
  · change ((a i).shift (-(a i).convex_measure_eq_lem_7024)).convex_measure_eq_lem_7024 = 0
    rw [Chain2.card_abs_eq_lem_18, rank, mul_one, add_neg_cancel]
end CoreArithmeticNs50

end Closed2
end PlacedTensorLiouville
