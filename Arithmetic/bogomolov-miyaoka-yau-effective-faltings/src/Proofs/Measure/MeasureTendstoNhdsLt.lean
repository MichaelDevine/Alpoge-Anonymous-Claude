module

public import Proofs.Measure.MeasureMatrixTendsto7
public import Proofs.Measure.MeasureIntegrableMatrixDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem AuxStruct315.aux_lt_lem_175 {L : Type*} [Lattice L] [AuxStruct315 L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, aux_sym_6589⟩ := AuxStruct315.aux_lem_298 dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => AuxStruct315.aux_sym_5520 (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := aux_sym_6589.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace aux_sym_223
variable {T : aux_sym_223}

structure AuxNs99 (T : aux_sym_223) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.aux_sym_388 n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  aux_sym_9569 : ∀ n ∈ P, ∀ ϑ, T.aux_sym_9569 ϑ n ∈ P
  ne : P.Nonempty

theorem aux_mem_lem_2387 : T.o ∈ T.L Unit := aux_eq_lem_16223 T.o ▸ T.aux_sym_2712 Unit
theorem aux_mem_lem_932 : T.o ∈ T.C Unit := T.fld_1412 Unit aux_mem_lem_2387

theorem aux_sym_388.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.aux_sym_388 n φ) (le : φ ≤ φ') : T.aux_sym_388 n φ' :=
  ⟨(aux_sym_9837 le aux_mem_lem_932).trans h.1, h.2.trans (aux_sym_9837 (neg_le_neg le) aux_mem_lem_932)⟩

theorem aux_eq_lem_9079 {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toAuxStruct262.aux_sym_10069 S - T.toAuxStruct262.aux_sym_10069 S' := by
  rw [← aux_eq_lem_10697 hS hS', aux_sym_204, T.aux_sym_7315 h, ENNReal.toReal_zero, sub_zero]

theorem aux_eq_lem_8339 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.aux_sym_9569 (-s) x.pt.1 := by
  rw [T.fld_178, neg_neg]
  rfl

theorem AuxStruct247.aux_eq_lem_13191 {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.aux_sym_85 g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.aux_sym_85 g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.aux_sym_85 g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace AuxNs99
variable {P : Set (T.Sub Unit)} (h : T.AuxNs99 P)
include h

theorem aux_lem_88 {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.aux_sym_9569 (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, h_step_44909⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, h_step_18976, hψ, h_step_45523⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.aux_sym_388 n ψ := fun n h₁ h₂ =>
    ⟨(aux_sym_9837 h_step_45523 aux_mem_lem_932).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (aux_sym_9837 (neg_le_neg hψ) aux_mem_lem_932)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le h_step_44909⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have aux_sym_588 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, h_step_44909⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    AuxStruct315.aux_lt_lem_175 dir aux_sym_588 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := aux_lem_593 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (dist_le_lem_62 x x' (bdd _ h_step_44909 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.aux_sym_7315 up, aux_eq_lem_9079 x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem aux_mem_lem_1205 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    aux_sym_3431 x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := AuxNs423.aux_lem_23712 x x' hτ
  have mem : ∀ s : ℝ, (AuxNs3889.shift (τ * s) x.pt ⊓ AuxNs3889.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (aux_eq_lem_8339 (τ * s) x ▸ h.aux_sym_9569 _ hx _) _ (aux_eq_lem_8339 (-(1 - τ) * s) x' ▸ h.aux_sym_9569 _ hx' _)
  refine h.aux_lem_88 (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, aux_mem_lem_1060 _ aux_mem_lem_2387⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.aux_mono_lem_124 (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [AuxNs3889.aux_lem_18303] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.aux_mono_lem_124 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [AuxNs3889.aux_lem_18303] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem aux_mem_lem_1577 : AuxNs2133 (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, h_step_52720⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', h_step_14093⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendsto_nhds_of_filter_lem_2 h_step_52720 h_step_14093 tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.aux_mem_lem_1205 (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := aux_lem_593 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem aux_eq_zero_lem_1394 {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toAuxStruct262.aux_sym_10069 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toAuxStruct262.aux_sym_10069 x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : AuxNs3889.rank (T.L Unit) = 1 := Nat.cast_one
  have aux_sym_10069 : Tendsto (fun i => (a i).aux_sym_10069) atTop (𝓝 0) := h0 ▸ (AuxNs423.continuous_lem_89.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).aux_sym_10069)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using aux_sym_10069.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, AuxNs423.dist_eq_lem_37, rank]
    simp
  · exact (aux_eq_lem_8339 _ _ ▸ h.aux_sym_9569 _ (ha i) _ :)
  · change ((a i).shift (-(a i).aux_sym_10069)).aux_sym_10069 = 0
    rw [AuxNs423.aux_eq_lem_10937, rank, mul_one, add_neg_cancel]
end AuxNs99

end aux_sym_223
end aux_sym_4249
