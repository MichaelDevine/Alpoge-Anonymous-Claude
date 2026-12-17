module

public import Proofs.Measure.MeasureMatrixFilterDefs2
import Proofs.Measure.MeasureIntegrableIntegralEq28
import Proofs.Matrix.MatrixNnrealCardEq
import Proofs.Matrix.MatrixTendstoEventually8
import Proofs.Finset.FinsetMod17

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [AuxClass N] [DecidableEq N]

theorem aux_sym_10020.eq_of_dist_nnreal_lem {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have aux_sym_8482 : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_ofNat]
    ring
  rw [box, mid, aux_sym_10020.aux_eq_lem_12994 _ _ _ (by norm_num)]
  exact eq_of_dist_lem_12 (by norm_num) (by rw [aux_sym_8482, dist_comm, h₁]) (by rw [h₂, ← aux_sym_8482]; norm_num)
theorem AuxNs1559.aux_lem_53 {K : Type} [Field K] {M : aux_sym_3844.{u} K} (hm : M.aux_sym_127 = 1) {Q : aux_sym_1917 N → Prop}
    (hQ : AuxNs3830 Q) {F : aux_sym_1917 N → M.F} (h : AuxNs1559 Q F) :
    F aux_sym_1917.aux_sym_256 = 0 ∧ (∀ x, Q x → (F x).aux_sym_181 = 0 ∧ aux_sym_2804 (F x) = x.norm ∧
      (∀ b, aux_sym_3844.aux_sym_6360 ((F x).step b) = auxDef_3573 x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.aux_sym_226 ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' →
      aux_sym_6129 (F x) (F x') = aux_sym_1917.aux_sym_4755 I x x' ∧ dist (F x) (F x') = aux_sym_1917.integralFinsetDef I x x' ∧
      ∀ ϑ, integralCardDef F (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ := by
  refine ⟨AuxNs5595.aux_sym_7334 h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨AuxNs5595.aux_sym_4277 h hx hx' hc, AuxNs5595.aux_lem_575 h hx hx' hc, AuxNs5595.aux_eq_lem_8557 h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨AuxNs5595.aux_sym_5814 h hx hI, AuxNs5595.aux_sym_4301 h hx hI, AuxNs5595.aux_eq_lem_13720 h hx hI, fun _ => AuxNs5595.aux_sym_4900 h hQ hx⟩
private theorem of_finset_lem_373 {I : Finset N} {x : aux_sym_1917 N} (hx : x.AuxNs423) (h : x.AuxNs6217 I) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    (x.lift ϱ I).AuxNs423 :=
  ⟨⟨I, h.lift h_step_2350⟩, fun t ht => by
    rw [aux_sym_1917.lift, ite_eq_left ht, aux_sym_1917.aux_decl_158, hx.2 _ (by linarith), bot_sup_eq, AuxNs6200.aux_eq_lem_15359]⟩
theorem AuxNs6375.eq_of_nnreal_finset_lem_3 (m : AuxNs6375 N) {I : Finset N} {x : aux_sym_1917 N} (hx : x.AuxNs423) (h : x.AuxNs6217 I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ m.F x := by
  have below := (h.aux_lem_21446 ϱ.2 le_rfl).1
  have top := (h.aux_lem_21446 le_rfl le_rfl).2.1
  rw [h.aux_sym_26] at below top
  exact AuxNs5595.eq_of_nnreal_lem_52 m.normal (of_finset_lem_373 hx h ϱ.2) hx (aux_sym_1917.aux_lem_23342 (I := I) le_rfl) below
    (h.aux_lem_21446 ϱ.2 le_rfl).2.1 top fun u hu => aux_sym_1917.aux_eq_lem_15994 h hu ϱ.2
theorem AuxNs6375.rep (m : AuxNs6375 N) : aux_sym_96 aux_sym_1917.AuxNs423 (integralCardDef m.F) m.M m.F :=
  ⟨m.mass, (AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal).1, fun _ _ => rfl⟩
private theorem AuxNs6375.aux_eq_lem_9139 (m : AuxNs6375 N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ)
    (g : Equiv.Perm (auxDef_77 N)) (hs : ∀ i, (s.x i).AuxNs423) (hg : AuxNs4763 g) :
    integralCardDef m.F (s.auxDef_11642 (aux_sym_1917.move g)) = integralCardDef m.F s := by
  rw [aux_eq_lem_11755, aux_eq_lem_11755]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem AuxNs6375.eq_of_finset_lem_377 (m : AuxNs6375 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : aux_sym_10109 N ρ κ) (I I' : Finset N) (x' : aux_sym_1917 N) (hs : s.AuxNs91 aux_sym_1917.AuxNs423) (on : s.aux_sym_7508 I) (hx' : x'.AuxNs423)
    (aux_sym_10396 : x'.AuxNs6217 I') (hd : Disjoint I I') : integralCardDef m.F (s.auxDef_11642 fun x => x.add x') = integralCardDef m.F s := by
  have box := AuxNs5595.card_eq_lem_123 m.mass hs.2 (m.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', aux_sym_10396, rfl⟩) s.β
  rw [AuxNs5595.aux_sym_5814 m.normal hx' aux_sym_10396, mul_zero, add_zero] at box
  rw [aux_eq_lem_11755, aux_eq_lem_11755, ← box]
  simp only [aux_sym_10109.auxDef_11642, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) aux_sym_10396 hd]
private theorem AuxNs6375.aux_sym_8186 (m : AuxNs6375 N) : AuxNs263 aux_sym_1917.AuxNs423 (integralCardDef m.F) where
  add := aux_lem_3318 m.mass _ _
  diag x β hx := by
    rw [aux_eq_lem_11755]
    refine (matrix_sum_eq_lem_22 m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (aux_sym_10109.aux_decl_431 x β).x j = x j from rfl, AuxNs5595.aux_sym_5814 m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := le_of_matrix_lem_99 m.mass _ _
  aux_sym_9805 := le_of_matrix_lem_62 m.mass _ _
  move s g hs := m.aux_eq_lem_9139 s g hs.1
  context := m.eq_of_finset_lem_377
  raise := card_eq_lem_103 m.mass _ _
theorem AuxNs6375.aux_lem_7770 (m : AuxNs6375 N) : AuxNs6188 aux_sym_1917.AuxNs423 (integralCardDef m.F) m.Δ where
  aux_sym_8186 := m.aux_sym_8186
  aux_sym_1155 := m.aux_sym_1155
  unit s i q hq _ _ := aux_eq_lem_3787 m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).aux_sym_226 ξ) = ξ • m.F (s.x i) := fun i =>
      AuxNs5595.aux_sym_4900 m.normal aux_lem_12115 (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [aux_eq_lem_11755, aux_eq_lem_11755, ← eq_of_nnreal_lem_316 m.mass hs.2]
    simp only [aux_sym_10109.aux_sym_226, smul]
  convex s hs := (convex_lem_16 m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (aux_eq_lem_11755 m.F (s.aux_sym_2890 β)).symm
  pair _ _ _ ϑ hx hx' hc := AuxNs5595.aux_eq_lem_8557 m.normal m.mass hx hx' hc ϑ

theorem sum_le_of_matrix_tendsto_lem {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (aux_sym_5952 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ MatrixSumStruct2 v sh w ∧
      d i ≤ matrixLogSumDef v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ MatrixSumStruct2 v sh w ∧ d' ≤ matrixLogSumDef v w := by
  refine AuxNs5595.sum_le_of_tendsto_eventually_lem (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (aux_sym_5952 β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem aux_le_lem_6962 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, MatrixSumStruct2 v sh w → matrixLogSumDef v w ≤ C :=
  let ⟨C, hC⟩ := AuxNs5595.compact_lem_6.bddAbove_image (AuxNs5595.continuous_of_matrix_lem_4 v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, AuxNs5595.aux_lem_8027 h, rfl⟩⟩
theorem log_le_of_matrix_lem_5 {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : MatrixSumStruct2 (fun _ _ => 1) sh w) :
    matrixLogSumDef (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [matrixLogSumDef, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem AuxNs263.sum_le_lem_324 {Q : aux_sym_1917 N → Prop} {f : auxDef_6965 N} (h : AuxNs263 Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (c : ρ → κ) (hs : s.AuxNs91 Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [aux_sym_10109.aux_decl_431, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end aux_sym_4249
