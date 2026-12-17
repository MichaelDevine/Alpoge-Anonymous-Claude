module

public import Proofs.Measure.MeasurePolyFilterLe3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace AuxNs2833
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem dist_le_lem_57 (s : OnePoint K) (z z' : M.F) (ξ aux_sym_444 : AuxNs4528 Λ M) :
    AuxNs4528.aux_sym_281 s z ξ - AuxNs4528.aux_sym_281 s z' aux_sym_444 ≤ dist z z' * aux_sym_2804 ξ + aux_sym_2804 z' * dist ξ aux_sym_444 := by
  linarith [AuxNs4528.dist_le_lem_345 ξ s z z', AuxNs4528.dist_le_lem_65 ξ aux_sym_444 s z']

theorem tendsto_nhds_lem_195 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → AuxNs4528 Λ M}
    {η : AuxNs4528 Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => AuxNs4528.aux_sym_281 s (z i) (ξ i)) l (𝓝 (AuxNs4528.aux_sym_281 s y η)) := by
  have up : Tendsto (fun i => AuxNs4528.aux_sym_281 s y η + (dist (z i) y * aux_sym_2804 (ξ i) + aux_sym_2804 y * dist (ξ i) η)) l
      (𝓝 (AuxNs4528.aux_sym_281 s y η + (dist y y * aux_sym_2804 η + aux_sym_2804 y * dist η η))) := by
    unfold aux_sym_2804
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => AuxNs4528.aux_sym_281 s y η - (dist y (z i) * aux_sym_2804 η + aux_sym_2804 (z i) * dist η (ξ i))) l
      (𝓝 (AuxNs4528.aux_sym_281 s y η - (dist y y * aux_sym_2804 η + aux_sym_2804 y * dist η η))) := by
    unfold aux_sym_2804
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [dist_le_lem_57 s y (z i) η (ξ i)]) fun i => by linarith [dist_le_lem_57 s (z i) y (ξ i) η]

theorem tendsto_nhds_lem_260 {α X : Type*} [MetricSpace X] [aux_sym_10020 X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => aux_sym_6129 (x i) (y i)) l (𝓝 (aux_sym_6129 a b)) := by
  unfold aux_sym_6129 aux_sym_2804
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → AuxNs4528 Λ M}

theorem of_tendsto_nhds_lem_8 (H : ∀ n, AuxNs4528.AuxNs3240 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v aux_sym_6589 =>
      ((hz v aux_sym_6589).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v aux_sym_6589).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).aux_le_lem_87 (H m.2)) sum)

theorem of_tendsto_nhds_lem_15 (H : ∀ n, AuxNs4528.AuxNs3240 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : AuxNs4528 Λ M} (hg : Tendsto h atTop (𝓝 g)) : AuxNs4528.AuxNs3240 N y g := by
  have le : ∀ ξ : AuxNs4528 Λ M, ξ.AuxNs1207 → AuxNs4528.AuxNs6552 N y ξ ≤ aux_sym_6129 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v aux_sym_6589 =>
      tendsto_nhds_lem_195 v (hz v aux_sym_6589) tendsto_const_nhds).sub_const ξ.aux_sym_92) (tendsto_nhds_lem_260 tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).aux_sym_92) atTop (𝓝 (∑ v ∈ N, AuxNs4528.aux_sym_281 v (y v) g - aux_sym_6129 g g)) := by
    refine ((tendsto_finsetSum N fun v aux_sym_6589 => tendsto_nhds_lem_195 v (hz v aux_sym_6589) hg).sub (tendsto_nhds_lem_260 hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [AuxNs4528.AuxNs6552] at this
    rw [aux_sym_2604]
    linarith
  have Dg : Tendsto (fun n => (h n).aux_sym_235) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, AuxNs4528.aux_sym_281 v (y v) g - aux_sym_6129 g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have aux_sym_2982 := (g.filter_le_of_tendsto_nhds_lem_2 h hg).trans_eq Dg.liminf_eq
  have fin : g.AuxNs1207 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top aux_sym_2982
  have aux_sym_4155 : g.aux_sym_92 ≤ ∑ v ∈ N, AuxNs4528.aux_sym_281 v (y v) g - aux_sym_6129 g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) aux_sym_2982
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (aux_sym_2604 g)) ?_⟩
  rw [AuxNs4528.AuxNs6552, ← aux_sym_2604]
  linarith

omit [Infinite K] in
theorem aux_lem_25358 (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem aux_lem_32589 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem aux_eq_lem_15392 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [AuxNs1460.Q, pow_succ']

omit [Infinite K] in
theorem aux_injective_lem_236 (f : ℕ) : Function.Injective (Λ.aux_sym_196 f) := Function.LeftInverse.injective (Λ.aux_eq_lem_7907 f)

theorem aux_eq_lem_14746 (f : ℕ) (ξ : AuxNs4528 Λ M) (s : OnePoint K) : (AuxNs4528.aux_decl_111^[f] ξ).aux_sym_347 s = ξ.aux_sym_347 (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [aux_lem_32589, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', AuxNs4528.aux_eq_lem_11114, ih, aux_lem_25358 f]

theorem aux_eq_lem_10060 (f : ℕ) (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (x : M.F) :
    aux_sym_6129 (AuxNs4528.aux_decl_111^[f] ξ) (AuxNs4528.aux_decl_111^[f] η) = aux_sym_6129 ξ η ∧ (AuxNs4528.aux_decl_111^[f] ξ).aux_sym_235 = Λ.Q f * ξ.aux_sym_235 ∧
      AuxNs4528.aux_sym_281 s (Λ.Q f • x) (AuxNs4528.aux_decl_111^[f] ξ) = Λ.Q f * AuxNs4528.aux_sym_281 (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [AuxNs1460.Q, aux_lem_32589]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := AuxNs4528.nnreal_eq_lem_59 (AuxNs4528.aux_decl_111^[f] ξ) (AuxNs4528.aux_decl_111^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', aux_eq_lem_15392, mul_smul, aux_lem_25358 f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem aux_eq_lem_1580 {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : AuxNs4528 Λ M) :
    AuxNs4528.AuxNs6552 (insert s N) y' ξ = AuxNs4528.aux_sym_281 s (y' s) ξ + AuxNs4528.AuxNs6552 N y ξ := by
  rw [AuxNs4528.AuxNs6552, AuxNs4528.AuxNs6552, Finset.sum_insert hs, Finset.sum_congr rfl fun v aux_sym_6589 => congrArg (AuxNs4528.aux_sym_281 v · ξ) (e v aux_sym_6589),
    add_sub_assoc]

theorem eq_of_finset_lem_321 (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : AuxNs4528 Λ M) :
    AuxNs4528.AuxNs6552 (N.image (Λ.aux_sym_196 f)) (fun v => Λ.Q f • y (Λ.up f v)) (AuxNs4528.aux_decl_111^[f] ξ) = Λ.Q f * AuxNs4528.AuxNs6552 N y ξ := by
  have con := fun s x => (aux_eq_lem_10060 f ξ ξ s x).2.2
  simp only [AuxNs4528.AuxNs6552, AuxNs4528.aux_sym_92, (aux_eq_lem_10060 f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (aux_injective_lem_236 f).injOn, AuxNs1460.aux_eq_lem_7907, mul_sub, Finset.mul_sum]

theorem aux_lem_6501 (f : ℕ) {g : AuxNs4528 Λ M}
    (H : AuxNs4528.AuxNs3240 (N.image (Λ.aux_sym_196 f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • AuxNs4528.aux_decl_111^[f] g)) :
    AuxNs4528.AuxNs3240 N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.aux_lt_lem_1298 f
  have spec := fun ξ η : AuxNs4528 Λ M => aux_eq_lem_10060 f ξ η OnePoint.infty 0
  have fin : ∀ ξ : AuxNs4528 Λ M, (AuxNs4528.aux_decl_111^[f] ξ).AuxNs1207 ↔ ξ.AuxNs1207 := fun ξ => by
    simp [AuxNs4528.AuxNs1207, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.aux_lt_lem_1298 f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.aux_lt_lem_1298 f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [eq_of_finset_lem_321, eq_of_nnreal_lem_359, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [AuxNs4528.eq_of_nnreal_lem_238, eq_of_finset_lem_321, ← aux_sym_2604, aux_sym_3973, (spec g g).1, aux_sym_2604, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end AuxNs2833
end aux_sym_10033
end aux_sym_4249
