module
public import Proofs.Measure.MeasurePolyFilterLe7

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
  have h₁ := AuxNs4528.dist_le_lem_345 ξ s z z'
  have h₂ := AuxNs4528.dist_le_lem_65 ξ aux_sym_444 s z'
  linarith

theorem tendsto_nhds_lem_195 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → AuxNs4528 Λ M}
    {η : AuxNs4528 Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => AuxNs4528.aux_sym_281 s (z i) (ξ i)) l (𝓝 (AuxNs4528.aux_sym_281 s y η)) := by
  have aux_sym_9322 : Tendsto (fun i => dist (z i) y) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hz
  have h_step_9706 : Tendsto (fun i => dist (ξ i) η) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i => aux_sym_2804 (z i)) l (𝓝 (aux_sym_2804 y)) := hz.dist tendsto_const_nhds
  have h_step_47648 : Tendsto (fun i => aux_sym_2804 (ξ i)) l (𝓝 (aux_sym_2804 η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i => dist (z i) y * (aux_sym_2804 (ξ i) + aux_sym_2804 η) + (aux_sym_2804 (z i) + aux_sym_2804 y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (aux_sym_9322.mul (h_step_47648.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul h_step_9706)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  have a := dist_le_lem_57 s (z i) y (ξ i) η
  have b := dist_le_lem_57 s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := aux_sym_6881 (ξ i)
  have := aux_sym_6881 η
  have := aux_sym_6881 (z i)
  have := aux_sym_6881 y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem tendsto_nhds_lem_260 {α X : Type*} [MetricSpace X] [aux_sym_10020 X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => aux_sym_6129 (x i) (y i)) l (𝓝 (aux_sym_6129 a b)) :=
      by
  unfold aux_sym_6129 aux_sym_2804
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → AuxNs4528 Λ M}

theorem of_tendsto_nhds_lem_8 (H : ∀ n, AuxNs4528.AuxNs3240 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n => ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v aux_sym_6589 => tendsto_iff_dist_tendsto_zero.1 (hz v aux_sym_6589)
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).aux_le_lem_87 (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

theorem of_tendsto_nhds_lem_15 (H : ∀ n, AuxNs4528.AuxNs3240 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : AuxNs4528 Λ M} (hg : Tendsto h atTop (𝓝 g)) : AuxNs4528.AuxNs3240 N y g := by
  have hle : ∀ ξ : AuxNs4528 Λ M, ξ.AuxNs1207 → AuxNs4528.AuxNs6552 N y ξ ≤ aux_sym_6129 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v aux_sym_6589 => tendsto_nhds_lem_195 v (hz v aux_sym_6589) tendsto_const_nhds).sub_const ξ.aux_sym_92)
      (tendsto_nhds_lem_260 tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  set L := ∑ v ∈ N, AuxNs4528.aux_sym_281 v (y v) g - aux_sym_2804 g ^ 2
  have aux_sym_4448 : Tendsto (fun n => (h n).aux_sym_92) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v aux_sym_6589 => tendsto_nhds_lem_195 v (hz v aux_sym_6589) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n => ?_
    have := (H n).eq
    unfold AuxNs4528.AuxNs6552 aux_sym_2804 at this
    linarith
  have hL : 0 ≤ L := ge_of_tendsto' aux_sym_4448 fun n => ENNReal.toReal_nonneg
  have hD : Tendsto (fun n => (h n).aux_sym_235) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal aux_sym_4448).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have h_step_54951 : g.aux_sym_235 ≤ ENNReal.ofReal L := (AuxNs4528.filter_le_of_tendsto_nhds_lem_2 g h hg).trans_eq hD.liminf_eq
  have fin : g.AuxNs1207 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_54951
  have hgd : g.aux_sym_92 ≤ L := ENNReal.toReal_le_of_le_ofReal hL h_step_54951
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (aux_sym_2604 g)) ?_⟩
  delta AuxNs4528.AuxNs6552
  linarith

omit [Infinite K] in
theorem aux_lem_25358 (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem aux_lem_32589 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem aux_eq_lem_15392 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold AuxNs1460.Q
  push_cast
  ring

omit [Infinite K] in
theorem aux_injective_lem_236 (f : ℕ) : Function.Injective (Λ.aux_sym_196 f) := fun a b hab => by
  rw [← Λ.aux_eq_lem_7907 f a, hab, Λ.aux_eq_lem_7907]

theorem aux_eq_lem_14746 (f : ℕ) (ξ : AuxNs4528 Λ M) (s : OnePoint K) : (AuxNs4528.aux_decl_111^[f] ξ).aux_sym_347 s = ξ.aux_sym_347 (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, aux_lem_32589]
  | succ f ih => rw [Function.iterate_succ_apply', AuxNs4528.aux_eq_lem_11114, ih, aux_lem_25358 f s]

theorem aux_eq_lem_10060 (f : ℕ) (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (x : M.F) :
    aux_sym_6129 (AuxNs4528.aux_decl_111^[f] ξ) (AuxNs4528.aux_decl_111^[f] η) = aux_sym_6129 ξ η ∧ (AuxNs4528.aux_decl_111^[f] ξ).aux_sym_235 = Λ.Q f * ξ.aux_sym_235 ∧
      AuxNs4528.aux_sym_281 s (Λ.Q f • x) (AuxNs4528.aux_decl_111^[f] ξ) = Λ.Q f * AuxNs4528.aux_sym_281 (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [AuxNs1460.Q, aux_lem_32589]
  | succ f ih =>
    obtain ⟨aux_sym_7635, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨aux_sym_4725, d2, c2⟩ := AuxNs4528.nnreal_eq_lem_59 (AuxNs4528.aux_decl_111^[f] ξ) (AuxNs4528.aux_decl_111^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨aux_sym_4725.trans aux_sym_7635, ?_, ?_⟩
    · rw [d2, d1, aux_eq_lem_15392]
      push_cast
      ring
    · rw [aux_eq_lem_15392, mul_smul, c2, c1, aux_lem_25358 f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

theorem aux_eq_lem_1580 {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : AuxNs4528 Λ M) :
    AuxNs4528.AuxNs6552 (insert s N) y' ξ = AuxNs4528.aux_sym_281 s (y' s) ξ + AuxNs4528.AuxNs6552 N y ξ := by
  have : ∑ v ∈ N, AuxNs4528.aux_sym_281 v (y' v) ξ = ∑ v ∈ N, AuxNs4528.aux_sym_281 v (y v) ξ :=
    Finset.sum_congr rfl fun v aux_sym_6589 => by rw [e v aux_sym_6589]
  delta AuxNs4528.AuxNs6552
  rw [Finset.sum_insert hs, this]
  ring

theorem eq_of_finset_lem_321 (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : AuxNs4528 Λ M) :
    AuxNs4528.AuxNs6552 (N.image (Λ.aux_sym_196 f)) (fun v => Λ.Q f • y (Λ.up f v)) (AuxNs4528.aux_decl_111^[f] ξ) = Λ.Q f * AuxNs4528.AuxNs6552 N y ξ :=
      by
  have hc : ∀ v, AuxNs4528.aux_sym_281 (Λ.aux_sym_196 f v) (Λ.Q f • y (Λ.up f (Λ.aux_sym_196 f v))) (AuxNs4528.aux_decl_111^[f] ξ) =
      Λ.Q f * AuxNs4528.aux_sym_281 v (y v) ξ := fun v => by
    rw [(aux_eq_lem_10060 f ξ ξ _ _).2.2, Λ.aux_eq_lem_7907]
  have hd : (AuxNs4528.aux_decl_111^[f] ξ).aux_sym_92 = Λ.Q f * ξ.aux_sym_92 := by
    show ((AuxNs4528.aux_decl_111^[f] ξ).aux_sym_235).toReal = (Λ.Q f : ℝ) * ξ.aux_sym_235.toReal
    rw [(aux_eq_lem_10060 f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta AuxNs4528.AuxNs6552
  simp only [Finset.sum_image fun a _ b _ hab => aux_injective_lem_236 f hab, hc, hd, ← Finset.mul_sum]
  ring

theorem aux_lem_6501 (f : ℕ) {g : AuxNs4528 Λ M}
    (H : AuxNs4528.AuxNs3240 (N.image (Λ.aux_sym_196 f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • AuxNs4528.aux_decl_111^[f] g)) :
    AuxNs4528.AuxNs3240 N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.aux_lt_lem_1298 f
  have h_step_5815 : ∀ ξ : AuxNs4528 Λ M, (AuxNs4528.aux_decl_111^[f] ξ).aux_sym_235 = Λ.Q f * ξ.aux_sym_235 :=
    fun ξ => (aux_eq_lem_10060 f ξ ξ OnePoint.infty 0).2.1
  have h_step_14260 : ∀ ξ : AuxNs4528 Λ M, aux_sym_2804 (AuxNs4528.aux_decl_111^[f] ξ) = aux_sym_2804 ξ := fun ξ => by
    have := (aux_eq_lem_10060 f ξ ξ OnePoint.infty 0).1
    rw [aux_sym_2604, aux_sym_2604] at this
    exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 this
  have fin : g.AuxNs1207 := by
    intro htop
    have h1 : (Λ.Q f • AuxNs4528.aux_decl_111^[f] g).aux_sym_235 ≠ ∞ := H.fin
    simp [AuxNs4528.aux_eq_lem_6298, h_step_5815, htop, (Λ.aux_lt_lem_1298 f).ne'] at h1
  refine ⟨fin, fun ξ hξ => ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [h_step_5815]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [eq_of_finset_lem_321, eq_of_nnreal_lem_359, (aux_eq_lem_10060 f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [AuxNs4528.eq_of_nnreal_lem_238, eq_of_finset_lem_321, aux_eq_lem_14871, h_step_14260] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * AuxNs4528.AuxNs6552 N y g) = Λ.Q f * (Λ.Q f * aux_sym_2804 g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end AuxNs2833
end aux_sym_10033
end aux_sym_4249
