module

public import Proofs.Measure.MeasurePolyTendsto4

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace AuxNs3080
open AuxNs4528
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : AuxNs4528 Λ M}

structure AuxNs46 (ξ : AuxNs4528 Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).aux_sym_92 ≠ ∞

theorem AuxNs46.integral_ennreal_eq_lem_11 (h : AuxNs46 ξ) : ξ.aux_sym_235 = ENNReal.ofReal (∫ a, (ξ.step a).aux_sym_92.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (aux_sym_6440.integrable_lem_55 h.fin (fun x => x.aux_sym_92.toReal) (by simp [aux_lem_16155]) (by simp [aux_eq_zero_lem_49]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), aux_sym_235]

theorem AuxNs46.aux_sym_4288 (h : AuxNs46 ξ) : ξ.AuxNs1207 := h.integral_ennreal_eq_lem_11.trans_ne ENNReal.ofReal_ne_top

theorem AuxNs46.aux_eq_lem_2253 (h : AuxNs46 ξ) : AuxNs6552 N z ξ = aux_sym_6440.integralDef_6 (sumDef_114 N z) ξ := by
  have bot : (aux_sym_8690.aux_sym_92 (⊥ : aux_sym_8690 Λ M)).toReal = 0 := by simp [aux_lem_16155]
  have top : (aux_sym_8690.aux_sym_92 (⊤ : aux_sym_8690 Λ M)).toReal = 0 := by simp [aux_eq_zero_lem_49]
  unfold sumDef_114
  rw [aux_sym_6440.aux_eq_lem_1864 h.fin (by simp [aux_eq_zero_lem_596]) bot, aux_sym_6440.sum_eq_of_finset_lem_139 h.fin N fun v => aux_eq_zero_lem_596 v (z v),
    aux_sym_6440.integral_eq_lem_62 h.fin bot top, AuxNs6552, AuxNs4528.aux_sym_92, h.integral_ennreal_eq_lem_11,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem aux_lem_28440 {x : aux_sym_8690 Λ M} (hx : x.aux_sym_92 ≠ ∞) : AuxNs46 (aux_sym_6440.aux_sym_294 x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [aux_sym_6440.aux_sym_4019]; split_ifs <;> simp)
  dg a := by
    rw [aux_sym_6440.aux_sym_4019]
    split_ifs <;> simp [aux_eq_zero_lem_49, aux_lem_16155, hx]

theorem aux_eq_lem_737 {x : aux_sym_8690 Λ M} (hx : x.aux_sym_92 ≠ ∞) : AuxNs6552 N z (aux_sym_6440.aux_sym_294 x) = sumDef_114 N z x := by
  rw [(aux_lem_28440 hx).aux_eq_lem_2253, aux_sym_6440.aux_eq_lem_6874 (aux_eq_zero_lem_1633 N z)]

theorem aux_lem_20594 (c : AuxStruct209 M) (f : ℕ) : AuxNs46 (c.auxDef_782 Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := aux_ne_lem_252 f _ (c.deg a)

def auxDef_8729 (Λ : AuxNs1460 K) (M : aux_sym_3844.{0} K) : Sublattice (aux_sym_8690 Λ M) where
  carrier := {x | x.aux_sym_92 ≠ ∞}
  supClosed' _ hx _ hy := (aux_ne_lem_173 hx hy).1
  infClosed' _ hx _ hy := (aux_ne_lem_173 hx hy).2

theorem AuxNs46.box (h : AuxNs46 ξ) (h' : AuxNs46 η) :
    AuxNs46 (ξ ⊞₂ η) ∧ AuxNs6552 N z ξ + AuxNs6552 N z η ≤ AuxNs6552 N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := aux_sym_6440.aux_le_lem_3885 (sumDef_114 N z) (auxDef_8729 Λ M) (aux_eq_zero_lem_1633 N z)
    (fun _ hx _ hy => aux_le_lem_8913 N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : AuxNs46 (ξ ⊞₂ η) := ⟨aux_sym_6440.aux_lem_12887 h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.aux_eq_lem_2253, h'.aux_eq_lem_2253, simple.aux_eq_lem_2253]⟩

theorem AuxNs46.aux_sym_10573 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h : AuxNs46 ξ) :
    AuxNs46 (ξ.aux_sym_10573 d) ∧ AuxNs6552 N z ξ ≤ AuxNs6552 N (fun v => d.aux_sym_4638 (z v)) (ξ.aux_sym_10573 d) := by
  have simple : AuxNs46 (ξ.aux_sym_10573 d) :=
    ⟨aux_sym_6440.aux_lem_33178 _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (aux_sym_8690.aux_le_lem_10487 d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.aux_eq_lem_2253, simple.aux_eq_lem_2253, AuxNs4528.aux_sym_10573, aux_sym_6440.aux_eq_lem_13976]
  refine aux_sym_6440.aux_le_lem_795 h.fin (aux_eq_zero_lem_1633 N z) ?_ ?_ fun a => aux_le_lem_5519 N z d (h.dg a)
  · rw [aux_sym_6440.aux_eq_lem_5399 _ (aux_sym_8690.aux_eq_lem_7730 d), aux_eq_zero_lem_1633]
  · simp only [aux_sym_8690.aux_eq_lem_13164, sum_eq_lem_17, aux_sym_3844.AuxStruct334.aux_sym_4638, aux_sym_6440.aux_eq_lem_4859]

theorem continuous_sum_mem_lem : Continuous fun ξ : AuxNs4528 Λ M => ∑ v ∈ N, aux_sym_281 v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (aux_sym_2804 (z v))
    fun ξ η => sub_le_iff_le_add'.1 (dist_le_lem_65 ξ η v (z v))).continuous

theorem le_of_tendsto_nhds_lem_15 {x : ℕ → AuxNs4528 Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).AuxNs1207) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ AuxNs6552 N z (x n)) :
    ξ.AuxNs1207 ∧ c ≤ AuxNs6552 N z ξ := by
  have lim := (((continuous_sum_mem_lem N z).tendsto ξ).comp hx).sub hc
  have aux_sym_4155 : ∀ n, (x n).aux_sym_235.toReal ≤ ∑ v ∈ N, aux_sym_281 v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, aux_sym_281 v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (aux_sym_4155 n)
  have bound : ξ.aux_sym_235 ≤ ENNReal.ofReal (∑ v ∈ N, aux_sym_281 v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.filter_le_of_tendsto_nhds_lem_2 x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (aux_sym_4155 n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def auxDef_3279 (Λ : AuxNs1460 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : AuxStruct209 M) : ℝ :=
  ∑ v ∈ N, aux_sym_281 v (z v) (c.auxDef_782 Λ f) - c.aux_sym_92 / Λ.Q f

theorem aux_le_lem_842 (f : ℕ) (c : AuxStruct209 M) : auxDef_3279 Λ N z f c ≤ AuxNs6552 N z (c.auxDef_782 Λ f) :=
  sub_le_sub_left (c.aux_le_lem_6552 f).2 _

theorem tendsto_nhds_le_lem_3 (h : ξ.AuxNs1207) : ∃ (f : ℕ → ℕ) (c : ℕ → AuxStruct209 M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).auxDef_782 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (AuxNs6552 N z ξ)) ∧
      ∀ n, low n ≤ auxDef_3279 Λ N z (f n) (c n) := by
  choose f _ c aux_sym_3679 aux_sym_4448 using fun n : ℕ => ξ.dist_le_lem_9 h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).auxDef_782 Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ aux_sym_3679 n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (aux_sym_4448 n) _⟩
  simpa only [add_zero, Function.comp_apply, AuxNs6552] using (((continuous_sum_mem_lem N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.aux_sym_92)

theorem aux_le_lem_7187 (h : ξ.AuxNs1207) (h' : η.AuxNs1207) : AuxNs1207 (ξ ⊞₂ η) ∧ AuxNs6552 N z ξ + AuxNs6552 N z η ≤ AuxNs6552 N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, aux_sym_8976, le⟩ := tendsto_nhds_le_lem_3 N z h
  obtain ⟨f', c', aux_sym_10273, lim', h_step_7295, le'⟩ := tendsto_nhds_le_lem_3 N z h'
  have box := fun n => (aux_lem_20594 (Λ := Λ) (c n) (f n)).box N z (aux_lem_20594 (c' n) (f' n))
  exact le_of_tendsto_nhds_lem_15 N z ((continuous_lem_69.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.aux_sym_4288) (aux_sym_8976.add h_step_7295) fun n =>
      (add_le_add ((le n).trans (aux_le_lem_842 N z _ _)) ((le' n).trans (aux_le_lem_842 N z _ _))).trans (box n).2

theorem aux_le_lem_5020 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (h : ξ.AuxNs1207) :
    (ξ.aux_sym_10573 d).AuxNs1207 ∧ AuxNs6552 N z ξ ≤ AuxNs6552 N (fun v => d.aux_sym_4638 (z v)) (ξ.aux_sym_10573 d) := by
  obtain ⟨f, c, low, lim, aux_sym_8976, le⟩ := tendsto_nhds_le_lem_3 N z h
  have aux_sym_8744 := fun n => (aux_lem_20594 (Λ := Λ) (c n) (f n)).aux_sym_10573 N z d
  exact le_of_tendsto_nhds_lem_15 N _ (((aux_sym_6440.aux_lem_22837 _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (aux_sym_8744 n).1.aux_sym_4288) aux_sym_8976 fun n => ((le n).trans (aux_le_lem_842 N z _ _)).trans (aux_sym_8744 n).2

end AuxNs3080
end aux_sym_10033
end aux_sym_4249
