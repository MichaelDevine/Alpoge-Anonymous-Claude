module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs280SuppSumMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace PlacedTensorLiouville
set_option warn.classDefReducibility false

def CombinatoricsGraphNs16.combinatoricsGraphDef_2 (n : CombinatoricsGraphNs16) (j : ℕ) : matrixDef_658 := Nat.pair (Nat.pair n.1 n.2) j
def CombinatoricsGraphNs16.zmod_eq_of_measurable_lem (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.combinatoricsGraphDef_2 j) : ℕ) * 2 ^ (k - 1 - j)

namespace CombinatoricsGraphNs280
def combinatoricsGraphDef_534 (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem combinatorics_graph_eq_lem_222 (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) :
    CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n = combinatoricsGraphDef_534 k fun j => ω (n.combinatoricsGraphDef_2 j) := by
  rw [CombinatoricsGraphNs16.zmod_eq_of_measurable_lem, combinatoricsGraphDef_534, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem combinatorics_graph_lt_lem_484 (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n < 2 ^ k := by
  rw [combinatorics_graph_eq_lem_222]; exact Fin.is_lt _
end CombinatoricsGraphNs280

theorem CombinatoricsGraphNs16.combinatorics_graph_lt_lem_428 (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) :
    ConvexMeasureTypeclass.size n * CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n / 2 ^ k < ConvexMeasureTypeclass.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (CombinatoricsGraphNs280.combinatorics_graph_lt_lem_484 k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def CombinatoricsGraphNs16.approx (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun n => ⟨_, CombinatoricsGraphNs16.combinatorics_graph_lt_lem_428 k ω n⟩
def CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 (k : ℕ) (I : Finset CombinatoricsGraphNs16) : Finset matrixDef_658 := I.biUnion fun n => (Finset.range k).image n.combinatoricsGraphDef_2
def ConvexMeasureNs406.pull (k : ℕ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 matrixDef_658 :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (CombinatoricsGraphNs16.approx k) (x t)

namespace CombinatoricsGraphNs280
open ComplexAnalyticNs196
variable {I I' : Finset CombinatoricsGraphNs16} {J : Finset matrixDef_658} {k k' : ℕ}

theorem combinatorics_graph_eq_lem_4620 {n n' : CombinatoricsGraphNs16} {j j' : ℕ} (h : n.combinatoricsGraphDef_2 j = n'.combinatoricsGraphDef_2 j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem combinatorics_graph_iff_lem_186 {b : matrixDef_658} : b ∈ CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ↔ ∃ n ∈ I, ∃ j < k, n.combinatoricsGraphDef_2 j = b := by
  simp [CombinatoricsGraphNs16.core_arithmetic_prop_lem_58]

theorem combinatorics_graph_subset_lem_16 (hk : k ≤ k') (hI : I ⊆ I') : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := combinatorics_graph_iff_lem_186.1 hb
  combinatorics_graph_iff_lem_186.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem combinatorics_graph_le_lem_500 (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) : coreArithmeticDef_826 J ≤ Setoid.comap (CombinatoricsGraphNs16.approx k) (coreArithmeticDef_826 I) := by
  intro ω ω' e
  refine CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => Fin.ext ?_
  have : CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n = CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e _ (matrix_eq_zero_lem_168 (combinatorics_graph_iff_lem_186.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [CombinatoricsGraphNs16.approx, this]

def convexMeasureDef_588 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] (J : Finset N) (p : ConvexMeasureStruct2 N → Prop) : ℝ :=
  card_abs_prod_le_lem fun a : (n : J) → Fin (ConvexMeasureTypeclass.size (n : N)) => p (extend_2 J a)

theorem combinatorics_graph_eq_of_prod_lem_8 (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) (p : CombinatoricsGraphNs16 → ℕ → Prop) :
    convexMeasureDef_588 J (fun ω => ∀ n ∈ I, p n (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n)) = ∏ n ∈ I, card_abs_prod_le_lem fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : CombinatoricsGraphNs16).combinatoricsGraphDef_2 j ∈ J := fun n j => matrix_eq_zero_lem_168 (combinatorics_graph_iff_lem_186.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := combinatorics_graph_eq_lem_4620 (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (card_sum_eq_lem_38 (combinatoricsGraphDef_534 k) fun d => p n d).symm]
  rw [← prod_eq_lem_18, ← combinatorics_graph_eq_of_surj_lem f surj]
  refine convex_measure_eq_zero_lem_322 fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [combinatorics_graph_eq_lem_222]
  have : (fun j : Fin k => extend_2 J a ((n : CombinatoricsGraphNs16).combinatoricsGraphDef_2 j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem combinatorics_graph_eq_lem_5916 {q m c : ℕ} (hm : 0 < m) (hc : c < q) : card_abs_prod_le_lem (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [supp_sum_mem_lem, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem tendsto_eq_lem_558 {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => card_abs_prod_le_lem fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => combinatorics_graph_eq_lem_5916 (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem tendsto_card_eq_lem_6 (I : Finset CombinatoricsGraphNs16) (h_step_hyp_41136 : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    Tendsto (fun k => convexMeasureDef_588 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) fun ω => coreArithmeticDef_826 I (CombinatoricsGraphNs16.approx k ω) h_step_hyp_41136) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))) := by
  have : ∀ k, (convexMeasureDef_588 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) fun ω => coreArithmeticDef_826 I (CombinatoricsGraphNs16.approx k ω) h_step_hyp_41136) =
      ∏ n ∈ I, card_abs_prod_le_lem fun d : Fin (2 ^ k) => ConvexMeasureTypeclass.size n * d / 2 ^ k = h_step_hyp_41136 n := fun k => by
    rw [← combinatorics_graph_eq_of_prod_lem_8 subset_rfl fun n d => ConvexMeasureTypeclass.size n * d / 2 ^ k = h_step_hyp_41136 n]
    exact convex_measure_eq_zero_lem_322 fun a => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendsto_eq_lem_558 (h_step_hyp_41136 n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem combinatorics_graph_eq_lem_3306 (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) :
    CombinatoricsGraphNs16.zmod_eq_of_measurable_lem (k + 1) ω n = 2 * CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n + ω (n.combinatoricsGraphDef_2 k) := by
  rw [CombinatoricsGraphNs16.zmod_eq_of_measurable_lem, Finset.sum_range_succ, CombinatoricsGraphNs16.zmod_eq_of_measurable_lem, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem combinatorics_graph_le_lem_3178 (k i : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n * 2 ^ i ≤ CombinatoricsGraphNs16.zmod_eq_of_measurable_lem (k + i) ω n ∧
    CombinatoricsGraphNs16.zmod_eq_of_measurable_lem (k + i) ω n < (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.combinatoricsGraphDef_2 (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, combinatorics_graph_eq_lem_3306, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem combinatorics_graph_ne_of_mono_lem {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem combinatorics_graph_ne_lem_70 (hk : k ≤ k') {n : CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k {n} ⊆ J) :
    convexMeasureDef_588 J (fun ω => CombinatoricsGraphNs16.approx k ω n ≠ CombinatoricsGraphNs16.approx k' ω n) ≤ ConvexMeasureTypeclass.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => ConvexMeasureTypeclass.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = ConvexMeasureTypeclass.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc convexMeasureDef_588 J (fun ω => CombinatoricsGraphNs16.approx k ω n ≠ CombinatoricsGraphNs16.approx (k + i) ω n)
      ≤ convexMeasureDef_588 J fun ω => ∀ n' ∈ ({n} : Finset CombinatoricsGraphNs16), f (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n') ≠ f (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n' + 1) := by
        refine convex_measure_iff_lem_124 fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := combinatorics_graph_le_lem_3178 k i (extend_2 J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = card_abs_prod_le_lem fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [combinatorics_graph_eq_of_prod_lem_8 matrix_eq_zero_lem_168 fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ ConvexMeasureTypeclass.size n / 2 ^ k := by
        have := combinatorics_graph_ne_of_mono_lem mono (2 ^ k)
        rw [show f (2 ^ k) = ConvexMeasureTypeclass.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [supp_sum_mem_lem, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem sum_le_lem_390 (hk : k ≤ k') (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) :
    convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (CombinatoricsGraphNs16.approx k ω) (CombinatoricsGraphNs16.approx k' ω)) ≤ (∑ n ∈ I, ConvexMeasureTypeclass.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (convex_measure_iff_lem_124 fun a h => ?_) ((sum_exists_lem_184 I fun n a =>
    CombinatoricsGraphNs16.approx k (extend_2 J a) n ≠ CombinatoricsGraphNs16.approx k' (extend_2 J a) n).trans (Finset.sum_le_sum fun n hn =>
      combinatorics_graph_ne_lem_70 hk ((combinatorics_graph_subset_lem_16 le_rfl (Finset.singleton_subset_iff.2 hn)).trans matrix_eq_zero_lem_168)))
  simpa [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488] using h

end CombinatoricsGraphNs280
end PlacedTensorLiouville
