module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs280SuppSumMemPart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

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
  rw [CombinatoricsGraphNs16.zmod_eq_of_measurable_lem, Finset.sum_range fun j => (ω (n.combinatoricsGraphDef_2 j) : ℕ) * 2 ^ (k - 1 - j), combinatoricsGraphDef_534,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ = (ω (n.combinatoricsGraphDef_2 (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  rw [Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

theorem combinatorics_graph_lt_lem_484 (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n < 2 ^ k :=
  combinatorics_graph_eq_lem_222 k ω n ▸ Fin.isLt _
end CombinatoricsGraphNs280

theorem CombinatoricsGraphNs16.combinatorics_graph_lt_lem_428 (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) :
    ConvexMeasureTypeclass.size n * CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n / 2 ^ k < ConvexMeasureTypeclass.size n := by
  have h2 := ConvexMeasureTypeclass.two_le n
  have hd := CombinatoricsGraphNs280.combinatorics_graph_lt_lem_484 k ω n
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by nlinarith)

def CombinatoricsGraphNs16.approx (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun n => ⟨_, CombinatoricsGraphNs16.combinatorics_graph_lt_lem_428 k ω n⟩
def CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 (k : ℕ) (I : Finset CombinatoricsGraphNs16) : Finset matrixDef_658 := I.biUnion fun n =>
    (Finset.range k).image n.combinatoricsGraphDef_2
def ConvexMeasureNs406.pull (k : ℕ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 matrixDef_658 :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (CombinatoricsGraphNs16.approx k) (x t)

namespace CombinatoricsGraphNs280
open ComplexAnalyticNs196
variable {I I' : Finset CombinatoricsGraphNs16} {J : Finset matrixDef_658} {k k' : ℕ}

theorem combinatorics_graph_eq_lem_4620 {n n' : CombinatoricsGraphNs16} {j j' : ℕ} (h : n.combinatoricsGraphDef_2 j = n'.combinatoricsGraphDef_2 j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem combinatorics_graph_iff_lem_186 {b : matrixDef_658} : b ∈ CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ↔ ∃ n ∈ I, ∃ j < k, n.combinatoricsGraphDef_2 j = b := by
  simp only [CombinatoricsGraphNs16.core_arithmetic_prop_lem_58, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem combinatorics_graph_subset_lem_16 (hk : k ≤ k') (hI : I ⊆ I') : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k' I' := by
  intro b hb
  obtain ⟨n, hn, j, hj, rfl⟩ := combinatorics_graph_iff_lem_186.1 hb
  exact combinatorics_graph_iff_lem_186.2 ⟨n, hI hn, j, hj.trans_le hk, rfl⟩

theorem combinatorics_graph_le_lem_500 (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) : coreArithmeticDef_826 J ≤
    Setoid.comap (CombinatoricsGraphNs16.approx k) (coreArithmeticDef_826 I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488]
  intro n hn
  have hd : CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n = CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω' n :=
    Finset.sum_congr rfl fun j hj => by
      rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 h _ (matrix_eq_zero_lem_168 (combinatorics_graph_iff_lem_186.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  exact Fin.ext (by simp only [CombinatoricsGraphNs16.approx, hd])

def convexMeasureDef_588 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] (J : Finset N) (p : ConvexMeasureStruct2 N → Prop) : ℝ :=
  card_abs_prod_le_lem fun a : (n : J) → Fin (ConvexMeasureTypeclass.size (n : N)) => p (extend_2 J a)

private def core_arithmetic_eq_lem_9788 (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.combinatoricsGraphDef_2 j, matrix_eq_zero_lem_168 (combinatorics_graph_iff_lem_186.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem inj_surj_eq_lem (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) : Function.Surjective (core_arithmetic_eq_lem_9788 matrix_eq_zero_lem_168) := by
  intro c
  have hinj : Function.Injective fun p : I × Fin k =>
      (⟨p.1.1.combinatoricsGraphDef_2 p.2, matrix_eq_zero_lem_168 (combinatorics_graph_iff_lem_186.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := combinatorics_graph_eq_lem_4620 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p => c p.1 p.2
  exact ⟨a, funext fun i => funext fun j => congrFun ha (i, j)⟩

private theorem combinatorics_graph_eq_lem_4722 (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) (a : J → Fin 2) (i : I) :
    CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k (extend_2 J a) i = combinatoricsGraphDef_534 k (core_arithmetic_eq_lem_9788 matrix_eq_zero_lem_168 a i) := by
  rw [combinatorics_graph_eq_lem_222]
  congr 2
  funext j
  have hb : (i : CombinatoricsGraphNs16).combinatoricsGraphDef_2 j ∈ J := matrix_eq_zero_lem_168 (combinatorics_graph_iff_lem_186.2 ⟨i.1, i.2, j, j.2, rfl⟩)
  simp [extend_2, core_arithmetic_eq_lem_9788, hb]

private theorem combinatorics_graph_eq_lem_2770 (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m => g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem combinatorics_graph_eq_of_prod_lem_8 (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) (p : CombinatoricsGraphNs16 → ℕ → Prop) :
    convexMeasureDef_588 J (fun ω => ∀ n ∈ I, p n (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n)) = ∏ n ∈ I, card_abs_prod_le_lem fun d : Fin (2 ^ k) =>
        p n d := by
  show card_abs_prod_le_lem (fun a : J → Fin 2 => ∀ n ∈ I, p n (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k (extend_2 J a) n)) = _
  have key : ∀ a : J → Fin 2, (∀ n ∈ I, p n (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k (extend_2 J a) n)) ↔
      ∀ i : I, p i (combinatoricsGraphDef_534 k (core_arithmetic_eq_lem_9788 matrix_eq_zero_lem_168 a i)) := fun a =>
    ⟨fun h i => combinatorics_graph_eq_lem_4722 matrix_eq_zero_lem_168 a i ▸ h i i.2, fun h n hn =>
        combinatorics_graph_eq_lem_4722 matrix_eq_zero_lem_168 a ⟨n, hn⟩ ▸ h ⟨n, hn⟩⟩
  rw [convex_measure_eq_zero_lem_322 key]
  refine (combinatorics_graph_eq_of_surj_lem (core_arithmetic_eq_lem_9788 matrix_eq_zero_lem_168) (inj_surj_eq_lem matrix_eq_zero_lem_168) fun c => ∀ i : I,
      p i (combinatoricsGraphDef_534 k (c i))).trans ?_
  refine (card_sum_eq_lem_38 (Equiv.piCongrRight fun _ : I => combinatoricsGraphDef_534 k) fun d => ∀ i : I,
      p i (d i)).trans ?_
  exact (prod_eq_lem_18 fun (i : I) (d : Fin (2 ^ k)) => p i d).trans
    (Finset.prod_coe_sort I fun n => card_abs_prod_le_lem fun d : Fin (2 ^ k) => p n d)

private theorem combinatorics_graph_iff_lem_10 {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    rw [mul_comm d]
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    rw [mul_comm d]
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  generalize q * d / m = x
  omega

theorem combinatorics_graph_eq_lem_5916 {q m c : ℕ} (hm : 0 < m) (hc : c < q) : card_abs_prod_le_lem (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hAB : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ :=
      Nat.ceil_mono (by gcongr; exact_mod_cast c.le_succ)
  have hcard : #(univ.filter fun d : Fin m => q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [combinatorics_graph_eq_lem_2770 m fun d => q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, combinatorics_graph_iff_lem_10 hm hq]
    omega
  rw [supp_sum_mem_lem, hcard, Fintype.card_fin, Nat.cast_sub hAB, sub_div]

theorem tendsto_eq_lem_558 {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => card_abs_prod_le_lem fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  have e : ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q := by
    push_cast
    ring
  rw [e] at key
  refine key.congr fun k => ?_
  simp [combinatorics_graph_eq_lem_5916 (by positivity : 0 < 2 ^ k) hc]

theorem tendsto_card_eq_lem_6 (I : Finset CombinatoricsGraphNs16) (h_step_hyp_41136 : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    Tendsto (fun k => convexMeasureDef_588 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) fun ω => coreArithmeticDef_826 I (CombinatoricsGraphNs16.approx k ω) h_step_hyp_41136) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))) := by
  have h : ∀ k, convexMeasureDef_588 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (fun ω => coreArithmeticDef_826 I (CombinatoricsGraphNs16.approx k ω) h_step_hyp_41136) =
      ∏ n ∈ I, card_abs_prod_le_lem fun d : Fin (2 ^ k) => ConvexMeasureTypeclass.size n * (d : ℕ) / 2 ^ k = h_step_hyp_41136 n := fun k =>
    (convex_measure_eq_zero_lem_322 fun a => by simp only [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Fin.ext_iff, CombinatoricsGraphNs16.approx]).trans
      (combinatorics_graph_eq_of_prod_lem_8 subset_rfl fun n d => ConvexMeasureTypeclass.size n * d / 2 ^ k = h_step_hyp_41136 n)
  have hc : (1 / Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) : ℝ) =
      ∏ n ∈ I, 1 / (ConvexMeasureTypeclass.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_coe_sort I fun n => (ConvexMeasureTypeclass.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ => tendsto_eq_lem_558 (h_step_hyp_41136 n).isLt).congr fun k => (h k).symm

theorem combinatorics_graph_eq_lem_3306 (k : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) :
    CombinatoricsGraphNs16.zmod_eq_of_measurable_lem (k + 1) ω n = 2 * CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n + ω (n.combinatoricsGraphDef_2 k) := by
  simp only [CombinatoricsGraphNs16.zmod_eq_of_measurable_lem, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
  ring

theorem combinatorics_graph_le_lem_3178 (k i : ℕ) (ω : ConvexMeasureStruct2 matrixDef_658) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n * 2 ^ i ≤
    CombinatoricsGraphNs16.zmod_eq_of_measurable_lem (k + i) ω n ∧
    CombinatoricsGraphNs16.zmod_eq_of_measurable_lem (k + i) ω n < (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, combinatorics_graph_eq_lem_3306, pow_succ]
    have hb : (ω (n.combinatoricsGraphDef_2 (k + i)) : ℕ) < 2 := (ω _).isLt
    constructor <;> nlinarith [ih.1, ih.2]

theorem combinatorics_graph_ne_of_mono_lem {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm := hf (Nat.le_add_right m 1)
    split_ifs with h
    · have := lt_of_le_of_ne hm h
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exact ih.trans hm

theorem combinatorics_graph_ne_lem_70 (hk : k ≤ k') {n : CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k {n} ⊆ J) :
    convexMeasureDef_588 J (fun ω => CombinatoricsGraphNs16.approx k ω n ≠ CombinatoricsGraphNs16.approx k' ω n) ≤ ConvexMeasureTypeclass.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : Monotone fun d => ConvexMeasureTypeclass.size n * d / 2 ^ k :=
    fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have key : ∀ ω : ConvexMeasureStruct2 matrixDef_658, CombinatoricsGraphNs16.approx k ω n ≠ CombinatoricsGraphNs16.approx (k + i) ω n →
      ConvexMeasureTypeclass.size n * CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n / 2 ^ k ≠
          ConvexMeasureTypeclass.size n * (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω n + 1) / 2 ^ k := by
    intro ω coeff_ne_zero_of_val_lem heq
    obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_3178 k i ω n
    refine coeff_ne_zero_of_val_lem (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [CombinatoricsGraphNs16.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      have := Nat.mul_le_mul_left (ConvexMeasureTypeclass.size n) h2.le
      linarith
  calc convexMeasureDef_588 J (fun ω => CombinatoricsGraphNs16.approx k ω n ≠ CombinatoricsGraphNs16.approx (k + i) ω n)
      ≤ convexMeasureDef_588 J (fun ω => ∀ m ∈ ({n} : Finset CombinatoricsGraphNs16), ConvexMeasureTypeclass.size n * CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω m / 2 ^ k ≠
          ConvexMeasureTypeclass.size n * (CombinatoricsGraphNs16.zmod_eq_of_measurable_lem k ω m + 1) / 2 ^ k) :=
        convex_measure_iff_lem_124 fun a h => by simpa only [Finset.mem_singleton, forall_eq] using key _ h
    _ = card_abs_prod_le_lem fun d : Fin (2 ^ k) => ConvexMeasureTypeclass.size n * (d : ℕ) / 2 ^ k ≠
        ConvexMeasureTypeclass.size n * (d + 1) / 2 ^ k :=
        (combinatorics_graph_eq_of_prod_lem_8 matrix_eq_zero_lem_168 fun _ d => ConvexMeasureTypeclass.size n * d / 2 ^ k ≠
            ConvexMeasureTypeclass.size n * (d + 1) / 2 ^ k).trans
          (Finset.prod_singleton _ _)
    _ ≤ ConvexMeasureTypeclass.size n / 2 ^ k := by
        rw [supp_sum_mem_lem, combinatorics_graph_eq_lem_2770 (2 ^ k) fun d => ConvexMeasureTypeclass.size n * d / 2 ^ k ≠
            ConvexMeasureTypeclass.size n * (d + 1) / 2 ^ k,
          Fintype.card_fin]
        have h := combinatorics_graph_ne_of_mono_lem hf (2 ^ k)
        rw [Nat.mul_div_cancel _ (by positivity)] at h
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem sum_le_lem_390 (hk : k ≤ k') (matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ J) :
    convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (CombinatoricsGraphNs16.approx k ω) (CombinatoricsGraphNs16.approx k' ω)) ≤
        (∑ n ∈ I, ConvexMeasureTypeclass.size n : ℝ) / 2 ^ k := by
  calc convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (CombinatoricsGraphNs16.approx k ω) (CombinatoricsGraphNs16.approx k' ω))
      ≤ ∑ n ∈ I, convexMeasureDef_588 J fun ω => CombinatoricsGraphNs16.approx k ω n ≠ CombinatoricsGraphNs16.approx k' ω n := by
        refine (convex_measure_iff_lem_124 fun a h => ?_).trans
          (sum_exists_lem_184 I fun n a => CombinatoricsGraphNs16.approx k (extend_2 J a) n ≠ CombinatoricsGraphNs16.approx k' (extend_2 J a) n)
        simpa [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488] using h
    _ ≤ ∑ n ∈ I, (ConvexMeasureTypeclass.size n : ℝ) / 2 ^ k := Finset.sum_le_sum fun n hn =>
        combinatorics_graph_ne_lem_70 hk ((combinatorics_graph_subset_lem_16 le_rfl (Finset.singleton_subset_iff.2 hn)).trans matrix_eq_zero_lem_168)
    _ = _ := by simp [Finset.sum_div]

end CombinatoricsGraphNs280
end PlacedTensorLiouville
