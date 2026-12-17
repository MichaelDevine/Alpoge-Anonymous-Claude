module
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasureIntegralZmod17
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Measure.MeasureZmodPrime152
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasureIntegrableIntegral110
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureLogFinsetEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

theorem measurable_lem_43 : MeasurableSet (aux_decl_165 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (aux_lem_31020 (p := p)).1.1

theorem of_measurable_nnreal_lem_3 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator measurable_lem_43, ⟨B, ?_⟩⟩, fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (aux_decl_165 p) f μ).trans (hB μ)

abbrev aux_sym_8429 (a : ℕ → ℝ → ℝ≥0) (p m : ℕ) : ℝ → ℝ≥0 := aux_sym_9833.aux_sym_23 p (a m - a (m + 1))

theorem aux_lem_1938 (ha : AuxNs5949 n a) (m : ℕ) : aux_sym_8188 p (aux_sym_8429 a p m) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact of_measurable_nnreal_lem_3 ((hm m).sub (hm (m + 1))) ⟨B, fun μ => tsub_le_self.trans (hB m μ)⟩

theorem aux_lem_1847 (ha : AuxNs5949 n a) (m : ℕ) : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p (a m)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact of_measurable_nnreal_lem_3 (hm m) ⟨B, hB m⟩

theorem finset_eq_lem_57 : zmodPrimeNnrealDef_6 S n a E = aux_sym_4518 (Finset.range n) fun m => S.G (aux_sym_8429 a p m) n (m + 1) E := rfl

theorem aux_lem_5829 : AuxNs5943 {x | Cone (S.aux_sym_1281 n E) x} :=
  ⟨Cone.zero, fun c _ hx => Cone.smul c hx, fun _ hx _ hy => Cone.box hx hy⟩

theorem aux_lem_30353 (ha : AuxNs5949 n a) {m : ℕ} (hm : m < n) : Cone (S.aux_sym_1281 n E) (S.G (aux_sym_8429 a p m) n (m + 1) E) :=
  Cone.gen (Or.inl ⟨_, _, aux_lem_1938 ha m, hm, rfl⟩)

theorem aux_lem_22933 (ha : AuxNs5949 n a) : Cone (S.aux_sym_1281 n E) (zmodPrimeNnrealDef_6 S n a E) := by
  rw [finset_eq_lem_57]
  exact (aux_lem_5829 S).aux_sym_4518 fun m hm => aux_lem_30353 S ha (Finset.mem_range.1 hm)

abbrev aux_decl_872 (S : aux_sym_10109 D) (n : ℕ) (E : aux_sym_1797 → ZMod (p ^ n)) : Set W.M.F := {x | Cone (S.aux_sym_1281 n E) x}

theorem aux_eq_lem_3872 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (m : ℕ) : aux_sym_8429 (a + b) p m = aux_sym_8429 a p m + aux_sym_8429 b p m := by
  funext μ
  simp only [aux_sym_8429, aux_sym_9833.aux_sym_23, Pi.add_apply]
  by_cases h : μ ∈ aux_decl_165 p
  · simp only [Set.indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
    exact (tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)).symm
  · simp [Set.indicator_of_notMem h]

theorem eq_of_nnreal_lem_112 (t : ℝ≥0) (m : ℕ) : aux_sym_8429 (t • a) p m = t • aux_sym_8429 a p m := by
  funext μ
  simp only [aux_sym_8429, aux_sym_9833.aux_sym_23, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h : μ ∈ aux_decl_165 p
  · simp [Set.indicator_of_mem h, mul_tsub]
  · simp [Set.indicator_of_notMem h]

theorem aux_eq_zero_lem_1205 (j : ℕ) (hj : j ≤ n) (hE : AuxNs2909 E) : S.G 0 n j E = 0 := by
  have h := S.aux_eq_lem_8545 (aux_sym_8188.aux_sym_256 (p := p)) 0 hj hE
  simpa using h

theorem finset_sum_eq_lem_167 (X : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X i - X n) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (X m - X (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, (X i - X (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) + n * (X n - X (n + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => (show X i - X (n + 1) = (X i - X n) + (X n - X (n + 1)) by ring),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    push_cast
    ring

theorem finset_sum_mem_lem_59 (X Y : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ Finset.range n, (((min m n : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y n - Y (n + 1))) =
        (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) := by
      rw [finset_sum_eq_lem_167, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_left (Finset.mem_range.1 hm).le]
      ring
    have h2 : ∑ m' ∈ Finset.range n, (((min n m' : ℕ) : ℝ) + 1) * ((X n - X (n + 1)) * (Y m' - Y (m' + 1))) =
        (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) := by
      rw [finset_sum_eq_lem_167, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_right (Finset.mem_range.1 hm).le]
      ring
    have h3 : ∑ i ∈ Finset.range n, (X i - X (n + 1)) * (Y i - Y (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) + (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) +
          (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) + n * ((X n - X (n + 1)) * (Y n - Y (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [show (n : ℝ) * ((X n - X (n + 1)) * (Y n - Y (n + 1))) =
        ∑ _i ∈ Finset.range n, ((X n - X (n + 1)) * (Y n - Y (n + 1))) by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, h3]
    rw [ih, h1, h2, min_self]
    push_cast
    ring

theorem aux_lem_509 {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) (measureEnnrealDef p) := by
  have := aux_sym_5666.integrable_lem (m := measureEnnrealDef p) AuxStruct177.aux_eq_zero_lem_885 (h.mul h')
  simpa using this

theorem aux_lem_23691 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) : Integrable (fun μ => (γ μ : ℝ)) (measureEnnrealDef p) :=
  aux_sym_5666.integrable_lem (m := measureEnnrealDef p) AuxStruct177.aux_eq_zero_lem_885 h

theorem aux_eq_lem_13006 (ha : AuxNs5949 n a) (m : ℕ) (μ : ℝ) :
    (aux_sym_8429 a p m μ : ℝ) = (aux_sym_9833.aux_sym_23 p (a m) μ : ℝ) - aux_sym_9833.aux_sym_23 p (a (m + 1)) μ := by
  simp only [aux_sym_8429, aux_sym_9833.aux_sym_23]
  by_cases h : μ ∈ aux_decl_165 p
  · simp [Set.indicator_of_mem h, NNReal.coe_sub (ha.2.2.1 m μ)]
  · simp [Set.indicator_of_notMem h]

theorem aux_eq_zero_lem_789 (ha : AuxNs5949 n a) (μ : ℝ) : aux_sym_9833.aux_sym_23 p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, aux_sym_9833.aux_sym_23]

theorem aux_lem_15404 {γ : ℝ → ℝ≥0} {j : ℕ} (h_step_23577 : Measurable γ) (h_step_19181 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : AuxNs5949 n (auxDef_5939 j γ) := by
  obtain ⟨B, hB⟩ := h_step_19181
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact h_step_23577
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact hB μ
    · exact bot_le
  · unfold auxDef_5939; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · exact bot_le
    · exact le_rfl
  · unfold auxDef_5939; rw [if_neg (by omega)]

theorem eq_of_nnreal_lem_502 (γ : ℝ → ℝ≥0) (k m : ℕ) :
    aux_sym_8429 (auxDef_5939 (k + 1) γ) p m = if m = k then aux_sym_9833.aux_sym_23 p γ else 0 := by
  funext μ
  simp only [aux_sym_8429, aux_sym_9833.aux_sym_23, auxDef_5939]
  by_cases aux_sym_1068 : m = k
  · subst aux_sym_1068; simp
  · rcases Nat.lt_or_gt_of_ne aux_sym_1068 with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg aux_sym_1068]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg aux_sym_1068]; simp

end aux_sym_9833.Cone
