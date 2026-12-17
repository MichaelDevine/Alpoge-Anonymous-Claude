module
public import Proofs.Measure.MeasureZmodNnreal34
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasurableMeasureIntegralEq46
public import Proofs.Measure.MeasurableMeasureIntegralEq42

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

theorem AuxNs26.le_of_sum_lem_38 (ω : AuxNs26) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.AuxNs6603 (B / K) fun P => f P ≤ K := by
  unfold AuxNs26.AuxNs6603
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun P => ω.w P * f P / K) fun P _ => ?_).trans ?_
  · by_cases h : f P ≤ K
    · simp only [h, not_true_eq_false, if_false]
      exact div_nonneg (mul_nonneg (ω.nonneg P) (hf P)) hK.le
    · simp only [h, not_false_eq_true, if_true]
      rw [le_div_iff₀ hK]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (ω.nonneg P)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hB hK.le

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem of_zmod_lem_169 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun o α => X α o) (α : σ) : AuxNs2909 (X α) := by
  exact (aux_iff_lem_1763.mp hX).1 α

theorem zmod_le_lem_6 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → aux_sym_1797 → ZMod m, AuxNs2909 (fun o α => E α o) ∧
      ∀ α, aux_sym_297 (fun o => E α o ≠ aux_sym_4713 m (aux_sym_1850 (X α)) o) ≤ (m : ℝ) / q α := by
  have aux_sym_5944 : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : aux_sym_1797 => ()) := by
    refine ⟨hX.1, aux_sym_5944, fun c z => ?_⟩
    cases z
    simp [aux_sym_297]
  obtain ⟨E, Q, h_step_4984, -, hpr⟩ := zmod_le_lem_13 hX aux_sym_5944 hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_step_43223 : AuxNs234 (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃
          ((α : σ) → Fin (q α / m)) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_step_4984.comp h_step_43223
  · refine le_trans ?_ (hpr α)
    unfold aux_sym_297
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [aux_sym_4713, aux_sym_1850] at heq ⊢
    rw [heq]
    push_cast
    simp

theorem Cone.log_le_of_prime_nnreal_lem (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.aux_sym_6029 p n A B ≤ n * Real.log p := by
  unfold Cone.aux_sym_6029
  have aux_sym_5417 : (measureEnnrealDef p).real Set.univ = Real.log p := by
    have h := aux_sym_4249.aux_sym_1256.AuxNs6342.measure_log_eq_lem (p := p)
    have h1 : (measureEnnrealDef p) Set.univ = ((measureEnnrealDef p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    have aux_sym_2101 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    rw [Measure.real, h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp [aux_sym_2101]
  have hfin : IsFiniteMeasure (measureEnnrealDef p) := by
    constructor
    have h := aux_sym_4249.aux_sym_1256.AuxNs6342.measure_log_eq_lem (p := p)
    have h1 : (measureEnnrealDef p) Set.univ = ((measureEnnrealDef p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    rw [h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have h_step_12338 : ∀ i, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (A i)) (aux_sym_9833.aux_sym_23 p (B i)) ≤ Real.log p := fun i => by
    unfold aux_decl_804
    have hle : ∀ μ, ((aux_sym_9833.aux_sym_23 p (A i) μ : ℝ) - aux_sym_9833.aux_sym_23 p (B i) μ) ^ 2 ≤ 1 := fun μ => by
      have ha : (aux_sym_9833.aux_sym_23 p (A i) μ : ℝ) ≤ 1 := by
        unfold aux_sym_9833.aux_sym_23; by_cases hm : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hA i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have hb : (aux_sym_9833.aux_sym_23 p (B i) μ : ℝ) ≤ 1 := by
        unfold aux_sym_9833.aux_sym_23; by_cases hm : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hB i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have ha0 : (0 : ℝ) ≤ aux_sym_9833.aux_sym_23 p (A i) μ := NNReal.coe_nonneg _
      have aux_sym_989 : (0 : ℝ) ≤ aux_sym_9833.aux_sym_23 p (B i) μ := NNReal.coe_nonneg _
      nlinarith
    by_cases hint : Integrable (fun μ => ((aux_sym_9833.aux_sym_23 p (A i) μ : ℝ) - aux_sym_9833.aux_sym_23 p (B i) μ) ^ 2) (measureEnnrealDef p)
    · calc ∫ μ, ((aux_sym_9833.aux_sym_23 p (A i) μ : ℝ) - aux_sym_9833.aux_sym_23 p (B i) μ) ^ 2 ∂measureEnnrealDef p ≤ ∫ _μ, (1 : ℝ) ∂measureEnnrealDef p :=
            integral_mono hint (integrable_const 1) hle
        _ = Real.log p := by rw [integral_const, smul_eq_mul, mul_one, aux_sym_5417]
    · rw [integral_undef hint]
      exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc ∑ i ∈ Finset.range n, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (A i)) (aux_sym_9833.aux_sym_23 p (B i)) ≤ ∑ _i ∈ Finset.range n, Real.log p :=
        Finset.sum_le_sum fun i _ => h_step_12338 i
    _ = n * Real.log p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem AuxNs1686.dist_sum_eq_of_zmod_lem (w : AuxNs1686) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α))
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    dist (w.aux_decl_413 P n A E) (w.aux_decl_413 P n B E) ^ 2 = ∑ α, Cone.aux_sym_6029 (P : ℕ) n (A α) (B α) := by
  have h_step_14909 : ∀ C : σ → ℕ → ℝ → ℝ≥0, w.aux_decl_413 P n C E =
      (w.core P).aux_decl_62 (Cone.aux_decl_413 (w.sys P hP) n C fun o α => E α o) := fun C => by
    unfold AuxNs1686.aux_decl_413 Cone.aux_decl_413
    simp only [AuxNs1686.aux_decl_194, dif_pos hP]
    exact (aux_sym_4249.aux_sym_1256.AuxNs6342.eq_of_finset_lem_145 _ _ _ _).symm
  rw [h_step_14909 A, h_step_14909 B, (w.core P).aux_lem_6748.dist_eq]
  exact Cone.dist_sum_eq_lem_10 (w.sys P hP) hA hB hE

end aux_sym_9833
