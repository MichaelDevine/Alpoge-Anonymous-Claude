module
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegrable143
public import Proofs.Measure.MeasurableMeasureIntegrable85

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

def nnrealListSumDef {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) : aux_decl_584 r :=
  (l.map fun k => aux_sym_10075 (c k) (U k)).sum

private theorem nnreal_lem : aux_sym_9833.AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) := by
  refine ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem of_nnreal_lem_150 {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    aux_sym_9833.AuxNs5949 n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_step_21690, h_step_48051⟩ := ha
  obtain ⟨aux_sym_4348, ⟨B, hB⟩, h_step_53368, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (aux_sym_4348 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_step_21690 m μ) (h_step_53368 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_step_48051 m hm, hbz m hm, add_zero]

private theorem eq_of_nnreal_lem_127 (f g : ℝ → ℝ≥0) : aux_sym_9833.aux_sym_23 p (f + g) = aux_sym_9833.aux_sym_23 p f + aux_sym_9833.aux_sym_23 p g :=
  Set.indicator_add' _ _ _

private theorem eq_of_nnreal_lem_271 {γ γ' δ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') (hδ : aux_sym_5666 p δ) :
    integralPrimeNnrealDef p (γ + γ') δ = integralPrimeNnrealDef p γ δ + integralPrimeNnrealDef p γ' δ := by
  unfold integralPrimeNnrealDef
  rw [← integral_add (aux_sym_9833.Cone.aux_lem_509 h hδ) (aux_sym_9833.Cone.aux_lem_509 h' hδ)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem eq_of_nnreal_lem_385 {γ γ' δ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') (hδ : aux_sym_5666 p δ) :
    integralPrimeNnrealDef p δ (γ + γ') = integralPrimeNnrealDef p δ γ + integralPrimeNnrealDef p δ γ' := by
  unfold integralPrimeNnrealDef
  rw [← integral_add (aux_sym_9833.Cone.aux_lem_509 hδ h) (aux_sym_9833.Cone.aux_lem_509 hδ h')]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem eq_of_nnreal_lem_518 {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') :
    integralPrimeNnrealDef_3 p (γ + γ') = integralPrimeNnrealDef_3 p γ + integralPrimeNnrealDef_3 p γ' := by
  unfold integralPrimeNnrealDef_3
  rw [← integral_add (aux_sym_9833.Cone.aux_lem_23691 h) (aux_sym_9833.Cone.aux_lem_23691 h')]
  congr 1

private theorem eq_of_nnreal_list_lem_6 {ι : Type} (k : ι) (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    nnrealListSumDef (k :: l) c U = aux_sym_10075 (c k) (U k) + nnrealListSumDef l c U := by
  simp [nnrealListSumDef]

theorem of_measurable_nnreal_lem_25 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 n c) {U : Set ℝ} (hU : MeasurableSet U)
    (hUI : U ⊆ aux_decl_165 p) : auxDef_3059 n (aux_sym_10075 c U) := by
  intro i
  have hg : Measurable (aux_sym_4249.AuxNs4096.aux_sym_9676 U) := measurable_real_toNNReal.indicator hU
  have hgb : ∀ μ, aux_sym_4249.AuxNs4096.aux_sym_9676 U μ ≤ (p : ℝ).toNNReal := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_4249.AuxNs4096.aux_sym_9676, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUI hμ).2.le
    · simp [aux_sym_4249.AuxNs4096.aux_sym_9676, Set.indicator_of_notMem hμ]
  refine ⟨fun m => hg.const_smul (c i m), ⟨c i 0 * (p : ℝ).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show c i m * aux_sym_4249.AuxNs4096.aux_sym_9676 U μ ≤ _
    exact mul_le_mul' (hc.1 i (Nat.zero_le m)) (hgb μ)
  · show c i (m + 1) * aux_sym_4249.AuxNs4096.aux_sym_9676 U μ ≤ c i m * aux_sym_4249.AuxNs4096.aux_sym_9676 U μ
    exact mul_le_mul_of_nonneg_right (hc.1 i (Nat.le_succ m)) (by positivity)
  · show c i m • aux_sym_4249.AuxNs4096.aux_sym_9676 U = 0
    rw [hc.2 i m hm, _root_.zero_smul]

theorem of_measurable_nnreal_lem_13 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p) :
    auxDef_3059 n (nnrealListSumDef l c U) := by
  induction l with
  | nil =>
    intro i
    have e : nnrealListSumDef ([] : List ι) c U = 0 := by simp [nnrealListSumDef]
    rw [e]
    exact nnreal_lem
  | cons k l ih =>
    rw [eq_of_nnreal_list_lem_6]
    intro i
    exact of_nnreal_lem_150 (of_measurable_nnreal_lem_25 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)) i)
      (ih (fun k' hk' => hc k' (by simp [hk'])) (fun k' hk' => hU k' (by simp [hk']))
        (fun k' hk' => hUI k' (by simp [hk'])) i)

private theorem aux_lem_3390 : auxDef_3059 n (0 : aux_decl_584 r) := fun _ => nnreal_lem

private theorem sum_eq_of_measurable_nnreal_lem_7 {ι : Type} (F : aux_decl_584 r → ℝ) (h0 : F 0 = 0)
    (aux_sym_1264 : ∀ b b' : aux_decl_584 r, auxDef_3059 n b → auxDef_3059 n b' → F (b + b') = F b + F b') (l : List ι)
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p) :
    F (nnrealListSumDef l c U) = (l.map fun k => F (aux_sym_10075 (c k) (U k))).sum := by
  induction l with
  | nil => simp [nnrealListSumDef, h0]
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, nnrealDef_51 n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_step_19257 : ∀ k' ∈ l, U k' ⊆ aux_decl_165 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [eq_of_nnreal_list_lem_6, aux_sym_1264 _ _ (of_measurable_nnreal_lem_25 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (of_measurable_nnreal_lem_13 l hc' hU' h_step_19257), ih hc' hU' h_step_19257]
    simp

private theorem aux_eq_lem_3018 {a b b' : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) (hb' : auxDef_3059 n b') :
    primeSumDef p n a (b + b') = primeSumDef p n a b + primeSumDef p n a b' := by
  unfold primeSumDef aux_sym_9833.Cone.aux_decl_156
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, eq_of_nnreal_lem_127]
  exact eq_of_nnreal_lem_385 (aux_sym_9833.Cone.aux_lem_1847 (hb i) j).1 (aux_sym_9833.Cone.aux_lem_1847 (hb' i) j).1
    (aux_sym_9833.Cone.aux_lem_1847 (ha i) j).1

private theorem aux_eq_lem_9176 {a b b' : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) (hb' : auxDef_3059 n b') :
    primeSumDef p n (b + b') a = primeSumDef p n b a + primeSumDef p n b' a := by
  unfold primeSumDef aux_sym_9833.Cone.aux_decl_156
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, eq_of_nnreal_lem_127]
  exact eq_of_nnreal_lem_271 (aux_sym_9833.Cone.aux_lem_1847 (hb i) j).1 (aux_sym_9833.Cone.aux_lem_1847 (hb' i) j).1
    (aux_sym_9833.Cone.aux_lem_1847 (ha i) j).1

private theorem aux_eq_lem_7275 {b b' : aux_decl_584 r} (hb : auxDef_3059 n b) (hb' : auxDef_3059 n b') :
    aux_sym_8858 p n (b + b') = aux_sym_8858 p n b + aux_sym_8858 p n b' := by
  unfold aux_sym_8858 aux_sym_9833.Cone.aux_sym_127
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, eq_of_nnreal_lem_127]
  exact eq_of_nnreal_lem_518 (aux_sym_9833.Cone.aux_lem_1847 (hb i) j).1 (aux_sym_9833.Cone.aux_lem_1847 (hb' i) j).1

private theorem aux_lem_19541 : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p fun μ : ℝ => μ.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator aux_sym_9833.Cone.measurable_lem_43, ⟨(p : ℝ).toNNReal, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (Real.toNNReal_le_toNNReal hμ.2.le)

private theorem aux_eq_lem_13727 {b b' : aux_decl_584 r} (hb : auxDef_3059 n b) (hb' : auxDef_3059 n b') :
    primeFinsetSumDef_8 p n (b + b') = primeFinsetSumDef_8 p n b + primeFinsetSumDef_8 p n b' := by
  have key : ∀ i, ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((b + b') i j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) =
      ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b i j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) +
      ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b' i j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (b + b') i j = b i j + b' i j from rfl, eq_of_nnreal_lem_127]
    exact eq_of_nnreal_lem_271 (aux_sym_9833.Cone.aux_lem_1847 (hb i) j).1 (aux_sym_9833.Cone.aux_lem_1847 (hb' i) j).1 aux_lem_19541
  simp only [primeFinsetSumDef_8, key, mul_add, Finset.sum_add_distrib]

theorem eq_of_measurable_nnreal_lem_6 (aux_sym_5944 : AuxNs2909 Z) {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p)
    (v : AuxNs269) :
    zmodDef_159 S n (nnrealListSumDef l c U) Z v = (l.map fun k => zmodDef_159 S n (aux_sym_10075 (c k) (U k)) Z v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    have h0 := eq_of_nnreal_lem_439 S (aux_lem_3390 (n := n) (r := r)) 0 aux_sym_5944 v
    rw [_root_.smul_zero, aux_sym_10020.nnreal_eq_zero_lem_2] at h0
    have e : nnrealListSumDef ([] : List ι) c U = 0 := by simp [nnrealListSumDef]
    rw [e, h0]
    simp
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, nnrealDef_51 n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_step_19257 : ∀ k' ∈ l, U k' ⊆ aux_decl_165 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [eq_of_nnreal_list_lem_6, aux_eq_lem_12746 S (of_measurable_nnreal_lem_25 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (of_measurable_nnreal_lem_13 l hc' hU' h_step_19257) aux_sym_5944 v, ih hc' hU' h_step_19257]
    simp

theorem eq_zero_of_nnreal_lem_57 {U U' : Set ℝ} (h : Disjoint U U') (c d : Fin (r + 1) → ℕ → ℝ≥0) :
    primeSumDef p n (aux_sym_10075 c U) (aux_sym_10075 d U') = 0 := by
  unfold primeSumDef aux_sym_9833.Cone.aux_decl_156
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : ∀ (e : ℝ≥0) (V : Set ℝ) (μ : ℝ), μ ∉ V → aux_sym_9833.aux_sym_23 p (e • aux_sym_4249.AuxNs4096.aux_sym_9676 V) μ = 0 := by
    intro e V μ hV
    simp [aux_sym_9833.aux_sym_23, Set.indicator_apply, aux_sym_4249.AuxNs4096.aux_sym_9676, hV]
  unfold integralPrimeNnrealDef
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [aux_sym_10075, Pi.zero_apply]
  by_cases hμ : μ ∈ U
  · rw [hz _ _ μ (Set.disjoint_left.1 h hμ)]
    simp
  · rw [hz _ _ μ hμ]
    simp

theorem sum_eq_of_measurable_nnreal_lem_6 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p)
    {a : aux_decl_584 r} (ha : auxDef_3059 n a) :
    primeSumDef p n a (nnrealListSumDef l c U) = (l.map fun k => primeSumDef p n a (aux_sym_10075 (c k) (U k))).sum := by
  exact sum_eq_of_measurable_nnreal_lem_7 (fun b => primeSumDef p n a b)
    (by simp [primeSumDef, aux_sym_9833.Cone.aux_decl_156, integralPrimeNnrealDef, aux_sym_9833.aux_sym_23])
    (fun b b' hb hb' => aux_eq_lem_3018 ha hb hb') l hc hU hUI

theorem sum_eq_of_measurable_nnreal_lem_3 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p)
    {a : aux_decl_584 r} (ha : auxDef_3059 n a) :
    primeSumDef p n (nnrealListSumDef l c U) a = (l.map fun k => primeSumDef p n (aux_sym_10075 (c k) (U k)) a).sum := by
  exact sum_eq_of_measurable_nnreal_lem_7 (fun b => primeSumDef p n b a)
    (by simp [primeSumDef, aux_sym_9833.Cone.aux_decl_156, integralPrimeNnrealDef, aux_sym_9833.aux_sym_23])
    (fun b b' hb hb' => aux_eq_lem_9176 ha hb hb') l hc hU hUI

theorem eq_of_nnreal_list_lem_4 {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    nnrealListSumDef l c U ∘ Fin.rev = nnrealListSumDef l (fun k => c k ∘ Fin.rev) U := by
  induction l with
  | nil =>
    funext i
    simp [nnrealListSumDef]
  | cons k l ih =>
    rw [eq_of_nnreal_list_lem_6, eq_of_nnreal_list_lem_6, ← ih]
    rfl

theorem sum_eq_of_measurable_nnreal_lem_4 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p) :
    aux_sym_8858 p n (nnrealListSumDef l c U) = (l.map fun k => aux_sym_8858 p n (aux_sym_10075 (c k) (U k))).sum := by
  exact sum_eq_of_measurable_nnreal_lem_7 (fun b => aux_sym_8858 p n b) (by simp [aux_sym_8858, aux_sym_9833.Cone.aux_sym_127, integralPrimeNnrealDef_3, aux_sym_9833.aux_sym_23])
    (fun b b' hb hb' => aux_eq_lem_7275 hb hb') l hc hU hUI

theorem sum_eq_of_measurable_nnreal_lem_2 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, nnrealDef_51 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ aux_decl_165 p) :
    primeFinsetSumDef_8 p n (nnrealListSumDef l c U) = (l.map fun k => primeFinsetSumDef_8 p n (aux_sym_10075 (c k) (U k))).sum := by
  exact sum_eq_of_measurable_nnreal_lem_7 (fun b => primeFinsetSumDef_8 p n b) (by simp [primeFinsetSumDef_8, integralPrimeNnrealDef, aux_sym_9833.aux_sym_23])
    (fun b b' hb hb' => aux_eq_lem_13727 hb hb') l hc hU hUI

theorem aux_lem_22496 {a : aux_decl_584 r} (ha : auxDef_13596 p a) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) (U : Set ℝ) :
    auxDef_13596 p (aux_sym_10075 (auxDef_1910 a μ) U) := by
  refine ⟨fun i j ν _ => ?_, fun i j ν _ => ?_⟩
  · have h := ha.1 i j μ hμ
    show a i.succ j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν ≤ a i.castSucc j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν
    gcongr
  · have h := ha.2 i j μ hμ
    show a i.castSucc (j + 1) μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν ≤ a i.succ j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν
    gcongr

theorem aux_lem_5542 {a : aux_decl_584 r} (ha : AuxNs3837 p a) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) (U : Set ℝ) :
    AuxNs3837 p (aux_sym_10075 (auxDef_1910 a μ) U) := by
  intro i j ν _
  have h := ha i j μ hμ
  show a i.succ j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν ≤ a i.castSucc j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν
  gcongr

theorem aux_lem_21612 {a : aux_decl_584 r} {μ : ℝ} (hμ : μ ∈ aux_decl_165 p)
    (h : ∀ (i : Fin r) (l : ℕ), a i.castSucc l μ ≤ a i.succ l μ + μ.toNNReal) (U : Set ℝ) :
    nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 (auxDef_1910 a μ) U) := by
  intro i j ν _
  have hμ' : 0 < μ.toNNReal := Real.toNNReal_pos.2 (by linarith [hμ.1])
  have h1 : a i.castSucc j μ / μ.toNNReal ≤ a i.succ j μ / μ.toNNReal + 1 := by
    rw [div_le_iff₀ hμ', add_mul, div_mul_cancel₀ _ hμ'.ne', one_mul]
    exact h i j
  show a i.castSucc j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν ≤
    a i.succ j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν + aux_sym_4249.AuxNs4096.aux_sym_9676 U ν
  calc a i.castSucc j μ / μ.toNNReal * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν
      ≤ (a i.succ j μ / μ.toNNReal + 1) * aux_sym_4249.AuxNs4096.aux_sym_9676 U ν := by gcongr
    _ = _ := by rw [add_mul, one_mul]

end aux_sym_10207.AuxNs829.AuxNs6437
