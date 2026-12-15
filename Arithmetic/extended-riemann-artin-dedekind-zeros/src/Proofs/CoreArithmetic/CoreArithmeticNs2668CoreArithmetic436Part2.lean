module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTendstoLogLePart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1034Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem core_arithmetic_prop_lem_436 (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    TensorRestricts T (coreArithmeticDef_2098 S q c T) := by
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hS
  obtain ⟨A, hA⟩ := TensorRestricts.sum_eq_lem_600 q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by
    rw [ite_eq_right fun h => hm (h u₀ h_ne_zero_hyp_810).symm, mul_zero]) (by simp), one_mul]
  by_cases h0 : T x = 0
  · simp [h0]
  · exact (ite_eq_left fun u hu => hc x h0 u hu u₀ h_ne_zero_hyp_810).symm

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem core_arithmetic_eq_lem_6934 (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : tensorPower n (coreArithmeticDef_2098 S q c T) z =
    coreArithmeticDef_2098 S q (fun v a i => c v (a i)) (tensorPower n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [tensorPower, coreArithmeticDef_2098, Fintype.prod_ite_zero, funext_iff]
  congr 1
  exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

variable (F : LogPlacedTensorCost P)

theorem log_card_le_lem_310 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (coreArithmeticDef_2098 S q c T) (fun v a => wt v a.1) ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hS
  have coeff_ne_zero_of_val_lem : coreArithmeticDef_2098 S q c T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [coreArithmeticDef_2098] using And.intro (fun u hu => hc x hx u hu u₀ h_ne_zero_hyp_810) hx
  refine CoreArithmeticNs1488.core_arithmetic_le_lem_5426 _ coeff_ne_zero_of_val_lem _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, CoreArithmeticNs840 (z v) (τ v)) → poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (coreArithmeticDef_2098 S q c T) n τ z =
      coreArithmeticDef_2098 S q c' (core_arithmetic_prop_lem_2 T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    have h_eq_hyp_4572 : core_arithmetic_prop_lem_2 T wt n b (fun v i => (z v i).1) = tensorPower n T (fun v i => (z v i).1) :=
      ite_eq_left fun v => (hz v).sum_mem_lem_2 fun l => wt v l.1
    rw [core_arithmetic_eq_lem_1154, ite_eq_left hz, core_arithmetic_eq_lem_6934]
    simp only [coreArithmeticDef_2098, h_eq_hyp_4572, c']
  have hres : TensorRestricts (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (coreArithmeticDef_2098 S q c T) n τ) (coreArithmeticDef_2098 S q c' (core_arithmetic_prop_lem_2 T wt n b)) :=
    core_arithmetic_prop_lem_1096 (fun v a => CoreArithmeticNs840 a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (core_arithmetic_ne_zero_lem_434 h).1
  have h_ne_zero_hyp_1780 : core_arithmetic_prop_lem_2 T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (core_arithmetic_ne_zero_lem_434 hz).1] at hz
    simp [coreArithmeticDef_2098, h] at hz
  have hc' : ∀ x, core_arithmetic_prop_lem_2 T wt n b x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c' u (x u) = c' v (x v) := by
    intro x hx u hu v core_arithmetic_eq_lem_15176
    have : tensorPower n T x ≠ 0 := fun h => hx (by simp [core_arithmetic_prop_lem_2, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v core_arithmetic_eq_lem_15176
  have h2 := F.log_card_le_lem_140 (core_arithmetic_prop_lem_2 T wt n b) y S ⟨u₀, h_ne_zero_hyp_810⟩ c' hc' q
  change F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2098 S q c' (core_arithmetic_prop_lem_2 T wt n b)) y) ≤ _ at h2
  have h3 := CoreArithmeticNs1488.sum_le_lem_1448 (coreArithmeticDef_2422 F y) h0 wt h_ne_zero_hyp_1780
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change F.val (core_arithmetic_eq_lem_4396 _ y) + ∑ v, b v ≤ _
  change F.val (core_arithmetic_eq_lem_4396 _ y) + ∑ v, b v ≤ _ at h3
  linarith [F.tensor_liouville_le_lem_2 hres y]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
