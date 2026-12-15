module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTendstoLogLe
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1034

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem core_arithmetic_prop_lem_436 (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    TensorRestricts T (coreArithmeticDef_2098 S q c T) := by
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ h_ne_zero_hyp_810).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ h_ne_zero_hyp_810).symm
  have h' : TensorRestricts T (val_iff_lem_392 q G) := h ▸ TensorRestricts.sum_eq_lem_600 q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem core_arithmetic_eq_lem_6934 (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : tensorPower n (coreArithmeticDef_2098 S q c T) z =
    coreArithmeticDef_2098 S q (fun v a i => c v (a i)) (tensorPower n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [coreArithmeticDef_2098, tensorPower, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem core_arithmetic_mem_lem_1214 (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : tensorPower n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v core_arithmetic_eq_lem_15176 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v core_arithmetic_eq_lem_15176

variable (F : LogPlacedTensorCost P)

theorem log_card_le_lem_310 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (coreArithmeticDef_2098 S q c T) (fun v a => wt v a.1) ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine CoreArithmeticNs1488.core_arithmetic_le_lem_5426 _ ((core_arithmetic_prop_lem_436 hS hc q).matrix_linear_ne_zero_lem_18 h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : TensorRestricts (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (coreArithmeticDef_2098 S q c T) n τ)
      (coreArithmeticDef_2098 S q (fun v a i => c v (a i)) (core_arithmetic_prop_lem_2 T wt n b)) := by
    refine core_arithmetic_prop_lem_1096 (fun v a => CoreArithmeticNs840 a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (core_arithmetic_ne_zero_lem_434 hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).sum_mem_lem_2 fun a => wt v a.1
    rw [core_arithmetic_eq_lem_1154, ite_eq_left hz, core_arithmetic_eq_lem_6934]
    simp only [coreArithmeticDef_2098, core_arithmetic_prop_lem_2, hz', implies_true, ite_true]
  have h_eq_hyp_4572 : core_arithmetic_prop_lem_2 T wt n b ≠ 0 := fun h1 => hres.matrix_linear_ne_zero_lem_18 hτ (by
    funext z
    simp only [h1, coreArithmeticDef_2098, Pi.zero_apply, ite_self])
  have h1 := (coreArithmeticDef_2422 F y).sum_le_lem_1448 h0 wt h_eq_hyp_4572
  have h2 := (F.tensor_liouville_le_lem_2 hres y).trans (F.log_card_le_lem_140 (core_arithmetic_prop_lem_2 T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => core_arithmetic_mem_lem_1214 hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : IsSumEqPred24 (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [core_arithmetic_eq_lem_6898] at h1 ⊢
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2668
