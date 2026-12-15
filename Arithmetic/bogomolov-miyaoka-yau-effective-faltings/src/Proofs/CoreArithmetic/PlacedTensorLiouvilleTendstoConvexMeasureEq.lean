module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticTendstoNs
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3872.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_eq_zero_lem_780 (A B C : M.toCoreArithmeticNs170.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.convex_measure_le_lem_2974 A B C) (M.convex_measure_le_lem_2974 C B A)

theorem convex_measure_eq_lem_270 {A B : M.toCoreArithmeticNs170.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance h_step_hyp_13626 : EMetricSpace (M.toCoreArithmeticNs170.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.matrix_linear_eq_zero_lem_1078, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := convex_measure_eq_zero_lem_780
  eq_of_edist_eq_zero := convex_measure_eq_lem_270

theorem core_arithmetic_le_lem_1270 (A B : M.toCoreArithmeticNs170.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem core_arithmetic_le_lem_2024 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem tendsto_iff_lem_12 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_lem_6 {α : Type*} {l : Filter α} {A : α → M.toCoreArithmeticNs170.Sub ι} {B : M.toCoreArithmeticNs170.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, core_arithmetic_le_lem_1270]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem core_arithmetic_le_of_cont_lem_2 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.convex_measure_le_lem_2974 _ q.1 _).trans (add_le_add le_rfl (M.convex_measure_le_lem_2974 _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((core_arithmetic_le_lem_2024 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((tendsto_iff_lem_12 _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem cont_prop_lem_84 {f : M.toCoreArithmeticNs170.Sub ι → M.toCoreArithmeticNs170.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem core_arithmetic_eq_of_cont_lem_10 {μ : Type} [Fintype μ] {f : M.toCoreArithmeticNs170.Sub ι → M.toCoreArithmeticNs170.Sub κ → M.toCoreArithmeticNs170.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem cont_matrix_eq_lem (t : Matrix κ ι R) : Continuous (CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) t) :=
  cont_prop_lem_84 (M.convex_measure_le_of_mono_lem t)
theorem cont_eq_of_matrix_lem_2 (t : Matrix κ ι R) : Continuous (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) t) :=
  cont_prop_lem_84 (M.matrix_linear_le_of_matrix_lem_42 t)
theorem cont_eq_lem_12 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => p.1 ⊓ p.2 :=
  core_arithmetic_eq_of_cont_lem_10 M.core_arithmetic_le_lem_6790
theorem cont_eq_lem_2 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => p.1 ⊔ p.2 :=
  core_arithmetic_eq_of_cont_lem_10 M.core_arithmetic_le_lem_1324
theorem tendsto_eq_of_cont_lem_6 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub κ => p.1.convex_measure_eq_lem_4092 p.2 :=
  core_arithmetic_eq_of_cont_lem_10 fun A A' B B' => (M.core_arithmetic_eq_lem_420 A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toCoreArithmeticNs170.Sub ι} {S S' : M.toCoreArithmeticNs170.Sub ι} {B : α → M.toCoreArithmeticNs170.Sub κ}
  {T : M.toCoreArithmeticNs170.Sub κ}
theorem tendsto_eq_lem_432 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (core_arithmetic_le_of_cont_lem_2.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem matrix_tendsto_eq_lem (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((cont_matrix_eq_lem t).tendsto S).comp h
theorem tendsto_eq_of_matrix_lem (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).tensorLiouvilleDef_10 t) l (𝓝 (T.tensorLiouvilleDef_10 t)) := ((cont_eq_of_matrix_lem_2 t).tendsto T).comp h
theorem tendsto_eq_lem_8 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (cont_eq_lem_12.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_eq_lem_302 (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).convex_measure_eq_lem_4092 (B x)) l (𝓝 (S.convex_measure_eq_lem_4092 T)) := by
  simpa only [Function.comp_def] using (tendsto_eq_of_cont_lem_6.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem closed_abs_eq_zero_lem : IsClosed {p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.convex_measure_eq_zero_lem_766, M.strict⟩
  rw [h]
  exact isClosed_eq core_arithmetic_le_of_cont_lem_2 continuous_const

private def IsAbsLePred34 (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (n : ℕ) : ℕ → M.toCoreArithmeticNs170.Sub ι
  | 0 => u n
  | k + 1 => IsAbsLePred34 u n k ⊔ u (k + 1 + n)

private theorem mono_abs_le_lem_12 (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (n k : ℕ) : u (k + n) ≤ IsAbsLePred34 u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem mono_le_lem_86 (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (n : ℕ) : Monotone (IsAbsLePred34 u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem abs_sum_le_lem_202 (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (n k : ℕ) : IsAbsLePred34 u (n + 1) k ≤ IsAbsLePred34 u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [IsAbsLePred34, add_comm])).trans (mono_abs_le_lem_12 u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem sum_le_lem_738 (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (n k : ℕ) :
    M.rel (IsAbsLePred34 u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.matrix_linear_eq_zero_lem_1078 _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.convex_measure_le_lem_2974 _ (IsAbsLePred34 u n k) _).trans (add_le_add ?_ ih)
    rw [IsAbsLePred34, M.core_arithmetic_eq_lem_5254, Nat.add_right_comm]
    exact M.convex_measure_le_lem_3936 _ (mono_abs_le_lem_12 u n k)

private theorem sum_le_lem_510 (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toCoreArithmeticNs170.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (IsAbsLePred34 u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (sum_le_lem_738 u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (IsAbsLePred34 u n) (mono_le_lem_86 u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (IsAbsLePred34 u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (IsAbsLePred34 u n k) + c) ?_ fun k =>
      (M.convex_measure_le_lem_2974 _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.convex_measure_le_lem_2076 (abs_sum_le_lem_202 u n k) _).trans (hD n (k + 1)).le

theorem tendsto_exists_of_sum_lem (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => tendsto_iff_lem_12 _ _)
  obtain ⟨D, hanti, hD⟩ := sum_le_lem_510 u h'
  have h_step_hyp_36800 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.convex_measure_le_lem_2974 _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.convex_measure_le_lem_3936 _ (hD n).1).trans ((core_arithmetic_le_lem_2024 _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le supp_coeff_le_of_mvpoly_poly_lem_80))
  refine ⟨E, tendsto_iff_lem_6.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add h_step_hyp_36800) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.convex_measure_le_lem_2076 (hD n).1 _) (M.convex_measure_le_lem_2076 (M.strict (hE n)) _)

scoped instance convex_measure_eq_lem_5746 : CompleteSpace (M.toCoreArithmeticNs170.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => tendsto_exists_of_sum_lem u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end CoreArithmeticTendstoNs

end PlacedTensorLiouville
