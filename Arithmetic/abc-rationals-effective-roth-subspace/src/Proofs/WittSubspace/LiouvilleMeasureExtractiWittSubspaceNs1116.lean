module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceLt

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def WittSubspaceNs1116 (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, WittSubspaceNs760 ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem sum_eq_lem_830 {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    tensorKronecker S (∑ j, t j) = ∑ j, tensorKronecker S (t j) := funext fun z => by simp [tensorKronecker, mul_sum]

theorem sum_eq_lem_1532 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensorKronecker (∑ j, t j) T = ∑ j, tensorKronecker (t j) T := funext fun z => by simp [tensorKronecker, sum_mul]

namespace WittSubspaceNs1116

theorem sum_prop_of_exp_lem {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, WittSubspaceNs760 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) ≤ Real.exp (r / G)) : WittSubspaceNs1116 F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G)).trans_le hr⟩

theorem mvpoly_poly_eq_lem_20 (r : ℝ) : WittSubspaceNs1116 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem matrix_linear_eq_lem_138 {m : ℤ} (h : WittSubspaceNs760 ℓ m S) : WittSubspaceNs1116 F ℓ G y S (F.val (core_arithmetic_eq_lem_4396 S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem witt_subspace_exists_lem_90 (S : (∀ v, X v) → ℚ) : ∃ r, WittSubspaceNs1116 F ℓ G y S r :=
  let ⟨_, hm⟩ := witt_subspace_exists_lem_142 (ℓ := ℓ) S
  ⟨_, matrix_linear_eq_lem_138 hm⟩

theorem core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, WittSubspaceNs1116 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : WittSubspaceNs1116 F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine sum_prop_of_exp_lem _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (h_ne_zero_hyp_1506 : 0 < G)
include h_ne_zero_hyp_1506

theorem mono (h : WittSubspaceNs1116 F ℓ G y S r) (hr : r ≤ s) : WittSubspaceNs1116 F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr h_ne_zero_hyp_1506.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, WittSubspaceNs760 ℓ m t → WittSubspaceNs760 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (core_arithmetic_eq_lem_4396 (L t) y) ≤ F.val (core_arithmetic_eq_lem_4396 t y) + c) (h : WittSubspaceNs1116 F ℓ G y T r) :
    WittSubspaceNs1116 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ h_ne_zero_hyp_1506.le
  push_cast
  linarith [hc (t j)]

theorem witt_subspace_eq_lem_3330 (h : CoreArithmeticNs1646 S T) (hT : WittSubspaceNs1116 F ℓ G y T r) : WittSubspaceNs1116 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map h_ne_zero_hyp_1506 (tensorLiouvilleDef_120 fun v a b => (A v a b : ℚ)) (fun _ => sum_mem_lem_1684 _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.tensorLiouvilleDef_120 A) fun t => by simpa using F.tensor_liouville_le_lem_2 ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : WittSubspaceNs1116 F ℓ G y S r) : WittSubspaceNs1116 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using mvpoly_poly_eq_lem_20 r
  simpa [sub_eq_add_neg] using h.map h_ne_zero_hyp_1506 (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem tensorKronecker (hS : WittSubspaceNs1116 F ℓ G y S r) (hT : WittSubspaceNs1116 F ℓ G y T s) : WittSubspaceNs1116 F ℓ G y (tensorKronecker S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [sum_eq_lem_1532]
  refine core_arithmetic_prop_lem_8 (w := fun j => s + (F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map h_ne_zero_hyp_1506 (tensorKronecker (t j)) (fun _ => sum_eq_lem_830 _) (fun k u hu => add_comm (m j) k ▸ (hm j).tensorKronecker hu)
      fun u => (F.tensor_liouville_le_lem_8 _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem witt_subspace_eq_lem_2130 (h : ∀ x, S x = 1) : WittSubspaceNs1116 F ℓ G y S 0 := by
  have h1 : WittSubspaceNs1116 F ℓ G y (tensorPower 0 S) 0 := by
    simpa [F.pow] using matrix_linear_eq_lem_138 (F := F) (G := G) (y := y)
      (WittSubspaceNs760.combinatorics_graph_prop_lem_4 (ℓ := ℓ) (S := tensorPower 0 S) fun _ => ⟨1, by simp [tensorPower]⟩)
  exact h1.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (CoreArithmeticNs1646.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, tensorPower])

private theorem IsSumProdMemPred2 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, WittSubspaceNs1116 F ℓ G y (T i) (r i)) (s : Finset ι) :
    WittSubspaceNs1116 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact witt_subspace_eq_lem_2130 h_ne_zero_hyp_1506 fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).tensorKronecker h_ne_zero_hyp_1506 ih).witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (CoreArithmeticNs1646.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, WittSubspaceNs1116 F ℓ G y (T i) (r i)) :
    WittSubspaceNs1116 F ℓ G y (sum_eq_lem_390 T) (∑ i, r i) := IsSumProdMemPred2 h_ne_zero_hyp_1506 h univ

protected theorem tensorPower (h : WittSubspaceNs1116 F ℓ G y S r) (n : ℕ) : WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * r) := by
  simpa [core_arithmetic_eq_lem_15606] using WittSubspaceNs1116.sum_eq_lem_390 h_ne_zero_hyp_1506 (X := fun _ : Fin n => X) fun _ => h

theorem padic_val_le_lem_4 (h : WittSubspaceNs1116 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := padic_val_sum_exists_lem hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right h_ne_zero_hyp_1506] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (t j) y)]

end WittSubspaceNs1116

section sumDef_256
variable (h_ne_zero_hyp_1506 : 0 < G)
include h_ne_zero_hyp_1506

private theorem log_exp_sum_prop_lem {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, WittSubspaceNs760 ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    WittSubspaceNs1116 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ h_ne_zero_hyp_1506.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem WittSubspaceNs1116.witt_subspace_le_lem_788 (h : WittSubspaceNs1116 F ℓ G y S r) (h0 : S ≠ 0) : IsLogExpAbsExistsPred F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s : Finset (Fin J) := {j | t j ≠ 0} with hs
  let e : Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M : Type} [AddCommMonoid M] (f : Fin J → M) : ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x) : ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (log_exp_sum_prop_lem h_ne_zero_hyp_1506 (fun j => (hm' j).2) h0).padic_val_le_lem_4 h_ne_zero_hyp_1506 hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G), ← le_div_iff₀' h_ne_zero_hyp_1506,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem witt_subspace_eq_lem_2368 (h0 : S ≠ 0) (h : IsLogExpAbsExistsPred F ℓ G S y < r) : WittSubspaceNs1116 F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := witt_subspace_exists_lem_142 (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (log_exp_sum_prop_lem h_ne_zero_hyp_1506 (fun j => (hm j).2) h0).mono h_ne_zero_hyp_1506 hlt.le

end sumDef_256
end PlacedTensorLiouville.LiouvilleMeasureExtraction
