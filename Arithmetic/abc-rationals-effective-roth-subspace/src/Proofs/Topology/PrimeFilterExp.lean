module

public import Proofs.Topology.PrimeCoprimeFilterLt

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def AuxNs6338 (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, AuxNs4433 ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : AuxStruct18 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem sum_eq_lem_282 {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    aux_sym_6806 S (∑ j, t j) = ∑ j, aux_sym_6806 S (t j) := funext fun z => by simp [aux_sym_6806, mul_sum]

theorem sum_eq_lem_529 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    aux_sym_6806 (∑ j, t j) T = ∑ j, aux_sym_6806 (t j) T := funext fun z => by simp [aux_sym_6806, sum_mul]

namespace AuxNs6338

theorem of_sum_lem {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, AuxNs4433 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G) ≤ Real.exp (r / G)) : AuxNs6338 F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G)).trans_le hr⟩

theorem aux_sym_256 (r : ℝ) : AuxNs6338 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem aux_sym_227 {m : ℤ} (h : AuxNs4433 ℓ m S) : AuxNs6338 F ℓ G y S (F.val (aux_sym_2072 S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem aux_exists_lem_223 (S : (∀ v, X v) → ℚ) : ∃ r, AuxNs6338 F ℓ G y S r :=
  let ⟨_, hm⟩ := aux_exists_lem_428 (ℓ := ℓ) S
  ⟨_, aux_sym_227 hm⟩

theorem aux_sym_39 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, AuxNs6338 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : AuxNs6338 F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine of_sum_lem _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (h_step_41509 : 0 < G)
include h_step_41509

theorem mono (h : AuxNs6338 F ℓ G y S r) (hr : r ≤ s) : AuxNs6338 F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr h_step_41509.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, AuxNs4433 ℓ m t → AuxNs4433 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (aux_sym_2072 (L t) y) ≤ F.val (aux_sym_2072 t y) + c) (h : AuxNs6338 F ℓ G y T r) :
    AuxNs6338 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ h_step_41509.le
  push_cast
  linarith [hc (t j)]

theorem aux_lem_31009 (h : AuxNs2818 S T) (hT : AuxNs6338 F ℓ G y T r) : AuxNs6338 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = aux_decl_727 (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map h_step_41509 (aux_decl_727 fun v a b => (A v a b : ℚ)) (fun _ => sum_eq_of_finset_lem_136 _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.aux_decl_727 A) fun t => by simpa using F.aux_sym_81 ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : AuxNs6338 F ℓ G y S r) : AuxNs6338 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using aux_sym_256 r
  simpa [sub_eq_add_neg] using h.map h_step_41509 (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem aux_sym_6806 (hS : AuxNs6338 F ℓ G y S r) (hT : AuxNs6338 F ℓ G y T s) : AuxNs6338 F ℓ G y (aux_sym_6806 S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [sum_eq_lem_529]
  refine aux_sym_39 (w := fun j => s + (F.val (aux_sym_2072 (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map h_step_41509 (aux_sym_6806 (t j)) (fun _ => sum_eq_lem_282 _) (fun k u hu => add_comm (m j) k ▸ (hm j).aux_sym_6806 hu)
      fun u => (F.aux_sym_351 _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem aux_lem_19905 (h : ∀ x, S x = 1) : AuxNs6338 F ℓ G y S 0 := by
  have h1 : AuxNs6338 F ℓ G y (aux_sym_9569 0 S) 0 := by
    simpa [F.pow] using aux_sym_227 (F := F) (G := G) (y := y)
      (AuxNs4433.aux_lem_526 (ℓ := ℓ) (S := aux_sym_9569 0 S) fun _ => ⟨1, by simp [aux_sym_9569]⟩)
  exact h1.aux_lem_31009 h_step_41509 (AuxNs2818.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, aux_sym_9569])

private theorem aux_decl_1013 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, AuxNs6338 F ℓ G y (T i) (r i)) (s : Finset ι) :
    AuxNs6338 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact aux_lem_19905 h_step_41509 fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).aux_sym_6806 h_step_41509 ih).aux_lem_31009 h_step_41509 (AuxNs2818.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, AuxNs6338 F ℓ G y (T i) (r i)) :
    AuxNs6338 F ℓ G y (aux_decl_529 T) (∑ i, r i) := aux_decl_1013 h_step_41509 h univ

protected theorem aux_sym_9569 (h : AuxNs6338 F ℓ G y S r) (n : ℕ) : AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * r) := by
  simpa [aux_eq_lem_10077] using AuxNs6338.aux_decl_529 h_step_41509 (X := fun _ : Fin n => X) fun _ => h

theorem aux_le_lem_1448 (h : AuxNs6338 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := sum_le_lem_239 hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right h_step_41509] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.aux_sym_189 (aux_sym_2072 (t j) y)]

end AuxNs6338

section aux_sym_4185
variable (h_step_41509 : 0 < G)
include h_step_41509

private theorem exp_log_lem_7 {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, AuxNs4433 ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    AuxNs6338 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ h_step_41509.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem AuxNs6338.aux_le_lem_6158 (h : AuxNs6338 F ℓ G y S r) (h0 : S ≠ 0) : expLogSumDef F ℓ G S y ≤ r := by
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
    exact (exp_log_lem_7 h_step_41509 (fun j => (hm' j).2) h0).aux_le_lem_1448 h_step_41509 hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G), ← le_div_iff₀' h_step_41509,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem aux_lem_22049 (h0 : S ≠ 0) (h : expLogSumDef F ℓ G S y < r) : AuxNs6338 F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := aux_exists_lem_428 (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (exp_log_lem_7 h_step_41509 (fun j => (hm j).2) h0).mono h_step_41509 hlt.le

end aux_sym_4185
end aux_sym_4249.AuxNs65
