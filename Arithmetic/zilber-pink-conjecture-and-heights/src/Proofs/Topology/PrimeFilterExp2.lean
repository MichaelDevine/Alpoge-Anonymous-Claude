module

public import Proofs.Topology.PrimeCoprimeFilterLt2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def AuxNs6338 (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, AuxNs4433 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ ∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : AuxStruct18 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r s : ℝ}

theorem sum_eq_lem_529 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    aux_sym_6806 (∑ j, t j) T = ∑ j, aux_sym_6806 (t j) T := by
  funext z; simp [aux_sym_6806, sum_mul]

namespace AuxNs6338

theorem of_sum_lem {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ)
    (h : ∀ j, AuxNs4433 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G) ≤ Real.exp (r / G)) :
    AuxNs6338 F ℓ G y (∑ j, t j) r := by
  let e := Fintype.equivFin ι
  exact ⟨_, fun k => t (e.symm k), fun k => m (e.symm k), fun k => h _,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans_le hr⟩

theorem aux_sym_256 (r : ℝ) : AuxNs6338 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp,
    by rw [Fin.sum_univ_zero]; exact (Real.exp_pos _).le⟩

theorem aux_sym_227 {m : ℤ} (h : AuxNs4433 ℓ m S) : AuxNs6338 F ℓ G y S (F.val (aux_sym_2072 S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem aux_exists_lem_223 (S : (∀ v, X v) → ℚ) : ∃ r, AuxNs6338 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := aux_exists_lem_428 (ℓ := ℓ) S
  exact ⟨_, aux_sym_227 hm⟩

theorem aux_sym_39 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, AuxNs6338 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : AuxNs6338 F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ => hx i, ← Fintype.sum_sigma']
  exact of_sum_lem _ _ (fun p => ht p.1 p.2)
    (by rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ => hw i).trans hr)

variable (h_step_41509 : 0 < G)
include h_step_41509

theorem mono (h : AuxNs6338 F ℓ G y S r) (hr : r ≤ s) : AuxNs6338 F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr h_step_41509.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, AuxNs4433 ℓ m t → AuxNs4433 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (aux_sym_2072 (L t) y) ≤ F.val (aux_sym_2072 t y) + c) (h : AuxNs6338 F ℓ G y T r) :
    AuxNs6338 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (ht j), hL J t, ?_⟩
  calc _ ≤ ∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G) * Real.exp ((c - k) / G) :=
        sum_le_sum fun j _ => by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
          exact div_le_div_of_nonneg_right (by push_cast; linarith [hc (t j)]) h_step_41509.le
    _ ≤ _ := by
        rw [← sum_mul, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le

theorem aux_lem_31009 (h : AuxNs2818 S T) (hT : AuxNs6338 F ℓ G y T r) : AuxNs6338 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map h_step_41509 (aux_decl_727 fun v a b => (A v a b : ℚ)) (fun J t => sum_eq_of_finset_lem_136 _ _ _) (k := 0)
    (c := 0) (fun m t h => by rw [add_zero]; exact h.aux_decl_727 A)
    fun t => by rw [add_zero]; exact F.aux_sym_81 (AuxNs2818.aux_sym_81 ⟨A, fun _ => rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : AuxNs6338 F ℓ G y S r) : AuxNs6338 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact aux_sym_256 _
  have := h.map h_step_41509 (fun t => c • t) (fun _ _ => smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h => h.smul c) fun t => (F.smul hc t y).trans_le (le_add_of_nonneg_right le_rfl)
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem aux_sym_6806 (hS : AuxNs6338 F ℓ G y S r) (hT : AuxNs6338 F ℓ G y T s) :
    AuxNs6338 F ℓ G y (aux_sym_6806 S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [sum_eq_lem_529]
  refine AuxNs6338.aux_sym_39 (fun j => hT.map h_step_41509 (aux_sym_6806 (t j))
    (fun _ u => funext fun z => by simp [aux_sym_6806, Finset.sum_apply, mul_sum]) (k := m j)
    (c := F.val (aux_sym_2072 (t j) y)) (fun m' u h => by rw [add_comm]; exact (ht j).aux_sym_6806 h)
    fun u => (F.aux_sym_351 _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem aux_lem_19905 (h : ∀ x, S x = 1) : AuxNs6338 F ℓ G y S 0 := by
  have h1 := aux_sym_227 (F := F) (ℓ := ℓ) (G := G) (y := y)
    (AuxNs4433.aux_lem_526 (fun _ => ⟨1, by simp [aux_sym_9569]⟩ : Integral (aux_sym_9569 0 S)))
  rw [F.pow, Nat.cast_zero, zero_mul, Int.cast_zero, sub_zero] at h1
  exact h1.aux_lem_31009 h_step_41509 (AuxNs2818.sub' (fun _ a _ => a) fun x => by simp [aux_sym_9569, h x])

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, AuxNs6338 F ℓ G y (T i) (r i)) :
    AuxNs6338 F ℓ G y (aux_decl_529 T) (∑ i, r i) := by
  have key (s : Finset ι) :
      AuxNs6338 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact aux_lem_19905 h_step_41509 fun _ => prod_empty
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).aux_sym_6806 h_step_41509 ih).aux_lem_31009 h_step_41509 (AuxNs2818.sub' (fun v a => (a j, a)) fun x => by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem aux_sym_9569 (h : AuxNs6338 F ℓ G y S r) (n : ℕ) : AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * r) := by
  have := AuxNs6338.aux_decl_529 h_step_41509 (X := fun _ : Fin n => X) fun _ => h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem aux_le_lem_1448 (h : AuxNs6338 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ := sum_le_lem_239 ht hx
  have h1 := (single_le_sum (fun i _ => (Real.exp_pos ((F.val (aux_sym_2072 (t i) y) - m i) / G)).le)
    (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right h_step_41509] at h1
  have h2 := F.aux_sym_189 (aux_sym_2072 (t j) y)
  have h3 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith

end AuxNs6338

section aux_sym_4185
variable (h_step_41509 : 0 < G)
include h_step_41509

private theorem exp_log_lem_7 {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, AuxNs4433 ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    AuxNs6338 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ h_step_41509.ne',
    Real.exp_log (sum_pos (fun i _ => Real.exp_pos _) ⟨j, mem_univ j⟩)]

theorem AuxNs6338.aux_le_lem_6158 (h : AuxNs6338 F ℓ G y S r) (h0 : S ≠ 0) : expLogSumDef F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := Fintype.equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j => t j ≠ 0), f j :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, Real.exp ((F.val (aux_sym_2072 (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i => t (e.symm i), fun i => m (e.symm i), fun i => ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (exp_log_lem_7 h_step_41509 (fun j => (ht' j).2) h0).aux_le_lem_1448 h_step_41509 hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ h_step_41509, Real.log_le_iff_le_exp hpos,
      key fun j => Real.exp ((F.val (aux_sym_2072 (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans hr

theorem aux_lem_22049 (h0 : S ≠ 0) (h : expLogSumDef F ℓ G S y < r) : AuxNs6338 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := aux_exists_lem_428 (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m, fun _ => ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (exp_log_lem_7 h_step_41509 (fun j => (ht j).2) h0).mono h_step_41509 ha.le

end aux_sym_4185
end aux_sym_4249.AuxNs65
