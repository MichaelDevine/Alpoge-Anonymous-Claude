module

public import Proofs.General.AuxModule46

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs811
open aux_sym_10020 AuxNs355

section Space
variable {X : Type} [MetricSpace X] [AuxNs355 X]

theorem mem_of_dist_lem {D L : Set X} (hC : AuxNs2133 (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := aux_lem_5750 hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' aux_sym_3679 using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (aux_sym_3679 n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_eq_of_nnreal_lem_12 {K : Set X} (h : AuxNs2133 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = aux_sym_2804 z ^ 2 - aux_sym_2804 (proj K z) ^ 2 := by
  rw [dist_lem, (le_of_nnreal_lem_60 h hs z).1]; ring

theorem aux_mem_lem_2314 {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem eq_of_list_lem_19 {K : Set X} (h : AuxNs938 K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := aux_mem_lem_2314 h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.aux_lem_58 hb ha hr, ← h.aux_lem_58 ha hb hr, aux_sym_7494 a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def AuxNs2807 (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, AuxNs2133 K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem AuxNs2807.aux_le_lem_87 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (dist_le_lem_261 hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem AuxNs2807.aux_sym_181 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (n : ℕ) :
    dist (auxDef_12919 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_le_lem_186 n (fun i _ => h.aux_le_lem_87 hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (aux_lem_5750 hK (x (i + 1))).2 _ (aux_mem_lem_418 hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem aux_decl_303 (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem AuxNs2807.finset_le_lem_27 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    aux_sym_6129 (x i) (finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      aux_sym_6129 p (finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := aux_decl_303 N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ aux_sym_5184 hK _
  set β := finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := aux_mem_lem_805 _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have aux_sym_3679 : dist β β' ≤ r / (N + 1) := by
    refine (dist_sum_le_lem_31 _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.aux_le_lem_87 hr i
  have aux_sym_10535 : aux_sym_2804 p ≤ r := by
    have h₁ := dist_eq_of_nnreal_lem_12 hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (aux_sym_6881 _)).trans (hr i)
  have r₀ : 0 ≤ r := (aux_sym_6881 _).trans aux_sym_10535
  have h₁ := (le_of_nnreal_lem_60 hK hs (x i)).2 _ mem
  have h₂ := (dist_le_lem_5 (x i) β β').trans (mul_le_mul (hr i) aux_sym_3679 dist_nonneg r₀)
  have h₃ := (dist_le_lem_5 p β' β).trans (mul_le_mul aux_sym_10535 (dist_comm β β' ▸ aux_sym_3679) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem AuxNs2807.dist_finset_le_lem (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (N : ℕ) :
    dist (finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := aux_decl_303 N
  obtain ⟨low, self⟩ := sum_le_of_finset_lem_20 _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : aux_sym_2804 β ^ 2 ≤ aux_sym_6129 p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (aux_sym_6129 p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.finset_le_lem_27 hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : aux_sym_2804 p ^ 2 ≤ aux_sym_6129 β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (aux_sym_2804 p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (le_of_nnreal_lem_60 hK hs (x i)).1]
  rw [dist_lem, aux_sym_876 p β] at *
  linarith

theorem AuxNs2807.tendsto_nhds_lem_15 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) :
    Tendsto (fun N : ℕ => finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.dist_finset_le_lem hr N)) small)

end aux_sym_4249.aux_sym_1256.AuxNs811
