module
public import Proofs.Complex.ComplexMod12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.aux_sym_5642

private lemma aux_le_lem_3024 {d : ℕ} (x : Fin d → ℤ) : 0 ≤ aux_sym_3072 x := by
  unfold aux_sym_3072 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma aux_eq_lem_10145 {d : ℕ} (p q : Fin d → ℤ) :
    aux_sym_3072 (p + q) + aux_sym_3072 (p - q) = 2 * aux_sym_3072 p + 2 * aux_sym_3072 q := by
  simp only [aux_sym_3072, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
  ring

private lemma aux_le_lem_1528 {n : ℕ} {p q : Fin 4 → ℤ} (hp : p ∈ finsetDef_77 4 n)
    (hq : q ∈ finsetDef_77 4 n) :
    aux_sym_3072 (p + q) ≤ ((4 * n : ℕ) : ℤ) ∧ aux_sym_3072 (p - q) ≤ ((4 * n : ℕ) : ℤ) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have h := aux_eq_lem_10145 p q
  have h1 := aux_le_lem_3024 (p + q)
  have h2 := aux_le_lem_3024 (p - q)
  push_cast
  constructor <;> linarith

private lemma aux_lem_3864 (z : Fin 4 → ℤ) (S : Set (Fin 4 → ℤ)) (hS : ∀ y ∈ S, y ⬝ᵥ (z - y) = 0) :
    S.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-aux_sym_3072 z) (aux_sym_3072 z)).finite_toSet.subset ?_
  intro y hy
  have h0 := hS y hy
  have hzy := aux_le_lem_3024 (z - y)
  have hle : aux_sym_3072 y ≤ aux_sym_3072 z := by
    simp only [aux_sym_3072, sub_dotProduct, dotProduct_sub, dotProduct_comm z y] at hzy h0 ⊢
    linarith
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_Icc, Set.mem_Icc]
  intro i
  have hi : y i * y i ≤ aux_sym_3072 y := by
    unfold aux_sym_3072 dotProduct
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma aux_le_lem_10139 {α : Type*} {C : ℝ → ℝ} (hP : auxDef_4977 C) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} {e z : Fin 4 → ℤ} (hB : 1 ≤ B) (he : aux_sym_552 e = 1) (heB : aux_sym_3072 e ≤ B) (h_step_31160 : aux_sym_3072 z ≤ B)
    {A : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (aux_sym_5060 : ∀ u ∈ A, f u ≠ 0 ∧ z - f u ≠ 0 ∧ e ⬝ᵥ f u = 0 ∧ e ⬝ᵥ (z - f u) = 0 ∧ f u ⬝ᵥ (z - f u) = 0 ∧
      aux_sym_3072 (aux_sym_497 (f u)) ≤ aux_sym_3072 e ∧ aux_sym_3072 (aux_sym_497 (z - f u)) ≤ aux_sym_3072 e) :
    (A.ncard : ℝ) ≤ C ε * (B : ℝ) ^ ε := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f aux_sym_5060 hf ?_)) (hP ε hε B e z hB he heB h_step_31160)
  exact aux_lem_3864 z _ fun y hy => hy.2.2.2.2.1

private lemma aux_le_lem_294 {C : ℝ → ℝ} (hP : auxDef_4977 C) (hL : AuxNs5724) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℤ} (hp : p ∈ finsetDef_77 4 n) :
    0 ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
  have hp' : aux_sym_3072 p = n := (Finset.mem_filter.mp hp).2
  have aux_sym_8036 : p ≠ 0 := by
    rintro rfl
    simp [aux_sym_3072] at hp'
    omega
  have h1 := (hL 4 p p).2.2.1 aux_sym_8036
  have h2 := (hL 4 p p).2.2.2.2.2.2
  refine le_trans (Nat.cast_nonneg _) (hP ε hε (4 * n) (aux_sym_497 p) 0 (by omega) h1.2 ?_ ?_)
  · push_cast; linarith
  · simp [aux_sym_3072]

private lemma aux_eq_zero_lem_1678 {α : Type*} {A : Set α} (h : ∀ u ∈ A, False) : A.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]
  exact Set.ncard_empty α

private lemma aux_eq_zero_lem_1285 (hL : AuxNs5724) {x y : Fin 4 → ℤ} (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) :
    aux_sym_497 x ⬝ᵥ y = 0 :=
  ((hL 4 x y).2.2.2.2.2.1.mp h).resolve_right hx

private lemma aux_eq_lem_15041 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p + q - (p + r) = p - s := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

private lemma aux_eq_lem_298 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p - q = s - r := by
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at this ⊢
  simp only [Pi.add_apply] at this
  linarith

private lemma aux_eq_lem_15890 (p r s : Fin 4 → ℤ) : r + s - (p + r) = -(p - s) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem aux_lem_10957 (hS : AuxNs226) (hO : auxDef_28) (hL : AuxNs5724) (hQ : complexDef_111) : complexDef_420 := by
  intro C hP ε hε n a hn
  have hK : C ε * 4 ^ ε * (n : ℝ) ^ ε = C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hB : 1 ≤ 4 * n := by omega
  rw [hK]
  refine le_trans (le_of_eq (hQ 4 n (fun p q r s => p + r = q + s ∧ auxDef_4045 (p - q) (p + r) (p - s))
    (fun _ _ _ _ => True) a).2.2) ?_
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    by_cases hpq : p - q = 0
    · rw [aux_eq_zero_lem_1678 fun u hu => hu.2.2.2.1 hpq, Nat.cast_zero]
      exact aux_le_lem_294 hP hL hε hn hp
    have he := (hL 4 (p - q) 0).2.2.1 hpq
    have heB := le_trans (hL 4 (p - q) 0).2.2.2.2.2.2 (aux_le_lem_1528 hp hq).2
    refine aux_le_lem_10139 hP hε hB he.2 heB (aux_le_lem_1528 hp hq).1 (fun aux_sym_4713 => p + aux_sym_4713.1) ?_ ?_
    · rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 heq
      have hr : r = r' := add_left_cancel heq
      subst hr
      have hs : s = s' := add_left_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hs]
    · rintro ⟨r, s⟩ ⟨hr, hs, hsum, -, hy, hw, aux_sym_2961, aux_sym_7560⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      rw [aux_eq_lem_15041 hsum]
      refine ⟨hy, hw, aux_eq_zero_lem_1285 hL hpq (by rw [dotProduct_comm]; exact o.1),
        aux_eq_zero_lem_1285 hL hpq o.2.2, o.2.1, aux_sym_2961, aux_sym_7560⟩
  · intro r hr s hs
    by_cases hsr : s - r = 0
    · rw [aux_eq_zero_lem_1678 fun u hu => hu.2.2.2.1 (by rw [aux_eq_lem_298 hu.2.2.1]; exact hsr),
        Nat.cast_zero]
      exact aux_le_lem_294 hP hL hε hn hr
    have he := (hL 4 (s - r) 0).2.2.1 hsr
    have heB := le_trans (hL 4 (s - r) 0).2.2.2.2.2.2 (aux_le_lem_1528 hs hr).2
    refine aux_le_lem_10139 hP hε hB he.2 heB (aux_le_lem_1528 hr hs).1 (fun aux_sym_9366 => aux_sym_9366.1 + r) ?_ ?_
    · rintro ⟨p, q⟩ h1 ⟨p', q'⟩ h2 heq
      have hp : p = p' := add_right_cancel heq
      subst hp
      have hq : q = q' := add_right_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hq]
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum, -, hy, hw, aux_sym_2961, aux_sym_7560⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      have hd := aux_eq_lem_298 hsum
      rw [hd] at o aux_sym_2961 aux_sym_7560
      rw [aux_eq_lem_15890, dotProduct_neg, dotProduct_neg, (hL 4 (p - s) 0).2.2.2.2.1]
      refine ⟨hy, neg_ne_zero.mpr hw, aux_eq_zero_lem_1285 hL hsr (by rw [dotProduct_comm]; exact o.1),
        by rw [aux_eq_zero_lem_1285 hL hsr o.2.2, neg_zero], by rw [o.2.1, neg_zero], aux_sym_2961, aux_sym_7560⟩

end aux_sym_5167.AuxNs6785.aux_sym_5642
