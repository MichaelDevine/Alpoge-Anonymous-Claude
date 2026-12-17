module
public import Proofs.Complex.ComplexMod12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.aux_sym_5642

namespace AuxNs3123

def auxDef_3427 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    aux_sym_3072 (aux_sym_497 y) ≤ aux_sym_3072 e ∧ aux_sym_3072 (aux_sym_497 (z - y)) ≤ aux_sym_3072 e}

theorem aux_le_lem_7824 (a : ℤ) : a ≤ a * a := by
  rcases le_or_gt a 0 with h | h <;> nlinarith

theorem aux_le_lem_5371 (y z : Fin 4 → ℤ) (h : y ⬝ᵥ (z - y) = 0) (i : Fin 4) :
    -aux_sym_3072 z ≤ y i ∧ y i ≤ aux_sym_3072 z := by
  simp only [aux_sym_3072, dotProduct, Fin.sum_univ_four, Pi.sub_apply] at h ⊢
  have h₀ := aux_le_lem_7824 (y i)
  have h₁ := aux_le_lem_7824 (-y i)
  have hi : y i * y i ≤ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
      mul_self_nonneg (y 3)]
  constructor <;> nlinarith [mul_self_nonneg (z 0 - y 0), mul_self_nonneg (z 1 - y 1),
    mul_self_nonneg (z 2 - y 2), mul_self_nonneg (z 3 - y 3)]

theorem aux_lem_3556 (e z : Fin 4 → ℤ) : (auxDef_3427 e z).Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-aux_sym_3072 z) (aux_sym_3072 z)).finite_toSet.subset ?_
  intro y hy
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  exact aux_le_lem_5371 y z hy.2.2.2.2.1

theorem aux_le_lem_4912 {α : Type*} {C : ℝ → ℝ} (hP : auxDef_4977 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {e z : Fin 4 → ℤ} (he : aux_sym_552 e = 1) (hle : aux_sym_3072 e ≤ 4 * n) (hz : aux_sym_3072 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A) (hA : ∀ x ∈ A, f x ∈ auxDef_3427 e z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h₁ : A.ncard ≤ (auxDef_3427 e z).ncard := Set.ncard_le_ncard_of_injOn f hA hf (aux_lem_3556 e z)
  have h₂ : ((auxDef_3427 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact hle) (by push_cast; exact hz)
  have h₃ : ((4 * n : ℕ) : ℝ) ^ ε = 4 ^ ε * (n : ℝ) ^ ε := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
  calc (A.ncard : ℝ) ≤ (auxDef_3427 e z).ncard := by exact_mod_cast h₁
    _ ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := h₂
    _ = C ε * 4 ^ ε * (n : ℝ) ^ ε := by rw [h₃]; ring

theorem aux_eq_lem_11464 {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ finsetDef_77 4 n) : aux_sym_3072 x = n :=
  (Finset.mem_filter.1 hx).2

theorem aux_le_lem_1528 {n : ℕ} {p q : Fin 4 → ℤ} (hp : aux_sym_3072 p = n) (hq : aux_sym_3072 q = n) :
    aux_sym_3072 (p + q) ≤ 4 * n ∧ aux_sym_3072 (p - q) ≤ 4 * n := by
  simp only [aux_sym_3072, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply] at hp hq ⊢
  constructor <;> nlinarith [mul_self_nonneg (p 0 - q 0), mul_self_nonneg (p 1 - q 1),
    mul_self_nonneg (p 2 - q 2), mul_self_nonneg (p 3 - q 3), mul_self_nonneg (p 0 + q 0),
    mul_self_nonneg (p 1 + q 1), mul_self_nonneg (p 2 + q 2), mul_self_nonneg (p 3 + q 3)]

theorem aux_le_lem_10607 (hL : AuxNs5724) {x : Fin 4 → ℤ} (hx : x ≠ 0) :
    aux_sym_552 (aux_sym_497 x) = 1 ∧ aux_sym_3072 (aux_sym_497 x) ≤ aux_sym_3072 x :=
  ⟨((hL 4 x x).2.2.1 hx).2, (hL 4 x x).2.2.2.2.2.2⟩

theorem aux_le_lem_2798 (hL : AuxNs5724) {C : ℝ → ℝ} (hP : auxDef_4977 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have hx : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨he, hle⟩ := aux_le_lem_10607 hL hx
  have hx1 : aux_sym_3072 (![1, 0, 0, 0] : Fin 4 → ℤ) = 1 := by simp [aux_sym_3072, dotProduct, Fin.sum_univ_four]
  have h := aux_le_lem_4912 hP hε hn (z := 0) he (by omega) (by simp [aux_sym_3072]) (∅ : Set (Fin 4 → ℤ)) id
    (Set.injOn_empty _) (by simp)
  simpa using h

theorem aux_le_lem_9881 {α : Type*} (hL : AuxNs5724) {C : ℝ → ℝ} (hP : auxDef_4977 C) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {x z : Fin 4 → ℤ} (hx : aux_sym_3072 x ≤ 4 * n) (hz : aux_sym_3072 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hA : ∀ a ∈ A, x ≠ 0 ∧ f a ∈ auxDef_3427 (aux_sym_497 x) z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  by_cases hx0 : x = 0
  · have h_step_37854 : A = ∅ := Set.eq_empty_of_forall_notMem fun a ha => (hA a ha).1 hx0
    rw [h_step_37854, Set.ncard_empty, Nat.cast_zero]
    exact aux_le_lem_2798 hL hP hε hn
  · obtain ⟨he, hle⟩ := aux_le_lem_10607 hL hx0
    exact aux_le_lem_4912 hP hε hn he (hle.trans hx) hz A f hf fun a ha => (hA a ha).2

theorem aux_ne_zero_lem_601 (hL : AuxNs5724) {x y w z : Fin 4 → ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz : z - y = w) (h₁ : x ⬝ᵥ y = 0) (h₂ : x ⬝ᵥ w = 0) (h₃ : y ⬝ᵥ w = 0)
    (h_step_18595 : aux_sym_3072 (aux_sym_497 y) ≤ aux_sym_3072 (aux_sym_497 x))
    (h_step_45958 : aux_sym_3072 (aux_sym_497 w) ≤ aux_sym_3072 (aux_sym_497 x)) :
    x ≠ 0 ∧ y ∈ auxDef_3427 (aux_sym_497 x) z := by
  rw [auxDef_3427, Set.mem_ofPred_eq, hz]
  exact ⟨hx, hy, hw, ((hL 4 x y).2.2.2.2.2.1.1 h₁).resolve_right hx,
    ((hL 4 x w).2.2.2.2.2.1.1 h₂).resolve_right hx, h₃, h_step_18595, h_step_45958⟩

end AuxNs3123

open AuxNs3123 in
theorem aux_lem_2954 (hS : AuxNs226) (hO : auxDef_28) (hL : AuxNs5724) : AuxNs3123 := by
  intro C hP ε hε n a hn
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    obtain ⟨hsum, hdiff⟩ := aux_le_lem_1528 (aux_eq_lem_11464 hp) (aux_eq_lem_11464 hq)
    refine aux_le_lem_9881 hL hP hε hn (x := p + q) (z := p - q) hsum hdiff _ (fun aux_sym_4713 => p - aux_sym_4713.1) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_right_injective hxy
      exact Prod.ext h₁ (by linear_combination hy - hx - h₁)
    · rintro ⟨r, s⟩ ⟨hr, hs, he, hu, aux_sym_6589, hw, hlv, h_step_45958⟩
      obtain ⟨o₁, o₂, aux_sym_2174⟩ := hO 4 n p q r s (aux_eq_lem_11464 hp) (aux_eq_lem_11464 hq) (aux_eq_lem_11464 hr)
        (aux_eq_lem_11464 hs) he
      exact aux_ne_zero_lem_601 hL hu aux_sym_6589 hw (by linear_combination -he) o₁ o₂ aux_sym_2174 hlv h_step_45958
  · intro r hr s hs
    obtain ⟨hsum, hdiff⟩ := aux_le_lem_1528 (aux_eq_lem_11464 hs) (aux_eq_lem_11464 hr)
    refine aux_le_lem_9881 hL hP hε hn (x := s + r) (z := s - r) hsum hdiff _ (fun aux_sym_9366 => aux_sym_9366.1 - r) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_left_injective hxy
      exact Prod.ext h₁ (by linear_combination hx - hy - h₁)
    · rintro ⟨p, q⟩ ⟨hp, hq, he, hu, aux_sym_6589, hw, hlv, h_step_45958⟩
      obtain ⟨o₁, o₂, aux_sym_2174⟩ := hO 4 n p q r s (aux_eq_lem_11464 hp) (aux_eq_lem_11464 hq) (aux_eq_lem_11464 hr)
        (aux_eq_lem_11464 hs) he
      have aux_sym_7719 : p + q = s + r := by linear_combination he
      refine aux_ne_zero_lem_601 hL (w := -(p - s)) (aux_sym_7719 ▸ hu) aux_sym_6589 (neg_ne_zero.2 hw) (by ring) (aux_sym_7719 ▸ o₁)
        (by rw [← aux_sym_7719, dotProduct_neg, o₂, neg_zero]) (by rw [dotProduct_neg, aux_sym_2174, neg_zero]) (aux_sym_7719 ▸ hlv) ?_
      rw [(hL 4 (p - s) 0).2.2.2.2.1, ← aux_sym_7719]
      exact h_step_45958

end aux_sym_5167.AuxNs6785.aux_sym_5642
