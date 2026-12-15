module

public import Mathlib

@[expose] public section

open Finset
open scoped ENNReal
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464

variable {L : Type*} [Lattice L]

def IsSumAbsLePred (z : ℕ → L) (n : ℕ) (y : L) : ℕ → L
  | 0 => if 0 < n then z 0 ⊓ y else y
  | m + 1 => if m + 1 < n then (z m ⊔ y) ⊓ z (m + 1) else z m ⊔ y

private theorem sum_le_lem_1192 (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b)
    {z : ℕ → L} (y : L) (n : ℕ) (hz : ∀ m, m + 1 < n → z m ≤ z (m + 1)) :
    ∑ m ∈ range (n + 1), f (IsSumAbsLePred z n y m) ≤ ∑ m ∈ range n, f (z m) + f y := by
  induction n with
  | zero => simp [IsSumAbsLePred]
  | succ n ih =>
    have lo : ∀ m ∈ range n, IsSumAbsLePred z (n + 1) y m = IsSumAbsLePred z n y m := fun m hm => by
      rw [mem_range] at hm
      cases m <;> simp only [IsSumAbsLePred] <;> split_ifs <;> first | rfl | omega
    have top : IsSumAbsLePred z (n + 1) y n = IsSumAbsLePred z n y n ⊓ z n ∧
        IsSumAbsLePred z (n + 1) y (n + 1) = IsSumAbsLePred z n y n ⊔ z n := by
      cases n with
      | zero => simp [IsSumAbsLePred, sup_comm, inf_comm]
      | succ k => simp [IsSumAbsLePred, sup_right_comm _ y, sup_of_le_right (hz k (by omega))]
    calc ∑ m ∈ range (n + 1 + 1), f (IsSumAbsLePred z (n + 1) y m)
        = ∑ m ∈ range n, f (IsSumAbsLePred z n y m) +
          (f (IsSumAbsLePred z n y n ⊔ z n) + f (IsSumAbsLePred z n y n ⊓ z n)) := by
          rw [sum_range_succ, sum_range_succ, sum_congr rfl fun m hm => congrArg f (lo m hm),
            top.1, top.2, add_assoc, add_comm (f (_ ⊓ _))]
      _ ≤ ∑ m ∈ range n, f (IsSumAbsLePred z n y m) + (f (IsSumAbsLePred z n y n) + f (z n)) :=
          add_le_add le_rfl (hf _ _)
      _ = ∑ m ∈ range (n + 1), f (IsSumAbsLePred z n y m) + f (z n) := by rw [sum_range_succ, add_assoc]
      _ ≤ ∑ m ∈ range n, f (z m) + f y + f (z n) :=
          add_le_add (ih fun m hm => hz m (by omega)) le_rfl
      _ = _ := by rw [sum_range_succ, add_right_comm]

theorem sum_le_lem_126 (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b)
    {z : ℕ → L} (hz : ∀ m, z m ≤ z (m + 1)) (y : L) (n : ℕ) :
    ∑ m ∈ range (n + 1), f (IsSumAbsLePred z n y m) ≤ ∑ m ∈ range n, f (z m) + f y :=
  sum_le_lem_1192 f hf y n fun m _ => hz m

structure CoreArithmeticNs1388 (x y : ℕ → L) (p q : ℕ) (z : ℕ → L) : Prop where
  le : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j = m → x i ⊓ y j ≤ w) →
    (∀ i < p, i + q = m → x i ≤ w) → (∀ j < q, p + j = m → y j ≤ w) → z m ≤ w
  ge : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j + 1 = m → w ≤ x i ⊔ y j) →
    (m < p → w ≤ x m) → (m < q → w ≤ y m) → w ≤ z m

variable {x y z : ℕ → L} {p q : ℕ}

theorem CoreArithmeticNs1388.core_arithmetic_le_lem_68 (h : CoreArithmeticNs1388 x y p q z) (hx : Monotone x) {i : ℕ} (hi : i < p) :
    x i ≤ z (i + q) :=
  h.ge _ (by omega) _ (fun _ _ _ _ _ => le_sup_of_le_left (hx (by omega)))
    (fun _ => hx (by omega)) (fun _ => by omega)

theorem CoreArithmeticNs1388.mono (h : CoreArithmeticNs1388 x y p q z) (hx : Monotone x) (hy : Monotone y) {m : ℕ}
    (hm : m + 1 < p + q) : z m ≤ z (m + 1) := by
  refine h.ge _ hm _ (fun i _ j _ _ => h.le m (by omega) _ (fun i' _ j' _ _ => ?_)
      (fun _ _ _ => le_sup_of_le_left (hx (by omega)))
      (fun _ _ _ => le_sup_of_le_right (hy (by omega))))
    (fun _ => h.le m (by omega) _ (fun _ _ _ _ _ => inf_le_left.trans (hx (by omega)))
      (fun _ _ _ => hx (by omega)) (fun _ _ _ => by omega))
    (fun _ => h.le m (by omega) _ (fun _ _ _ _ _ => inf_le_right.trans (hy (by omega)))
      (fun _ _ _ => by omega) (fun _ _ _ => hy (by omega)))
  rcases le_total i' i with hi | hi
  · exact inf_le_left.trans (le_sup_of_le_left (hx hi))
  · exact inf_le_right.trans (le_sup_of_le_right (hy (by omega)))

variable [IsModularLattice L]

theorem CoreArithmeticNs1388.core_arithmetic_le_lem_60 (h : CoreArithmeticNs1388 x y p q z) (hy : Monotone y) {m : ℕ} (hm : m < p + q)
    {w : L} (h₁ : ∀ i < p, ∀ j < q + 1, i + j = m → x i ⊓ y j ≤ w)
    (h₃ : ∀ j < q + 1, p + j = m → y j ≤ w) : z m ⊓ y q ≤ w := by
  by_cases hq : q ≤ m
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + q := ⟨m - q, by omega⟩
    have hz : z (i + q) ≤ w ⊓ y q ⊔ x i := h.le _ hm _
      (fun i' _ j _ e => le_sup_of_le_left
        (le_inf (h₁ i' ‹_› j (by omega) e) (inf_le_right.trans (hy (by omega)))))
      (fun i' _ e => le_sup_of_le_right (le_of_eq (congrArg x (by omega))))
      (fun j _ e => le_sup_of_le_left (le_inf (h₃ j (by omega) e) (hy (by omega))))
    calc z (i + q) ⊓ y q ≤ (w ⊓ y q ⊔ x i) ⊓ y q := inf_le_inf_right _ hz
      _ = w ⊓ y q ⊔ x i ⊓ y q := sup_inf_assoc_of_le _ inf_le_right
      _ ≤ w := sup_le inf_le_left (h₁ i (by omega) q (by omega) rfl)
  · exact inf_le_left.trans (h.le _ hm _ (fun i hi j _ e => h₁ i hi j (by omega) e)
      (fun _ _ _ => by omega) (fun j _ e => h₃ j (by omega) e))

theorem CoreArithmeticNs1388.IsSumAbsLePred (h : CoreArithmeticNs1388 x y p q z) (hx : Monotone x) (hy : Monotone y) :
    CoreArithmeticNs1388 x y p (q + 1) (IsSumAbsLePred z (p + q) (y q)) := by
  constructor
  · intro m hm w H1 H2 MatrixLinearNs1458
    have hk : ∀ k, k + 1 = m → z k ≤ w := fun k e => h.le k (by omega) w
      (fun i hi j _ _ => (inf_le_inf_left _ (hy j.le_succ)).trans (H1 i hi _ (by omega) (by omega)))
      (fun i hi _ => H2 i hi (by omega))
      (fun j _ _ => (hy j.le_succ).trans (MatrixLinearNs1458 _ (by omega) (by omega)))
    rcases m with _ | k <;> simp only [CoreArithmeticNs464.IsSumAbsLePred] <;> split_ifs with hlt
    · exact h.core_arithmetic_le_lem_60 hy hlt H1 MatrixLinearNs1458
    · exact MatrixLinearNs1458 q (by omega) (by omega)
    · rw [sup_inf_assoc_of_le _ (h.mono hx hy hlt), inf_comm]
      exact sup_le (hk k rfl) (h.core_arithmetic_le_lem_60 hy hlt H1 MatrixLinearNs1458)
    · exact sup_le (hk k rfl) (MatrixLinearNs1458 q (by omega) (by omega))
  · intro m hm w CoreArithmeticNs3954 G2 ArtinGaloisNs2546
    have hz : m < p + q → w ≤ z m := fun hm' =>
      h.ge m hm' w (fun i hi j _ e => CoreArithmeticNs3954 i hi j (by omega) e) G2 (fun _ => ArtinGaloisNs2546 (by omega))
    have hs : ∀ k, k + 1 = m → w ≤ z k ⊔ y q := fun k e => by
      by_cases h_le_hyp_10258 : k < q
      · exact le_sup_of_le_right ((ArtinGaloisNs2546 (by omega)).trans (hy (by omega)))
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + q := ⟨k - q, by omega⟩
        exact (CoreArithmeticNs3954 i (by omega) q (by omega) (by omega)).trans
          (sup_le_sup_right (h.core_arithmetic_le_lem_68 hx (by omega)) _)
    rcases m with _ | k <;> simp only [CoreArithmeticNs464.IsSumAbsLePred] <;> split_ifs with hlt
    · exact le_inf (hz hlt) ((ArtinGaloisNs2546 (by omega)).trans (hy q.zero_le))
    · exact (ArtinGaloisNs2546 (by omega)).trans (hy q.zero_le)
    · exact le_inf (hs k rfl) (hz hlt)
    · exact hs k rfl

theorem sum_exists_of_mono_lem (f : L → ℝ≥0∞) (hf : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b)
    (hx : Monotone x) (hy : Monotone y) (p q : ℕ) : ∃ z, CoreArithmeticNs1388 x y p q z ∧
      ∑ m ∈ range (p + q), f (z m) ≤ ∑ i ∈ range p, f (x i) + ∑ j ∈ range q, f (y j) := by
  induction q with
  | zero =>
    exact ⟨x, ⟨fun m _ _ _ H2 _ => H2 m (by omega) (by omega), fun _ _ _ _ G2 _ => G2 (by omega)⟩,
      by simp⟩
  | succ q ih =>
    obtain ⟨z, hz, hs⟩ := ih
    refine ⟨_, hz.IsSumAbsLePred hx hy, ?_⟩
    calc ∑ m ∈ range (p + q + 1), f (IsSumAbsLePred z (p + q) (y q) m)
        ≤ ∑ m ∈ range (p + q), f (z m) + f (y q) :=
          sum_le_lem_1192 f hf _ _ fun m hm => hz.mono hx hy hm
      _ ≤ ∑ i ∈ range p, f (x i) + ∑ j ∈ range q, f (y j) + f (y q) :=
          add_le_add hs le_rfl
      _ = _ := by rw [sum_range_succ _ q, add_assoc]

theorem core_arithmetic_le_of_mono_lem_6 {a b : ℕ → L} (ha : Monotone a) (hb : Antitone b) {u w : L} (n : ℕ)
    (hu : ∀ i ≤ n, u ≤ a i ⊔ b (i + 1)) (h0 : a 0 ≤ w) (hw : ∀ i ≤ n, a i ⊓ b i ≤ w) :
    u ≤ w ⊔ b (n + 1) := by
  have key : ∀ k ≤ n, u ≤ w ⊓ a k ⊔ b (k + 1) := by
    intro k hk
    induction k with
    | zero => rw [inf_eq_right.mpr h0]; exact hu 0 hk
    | succ k ih =>
      calc u ≤ (w ⊓ a k ⊔ b (k + 1)) ⊓ (a (k + 1) ⊔ b (k + 1 + 1)) :=
            le_inf (ih (by omega)) (hu _ hk)
        _ = w ⊓ a k ⊔ (b (k + 1 + 1) ⊔ a (k + 1)) ⊓ b (k + 1) := by
          rw [sup_inf_assoc_of_le _ (inf_le_right.trans (le_sup_of_le_left (ha k.le_succ))),
            sup_comm (a _), inf_comm (b (k + 1))]
        _ = w ⊓ a k ⊔ (b (k + 1 + 1) ⊔ a (k + 1) ⊓ b (k + 1)) := by
          rw [sup_inf_assoc_of_le _ (hb (k + 1).le_succ)]
        _ ≤ w ⊓ a (k + 1) ⊔ b (k + 1 + 1) :=
          sup_le (le_sup_of_le_left (inf_le_inf_left _ (ha k.le_succ)))
            (sup_le le_sup_right (le_sup_of_le_left (le_inf (hw _ hk) inf_le_left)))
  exact (key n le_rfl).trans (sup_le_sup_right inf_le_left _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464
