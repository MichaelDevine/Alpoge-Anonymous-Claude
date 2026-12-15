module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable (n k m : ℕ) (a c : ℤ)

def zmodAbsZmodDef_2 (g : Fin (n + 1) → ZMod m) : ℕ → ZMod m
  | 0 => (c : ZMod m) * g (Fin.last n)
  | d + 1 => g ⟨n - (d + 1), by omega⟩ + (a : ZMod m) * zmodAbsZmodDef_2 g d

def det_eq_lem_342 (g : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if (j : ℕ) ≤ k ∨ (j : ℕ) = n then g j else zmodAbsZmodDef_2 n m a c g (n - j)

def IsZmodZmodLePred2 (e : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if h : (j : ℕ) ≤ k ∨ (j : ℕ) = n then e j else
    e j - (a : ZMod m) * (if (j : ℕ) + 1 = n then (c : ZMod m) * e (Fin.last n) else
      e ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

variable {n k m a c}

theorem zmod_eq_lem_110 (g : Fin (n + 1) → ZMod m) {j : ℕ} (hj : j < n) :
    zmodAbsZmodDef_2 n m a c g (n - j) = g ⟨j, by omega⟩ + (a : ZMod m) * zmodAbsZmodDef_2 n m a c g (n - j - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
  rw [hd, zmodAbsZmodDef_2, show d + 1 - 1 = d by omega]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem core_arithmetic_eq_of_zmod_lem_180 (g h : Fin (n + 1) → ZMod m) (d : ℕ) :
    zmodAbsZmodDef_2 n m a c (g + h) d = zmodAbsZmodDef_2 n m a c g d + zmodAbsZmodDef_2 n m a c h d := by
  induction d with
  | zero => simp [zmodAbsZmodDef_2, mul_add]
  | succ d ih => simp only [zmodAbsZmodDef_2, Pi.add_apply, ih]; ring

theorem abs_zmod_eq_zero_lem (d : ℕ) : zmodAbsZmodDef_2 n m a c 0 d = 0 := by
  induction d with
  | zero => simp [zmodAbsZmodDef_2]
  | succ d ih => simp [zmodAbsZmodDef_2, ih]

theorem core_arithmetic_eq_of_zmod_lem_40 (g : Fin (n + 1) → ZMod m) : IsZmodZmodLePred2 n k m a c (det_eq_lem_342 n k m a c g) = g := by
  funext j
  have hjl := j.isLt
  by_cases h : (j : ℕ) ≤ k ∨ (j : ℕ) = n
  · simp [IsZmodZmodLePred2, det_eq_lem_342, h]
  · have hjn : (j : ℕ) < n := by omega
    have hlast : det_eq_lem_342 n k m a c g (Fin.last n) = g (Fin.last n) := by simp [det_eq_lem_342]
    simp only [IsZmodZmodLePred2, h, dite_false, hlast]
    simp only [det_eq_lem_342, h, if_false]
    rw [zmod_eq_lem_110 g hjn]
    by_cases h1 : (j : ℕ) + 1 = n
    · rw [if_pos h1, show n - (j : ℕ) - 1 = 0 by omega, zmodAbsZmodDef_2]
      simp
    · rw [if_neg h1]
      have h2 : ¬ ((j : ℕ) + 1 ≤ k ∨ (j : ℕ) + 1 = n) := by omega
      simp only [h2, if_false, show n - ((j : ℕ) + 1) = n - (j : ℕ) - 1 by omega]
      simp

def zmodDef_312 : (Fin (n + 1) → ZMod m) →+ (Fin (n + 1) → ZMod m) where
  toFun := det_eq_lem_342 n k m a c
  map_zero' := by funext j; simp [det_eq_lem_342, abs_zmod_eq_zero_lem]
  map_add' g h := by funext j; simp only [det_eq_lem_342, Pi.add_apply]; split_ifs <;> simp [core_arithmetic_eq_of_zmod_lem_180]

theorem surj_eq_lem_22 [NeZero m] : Function.Surjective (det_eq_lem_342 n k m a c) :=
  Finite.injective_iff_surjective.mp (Function.LeftInverse.injective (core_arithmetic_eq_of_zmod_lem_40 (k := k) (a := a) (c := c)))

theorem core_arithmetic_eq_of_zmod_lem_184 [NeZero m] {G : towerBound → (Fin (n + 1) → ZMod m)} (hG : MatrixLinearNs1134 G) :
    MatrixLinearNs1134 (fun ω => det_eq_lem_342 n k m a c (G ω)) :=
  MatrixLinearNs1134.comp hG (convex_measure_prop_of_surj_lem_8 (zmodDef_312 (n := n) (k := k) (m := m) (a := a) (c := c)) surj_eq_lem_22)

theorem zmod_eq_lem_992 (g : Fin (n + 1) → ZMod m) (ℓ H : ℕ → ℤ)
    (htop : g (Fin.last n) = (H n : ZMod m))
    (hg : ∀ i (hi : i < n), k < i → g ⟨i, by omega⟩ = (ℓ i : ZMod m))
    (hH : ∀ j, k < j → j < n → H j = ℓ j + a * (if j + 1 = n then c * H n else H (j + 1)))
    {j : ℕ} (hkj : k < j) (hjn : j < n) : zmodAbsZmodDef_2 n m a c g (n - j) = (H j : ZMod m) := by
  have key : ∀ t j, j + t + 1 = n → k < j → zmodAbsZmodDef_2 n m a c g (n - j) = (H j : ZMod m) := by
    intro t
    induction t with
    | zero =>
      intro j hj hkj
      rw [zmod_eq_lem_110 g (by omega), hg j (by omega) hkj, show n - j - 1 = 0 by omega, zmodAbsZmodDef_2, htop,
        hH j hkj (by omega), if_pos (by omega)]
      push_cast
      ring
    | succ t ih =>
      intro j hj hkj
      rw [zmod_eq_lem_110 g (by omega), hg j (by omega) hkj, show n - j - 1 = n - (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), hH j hkj (by omega), if_neg (by omega)]
      push_cast
      ring
  exact key (n - j - 1) j (by omega) hkj

theorem sum_exists_lem_126 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [ConvexMeasureNs72.abs_eq_zero_lem_78 fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC h => ?_)
      (add_le_add le_rfl ih)
    obtain ⟨i, hi, hA⟩ := h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hB hA
    · exact hC ⟨i, hi, hA⟩
end AnalyticZeroFree
