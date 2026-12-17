module
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable (n k m : ℕ) (a c : ℤ)

def auxDef_7495 (g : Fin (n + 1) → ZMod m) : ℕ → ZMod m
  | 0 => (c : ZMod m) * g (Fin.last n)
  | d + 1 => g ⟨n - (d + 1), by omega⟩ + (a : ZMod m) * auxDef_7495 g d

def aux_sym_9805 (g : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if (j : ℕ) ≤ k ∨ (j : ℕ) = n then g j else auxDef_7495 n m a c g (n - j)

def auxDef_2597 (e : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if h : (j : ℕ) ≤ k ∨ (j : ℕ) = n then e j else
    e j - (a : ZMod m) * (if (j : ℕ) + 1 = n then (c : ZMod m) * e (Fin.last n) else
      e ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

variable {n k m a c}

theorem zmod_eq_lem_29 (g : Fin (n + 1) → ZMod m) {j : ℕ} (hj : j < n) :
    auxDef_7495 n m a c g (n - j) = g ⟨j, by omega⟩ + (a : ZMod m) * auxDef_7495 n m a c g (n - j - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
  rw [hd, auxDef_7495, show d + 1 - 1 = d by omega]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem eq_of_zmod_lem_256 (g h : Fin (n + 1) → ZMod m) (d : ℕ) :
    auxDef_7495 n m a c (g + h) d = auxDef_7495 n m a c g d + auxDef_7495 n m a c h d := by
  induction d with
  | zero => simp [auxDef_7495, mul_add]
  | succ d ih => simp only [auxDef_7495, Pi.add_apply, ih]; ring

theorem aux_eq_zero_lem_72 (d : ℕ) : auxDef_7495 n m a c 0 d = 0 := by
  induction d with
  | zero => simp [auxDef_7495]
  | succ d ih => simp [auxDef_7495, ih]

theorem aux_eq_lem_2466 (g : Fin (n + 1) → ZMod m) : auxDef_2597 n k m a c (aux_sym_9805 n k m a c g) = g := by
  funext j
  have hjl := j.isLt
  by_cases h : (j : ℕ) ≤ k ∨ (j : ℕ) = n
  · simp [auxDef_2597, aux_sym_9805, h]
  · have hjn : (j : ℕ) < n := by omega
    have hlast : aux_sym_9805 n k m a c g (Fin.last n) = g (Fin.last n) := by simp [aux_sym_9805]
    simp only [auxDef_2597, h, dite_false, hlast]
    simp only [aux_sym_9805, h, if_false]
    rw [zmod_eq_lem_29 g hjn]
    by_cases h1 : (j : ℕ) + 1 = n
    · rw [if_pos h1, show n - (j : ℕ) - 1 = 0 by omega, auxDef_7495]
      simp
    · rw [if_neg h1]
      have h2 : ¬ ((j : ℕ) + 1 ≤ k ∨ (j : ℕ) + 1 = n) := by omega
      simp only [h2, if_false, show n - ((j : ℕ) + 1) = n - (j : ℕ) - 1 by omega]
      simp

def zmodDef_231 : (Fin (n + 1) → ZMod m) →+ (Fin (n + 1) → ZMod m) where
  toFun := aux_sym_9805 n k m a c
  map_zero' := by funext j; simp [aux_sym_9805, aux_eq_zero_lem_72]
  map_add' g h := by funext j; simp only [aux_sym_9805, Pi.add_apply]; split_ifs <;> simp [eq_of_zmod_lem_256]

theorem aux_surjective_lem_22 [NeZero m] : Function.Surjective (aux_sym_9805 n k m a c) :=
  Finite.injective_iff_surjective.mp (Function.LeftInverse.injective (aux_eq_lem_2466 (k := k) (a := a) (c := c)))

theorem of_zmod_lem_178 [NeZero m] {G : aux_sym_1797 → (Fin (n + 1) → ZMod m)} (hG : AuxNs2909 G) :
    AuxNs2909 (fun ω => aux_sym_9805 n k m a c (G ω)) :=
  AuxNs2909.comp hG (aux_lem_30302 (zmodDef_231 (n := n) (k := k) (m := m) (a := a) (c := c)) aux_surjective_lem_22)

theorem zmod_eq_lem_219 (g : Fin (n + 1) → ZMod m) (ℓ H : ℕ → ℤ)
    (htop : g (Fin.last n) = (H n : ZMod m))
    (hg : ∀ i (hi : i < n), k < i → g ⟨i, by omega⟩ = (ℓ i : ZMod m))
    (hH : ∀ j, k < j → j < n → H j = ℓ j + a * (if j + 1 = n then c * H n else H (j + 1)))
    {j : ℕ} (hkj : k < j) (hjn : j < n) : auxDef_7495 n m a c g (n - j) = (H j : ZMod m) := by
  have key : ∀ t j, j + t + 1 = n → k < j → auxDef_7495 n m a c g (n - j) = (H j : ZMod m) := by
    intro t
    induction t with
    | zero =>
      intro j hj hkj
      rw [zmod_eq_lem_29 g (by omega), hg j (by omega) hkj, show n - j - 1 = 0 by omega, auxDef_7495, htop,
        hH j hkj (by omega), if_pos (by omega)]
      push_cast
      ring
    | succ t ih =>
      intro j hj hkj
      rw [zmod_eq_lem_29 g (by omega), hg j (by omega) hkj, show n - j - 1 = n - (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), hH j hkj (by omega), if_neg (by omega)]
      push_cast
      ring
  exact key (n - j - 1) j (by omega) hkj

theorem sum_le_lem_174 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, aux_sym_297 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [AuxNs325.aux_eq_zero_lem_490 fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine le_trans (AuxNs325.aux_le_lem_2945 (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC h => ?_)
      (add_le_add le_rfl ih)
    obtain ⟨i, hi, hA⟩ := h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hB hA
    · exact hC ⟨i, hi, hA⟩
end aux_sym_9833
