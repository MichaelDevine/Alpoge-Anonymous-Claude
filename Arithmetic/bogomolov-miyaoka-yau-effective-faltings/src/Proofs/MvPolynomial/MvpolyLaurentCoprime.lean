import Proofs.General.AuxLemmas707

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs3
open HahnSeries (single)

variable {R : Type} [CommRing R]

def laurentFinsetSumDef_3 (b M : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  ∑ w ∈ Finset.range (M + 1), single ((w : ℤ) - b) (if w = 0 then 1 else c w)

open Classical in
def mvpolyLaurentCoprimeDef (hF : auxDef_6098) (a b : ℕ) (y u : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  if h : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ AuxNs2916 a y ∧ AuxNs2916 b u then
    (hF R a b y u h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

open Classical in
def laurentDef_14 (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) (a b : ℕ) (ta : R) (y u : R⸨X⸩) : R⸨X⸩ :=
  if h : 0 < a ∧ 0 < b ∧ (a : R) * ta = 1 ∧ AuxNs2916 a y ∧ mvpolyDef_251 a b (mvpolyLaurentCoprimeDef hF a b y u) then
    (hP R a b ta y (mvpolyLaurentCoprimeDef hF a b y u) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

def auxDef_9642 (g : ℕ) (t : R) (a : ℕ) : R := ((small g / a : ℕ) : R) * t

section Construction
variable (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R)

def aux_decl_49 : ℕ → R⸨X⸩
  | 0 => single (-(2 * g : ℕ) : ℤ) 1
  | k + 1 => laurentDef_14 hF hP (2 * g + k) (2 * g + k + 1) (auxDef_9642 g t (2 * g + k)) (aux_decl_49 k)
      (laurentFinsetSumDef_3 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))

def laurentDef_9 (h : ℕ) : R⸨X⸩ :=
  laurentDef_14 hF hP (2 * g) (2 * g + 1) (auxDef_9642 g t (2 * g)) (aux_decl_49 hF hP g t x 0)
    (laurentFinsetSumDef_3 (2 * g + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1)))

def aux_sym_363 (j : ℕ) : R⸨X⸩ :=
  if j = 0 then 1 else if j ∈ S then 0 else if j < 2 * g then laurentDef_9 hF hP g t x j - aux_decl_49 hF hP g t x 1
    else aux_decl_49 hF hP g t x (j - 2 * g)

end Construction

def laurentCoeffSumDef_2 (g : ℕ) (b : ℕ → R⸨X⸩) (j : ℕ) : R⸨X⸩ :=
  if g = 0 ∨ j ≤ 4 * g + 1 then b j else
    b (2 * g) * laurentCoeffSumDef_2 g b (j - 2 * g) -
      ∑ l : Fin j, (b (2 * g) * laurentCoeffSumDef_2 g b (j - 2 * g)).coeff (-(l : ℤ)) • laurentCoeffSumDef_2 g b l
termination_by j
decreasing_by all_goals omega

section Basic

theorem aux_lem_21079 (b M : ℕ) (c : ℕ → R) : AuxNs2916 b (laurentFinsetSumDef_3 b M c) := by
  have key : ∀ n : ℤ, (laurentFinsetSumDef_3 b M c).coeff n = ∑ w ∈ Finset.range (M + 1),
      if n = (w : ℤ) - b then (if w = 0 then 1 else c w) else 0 := fun n => by
    unfold laurentFinsetSumDef_3
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : n = (w : ℤ) - b
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact HahnSeries.coeff_single_of_ne h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [key, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp only [show ¬(-(b : ℤ) = (w : ℤ) - b) by omega, ↓reduceIte]
    · simp
  · rw [key]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [show ¬(n = (w : ℤ) - b) by omega, ↓reduceIte]

theorem coeff_eq_lem_44 (b M : ℕ) (c : ℕ → R) {w : ℕ} (hw : 1 ≤ w) (h_step_43837 : w ≤ M) :
    (laurentFinsetSumDef_3 b M c).coeff ((w : ℤ) - b) = c w := by
  unfold laurentFinsetSumDef_3
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single w]
  · rw [HahnSeries.coeff_single_same]
    simp only [show w ≠ 0 by omega, ↓reduceIte]
  · intro w' _ hw'
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro hw'
    exact absurd (Finset.mem_range.2 (by omega)) hw'

theorem of_laurent_coprime_lem_2 (hF : auxDef_6098) {a b : ℕ} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hy : AuxNs2916 a y) (hu : AuxNs2916 b u) : mvpolyLaurentCoeffDef a b y u (mvpolyLaurentCoprimeDef hF a b y u) := by
  unfold mvpolyLaurentCoprimeDef
  split
  · exact (hF R a b y u ha hb hab hy hu).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, hab, hy, hu⟩ hn

theorem of_laurent_coprime_lem (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : AuxNs2916 a y) (hu : AuxNs2916 b u) :
    AuxNs2916 b (laurentDef_14 hF hP a b ta y u) ∧ auxDef_10224 a b y (laurentDef_14 hF hP a b ta y u) (mvpolyLaurentCoprimeDef hF a b y u) := by
  have hs := (of_laurent_coprime_lem_2 hF ha hb hab hy hu).1
  unfold laurentDef_14
  split
  · exact (hP R a b ta y (mvpolyLaurentCoprimeDef hF a b y u) ha hb ht hy hs).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, ht, hy, hs⟩ hn

theorem aux_eq_lem_10553 {g a : ℕ} {t : R} (ht : small g * t = 1) (ha : 0 < a) (ha' : a ≤ 4 * g + 2) :
    (a : R) * auxDef_9642 g t a = 1 := by
  have hdvd : a ∣ small g := Nat.dvd_factorial ha
    (ha'.trans (Nat.le_self_pow (by norm_num) _))
  unfold auxDef_9642
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact ht

theorem aux_lem_20751 (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g + 1) : AuxNs2916 (2 * g + k) (aux_decl_49 hF hP g t x k) := by
  induction k with
  | zero =>
    refine ⟨?_, fun n hn => ?_⟩
    · simp [aux_decl_49, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne (by push_cast at hn ⊢; omega)
  | succ k ih =>
    exact (of_laurent_coprime_lem hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
      (aux_eq_lem_10553 ht (by omega) (by omega)) (ih (by omega)) (aux_lem_21079 _ _ _)).1

theorem aux_lem_28718 (hF : auxDef_6098) (hP : mvpolyLaurentCoeffDef_2) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g) :
    auxDef_10224 (2 * g + k) (2 * g + k + 1) (aux_decl_49 hF hP g t x k) (aux_decl_49 hF hP g t x (k + 1))
      (mvpolyLaurentCoprimeDef hF (2 * g + k) (2 * g + k + 1) (aux_decl_49 hF hP g t x k)
        (laurentFinsetSumDef_3 (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))) := by
  exact (of_laurent_coprime_lem hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
    (aux_eq_lem_10553 ht (by omega) (by omega)) (aux_lem_20751 hF hP x hg ht (by omega))
    (aux_lem_21079 _ _ _)).2

theorem eq_of_laurent_lem_15 {g j : ℕ} (b : ℕ → R⸨X⸩) (hj : j ≤ 4 * g + 1) : laurentCoeffSumDef_2 g b j = b j := by
  rw [laurentCoeffSumDef_2]
  simp only [show g = 0 ∨ j ≤ 4 * g + 1 from Or.inr hj, ↓reduceIte]

theorem finset_coeff_eq_of_laurent_lem_2 {g j : ℕ} (b : ℕ → R⸨X⸩) (hg : 0 < g) (hj : 4 * g + 1 < j) :
    laurentCoeffSumDef_2 g b j = b (2 * g) * laurentCoeffSumDef_2 g b (j - 2 * g) - ∑ l ∈ Finset.range j,
      (b (2 * g) * laurentCoeffSumDef_2 g b (j - 2 * g)).coeff (-(l : ℤ)) • laurentCoeffSumDef_2 g b l := by
  rw [laurentCoeffSumDef_2]
  simp only [show ¬(g = 0 ∨ j ≤ 4 * g + 1) by omega, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => (b (2 * g) * laurentCoeffSumDef_2 g b (j - 2 * g)).coeff (-(l : ℤ)) •
    laurentCoeffSumDef_2 g b l) j

end Basic

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs3
