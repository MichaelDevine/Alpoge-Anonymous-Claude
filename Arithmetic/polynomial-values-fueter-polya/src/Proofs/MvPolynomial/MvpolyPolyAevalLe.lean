module
public import Proofs.MvPolynomial.MvpolyIdealExp

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open MvPolynomial aux_sym_5167.AuxNs6785.AuxNs66

namespace AuxNs5651

theorem poly_le_lem_107 {f g : Polynomial ℚ} (hf : 0 ≤ f.leadingCoeff)
    (hg : 0 ≤ g.leadingCoeff) :
    (f + g).natDegree = max f.natDegree g.natDegree ∧ 0 ≤ (f + g).leadingCoeff := by
  rcases eq_or_ne f 0 with rfl | aux_sym_706
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hg0
  · simpa using hf
  have hf' : 0 < f.leadingCoeff := lt_of_le_of_ne hf (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 aux_sym_706))
  have hg' : 0 < g.leadingCoeff := lt_of_le_of_ne hg (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hg0))
  rcases lt_trichotomy f.natDegree g.natDegree with h | h | h
  · refine ⟨by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h, max_eq_right h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h)]
    exact hg
  · have aux_sym_8036 : f.leadingCoeff + g.leadingCoeff ≠ 0 := (add_pos hf' hg').ne'
    have aux_sym_8921 : f.degree = g.degree := by
      rw [Polynomial.degree_eq_natDegree aux_sym_706, Polynomial.degree_eq_natDegree hg0, h]
    refine ⟨?_, ?_⟩
    · have hsum := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero aux_sym_8036
      rw [aux_sym_8921, max_self] at hsum
      rw [Polynomial.natDegree_eq_of_degree_eq hsum, h, max_self]
    · rw [Polynomial.leadingCoeff_add_of_degree_eq aux_sym_8921 aux_sym_8036]
      exact (add_pos hf' hg').le
  · refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h, max_eq_left h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree h)]
    exact hf

theorem poly_le_lem_92 (f : Polynomial ℚ) :
    (f ^ 2).natDegree = 2 * f.natDegree ∧ 0 ≤ (f ^ 2).leadingCoeff := by
  refine ⟨Polynomial.natDegree_pow f 2, ?_⟩
  rw [Polynomial.leadingCoeff_pow]
  exact sq_nonneg _

theorem poly_eq_zero_lem_13 {u : Fin 3 → Polynomial ℚ} {a : ℚ}
    (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = Polynomial.C a) (i : Fin 3) : (u i).natDegree = 0 := by
  obtain ⟨d0, aux_sym_7933⟩ := poly_le_lem_92 (u 0)
  obtain ⟨d1, l1⟩ := poly_le_lem_92 (u 1)
  obtain ⟨d2, aux_sym_1247⟩ := poly_le_lem_92 (u 2)
  obtain ⟨aux_sym_7647, h_step_18443⟩ := poly_le_lem_107 aux_sym_7933 l1
  obtain ⟨h_step_38674, -⟩ := poly_le_lem_107 h_step_18443 aux_sym_1247
  rw [h, Polynomial.natDegree_C, aux_sym_7647, d0, d1, d2] at h_step_38674
  fin_cases i <;> simp <;> omega

theorem poly_aeval_of_mvpoly_lem_9 (p : Fin (2 + 10) → Polynomial ℚ) (z : Fin 4 → ℚ)
    (f : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval p (rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) f)) =
      aeval (Sum.elim (fun j => Polynomial.C (z j)) (fun l => p (finSumFinEquiv l))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n h =>
    simp only [map_mul, h]
    congr 1
    cases n <;> simp

end AuxNs5651

theorem aux_lem_28917 : AuxNs5651 := by
  rintro c m x₀ H y ⟨p, ⟨i, hi⟩, -, hF⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 2 ⊕ Fin 10 → Polynomial ℚ, p = fun i => q (finSumFinEquiv.symm i) :=
    ⟨fun l => p (finSumFinEquiv l), by simp⟩
  have heq : ∀ k, aeval (Sum.elim (fun j => Polynomial.C (auxDef_7766 m x₀ j)) q) (mvpolyDef_341 c k) = 0 := by
    intro k
    have h := hF _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    rw [AuxNs5651.poly_aeval_of_mvpoly_lem_9] at h
    simpa using h
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  have h4 := heq 4
  have h5 := heq 5
  have aux_sym_10106 := heq 6
  have h7 := heq 7
  have h_step_21241 := heq 8
  have h_step_256 := heq 9
  simp [mvpolyDef_341, auxDef_7766] at h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
  have hu : ∀ j, (q (auxDef_4054 c j)).natDegree = 0 :=
    AuxNs5651.poly_eq_zero_lem_13 (u := fun j => q (auxDef_4054 c j)) (a := m)
      (by rw [map_natCast]; linear_combination h0)
  choose a ha using fun j => Polynomial.natDegree_eq_zero.1 (hu j)
  have ha0 := ha 0
  have aux_sym_4153 := ha 1
  have aux_sym_2090 := ha 2
  have hc : ∀ l, ∃ b : ℚ, Polynomial.C b = q l := by
    rintro (l | k)
    · fin_cases c <;> fin_cases l <;> simp [auxDef_4054] at ha0 aux_sym_4153 aux_sym_2090 ⊢ <;>
        first | exact ⟨_, ha0⟩ | exact ⟨_, aux_sym_4153⟩ | exact ⟨_, aux_sym_2090⟩
    · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.isValue]
      · fin_cases c <;> simp [auxDef_4054] at ha0 aux_sym_4153 aux_sym_2090 ⊢ <;>
          first | exact ⟨_, ha0⟩ | exact ⟨_, aux_sym_4153⟩ | exact ⟨_, aux_sym_2090⟩
      · exact ⟨a 0 - x₀ 0, by simp only [map_sub, map_intCast]; linear_combination ha 0 - h1⟩
      · exact ⟨a 1 - x₀ 1, by simp only [map_sub, map_intCast]; linear_combination ha 1 - h2⟩
      · exact ⟨a 2 - x₀ 2, by simp only [map_sub, map_intCast]; linear_combination ha 2 - h3⟩
      · exact ⟨a 0 + 1, by simp only [map_add, map_one]; linear_combination ha 0 - h4⟩
      · exact ⟨a 1 + 1, by simp only [map_add, map_one]; linear_combination ha 1 - h5⟩
      · exact ⟨a 2 + 1, by simp only [map_add, map_one]; linear_combination ha 2 - aux_sym_10106⟩
      · exact ⟨a 0 - x₀ 0 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 0 - h7⟩
      · exact ⟨a 1 - x₀ 1 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 1 - h_step_21241⟩
      · exact ⟨a 2 - x₀ 2 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 2 - h_step_256⟩
  obtain ⟨b, hb⟩ := hc (finSumFinEquiv.symm i)
  simp only [← hb, Polynomial.natDegree_C] at hi
  exact lt_irrefl 0 hi

end aux_sym_5167.AuxNs6785.AuxNs6869
