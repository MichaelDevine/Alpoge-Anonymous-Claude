module
public import Proofs.NumberField.NumberFieldFinrankLogLt2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157

variable {Ω : Type*} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)

def AuxNs2579 : Subring (∀ o, F o) where
  carrier := {x | ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o)}
  zero_mem' := ⟨0, fun o => by simp⟩
  one_mem' := ⟨0, fun o => by simp⟩
  neg_mem' := fun ⟨C, h⟩ => ⟨C, fun o => by simpa using h o⟩
  mul_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun o =>
    (aux_sym_8418 (x o) (y o)).trans (by linarith [h o, h' o])⟩
  add_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨Real.log 2 + C + C', fun o =>
    (aux_le_lem_992 (x o) (y o)).trans (by
      have := mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) (Real.log_nonneg one_le_two)
      linarith [h o, h' o])⟩

namespace AuxNs2579

variable {F H}

def aux_sym_42 (o : Ω) : AuxNs2579 F H →+* F o := (Pi.evalRingHom F o).comp (AuxNs2579 F H).subtype

@[simp] theorem aux_eq_lem_5229 (o : Ω) (x : AuxNs2579 F H) : aux_sym_42 o x = x.1 o := rfl

theorem aux_iff_lem_47 {x : ∀ o, F o} : x ∈ AuxNs2579 F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o) := Iff.rfl

theorem aux_iff_lem_697 (hH : ∀ o, 1 ≤ H o) {x : ∀ o, F o} :
    x ∈ AuxNs2579 F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * H o := by
  rw [aux_iff_lem_47]
  exact exists_congr fun C => forall_congr' fun o => by rw [max_eq_right (hH o)]

theorem aux_mem_lem_26 {x : ∀ o, F o} (C : ℝ) (hC : 0 ≤ C) (h : ∀ o, ht (x o) ≤ C * (H o + 1)) :
    x ∈ AuxNs2579 F H :=
  aux_iff_lem_47.mpr ⟨2 * C, fun o => (h o).trans <| by
    nlinarith [le_max_left 1 (H o), le_max_right 1 (H o)]⟩

theorem aux_lem_242 {x : ∀ o, F o} (hx : x ∈ AuxNs2579 F H) : (fun o => (x o)⁻¹) ∈ AuxNs2579 F H := by
  obtain ⟨C, hC⟩ := aux_iff_lem_47.mp hx
  exact aux_iff_lem_47.mpr ⟨C, fun o => by simpa using hC o⟩

private theorem sum_le_of_finset_lem_85 {α : Type*} (s : Finset α) (C : α → ℝ) {i : α} (hi : i ∈ s) {m : ℝ}
    (hm : 0 ≤ m) : C i * m ≤ (∑ j ∈ s, max 0 (C j)) * m :=
  mul_le_mul_of_nonneg_right ((le_max_right 0 (C i)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) hi)) hm

private theorem sum_le_of_finset_lem_41 {α : Type*} (s : Finset α) (C : α → ℝ) : 0 ≤ ∑ j ∈ s, max 0 (C j) :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

private theorem le_of_finset_lem_132 {α : Type*} (s : Finset α) (x : α → ∀ o, F o)
    (hx : ∀ i ∈ s, x i ∈ AuxNs2579 F H) (h0 : ∀ i ∉ s, ∀ o, x i o = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht (x i o) ≤ C * max 1 (H o) := by
  classical
  choose! C hC using fun i hi => aux_iff_lem_47.mp (hx i hi)
  refine ⟨∑ j ∈ s, max 0 (C j), sum_le_of_finset_lem_41 s C, fun i o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  by_cases hi : i ∈ s
  · exact (hC i hi o).trans (sum_le_of_finset_lem_85 s C hi hM)
  · rw [h0 i hi o, aux_sym_2091]
    exact mul_nonneg (sum_le_of_finset_lem_41 s C) hM

theorem aux_sym_385 {α : Type*} [Finite α] (x : α → AuxNs2579 F H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((x i).1 o) ≤ C * max 1 (H o) := by
  obtain ⟨_⟩ := nonempty_fintype α
  exact le_of_finset_lem_132 Finset.univ (fun i => (x i).1) (fun i _ => (x i).2) (by simp)

theorem aux_lem_25495 {α : Type*} [Finite α] (x : α → AuxNs2579 F H) (c : Ω → α) :
    (fun o => (x (c o)).1 o) ∈ AuxNs2579 F H := by
  obtain ⟨C, -, hC⟩ := aux_sym_385 x
  exact aux_iff_lem_47.mpr ⟨C, fun o => hC (c o) o⟩

theorem aux_mem_lem_2311 {α : Type*} [Finite α] (x : α → AuxNs2579 F H) {y : ∀ o, F o}
    (h : ∀ o, y o = 0 ∨ ∃ i, y o = (x i).1 o) : y ∈ AuxNs2579 F H := by
  obtain ⟨C, aux_sym_9176, hC⟩ := aux_sym_385 x
  refine aux_iff_lem_47.mpr ⟨C, fun o => ?_⟩
  rcases h o with h | ⟨i, h⟩
  · rw [h, aux_sym_2091]
    exact mul_nonneg aux_sym_9176 (zero_le_one.trans (le_max_left _ _))
  · rw [h]
    exact hC i o

theorem aux_lem_297 (N : Ω → ℕ) (C : ℝ) (h : ∀ o, Real.log (N o) ≤ C * max 1 (H o)) :
    (fun o => (N o : F o)) ∈ AuxNs2579 F H :=
  aux_iff_lem_47.mpr ⟨C, fun o => (aux_sym_2843 (N o)).trans (h o)⟩

theorem aux_mem_lem_18 {Ω' : Type*} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o))
    {x : ∀ o, F o} (hx : x ∈ AuxNs2579 F H) :
    (fun o => x (φ o)) ∈ AuxNs2579 (fun o => F (φ o)) H' := by
  obtain ⟨C₀, hC₀⟩ := aux_iff_lem_47.mp hx
  refine aux_iff_lem_47.mpr ⟨max C₀ 0 * max 1 C, fun o => ?_⟩
  have hM : 1 ≤ max 1 (H' o) := le_max_left _ _
  have h1 : max 1 (H (φ o)) ≤ max 1 C * max 1 (H' o) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hM)
      ((hH o).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hM)))
  calc ht (x (φ o)) ≤ C₀ * max 1 (H (φ o)) := hC₀ (φ o)
    _ ≤ max C₀ 0 * max 1 (H (φ o)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (le_max_left _ _))
    _ ≤ max C₀ 0 * (max 1 C * max 1 (H' o)) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C₀ 0 * max 1 C * max 1 (H' o) := (mul_assoc _ _ _).symm

theorem aux_lem_6329 (P : ∀ o, Polynomial (F o)) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hP : ∀ i, (fun o => (P o).coeff i) ∈ AuxNs2579 F H) :
    ∃ Q : Polynomial (AuxNs2579 F H), Q.natDegree ≤ D ∧ ∀ o, Q.map (aux_sym_42 o) = P o := by
  refine ⟨∑ i ∈ Finset.range (D + 1), Polynomial.monomial i ⟨_, hP i⟩,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), fun o => ?_⟩
  conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
  simp [Polynomial.map_sum]

theorem mvpoly_le_of_coeff_lem_4 {σ : Type*} [Finite σ] (P : ∀ o, MvPolynomial σ (F o)) (D : ℕ)
    (hD : ∀ o, (P o).totalDegree ≤ D) (hP : ∀ m, (fun o => (P o).coeff m) ∈ AuxNs2579 F H) :
    ∃ Q : MvPolynomial σ (AuxNs2579 F H), Q.totalDegree ≤ D ∧ ∀ o, Q.map (aux_sym_42 o) = P o := by
  classical
  set S := (Finsupp.finite_of_degree_le (σ := σ) D).toFinset
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m ⟨_, hP m⟩,
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), fun o => ?_⟩
  · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simpa [S, Finsupp.sum, Finsupp.degree_apply] using hm)
  · ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp fun hs => hm (by
        simpa [S, Finsupp.sum, Finsupp.degree_apply] using (MvPolynomial.le_totalDegree hs).trans (hD o))]
      simp

theorem poly_coeff_le_lem_73 (P : ∀ o, Polynomial (Polynomial (F o))) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hD' : ∀ o j, ((P o).coeff j).natDegree ≤ D)
    (hP : ∀ i j, (fun o => ((P o).coeff j).coeff i) ∈ AuxNs2579 F H) :
    ∃ Q : Polynomial (Polynomial (AuxNs2579 F H)), Q.natDegree ≤ D ∧ (∀ j, (Q.coeff j).natDegree ≤ D) ∧
      ∀ o, Q.map (Polynomial.mapRingHom (aux_sym_42 o)) = P o := by
  choose Q hQ hQP using fun j =>
    aux_lem_6329 (fun o => (P o).coeff j) D (fun o => hD' o j) (fun i => hP i j)
  refine ⟨∑ j ∈ Finset.range (D + 1), Polynomial.monomial j (Q j),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    fun j => ?_, fun o => ?_⟩
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs
    exacts [hQ j, by simp]
  · conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
    simp [Polynomial.map_sum, hQP]

theorem coeff_le_of_poly_lem_19 (Q : Polynomial (AuxNs2579 F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((Q.map (aux_sym_42 o)).coeff i) ≤ C * max 1 (H o) := by
  obtain ⟨C, aux_sym_9176, hC⟩ := le_of_finset_lem_132 Q.support (fun i => (Q.coeff i).1)
    (fun i _ => (Q.coeff i).2) (fun i hi o => by simp [Polynomial.notMem_support_iff.mp hi])
  exact ⟨C, aux_sym_9176, fun i o => by simpa using hC i o⟩

theorem coeff_le_of_mvpoly_lem_3 {σ : Type*} (Q : MvPolynomial σ (AuxNs2579 F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m o, ht ((Q.map (aux_sym_42 o)).coeff m) ≤ C * max 1 (H o) := by
  obtain ⟨C, aux_sym_9176, hC⟩ := le_of_finset_lem_132 Q.support (fun m => (Q.coeff m).1)
    (fun m _ => (Q.coeff m).2) (fun m hm o => by simp [MvPolynomial.notMem_support_iff.mp hm])
  exact ⟨C, aux_sym_9176, fun m o => by simpa [MvPolynomial.coeff_map] using hC m o⟩

theorem poly_coeff_le_lem_46 (Q : Polynomial (Polynomial (AuxNs2579 F H))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j o,
      ht (((Q.map (Polynomial.mapRingHom (aux_sym_42 o))).coeff j).coeff i) ≤ C * max 1 (H o) := by
  classical
  choose C aux_sym_9176 hC using fun j => coeff_le_of_poly_lem_19 (Q.coeff j)
  refine ⟨∑ j ∈ Q.support, max 0 (C j), sum_le_of_finset_lem_41 _ _, fun i j o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
  by_cases hj : j ∈ Q.support
  · exact (hC j i o).trans (sum_le_of_finset_lem_85 _ _ hj hM)
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.map_zero, Polynomial.coeff_zero, aux_sym_2091]
    exact mul_nonneg (sum_le_of_finset_lem_41 _ C) hM

end AuxNs2579

end aux_sym_5167.aux_sym_3096
