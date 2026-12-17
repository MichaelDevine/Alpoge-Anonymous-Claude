import Proofs.NumberField.NumberFieldMvpolyMatrix103

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs8

open MvPolynomial

namespace AuxNs493

theorem eq_of_mvpoly_lem_271 {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {m E : ℕ}
    (hf : f.IsHomogeneous m) (h_step_38414 : m ≤ E) (h : MvPolynomial σ R) :
    homogeneousComponent E (h * f) = homogeneousComponent (E - m) h * f := by
  have key : ∀ j, homogeneousComponent E (homogeneousComponent j h * f) =
      if j = E - m then homogeneousComponent j h * f else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j h).mul hf))]
    split_ifs <;> first | rfl | omega
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, map_sum]
  simp_rw [key, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at hmem
    omega

theorem mem_of_mvpoly_lem_27 {R : Type*} [CommSemiring R] {q D : ℕ} {h : MvPolynomial (Fin q) R}
    {μ : Fin q →₀ ℕ} (hμ : μ ∈ (homogeneousComponent D h).support) : μ ∈ auxDef_1897 q D := by
  rw [mem_support_iff, coeff_homogeneousComponent] at hμ
  have aux_sym_8921 : μ.degree = D := by
    by_contra aux_sym_8036
    simp [aux_sym_8036] at hμ
  simp only [auxDef_1897, Finset.mem_map, Equiv.coe_toEmbedding, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨μ, by rw [← Finsupp.degree_eq_sum]; exact aux_sym_8921, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem mem_of_mvpoly_lem_8 {F ι : Type*} [Field F] {q : ℕ} (D : ℕ) (f : ι → MvPolynomial (Fin q) F)
    (h : MvPolynomial (Fin q) F) (a : ι) :
    homogeneousComponent D h * f a ∈
      Submodule.span F (Set.range fun p : auxDef_1897 q D × ι => monomial p.1.1 1 * f p.2) := by
  rw [as_sum (homogeneousComponent D h), Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have aux_sym_2955 : monomial μ ((homogeneousComponent D h).coeff μ) * f a =
      (homogeneousComponent D h).coeff μ • (monomial μ 1 * f a) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [aux_sym_2955]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨μ, mem_of_mvpoly_lem_27 hμ⟩, a), rfl⟩)

theorem aux_le_lem_495 {q : ℕ} (m : ℕ) (hq : 0 < q) : m ≤ auxDef_743 q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  unfold auxDef_743
  omega

end AuxNs493

open AuxNs493 in
theorem aux_lem_24519 : AuxNs493 := by
  intro hN q m ι F _ _ _ f hq hf aux_sym_6647 g hg
  have : Infinite F := CharZero.infinite F
  obtain ⟨h, hsum⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN q m ι F f hf aux_sym_6647 g hg)
  have h_step_5022 : g = homogeneousComponent (auxDef_743 q m) g := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hg)]
    simp
  rw [h_step_5022, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [eq_of_mvpoly_lem_271 (hf a) (aux_le_lem_495 m hq)]
  exact mem_of_mvpoly_lem_8 _ f (h a) a

end aux_sym_5167.AuxNs409.AuxNs8
