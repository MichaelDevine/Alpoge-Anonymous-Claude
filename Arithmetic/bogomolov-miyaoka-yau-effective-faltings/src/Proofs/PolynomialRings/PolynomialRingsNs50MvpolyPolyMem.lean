import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs1078Sum536
import Proofs.MatrixLinear.MatrixLinearNs958MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs1696Sum192
import Proofs.MatrixLinear.PolynomialRingsNs1992LinearAlgebraMatrixLinearLinear

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

open PolynomialRingsNs1078



private theorem mvpoly_poly_mem_lem_140 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem mvpoly_poly_eq_lem_1940 {L T : Type} [Field L] [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, mvpoly_poly_mem_lem_140 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, mvpoly_poly_mem_lem_140 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have core_arithmetic_eq_lem_15176 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, core_arithmetic_eq_lem_15176]
  have core_arithmetic_eq_lem_15176 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, core_arithmetic_eq_lem_15176]
  rfl

theorem polynomial_rings_eq_lem_3890 : IsCoreArithmeticEqPred1780 := by
  intro hS hSR h_eq_hyp_8192 R _ _ g C hg h_step_hyp_47216 hC
  set N := (4 * g + 2) ^ 4 with h_step_hyp_57466
  have hunit : ∀ k : ℕ, 0 < k → k ≤ N → IsUnit (k : R) := by
    intro k hk h_le_hyp_13218
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_le_hyp_13218
    have h : IsUnit ((small g : ℕ) : R) := h_step_hyp_47216
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_le_hyp_7400 : 4 * g + 1 ≤ N := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hu : IsUnit ((4 * g + 1 : ℕ) : R) := hunit _ (by omega) h_le_hyp_7400
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin (N + 1)) (u : Fin (4 * g) → Fin (N + 1)),
      ∃ F, IsMvpolyPolySuppEqZeroPred (4 * g + 1) (4 * g) (sumDef_536 C t) (sumDef_198 C u) F := fun t u =>
    (hS.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (polynomial_rings_prop_lem_1852 hC t)
      (polynomial_rings_prop_lem_1296 hC u)).2.2.2 g C inferInstance hC (polynomial_rings_mem_lem_130 t) (coeff_sum_eq_zero_lem_22 u)
  choose F hF using hrel
  set D : (Fin (4 * g + 1) → Fin (N + 1)) × (Fin (4 * g) → Fin (N + 1)) → R⸨X⸩ := fun l =>
    (↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![sumDef_536 C l.1, sumDef_198 C l.2] (MvPolynomial.pderiv 1 (F l.1 l.2))
    with h_step_hyp_8568
  have hD : ∀ l, D l ∈ C.ring := fun l =>
    core_arithmetic_mem_lem_1086 _ _ (mvpoly_poly_mem_lem_140 _ (polynomial_rings_mem_lem_130 l.1) (coeff_sum_eq_zero_lem_22 l.2) _)
  have hm := mvpoly_poly_deriv_prop_lem (by omega) hu (polynomial_rings_prop_lem_1852 hC 0) (polynomial_rings_prop_lem_1296 hC 0) (hF 0 0)
  obtain ⟨r, δ, hδ⟩ := PolynomialRingsNs1992.ideal_iff_lem_80 hC D hD (0, 0) hm
  refine ⟨r, δ, fun L _ _ ρ => ?_⟩
  have hC' := BaseChange.artin_galois_prop_lem_444 ρ hC
  have h_ne_zero_hyp_354 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit (ρ ((j - i : ℕ) : R)) := (hunit _ (by omega) (by omega)).map ρ
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have : Algebra.FiniteType L (C.map ρ).ring := by
    refine (Subalgebra.fg_iff_finiteType (C.map ρ).ring).1 ⟨((Set.finite_Iic (4 * g + 1)).image (C.map ρ).f).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, ← MatrixLinearNs2618.matrix_linear_eq_lem_11596 hC']
  have hF' : ∀ t u, IsMvpolyPolySuppEqZeroPred (4 * g + 1) (4 * g) (sumDef_536 (C.map ρ) t) (sumDef_198 (C.map ρ) u)
      (MvPolynomial.map ρ (F t u)) := fun t u => by
    rw [← polynomial_rings_eq_lem_3454, ← polynomial_rings_eq_lem_2216]
    exact mvpoly_poly_prop_lem_234 ρ (hF t u)
  rw [hδ L ρ, MatrixLinearNs958.matrix_linear_exists_of_ideal_lem_14 (L := L),
    MatrixLinearNs1696.matrix_linear_exists_of_mvpoly_poly_lem_64 hSR h_eq_hyp_8192 hC' hg h_ne_zero_hyp_354 h_le_hyp_7400 _ hF']
  refine forall_congr' fun χ => ?_
  have h_step_hyp_16166 : ∀ l, (D l).map ρ = ρ (↑hu.unit⁻¹ : R) • MvPolynomial.aeval
      ![sumDef_536 (C.map ρ) l.1, sumDef_198 (C.map ρ) l.2] (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    rw [h_step_hyp_8568, BaseChange.matrix_linear_eq_lem_216, mvpoly_poly_eq_lem_1952, polynomial_rings_eq_lem_3454, polynomial_rings_eq_lem_2216, MvPolynomial.pderiv_map]
  have key : ∀ l, χ ⟨(D l).map ρ, BaseChange.matrix_linear_mem_lem_2406 ρ (hD l)⟩ = ρ (↑hu.unit⁻¹ : R) *
      MvPolynomial.eval ![χ ⟨sumDef_536 (C.map ρ) l.1, polynomial_rings_mem_lem_130 l.1⟩, χ ⟨sumDef_198 (C.map ρ) l.2, coeff_sum_eq_zero_lem_22 l.2⟩]
        (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    have hmem := mvpoly_poly_mem_lem_140 (C.map ρ).ring (polynomial_rings_mem_lem_130 l.1) (coeff_sum_eq_zero_lem_22 l.2)
      (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2)))
    have h1 : (⟨(D l).map ρ, BaseChange.matrix_linear_mem_lem_2406 ρ (hD l)⟩ : (C.map ρ).ring) =
        algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      change (D l).map ρ = (algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ : (C.map ρ).ring).1
      rw [h_step_hyp_16166 l, polynomial_rings_eq_lem_646]
      rfl
    rw [h1, map_mul, AlgHom.commutes, mvpoly_poly_eq_lem_1940]
    rfl
  have coeff_ne_zero_of_val_lem : ρ (↑hu.unit⁻¹ : R) ≠ 0 := ((Units.isUnit _).map ρ).ne_zero
  simp only [key, ne_eq, mul_eq_zero, coeff_ne_zero_of_val_lem, false_or, Prod.exists]

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
