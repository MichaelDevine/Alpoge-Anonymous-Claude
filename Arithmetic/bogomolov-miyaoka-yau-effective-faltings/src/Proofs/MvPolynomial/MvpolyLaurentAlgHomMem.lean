import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2
import Proofs.Derivation.DerivationMvpolyLaurent
import Proofs.Submodule.SubmoduleIdealRingHomIff
import Proofs.MvPolynomial.MvpolyLaurentSubmodule
import Proofs.LaurentSeries.LaurentMatrixDet

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open DerivationMvpolyNs17



private theorem aeval_mem_of_mvpoly_lem_29 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem mvpoly_aeval_of_alg_hom_lem_2 {L T : Type} [Field L] [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, aeval_mem_of_mvpoly_lem_29 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, aeval_mem_of_mvpoly_lem_29 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have aux_sym_6589 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, aux_sym_6589]
  have aux_sym_6589 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, aux_sym_6589]
  rfl

theorem aux_lem_17486 : auxDef_8243 := by
  intro hS hSR h_step_46992 R _ _ g C hg h_step_41736 hC
  set N := (4 * g + 2) ^ 4 with h_step_50861
  have hunit : ∀ k : ℕ, 0 < k → k ≤ N → IsUnit (k : R) := by
    intro k hk h_step_47642
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_step_47642
    have h : IsUnit ((small g : ℕ) : R) := h_step_41736
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_step_26496 : 4 * g + 1 ≤ N := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hu : IsUnit ((4 * g + 1 : ℕ) : R) := hunit _ (by omega) h_step_26496
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin (N + 1)) (u : Fin (4 * g) → Fin (N + 1)),
      ∃ F, auxDef_10224 (4 * g + 1) (4 * g) (laurentSumDef C t) (aux_decl_601 C u) F := fun t u =>
    (hS.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (aux_lem_30817 hC t)
      (aux_lem_21078 hC u)).2.2.2 g C inferInstance hC (aux_mem_lem_564 t) (aux_mem_lem_1728 u)
  choose F hF using hrel
  set D : (Fin (4 * g + 1) → Fin (N + 1)) × (Fin (4 * g) → Fin (N + 1)) → R⸨X⸩ := fun l =>
    (↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![laurentSumDef C l.1, aux_decl_601 C l.2] (MvPolynomial.pderiv 1 (F l.1 l.2))
    with h_step_7547
  have hD : ∀ l, D l ∈ C.ring := fun l =>
    mem_of_laurent_subalgebra_lem_7 _ _ (aeval_mem_of_mvpoly_lem_29 _ (aux_mem_lem_564 l.1) (aux_mem_lem_1728 l.2) _)
  have hm := mvpoly_aeval_of_laurent_lem (by omega) hu (aux_lem_30817 hC 0) (aux_lem_21078 hC 0) (hF 0 0)
  obtain ⟨r, δ, hδ⟩ := aux_sym_9444.ideal_ring_hom_iff_of_laurent_lem hC D hD (0, 0) hm
  refine ⟨r, δ, fun L _ _ ρ => ?_⟩
  have hC' := BaseChange.of_ring_hom_lem_37 ρ hC
  have h_step_10567 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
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
    rw [Set.Finite.coe_toFinset, ← LaurentSubmoduleNs5.aux_eq_lem_13697 hC']
  have hF' : ∀ t u, auxDef_10224 (4 * g + 1) (4 * g) (laurentSumDef (C.map ρ) t) (aux_decl_601 (C.map ρ) u)
      (MvPolynomial.map ρ (F t u)) := fun t u => by
    rw [← eq_of_ring_hom_lem_224, ← eq_of_ring_hom_lem_152]
    exact of_mvpoly_laurent_lem_8 ρ (hF t u)
  rw [hδ L ρ, SubmoduleIdealNs2.ideal_alg_hom_iff_lem_5 (L := L),
    MvpolyLaurentNs12.mvpoly_alg_hom_iff_lem_8 hSR h_step_46992 hC' hg h_step_10567 h_step_26496 _ hF']
  refine forall_congr' fun χ => ?_
  have h_step_14250 : ∀ l, (D l).map ρ = ρ (↑hu.unit⁻¹ : R) • MvPolynomial.aeval
      ![laurentSumDef (C.map ρ) l.1, aux_decl_601 (C.map ρ) l.2] (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    rw [h_step_7547, BaseChange.aux_eq_lem_256, mvpoly_aeval_eq_of_ring_hom_lem_10, eq_of_ring_hom_lem_224, eq_of_ring_hom_lem_152, MvPolynomial.pderiv_map]
  have key : ∀ l, χ ⟨(D l).map ρ, BaseChange.mem_of_laurent_ring_hom_lem_4 ρ (hD l)⟩ = ρ (↑hu.unit⁻¹ : R) *
      MvPolynomial.eval ![χ ⟨laurentSumDef (C.map ρ) l.1, aux_mem_lem_564 l.1⟩, χ ⟨aux_decl_601 (C.map ρ) l.2, aux_mem_lem_1728 l.2⟩]
        (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    have hmem := aeval_mem_of_mvpoly_lem_29 (C.map ρ).ring (aux_mem_lem_564 l.1) (aux_mem_lem_1728 l.2)
      (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2)))
    have h1 : (⟨(D l).map ρ, BaseChange.mem_of_laurent_ring_hom_lem_4 ρ (hD l)⟩ : (C.map ρ).ring) =
        algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      change (D l).map ρ = (algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ : (C.map ρ).ring).1
      rw [h_step_14250 l, laurent_alg_hom_eq_lem_5]
      rfl
    rw [h1, map_mul, AlgHom.commutes, mvpoly_aeval_of_alg_hom_lem_2]
    rfl
  have aux_sym_8036 : ρ (↑hu.unit⁻¹ : R) ≠ 0 := ((Units.isUnit _).map ρ).ne_zero
  simp only [key, ne_eq, mul_eq_zero, aux_sym_8036, false_or, Prod.exists]

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
