module
public import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
open MvPolynomial WittJetPolynomials

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def IsPolynomialRingsLePred (u : ConvexMeasureNs106 dep) : Set (ConvexMeasureNs106 dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def sumDef_32 (u : ConvexMeasureNs106 dep) : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep := core_arithmetic_eq_of_prime_lem_4 p dep K (X u) - C (X u) - X u

theorem mvpoly_poly_supp_mem_lem_20 {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin (Set.mem_image_of_mem X ht)

theorem witt_subspace_mem_lem_276 (u : ConvexMeasureNs106 dep) (A : Subring (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep))
    (hw : ∀ t ∈ IsPolynomialRingsLePred u, C (X t) ∈ A) (he : ∀ t ∈ IsPolynomialRingsLePred u, X t ∈ A) : sumDef_32 p K u ∈ A := by
  have key := core_arithmetic_mem_lem_842 A u.1.2 (b := threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 K dep) u.1.1)
    (a := WittVector.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K u.1.1))
    (fun i hi => by rw [WittVector.map_coeff, witt_coeff_eq_lem_34 (hi.trans u.2)]; exact hw _ ⟨rfl, hi⟩)
    (fun i hi => by rw [witt_coeff_eq_lem_34 (hi.trans u.2)]; exact he _ ⟨rfl, hi⟩)
  simpa only [sumDef_32, witt_coeff_eq_lem_42, WittVector.map_coeff, witt_coeff_le_lem_6] using key

theorem coeff_eq_zero_lem_84 {u v : ConvexMeasureNs106 dep} (core_arithmetic_eq_lem_15176 : v ∉ IsPolynomialRingsLePred u) :
    (sumDef_32 p K u).coeff (Finsupp.single v 1) = 0 := by
  have hs := witt_subspace_mem_lem_276 (p := p) u (supported (CoreArithmeticNs16 K dep) (IsPolynomialRingsLePred u)).toSubring
    (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => mvpoly_poly_supp_mem_lem_20 ht
  rw [Subalgebra.mem_toSubring, mem_supported] at hs
  by_contra h0
  exact core_arithmetic_eq_lem_15176 (hs ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem supp_coeff_mem_lem_8 (u : ConvexMeasureNs106 dep) (I : CombinatoricsGraphNs4 dep) :
    (sumDef_32 p K u).coeff I ∈ supported K (IsPolynomialRingsLePred u) := by
  obtain ⟨Q, hQ⟩ : sumDef_32 p K u ∈ (MvPolynomial.map (σ := ConvexMeasureNs106 dep)
      (supported K (IsPolynomialRingsLePred u)).val.toRingHom).range :=
    witt_subspace_mem_lem_276 u _ (fun t ht => ⟨C ⟨X t, mvpoly_poly_supp_mem_lem_20 ht⟩, by simp⟩) fun t _ =>
      ⟨X t, by simp⟩
  rw [← hQ, coeff_map]; exact (Q.coeff I).2

theorem coeff_eq_lem_612 [DecidableEq ι] (u v : ConvexMeasureNs106 dep) :
    (core_arithmetic_eq_of_prime_lem_4 p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (sumDef_32 p K u).coeff (Finsupp.single v 1) := by
  rw [sumDef_32, coeff_sub, coeff_sub, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, coeff_X]
  by_cases h : u = v <;> simp [h, Finsupp.single_left_inj one_ne_zero]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
