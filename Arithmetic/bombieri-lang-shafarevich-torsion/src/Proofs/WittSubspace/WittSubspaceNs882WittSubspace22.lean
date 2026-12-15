module
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def wittSubspaceDef_22 (l : ι) (i : ℕ) (h : i < dep l) : ConvexMeasureNs106 dep := ⟨(l, i), h⟩

theorem coeff_lt_lem_30 {u v : ConvexMeasureNs106 dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem witt_coeff_eq_lem_34 {l : ι} {i : ℕ} (h : i < dep l) : (threeSiteGhzOrWittVar p dep K l).coeff i = X (wittSubspaceDef_22 l i h) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, h, dite_true]
  rfl

theorem witt_coeff_le_lem_6 (v : ConvexMeasureNs106 dep) : (threeSiteGhzOrWittVar p dep K v.1.1).coeff v.1.2 = X v :=
  witt_coeff_eq_lem_34 v.2

variable [Fact p.Prime]

theorem witt_coeff_eq_lem_42 (v : ConvexMeasureNs106 dep) :
    core_arithmetic_eq_of_prime_lem_4 p dep K (X v) =
      (WittVector.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K v.1.1) +
        threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem witt_coeff_iff_lem_8 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882
