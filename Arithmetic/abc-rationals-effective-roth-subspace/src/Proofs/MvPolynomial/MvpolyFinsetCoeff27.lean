import Proofs.NumberField.NumberFieldPlacePoly39
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
namespace aux_sym_4781.AuxNs2405.Choice
open MvPolynomial Finset

def auxDef_7197 {k r : ℕ} (f : Fin k → Fin (r + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem aux_injective_lem_62 (k r : ℕ) : Function.Injective (auxDef_7197 (k := k) (r := r)) := by
  intro f g h
  funext i
  have := congrArg (fun s : Fin k →₀ ℕ => s i) h
  simp [auxDef_7197] at this
  exact Fin.ext this

def mvpolyFinsetSumDef_8 (k r : ℕ) (B : ℤ) : Finset (MvPolynomial (Fin k) ℤ) :=
  (Fintype.piFinset fun _ : Fin k → Fin (r + 1) => Icc (-B) B).image fun c => ∑ f,
      monomial (auxDef_7197 f) (c f)

theorem aux_le_lem_8949 (k r : ℕ) (B : ℤ) : #(mvpolyFinsetSumDef_8 k r B) ≤ #(Icc (-B) B) ^ ((r + 1) ^ k) := by
  unfold mvpolyFinsetSumDef_8
  refine card_image_le.trans ?_
  simp

theorem mem_of_mvpoly_coeff_lem {k r : ℕ} {B : ℤ} {P : MvPolynomial (Fin k) ℤ} (hP : P.totalDegree ≤ r)
    (hc : ∀ a, |P.coeff a| ≤ B) : P ∈ mvpolyFinsetSumDef_8 k r B := by
  classical
  unfold mvpolyFinsetSumDef_8
  refine mem_image.2 ⟨fun f => P.coeff (auxDef_7197 f), Fintype.mem_piFinset.2 fun f =>
      mem_Icc.2 (abs_le.1 (hc _)), ?_⟩
  have hsub : P.support ⊆ univ.image (auxDef_7197 (k := k) (r := r)) := by
    intro s hs
    have hle : ∀ i, s i < r + 1 := fun i =>
      Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree P i)).trans hP)
    refine mem_image.2 ⟨fun i => ⟨s i, hle i⟩, mem_univ _, ?_⟩
    ext i
    simp [auxDef_7197]
  show ∑ f, monomial (auxDef_7197 f) (P.coeff (auxDef_7197 f)) = P
  calc ∑ f, monomial (auxDef_7197 f) (P.coeff (auxDef_7197 f))
      = ∑ s ∈ univ.image (auxDef_7197 (k := k) (r := r)), monomial s (P.coeff s) :=
        (sum_image (f := fun s => monomial s (P.coeff s)) fun f _ g _ h =>
            aux_injective_lem_62 k r h).symm
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
        (sum_subset hsub fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = P := P.as_sum.symm

end aux_sym_4781.AuxNs2405.Choice
