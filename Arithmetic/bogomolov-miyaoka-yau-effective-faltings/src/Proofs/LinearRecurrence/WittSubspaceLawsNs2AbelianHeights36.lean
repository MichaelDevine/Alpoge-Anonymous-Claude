import Proofs.LinearRecurrence.WittSubspaceLawsNs2MvpolyPolySeparable
import Proofs.CoreArithmetic.WittSubspaceLawsNs2CoreArithmeticMem

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2)

def abelianHeightsDef_36 {P : Type} (S : Subalgebra ℂ (P → ℂ)) (p : P) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom

theorem linear_recurrence_exists_lem_20 (polynomial_rings_iff_lem_218 : IsContMatrixAbsExistsPred2) {g : ℕ} {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs) (i : Fin g) : IsConvexMeasureLePred C i ∈ forms C.ring :=
  ((polynomial_rings_iff_lem_218 g C hC).2.1 _).2 (by simp [(polynomial_rings_iff_lem_218 g C hC).1])

theorem submodule_exists_lem_74 (e : IsMvpolyPolyDegLtPred4) (polynomial_rings_iff_lem_218 : IsContMatrixAbsExistsPred2) (du : ArtinGaloisNs52) {g : ℕ} (hg : 0 < g) {P : Type}
    (S : Subalgebra ℂ (P → ℂ)) {G : Finset ℕ} {C : P → CoreArithmeticNs2430 ℂ g}
    (hC : ∀ p, (C p).CoreArithmeticModelNs ∧ (C p).PolynomialRingsNs74 ∧ (C p).card_le_of_prime_lem_16 = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S) :
    ∃ (u : P → Plane (2 * g) (4 * g - 1)) (E : S[X]) (Q : Fin g → S[X]) (N : Fin g → Fin (2 * g) → S[X]),
      (∀ i, (fun p => (u p).1 i) ∈ S) ∧ ∀ p, ∃ (φ f : (C p).ring) (a : Fin g → (C p).ring) (D : ℂ[X]),
        MatrixLinearNs1476 φ f (u p) ∧ (∀ i, MatrixLinearCommNs φ (a i) D (IsConvexMeasureLePred (C p) i)) ∧ (∃ T, E.eval₂ (abelianHeightsDef_36 S p) T ≠ 0) ∧
        ∀ T, E.eval₂ (abelianHeightsDef_36 S p) T ≠ 0 → ((u p).F T).Separable ∧ ∀ i, (Q i).eval₂ (abelianHeightsDef_36 S p) T ≠ 0 ∧
          ∀ w ∈ matrix_linear_nonempty_lem_12 φ T, (∑ j, (N i j).eval₂ (abelianHeightsDef_36 S p) T * w f ^ (j : ℕ)) / (Q i).eval₂ (abelianHeightsDef_36 S p) T =
            w (a i) / D.eval T := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, 0, 0, 0, fun _ => hS _, fun p => isEmptyElim p⟩
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, hu₁, hu₂, -, hu⟩ := e.val_fld_3800 g (2 * g) (4 * g - 1) P S G C 0 0 hk le_rfl (by omega)
    (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc (fun _ => S.zero_mem) fun _ => S.zero_mem
  obtain ⟨C₀, hV, mvpoly_poly_coeff_eq_lem_106⟩ := e.family g P S G C (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc
  obtain rfl : C = fun p => C₀.map (abelianHeightsDef_36 S p) := funext fun p => (mvpoly_poly_coeff_eq_lem_106 p).symm
  let φ (p : P) : (C₀.map (abelianHeightsDef_36 S p)).ring := ⟨_, combinatorics_graph_le_lem_320 _ (2 * g)⟩
  let f (p : P) : (C₀.map (abelianHeightsDef_36 S p)).ring := ⟨_, combinatorics_graph_le_lem_320 _ (2 * g + 1)⟩
  have matrix_linear_eq_lem_8968 : ∀ p, MatrixLinearNs1476 (φ p) (f p) (u p) := fun p =>
    (hu p (φ p) (f p) (by simp [shift, φ]) (by simp [shift, f]) _).2 rfl
  let b : Fin (4 * g - 1) → S := fun i => ⟨_, hu₂ i⟩
  let D : S[X] := X ^ (4 * g - 1) + ∑ i, Polynomial.C (b i) * X ^ (i : ℕ)
  have hD : ∀ p, D.map (abelianHeightsDef_36 S p) = coeff_le_lem_2 (u p).2 := fun p => by
    simp only [D, coeff_le_lem_2, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rfl
  have hA := fun p => e.val_fld_2382.1 g _ (hC p).1
  have hrep : ∀ i p, ∃ a, MatrixLinearCommNs (φ p) a (D.map (abelianHeightsDef_36 S p)) (IsConvexMeasureLePred (C₀.map (abelianHeightsDef_36 S p)) i) := fun i p =>
    ((du _ g _ (φ p) (f p) _ (hA p) hk (matrix_linear_eq_lem_8968 p).1 (matrix_linear_eq_lem_8968 p).2.1).1 (linear_recurrence_exists_lem_20 polynomial_rings_iff_lem_218 (hC p).1 i).2).1 _
      (hD p ▸ (matrix_linear_eq_lem_8968 p).2.2.2)
  choose a ha using hrep
  have hunit : IsUnit ((2 * g : ℕ) : S) := by
    rw [← map_natCast (algebraMap ℂ S)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hk.ne')).map _
  have hinj : ∀ r, (∀ p, abelianHeightsDef_36 S p r = 0) → r = 0 := fun r hr => Subtype.ext (_root_.funext hr)
  choose a₀ hmem hlift using fun i => core_arithmetic_exists_lem_434 e.val_fld_2524 hinj hV hunit D i φ (a i) (fun p => (hC p).2.1.1) (ha i)
  obtain ⟨c, -, hF⟩ := e.val_fld_5672 g (2 * g) (4 * g - 1) hk
  choose I Q N hQ using fun i => hF S C₀ _ _ (fun _ => a₀ i) hV (combinatorics_graph_le_lem_320 _ _) (combinatorics_graph_le_lem_320 _ _)
    (combinatorics_graph_eq_lem_5658 e.val_fld_2524 hV le_rfl) (combinatorics_graph_eq_lem_5658 e.val_fld_2524 hV (Nat.le_succ _)) fun _ => hmem i
  obtain ⟨E, hE⟩ := mvpoly_poly_separable_iff_lem hk fun i => (⟨_, hu₁ i⟩ : S)
  refine ⟨u, E * D, fun i => Q i * D, fun i => N i ⟨0, hk⟩, hu₁, fun p => ?_⟩
  obtain ⟨hsep, IsPolyCoeffNatDegLePred6⟩ := (e.val_fld_3280 _ g _ (φ p) (f p) (hA p) hk (matrix_linear_eq_lem_8968 p).1 (matrix_linear_eq_lem_8968 p).2.1).2.2.2 _ (u p) (matrix_linear_eq_lem_8968 p).2.2.1
  have h_exp_le_hyp_114 := fun T => hE (abelianHeightsDef_36 S p) _ (u p) T rfl (IsPolyCoeffNatDegLePred6 T).2.1
  refine ⟨φ p, f p, fun i => a i p, _, matrix_linear_eq_lem_8968 p, fun i => ha i p, ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := (hsep.and
      ((coeff_le_lem_2 (u p).2).finite_setOfPred_isRoot (deg_nat_deg_eq_lem_16 _).ne_zero).compl_mem_cofinite).exists
    refine ⟨T, ?_⟩
    rw [eval₂_mul, ← eval_map (p := D), hD]
    exact mul_ne_zero ((h_exp_le_hyp_114 T).2 hT) hT'
  · rw [eval₂_mul, mul_ne_zero_iff, h_exp_le_hyp_114] at hT
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨-, h0, hw⟩ := hQ i (abelianHeightsDef_36 S p) (φ p) (f p) (fun _ => a i p) (u p) rfl rfl (fun _ => hlift i p) (matrix_linear_eq_lem_8968 p) T hT.1
    rw [eval₂_mul]
    refine ⟨mul_ne_zero h0 hT.2, fun w hw' => ?_⟩
    rw [← hw w hw', mul_div_mul_left _ _ h0, eval_map]

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
