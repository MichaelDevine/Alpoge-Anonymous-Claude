import Proofs.PolynomialRings.PolynomialRingsNs1370PolynomialRingsExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem)
variable {κ : Type} [Field κ]

theorem artin_galois_prop_lem_154 (Ω : Type) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] [Algebra (MatrixLinearNs718 κ) Ω] [IsScalarTower κ (MatrixLinearNs718 κ) Ω]
    [Algebra.IsAlgebraic (MatrixLinearNs718 κ) Ω] [IsAlgClosed κ] [CharZero κ] (core_arithmetic_eq_of_prime_lem_4 : PrimeBijStruct) (convexMeasureDef_234 : IsFinrankExistsPred154) {f : ArtinGaloisNs82 κ 2} (d2 : 2 ≤ f.d)
    {A B : MatrixLinearNs2040 κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (core_arithmetic_eq_lem_19620 : Transcendental κ (matrix_linear_exists_lem A B))
    (al : IsAlgebraic κ⟮algebraMap (MatrixLinearNs718 κ) Ω (matrix_linear_exists_lem A B)⟯ (algebraMap (MatrixLinearNs718 κ) Ω (matrix_linear_exists_lem (f.pull A) (f.pull B)))) : MatrixLinearNs278 f := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 + 1) → Ω, ∀ P : MatrixLinearNs2040 κ 2, aeval x P = algebraMap (MatrixLinearNs718 κ) Ω (algebraMap (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ) P) :=
    ⟨_, fun P => (AlgHom.congr_fun (aeval_unique ((IsScalarTower.toAlgHom κ (MatrixLinearNs718 κ) Ω).comp
      (IsScalarTower.toAlgHom κ (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ)))) P).symm⟩
  have ind : AlgebraicIndependent κ x := algebraicIndependent_iff_injective_aeval.2 fun a b h =>
    IsFractionRing.injective (MatrixLinearNs2040 κ 2) (MatrixLinearNs718 κ) ((algebraMap (MatrixLinearNs718 κ) Ω).injective ((hx a).symm.trans (h.trans (hx b))))
  have IsMatrixLinearLePred76 : ∀ P : MatrixLinearNs2040 κ 2, aeval x P ∈ adjoin κ (Set.range x) := fun P => algebra_adjoin_le_adjoin κ _ (by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have coreArithmeticDef_2492 : ∀ b : MatrixLinearNs718 κ, algebraMap (MatrixLinearNs718 κ) Ω b ∈ adjoin κ (Set.range x) := fun b => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := MatrixLinearNs2040 κ 2) b
    rw [map_div₀, ← hx, ← hx]; exact div_mem (IsMatrixLinearLePred76 P) (IsMatrixLinearLePred76 Q)
  have alg : ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := MatrixLinearNs718 κ) a).ringHom_of_comp_eq
      ((algebraMap (MatrixLinearNs718 κ) Ω).codRestrict (adjoin κ (Set.range x)) coreArithmeticDef_2492) (RingHom.id Ω) (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨φ, -, hφ⟩ := core_arithmetic_eq_of_prime_lem_4.2 κ Ω f d2 x ind alg
  have eg : ∀ A B : MatrixLinearNs2040 κ 2, algebraMap (MatrixLinearNs718 κ) Ω (matrix_linear_exists_lem A B) = aeval x A / aeval x B := fun A B => by
    rw [hx, hx]; exact map_div₀ _ _ _
  have mu : algebraMap (MatrixLinearNs718 κ) Ω (matrix_linear_exists_lem A B) ∈ adjoin κ (linear_recurrence_le_lem x) := by rw [eg]; exact polynomial_rings_mem_lem_222 hA hB (ind.ne_zero 0)
  have h1 := (hφ 1).app
  rw [f.matrix_linear_eq_lem_90] at h1
  have hp : ∀ A : MatrixLinearNs2040 κ 2, (φ ^ 1) (aeval x A) = aeval x (f.pull A) := fun A => by
    rw [comp_aeval_apply, ArtinGaloisNs82.matrix_linear_eq_lem_7390]; exact congrArg (aeval · A) (funext h1)
  refine convexMeasureDef_234 κ Ω f d2 1 x (φ ^ 1) (algebraMap (MatrixLinearNs718 κ) Ω (matrix_linear_exists_lem A B)) one_pos ⟨hφ 1, isAlgebraic_algebraMap (⟨_, mu⟩ : adjoin κ (linear_recurrence_le_lem x)),
    (transcendental_algebraMap_iff (algebraMap (MatrixLinearNs718 κ) Ω).injective).2 core_arithmetic_eq_lem_19620, ?_⟩ mu
  have e : (φ ^ 1) (algebraMap (MatrixLinearNs718 κ) Ω (matrix_linear_exists_lem A B)) = algebraMap (MatrixLinearNs718 κ) Ω (matrix_linear_exists_lem (f.pull A) (f.pull B)) := by
    rw [eg, eg, map_div₀, hp, hp]
  rw [e]; exact al

end ArtinGaloisNs2890.PolynomialRingsNs1370
