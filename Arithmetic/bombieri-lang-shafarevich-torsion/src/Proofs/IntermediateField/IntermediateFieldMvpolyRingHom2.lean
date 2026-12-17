import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial IntermediateField AuxNs
open aux_sym_10583 (aux_sym_138)
variable {κ : Type} [Field κ]

theorem of_alg_hom_lem_16 (Ω : Type) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] [Algebra (aux_sym_2504 κ) Ω] [IsScalarTower κ (aux_sym_2504 κ) Ω]
    [Algebra.IsAlgebraic (aux_sym_2504 κ) Ω] [IsAlgClosed κ] [CharZero κ] (aux_sym_1175 : algHomPrimeDef_11) (aux_sym_2918 : auxDef_12057) {f : aux_sym_328 κ 2} (d2 : 2 ≤ f.d)
    {A B : aux_sym_7951 κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (aux_sym_8463 : Transcendental κ (aux_sym_53 A B))
    (al : IsAlgebraic κ⟮algebraMap (aux_sym_2504 κ) Ω (aux_sym_53 A B)⟯ (algebraMap (aux_sym_2504 κ) Ω (aux_sym_53 (f.pull A) (f.pull B)))) : AuxNs848 f := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 + 1) → Ω, ∀ P : aux_sym_7951 κ 2, aeval x P = algebraMap (aux_sym_2504 κ) Ω (algebraMap (aux_sym_7951 κ 2) (aux_sym_2504 κ) P) :=
    ⟨_, fun P => (AlgHom.congr_fun (aeval_unique ((IsScalarTower.toAlgHom κ (aux_sym_2504 κ) Ω).comp
      (IsScalarTower.toAlgHom κ (aux_sym_7951 κ 2) (aux_sym_2504 κ)))) P).symm⟩
  have ind : AlgebraicIndependent κ x := algebraicIndependent_iff_injective_aeval.2 fun a b h =>
    IsFractionRing.injective (aux_sym_7951 κ 2) (aux_sym_2504 κ) ((algebraMap (aux_sym_2504 κ) Ω).injective ((hx a).symm.trans (h.trans (hx b))))
  have aux_sym_4537 : ∀ P : aux_sym_7951 κ 2, aeval x P ∈ adjoin κ (Set.range x) := fun P => algebra_adjoin_le_adjoin κ _ (by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have aux_sym_9404 : ∀ b : aux_sym_2504 κ, algebraMap (aux_sym_2504 κ) Ω b ∈ adjoin κ (Set.range x) := fun b => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_7951 κ 2) b
    rw [map_div₀, ← hx, ← hx]; exact div_mem (aux_sym_4537 P) (aux_sym_4537 Q)
  have alg : ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := aux_sym_2504 κ) a).ringHom_of_comp_eq
      ((algebraMap (aux_sym_2504 κ) Ω).codRestrict (adjoin κ (Set.range x)) aux_sym_9404) (RingHom.id Ω) (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨φ, -, hφ⟩ := aux_sym_1175.2 κ Ω f d2 x ind alg
  have eg : ∀ A B : aux_sym_7951 κ 2, algebraMap (aux_sym_2504 κ) Ω (aux_sym_53 A B) = aeval x A / aeval x B := fun A B => by
    rw [hx, hx]; exact map_div₀ _ _ _
  have mu : algebraMap (aux_sym_2504 κ) Ω (aux_sym_53 A B) ∈ adjoin κ (aux_sym_138 x) := by rw [eg]; exact aeval_mem_lem_9 hA hB (ind.ne_zero 0)
  have h1 := (hφ 1).app
  rw [f.aux_eq_lem_114] at h1
  have hp : ∀ A : aux_sym_7951 κ 2, (φ ^ 1) (aeval x A) = aeval x (f.pull A) := fun A => by
    rw [comp_aeval_apply, aux_sym_328.aeval_eq_lem_87]; exact congrArg (aeval · A) (funext h1)
  refine aux_sym_2918 κ Ω f d2 1 x (φ ^ 1) (algebraMap (aux_sym_2504 κ) Ω (aux_sym_53 A B)) one_pos ⟨hφ 1, isAlgebraic_algebraMap (⟨_, mu⟩ : adjoin κ (aux_sym_138 x)),
    (transcendental_algebraMap_iff (algebraMap (aux_sym_2504 κ) Ω).injective).2 aux_sym_8463, ?_⟩ mu
  have e : (φ ^ 1) (algebraMap (aux_sym_2504 κ) Ω (aux_sym_53 A B)) = algebraMap (aux_sym_2504 κ) Ω (aux_sym_53 (f.pull A) (f.pull B)) := by
    rw [eg, eg, map_div₀, hp, hp]
  rw [e]; exact al

end aux_sym_10004.AuxNs3998
