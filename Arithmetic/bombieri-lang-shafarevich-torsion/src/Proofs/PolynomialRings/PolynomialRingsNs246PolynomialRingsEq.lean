module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.PolynomialRings.PolynomialRingsNs504MvpolyPolyEq
public import Proofs.PolynomialRings.PolynomialRingsNs1806Sized2
public import Proofs.PolynomialRings.AbelianHeightsStateNsSuppCoeffMem

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806

namespace PolynomialRingsNs2260

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1118 {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      mvpolyPolyDef_1352 c t θ W := by
  unfold mvpolyPolyDef_1352
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [abelianHeightsDef_36]) (fun i => ?_)
  cases i <;> simp [abelianHeightsDef_36]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_990 {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : PolynomialRingsNs1488 b F) :
    Sized2 b b F := h

end PolynomialRingsNs2260

open PolynomialRingsNs2260 in
theorem mvpoly_poly_eq_lem_816 : IsPolynomialRingsEqPred506 := by
  intro _ γ ι s b W D P hW h_step_hyp_44912 h_step_hyp_52604 hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with h_step_hyp_50552
  have hW' : W'.Monic := hW.map _
  have IsPolyCoeffNatDegLePred6 : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := (D * P) ^ W'.natDegree %ₘ W' with hF
  have h_step_hyp_21570 : Sized2 b b W' := by
    refine ⟨natDegree_map_le.trans h_step_hyp_44912.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities.AbelianHeightsStateNs.PolynomialRingsNs1804.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hinj (h_step_hyp_44912.2 k)
  have hsF : Sized2 b ((b + 2) ^ 4) F := by
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_874 (polynomial_rings_prop_of_mvpoly_poly_lem_990 h_step_hyp_52604) (polynomial_rings_prop_of_mvpoly_poly_lem_990 hPb)
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_146 h1 W'.natDegree
    have hd : W'.natDegree ≤ b := IsPolyCoeffNatDegLePred6 ▸ h_step_hyp_44912.1
    have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_464 hW' h_step_hyp_21570 h2
    refine polynomial_rings_prop_lem_1226 h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have matrix_linear_eq_lem_9940 : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := PolynomialRingsNs504.MvpolyPolyMvpolyStruct20 F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← PolynomialRingsNs60.NatDegMvpolyPolyStruct (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, polynomial_rings_eq_of_mvpoly_poly_lem_1118]
  have hmul : mvpolyPolyDef_1352 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      mvpolyPolyDef_1352 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        mvpolyPolyDef_1352 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [mvpolyPolyDef_1352, eval₂_mul]
  rw [hmul]
  constructor
  · intro h h_prod_ne_zero_hyp_6
    by_cases hD : mvpolyPolyDef_1352 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h h_prod_ne_zero_hyp_6 hD, mul_zero]
  · intro h h_prod_ne_zero_hyp_6 hD
    exact (mul_eq_zero.mp (h h_prod_ne_zero_hyp_6)).resolve_left hD

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
