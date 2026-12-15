module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2970

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1044 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_556 {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (w : σ → A)
    (q : MvPolynomial σ ℤ) : aeval (fun l => g (w l)) q = g (aeval w q) :=
  polynomial_rings_eq_of_mvpoly_poly_lem_1044 g.toIntAlgHom w q

theorem polynomial_rings_prop_of_mvpoly_poly_lem_808 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) (ξ : Fin (S.r + 1) → Ω) (hP : P.ConvexMeasureNs74 ξ)
    (O : ValuationSubring Ω) (hE : ∀ c, algebraMap S.E Ω c ∈ O) (hξ : IntegralAt S.ω.Λ O ξ) {N : ℕ}
    (s : Fin N → S.G.CoreArithmeticNs62 S.E) (h_eq_hyp_7248 : Fin (S.r + 1)) (q : MvPolynomial (Fin (S.r + 1)) ℤ)
    (hcov : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.CoreArithmeticNs62 M),
      ∃ j, ∀ τ, ∃ x, (X - S.const M (S.arithmeticAction τ (s j))).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0) :
    ∃ j, ∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction τ (s j))).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
      (aeval x q)⁻¹ ∈ O := by
  classical
  let f : S.E →+* O := (algebraMap S.E Ω).codRestrict O hE
  let π : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra S.k O := (f.comp (algebraMap S.k S.E)).toAlgebra
  letI : Algebra S.E (IsLocalRing.ResidueField O) := (π.comp f).toAlgebra
  letI : Algebra S.k (IsLocalRing.ResidueField O) := ((π.comp f).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E (IsLocalRing.ResidueField O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : O →ₐ[S.k] Ω :=
    { O.subtype with commutes' := fun c => (IsScalarTower.algebraMap_apply S.k S.E Ω c).symm }
  let φ : O →ₐ[S.k] IsLocalRing.ResidueField O := { π with commutes' := fun _ => rfl }
  obtain ⟨o, h_step_hyp_7720, h_step_hyp_59752, h_mem_hyp_2202⟩ := hξ
  let a : Fin (S.r + 1) → O := fun l => ⟨ξ l / ξ o, h_mem_hyp_2202 l⟩
  have hPa : P.ConvexMeasureNs74 fun l => i (a l) := by
    have h := hP.smul (inv_ne_zero h_step_hyp_59752)
    have he : (fun l => i (a l)) = (ξ o)⁻¹ • ξ := funext fun l => by
      show ξ l / ξ o = (ξ o)⁻¹ * ξ l
      rw [div_eq_inv_mul]
    rw [he]
    exact h
  have hao : a o = 1 := Subtype.ext (div_self h_step_hyp_59752)
  obtain ⟨X, hX⟩ : ∃ X : S.G.CoreArithmeticNs62 (IsLocalRing.ResidueField O), X.ConvexMeasureNs74 fun l => φ (a l) := by
    refine PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous (fun t => ?_) ⟨o, h_step_hyp_7720, by show φ (a o) ≠ 0; rw [hao, map_one]; exact one_ne_zero⟩
    have h0 := hPa.mvpoly_poly_iff_lem_6 S.homogeneous t
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1044 i a] at h0
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1044 φ a, (map_eq_zero_iff i Subtype.val_injective).1 h0, map_zero]
  obtain ⟨j, hj⟩ := hcov (IsLocalRing.ResidueField O) X
  refine ⟨j, fun τ => ?_⟩
  obtain ⟨x', hx', h_step_hyp_49888, h_mem_hyp_3724⟩ := hj τ
  obtain ⟨o', y, -, hy⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (S.arithmeticAction τ (s j))
  have h_mem_hyp_2760 : (S.const Ω (S.arithmeticAction τ (s j))).ConvexMeasureNs74 fun l => i (f (y l)) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hy
  have h_step_hyp_10622 : (S.const (IsLocalRing.ResidueField O) (S.arithmeticAction τ (s j))).ConvexMeasureNs74 fun l => φ (f (y l)) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E (IsLocalRing.ResidueField O)) hy
  obtain ⟨z, h_mem_hyp_2812, h_step_hyp_58938⟩ := S.G.polynomial_rings_eq_of_inj_lem_20 i Subtype.val_injective φ a (fun l => f (y l)) hPa h_mem_hyp_2760 hX h_step_hyp_10622
  obtain ⟨u, hu, hzu⟩ := hx'.artin_galois_ne_zero_lem_280 h_step_hyp_58938
  have h_log_height_finrank_le_hyp : ∀ l, π (z l) = u * x' l := fun l => congrFun hzu l
  have h_coeff_ne_hyp : π (z h_eq_hyp_7248) = u := by rw [h_log_height_finrank_le_hyp, h_step_hyp_49888, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : O, z h_eq_hyp_7248 * b = 1 :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h_coeff_ne_hyp]; exact hu)).exists_right_inv
  have h_ne_zero_hyp_180 : (b : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one (congrArg Subtype.val hb)
  have hπ : ∀ l, π (z l * b) = x' l := fun l => by
    have h1 : u * π b = 1 := by rw [← h_coeff_ne_hyp, ← map_mul, hb, map_one]
    rw [map_mul, h_log_height_finrank_le_hyp]
    linear_combination x' l * h1
  obtain ⟨c, hc⟩ : ∃ c : O, aeval (fun l => z l * b) q * c = 1 := by
    refine ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_).exists_right_inv
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_556 π]
    simp only [hπ]
    exact h_mem_hyp_3724
  have h_mem_hyp_2236 : ((aeval (fun l => z l * b) q : O) : Ω) * (c : Ω) = 1 := congrArg Subtype.val hc
  have hx : aeval (fun l => i (z l * b)) q = ((aeval (fun l => z l * b) q : O) : Ω) :=
    polynomial_rings_eq_of_mvpoly_poly_lem_556 (algebraMap O Ω) _ q
  refine ⟨fun l => i (z l * b), ?_, ?_, ?_, fun l => (z l * b).2, ?_⟩
  · have h := h_mem_hyp_2812.smul h_ne_zero_hyp_180
    have he : (fun l => i (z l * b)) = (b : Ω) • fun l => i (z l) := funext fun l => by
      show (z l : Ω) * b = (b : Ω) * z l
      ring
    rw [he]
    exact h
  · show ((z h_eq_hyp_7248 * b : O) : Ω) = 1
    rw [hb]
    rfl
  · rw [hx]
    exact left_ne_zero_of_mul_eq_one h_mem_hyp_2236
  · rw [hx, inv_eq_of_mul_eq_one_right h_mem_hyp_2236]
    exact c.2

end ArtinGaloisNs2970

end Corollaries.LogCotangent
