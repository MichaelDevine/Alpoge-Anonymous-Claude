module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_570 {E Ω ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    (W : ι → Ω) (artinGaloisDef_1172 : ι → E) (hspec : PolynomialRingsNs808 E W artinGaloisDef_1172) {M : ℕ}
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 M h → aeval artinGaloisDef_1172 h = 0 → aeval W h = 0) (j : ι)
    (hj : Exceptional M fun _ : Unit => artinGaloisDef_1172 j) : W j = algebraMap E Ω (artinGaloisDef_1172 j) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hj
  have h1 : aeval W (rename (fun _ : Unit => j) H) = 0 :=
    hrel _ (h_step_hyp_60686.rename _) (by rw [aeval_rename]; exact h_step_hyp_24646)
  rw [aeval_rename] at h1
  have hint : IsIntegral E (W j) := by
    refine IsAlgebraic.isIntegral (not_not.1 fun matrix_linear_mem_lem_1702 => h_ne_zero_hyp_280 ?_)
    have hind : AlgebraicIndependent E fun _ : Unit => W j := algebraicIndependent_unique_type_iff.2 matrix_linear_mem_lem_1702
    have h2 : aeval (fun _ : Unit => W j) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h1
    have h3 := algebraicIndependent_iff.1 hind _ h2
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h3, map_zero])
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  have h2 := hspec (X j - C c) (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
  rw [← hc, h2]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent.specialise θ q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem polynomial_rings_prop_lem_318 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (h : PolynomialRingsNs808 S.E ξ w) : S.ω.IsAbelianHeightsEqZeroPred8 o w := by
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have := h (X o - 1) (by rw [map_sub, aeval_X, map_one, ho.2.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have e : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (x : Fin (S.r + 1) → L),
        aeval x (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i)) = aeval x (S.ρ i) := fun x =>
      aeval_map_algebraMap _ _ _
    have := h _ (by rw [e, ho.2.2 i])
    rwa [e] at this

theorem bij_abs_eq_lem (S : MatrixLinearNs708) (σ : S.E ≃ₐ[S.k] S.E) (j : ℕ) : S.arithmeticAction σ ^ j = S.arithmeticAction (σ ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, S.core_arithmetic_eq_lem_248]
  | succ j ih => rw [pow_succ, ih, pow_succ, S.core_arithmetic_eq_lem_24950]

theorem artin_galois_eq_lem_6828 (S : MatrixLinearNs708) (σ : S.E ≃ₐ[S.k] S.E) {x : S.G.CoreArithmeticNs62 S.E} {w : Fin (S.r + 1) → S.E} (h : x.ConvexMeasureNs74 w) :
    (S.arithmeticAction σ x).ConvexMeasureNs74 fun l => σ (w l) :=
  S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) h

theorem artin_galois_eq_lem_9176 (S : MatrixLinearNs708) (σ : S.E ≃ₐ[S.k] S.E) {o : Fin (S.r + 1)} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o w) : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => σ (w l) := by
  refine ⟨ho.1, show σ (w o) = 1 by rw [ho.2.1, map_one], fun i => ?_⟩
  rw [← AlgHom.coe_ofClass σ, ← MvPolynomial.comp_aeval_apply]
  exact (congrArg σ (ho.2.2 i)).trans (map_zero σ)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_366 (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) {Ω₁ ι : Type} [Field Ω₁]
    [Algebra S.k Ω₁] (W : ι → Ω₁) (artinGaloisDef_1172 : ι → S.E) {M : ℕ} (h_le_hyp_15442 : 2 + g ≤ M)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 M h → aeval artinGaloisDef_1172 h = 0 → aeval W h = 0) (h_step_hyp_3510 : ι)
    (h_step_hyp_17696 : W h_step_hyp_3510 = algebraMap S.k Ω₁ θ) (h_log_le_hyp_912 : artinGaloisDef_1172 h_step_hyp_3510 = algebraMap S.k S.E θ) (artinGaloisDef_450 : Fin (S.r + 1) → ι)
    {o : Fin (S.r + 1)} (ho : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => artinGaloisDef_1172 (artinGaloisDef_450 l)) : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => W (artinGaloisDef_450 l) := by
  obtain ⟨_, ⟨-, -, -, -, -, -, h_le_hyp_10892, -⟩, -⟩ := hS
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have h1 : artinGaloisDef_1172 (artinGaloisDef_450 o) = 1 := ho.2.1
    have h := hrel (X (artinGaloisDef_450 o) - 1) (((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 _)).mono (by omega))
      (by rw [map_sub, aeval_X, map_one, h1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  · obtain ⟨q, hq, h_step_hyp_14030⟩ := h_le_hyp_10892 i
    let f : Option (Fin (S.r + 1)) → ι := fun o' => o'.elim h_step_hyp_3510 artinGaloisDef_450
    have e : ∀ {L : Type} [Field L] [Algebra S.k L] (v : ι → L), v h_step_hyp_3510 = algebraMap S.k L θ →
        aeval v (rename f q) = aeval (fun l => v (artinGaloisDef_450 l)) (S.ρ i) := by
      intro L _ _ v core_arithmetic_eq_lem_15176
      rw [aeval_rename, ← h_step_hyp_14030, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
      refine congrArg (fun y => aeval y q) (funext fun o' => ?_)
      cases o' <;> simp [f, core_arithmetic_eq_lem_15176]
    have h := hrel (rename f q) ((hq.rename f).mono (by omega)) (by rw [e artinGaloisDef_1172 h_log_le_hyp_912, ho.2.2 i])
    rwa [e W h_step_hyp_17696] at h

end Corollaries.LogCotangent.MatrixLinearNs1844
