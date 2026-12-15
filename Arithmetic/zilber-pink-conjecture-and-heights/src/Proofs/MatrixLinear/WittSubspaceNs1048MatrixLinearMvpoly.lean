module
public import Proofs.MatrixLinear.WittSubspaceNs1048CoreArithmeticEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExistsPart2
import Proofs.WittSubspace.PolynomialRingsNs940PolynomialRingsMem

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K) in
def matrix_linear_prop_of_mvpoly_poly_lem_16 (v : Fin 3) : MvPolynomial (Fin 2) K := ![X 0, X 1, X 0 + X 1] v

private theorem polynomial_rings_iff_lem_338 (v : Fin 3) : (matrix_linear_prop_of_mvpoly_poly_lem_16 K v).IsHomogeneous 1 := by
  fin_cases v
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)

private theorem matrix_linear_eq_lem_11640 (G' : ℕ) : ((matrix_linear_prop_of_mvpoly_poly_lem_16 K 1 * matrix_linear_prop_of_mvpoly_poly_lem_16 K 2) ^ G').IsHomogeneous (2 * G') := by
  have h := ((polynomial_rings_iff_lem_338 (K := K) 1).mul (polynomial_rings_iff_lem_338 2)).pow G'
  rwa [one_add_one_eq_two] at h

theorem forms {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) {v : Fin 3}
    (core_arithmetic_eq_lem_15176 : v ≠ 0) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (matrix_linear_prop_of_mvpoly_poly_lem_16 K 1 * matrix_linear_prop_of_mvpoly_poly_lem_16 K 2) ^ G' = h * q₁ + matrix_linear_prop_of_mvpoly_poly_lem_16 K v ^ G * q₂ := by
  fin_cases v
  · exact absurd rfl core_arithmetic_eq_lem_15176
  · exact PolynomialRingsNs940.mvpoly_poly_eq_lem_262 h0 hh h1 h2
  · exact PolynomialRingsNs940.mvpoly_poly_eq_lem_1480 h0 hh h1 h2

variable (p K m) in
def coreArithmeticDef_2528 (G' : ℕ) : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)) := IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K ((matrix_linear_prop_of_mvpoly_poly_lem_16 K 1 * matrix_linear_prop_of_mvpoly_poly_lem_16 K 2) ^ G'))

theorem matrix_linear_mem_lem_916 (G' : ℕ) {ω : Fin 7 → ℝ} {τ : ℝ} (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) :
    coreArithmeticDef_2528 p K m G' ∈ IsSubmoduleAbsLePred p _ K ω (τ * (2 * G')) := by
  have h := PolynomialRingsNs940.witt_subspace_mem_of_mvpoly_poly_lem_26 (p := p) (m := m) (matrix_linear_eq_lem_11640 (K := K) G') h0 h1
  rwa [show ((2 * G' : ℕ) : ℝ) = 2 * G' by push_cast; ring] at h

theorem matrix_linear_ne_zero_lem_286 [CharP K p] (G' : ℕ) {z : Fin 7 → ℤ} (h1 : ¬ (p : ℤ) ∣ z 1) (h2 : ¬ (p : ℤ) ∣ z 0 + z 1) :
    ev K _ (wittDef_82 p K z) (coreArithmeticDef_2528 p K m G') ≠ 0 := by
  have matrix_linear_eq_lem_7668 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : (ev K _ (0 : ArtinGaloisNs1088 p (Fin 7) K)).comp ((mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K z)).comp ((IsCoreArithmeticEqPred10 p K m).comp (IsPolynomialRingsExistsPred102 p _ K))) =
      aeval fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, PolynomialRingsNs940.witt_subspace_eq_lem_3378,
      PolynomialRingsNs940.witt_subspace_eq_lem_3086, polynomial_rings_iff_lem_318, map_add, map_pow, constantCoeff_X, aeval_X, map_intCast,
      zero_pow matrix_linear_eq_lem_7668, add_zero]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K _ (wittDef_82 p K z) (coreArithmeticDef_2528 p K m G') =
      aeval (fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K)) ((matrix_linear_prop_of_mvpoly_poly_lem_16 K 1 * matrix_linear_prop_of_mvpoly_poly_lem_16 K 2) ^ G') := by
    rw [← key, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, witt_subspace_eq_lem_2376, ArtinGaloisNs1088.witt_eq_lem_34, add_zero]
    rfl
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  have matrix_linear_eq_lem_13028 : ((z 1 : ℤ) : K) ≠ 0 := fun h => h1 ((CharP.intCast_eq_zero_iff K p _).1 h)
  have hz2 : ((z 0 : ℤ) : K) + ((z 1 : ℤ) : K) ≠ 0 := fun h =>
    h2 ((CharP.intCast_eq_zero_iff K p _).1 (by push_cast; exact h))
  change aeval _ ((X 1 * (X 0 + X 1)) ^ G') ≠ 0
  simp only [map_pow, map_mul, map_add, aeval_X]
  exact pow_ne_zero _ (mul_ne_zero matrix_linear_eq_lem_13028 hz2)

theorem matrix_linear_prop_of_mvpoly_poly_lem_278 [CharP K p] {v : Fin 3} (core_arithmetic_eq_lem_15176 : v ≠ 0) {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0)
    (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') {𝒬 : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))}
    {μ θ g N : ℝ} (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ) (hμ : 𝒬 ≤ IsSubmoduleAbsLePred p _ K 1 μ)
    (hc : IsPolynomialRingsExistsPred102 p _ K h ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ IsSubmoduleAbsLePred p _ K 1 (δ : ℝ), x = P * A})
    {𝒦 : Submodule K (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)))}
    (hK : ∀ P ∈ 𝒬, ∀ R, R ∈ IsSubmoduleAbsLePred p _ K 1 (2 * G' + θ) → R ∈ IsSubmoduleAbsLtPred2 p _ K (wittSubspaceDef_564 {4, 5, 6}) θ →
      R ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {0, 1}) (4 * θ) → IsCoreArithmeticEqPred10 p K m P * R ∈ 𝒦)
    (hg : g + 3 * θ < G) (hN : μ + 2 * G' + θ ≤ N) {Q : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))} (hQ : Q ∈ IsSubmoduleAbsLtPred2 p _ K 1 θ) :
    coreArithmeticDef_2528 p K m G' * Q ∈ 𝒦 ⊔ (submodulePrimeDef_12 p K m v (3 * θ) ⊓ submoduleDef_258 p _ K N) ⊔ (IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 {6}) g ⊓ submoduleDef_258 p _ K N) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hf⟩ := forms h0 hh core_arithmetic_eq_lem_15176 h1 h2
  have hsplit : coreArithmeticDef_2528 p K m G' * Q =
      IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K h * IsPolynomialRingsExistsPred102 p _ K q₁) * Q + IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K (matrix_linear_prop_of_mvpoly_poly_lem_16 K v)) ^ G * (IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K q₂) * Q) := by
    rw [coreArithmeticDef_2528, hf, map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  ·
    have h_mem_hyp_4154 : IsPolynomialRingsExistsPred102 p _ K q₁ ∈ IsSubmoduleAbsLePred p (primeDef_54 2 (m + 1)) K 1 ((2 * G' - δ : ℕ) : ℝ) := by
      intro a ha
      exact le_of_eq (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hq₁ ha)
    have hcast : (δ : ℝ) + ((2 * G' - δ : ℕ) : ℝ) = 2 * G' := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hgen : ∀ x ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ IsSubmoduleAbsLePred p _ K 1 (δ : ℝ), x = P * A},
        IsCoreArithmeticEqPred10 p K m (x * IsPolynomialRingsExistsPred102 p _ K q₁) * Q ∈ 𝒦 ⊔ (submodulePrimeDef_12 p K m v (3 * θ) ⊓ submoduleDef_258 p _ K N) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, A, hA, rfl⟩ := hx
        have hA' : A * IsPolynomialRingsExistsPred102 p _ K q₁ ∈ IsSubmoduleAbsLePred p (primeDef_54 2 (m + 1)) K 1 (2 * G' : ℝ) := hcast ▸ witt_subspace_mem_lem_190 hA h_mem_hyp_4154
        rw [mul_assoc]
        exact PolynomialRingsNs940.witt_subspace_mem_of_submodule_lem_38 v (hμ hP) hA' (fun R hR₁ hR₂ h_le_hyp_12424 => hK P hP R hR₁ hR₂ h_le_hyp_12424) hN hQ
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_mul, map_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    exact Submodule.mem_sup_left (hgen _ hc)
  ·
    have h_step_hyp_41204 : IsCoreArithmeticEqPred10 p K m (IsPolynomialRingsExistsPred102 p _ K q₂) ∈ IsSubmoduleAbsLePred p _ K 1 ((1 : ℝ) * ((2 * G' - G : ℕ) : ℝ)) :=
      PolynomialRingsNs940.witt_subspace_mem_of_mvpoly_poly_lem_26 hq₂ le_rfl le_rfl
    have hW := witt_subspace_mem_lem_596 h_step_hyp_41204 hQ
    have h_log_le_hyp_542 : (G : ℝ) + (1 * ((2 * G' - G : ℕ) : ℝ) + θ) ≤ N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 := PolynomialRingsNs940.witt_subspace_mem_lem_226 (m := m) v hg h_log_le_hyp_542 hW
    exact SetLike.le_def.1 (sup_le_sup_right le_sup_right _) h3

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
