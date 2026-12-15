import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs1838DiffDerivEq

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_exists_lem_326 {A κ κ' : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (h : F.ArtinGaloisNs80 X θ 𝒯) (e : κ' ≃ κ) :
    ∃ h_step_hyp_59978, F.ArtinGaloisNs80 X (fun p i => θ p (e i)) h_step_hyp_59978 := by
  classical
  refine ⟨𝒯.image (Finset.map e.symm.toEmbedding), fun τ t z => h.ne τ t (funext fun k => by
    simpa using congrFun z (e.symm k)), fun τ t => ?_, fun x x0 ⟨T', t1, t2⟩ hr => ?_⟩
  · obtain ⟨T, a, b⟩ := h.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ t
    exact ⟨_, Finset.mem_image_of_mem _ a, by simpa using b⟩
  · obtain ⟨T, a, rfl⟩ := Finset.mem_image.1 t1
    obtain ⟨τ, t, s, s0, sum_eq_lem_1098⟩ := h.image (x ∘ e.symm) (fun z => x0 (funext fun i => by simpa using congrFun z (e i)))
      ⟨T, a, by simpa using t2⟩ fun k P p1 p2 => by
        rw [← eval_rename]
        refine hr k _ p1.rename_isHomogeneous fun τ t => ?_
        rw [eval_rename]; convert p2 τ t; ext i; simp
    exact ⟨τ, t, s, s0, funext fun i => by simpa using congrFun sum_eq_lem_1098 (e i)⟩
theorem sum_zmod_eq_lem {κ : Type} (k : ℕ) : ∀ β : κ →₀ ℕ, β.degree = k → ∃ j : Fin k → κ, β = ∑ l, Finsupp.single (j l) 1 := by
  classical
  induction k with
  | zero => exact fun β h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff β).1 h]; simp⟩
  | succ k ih =>
    intro β h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (fun z => by simp [z] at h : β ≠ 0)
    have e : β = Finsupp.single i 1 + (β - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm
    obtain ⟨j, hj⟩ := ih (β - Finsupp.single i 1) (by rw [e, map_add, Finsupp.degree_single] at h; omega)
    exact ⟨Fin.cons i j, by rw [Fin.sum_univ_succ, e, hj]; simp⟩
open OptimalSubvarieties in
theorem core_arithmetic_prop_of_matrix_norm_lem (val_fld_5106 : IsMatrixLinearIffPred6) {g r M : ℕ} {𝒯 h_step_hyp_59978} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) (finrankDef_12 : F.ArtinGaloisNs80 (absDef_574 g r) (co M) h_step_hyp_59978) :
    ∃ (D : TensorLiouvilleNs16 g r M ⊥) (e : Fin D.n ≃ tensorLiouvilleDef_74 g r M), (∀ i, (D.α i).degree = 1) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  let e := (Fintype.equivFin (tensorLiouvilleDef_74 g r M)).symm
  have s0 : ∀ S ∈ (⊥ : OptimalSubvarieties.Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  have em : ∀ x : tensorLiouvilleDef_74 g r M → ℂ, prod_eq_lem_2 (fun i => Finsupp.single (e i) 1) x = fun i => x (e i) := fun x => by
    ext i; simp [prod_eq_lem_2]
  obtain ⟨h_step_hyp_5426, m₁⟩ := matrix_linear_exists_lem_326 finrankDef_12 e
  refine ⟨⟨_, fun i => Finsupp.single (e i) 1, h_step_hyp_5426, s0, by simpa only [em] using m₁, fun T t T' t' => ?_,
    fun π i => ⟨e.symm (Prod.map id π (e i)), by simp⟩, fun i i' => ⟨by simp, fun S h => by
      simp [(Submodule.mem_bot ℚ).1 h]⟩, fun T t s hs => ?_⟩, e, fun i => by simp, fun T i => congrFun (em _) i⟩
  · rw [em, em, (((val_fld_5106 g r).2.2 T t).2.2.2.2.2 ⊥ s0).2.2.2]
    constructor
    · rintro ⟨s, s0, h⟩
      obtain ⟨γ, a, b⟩ := coreArithmeticDef_2492.sep T t T' t' ⟨s, s0, funext fun k => by simpa using congrFun h (e.symm k)⟩
      exact ⟨γ, a, T, ⟨0, zero_mem _, by simp [IsMatrixCoeffMatrixEqZeroPred]⟩, b⟩
    · rintro ⟨γ, a, _, ⟨S, h, rfl⟩, rfl⟩
      obtain rfl : S = 0 := by simpa [submoduleMatrixSubmoduleDef] using h
      obtain ⟨s, s0, h⟩ := ((coreArithmeticDef_2492.mem γ).1 a).2 T t
      exact ⟨s, s0, funext fun i => by simpa [IsMatrixCoeffMatrixEqZeroPred] using congrFun h (e i)⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, h₀⟩
    · exact ⟨0, 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    refine ⟨0, β₀.degree, by simp, fun β h => ?_⟩
    obtain ⟨j, hj⟩ := sum_zmod_eq_lem _ β (hs β h β₀ h₀).1
    exact ⟨fun l => e.symm (j l), by simpa using hj⟩

def matrixLinearDef_42 {g r : ℕ} (i : artinGaloisDef_1040 (g + r)) : ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) ((OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).symm i)
open OptimalSubvarieties in
theorem matrix_linear_eq_lem_2666 {g r : ℕ} (t c : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) (i j : artinGaloisDef_1040 (g + r)) :
    linearRecurrenceDef c a (v * (t • 1 : MatrixLinearNs1734 r ℚ)) ((t • 1 : MatrixLinearNs1734 r ℚ)ᵀ * S * (t • 1 : MatrixLinearNs1734 r ℚ)) i j = t ^ (matrixLinearDef_42 j - matrixLinearDef_42 i) * linearRecurrenceDef c a v S i j := by
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  simp only [linearRecurrenceDef, ArtinGaloisNs1838.diff_deriv_eq_lem_2, matrixLinearDef_42, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [sq, mul_assoc]
open OptimalSubvarieties in
theorem submodule_abs_exists_lem_66 (m1 : IsMatrixLinearIffPred110) (pu : IsMatrixLePred6) {g r : ℕ} {N ω : ℕ} (MatrixLinearNs996 : 0 < N) {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, IsTensorLiouvilleExistsPred10 A)
    (h : ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : AbelianHeightsNs14 (g + r) ℤ, B = combinatoricsGraphDef_32 Z ∧ ∀ i j, |Z i j| ≤ ω}) :
    ∀ A ∈ mvpoly_poly_coeff_ne_zero_lem ((N : ℚ) • 1 : MatrixLinearNs1734 r ℚ) 𝔥, A ∈ Submodule.span ℚ {B | B ∈ mvpoly_poly_coeff_ne_zero_lem ((N : ℚ) • 1 : MatrixLinearNs1734 r ℚ) 𝔥 ∧
      ∃ Z : AbelianHeightsNs14 (g + r) ℤ, B = combinatoricsGraphDef_32 Z ∧ ∀ i j, |Z i j| ≤ (N ^ 2 * ω : ℕ)} := by
  intro A hA
  obtain ⟨c, a, v, S, x, rfl⟩ := ((pu g r r _).2 𝔥 hp A).1 hA
  let Φ : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ :=
    { toFun := fun B => Matrix.of fun i j => (N : ℚ) ^ (matrixLinearDef_42 j - matrixLinearDef_42 i) * B i j
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp [mul_left_comm] }
  have e : ∀ c a v S, linearRecurrenceDef c a (v * ((N : ℚ) • 1 : MatrixLinearNs1734 r ℚ)) (((N : ℚ) • 1 : MatrixLinearNs1734 r ℚ)ᵀ * S * ((N : ℚ) • 1 : MatrixLinearNs1734 r ℚ)) =
    Φ (linearRecurrenceDef c a v S) := fun c a v S => Matrix.ext (matrix_linear_eq_lem_2666 _ c a v S)
  rw [e]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (h _ x))
  rintro B ⟨b, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩
  obtain ⟨c, a, v, S, -, -, y⟩ := (ArtinGaloisNs1838.polynomial_rings_ne_zero_lem_164 m1).1 (hp B b)
  refine Submodule.mem_comap.2 <| Submodule.subset_span ⟨((pu g r r _).2 𝔥 hp _).2 ⟨c, a, v, S, y ▸ b, by rw [e, ← y]⟩,
    Matrix.of fun i j => (N : ℤ) ^ (matrixLinearDef_42 j - matrixLinearDef_42 i) * Z i j, by ext; simp [Φ, matrix_linear_mem_lem_1776, combinatoricsGraphDef_32], fun i j => ?_⟩
  have : matrixLinearDef_42 j ≤ 2 := by unfold matrixLinearDef_42; rcases (matrix_linear_eq_lem_9940 g r).symm j with _ | _ | _ <;> simp
  rw [of_apply, abs_mul, abs_pow, Nat.abs_cast]
  push_cast
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast MatrixLinearNs996) (by omega)) (matrix_linear_ne_zero_lem_38 i j) (abs_nonneg _) (by positivity)
end ArtinGaloisNs298.PolynomialRingsNs58
