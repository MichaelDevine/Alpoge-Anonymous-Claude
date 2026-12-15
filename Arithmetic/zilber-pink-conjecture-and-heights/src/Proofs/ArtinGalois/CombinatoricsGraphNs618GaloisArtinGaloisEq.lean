module
public import Proofs.CoreArithmetic.FieldEuclidMatrixSum
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ArtinGalois.FieldIdealZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

section General

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

theorem artin_galois_eq_of_zmod_lem_34 (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (V : O) (τ : T) :
    euclidMatrixSumDef b ρ (zmodDef_370 b m V) τ = ρ τ V := by
  unfold euclidMatrixSumDef zmodDef_370
  conv_rhs => rw [← b.sum_repr V]
  simp [map_sum, map_zsmul, zsmul_eq_mul]

theorem artin_galois_eq_of_bij_zmod_lem [NeZero m] [DecidableEq D] [DecidableEq T] {σ : Type} [Fintype σ] [DecidableEq σ]
    (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (hb : Function.Bijective (euclidMatrixSumDef b ρ))
    {E : towerBound → σ → convexMeasureDef_696 D m} (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs1134 fun o (p : σ × T) => euclidMatrixSumDef b ρ (E o p.1) p.2 := by
  let e : (σ → convexMeasureDef_696 D m) ≃ (σ × T → ZMod m) :=
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hb).trans (Equiv.curry σ T (ZMod m)).symm
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE e

end General

section Galois

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zmodZmodDef_198 {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) : 𝓞 L →+* ZMod m :=
  ρ.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)

theorem artin_galois_eq_of_zmod_lem_20 {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    zmodZmodDef_198 ρ τ x = ρ (τ • x) := by
  rfl

theorem bij_prop_of_prime_zmod_lem {D : Type} [Fintype D] {P : Nat.Primes} (hP : CoreArithmeticNs3170 L P) {n : ℕ}
    (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L)) :
    Function.Bijective (euclidMatrixSumDef b (zmodZmodDef_198 ρ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card D := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let e : (L ≃ₐ[ℚ] L) ≃ D := Fintype.equivOfCardEq hcard
  let ψ : ZMod ((P : ℕ) ^ n) →+* AlgebraicClosure (ZMod (P : ℕ)) :=
    (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).comp
      (ZMod.castHom (dvd_pow_self _ hn.ne') _)
  let ι : (L ≃ₐ[ℚ] L) → (𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ))) := fun τ => ψ.comp (zmodZmodDef_198 ρ τ)
  have hι : ∀ τ x, ι τ x = ψ (ρ (τ • x)) := fun _ _ => rfl
  have hfix : ∀ τ x, ι τ x ^ (P : ℕ) = ι τ x := by
    intro τ x
    simp only [ι, ψ, RingHom.comp_apply]
    rw [← map_pow, ZMod.pow_card]
  have hinj : Function.Injective ι := by
    intro τ τ' h_mem_hyp_2746
    obtain ⟨h_step_hyp_7516, -, huniq⟩ := artin_galois_eq_of_galois_discr_lem (L := L) (P : ℕ) hP (ι 1)
    have h1 : (1 : L ≃ₐ[ℚ] L) = h_step_hyp_7516 := huniq 1 fun x => by rw [one_smul, hfix]
    have key : ∀ x : 𝓞 L, ι 1 ((τ * τ'⁻¹) • x) = ι 1 x ^ (P : ℕ) := by
      intro x
      rw [hfix, hι, hι, one_smul, one_smul, mul_smul]
      have := congrArg (fun f : 𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ)) => f (τ'⁻¹ • x)) h_mem_hyp_2746
      simp only [hι] at this
      rw [this, smul_inv_smul]
    have h2 := huniq _ key
    rw [← h1] at h2
    exact mul_inv_eq_one.mp h2
  have hli := (lin_indep_zmod_eq_of_discr_lem (L := L) (P : ℕ) hP b).comp ι hinj
  let A : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ k => zmodZmodDef_198 ρ τ (b (e k))
  have hAK : IsUnit (ψ.mapMatrix A) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    have := hli.map' (LinearEquiv.funCongrLeft (AlgebraicClosure (ZMod (P : ℕ)))
      (AlgebraicClosure (ZMod (P : ℕ))) e).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    funext τ k
    rfl
  have h_matrix_det_ne_zero_hyp_2 : (ψ.mapMatrix A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hAK).ne_zero
  rw [← RingHom.map_det] at h_matrix_det_ne_zero_hyp_2
  have diff_det_eq_of_matrix_lem_6 : IsUnit A.det := by
    rw [← ZMod.natCast_zmod_val A.det, ZMod.isUnit_natCast_iff_not_dvd_pow P.2 hn]
    intro hdvd
    apply h_matrix_det_ne_zero_hyp_2
    have h0 : ((A.det.val : ℕ) : ZMod (P : ℕ)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.natCast_val] at h0
    simp only [ψ, RingHom.comp_apply, ZMod.castHom_apply, h0, map_zero]
  have h_surj_hyp_64 : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr diff_det_eq_of_matrix_lem_6)
  have hsurj : Function.Surjective (euclidMatrixSumDef b (zmodZmodDef_198 ρ)) := by
    intro y
    obtain ⟨z, hz⟩ := h_surj_hyp_64 y
    refine ⟨z ∘ e.symm, ?_⟩
    rw [← hz]
    funext τ
    simp only [euclidMatrixSumDef, Matrix.mulVec, dotProduct, A, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    simp [mul_comm]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
  simp [Fintype.card_fun, hcard]

theorem artin_galois_eq_of_prime_zmod_lem_28 {D : Type} [Fintype D] [DecidableEq D] [DecidableEq (L ≃ₐ[ℚ] L)] {P : Nat.Primes}
    (hP : CoreArithmeticNs3170 L P) {n : ℕ} (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L))
    {σ : Type} [Fintype σ] [DecidableEq σ] {E : towerBound → σ → convexMeasureDef_696 D ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs1134 fun o (p : σ × (L ≃ₐ[ℚ] L)) => euclidMatrixSumDef b (zmodZmodDef_198 ρ) (E o p.1) p.2 := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  exact artin_galois_eq_of_bij_zmod_lem b (zmodZmodDef_198 ρ) (bij_prop_of_prime_zmod_lem hP ρ b) hE

theorem artin_galois_eq_lem_8104 (h : Ext L) (τ : L ≃ₐ[ℚ] L) {q : ℕ} (x : convexMeasureDef_696 h.D q) :
    core_arithmetic_iff_lem_206 (h.matrix_linear_eq_of_mvpoly_poly_lem τ) x = τ • core_arithmetic_iff_lem_206 h.ω x := by
  unfold core_arithmetic_iff_lem_206 Ext.matrix_linear_eq_of_mvpoly_poly_lem
  have hs : ∀ y : 𝓞 L, τ • y = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ) y := fun _ => rfl
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, Module.Basis.map_apply]
  rfl

end Galois

end AnalyticZeroFree.Field
