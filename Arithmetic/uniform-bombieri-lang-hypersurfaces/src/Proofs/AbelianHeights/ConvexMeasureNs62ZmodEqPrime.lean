module
public import Proofs.AbelianHeights.ConvexMeasureNs62Abs238
import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticEq
import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEqPart7
import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeights344

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem zmod_eq_of_prime_lem_34 : IsPrimitiveRoot (zmodDef_408 p) p := by
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one, mul_one] at h
  rw [zmodDef_408, h]
  exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)

private theorem AbelianHeightsNs176.det_prop_of_matrix_zmod_lem {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : AbelianHeightsNs176 σ τ₁ τ₂ S) : IsUnit S.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  have h1 := h.1
  rw [h0, ZMod.val_zero, pow_zero, ← map_one σ] at h1
  exact zmod_eq_of_prime_lem_34.ne_one (Fact.out : p.Prime).one_lt (σ.injective h1)

private theorem abelian_heights_eq_of_matrix_det_lem_4 {A B S J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : B⁻¹ * S * A * J = J * (B⁻¹ * S * A) ∨ B⁻¹ * S * A * J = -(J * (B⁻¹ * S * A))) :
    S * (A * J * A⁻¹) = B * J * B⁻¹ * S ∨ S * (A * J * A⁻¹) = -(B * J * B⁻¹ * S) := by
  have h₁ : S * (A * J * A⁻¹) = B * (B⁻¹ * S * A * J) * A⁻¹ := by
    simp only [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hB]
  have h₂ : B * J * B⁻¹ * S = B * (J * (B⁻¹ * S * A)) * A⁻¹ := by
    simp only [mul_assoc, Matrix.mul_nonsing_inv _ hA, mul_one]
  rcases h with h | h
  · left
    rw [h₁, h, h₂]
  · right
    rw [h₁, h, h₂, mul_neg, neg_mul]

variable {F : Type} [Field F] {W : WeierstrassCurve F} {L : Type} [Field L] [NumberField L]

private theorem AbelianHeightsNs388.core_arithmetic_eq_lem_24108 (f : AbelianHeightsNs388 W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (k : Fin 3)
    (v : Fin 2 → ZMod p) : s (f.ξ a k v) = f.ξ ((s : L →+* L).comp a) k ((f.S s a).mulVec v) := by
  obtain ⟨σ, hσ, -, hw⟩ := f.conj s a
  apply f.ι.injective
  rw [← hσ, f.prop_fld_1828, f.prop_fld_1828, hw]

private theorem AbelianHeightsNs388.det (f : AbelianHeightsNs388 W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    s f.ζ = f.ζ ^ (f.S s a).det.val := by
  obtain ⟨σ, hσ, hr, -⟩ := f.conj s a
  apply f.ι.injective
  rw [← hσ, f.root, hr, map_pow, f.root]

private theorem AbelianHeightsNs388.det_prop_of_matrix_zmod_lem (f : AbelianHeightsNs388 W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    IsUnit (f.S s a).det := by
  obtain ⟨σ, -, h⟩ := f.conj s a
  exact h.det_prop_of_matrix_zmod_lem

theorem AbelianHeightsNs388.matrix_linear_eq_lem_7950 {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : AbelianHeightsNs388 W p L)
    (hj : W.c₄ ^ 3 / W.Δ ≠ 0 ∧ W.c₄ ^ 3 / W.Δ ≠ 1728) (hN : IsAbelianHeightsExistsPred46 W p) :
    Nonempty (Frame W p L) := by
  have := f.galois_finrank_exists_lem_2
  obtain ⟨a₀⟩ := f.embeds
  have hinj : Function.Injective (f.ι.comp a₀) := (f.ι.comp a₀).injective
  have prop_fld_236 : discrMatrixDef (f.τ a₀) ≠ 0 ∧ discrMatrixDef (f.τ a₀) ≠ 1728 := by
    rw [← f.invariant a₀]
    refine ⟨fun h => hj.1 (hinj ?_), fun h => hj.2 (hinj ?_)⟩
    · rw [RingHom.comp_apply, h, map_zero]
    · rw [RingHom.comp_apply, h, map_ofNat]
  obtain ⟨e, he, core_arithmetic_eq_lem_7230, hτ⟩ := f.basis a₀
  obtain ⟨J₀, hJ₀, h_step_hyp_41486⟩ := matrix_prop_of_prime_lem_2 W p hN (f.ι.comp a₀) (f.τ a₀) e he core_arithmetic_eq_lem_7230 hτ
  choose t ht using fun a : F →+* L => artin_galois_eq_of_galois_lem_20 a₀ a
  have h_not_hyp_8 : ∀ a, IsUnit (f.S (t a) a₀).det := fun a => f.det_prop_of_matrix_zmod_lem _ _
  have hact : ∀ a k v, t a (f.ξ a₀ k v) = f.ξ a k ((f.S (t a) a₀).mulVec v) := by
    intro a k v
    rw [f.core_arithmetic_eq_lem_24108, ht]
  have hinv : ∀ a k w, (t a).symm (f.ξ a k w) = f.ξ a₀ k ((f.S (t a) a₀)⁻¹.mulVec w) := by
    intro a k w
    rw [AlgEquiv.symm_apply_eq, hact, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (h_not_hyp_8 a),
      Matrix.one_mulVec]
  refine ⟨{
    ι := f.ι
    ζ := f.ζ
    τ := f.τ
    ξ := f.ξ
    J := fun a => f.S (t a) a₀ * J₀ * (f.S (t a) a₀)⁻¹
    S := f.S
    galois_finrank_exists_lem_2 := f.galois_finrank_exists_lem_2
    embeds := f.embeds
    root := ?_
    invariant := f.invariant
    prop_fld_1828 := f.prop_fld_1828
    core_arithmetic_eq_lem_24226 := ?_
    core_arithmetic_eq_lem_24108 := f.core_arithmetic_eq_lem_24108
    det := f.det
    prop_fld_830 := ?_ }⟩
  · have h1 := zmod_eq_of_prime_lem_34 (p := p)
    rw [← f.root] at h1
    exact h1.of_map_of_injective f.ι.injective
  · intro a
    have hU : IsUnit (f.S (t a) a₀) := (Matrix.isUnit_iff_isUnit_det _).mpr (h_not_hyp_8 a)
    exact ⟨by rw [Matrix.trace_conj hU]; exact hJ₀.1, by rw [Matrix.det_conj hU]; exact hJ₀.2⟩
  · intro s a
    generalize hb : (s : L →+* L).comp a = b
    apply abelian_heights_eq_of_matrix_det_lem_4 (h_not_hyp_8 a) (h_not_hyp_8 b)
    obtain ⟨σ, hσ, -⟩ := f.conj ((t a).trans (s.trans (t b).symm)) a₀
    have hfix : ∀ x, σ ((f.ι.comp a₀) x) = (f.ι.comp a₀) x := by
      intro x
      rw [RingHom.comp_apply, hσ]
      congr 1
      have h1 : t a (a₀ x) = a x := RingHom.congr_fun (ht a) x
      have h2 : t b (a₀ x) = b x := RingHom.congr_fun (ht b) x
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, AlgEquiv.symm_apply_eq, h2, ← hb]
      rfl
    have hM : CoreArithmeticNs1500 σ (f.τ a₀) (f.τ a₀) ((f.S (t b) a₀)⁻¹ * f.S s a * f.S (t a) a₀) := by
      intro k v
      rw [← f.prop_fld_1828 a₀ k v, hσ, ← f.prop_fld_1828]
      congr 1
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hact, f.core_arithmetic_eq_lem_24108, hb, hinv, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have h_dvd_hyp_248 : ((f.S (t b) a₀)⁻¹ * f.S s a * f.S (t a) a₀).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ (h_not_hyp_8 b)).ne_zero
        (f.det_prop_of_matrix_zmod_lem s a).ne_zero) (h_not_hyp_8 a).ne_zero
    obtain ⟨S', hd', hS', hc⟩ := h_step_hyp_41486 σ hfix
    rcases CoreArithmeticNs1500.core_arithmetic_eq_of_matrix_det_lem_16 prop_fld_236 hM hS' h_dvd_hyp_248 hd' with h | h
    · rw [h] at hc
      exact hc
    · rw [h, neg_mul, mul_neg, neg_inj, neg_neg] at hc
      rcases hc with hc | hc
      · exact Or.inl hc
      · right
        rw [← hc, neg_neg]

end Corollaries.ConvexMeasureNs62
