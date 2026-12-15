import Mathlib
import Proofs.ArtinGalois.FFramesFrame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.ArtinGaloisMainNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def ArtinGaloisStruct126 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : ArtinGaloisNs1088 W), fr.IsConvexMeasureExistsPred2 (P + Q) = fr.IsConvexMeasureExistsPred2 P + fr.IsConvexMeasureExistsPred2 Q

variable {K : Type} [Field K] [CharZero K]

local notation "AlgClosureLoc6" => AlgebraicClosure K

theorem artin_galois_eq_lem_554 {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) :
    (CoreArithmeticNs2748 l).toAffine.map (σ : AlgClosureLoc6 →+* AlgClosureLoc6) = CoreArithmeticNs2748 l := by
  ext <;> simp [CoreArithmeticNs2748, polynomial_rings_le_lem_2, hl]

theorem artin_galois_iff_lem_242 {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) (x y : AlgClosureLoc6) :
    (CoreArithmeticNs2748 l).toAffine.Nonsingular (σ x) (σ y) ↔ (CoreArithmeticNs2748 l).toAffine.Nonsingular x y := by
  have := map_nonsingular (CoreArithmeticNs2748 l).toAffine (f := (σ : AlgClosureLoc6 →+* AlgClosureLoc6)) σ.injective x y
  rw [artin_galois_eq_lem_554 σ hl] at this
  exact this

def conj {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) :
    (CoreArithmeticNs2748 l).toAffine.Point → (CoreArithmeticNs2748 l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((artin_galois_iff_lem_242 σ hl x y).2 h)

theorem artin_galois_eq_zero_lem_368 {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem artin_galois_eq_lem_2382 {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem artin_galois_eq_lem_7434 {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) (Q : (CoreArithmeticNs2748 l).toAffine.Point) :
    conj σ hl (conj σ.symm (artin_galois_eq_lem_2382 σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem artin_galois_eq_lem_744 {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) (Q : (CoreArithmeticNs2748 l).toAffine.Point) :
    conj σ.symm (artin_galois_eq_lem_2382 σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem artin_galois_eq_lem_5312 {l : AlgClosureLoc6} (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (hl : σ l = l) (Q : (CoreArithmeticNs2748 l).toAffine.Point) :
    wittSubspaceDef_1026 (conj σ hl Q) = σ (wittSubspaceDef_1026 Q) := by
  cases Q with
  | zero => simp [conj, wittSubspaceDef_1026]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem artin_galois_eq_lem_5136 (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem artin_galois_ne_zero_lem_426 (fr : Frame W) : fr.artinGaloisDef_26 ≠ 0 := by
  intro h
  have h_step_hyp_48100 : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj h_step_hyp_48100) (by decide)

theorem artin_galois_ne_zero_lem_200 (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact artin_galois_ne_zero_lem_426 fr (by rw [Frame.artinGaloisDef_26, ← this]; ring)

theorem artin_galois_eq_lem_2180 (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem artin_galois_eq_lem_8256 (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) (x : AlgClosureLoc6) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.artinGaloisDef_26, map_div₀, he]

theorem artin_galois_eq_lem_2142 (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : AlgClosureLoc6) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.artinGaloisDef_26, map_div₀, map_ofNat, he, hs]

theorem artin_galois_eq_lem_7026 (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : AlgClosureLoc6) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.artinGaloisDef_26 = fr.artinGaloisDef_26 := by simp [Frame.artinGaloisDef_26, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem artin_galois_eq_lem_4538 (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (x y : AlgClosureLoc6) (h : (W.toAffine⁄AlgClosureLoc6).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄AlgClosureLoc6).Nonsingular (σ x) (σ y), galois_mem_lem_4 W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : AlgClosureLoc6 →ₐ[K] AlgClosureLoc6) h⟩

theorem artin_galois_iff_lem_862 (l : AlgClosureLoc6) (a b : AlgClosureLoc6) :
    (CoreArithmeticNs2748 l).toAffine.Nonsingular a (-b) ↔ (CoreArithmeticNs2748 l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, CoreArithmeticNs2748]

theorem artin_galois_eq_lem_976 (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) (R : ArtinGaloisNs1088 W) :
    conj σ (artin_galois_eq_lem_5136 fr σ he) (fr.IsConvexMeasureExistsPred2 R) = fr.IsConvexMeasureExistsPred2 (galois_mem_lem_4 W σ R) ∨
      conj σ (artin_galois_eq_lem_5136 fr σ he) (fr.IsConvexMeasureExistsPred2 R) = -fr.IsConvexMeasureExistsPred2 (galois_mem_lem_4 W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.IsConvexMeasureExistsPred2 0) = fr.IsConvexMeasureExistsPred2 (galois_mem_lem_4 W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := artin_galois_eq_lem_4538 σ x y h
    rw [hg]
    rcases artin_galois_eq_lem_2180 fr σ he with hs | hs
    · left
      simp only [Frame.IsConvexMeasureExistsPred2]
      by_cases hN : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← artin_galois_eq_lem_8256 fr σ he, ← artin_galois_eq_lem_2142 fr σ he hs]
          exact (artin_galois_iff_lem_242 σ (artin_galois_eq_lem_5136 fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, artin_galois_eq_lem_8256 fr σ he, artin_galois_eq_lem_2142 fr σ he hs]
      · have hN' : ¬ (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← artin_galois_eq_lem_8256 fr σ he, ← artin_galois_eq_lem_2142 fr σ he hs, artin_galois_iff_lem_242 σ (artin_galois_eq_lem_5136 fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.IsConvexMeasureExistsPred2]
      by_cases hN : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (artin_galois_iff_lem_242 σ (artin_galois_eq_lem_5136 fr σ he) _ _).2 hN
          rw [artin_galois_eq_lem_8256 fr σ he, artin_galois_eq_lem_7026 fr σ he hs] at this
          exact (artin_galois_iff_lem_862 _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, artin_galois_eq_lem_8256 fr σ he, artin_galois_eq_lem_7026 fr σ he hs, negY, CoreArithmeticNs2748]
      · have hN' : ¬ (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← artin_galois_iff_lem_242 σ (artin_galois_eq_lem_5136 fr σ he), artin_galois_eq_lem_8256 fr σ he, artin_galois_eq_lem_7026 fr σ he hs]
          exact (artin_galois_iff_lem_862 _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem artin_galois_eq_lem_9704 (matrix_linear_le_lem_250 : ArtinGaloisStruct126) (fr : Frame W) (k : ℤ) (R : ArtinGaloisNs1088 W) : fr.IsConvexMeasureExistsPred2 (k • R) = k • fr.IsConvexMeasureExistsPred2 R :=
  map_zsmul (AddMonoidHom.mk' fr.IsConvexMeasureExistsPred2 (matrix_linear_le_lem_250 K W fr)) k R

theorem artin_galois_prop_lem_268 (matrix_linear_le_lem_250 : ArtinGaloisStruct126) {N : ℕ} {T : ArtinGaloisNs1088 W} (hS : MatrixLinearNs708 W N T) (fr : Frame W) (n : ℕ)
    (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (artin_galois_eq_lem_5136 fr σ he)) (abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n))
      (abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n)) := by
  intro Q hQ
  obtain ⟨h_ne_zero_hyp_1238, h_ne_zero_hyp_604⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h_ne_zero_hyp_1238
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : galois_mem_lem_4 W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← artin_galois_eq_lem_9704 matrix_linear_le_lem_250 fr k]
    rcases artin_galois_eq_lem_976 fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, artin_galois_eq_lem_9704 matrix_linear_le_lem_250 fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, artin_galois_eq_lem_9704 matrix_linear_le_lem_250 fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply h_ne_zero_hyp_604
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← artin_galois_eq_lem_744 σ (artin_galois_eq_lem_5136 fr σ he) Q, h0]
    rfl

theorem artin_galois_prop_lem_1812 (matrix_linear_le_lem_250 : ArtinGaloisStruct126) {N : ℕ} {T : ArtinGaloisNs1088 W} (hS : MatrixLinearNs708 W N T) (fr : Frame W) (n : ℕ)
    (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (artin_galois_eq_lem_5136 fr σ he)) (abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n))
      (abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n)) := by
  have matrix_linear_eq_zero_lem_1192 : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨artin_galois_prop_lem_268 matrix_linear_le_lem_250 hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← artin_galois_eq_lem_744 σ (artin_galois_eq_lem_5136 fr σ he) a, hab, artin_galois_eq_lem_744]
  · exact ⟨conj σ.symm (artin_galois_eq_lem_2382 σ (artin_galois_eq_lem_5136 fr σ he)) Q, artin_galois_prop_lem_268 matrix_linear_le_lem_250 hS fr n σ.symm matrix_linear_eq_zero_lem_1192 hQ,
      artin_galois_eq_lem_7434 σ (artin_galois_eq_lem_5136 fr σ he) Q⟩

theorem artin_galois_finite_lem_30 (matrix_linear_le_lem_250 : ArtinGaloisStruct126) {N : ℕ} {T : ArtinGaloisNs1088 W} (hS : MatrixLinearNs708 W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← artin_galois_eq_lem_9704 matrix_linear_le_lem_250 fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem coeff_eq_lem_412 (matrix_linear_le_lem_250 : ArtinGaloisStruct126) {N : ℕ} {T : ArtinGaloisNs1088 W} (hS : MatrixLinearNs708 W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((CoreArithmeticNs3878 fr.lam (fr.ArtinGaloisNs2926 N T n)).coeff i) = (CoreArithmeticNs3878 fr.lam (fr.ArtinGaloisNs2926 N T n)).coeff i := by
  have mvpoly_poly_coeff_eq_lem_106 : (CoreArithmeticNs3878 fr.lam (fr.ArtinGaloisNs2926 N T n)).map (σ : AlgClosureLoc6 →+* AlgClosureLoc6) = CoreArithmeticNs3878 fr.lam (fr.ArtinGaloisNs2926 N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : AlgClosureLoc6 ≃+* AlgClosureLoc6)).toMulEquiv
      (fun Q => X - C (wittSubspaceDef_1026 Q)) (artin_galois_finite_lem_30 matrix_linear_le_lem_250 hS fr hn)
    show (Polynomial.mapEquiv (σ : AlgClosureLoc6 ≃+* AlgClosureLoc6)).toMulEquiv
        (∏ᶠ Q ∈ abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n), (X - C (wittSubspaceDef_1026 Q))) =
      ∏ᶠ Q ∈ abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n), (X - C (wittSubspaceDef_1026 Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (artin_galois_eq_lem_5136 fr σ he)) (artin_galois_prop_lem_1812 matrix_linear_le_lem_250 hS fr n σ he)
    intro Q _
    simp [artin_galois_eq_lem_5312]
  have := congrArg (fun p => p.coeff i) mvpoly_poly_coeff_eq_lem_106
  simpa [Polynomial.coeff_map] using this

end Main

theorem artin_galois_eq_lem_9448 (matrix_linear_le_lem_250 : ArtinGaloisStruct126) : CoeffStruct18 := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (CoreArithmeticNs2718 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact coeff_eq_lem_412 matrix_linear_le_lem_250 hS fr hn σ (fun j => hσ _ (fr.poly_mem_lem_46 j)) i

end

end AbelianHeightsNs446.F.ArtinGaloisMainNs
