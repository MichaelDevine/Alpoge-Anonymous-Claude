import Mathlib
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.WeierstrassIntermediateFieldNs3

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def weierstrassNumberFieldDef_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : aux_sym_3628 W), fr.aux_sym_283 (P + Q) = fr.aux_sym_283 P + fr.aux_sym_283 Q

variable {K : Type} [Field K] [CharZero K]

local notation "w702044" => AlgebraicClosure K

theorem aux_lem_1843 {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) :
    (aux_sym_7379 l).toAffine.map (σ : aux_sym_7932 →+* aux_sym_7932) = aux_sym_7379 l := by
  ext <;> simp [aux_sym_7379, aux_decl_67, hl]

theorem iff_of_alg_hom_lem_11 {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) (x y : aux_sym_7932) :
    (aux_sym_7379 l).toAffine.Nonsingular (σ x) (σ y) ↔ (aux_sym_7379 l).toAffine.Nonsingular x y := by
  have := map_nonsingular (aux_sym_7379 l).toAffine (f := (σ : aux_sym_7932 →+* aux_sym_7932)) σ.injective x y
  rw [aux_lem_1843 σ hl] at this
  exact this

def conj {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) :
    (aux_sym_7379 l).toAffine.Point → (aux_sym_7379 l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((iff_of_alg_hom_lem_11 σ hl x y).2 h)

theorem aux_sym_4425 {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem eq_of_alg_hom_lem_68 {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem aux_lem_23711 {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) (Q : (aux_sym_7379 l).toAffine.Point) :
    conj σ hl (conj σ.symm (eq_of_alg_hom_lem_68 σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem eq_of_alg_hom_lem_18 {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) (Q : (aux_sym_7379 l).toAffine.Point) :
    conj σ.symm (eq_of_alg_hom_lem_68 σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem eq_of_alg_hom_lem_161 {l : aux_sym_7932} (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (hl : σ l = l) (Q : (aux_sym_7379 l).toAffine.Point) :
    aux_sym_10735 (conj σ hl Q) = σ (aux_sym_10735 Q) := by
  cases Q with
  | zero => simp [conj, aux_sym_10735]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem eq_of_alg_hom_lem_158 (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem aux_ne_zero_lem_576 (fr : Frame W) : fr.aux_sym_165 ≠ 0 := by
  intro h
  have h_step_42554 : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj h_step_42554) (by decide)

theorem aux_sym_3038 (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact aux_ne_zero_lem_576 fr (by rw [Frame.aux_sym_165, ← this]; ring)

theorem aux_sym_2491 (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem eq_of_alg_hom_lem_237 (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) (x : aux_sym_7932) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.aux_sym_165, map_div₀, he]

theorem eq_of_alg_hom_lem_59 (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : aux_sym_7932) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.aux_sym_165, map_div₀, map_ofNat, he, hs]

theorem eq_of_alg_hom_lem_202 (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : aux_sym_7932) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.aux_sym_165 = fr.aux_sym_165 := by simp [Frame.aux_sym_165, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem eq_of_alg_hom_lem_142 (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (x y : aux_sym_7932) (h : (W.toAffine⁄aux_sym_7932).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄aux_sym_7932).Nonsingular (σ x) (σ y), aux_sym_7594 W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : aux_sym_7932 →ₐ[K] aux_sym_7932) h⟩

theorem aux_iff_lem_2071 (l : aux_sym_7932) (a b : aux_sym_7932) :
    (aux_sym_7379 l).toAffine.Nonsingular a (-b) ↔ (aux_sym_7379 l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, aux_sym_7379]

theorem aux_sym_1262 (fr : Frame W) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) (R : aux_sym_3628 W) :
    conj σ (eq_of_alg_hom_lem_158 fr σ he) (fr.aux_sym_283 R) = fr.aux_sym_283 (aux_sym_7594 W σ R) ∨
      conj σ (eq_of_alg_hom_lem_158 fr σ he) (fr.aux_sym_283 R) = -fr.aux_sym_283 (aux_sym_7594 W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.aux_sym_283 0) = fr.aux_sym_283 (aux_sym_7594 W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := eq_of_alg_hom_lem_142 σ x y h
    rw [hg]
    rcases aux_sym_2491 fr σ he with hs | hs
    · left
      simp only [Frame.aux_sym_283]
      by_cases hN : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← eq_of_alg_hom_lem_237 fr σ he, ← eq_of_alg_hom_lem_59 fr σ he hs]
          exact (iff_of_alg_hom_lem_11 σ (eq_of_alg_hom_lem_158 fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, eq_of_alg_hom_lem_237 fr σ he, eq_of_alg_hom_lem_59 fr σ he hs]
      · have hN' : ¬ (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← eq_of_alg_hom_lem_237 fr σ he, ← eq_of_alg_hom_lem_59 fr σ he hs, iff_of_alg_hom_lem_11 σ (eq_of_alg_hom_lem_158 fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.aux_sym_283]
      by_cases hN : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (iff_of_alg_hom_lem_11 σ (eq_of_alg_hom_lem_158 fr σ he) _ _).2 hN
          rw [eq_of_alg_hom_lem_237 fr σ he, eq_of_alg_hom_lem_202 fr σ he hs] at this
          exact (aux_iff_lem_2071 _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, eq_of_alg_hom_lem_237 fr σ he, eq_of_alg_hom_lem_202 fr σ he hs, negY, aux_sym_7379]
      · have hN' : ¬ (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← iff_of_alg_hom_lem_11 σ (eq_of_alg_hom_lem_158 fr σ he), eq_of_alg_hom_lem_237 fr σ he, eq_of_alg_hom_lem_202 fr σ he hs]
          exact (aux_iff_lem_2071 _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem aux_eq_lem_15256 (aux_sym_1264 : weierstrassNumberFieldDef_5) (fr : Frame W) (k : ℤ) (R : aux_sym_3628 W) : fr.aux_sym_283 (k • R) = k • fr.aux_sym_283 R :=
  map_zsmul (AddMonoidHom.mk' fr.aux_sym_283 (aux_sym_1264 K W fr)) k R

theorem of_alg_hom_lem_24 (aux_sym_1264 : weierstrassNumberFieldDef_5) {N : ℕ} {T : aux_sym_3628 W} (hS : AuxNs1802 W N T) (fr : Frame W) (n : ℕ)
    (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (eq_of_alg_hom_lem_158 fr σ he)) (auxDef_8330 fr.lam (fr.aux_sym_10149 N T n))
      (auxDef_8330 fr.lam (fr.aux_sym_10149 N T n)) := by
  intro Q hQ
  obtain ⟨h_step_34479, h_step_17208⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h_step_34479
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : aux_sym_7594 W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← aux_eq_lem_15256 aux_sym_1264 fr k]
    rcases aux_sym_1262 fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, aux_eq_lem_15256 aux_sym_1264 fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, aux_eq_lem_15256 aux_sym_1264 fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply h_step_17208
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← eq_of_alg_hom_lem_18 σ (eq_of_alg_hom_lem_158 fr σ he) Q, h0]
    rfl

theorem of_alg_hom_lem_136 (aux_sym_1264 : weierstrassNumberFieldDef_5) {N : ℕ} {T : aux_sym_3628 W} (hS : AuxNs1802 W N T) (fr : Frame W) (n : ℕ)
    (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (eq_of_alg_hom_lem_158 fr σ he)) (auxDef_8330 fr.lam (fr.aux_sym_10149 N T n))
      (auxDef_8330 fr.lam (fr.aux_sym_10149 N T n)) := by
  have aux_sym_7719 : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨of_alg_hom_lem_24 aux_sym_1264 hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← eq_of_alg_hom_lem_18 σ (eq_of_alg_hom_lem_158 fr σ he) a, hab, eq_of_alg_hom_lem_18]
  · exact ⟨conj σ.symm (eq_of_alg_hom_lem_68 σ (eq_of_alg_hom_lem_158 fr σ he)) Q, of_alg_hom_lem_24 aux_sym_1264 hS fr n σ.symm aux_sym_7719 hQ,
      aux_lem_23711 σ (eq_of_alg_hom_lem_158 fr σ he) Q⟩

theorem aux_lem_8049 (aux_sym_1264 : weierstrassNumberFieldDef_5) {N : ℕ} {T : aux_sym_3628 W} (hS : AuxNs1802 W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (auxDef_8330 fr.lam (fr.aux_sym_10149 N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← aux_eq_lem_15256 aux_sym_1264 fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem coeff_eq_of_alg_hom_lem (aux_sym_1264 : weierstrassNumberFieldDef_5) {N : ℕ} {T : aux_sym_3628 W} (hS : AuxNs1802 W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : aux_sym_7932 ≃ₐ[K] aux_sym_7932) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((aux_sym_10647 fr.lam (fr.aux_sym_10149 N T n)).coeff i) = (aux_sym_10647 fr.lam (fr.aux_sym_10149 N T n)).coeff i := by
  have aux_sym_5060 : (aux_sym_10647 fr.lam (fr.aux_sym_10149 N T n)).map (σ : aux_sym_7932 →+* aux_sym_7932) = aux_sym_10647 fr.lam (fr.aux_sym_10149 N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : aux_sym_7932 ≃+* aux_sym_7932)).toMulEquiv
      (fun Q => X - C (aux_sym_10735 Q)) (aux_lem_8049 aux_sym_1264 hS fr hn)
    show (Polynomial.mapEquiv (σ : aux_sym_7932 ≃+* aux_sym_7932)).toMulEquiv
        (∏ᶠ Q ∈ auxDef_8330 fr.lam (fr.aux_sym_10149 N T n), (X - C (aux_sym_10735 Q))) =
      ∏ᶠ Q ∈ auxDef_8330 fr.lam (fr.aux_sym_10149 N T n), (X - C (aux_sym_10735 Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (eq_of_alg_hom_lem_158 fr σ he)) (of_alg_hom_lem_136 aux_sym_1264 hS fr n σ he)
    intro Q _
    simp [eq_of_alg_hom_lem_161]
  have := congrArg (fun p => p.coeff i) aux_sym_5060
  simpa [Polynomial.coeff_map] using this

end Main

theorem aux_lem_29851 (aux_sym_1264 : weierstrassNumberFieldDef_5) : weierstrassNumberFieldCoeffDef := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (aux_sym_7328 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact coeff_eq_of_alg_hom_lem aux_sym_1264 hS fr hn σ (fun j => hσ _ (fr.aux_sym_10782 j)) i

end

end aux_sym_8266.F.WeierstrassIntermediateFieldNs3
