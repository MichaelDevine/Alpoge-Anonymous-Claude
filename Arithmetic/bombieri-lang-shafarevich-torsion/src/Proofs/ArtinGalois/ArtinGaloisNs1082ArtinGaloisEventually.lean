import Mathlib
import Proofs.ArtinGalois.ZHyp
import Proofs.ArtinGalois.ArtinGaloisNs618ArtinGaloisIff
import Proofs.CoreArithmetic.CCoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1082

open PolynomialRingsNs360 (IsPolynomialRingsExistsPred266 IsCM)

noncomputable section


theorem artin_galois_eventually_lem_22 (h2f : ArtinGaloisStruct432) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := hm
  rw [dif_pos hm1] at matrix_linear_eq_zero_lem_508
  exact matrix_linear_eq_zero_lem_508 ▸ hm1.choose_spec

theorem artin_galois_eventually_lem_84 {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev MatrixLinearNs14 : Type := FractionRing CombinatoricsGraphNs1064

open Classical in
def toM (f : ArtinGaloisStruct74 → ℂ) : MatrixLinearNs14 := if h : f ∈ CombinatoricsGraphNs1064 then algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 ⟨f, h⟩ else 0

theorem artin_galois_iff_lem_84 {f : ArtinGaloisStruct74 → ℂ} (h : f ∈ CombinatoricsGraphNs1064) : toM f = algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem artin_galois_iff_lem_252 {f g : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) (hg : g ∈ CombinatoricsGraphNs1064) : toM f = toM g ↔ f = g := by
  rw [artin_galois_iff_lem_84 hf, artin_galois_iff_lem_84 hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective CombinatoricsGraphNs1064 MatrixLinearNs14 h)
  · intro h
    subst h
    rfl

theorem artin_galois_iff_lem_736 {f : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) : toM f = 0 ↔ f = 0 := by
  rw [artin_galois_iff_lem_84 hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective CombinatoricsGraphNs1064 MatrixLinearNs14 (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14)

theorem artin_galois_mem_lem_718 (c : ℂ) : (fun _ : ArtinGaloisStruct74 => c) ∈ CombinatoricsGraphNs1064 := CombinatoricsGraphNs1064.algebraMap_mem c

theorem artin_galois_mem_lem_250 (c : ℂ) : toM (fun _ => c) = algebraMap ℂ MatrixLinearNs14 c := by
  rw [artin_galois_iff_lem_84 (artin_galois_mem_lem_718 c), IsScalarTower.algebraMap_apply ℂ CombinatoricsGraphNs1064 MatrixLinearNs14]
  rfl

theorem artin_galois_mem_lem_274 {f g : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) (hg : g ∈ CombinatoricsGraphNs1064) : toM (f * g) = toM f * toM g := by
  rw [artin_galois_iff_lem_84 hf, artin_galois_iff_lem_84 hg, artin_galois_iff_lem_84 (CombinatoricsGraphNs1064.mul_mem hf hg), ← map_mul]
  rfl

theorem artin_galois_mem_lem_330 {f g : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) (hg : g ∈ CombinatoricsGraphNs1064) : toM (f + g) = toM f + toM g := by
  rw [artin_galois_iff_lem_84 hf, artin_galois_iff_lem_84 hg, artin_galois_iff_lem_84 (CombinatoricsGraphNs1064.add_mem hf hg), ← map_add]
  rfl

theorem artin_galois_mem_lem_1042 {f g : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) (hg : g ∈ CombinatoricsGraphNs1064) : toM (f - g) = toM f - toM g := by
  rw [artin_galois_iff_lem_84 hf, artin_galois_iff_lem_84 hg, artin_galois_iff_lem_84 (CombinatoricsGraphNs1064.sub_mem hf hg), ← map_sub]
  rfl

theorem mvpoly_poly_mem_lem_190 {f : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [artin_galois_iff_lem_84 hf, artin_galois_iff_lem_84 (CombinatoricsGraphNs1064.pow_mem hf k), ← map_pow]
  rfl

theorem mvpoly_poly_mem_lem_22 {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → ArtinGaloisStruct74 → ℂ) (hf : ∀ j, f j ∈ CombinatoricsGraphNs1064) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ CombinatoricsGraphNs1064 ∧
      MvPolynomial.eval₂ (algebraMap ℂ MatrixLinearNs14) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨artin_galois_mem_lem_718 a, (artin_galois_mem_lem_250 a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, artin_galois_mem_lem_330 hp.1 hq.1]
    exact ⟨CombinatoricsGraphNs1064.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, artin_galois_mem_lem_274 hp.1 (hf j)]
    exact ⟨CombinatoricsGraphNs1064.mul_mem hp.1 (hf j), rfl⟩

theorem mvpoly_poly_sum_mem_lem_20 {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* TensorLiouvilleNs66.Z.CoreArithmeticNs212 β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem artin_galois_iff_lem_104 {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def sumDef_562 {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_476) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem mvpoly_poly_eq_lem_1548 {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_476) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (sumDef_562 hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [PolynomialRingsNs360.C.polyDef_30]
        · simp [PolynomialRingsNs360.C.polyDef_30]
      exact RingHom.congr_fun h2 q
    · simp [PolynomialRingsNs360.C.polyDef_30]
  have := RingHom.congr_fun key Ψ
  simpa [sumDef_562, Polynomial.coe_evalEvalRingHom] using this

theorem artin_galois_prop_of_mvpoly_poly_lem_308 (val_fld_1626 : PolynomialRingsNs360.C.MatrixLinearNs1582) {linear_recurrence_eq_lem_476 : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_476) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) linear_recurrence_eq_lem_476, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, IsPolynomialRingsExistsPred266 N (p s i) (p s k)) : IsPolynomialRingsExistsPred266 N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (PolynomialRingsNs360.polynomial_rings_eq_lem_5200 _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := val_fld_1626 N hN1
  rw [hΨ]
  intro j
  have := h (sumDef_562 hQb i k (Ψ j)) (fun s => by rw [mvpoly_poly_eq_lem_1548]; exact (hΨ _ _).1 (hN s) j)
  rwa [mvpoly_poly_eq_lem_1548] at this

theorem artin_galois_eq_lem_5492 {z : ℂ} (h : 0 < z.im) : TensorLiouvilleNs66.artinGaloisDef_834 z = PolynomialRingsNs360.artinGaloisDef_834 z := by
  rw [TensorLiouvilleNs66.artinGaloisDef_834, dif_pos h, ← PolynomialRingsNs360.norm_iff_lem_6 ⟨z, h⟩]

theorem artin_galois_eq_lem_6388 : ¬ (Set.univ : Set ArtinGaloisStruct74).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem matrix_det_lt_lem_10 (h_step_hyp_14808 : IsAbsNeZeroPred66) (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixDetExistsPred30) {f g : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) (hg : g ∈ CombinatoricsGraphNs1064)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (f s)) (TensorLiouvilleNs66.artinGaloisDef_834 (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, PolynomialRingsNs360.IsDetMatrixLtPred M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := matrix_eq_zero_lem_168 N (f s) (g s) (hfi s) (hgi s)
      (by rw [← artin_galois_eq_lem_5492 (hfi s), ← artin_galois_eq_lem_5492 (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have h_step_hyp_26934 : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply artin_galois_eq_lem_6388
    have e : (Set.univ : Set ArtinGaloisStruct74) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := h_step_hyp_26934
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : ArtinGaloisStruct74 → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ CombinatoricsGraphNs1064 :=
      CombinatoricsGraphNs1064.sub_mem (CombinatoricsGraphNs1064.add_mem (CombinatoricsGraphNs1064.mul_mem (artin_galois_mem_lem_718 _) hf) (artin_galois_mem_lem_718 _))
        (CombinatoricsGraphNs1064.mul_mem hg (CombinatoricsGraphNs1064.add_mem (CombinatoricsGraphNs1064.mul_mem (artin_galois_mem_lem_718 _) hf) (artin_galois_mem_lem_718 _)))
    have hz : h = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      refine hM (Set.Countable.mono (fun s hs => ?_) (h_step_hyp_14808 h hmem coeff_ne_zero_of_val_lem))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem artin_galois_mem_lem_596 (h4 : ArtinGaloisNs2846) {f : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (f s)) ∈ CombinatoricsGraphNs1064 := by
  obtain ⟨-, -, hQ, hR, matrix_linear_exists_lem_288, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ IsAnalyticAbsExistsPred := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ IsAnalyticAbsExistsPred := hR
  obtain ⟨CoreArithmeticNs388, h_eq_hyp_1298, hQe⟩ := hQ'
  obtain ⟨IsSubmodulePropPred2, h_step_hyp_46990, h_step_hyp_58844⟩ := hR'
  have coeff_ne_zero_of_val_lem : ∀ s : ArtinGaloisStruct74, CoreArithmeticNs388 s ^ 3 - IsSubmodulePropPred2 s ^ 2 ≠ 0 := fun s => by
    have hp := matrix_linear_exists_lem_288 s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = CoreArithmeticNs388 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = IsSubmodulePropPred2 s := h_step_hyp_58844 s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ IsAnalyticAbsExistsPred
  refine ⟨fun t => 1728 * CoreArithmeticNs388 t ^ 3 / (CoreArithmeticNs388 t ^ 3 - IsSubmodulePropPred2 t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => CoreArithmeticNs388 t ^ 3) t := (h_eq_hyp_1298 t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => IsSubmodulePropPred2 t ^ 2) t := (h_step_hyp_46990 t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (coeff_ne_zero_of_val_lem ⟨t, ht⟩)
  · have hp := matrix_linear_exists_lem_288 s
    simp only [TensorLiouvilleNs66.mvpolyPolyDef_302] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = CoreArithmeticNs388 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = IsSubmodulePropPred2 s := h_step_hyp_58844 s
    show TensorLiouvilleNs66.artinGaloisDef_834 (f s) = 1728 * CoreArithmeticNs388 s ^ 3 / (CoreArithmeticNs388 s ^ 3 - IsSubmodulePropPred2 s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem ncard_le_lem_44 {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : TensorLiouvilleNs66.artinGaloisDef_56 C A ≤ B.encard := by
  have h1 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_subset_lem_48 C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold TensorLiouvilleNs66.artinGaloisDef_56 at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem matrix_card_le_lem_14 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    TensorLiouvilleNs66.artinGaloisDef_56 C A ≤ A.encard := Matroid.eRk_le_encard _ _


def artinGaloisDef_74 (f : ArtinGaloisStruct74 → ℂ) : ArtinGaloisStruct74 → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def IsArtinGaloisLtPred82 (E : UpperHalfPlane → ℂ) (f : ArtinGaloisStruct74 → ℂ) : ArtinGaloisStruct74 → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem artin_galois_eq_lem_7366 (E : UpperHalfPlane → ℂ) {f : ArtinGaloisStruct74 → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    IsArtinGaloisLtPred82 E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [IsArtinGaloisLtPred82, dif_pos (hfi s)]

theorem artin_galois_mem_lem_320 (CoreArithmeticNs646 : Derivation ℂ MatrixLinearNs14 MatrixLinearNs14)
    (h_eq_hyp_8248 : ∀ f : CombinatoricsGraphNs1064, ∃ g : CombinatoricsGraphNs1064, (g : ArtinGaloisStruct74 → ℂ) = matrix_det_sum_eq_lem f ∧
      CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 f) = algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 g) {f : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) :
    matrix_det_sum_eq_lem f ∈ CombinatoricsGraphNs1064 ∧ CoreArithmeticNs646 (toM f) = toM (matrix_det_sum_eq_lem f) := by
  obtain ⟨g, hg1, hg2⟩ := h_eq_hyp_8248 ⟨f, hf⟩
  have hm : matrix_det_sum_eq_lem f ∈ CombinatoricsGraphNs1064 := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [artin_galois_iff_lem_84 hf, hg2, artin_galois_iff_lem_84 hm]
  congr 1
  exact Subtype.ext hg1

theorem artin_galois_mem_lem_272 [IsDomain CombinatoricsGraphNs1064] (h4 : ArtinGaloisNs2846) (CoreArithmeticNs646 : Derivation ℂ MatrixLinearNs14 MatrixLinearNs14)
    (h_eq_hyp_8248 : ∀ f : CombinatoricsGraphNs1064, ∃ g : CombinatoricsGraphNs1064, (g : ArtinGaloisStruct74 → ℂ) = matrix_det_sum_eq_lem f ∧
      CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 f) = algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 g) {f : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064)
    (hfi : ∀ s, 0 < (f s).im) :
    artinGaloisDef_74 f ∈ CombinatoricsGraphNs1064 ∧
    CoreArithmeticNs646 (toM (IsArtinGaloisLtPred82 EisensteinSeries.E2 f)) = CoreArithmeticNs646 (toM (artinGaloisDef_74 f)) *
      (toM (IsArtinGaloisLtPred82 EisensteinSeries.E2 f) ^ 2 - toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) f)) ∧
    CoreArithmeticNs646 (toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) f)) = CoreArithmeticNs646 (toM (artinGaloisDef_74 f)) *
      (4 * (toM (IsArtinGaloisLtPred82 EisensteinSeries.E2 f) * toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) f) -
        toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₆) f))) ∧
    CoreArithmeticNs646 (toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₆) f)) = CoreArithmeticNs646 (toM (artinGaloisDef_74 f)) *
      (6 * (toM (IsArtinGaloisLtPred82 EisensteinSeries.E2 f) * toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₆) f) -
        toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) f) ^ 3 - toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (f s)) = 1728 * toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) f) ^ 3 /
      (toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) f) ^ 3 - toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, matrix_linear_exists_lem_288, -⟩ := h4 f hf hfi
  simp only [artin_galois_eq_lem_7366 _ hfi]
  have ht' : artinGaloisDef_74 f ∈ CombinatoricsGraphNs1064 := ht
  set t0 : ArtinGaloisStruct74 → ℂ := artinGaloisDef_74 f with matrix_linear_exists_lem_1318
  set P0 : ArtinGaloisStruct74 → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set CoreArithmeticNs3418 : ArtinGaloisStruct74 → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with h_ne_zero_hyp_604
  set MatrixLinearNs1918 : ArtinGaloisStruct74 → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with h_step_hyp_14068
  have h_step_hyp_36812 : ∀ s, matrix_det_sum_eq_lem P0 s = matrix_det_sum_eq_lem t0 s * (P0 s ^ 2 - CoreArithmeticNs3418 s) ∧
      matrix_det_sum_eq_lem CoreArithmeticNs3418 s = matrix_det_sum_eq_lem t0 s * (4 * (P0 s * CoreArithmeticNs3418 s - MatrixLinearNs1918 s)) ∧
      matrix_det_sum_eq_lem MatrixLinearNs1918 s = matrix_det_sum_eq_lem t0 s * (6 * (P0 s * MatrixLinearNs1918 s - CoreArithmeticNs3418 s ^ 2)) ∧ CoreArithmeticNs3418 s ^ 3 ≠ MatrixLinearNs1918 s ^ 2 ∧
      1728 * CoreArithmeticNs3418 s ^ 3 / (CoreArithmeticNs3418 s ^ 3 - MatrixLinearNs1918 s ^ 2) = TensorLiouvilleNs66.artinGaloisDef_834 (f s) := fun s => by
    have h := matrix_linear_exists_lem_288 s
    simp only [TensorLiouvilleNs66.mvpolyPolyDef_302] at h
    exact h
  obtain ⟨hdt, h_step_hyp_24056⟩ := artin_galois_mem_lem_320 CoreArithmeticNs646 h_eq_hyp_8248 ht'
  obtain ⟨hdP, h_eq_hyp_7458⟩ := artin_galois_mem_lem_320 CoreArithmeticNs646 h_eq_hyp_8248 hP
  obtain ⟨h_step_hyp_3190, h_submodule_eq_hyp_14⟩ := artin_galois_mem_lem_320 CoreArithmeticNs646 h_eq_hyp_8248 hQ
  obtain ⟨hdR, h_le_hyp_866⟩ := artin_galois_mem_lem_320 CoreArithmeticNs646 h_eq_hyp_8248 hR
  have coreArithmeticDef_660 : matrix_det_sum_eq_lem P0 = matrix_det_sum_eq_lem t0 * (P0 ^ 2 - CoreArithmeticNs3418) := funext fun s => (h_step_hyp_36812 s).1
  have coreArithmeticDef_482 : matrix_det_sum_eq_lem CoreArithmeticNs3418 = matrix_det_sum_eq_lem t0 * ((fun _ => (4 : ℂ)) * (P0 * CoreArithmeticNs3418 - MatrixLinearNs1918)) :=
    funext fun s => (h_step_hyp_36812 s).2.1
  have coreArithmeticDef_1016 : matrix_det_sum_eq_lem MatrixLinearNs1918 = matrix_det_sum_eq_lem t0 * ((fun _ => (6 : ℂ)) * (P0 * MatrixLinearNs1918 - CoreArithmeticNs3418 ^ 2)) :=
    funext fun s => (h_step_hyp_36812 s).2.2.1
  have coeff_ne_zero_of_val_lem : CoreArithmeticNs3418 ^ 3 - MatrixLinearNs1918 ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (h_step_hyp_36812 _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := artin_galois_mem_lem_596 h4 hf hfi
  have hQR : CoreArithmeticNs3418 ^ 3 - MatrixLinearNs1918 ^ 2 ∈ CombinatoricsGraphNs1064 := CombinatoricsGraphNs1064.sub_mem (CombinatoricsGraphNs1064.pow_mem hQ 3) (CombinatoricsGraphNs1064.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_eq_hyp_7458, coreArithmeticDef_660, artin_galois_mem_lem_274 hdt (CombinatoricsGraphNs1064.sub_mem (CombinatoricsGraphNs1064.pow_mem hP 2) hQ), artin_galois_mem_lem_1042 (CombinatoricsGraphNs1064.pow_mem hP 2) hQ,
      mvpoly_poly_mem_lem_190 hP, h_step_hyp_24056]
  · rw [h_submodule_eq_hyp_14, coreArithmeticDef_482, artin_galois_mem_lem_274 hdt (CombinatoricsGraphNs1064.mul_mem (artin_galois_mem_lem_718 4) (CombinatoricsGraphNs1064.sub_mem (CombinatoricsGraphNs1064.mul_mem hP hQ) hR)),
      artin_galois_mem_lem_274 (artin_galois_mem_lem_718 4) (CombinatoricsGraphNs1064.sub_mem (CombinatoricsGraphNs1064.mul_mem hP hQ) hR), artin_galois_mem_lem_250,
      artin_galois_mem_lem_1042 (CombinatoricsGraphNs1064.mul_mem hP hQ) hR, artin_galois_mem_lem_274 hP hQ, h_step_hyp_24056, map_ofNat]
  · rw [h_le_hyp_866, coreArithmeticDef_1016, artin_galois_mem_lem_274 hdt (CombinatoricsGraphNs1064.mul_mem (artin_galois_mem_lem_718 6) (CombinatoricsGraphNs1064.sub_mem (CombinatoricsGraphNs1064.mul_mem hP hR)
      (CombinatoricsGraphNs1064.pow_mem hQ 2))), artin_galois_mem_lem_274 (artin_galois_mem_lem_718 6) (CombinatoricsGraphNs1064.sub_mem (CombinatoricsGraphNs1064.mul_mem hP hR) (CombinatoricsGraphNs1064.pow_mem hQ 2)),
      artin_galois_mem_lem_250, artin_galois_mem_lem_1042 (CombinatoricsGraphNs1064.mul_mem hP hR) (CombinatoricsGraphNs1064.pow_mem hQ 2), artin_galois_mem_lem_274 hP hR, mvpoly_poly_mem_lem_190 hQ, h_step_hyp_24056,
      map_ofNat]
  · rw [← mvpoly_poly_mem_lem_190 hQ, ← mvpoly_poly_mem_lem_190 hR, ← artin_galois_mem_lem_1042 (CombinatoricsGraphNs1064.pow_mem hQ 3) (CombinatoricsGraphNs1064.pow_mem hR 2)]
    intro h
    exact coeff_ne_zero_of_val_lem ((artin_galois_iff_lem_736 hQR).1 h)
  · have hne' : toM (CoreArithmeticNs3418 ^ 3 - MatrixLinearNs1918 ^ 2) ≠ 0 := fun h => coeff_ne_zero_of_val_lem ((artin_galois_iff_lem_736 hQR).1 h)
    rw [← mvpoly_poly_mem_lem_190 hQ, ← mvpoly_poly_mem_lem_190 hR, ← artin_galois_mem_lem_1042 (CombinatoricsGraphNs1064.pow_mem hQ 3) (CombinatoricsGraphNs1064.pow_mem hR 2), eq_div_iff hne',
      ← artin_galois_mem_lem_274 hj hQR, show (1728 : MatrixLinearNs14) = algebraMap ℂ MatrixLinearNs14 1728 from (map_ofNat _ _).symm,
      ← artin_galois_mem_lem_250, ← artin_galois_mem_lem_274 (artin_galois_mem_lem_718 _) (CombinatoricsGraphNs1064.pow_mem hQ 3),
      artin_galois_iff_lem_252 (CombinatoricsGraphNs1064.mul_mem hj hQR) (CombinatoricsGraphNs1064.mul_mem (artin_galois_mem_lem_718 _) (CombinatoricsGraphNs1064.pow_mem hQ 3))]
    funext s
    have h1 := (h_step_hyp_36812 s).2.2.2.2
    have h2 : CoreArithmeticNs3418 s ^ 3 - MatrixLinearNs1918 s ^ 2 ≠ 0 := sub_ne_zero.2 (h_step_hyp_36812 s).2.2.2.1
    show TensorLiouvilleNs66.artinGaloisDef_834 (f s) * (CoreArithmeticNs3418 s ^ 3 - MatrixLinearNs1918 s ^ 2) = 1728 * CoreArithmeticNs3418 s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section mvpoly_poly_eventually_lem_40

variable {n : ℕ}

def artinGaloisDef_372 (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i : Fin n) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14 :=
  ((fun m => toM (ζ m i) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)
def artinGaloisDef_1138 (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i : Fin n) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14 :=
  ((fun m => toM (artinGaloisDef_74 (ζ m i)) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)
def IsAbelianHeightsLePred110 (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i : Fin n) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14 :=
  ((fun m => toM (IsArtinGaloisLtPred82 EisensteinSeries.E2 (ζ m i)) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)
def matrixDetDef_12 (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i : Fin n) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14 :=
  ((fun m => toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₄) (ζ m i)) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)
def matrixDef_32 (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i : Fin n) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14 :=
  ((fun m => toM (IsArtinGaloisLtPred82 (⇑ModularForm.E₆) (ζ m i)) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)
def mvpolyPolyDef_312 (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i : Fin n) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14 :=
  ((fun m => toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i s)) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)

end mvpoly_poly_eventually_lem_40

theorem artin_galois_not_lem_42 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : TensorLiouvilleNs66.artinGaloisDef_56 C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have matrix_linear_le_lem_662 := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd matrix_linear_le_lem_662 (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_iff_lem_342 (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold TensorLiouvilleNs66.artinGaloisDef_56 at h
  rw [h3] at h
  norm_num at h

theorem artin_galois_prop_lem_2072 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem mvpoly_poly_deg_le_lem (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, primeSpectrumIdealPrimeDef⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset primeSpectrumIdealPrimeDef
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem mvpoly_poly_supp_eventually_lem_10 [IsDomain CombinatoricsGraphNs1064] (h_step_hyp_2120 : MvpolyPolySumStruct2) (w : ℕ → Fin 2 → MatrixLinearNs14)
    (G : MvPolynomial (Fin 2) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14))
      (fun j => ((fun m => w m j : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ MatrixLinearNs14) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have h_le_hyp_6126 : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := h_step_hyp_2120 ℂ MatrixLinearNs14 (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ)) ≠ 0 := by
    rw [h_le_hyp_6126]; exact hG
  have h_deriv_hyp_28 : MvPolynomial.eval₂ (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14))
      (fun j => ((fun m => w m j : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ)) = 0 := by
    rw [h_le_hyp_6126]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 h_deriv_hyp_28)).mono fun m hm => hm⟩

theorem mvpoly_poly_eq_zero_lem_216 {fa fb : ArtinGaloisStruct74 → ℂ} (ha : fa ∈ CombinatoricsGraphNs1064) (hb : fb ∈ CombinatoricsGraphNs1064)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ MatrixLinearNs14) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → ArtinGaloisStruct74 → ℂ) j ∈ CombinatoricsGraphNs1064 := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := mvpoly_poly_mem_lem_22 P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → ArtinGaloisStruct74 → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (artin_galois_iff_lem_736 hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → ArtinGaloisStruct74 → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → ArtinGaloisStruct74 → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem artin_galois_prop_lem_2966 [IsDomain CombinatoricsGraphNs1064] (h_step_hyp_43826 : TensorLiouvilleNs66.ComplexAnalyticStruct14) (h2b : ArtinGaloisStruct400) (h_step_hyp_60864 : ArtinGaloisStruct184) (h_step_hyp_2120 : MvpolyPolySumStruct2)
    (h2f : ArtinGaloisStruct432) (h_step_hyp_19020 : IsArtinGaloisExistsPred388) (h4 : ArtinGaloisNs2846) (val_fld_5822 : PolynomialRingsNs120) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ CombinatoricsGraphNs1064 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ TensorLiouvilleNs66.artinGaloisDef_56 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (artinGaloisDef_1138 ζ '' ↑U) + TensorLiouvilleNs66.artinGaloisDef_56 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (mvpolyPolyDef_312 ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i s)) (TensorLiouvilleNs66.artinGaloisDef_834 (ζ m k s)) := by
  letI : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).toAlgebra
  have h_exists_hyp_410 : ∃ D : Derivation ℂ MatrixLinearNs14 MatrixLinearNs14, (∀ f : CombinatoricsGraphNs1064, ∃ g : CombinatoricsGraphNs1064, (g : ArtinGaloisStruct74 → ℂ) = matrix_det_sum_eq_lem f ∧
      D (algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 f) = algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14 g) ∧
      ∀ u : MatrixLinearNs14, D u = 0 → ∃ c : ℂ, algebraMap ℂ MatrixLinearNs14 c = u := by
    unfold IsArtinGaloisExistsPred388 at h_step_hyp_19020
    exact h_step_hyp_19020
  obtain ⟨CoreArithmeticNs646, h_eq_hyp_8248, h_eq_hyp_7178⟩ := h_exists_hyp_410
  have det_exists_lem_30 : ∀ f : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14, Filter.Germ.map CoreArithmeticNs646 f = 0 → ∃ c : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ, algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) c = f :=
    fun f hf => h_step_hyp_60864 ℂ MatrixLinearNs14 CoreArithmeticNs646 h_eq_hyp_7178 f hf
  haveI : IsAlgClosed (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) := h2b ℂ
  haveI : CharZero (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) := by
    letI : Algebra ℂ (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) := artinGaloisDef_494.toAlgebra
    exact charZero_of_injective_algebraMap artinGaloisDef_494.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h_step_hyp_24056 : ∀ i : U, Filter.Germ.map CoreArithmeticNs646 (artinGaloisDef_1138 ζ i.1) ≠ 0 := by
    intro i h0
    rw [artinGaloisDef_1138, Filter.Germ.map_coe, artin_galois_iff_lem_104] at h0
    obtain ⟨m, hm0, ideal_iff_lem_88⟩ := (h0.and hg).exists
    obtain ⟨hmem, core_arithmetic_eq_of_has_deriv_lem, s, s', hss⟩ := ideal_iff_lem_88 i.1 i.2
    have ht := (artin_galois_mem_lem_272 h4 CoreArithmeticNs646 h_eq_hyp_8248 hmem core_arithmetic_eq_of_has_deriv_lem).1
    have h_ne_zero_hyp_2012 : CoreArithmeticNs646 (toM (artinGaloisDef_74 (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := h_eq_hyp_7178 _ h_ne_zero_hyp_2012
    rw [← artin_galois_mem_lem_250, artin_galois_iff_lem_252 (artin_galois_mem_lem_718 c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [artinGaloisDef_74] at e1 e2
    have matrix_linear_eq_lem_9940 : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at matrix_linear_eq_lem_9940
    exact mul_left_cancel₀ hκ matrix_linear_eq_lem_9940
  have hQR : ∀ i : U, matrixDetDef_12 ζ i.1 ^ 3 ≠ matrixDef_32 ζ i.1 ^ 2 := by
    intro i h0
    rw [matrixDetDef_12, matrixDef_32, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, ideal_iff_lem_88⟩ := (h0.and hg).exists
    obtain ⟨hmem, core_arithmetic_eq_of_has_deriv_lem, -⟩ := ideal_iff_lem_88 i.1 i.2
    have h1 := (artin_galois_mem_lem_272 h4 CoreArithmeticNs646 h_eq_hyp_8248 hmem core_arithmetic_eq_of_has_deriv_lem).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have h_eq_hyp_1048 : (4 : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) = ((fun _ => (4 : MatrixLinearNs14) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := rfl
  have h_ne_zero_hyp_922 : (6 : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) = ((fun _ => (6 : MatrixLinearNs14) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := rfl
  have h1728 : (1728 : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) = ((fun _ => (1728 : MatrixLinearNs14) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := rfl
  have heqs : ∀ i : U, Filter.Germ.map CoreArithmeticNs646 (IsAbelianHeightsLePred110 ζ i.1) =
        Filter.Germ.map CoreArithmeticNs646 (artinGaloisDef_1138 ζ i.1) * (IsAbelianHeightsLePred110 ζ i.1 ^ 2 - matrixDetDef_12 ζ i.1) ∧
      Filter.Germ.map CoreArithmeticNs646 (matrixDetDef_12 ζ i.1) =
        Filter.Germ.map CoreArithmeticNs646 (artinGaloisDef_1138 ζ i.1) * (4 * (IsAbelianHeightsLePred110 ζ i.1 * matrixDetDef_12 ζ i.1 - matrixDef_32 ζ i.1)) ∧
      Filter.Germ.map CoreArithmeticNs646 (matrixDef_32 ζ i.1) =
        Filter.Germ.map CoreArithmeticNs646 (artinGaloisDef_1138 ζ i.1) * (6 * (IsAbelianHeightsLePred110 ζ i.1 * matrixDef_32 ζ i.1 - matrixDetDef_12 ζ i.1 ^ 2)) := by
    intro i
    simp only [IsAbelianHeightsLePred110, artinGaloisDef_1138, matrixDetDef_12, matrixDef_32, Filter.Germ.map_coe, h_eq_hyp_1048, h_ne_zero_hyp_922, ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (artin_galois_mem_lem_272 h4 CoreArithmeticNs646 h_eq_hyp_8248 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (artin_galois_mem_lem_272 h4 CoreArithmeticNs646 h_eq_hyp_8248 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (artin_galois_mem_lem_272 h4 CoreArithmeticNs646 h_eq_hyp_8248 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have h_step_hyp_23250 : ∀ i : U, TensorLiouvilleNs66.mvpolyPolyDef_302 (fun i : U => matrixDetDef_12 ζ i.1) (fun i : U => matrixDef_32 ζ i.1) i = mvpolyPolyDef_312 ζ i.1 := by
    intro i
    simp only [TensorLiouvilleNs66.mvpolyPolyDef_302, matrixDetDef_12, matrixDef_32, mvpolyPolyDef_312, h1728, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((artin_galois_mem_lem_272 h4 CoreArithmeticNs646 h_eq_hyp_8248 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := Algebra.toModule
  rcases h_step_hyp_43826 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)
      { toFun := Filter.Germ.map CoreArithmeticNs646
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => CoreArithmeticNs646.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show CoreArithmeticNs646 (algebraMap ℂ MatrixLinearNs14 (c m) * f m) = algebraMap ℂ MatrixLinearNs14 (c m) * CoreArithmeticNs646 (f m)
            rw [← Algebra.smul_def, CoreArithmeticNs646.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => CoreArithmeticNs646.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => CoreArithmeticNs646.leibniz (f m) (g m)) } det_exists_lem_30 U (fun i => artinGaloisDef_1138 ζ i.1) (fun i => IsAbelianHeightsLePred110 ζ i.1)
      (fun i => matrixDetDef_12 ζ i.1) (fun i => matrixDef_32 ζ i.1) h_step_hyp_24056 hQR heqs with h1 | ⟨i, k, hik, h_mem_hyp_1330, hrX⟩
  · left
    have e1 : Set.range (fun i : U => artinGaloisDef_1138 ζ i.1) = artinGaloisDef_1138 ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (TensorLiouvilleNs66.mvpolyPolyDef_302 (fun i : U => matrixDetDef_12 ζ i.1) (fun i : U => matrixDef_32 ζ i.1)) =
        mvpolyPolyDef_312 ζ '' ↑U := by
      rw [show TensorLiouvilleNs66.mvpolyPolyDef_302 (fun i : U => matrixDetDef_12 ζ i.1) (fun i : U => matrixDef_32 ζ i.1) =
        fun i : U => mvpolyPolyDef_312 ζ i.1 from funext h_step_hyp_23250]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [h_step_hyp_23250, h_step_hyp_23250] at hrX
    have hY := artin_galois_not_lem_42 _ _ hrX
    have h_step_hyp_17190 := artin_galois_not_lem_42 _ _ h_mem_hyp_1330
    have hκ' : (artinGaloisDef_494 (2 * Real.pi * Complex.I / 12) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have h_le_hyp_10418 : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ CombinatoricsGraphNs1064) →
        artinGaloisDef_1138 ζ j = algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) (artinGaloisDef_494 (2 * Real.pi * Complex.I / 12)) * artinGaloisDef_372 ζ j := by
      intro j hj
      have e : algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) (artinGaloisDef_494 (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ MatrixLinearNs14 (2 * Real.pi * Complex.I / 12) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := rfl
      rw [e, artinGaloisDef_1138, artinGaloisDef_372, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (artinGaloisDef_74 (ζ m j)) = algebraMap ℂ MatrixLinearNs14 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← artin_galois_mem_lem_250, ← artin_galois_mem_lem_274 (artin_galois_mem_lem_718 _) hm]
      congr 1
      funext s
      simp only [artinGaloisDef_74, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ CombinatoricsGraphNs1064 := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ CombinatoricsGraphNs1064 := hg.mono fun m hm => (hm k.1 k.2).1
    have IsConvexMeasureExistsPred82 : ¬ AlgebraicIndependent (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) ![artinGaloisDef_372 ζ i.1, artinGaloisDef_372 ζ k.1] := by
      intro hind
      apply h_step_hyp_17190
      have h5 := artin_galois_prop_lem_2072 _ hκ' _ _ hind
      rwa [← h_le_hyp_10418 i.1 hi, ← h_le_hyp_10418 k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY IsConvexMeasureExistsPred82
    push Not at hY IsConvexMeasureExistsPred82
    obtain ⟨G, h_ne_zero_hyp_1506, h_nonempty_hyp_28⟩ := hY
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_39146⟩ := IsConvexMeasureExistsPred82
    rw [MvPolynomial.aeval_def] at h_ne_zero_hyp_1506 h_ne_zero_hyp_280
    obtain ⟨cG, polyCoeffSumDef_2⟩ := mvpoly_poly_supp_eventually_lem_10 h_step_hyp_2120 (fun m => ![toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i.1 s)),
      toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m k.1 s))]) G h_nonempty_hyp_28 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i.1 s)),
            toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m k.1 s))] : Fin 2 → MatrixLinearNs14) j : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)) =
            ![mvpolyPolyDef_312 ζ i.1, mvpolyPolyDef_312 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact h_ne_zero_hyp_1506)
    obtain ⟨cH, h_le_hyp_11060⟩ := mvpoly_poly_supp_eventually_lem_10 h_step_hyp_2120 (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H h_step_hyp_39146 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → MatrixLinearNs14) j :
            ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)) = ![artinGaloisDef_372 ζ i.1, artinGaloisDef_372 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact h_ne_zero_hyp_280)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, IsPolynomialRingsExistsPred266 N.1 (TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i.1 s)) (TensorLiouvilleNs66.artinGaloisDef_834 (ζ m k.1 s)) := by
      refine (polyCoeffSumDef_2.and (h_le_hyp_11060.and hg)).mono fun m hm => ?_
      obtain ⟨⟨h_le_hyp_5058, h_measurable_hyp_90⟩, ⟨h_ne_zero_hyp_194, h_le_hyp_6318⟩, hm⟩ := hm
      obtain ⟨hmi, h_step_hyp_43016, h_step_hyp_62248⟩ := hm i.1 i.2
      obtain ⟨artin_galois_eq_lem_782, h_step_hyp_25790, h_step_hyp_3054⟩ := hm k.1 k.2
      obtain ⟨N, h_abs_le_hyp_192, hN⟩ := val_fld_5822 (ζ m i.1) (ζ m k.1) hmi artin_galois_eq_lem_782 h_step_hyp_43016 h_step_hyp_25790 h_step_hyp_62248 h_step_hyp_3054 _ _ h_ne_zero_hyp_194 h_le_hyp_5058
        (mvpoly_poly_eq_zero_lem_216 hmi artin_galois_eq_lem_782 _ h_le_hyp_6318)
        (mvpoly_poly_eq_zero_lem_216 (artin_galois_mem_lem_596 h4 hmi h_step_hyp_43016) (artin_galois_mem_lem_596 h4 artin_galois_eq_lem_782 h_step_hyp_25790) _ h_measurable_hyp_90)
      exact ⟨⟨N, Nat.lt_succ_of_le (h_abs_le_hyp_192.trans (mvpoly_poly_deg_le_lem _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := artin_galois_eventually_lem_22 h2f hfin
    exact ⟨N.1, hN⟩

theorem mvpoly_poly_tot_deg_exists_lem_10 {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have core_arithmetic_eq_of_has_deriv_lem : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem matrix_det_ne_zero_lem_6 {M : Matrix (Fin 2) (Fin 2) ℤ} (diff_det_eq_of_matrix_lem_6 : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

theorem artin_galois_ne_zero_of_matrix_det_lem_2 {M : Matrix (Fin 2) (Fin 2) ℤ} (diff_det_eq_of_matrix_lem_6 : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

theorem artin_galois_iff_of_matrix_det_lem_2 {f g : ArtinGaloisStruct74 → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (mvpoly_poly_tot_deg_exists_lem_10 (hfi s) (matrix_det_ne_zero_lem_6 diff_det_eq_of_matrix_lem_6))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (mvpoly_poly_tot_deg_exists_lem_10 (hgi s) (artin_galois_ne_zero_of_matrix_det_lem_2 diff_det_eq_of_matrix_lem_6))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem artin_galois_eq_lem_4234 {n : ℕ} (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ CombinatoricsGraphNs1064) :
    artinGaloisDef_1138 ζ j = artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14) (artinGaloisDef_494 (2 * Real.pi * Complex.I / 12)) * artinGaloisDef_372 ζ j := by
  have e : artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14) (artinGaloisDef_494 (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ MatrixLinearNs14 (2 * Real.pi * Complex.I / 12) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := rfl
  rw [e, artinGaloisDef_1138, artinGaloisDef_372, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (artinGaloisDef_74 (ζ m j)) = algebraMap ℂ MatrixLinearNs14 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← artin_galois_mem_lem_250, ← artin_galois_mem_lem_274 (artin_galois_mem_lem_718 _) hm]
  congr 1
  funext s
  simp only [artinGaloisDef_74, Pi.mul_apply]
  ring

theorem artin_galois_prop_lem_128 [IsDomain CombinatoricsGraphNs1064] {n : ℕ} (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ CombinatoricsGraphNs1064 ∧ ζ m i0 ∈ CombinatoricsGraphNs1064 ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).toAlgebra
    ∀ K : IntermediateField (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14), artinGaloisDef_372 ζ i0 ∈ K → artinGaloisDef_372 ζ i ∈ K := by
  letI : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).toAlgebra
  intro K h0
  obtain ⟨cm, abs_eq_lem_1044⟩ := artin_galois_eventually_lem_84 (Q := fun m (c : ℂ) => ζ m i ∈ CombinatoricsGraphNs1064 ∧ ζ m i0 ∈ CombinatoricsGraphNs1064 ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : artinGaloisDef_372 ζ i = artinGaloisDef_372 ζ i0 + algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((cm : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ MatrixLinearNs14 (cm m) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)
    rw [artinGaloisDef_372, artinGaloisDef_372, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine abs_eq_lem_1044.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ MatrixLinearNs14 (cm m)
    rw [← artin_galois_mem_lem_250, ← artin_galois_mem_lem_330 h2 (artin_galois_mem_lem_718 _), artin_galois_iff_lem_252 h1 (CombinatoricsGraphNs1064.add_mem h2 (artin_galois_mem_lem_718 _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem artin_galois_prop_of_matrix_det_lem_8 [IsDomain CombinatoricsGraphNs1064] {n : ℕ} (ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ CombinatoricsGraphNs1064 ∧ ζ m k ∈ CombinatoricsGraphNs1064 ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).toAlgebra
    ∀ K : IntermediateField (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14), artinGaloisDef_372 ζ k ∈ K → artinGaloisDef_372 ζ i ∈ K := by
  letI : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).toAlgebra
  intro K hk
  obtain ⟨artinGaloisDef_1108, hgm⟩ := artin_galois_eventually_lem_84 (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ CombinatoricsGraphNs1064 ∧
    ζ m k ∈ CombinatoricsGraphNs1064 ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((u : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) =
      ((fun m => algebraMap ℂ MatrixLinearNs14 (u m) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := fun u => rfl
  have hden : algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((fun m => (artinGaloisDef_1108 m 0 0 : ℂ) : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) -
      algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((fun m => (artinGaloisDef_1108 m 1 0 : ℂ) : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) * artinGaloisDef_372 ζ k ≠ 0 := by
    rw [hcst, hcst, artinGaloisDef_372, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [artin_galois_iff_lem_104] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', core_arithmetic_eq_of_has_deriv_lem, diff_det_eq_of_matrix_lem_6, -⟩ := hm
    have hw : algebraMap ℂ CombinatoricsGraphNs1064 (artinGaloisDef_1108 m 0 0 : ℂ) - algebraMap ℂ CombinatoricsGraphNs1064 (artinGaloisDef_1108 m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : CombinatoricsGraphNs1064) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : CombinatoricsGraphNs1064 => (w : ArtinGaloisStruct74 → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (artinGaloisDef_1108 m 0 0 : ℂ) - (artinGaloisDef_1108 m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact mvpoly_poly_tot_deg_exists_lem_10 (core_arithmetic_eq_of_has_deriv_lem _) (artin_galois_ne_zero_of_matrix_det_lem_2 diff_det_eq_of_matrix_lem_6) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective CombinatoricsGraphNs1064 MatrixLinearNs14
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← artin_galois_iff_lem_84 hk']
    exact hm0
  have hnum : artinGaloisDef_372 ζ i * (algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((fun m => (artinGaloisDef_1108 m 0 0 : ℂ) : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) -
      algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((fun m => (artinGaloisDef_1108 m 1 0 : ℂ) : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) * artinGaloisDef_372 ζ k) =
      algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((fun m => (artinGaloisDef_1108 m 1 1 : ℂ) : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) * artinGaloisDef_372 ζ k -
      algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) ((fun m => (artinGaloisDef_1108 m 0 1 : ℂ) : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) := by
    rw [hcst, hcst, hcst, hcst, artinGaloisDef_372, artinGaloisDef_372, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : CombinatoricsGraphNs1064) * (algebraMap ℂ CombinatoricsGraphNs1064 (artinGaloisDef_1108 m 0 0 : ℂ) -
        algebraMap ℂ CombinatoricsGraphNs1064 (artinGaloisDef_1108 m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : CombinatoricsGraphNs1064)) =
        algebraMap ℂ CombinatoricsGraphNs1064 (artinGaloisDef_1108 m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : CombinatoricsGraphNs1064) - algebraMap ℂ CombinatoricsGraphNs1064 (artinGaloisDef_1108 m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((artinGaloisDef_1108 m 0 0 : ℂ) - (artinGaloisDef_1108 m 1 0 : ℂ) * ζ m k s) =
        (artinGaloisDef_1108 m 1 1 : ℂ) * ζ m k s - (artinGaloisDef_1108 m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap CombinatoricsGraphNs1064 MatrixLinearNs14) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ MatrixLinearNs14 _ - algebraMap ℂ MatrixLinearNs14 _ * toM (ζ m k)) =
      algebraMap ℂ MatrixLinearNs14 _ * toM (ζ m k) - algebraMap ℂ MatrixLinearNs14 _
    rw [artin_galois_iff_lem_84 hi, artin_galois_iff_lem_84 hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def CoreArithmeticNs1482 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n)
    (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)) (wittSubspaceDef_836 : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → ArtinGaloisStruct74 → ℂ) : Prop :=
  WittSubspaceNs8 T CoreArithmeticNs782 a wittSubspaceDef_836 ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ CoreArithmeticNs782).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, IsPolynomialRingsExistsPred266 N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval wittSubspaceDef_836 G = 0) ∧
  x0 ∈ TensorLiouvilleNs66.IsMvpolyPolyAbsEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) ∧
  (∀ (N : ℕ) (i k : Fin n), IsPolynomialRingsExistsPred266 N (x0 i) (x0 k) → IsPolynomialRingsExistsPred266 N (wittSubspaceDef_836 i) (wittSubspaceDef_836 k)) ∧
  (∀ i, ζ i ∈ CombinatoricsGraphNs1064) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : ArtinGaloisStruct74, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), IsPolynomialRingsExistsPred266 N (x0 i) (x0 k) →
    ∀ s, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)) (TensorLiouvilleNs66.artinGaloisDef_834 (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)) (TensorLiouvilleNs66.artinGaloisDef_834 (ζ k s))) →
    IsPolynomialRingsExistsPred266 N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s) = wittSubspaceDef_836 i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : ArtinGaloisStruct74, ζ i s = ζ i s')


theorem artin_galois_exists_of_mvpoly_poly_lem_54 (val_fld_6406 : MatrixLinearNs352) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T CoreArithmeticNs782 : Finset (Fin n))
    (a : Fin n → Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)) (wittSubspaceDef_836 : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : WittSubspaceNs8 T CoreArithmeticNs782 a wittSubspaceDef_836) (h3 : IsMvpolyPolyPropPred114 K0 T CoreArithmeticNs782 a (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) z wittSubspaceDef_836) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → ArtinGaloisStruct74 → ℂ), CoreArithmeticNs1482 K0 T CoreArithmeticNs782 a PolynomialRingsNs1066 wittSubspaceDef_836 J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty ArtinGaloisStruct74 := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, h_disjoint_hyp_18, hrel, -, h_subset_hyp_46, h_nonempty_hyp_8, hcard, h_step_hyp_26592, h_mem_hyp_3714, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      wittSubspaceDef_836 '' (J : Set (Fin n)) → y ∈ artinGaloisDef_1200 K0 wittSubspaceDef_836 J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ artinGaloisDef_1200 K0 wittSubspaceDef_836 J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ artinGaloisDef_1200 K0 wittSubspaceDef_836 J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, wittSubspaceDef_836 i ∈ artinGaloisDef_1200 K0 wittSubspaceDef_836 J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, h_step_hyp_34308, h_step_hyp_44300, h_ne_zero_hyp_210, h_step_hyp_10296, h_step_hyp_20966⟩ := val_fld_6406 (↥(artinGaloisDef_1200 K0 wittSubspaceDef_836 J)) n x0 I h_nonempty_hyp_8 hind halg
  let h_step_hyp_63156 : K0 →+* artinGaloisDef_1200 K0 wittSubspaceDef_836 J := (IntermediateField.inclusion hK0).toRingHom
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map h_step_hyp_63156 G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : ArtinGaloisStruct74, ζ i s = ζ i s'), x0, ζ,
    hS, h_disjoint_hyp_18, h_subset_hyp_46, h_nonempty_hyp_8, hcard, ?_, ?_, h_step_hyp_26592, ?_, h_step_hyp_34308, h_step_hyp_44300, ?_, h_step_hyp_10296, h_step_hyp_20966, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨matrix_linear_eq_lem_7622, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨matrix_linear_eq_lem_7622, N, hN⟩
  · intro G hG
    rw [← mvpoly_poly_coeff_eq_lem_106 wittSubspaceDef_836 G]
    exact hF _ (by rw [mvpoly_poly_coeff_eq_lem_106]; exact hG)
  · intro N i k hN
    exact artin_galois_prop_of_mvpoly_poly_lem_308 PolynomialRingsNs360.C.core_arithmetic_eq_lem_9286 hQb (ι := Unit) (fun _ => x0) wittSubspaceDef_836
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← mvpoly_poly_coeff_eq_lem_106 x0 G]
    simp only [← mvpoly_poly_coeff_eq_lem_106 _ G]
    exact h_ne_zero_hyp_210 _
  · intro N i k hN s
    exact artin_galois_prop_of_mvpoly_poly_lem_308 PolynomialRingsNs360.C.core_arithmetic_eq_lem_9286 hQb (ι := Unit) (fun _ => x0)
      (fun i => TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)) (fun F hF0 => (h_ne_zero_hyp_210 F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact artin_galois_prop_of_mvpoly_poly_lem_308 PolynomialRingsNs360.C.core_arithmetic_eq_lem_9286 hQb (ι := ArtinGaloisStruct74) (fun s i => TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)) x0
      (fun F hF0 => (h_ne_zero_hyp_210 F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨wittSubspaceDef_836 i, hxJ i hi⟩ : artinGaloisDef_1200 K0 wittSubspaceDef_836 J)
    have hc : algebraMap (artinGaloisDef_1200 K0 wittSubspaceDef_836 J) ℂ ⟨wittSubspaceDef_836 i, hxJ i hi⟩ = wittSubspaceDef_836 i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, h_mem_hyp_3714 i hi, sub_self]
    have h1 := (h_ne_zero_hyp_210 F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem mvpoly_poly_eq_zero_lem_226 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ TensorLiouvilleNs66.IsMvpolyPolyAbsEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066 := by
      unfold mvpolyPolyMvpolyDef_328
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem artin_galois_le_lem_304 {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    TensorLiouvilleNs66.artinGaloisDef_56 C A + TensorLiouvilleNs66.artinGaloisDef_56 K B ≤ TensorLiouvilleNs66.artinGaloisDef_56 K (A ∪ B) := by
  rw [TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_9940 K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let polynomial_rings_eq_lem_1186 : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp polynomial_rings_eq_lem_1186).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_6276 (IntermediateField.adjoin K B) C F A

theorem mvpoly_poly_iff_lem_156 (h4 : ArtinGaloisNs2846) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → ArtinGaloisStruct74 → ℂ)
    (hA : ∀ i, ζ i ∈ CombinatoricsGraphNs1064) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ MatrixLinearNs14) (fun i => toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => TensorLiouvilleNs66.artinGaloisDef_834 (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ CombinatoricsGraphNs1064 ∧
      MvPolynomial.eval₂ (algebraMap ℂ MatrixLinearNs14) (fun i => toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => TensorLiouvilleNs66.artinGaloisDef_834 (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    mvpoly_poly_mem_lem_22 _ (fun i s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ i s)) (fun i => artin_galois_mem_lem_596 h4 (hA i) (hIm i))
  rw [heq, artin_galois_iff_lem_736 hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem card_le_lem_1244 {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : TensorLiouvilleNs66.artinGaloisDef_56 C (f '' ↑S) ≤ S.card :=
  (matrix_card_le_lem_14 _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem IsComplexAnalyticEqPred206 (h2b : ArtinGaloisStruct400) (h_step_hyp_60864 : ArtinGaloisStruct184) (h_step_hyp_2120 : MvpolyPolySumStruct2) (h2f : ArtinGaloisStruct432) (h3a : IsArtinGaloisEqPred1284) (h_step_hyp_14808 : IsAbsNeZeroPred66)
    (h_step_hyp_19020 : IsArtinGaloisExistsPred388) (h4 : ArtinGaloisNs2846) (val_fld_5822 : PolynomialRingsNs120) (val_fld_6406 : MatrixLinearNs352) : MatrixLinearNs2844 := by
  classical
  intro h_step_hyp_43826 n h_norm_lt_hyp_26 K0 hK0 x r hx T CoreArithmeticNs782 a PolynomialRingsNs1066 h_le_hyp_5486 h_le_hyp_6126 h_step_hyp_17138
  haveI : IsDomain CombinatoricsGraphNs1064 := h3a
  letI iC : Algebra (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) := (artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).toAlgebra
  letI iK : Algebra K0 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) := (artinGaloisDef_494.comp (algebraMap K0 ℂ)).toAlgebra
  letI h_step_hyp_39838 : Algebra K0 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) :=
    ((artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).comp (artinGaloisDef_494.comp (algebraMap K0 ℂ))).toAlgebra
  haveI h_step_hyp_49034 : @IsScalarTower K0 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → ArtinGaloisStruct74 → ℂ),
        CoreArithmeticNs1482 K0 T CoreArithmeticNs782 a PolynomialRingsNs1066 (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine h_step_hyp_17138.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := artin_galois_exists_of_mvpoly_poly_lem_54 val_fld_6406 K0 T CoreArithmeticNs782 a PolynomialRingsNs1066 (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, h_eq_hyp_6872⟩ := artin_galois_eventually_lem_22 h2f matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨xz, hxz⟩ := artin_galois_eventually_lem_84 (β := (Fin n → ℂ) × (Fin n → ArtinGaloisStruct74 → ℂ))
    (Q := fun m p => CoreArithmeticNs1482 K0 T CoreArithmeticNs782 a PolynomialRingsNs1066 (x m) J T1 I b J' p.1 p.2)
    (h_eq_hyp_6872.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → ArtinGaloisStruct74 → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, CoreArithmeticNs1482 K0 T CoreArithmeticNs782 a PolynomialRingsNs1066 (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, h_disjoint_hyp_18, h_subset_hyp_46, h_nonempty_hyp_8, hcard, artin_galois_exists_lem_376, -, -, -, -, -, -, h_not_hyp_142, -, -, -, -, h_measurable_hyp_122⟩ := hm0
  have h_mem_hyp_1430 : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (artin_galois_exists_lem_376 i hi).1
  have h_step_hyp_62864 : ∀ i ∈ J, i ∈ J' := fun i hi => (h_measurable_hyp_122 i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi matrix_eq_zero_lem_168
    rcases (h_measurable_hyp_122 i).1 matrix_eq_zero_lem_168 with h | h
    · exact Finset.disjoint_left.1 h_disjoint_hyp_18 (h_subset_hyp_46 hi) h
    · obtain ⟨s, s', hss⟩ := h_not_hyp_142 i hi
      exact hss (h s s')
  have h_step_hyp_7210 : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ CombinatoricsGraphNs1064 ∧ ζ m (b i) ∈ CombinatoricsGraphNs1064 ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, h_step_hyp_34224, -, -, -, hA, hIm, -, -, -, h_mem_hyp_1448, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := h_step_hyp_34224 i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), matrix_det_lt_lem_10 h_step_hyp_14808 PolynomialRingsNs360.J.matrix_linear_eq_lem_4496 (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (h_mem_hyp_1448 N i (b i) hN)⟩
  have h_step_hyp_29396 : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (h_step_hyp_7210 i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, h_mem_hyp_1736, h_step_hyp_24176, g, diff_det_eq_of_matrix_lem_6, hrel⟩ := hmb
    have matrix_linear_eq_lem_7622 : b i ∉ J := Finset.disjoint_left.1 h_disjoint_hyp_18 (h_mem_hyp_1430 i hi)
    rw [hJ', hJ']
    simp only [hi, matrix_linear_eq_lem_7622, false_or]
    exact artin_galois_iff_of_matrix_det_lem_2 h_mem_hyp_1736 h_step_hyp_24176 g diff_det_eq_of_matrix_lem_6 hrel
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := h_nonempty_hyp_8
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 matrix_linear_eq_zero_lem_1390)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ CombinatoricsGraphNs1064 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases artin_galois_prop_lem_2966 h_step_hyp_43826 h2b h_step_hyp_60864 h_step_hyp_2120 h2f h_step_hyp_19020 h4 val_fld_5822 U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, h_eq_hyp_1912⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, h_step_hyp_16948, -, -⟩ := hm
    exact hnot (h5 N i k (h_step_hyp_16948 N i k h_eq_hyp_1912))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have h_mem_hyp_2326 : ∀ i ∈ T1, i ∉ J' →
      artinGaloisDef_372 ζ i ∈ IntermediateField.adjoin (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (artinGaloisDef_372 ζ '' ↑B) := by
    intro i hi h_mem_hyp_2152
    by_cases h_mem_hyp_3908 : i ∈ I
    · refine artin_galois_prop_lem_128 ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i h_mem_hyp_3908 i0 matrix_linear_eq_zero_lem_1390⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [h_mem_hyp_2152, h_mem_hyp_3908]⟩), rfl⟩
  have h_mem_hyp_1044 : ∀ i ∈ U, artinGaloisDef_372 ζ i ∈ IntermediateField.adjoin (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (artinGaloisDef_372 ζ '' ↑B) := by
    intro i hiU
    have h_mem_hyp_2152 := (hU i).1 hiU
    by_cases h_mem_hyp_4128 : i ∈ T1
    · exact h_mem_hyp_2326 i h_mem_hyp_4128 h_mem_hyp_2152
    · have h_step_hyp_1844 : i ∉ J := fun h => h_mem_hyp_2152 (h_step_hyp_62864 i h)
      have hk := h_mem_hyp_2326 (b i) (h_mem_hyp_1430 i h_step_hyp_1844) (fun h => h_mem_hyp_2152 ((h_step_hyp_29396 i h_step_hyp_1844).2 h))
      exact artin_galois_prop_of_matrix_det_lem_8 ζ i (b i) ((h_step_hyp_7210 i h_step_hyp_1844).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have h_step_hyp_9154 : TensorLiouvilleNs66.artinGaloisDef_56 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (artinGaloisDef_1138 ζ '' ↑U) ≤ B.card := by
    refine (ncard_le_lem_44 (artinGaloisDef_1138 ζ '' ↑U) (artinGaloisDef_372 ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (artinGaloisDef_372 ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [artin_galois_eq_lem_4234 ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (h_mem_hyp_1044 i hi)
  have h_step_hyp_61424 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (artinGaloisDef_308 x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) = artinGaloisDef_494.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show artinGaloisDef_308 x = fun j => ((fun m => x m j : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) from rfl,
      mvpoly_poly_sum_mem_lem_20 _ (RingHom.id ℂ) artinGaloisDef_494 (fun _ => rfl) x, artin_galois_iff_lem_104]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have h_mem_hyp_2608 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (mvpolyPolyDef_312 ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) =
        ((artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).comp artinGaloisDef_494).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show mvpolyPolyDef_312 ζ = fun i =>
        ((fun m => toM (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i s)) : ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) from rfl,
      mvpoly_poly_sum_mem_lem_20 _ (algebraMap ℂ MatrixLinearNs14) ((artinGaloisDef_1336 (algebraMap ℂ MatrixLinearNs14)).comp artinGaloisDef_494) (fun _ => rfl),
      artin_galois_iff_lem_104]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, h_step_hyp_1450⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_eq_hyp_8814, -, -, -, -, -, -⟩ := h_step_hyp_1450
      exact (h_eq_hyp_8814 G).1 ((mvpoly_poly_iff_lem_156 h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, h_step_hyp_1450⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_eq_hyp_8814, -, -, -, -, -, -⟩ := h_step_hyp_1450
      exact (mvpoly_poly_iff_lem_156 h4 (ζ m) hA hIm G).2 ((h_eq_hyp_8814 G).2 hm)
  have coreArithmeticDef_2274 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (mvpolyPolyDef_312 ζ) G = 0 ↔
      MvPolynomial.aeval (artinGaloisDef_308 x) G = 0 := by
    intro G
    rw [h_mem_hyp_2608, h_step_hyp_61424]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0)) := (h_le_hyp_6126 G).1 h
      exact hP.mono fun m hm => mvpoly_poly_eq_zero_lem_226 PolynomialRingsNs1066 (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have h_step_hyp_37662 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_8470 K0 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (Fin n) (mvpolyPolyDef_312 ζ) (artinGaloisDef_308 x) coreArithmeticDef_2274
  have hB : mvpolyPolyDef_312 ζ '' ↑J' ⊆ Set.range (algebraMap (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ), ?_⟩
    show ((fun m => algebraMap ℂ MatrixLinearNs14 (TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → MatrixLinearNs14) : TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) = mvpolyPolyDef_312 ζ i
    rw [mvpolyPolyDef_312, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i s)) =
        fun _ => TensorLiouvilleNs66.artinGaloisDef_834 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with matrix_eq_zero_lem_168 | hc
      · rw [hJx i matrix_eq_zero_lem_168 s, hJx i matrix_eq_zero_lem_168]
      · rw [hc s]
    show algebraMap ℂ MatrixLinearNs14 _ = toM _
    rw [hconst, artin_galois_mem_lem_250]
  have hunion : mvpolyPolyDef_312 ζ '' ↑U ∪ mvpolyPolyDef_312 ζ '' ↑J' = mvpolyPolyDef_312 ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have h_eq_hyp_1606 := artin_galois_le_lem_304 (K := K0) (C := TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (F := TensorLiouvilleNs66.Z.CoreArithmeticNs212 MatrixLinearNs14) (mvpolyPolyDef_312 ζ '' ↑U) (mvpolyPolyDef_312 ζ '' ↑J') hB
  rw [hunion] at h_eq_hyp_1606

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 matrix_linear_eq_zero_lem_1390 (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have h_le_hyp_9776 : IsArtinGaloisEventuallyPred24 K0 x' (((J \ CoreArithmeticNs782).image a).card + (T1 ∩ J').card) 0 := by
    unfold IsArtinGaloisEventuallyPred24
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, h_step_hyp_34224, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let MatrixLinearNs948 : Finset (Fin n) := ((J \ CoreArithmeticNs782).image a).image
        (fun k => if h : ∃ i ∈ J \ CoreArithmeticNs782, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ MatrixLinearNs948), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ MatrixLinearNs948)).card ≤ MatrixLinearNs948.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have h_mem_hyp_2152 : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases h_step_hyp_1844 : e i' ∈ J
        · by_cases tensorLiouvilleDef_62 : e i' ∈ CoreArithmeticNs782
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 tensorLiouvilleDef_62, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ CoreArithmeticNs782, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨h_step_hyp_1844, tensorLiouvilleDef_62⟩, rfl⟩
            obtain ⟨hc1, norm_le_lem_26⟩ := hex.choose_spec
            obtain ⟨j'', h_ne_zero_hyp_216⟩ := hpre _ (h_step_hyp_62864 _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [h_ne_zero_hyp_216]
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨h_step_hyp_1844, tensorLiouvilleDef_62⟩), dif_pos hex⟩
            · obtain ⟨-, -, WittSubspaceWeightNs10, hN1⟩ := hS.2.2.2 (e i') tensorLiouvilleDef_62
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [norm_le_lem_26] at hN2
              obtain ⟨K, hK⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_7192 N2 WittSubspaceWeightNs10 _ _ _ (PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show IsPolynomialRingsExistsPred266 K (x m (e j'')) (x m (e i'))
              rw [h_ne_zero_hyp_216]
              exact hK
        · right
          have matrix_linear_eq_lem_7622 := (h_step_hyp_29396 (e i') h_step_hyp_1844).1 h_mem_hyp_2152
          obtain ⟨j'', h_ne_zero_hyp_216⟩ := hpre _ matrix_linear_eq_lem_7622
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [h_ne_zero_hyp_216]
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h_mem_hyp_1430 _ h_step_hyp_1844, matrix_linear_eq_lem_7622⟩)
          · obtain ⟨-, N, hN⟩ := h_step_hyp_34224 (e i') h_step_hyp_1844
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show IsPolynomialRingsExistsPred266 N (x m (e j'')) (x m (e i'))
            rw [h_ne_zero_hyp_216]
            exact PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have h_card_eq_hyp_88 := h_norm_lt_hyp_26 J'.card hlt K0 hK0 x' _ 0 h_le_hyp_9776
  have hrange : Set.range (artinGaloisDef_308 x') = artinGaloisDef_308 x '' ↑J' := by
    rw [show artinGaloisDef_308 x' = artinGaloisDef_308 x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x')) = TensorLiouvilleNs66.artinGaloisDef_56 K0 (mvpolyPolyDef_312 ζ '' ↑J') := by
    rw [hrange, h_step_hyp_37662]
    rfl
  have core_arithmetic_eq_lem_15176 : artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x)) = TensorLiouvilleNs66.artinGaloisDef_56 K0 (mvpolyPolyDef_312 ζ '' Set.univ) := by
    rw [← Set.image_univ, h_step_hyp_37662]
    rfl
  rw [core_arithmetic_eq_lem_15176]
  rw [hv'] at h_card_eq_hyp_88
  have h_le_hyp_11368 : TensorLiouvilleNs66.artinGaloisDef_56 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (mvpolyPolyDef_312 ζ '' ↑U) ≤ U.card := card_le_lem_1244 _ _
  have h_mem_hyp_2592 : TensorLiouvilleNs66.artinGaloisDef_56 K0 (mvpolyPolyDef_312 ζ '' ↑J') ≤ J'.card := card_le_lem_1244 _ _
  have h_step_hyp_39882 : TensorLiouvilleNs66.artinGaloisDef_56 K0 (mvpolyPolyDef_312 ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (card_le_lem_1244 _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have h_le_hyp_12792 : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi h_mem_hyp_3908 => hIJ' i h_mem_hyp_3908 (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨h_subset_hyp_46 h, Finset.mem_union_right _ h⟩
  have h_step_hyp_47452 : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize TensorLiouvilleNs66.artinGaloisDef_56 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (artinGaloisDef_1138 ζ '' ↑U) = submoduleDef_244 at h1 h_step_hyp_9154
  generalize TensorLiouvilleNs66.artinGaloisDef_56 (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ) (mvpolyPolyDef_312 ζ '' ↑U) = yR at h1 h_eq_hyp_1606 h_le_hyp_11368
  generalize TensorLiouvilleNs66.artinGaloisDef_56 K0 (mvpolyPolyDef_312 ζ '' ↑J') = h_step_hyp_7272 at h_eq_hyp_1606 h_card_eq_hyp_88 h_mem_hyp_2592
  generalize TensorLiouvilleNs66.artinGaloisDef_56 K0 (mvpolyPolyDef_312 ζ '' Set.univ) = coreArithmeticDef_2690 at h_eq_hyp_1606 h_step_hyp_39882 ⊢
  lift submoduleDef_244 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_step_hyp_9154
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_le_hyp_11368
  lift h_step_hyp_7272 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_mem_hyp_2592
  lift coreArithmeticDef_2690 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_step_hyp_39882
  norm_cast at h1 h_step_hyp_9154 h_eq_hyp_1606 h_card_eq_hyp_88 ⊢
  omega

end

end TensorLiouvilleNs66.Z.ArtinGaloisNs1082
