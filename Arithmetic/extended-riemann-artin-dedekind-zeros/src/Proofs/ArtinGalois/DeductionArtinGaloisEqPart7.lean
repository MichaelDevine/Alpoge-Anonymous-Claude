import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart12
import Proofs.CoreArithmetic.DeductionCardEq606
import Proofs.CoreArithmetic.DeductionCardIff16
import Proofs.CoreArithmetic.DeductionCoreArithmeticNonempty
import Proofs.WittSubspace.DeductionWittSubspaceEqPart5
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart19
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart6
import Proofs.WittSubspace.DeductionSchemesCurves270

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma artin_galois_eq_lem_144 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((artinGaloisDef_230 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((artinGaloisDef_230 φ H h) ^ (k + 1)) x : A)
        = (((artinGaloisDef_230 φ H h) ^ k) (artinGaloisDef_230 φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl

private lemma artin_galois_eq_lem_5888 (σ : Gal(M/K)) (k : ℕ) (x : Additive (infPlaceDef_28 M)) :
    ((((((artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ)) ^ k) x).toMul :
      infPlaceDef_28 M) : Mˣ) : M) = (σ ^ k) (((x.toMul : infPlaceDef_28 M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ)) ^ (k + 1)) x).toMul :
          infPlaceDef_28 M) : Mˣ) : M)
        = ((((((artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ)) ^ k)
            (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ) x)).toMul :
            infPlaceDef_28 M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : infPlaceDef_28 M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : infPlaceDef_28 M) : Mˣ) : M) := by rw [pow_succ]; rfl

theorem finrank_card_eq_lem_6 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    IsCoreArithmeticEqPred2728 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ)) (Module.finrank K M) ∧
      cardDef_8 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ))
        (Module.finrank K M) = (2 ^ (IsInfPlaceIdealExistsPred K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with h_step_hyp_57984
  set σA := artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ) with h_step_hyp_31414
  set σS := artinGaloisDef_230 (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (sumDef_206 (InfinitePlace M))
    (witt_subspace_mem_lem_448 _) with h_log_height_hyp_40
  have hn : σ ^ n = 1 := by
    rw [h_step_hyp_57984, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (artin_galois_eq_lem_5888 σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, h_cont_hyp_16, hψ⟩ := inf_place_eq_zero_lem_4 σ
  set T := AddCommGroup.torsion (Additive (infPlaceDef_28 M)) with h_step_hyp_58650
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set h_eq_hyp_8406 := artinGaloisDef_230 σA T hT with h_step_hyp_59844
  have : Finite T := witt_subspace_eq_lem_1802
  have h_step_hyp_19836 : h_eq_hyp_8406 ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (artin_galois_eq_lem_144 σA T hT n t).trans (by rw [hA]; rfl)
  set h_step_hyp_30956 : AddMonoid.End (sumDef_206 (InfinitePlace M) × T) := AddMonoidHom.prodMap σS h_eq_hyp_8406 with h_step_hyp_49362
  set Φ : sumDef_206 (InfinitePlace M) × T →+ Additive (infPlaceDef_28 M) := ψ.coprod T.subtype with h_step_hyp_55298
  have hΦ : ∀ p, Φ (h_step_hyp_30956 p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((h_eq_hyp_8406 t : T) : Additive (infPlaceDef_28 M)) = σA (ψ f + (t : Additive (infPlaceDef_28 M)))
    rw [map_add, h_cont_hyp_16 f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (infPlaceDef_28 M)) = 0 := h
    have h1 : ψ f = -(t : Additive (infPlaceDef_28 M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (infPlaceDef_28 M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with h_step_hyp_14890
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨h_step_hyp_30956 p, hΦ p⟩
  set h_step_hyp_26572 := artinGaloisDef_230 σA H hH with h_mem_hyp_1098
  have : H.FiniteIndex := by
    have := witt_subspace_finite_of_inf_place_lem ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [h_step_hyp_55298]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [h_step_hyp_55298]⟩
  obtain ⟨h_log_height_sum_le_hyp_6, h_ne_zero_hyp_4⟩ := core_arithmetic_iff_lem_316 σA n hA H h_step_hyp_26572 (fun _ => rfl)
  let e : (sumDef_206 (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (h_step_hyp_30956 a) = h_step_hyp_26572 (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := core_arithmetic_nonempty_lem_6 h_step_hyp_30956 h_step_hyp_26572 n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := core_arithmetic_nonempty_lem_10 σS h_eq_hyp_8406 h_step_hyp_30956 (fun _ => rfl) n
  obtain ⟨⟨val_fld_2864, val_fld_5822⟩, h_step_hyp_43328⟩ := core_arithmetic_eq_lem_13598 h_eq_hyp_8406 n h_step_hyp_19836
  obtain ⟨⟨hS0, hS1⟩, h_mem_hyp_2486⟩ := inf_place_finrank_card_eq_lem_2 σ hσ
  let linear_recurrence_eq_lem_96 : CardStruct h_step_hyp_26572 n ≃ CardStruct σS n × CardStruct h_eq_hyp_8406 n := (e0.symm.trans p0).toEquiv
  let f1 : CoreArithmeticStruct458 h_step_hyp_26572 n ≃ CoreArithmeticStruct458 σS n × CoreArithmeticStruct458 h_eq_hyp_8406 n := (e1.symm.trans p1).toEquiv
  have hfH : IsCoreArithmeticEqPred2728 h_step_hyp_26572 n := ⟨Finite.of_equiv _ linear_recurrence_eq_lem_96.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨h_log_height_sum_le_hyp_6.mp hfH, ?_⟩
  rw [← h_ne_zero_hyp_4, ← h_mem_hyp_2486]
  have c0 : Nat.card (CardStruct h_step_hyp_26572 n) = Nat.card (CardStruct σS n) * Nat.card (CardStruct h_eq_hyp_8406 n) := by
    rw [Nat.card_congr linear_recurrence_eq_lem_96, Nat.card_prod]
  have c1 : Nat.card (CoreArithmeticStruct458 h_step_hyp_26572 n) = Nat.card (CoreArithmeticStruct458 σS n) * Nat.card (CoreArithmeticStruct458 h_eq_hyp_8406 n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (CoreArithmeticStruct458 h_eq_hyp_8406 n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := CoreArithmeticStruct458 h_eq_hyp_8406 n)).ne'
  have hb : (Nat.card (CardStruct h_eq_hyp_8406 n) : ℚ) = Nat.card (CoreArithmeticStruct458 h_eq_hyp_8406 n) := (div_eq_one_iff_eq hd).mp h_step_hyp_43328
  unfold cardDef_8
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
