import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module
open scoped Classical NNReal

theorem matrix_linear_eq_lem_6140 : IsMatrixLinearEqPred584 := by
  intro cl sk ev L _ S ε E γ T hε hγ hT h1 h2
  obtain ⟨t, ht, ho, hp, hc⟩ := coreArithmeticDef_2784 S.matrix_linear_eq_lem_3368 S.convexMeasureDef_14 (fun β h => S.artin_galois_ne_zero_lem_92.2 h) (fun β _ => S.prop_fld_1118 β)
    (fun β h => S.inj_iff_lem_34.1 h) (fun β => β.1 ∉ T) fun β h => (em (β.1 ∈ T)).symm.imp_right (hT β h)
  have reg : ∀ β ∈ S.convexMeasureDef_14, ∀ q : matrixDef_200 L (E β.1), β.2.suppSumProdDef 0 (q.1 * γ β) := fun β h q => by
    simpa using β.2.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((cl.val_fld_2362 _ _ _ _).1 q.2 β.2) (Or.inr (hγ β h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (∀ i, matrixDef_200 L (E i)) →ₗ[L] t → L, ∀ q β,
      Φ q β = β.1.2.val (q β.1.1 * γ β) - ε * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * γ (S.matrix_linear_eq_lem_3368 β)) := ⟨
    { toFun := fun q β => β.1.2.val (q β.1.1 * γ β) - ε * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * γ (S.matrix_linear_eq_lem_3368 β))
      map_add' := fun q q' => funext fun β => by
        have a := fun δ h => Place.artin_galois_mem_lem_22 _ cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 (reg δ h (q _)) (reg δ h (q' _))
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, a _ (ht β.2), a _ (S.artin_galois_ne_zero_lem_92.2 (ht β.2))]
        ring
      map_smul' := fun c q => funext fun β => by
        have a := fun δ h => Place.val_eq_of_prime_spectrum_ideal_lem _ cl c (reg δ h (q _))
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, a _ (ht β.2), a _ (S.artin_galois_ne_zero_lem_92.2 (ht β.2)),
          RingHom.id_apply, smul_eq_mul]
        ring }, fun _ _ => rfl⟩
  let ι : (∀ i, matrixDef_200 L (E i)) →ₗ[L] ∀ i, S.K i := .pi fun i => (matrixDef_200 L (E i)).subtype ∘ₗ .proj i
  have inj : Function.Injective ι := fun q q' h => funext fun i => Subtype.ext (congrFun h i)
  have ker : S.CoreArithmeticNs3992 ε E γ = (LinearMap.ker Φ).map ι := by
    ext q
    refine ⟨fun h => ⟨fun i => ⟨q i, h.1 i⟩, funext fun β => (hΦ _ _).trans (sub_eq_zero.2 (h.2 β (ht β.2))), rfl⟩,
      ?_⟩
    rintro ⟨q, hq, rfl⟩
    have h0 : ∀ β ∈ t, β.2.val (q β.1 * γ β) = ε * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * γ (S.matrix_linear_eq_lem_3368 β)) := fun β c =>
      sub_eq_zero.1 ((hΦ q ⟨β, c⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
    refine ⟨fun i => (q i).2, fun β hβ => ?_⟩
    change β.2.val (q β.1 * γ β) = ε * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * γ (S.matrix_linear_eq_lem_3368 β))
    by_cases c : β ∈ t
    · exact h0 β c
    · rw [h0 (S.matrix_linear_eq_lem_3368 β) (by simpa [c] using ho β hβ), S.prop_fld_1118, ← mul_assoc, hε, one_mul]
  have on : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun c => by
    have : ∀ i, ∃ q ∈ matrixDef_200 L (E i), ∀ P, ⟨i, P⟩ ∈ S.convexMeasureDef_14 →
        P.val (q * γ ⟨i, P⟩) = if h : (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ t then c ⟨_, h⟩ else 0 := fun i => by
      by_cases hi : i ∈ T
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [dif_neg fun h => hp _ h hi, zero_mul, P.matrix_linear_iff_lem_4 cl (P.matrix_linear_le_lem_2294 0)]
        exact P.matrix_linear_le_lem_2294 1
      · obtain ⟨Z, IsConvexMeasureExistsPred82, cd⟩ : ∃ Z : Finset (Place L (S.K i)), (∀ P, P ∈ Z ↔ ⟨i, P⟩ ∈ S.convexMeasureDef_14) ∧ Z.card = S.val i := by
          refine ⟨S.convexMeasureDef_14.preimage (@Sigma.mk _ (fun i => Place L (S.K i)) i) sigma_mk_injective.injOn,
            fun P => Finset.mem_preimage, ?_⟩
          rw [Finset.card_preimage, MatrixLinearNs2202.val]
          exact congrArg Finset.card (Finset.ext fun β => by simp [Set.range_sigmaMk])
        have matrix_linear_eq_lem_9940 := (sk L S).1 i
        have matrix_linear_eq_lem_662 := h2 i hi
        obtain ⟨q, hq, h⟩ := ev L _ (E i) Z (fun P => γ ⟨i, P⟩)
          (fun P => if h : (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ t then c ⟨_, h⟩ else 0) (fun P h => hγ ⟨i, P⟩ ((IsConvexMeasureExistsPred82 P).1 h)) (by omega)
        exact ⟨q, hq, fun P hP => h P ((IsConvexMeasureExistsPred82 P).2 hP)⟩
    choose q hq h using this
    refine ⟨fun i => ⟨q i, hq i⟩, funext fun β => ?_⟩
    rw [hΦ, h _ _ (ht β.2), h _ _ (S.artin_galois_ne_zero_lem_92.2 (ht β.2)), dif_pos β.2, dif_neg ((ho _ (ht β.2)).1 β.2), mul_zero,
      sub_zero]
  have := fun i => cl.val_fld_3990 L _ (E i)
  have e1 := Φ.finrank_range_add_finrank_ker
  rw [on, finrank_top, finrank_pi, Fintype.card_coe, finrank_pi_fintype] at e1
  rw [ker, Submodule.span_eq, ← (Submodule.equivMapOfInjective ι inj _).finrank_eq]
  have e2 : ∀ i, 2 * (E i).deg_ne_lem - S.d i = 2 * finrank L (matrixDef_200 L (E i)) - S.val i := fun i => by
    have matrix_linear_eq_lem_9940 := (sk L S).1 i
    rw [cl.val_fld_3828 L _ (E i) ((em (i ∈ T)).elim (h1 i) fun h => by have := h2 i h; omega)]
    omega
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    S.sum_mem_lem_18]
  omega

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
