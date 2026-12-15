import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset IntermediateField
open scoped NNReal Classical

namespace ArtinGaloisNs1080

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem artin_galois_exists_lem_16 (hC : LinearRecurrenceNs64) (hA : DegStruct10) (t : Ω) (hb : CoreArithmeticValuesNs L t) :
    ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => min 0 (matrixLinearDef_900 (b.1 t))) ∧ integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => min 0 (matrixLinearDef_900 (b.1 t))) = -1 := by
  have hM := hA.mean L Ω t hb
  obtain ⟨B, hB⟩ : ∃ B : CoreArithmeticNs172 L t, B.1 = ⊥ := ⟨CoreArithmeticNs172.IsWittSubspaceLePred2, rfl⟩
  obtain ⟨h_eq_hyp_5226, π, -, -, h_mem_hyp_2274, h_step_hyp_35428, -⟩ := hM.card_le_lem_860 B
  have matrix_linear_exists_lem_1318 : t ∈ B.1 := by
    rw [hB]; exact (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  let t₀ : B.1 := ⟨t, matrix_linear_exists_lem_1318⟩
  have hnc : ∀ c : L, t₀ ≠ algebraMap L B.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  have h_ne_zero_hyp_792 : t₀ ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hfin := hC.val_fld_6160 L B.1 t₀ h_ne_zero_hyp_792
  let S := hfin.toFinset
  have hsupp : (Function.support fun P : Place L B.1 => ((min 0 (P.nat_deg_exists_lem t₀) : ℤ) : ℝ)).Finite :=
    hfin.subset fun P hP h => hP (by simp [h])
  let ψ : Place L B.1 →₀ ℝ := Finsupp.ofSupportFinite _ hsupp
  have hψ : ∀ P, ψ P = ((min 0 (P.nat_deg_exists_lem t₀) : ℤ) : ℝ) := fun P => rfl
  have h_eq_hyp_9734 : (fun b : ArtinGaloisDefsNs6 L t => min 0 (matrixLinearDef_900 (b.1 t))) = fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 B := by
    funext b
    have hu := ((hM.deriv_norm_eventually_lem B b).1)
    rw [hψ, show matrixLinearDef_900 (b.1 t) = _ from h_mem_hyp_2274 b t₀, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ hu.le,
      zero_mul]
  rw [h_eq_hyp_9734]
  refine ⟨(h_step_hyp_35428 ψ).1, ?_⟩
  have hfr : finrank L⟮t⟯ B.1 = 1 := by rw [hB]; exact IntermediateField.finrank_bot
  rw [(h_step_hyp_35428 ψ).2, hfr, Nat.cast_one, div_one]
  obtain ⟨-, hpd⟩ := hC.artinGaloisDef_748 L B.1 t₀ hnc
  have hadj : IntermediateField.adjoin L {t₀} = ⊤ := by
    let f : B.1 →ₐ[L] Ω := { (B.1.val : B.1 →ₐ[L⟮t⟯] Ω).toRingHom with commutes' := fun c => rfl }
    have mvpoly_poly_coeff_eq_lem_106 : (IntermediateField.adjoin L {t₀}).map f = L⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1
      (show (x : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) by rw [← hB]; exact x.2)
    have hy2 : (y : Ω) ∈ (IntermediateField.adjoin L {t₀}).map f := by rw [mvpoly_poly_coeff_eq_lem_106]; exact y.2
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hy2
    have : z = x := Subtype.ext (hzx.trans hy)
    exact this ▸ hz
  have h_finrank_hyp_34 : finrank (IntermediateField.adjoin L {t₀}) B.1 = 1 := IntermediateField.finrank_eq_one_iff_eq_top.2 hadj
  have h_eq_hyp_2734 : (core_arithmetic_eq_lem_300 L t₀).artinGaloisDef_748 = 1 := by rw [hpd]; exact_mod_cast h_finrank_hyp_34
  have hS1 : ψ.support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [Finsupp.mem_support_iff, hψ] at hP
    exact hP (by simp [h])
  have hS2 : (core_arithmetic_eq_lem_300 L t₀).support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    rw [Finsupp.mem_support_iff, supp_eq_lem hC.val_fld_6160 h_ne_zero_hyp_792] at hP
    exact hP
  rw [Finsupp.sum_of_support_subset ψ hS1 _ fun _ _ => rfl]
  unfold SchemesCurvesNs8.artinGaloisDef_748 at h_eq_hyp_2734
  rw [Finsupp.sum_of_support_subset _ hS2 _ fun _ _ => by simp] at h_eq_hyp_2734
  have h3 : ∀ P ∈ S, ψ P = -(((max 0 (-(core_arithmetic_eq_lem_300 L t₀ P)) : ℤ) : ℝ)) := fun P _ => by
    rw [hψ, supp_eq_lem hC.val_fld_6160 h_ne_zero_hyp_792]
    push_cast
    rcases le_total 0 (P.nat_deg_exists_lem t₀ : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; simp
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have key : ∑ P ∈ S, max 0 (-(core_arithmetic_eq_lem_300 L t₀ P)) = 1 := h_eq_hyp_2734
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Int.cast_sum, key, Int.cast_one]

end ArtinGaloisNs1080

theorem artin_galois_eq_lem_5996 : IsMatrixLinearEqPred594 := by
  intro hC hA L Ω _ _ _ t hb N
  have hM := hA.mean L Ω t hb
  obtain ⟨h_le_hyp_2026, π, -, -, -, h_step_hyp_35428, h_step_hyp_30932⟩ := hM.card_le_lem_860 N
  have h_eq_hyp_1834 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hnc : ∀ c : L, (⟨t, h_eq_hyp_1834⟩ : N.1) ≠ algebraMap L N.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hC.val_fld_2444 L N.1 ⟨t, h_eq_hyp_1834⟩ hnc
  let X : Frame L N.1 := ⟨⟨t, h_eq_hyp_1834⟩, D, hD⟩
  let ψ : Place L N.1 →₀ ℝ := Finsupp.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero X.K
  have h_eq_hyp_9272 : abelianHeightsDef_12 N = fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N := by
    funext b
    show abelianHeightsDef_12 N b = ((X.K (π b) : ℤ) : ℝ) * b.tensor_liouville_prop_lem_2 N
    rw [h_step_hyp_30932 X rfl b]; rfl
  have hs : ConvexMeasureNs18 (abelianHeightsDef_12 N) := by rw [h_eq_hyp_9272]; exact (h_step_hyp_35428 ψ).1
  obtain ⟨hps, matrix_linear_eq_lem_7668⟩ := ArtinGaloisNs1080.artin_galois_exists_lem_16 hC hA t hb
  refine ⟨hs, ?_⟩
  have h1 : (fun b : ArtinGaloisDefsNs6 L t => 1 - b.tensor_liouville_prop_lem_2 N) =
      abelianHeightsDef_12 N - (2 : ℝ) • fun b : ArtinGaloisDefsNs6 L t => min 0 (matrixLinearDef_900 (b.1 t)) := by
    funext b; simp only [abelianHeightsDef_12, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2s : ConvexMeasureNs18 ((2 : ℝ) • fun b : ArtinGaloisDefsNs6 L t => min 0 (matrixLinearDef_900 (b.1 t))) :=
    ConvexMeasureNs18.map₂ hM.both (fun x _ => 2 * x) (by simp) hps hps
  unfold CoreArithmeticNs172.matrix_linear_eq_of_ideal_lem
  rw [h1, hM.val_fld_2324.core_arithmetic_prop_lem_12 hM.both hs h2s, hM.val_fld_2324.smul 2 _ hps, matrix_linear_eq_lem_7668]
  ring

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
