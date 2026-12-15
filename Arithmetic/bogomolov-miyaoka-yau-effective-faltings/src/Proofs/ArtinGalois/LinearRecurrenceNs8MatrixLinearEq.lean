import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

namespace ArtinGaloisNs1212

open Filter CoreArithmeticNs3662 IntermediateField
open scoped NNReal Pointwise Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem matrix_linear_eq_lem_226 (i : K →+* Ω) (b : ArtinGaloisDefsNs6 L t) (a : K) :
    (⟨Ω, i, IsIntegralExistsPred b.1⟩ : ConvexMeasureNs42 K).v ((⟨Ω, i, IsIntegralExistsPred b.1⟩ : ConvexMeasureNs42 K).φ a) = (b.1 (i a) : ℝ) := rfl

theorem artin_galois_eq_lem_100 (i : K →+* Ω) (S : Finset K) (b b' : ArtinGaloisDefsNs6 L t)
    (h : ∀ a ∈ S, b.1 (i a) = b'.1 (i a)) :
    ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S = ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b'.1⟩ S := by
  show (⨆ a : S, (⟨Ω, i, IsIntegralExistsPred b.1⟩ : ConvexMeasureNs42 K).v ((⟨Ω, i, IsIntegralExistsPred b.1⟩ : ConvexMeasureNs42 K).φ a)) =
    ⨆ a : S, (⟨Ω, i, IsIntegralExistsPred b'.1⟩ : ConvexMeasureNs42 K).v ((⟨Ω, i, IsIntegralExistsPred b'.1⟩ : ConvexMeasureNs42 K).φ a)
  congr 1
  funext a
  rw [matrix_linear_eq_lem_226, matrix_linear_eq_lem_226, h a a.2]

theorem core_arithmetic_ne_zero_lem_724 (hM : ArtinGaloisStruct332 L t) (i : K →+* Ω) (S : Finset K) :
    WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ a ∈ S, a ≠ 0 → b.1 (i a) = 1 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩
  · intro c S _ ih
    by_cases hc0 : c = 0
    · obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd (h.trans hc0) ha0
      · exact hw' b hb a h ha0
    · have hc : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => b.1 (i c) = 1 :=
        ⟨i c, (map_ne_zero i).mpr hc0, fun b hb => hb⟩
      obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact (hw' b hb).1
      · exact (hw' b hb).2 a h ha0

theorem log_eq_lem_58 (hM : ArtinGaloisStruct332 L t) (hU : ArtinGaloisStruct424) (i : K →+* Ω) (S : Finset K)
    (hS : ∃ s ∈ S, s ≠ 0) : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) := by
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (S.image i)
  refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
  · show Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) = Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b'.1⟩ S)
    rw [artin_galois_eq_lem_100 i S b b' fun a ha => h _ (hN _ (Finset.mem_image_of_mem _ ha))]
  · obtain ⟨w, hw, hw'⟩ := core_arithmetic_ne_zero_lem_724 hM i S
    refine ⟨w, hw, fun b hb => ?_⟩
    have h1 := hw' b hb
    obtain ⟨s, hs, hs0⟩ := hS
    have val_fld_4958 := (hU K S S).1 ⟨Ω, i, IsIntegralExistsPred b.1⟩
    obtain ⟨a, ha, he⟩ := val_fld_4958.2.2.2.2 ⟨s, hs⟩
    have hle := val_fld_4958.2.2.1 s hs
    rw [matrix_linear_eq_lem_226, h1 s hs hs0, he, matrix_linear_eq_lem_226] at hle
    have hsup : ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S = 1 := by
      rw [he, matrix_linear_eq_lem_226]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero] at hle
        norm_num at hle
      · rw [h1 a ha ha0]
        simp
    show Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) = 0
    rw [hsup, Real.log_one]

theorem supp_lt_lem_16 (i : K →+* Ω) (b : ArtinGaloisDefsNs6 L t) {a : K} (ha : a ≠ 0) : 0 < (b.1 (i a) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero i).mpr ha)))

theorem log_eq_lem_86 (hU : ArtinGaloisStruct424) (i : K →+* Ω) (b : ArtinGaloisDefsNs6 L t) (S : Finset K) {s : K} (hs : s ∈ S)
    (hs0 : s ≠ 0) :
    Real.log (ArtinGaloisNs214.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S)) =
      Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) - matrixLinearDef_900 (b.1 (i s⁻¹)) := by
  have h1 : (1 : K) ∈ (({s⁻¹} : Finset K) * S) :=
    Finset.mem_mul.mpr ⟨s⁻¹, Finset.mem_singleton_self _, s, hs, inv_mul_cancel₀ hs0⟩
  have coeff_ne_zero_of_val_lem : (({s⁻¹} : Finset K) * S).Nonempty := ⟨1, h1⟩
  have hg1 : (1 : ℝ≥0) ≤ (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    have := Finset.le_sup (f := fun a => b.1 (i a)) h1
    simpa using this
  have hsize : ArtinGaloisNs214.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S) =
      (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    unfold ArtinGaloisNs214.size
    exact sup_eq_right.mpr hg1
  have hU' := (hU K (({s⁻¹} : Finset K) * S) (({s⁻¹} : Finset K) * S)).1 ⟨Ω, i, IsIntegralExistsPred b.1⟩
  have hcoe : ((((({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a)) : ℝ≥0) : ℝ) =
      ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ (({s⁻¹} : Finset K) * S) := by
    apply le_antisymm
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem fun a => b.1 (i a)
      rw [he]
      exact hU'.2.2.1 a ha
    · obtain ⟨a, ha, he⟩ := hU'.2.2.2.2 coeff_ne_zero_of_val_lem
      rw [he, matrix_linear_eq_lem_226]
      exact_mod_cast Finset.le_sup (f := fun a => b.1 (i a)) ha
  have hmul := (matrix_linear_eq_lem_4724 i (hU K ({s⁻¹} : Finset K) S).2 (IsIntegralExistsPred b.1)).1
  have matrix_linear_le_lem_796 := ((hU K ({s⁻¹} : Finset K) S).1 ⟨Ω, i, IsIntegralExistsPred b.1⟩).2.2.2.1 s⁻¹
  rw [matrix_linear_eq_lem_226] at matrix_linear_le_lem_796
  have hpos : 0 < ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S := by
    have := ((hU K S S).1 ⟨Ω, i, IsIntegralExistsPred b.1⟩).2.2.1 s hs
    rw [matrix_linear_eq_lem_226] at this
    exact lt_of_lt_of_le (supp_lt_lem_16 i b hs0) this
  rw [hsize, hcoe, hmul, matrix_linear_le_lem_796, Real.log_mul (supp_lt_lem_16 i b (inv_ne_zero hs0)).ne' hpos.ne']
  unfold matrixLinearDef_900
  ring

theorem artin_galois_eq_lem_4804 (hA : DegStruct10) (hU : ArtinGaloisStruct424) : IsMatrixLinearExistsPred210 := by
  intro K L Ω _ _ _ _ t ht i
  have hM := hA.mean L Ω t ht
  refine ⟨fun A f hf => ?_, fun S s hs hs0 => ⟨log_eq_lem_58 hM hU i S ⟨s, hs, hs0⟩, ?_⟩⟩
  · obtain ⟨S, T, -, -, hS, hT, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hf
    have he : (fun b : ArtinGaloisDefsNs6 L t => f ⟨Ω, i, IsIntegralExistsPred b.1⟩) = fun b =>
        Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) - Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ T) :=
      funext fun b => matrix_linear_eq_lem_4724 i matrix_linear_eq_of_mvpoly_poly_lem_12 (IsIntegralExistsPred b.1)
    rw [he]
    exact hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (log_eq_lem_58 hM hU i S hS)
      (log_eq_lem_58 hM hU i T hT)
  · have hs' : i s⁻¹ ≠ 0 := (map_ne_zero i).mpr (inv_ne_zero hs0)
    obtain ⟨hψ, h_ne_zero_hyp_1598⟩ := hM.product _ hs'
    have hφ : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t =>
        Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) - matrixLinearDef_900 (b.1 (i s⁻¹)) :=
      hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (log_eq_lem_58 hM hU i S ⟨s, hs, hs0⟩) hψ
    have hsum : (fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S)) =
        (fun b : ArtinGaloisDefsNs6 L t => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ S) - matrixLinearDef_900 (b.1 (i s⁻¹))) +
          fun b => matrixLinearDef_900 (b.1 (i s⁻¹)) := by
      funext b
      simp
    rw [hsum, hM.val_fld_2324.add _ _ hφ hψ, h_ne_zero_hyp_1598, add_zero]
    unfold ArtinGaloisNs214.ht
    congr 1
    funext b
    exact (log_eq_lem_86 hU i b S hs hs0).symm

end ArtinGaloisNs1212

theorem artin_galois_eq_lem_9480 : IsArtinGaloisEqPred1024 := fun hA hU => ArtinGaloisNs1212.artin_galois_eq_lem_4804 hA hU

end Arithmetic2.Parshin.LinearRecurrenceNs8
