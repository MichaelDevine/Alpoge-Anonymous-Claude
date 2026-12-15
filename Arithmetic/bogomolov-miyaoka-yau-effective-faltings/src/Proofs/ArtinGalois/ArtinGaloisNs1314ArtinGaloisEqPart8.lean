import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.ArtinGalois.ArtinGaloisNs2ArtinGaloisIffPart2

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_8126 : IsArtinGaloisEqPred2212 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d hF hc hd
  have hpre := hP.model.pre
  set τ : Ω := t - algebraMap L Ω c with h_step_hyp_22742
  obtain ⟨mvpoly_poly_det_exists_lem_2, hdt, hdc, hlift⟩ := hE.lift
  have h_step_hyp_14214 : mvpoly_poly_det_exists_lem_2 τ = 1 := by simp [h_step_hyp_22742, hdt, hdc]
  have h_le_hyp_8702 : τ ≠ 0 := fun h => by simp [h] at h_step_hyp_14214
  have h_ne_zero_hyp_290 : algebraMap Ω F τ ≠ 0 := by simpa using h_le_hyp_8702
  have h_mem_hyp_1332 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_step_hyp_14214, map_one]
  have h_step_hyp_32778 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_step_hyp_53948 : matrixDef_2 E.a E.X.D (algebraMap Ω F τ) = ((algebraMap Ω F τ)⁻¹, 0) := by
    simp [matrixDef_2, h_mem_hyp_1332, h_step_hyp_32778]
  obtain ⟨⟨hK0, -, -⟩, -⟩ := o.abs_exists_lem_148.val_fld_6154 L Ω F t hB E.X b S M hpre
  have h_step_hyp_30938 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have matrix_linear_eq_lem_10524 := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.val_fld_974 L Ω F t hB E.X b S M hpre
  have hbase : matrixDef_2 E.a E.X.D (algebraMap Ω F τ) ∈ IsAbsExistsPred290 E d := by
    obtain ⟨i, hi, hiφ⟩ := hd.base
    exact ⟨i, hi, by rw [hiφ]⟩
  refine ⟨fun β hβ => ?_, fun β V hV => ⟨h_step_hyp_53948 ▸ hbase, ?_⟩⟩
  · have hn : β ∈ S.convexMeasureDef_14 := hP.sub hβ
    have h_mem_hyp_2850 : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := by
      simp only [MatrixLinearNs2202.convexMeasureDef_14, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.prop_fld_1118] at hn ⊢
      exact fun e => hn e.symm
    have hgx : M.gen E.X β = M.par β / E.X.D (M.par β) := by simp [ComplexAnalyticNs64.gen, hn]
    have hgy : M.gen E.X (S.matrix_linear_eq_lem_3368 β) = M.par (S.matrix_linear_eq_lem_3368 β) / E.X.D (M.par (S.matrix_linear_eq_lem_3368 β)) := by simp [ComplexAnalyticNs64.gen, h_mem_hyp_2850]
    have h_eq_hyp_8004 := (hg1 β hn).1
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 hn
    have hx0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hy0 : M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have h_coeff_ne_zero_hyp_14 : E.X.D (M.par β) ≠ 0 := fun h => h_step_hyp_30938 β (by rw [hgx, h, div_zero])
    have h_step_hyp_13630 : E.X.D (M.par (S.matrix_linear_eq_lem_3368 β)) ≠ 0 := fun h => h_step_hyp_30938 (S.matrix_linear_eq_lem_3368 β) (by rw [hgy, h, div_zero])
    have hrel : M.par β * E.X.D (M.par (S.matrix_linear_eq_lem_3368 β)) + M.par (S.matrix_linear_eq_lem_3368 β) * E.X.D (M.par β) = 0 := by
      have := congrArg E.X.D hw
      rw [Derivation.leibniz, E.X.D.map_algebraMap] at this
      simpa [smul_eq_mul] using this
    have hA' : ∑ j, E.κ j • lam (S.matrix_linear_eq_lem_3368 β) j =
        ∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β))) := by
      simp only [hF.jump β, smul_add, Finset.sum_add_distrib]
      congr 1
      simp [hβ, smul_ite]
    have val_fld_5668 := hc.lift β
    have hL2 := hc.lift (S.matrix_linear_eq_lem_3368 β)
    have h_mem_hyp_2612 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β := M.artin_galois_iff_lem_772 β ▸ (hpre.par (S.matrix_linear_eq_lem_3368 β)).1
    have hK := hc.keep β _ h_mem_hyp_2612
    rw [hA', h_eq_hyp_8004] at hL2
    have v1 := val_fld_5668.2.2
    have v2 := hL2.2.1
    have vK := hK.2.2
    have polynomial_rings_eq_of_mvpoly_poly_lem_408 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par (S.matrix_linear_eq_lem_3368 β)) = 1 := (matrix_linear_eq_lem_10524 (S.matrix_linear_eq_lem_3368 β)).2.2.1
    have coreArithmeticDef_2274 : algebraMap Ω F (τ * E.κ (io β)) =
        -(M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) * (τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) /
          M.gen E.X β + τ • (∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β))) -
            E.a (M.par (S.matrix_linear_eq_lem_3368 β)) / E.X.D (M.par (S.matrix_linear_eq_lem_3368 β))) / -M.gen E.X β) -
          M.par β * τ • (E.a (M.par (S.matrix_linear_eq_lem_3368 β)) - E.a (M.par β) / E.X.D (M.par β) * E.X.D (M.par (S.matrix_linear_eq_lem_3368 β))) := by
      simp only [Algebra.smul_def, map_mul, hgx]
      linear_combination (norm := skip) (-(algebraMap Ω F τ) * (E.a (M.par β) / E.X.D (M.par β) -
        E.a (M.par (S.matrix_linear_eq_lem_3368 β)) / E.X.D (M.par (S.matrix_linear_eq_lem_3368 β)))) * hrel
      field_simp
      ring
    rw [← hpre.ext (S.matrix_linear_eq_lem_3368 β).1, coreArithmeticDef_2274]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_408, mul_one]
      exact mul_le_of_le_one_right zero_le ((Valuation.map_add _ _ _).trans (max_le v1 v2))
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le vK
  · set p := M.par β with hp
    set q := E.a p / E.X.D p with hq
    set g := M.gen E.X β with hgd
    set A : F := ∑ j, E.κ j • lam β j with combinatoricsGraphDef_90
    have hg0 : g ≠ 0 := h_step_hyp_30938 β
    set T : Submodule V (F × F) := Submodule.span V (IsAbsExistsPred290 E d) with hT
    have h_step_hyp_55542 : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, z • matrixDef_2 E.a E.X.D φ ∈ T := by
      rintro φ ⟨j, hj, rfl⟩ z hz
      exact T.smul_mem (⟨z, hz⟩ : V) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hcst : ∀ z ∈ V, (z / algebraMap Ω F τ, (0 : F)) ∈ T := by
      intro z hz
      obtain ⟨j, hj, h_step_hyp_16052⟩ := hd.base
      have := h_step_hyp_55542 _ ⟨j, hj, h_step_hyp_16052⟩ z hz
      convert this using 1
      rw [h_step_hyp_53948]
      simp [div_eq_mul_inv]
    have hw0 := hV _ (hc.lift β)
    have hX : (A / g, 1 / g) ∈ T := by
      have hsplit : (A / g, 1 / g) = (q / g, 1 / g) + ((τ • (A - q) / g) / algebraMap Ω F τ, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Algebra.smul_def]
          field_simp
          ring
        · simp
      rw [hsplit]
      refine T.add_mem ?_ (hcst _ hw0)
      by_cases hn : β ∈ S.convexMeasureDef_14
      · have hgen : g = p / E.X.D p := by simp [hgd, ComplexAnalyticNs64.gen, hn, hp]
        rcases ArtinGaloisNs944.artin_galois_eq_zero_lem_282 E.a E.X.D   p q hq with h | h
        · rw [hgen, h]
          obtain ⟨j, hj, h_step_hyp_16052⟩ := hd.node β hn
          simpa using h_step_hyp_55542 _ ⟨j, hj, h_step_hyp_16052⟩ 1 V.one_mem
        · rw [hgen, h]
          exact T.zero_mem
      · obtain ⟨j, hj, h_mem_hyp_3136, h_step_hyp_13790, -, hinv⟩ := hd.smooth β hn
        have hk := hV _ (hc.keep β j.φ h_mem_hyp_3136)
        have h_ne_zero_hyp_34 : j.φ ≠ 0 := fun h => h_step_hyp_13790 (by simp [h])
        rw [ArtinGaloisNs944.artin_galois_eq_lem_1634 E.a E.X.D j.φ q g (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) h_ne_zero_hyp_290 h_ne_zero_hyp_34 h_step_hyp_13790
          (Algebra.smul_def _ _)]
        refine T.sub_mem (h_step_hyp_55542 _ ⟨j, hj, rfl⟩ _ (mul_mem (hV _ h_mem_hyp_3136) (hV _ hinv))) ?_
        exact hcst _ (mul_mem hk (hV _ hinv))
    have h_step_hyp_45502 : rho E.κ (lam β, 1) = g • (A / g, 1 / g) := by
      simp only [rho, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [combinatoricsGraphDef_90]
        field_simp
      · field_simp
    rw [h_step_hyp_45502]
    exact submodule_mem_lem_40 g (fun s hs => supp_iff_lem_4 g hs) hX

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
