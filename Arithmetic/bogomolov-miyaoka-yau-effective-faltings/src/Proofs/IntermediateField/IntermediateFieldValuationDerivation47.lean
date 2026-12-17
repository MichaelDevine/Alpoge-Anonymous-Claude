import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_8587 : auxDef_14000 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d hF hc hd
  have hpre := hP.model.pre
  set τ : Ω := t - algebraMap L Ω c with h_step_20118
  obtain ⟨aux_sym_4684, hdt, hdc, hlift⟩ := hE.lift
  have h_step_12533 : aux_sym_4684 τ = 1 := by simp [h_step_20118, hdt, hdc]
  have h_step_31128 : τ ≠ 0 := fun h => by simp [h] at h_step_12533
  have h_step_8896 : algebraMap Ω F τ ≠ 0 := by simpa using h_step_31128
  have h_step_16164 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_step_12533, map_one]
  have h_step_28888 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_step_47744 : aux_decl_102 E.a E.X.D (algebraMap Ω F τ) = ((algebraMap Ω F τ)⁻¹, 0) := by
    simp [aux_decl_102, h_step_16164, h_step_28888]
  obtain ⟨⟨hK0, -, -⟩, -⟩ := o.aux_sym_3262.aux_sym_10060 L Ω F t hB E.X b S M hpre
  have h_step_27306 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have aux_sym_8282 := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.fld_450 L Ω F t hB E.X b S M hpre
  have hbase : aux_decl_102 E.a E.X.D (algebraMap Ω F τ) ∈ aux_sym_8292 E d := by
    obtain ⟨i, hi, hiφ⟩ := hd.base
    exact ⟨i, hi, by rw [hiφ]⟩
  refine ⟨fun β hβ => ?_, fun β V hV => ⟨h_step_47744 ▸ hbase, ?_⟩⟩
  · have hn : β ∈ S.aux_decl_114 := hP.sub hβ
    have h_step_36957 : S.aux_sym_2786 β ∈ S.aux_decl_114 := by
      simp only [AuxNs5357.aux_decl_114, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.aux_sym_5386] at hn ⊢
      exact fun e => hn e.symm
    have hgx : M.gen E.X β = M.par β / E.X.D (M.par β) := by simp [AuxStruct121.gen, hn]
    have hgy : M.gen E.X (S.aux_sym_2786 β) = M.par (S.aux_sym_2786 β) / E.X.D (M.par (S.aux_sym_2786 β)) := by simp [AuxStruct121.gen, h_step_36957]
    have h_step_46016 := (hg1 β hn).1
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 hn
    have hx0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hy0 : M.par (S.aux_sym_2786 β) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have h_step_14152 : E.X.D (M.par β) ≠ 0 := fun h => h_step_27306 β (by rw [hgx, h, div_zero])
    have h_step_12033 : E.X.D (M.par (S.aux_sym_2786 β)) ≠ 0 := fun h => h_step_27306 (S.aux_sym_2786 β) (by rw [hgy, h, div_zero])
    have hrel : M.par β * E.X.D (M.par (S.aux_sym_2786 β)) + M.par (S.aux_sym_2786 β) * E.X.D (M.par β) = 0 := by
      have := congrArg E.X.D hw
      rw [Derivation.leibniz, E.X.D.map_algebraMap] at this
      simpa [smul_eq_mul] using this
    have hA' : ∑ j, E.κ j • lam (S.aux_sym_2786 β) j =
        ∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.aux_sym_2786 β))) := by
      simp only [hF.aux_sym_1727 β, smul_add, Finset.sum_add_distrib]
      congr 1
      simp [hβ, smul_ite]
    have aux_sym_9303 := hc.lift β
    have hL2 := hc.lift (S.aux_sym_2786 β)
    have h_step_33697 : M.par (S.aux_sym_2786 β) ∈ M.AuxStruct4 β := M.aux_lem_29337 β ▸ (hpre.par (S.aux_sym_2786 β)).1
    have hK := hc.keep β _ h_step_33697
    rw [hA', h_step_46016] at hL2
    have v1 := aux_sym_9303.2.2
    have v2 := hL2.2.1
    have vK := hK.2.2
    have aux_sym_3417 : M.v (S.aux_sym_2786 β).1 (M.par (S.aux_sym_2786 β)) = 1 := (aux_sym_8282 (S.aux_sym_2786 β)).2.2.1
    have aux_sym_8526 : algebraMap Ω F (τ * E.κ (io β)) =
        -(M.par β * M.par (S.aux_sym_2786 β)) * (τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) /
          M.gen E.X β + τ • (∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.aux_sym_2786 β))) -
            E.a (M.par (S.aux_sym_2786 β)) / E.X.D (M.par (S.aux_sym_2786 β))) / -M.gen E.X β) -
          M.par β * τ • (E.a (M.par (S.aux_sym_2786 β)) - E.a (M.par β) / E.X.D (M.par β) * E.X.D (M.par (S.aux_sym_2786 β))) := by
      simp only [Algebra.smul_def, map_mul, hgx]
      linear_combination (norm := skip) (-(algebraMap Ω F τ) * (E.a (M.par β) / E.X.D (M.par β) -
        E.a (M.par (S.aux_sym_2786 β)) / E.X.D (M.par (S.aux_sym_2786 β)))) * hrel
      field_simp
      ring
    rw [← hpre.ext (S.aux_sym_2786 β).1, aux_sym_8526]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_mul, aux_sym_3417, mul_one]
      exact mul_le_of_le_one_right zero_le ((Valuation.map_add _ _ _).trans (max_le v1 v2))
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le vK
  · set p := M.par β with hp
    set q := E.a p / E.X.D p with hq
    set g := M.gen E.X β with hgd
    set A : F := ∑ j, E.κ j • lam β j with aux_sym_1012
    have hg0 : g ≠ 0 := h_step_27306 β
    set T : Submodule V (F × F) := Submodule.span V (aux_sym_8292 E d) with hT
    have h_step_49175 : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, z • aux_decl_102 E.a E.X.D φ ∈ T := by
      rintro φ ⟨j, hj, rfl⟩ z hz
      exact T.smul_mem (⟨z, hz⟩ : V) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hcst : ∀ z ∈ V, (z / algebraMap Ω F τ, (0 : F)) ∈ T := by
      intro z hz
      obtain ⟨j, hj, h_step_14165⟩ := hd.base
      have := h_step_49175 _ ⟨j, hj, h_step_14165⟩ z hz
      convert this using 1
      rw [h_step_47744]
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
      by_cases hn : β ∈ S.aux_decl_114
      · have hgen : g = p / E.X.D p := by simp [hgd, AuxStruct121.gen, hn, hp]
        rcases aux_sym_3229.aux_sym_3648 E.a E.X.D   p q hq with h | h
        · rw [hgen, h]
          obtain ⟨j, hj, h_step_14165⟩ := hd.node β hn
          simpa using h_step_49175 _ ⟨j, hj, h_step_14165⟩ 1 V.one_mem
        · rw [hgen, h]
          exact T.zero_mem
      · obtain ⟨j, hj, h_step_40608, h_step_12153, -, hinv⟩ := hd.smooth β hn
        have hk := hV _ (hc.keep β j.φ h_step_40608)
        have h_step_1004 : j.φ ≠ 0 := fun h => h_step_12153 (by simp [h])
        rw [aux_sym_3229.aux_eq_lem_2808 E.a E.X.D j.φ q g (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) h_step_8896 h_step_1004 h_step_12153
          (Algebra.smul_def _ _)]
        refine T.sub_mem (h_step_49175 _ ⟨j, hj, rfl⟩ _ (mul_mem (hV _ h_step_40608) (hV _ hinv))) ?_
        exact hcst _ (mul_mem hk (hV _ hinv))
    have h_step_40165 : aux_sym_7793 E.κ (lam β, 1) = g • (A / g, 1 / g) := by
      simp only [aux_sym_7793, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [aux_sym_1012]
        field_simp
      · field_simp
    rw [h_step_40165]
    exact mem_of_submodule_lem_11 g (fun s hs => aux_sym_1381 g hs) hX

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
