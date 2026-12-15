import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs302

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L}

def mvpolyPolyIdealDef_2 (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758) (ω : F) (β : S.CoreArithmeticNs3758) : F :=
  if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then M.par β + ω * M.par (S.matrix_linear_eq_lem_3368 β) else 1

def coreArithmeticDef_64 {ρ : ℕ} (g : IsMultiplicativeSpectrumPoint F ρ) (s : F) (e : Fin ρ → Ω) (φ : F) : MatrixLinearBaseNs Ω F ρ := ⟨g, s, e, 1, φ⟩

omit [Algebra L Ω] in
theorem schemes_curves_iff_lem_180 {b : Valuation Ω ℝ≥0} {M : ComplexAnalyticNs64 Ω F S} {β : S.CoreArithmeticNs3758}
    (hR : ∀ a, a ∈ M.CoreArithmeticNs16 β ↔ ∀ V : ValuationSubring F, MatrixLinearNs622 b V → (∀ a' ∈ M.CoreArithmeticNs16 β, a' ∈ V) → a ∈ V) {a : F}
    (h : ∀ V : ValuationSubring F, (∀ a' ∈ M.CoreArithmeticNs16 β, a' ∈ V) → a ∈ V) : a ∈ M.CoreArithmeticNs16 β :=
  (hR a).2 fun V _ hV => h V hV

omit [Field L] in
theorem inj_iff_lem_34 {L : Type} [Field L] {S : MatrixLinearNs2202 L} (β : S.CoreArithmeticNs3758) : β ∈ S.convexMeasureDef_14 ↔ S.matrix_linear_eq_lem_3368 β ≠ β := by
  simp [MatrixLinearNs2202.convexMeasureDef_14]

theorem artin_galois_ne_zero_lem_92 {L : Type} [Field L] {S : MatrixLinearNs2202 L} (β : S.CoreArithmeticNs3758) : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14 := by
  rw [inj_iff_lem_34, inj_iff_lem_34, S.prop_fld_1118]
  exact ne_comm

theorem sum_eq_lem_1166 {ρ : ℕ} (c : F) (o : Fin ρ → F) :
    c • ((o, 0) : IsMultiplicativeSpectrumPoint F ρ) = ∑ j, o j • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  ext x
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
  · simp [Prod.snd_sum]

end ArtinGaloisNs302

open ArtinGaloisNs302 in
theorem artin_galois_eq_lem_4212 : IsMatrixLinearEqPred810 := by
  intro k abs_exists_lem_148 h_eq_hyp_5880 hSp hId val_fld_5846 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  have core_arithmetic_eq_lem_17460 : CoreArithmeticNs2878 b.1 M := hP.model.pre
  have core_arithmetic_exists_lem_828 : ∀ i, 0 ≤ S.d i := (h_eq_hyp_5880 L Ω F t hB hg E.X b S M hP.model P hP).1
  have hR : ∀ β a, a ∈ M.CoreArithmeticNs16 β ↔ ∀ V : ValuationSubring F, MatrixLinearNs622 b.1 V → (∀ a' ∈ M.CoreArithmeticNs16 β, a' ∈ V) → a ∈ V :=
    fun β => ((abs_exists_lem_148.rings L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460).2 β).2.2.1
  have hgen : ∀ β ∈ S.convexMeasureDef_14, M.gen E.X (S.matrix_linear_eq_lem_3368 β) = -M.gen E.X β :=
    fun β hβ => (k.loc.val_fld_974 L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460 β hβ).1
  have val_fld_6154 := (abs_exists_lem_148.val_fld_6154 L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460).1
  have h_nonempty_hyp_28 : ∀ β, G β ≠ 0 := hG.complex_analytic_eq_lem_98.ne
  obtain ⟨s₀, hs₀, h_eq_hyp_9780⟩ := hSp L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460 G hG.complex_analytic_eq_lem_98 (fun i => by
    have := hG.deg i; omega)
  have side : ∀ ω : F, ω = 1 ∨ ω = -1 → ∃ (s : Finset F) (W : F → Fin ρ → F),
      (∀ σ ∈ s, ∀ β, σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹) ∈ M.CoreArithmeticNs16 β ∧
        (if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then -ω * (σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.CoreArithmeticNs16 β) ∧
      (∀ σ ∈ s, ∀ β, CoreArithmeticNs230 E.X M P lam G β (W σ, σ) (σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then -ω * (σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹)) else 0)) ∧
      ∀ β, G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 ∧
        ∃ σ ∈ s, σ ≠ 0 ∧ G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹ / σ ∈ M.CoreArithmeticNs16 β := by
    intro ω hω
    obtain ⟨h_step_hyp_23992, hqv⟩ := hId L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460 P hP.sub ω hω (mvpolyPolyIdealDef_2 M P ω) (fun β => rfl)
    have mG := ((abs_exists_lem_148.mul L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460).2 G hG.complex_analytic_eq_lem_98).2.1 _ h_step_hyp_23992
    have h_eq_hyp_902 := ((abs_exists_lem_148.mul L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460).2 _ mG.1).2.1 _ val_fld_6154.1
    obtain ⟨s, hs, hs'⟩ := hSp L Ω F t hB E.X b S M core_arithmetic_eq_lem_17460 _ h_eq_hyp_902.1 (fun i => by
      have h1 := (h_eq_hyp_902.2.2 i).2.1
      have h2 := (mG.2.2 i).2.1
      have h3 := (val_fld_6154.2.2 i).1
      have := hG.deg i
      have := hqv i
      have := core_arithmetic_exists_lem_828 i
      omega)
    have coeff_ne_zero_of_val_lem : ∀ β, G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 := fun β => h_eq_hyp_902.1.ne β
    have hc : ∀ σ ∈ s, ∀ β, σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹) ∈ M.CoreArithmeticNs16 β ∧
        (if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then -ω * (σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.CoreArithmeticNs16 β := by
      intro σ hσ β
      refine ⟨hs σ hσ β, ?_⟩
      split_ifs
      · refine schemes_curves_iff_lem_180 (hR β) fun V hV => ?_
        have := hV _ (hs σ hσ β)
        rcases hω with rfl | rfl
        · simpa using V.neg_mem _ this
        · simpa using this
      · exact schemes_curves_iff_lem_180 (hR β) fun V _ => V.zero_mem
    have hW : ∀ σ ∈ s, ∃ W : Fin ρ → F, ∀ β, CoreArithmeticNs230 E.X M P lam G β (W, σ)
        (σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then -ω * (σ / (G β * mvpolyPolyIdealDef_2 M P ω β * (M.gen E.X β)⁻¹)) else 0) := by
      intro σ hσ
      refine val_fld_5846 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG σ _ _ fun β => ⟨?_, ?_, ?_⟩
      · exact (hc σ hσ β).1
      · exact (hc σ hσ β).2
      · have h0 := coeff_ne_zero_of_val_lem β
        by_cases hβ : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P
        · have hn : β ∈ S.convexMeasureDef_14 := hβ.elim (fun h => hP.sub h) fun h => (artin_galois_ne_zero_lem_92 β).1 (hP.sub h)
          have ho : S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P := by rw [S.prop_fld_1118]; exact hβ.symm
          simp only [mvpolyPolyIdealDef_2, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
          simp only [matrixDef_400, mvpolyPolyIdealDef_2, hβ, ho, ↓reduceIte, hgen β hn]
          have h_eq_hyp_9622 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          field_simp
        · have ho : ¬(S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P) := by rw [S.prop_fld_1118]; exact fun h => hβ h.symm
          simp only [mvpolyPolyIdealDef_2, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, -⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left           mul_ne_zero_iff.1
          have h_eq_hyp_9622 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          simp only [matrixDef_400, mvpolyPolyIdealDef_2, hβ, ho, ↓reduceIte, zero_mul, add_zero]
          field_simp
    choose! W hW using hW
    exact ⟨s, W, hc, hW, fun β => ⟨coeff_ne_zero_of_val_lem β, hs' β |>.imp fun σ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨s₁, W₁, hc₁, hW₁, hs₁⟩ := side 1 (.inl rfl)
  obtain ⟨s₂, W₂, hc₂, hW₂, hs₂⟩ := side (-1) (.inr rfl)
  obtain ⟨d, hd, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138, val_fld_5732⟩ : ∃ d : Finset (MatrixLinearBaseNs Ω F ρ),
      (∀ i ∈ d, (∃ j, i = coreArithmeticDef_64 0 0 (Pi.single j 1) 0) ∨ (∃ φ, i = coreArithmeticDef_64 0 0 0 φ) ∨ (∃ a ∈ s₀, i = coreArithmeticDef_64 0 a 0 0) ∨
        (∃ j, ∃ a ∈ s₀, i = coreArithmeticDef_64 (Pi.single j a, 0) 0 0 0) ∨ (∃ σ ∈ s₁, i = coreArithmeticDef_64 (W₁ σ, σ) 0 0 0) ∨
        (∃ σ ∈ s₂, i = coreArithmeticDef_64 (W₂ σ, σ) 0 0 0)) ∧
      (∀ j, coreArithmeticDef_64 0 0 (Pi.single j 1) 0 ∈ d) ∧ coreArithmeticDef_64 0 0 0 (algebraMap Ω F τ) ∈ d ∧
      (∀ β ∈ S.convexMeasureDef_14, coreArithmeticDef_64 0 0 0 (M.par β) ∈ d) ∧ (∀ a ∈ s₀, ∀ a' ∈ s₀, coreArithmeticDef_64 0 0 0 (a' / a) ∈ d) ∧
      (∀ a ∈ s₀, coreArithmeticDef_64 0 a 0 0 ∈ d) ∧ (∀ j, ∀ a ∈ s₀, coreArithmeticDef_64 (Pi.single j a, 0) 0 0 0 ∈ d) ∧
      (∀ σ ∈ s₁, coreArithmeticDef_64 (W₁ σ, σ) 0 0 0 ∈ d) ∧ (∀ σ ∈ s₂, coreArithmeticDef_64 (W₂ σ, σ) 0 0 0 ∈ d) := by
    refine ⟨(Finset.univ.image fun j : Fin ρ => coreArithmeticDef_64 0 0 (Pi.single j 1) 0) ∪ {coreArithmeticDef_64 0 0 0 (algebraMap Ω F τ)} ∪
      S.convexMeasureDef_14.image (fun β => coreArithmeticDef_64 0 0 0 (M.par β)) ∪ (s₀ ×ˢ s₀).image (fun p => coreArithmeticDef_64 0 0 0 (p.2 / p.1)) ∪
      s₀.image (fun a => coreArithmeticDef_64 0 a 0 0) ∪
      (Finset.univ ×ˢ s₀).image (fun p : Fin ρ × F => coreArithmeticDef_64 (Pi.single p.1 p.2, 0) 0 0 0) ∪
      s₁.image (fun σ => coreArithmeticDef_64 (W₁ σ, σ) 0 0 0) ∪ s₂.image (fun σ => coreArithmeticDef_64 (W₂ σ, σ) 0 0 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
      rcases hi with (((((((⟨j, -, rfl⟩ | rfl) | ⟨β, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩)
      · exact .inl ⟨j, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨p.1, p.2, (Finset.mem_product.1 hp).2, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨σ, hσ, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨σ, hσ, rfl⟩))))
    all_goals simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    · exact fun j => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨j, Finset.mem_univ _, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (trivial)))))))
    · exact fun β hβ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨β, hβ, rfl⟩))))))
    · exact fun a ha a' ha' => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)))))
    · exact fun a ha => Or.inl (Or.inl (Or.inl (Or.inr (⟨a, ha, rfl⟩))))
    · exact fun j a ha => Or.inl (Or.inl (Or.inr (⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
    · exact fun σ hσ => Or.inl (Or.inr (⟨σ, hσ, rfl⟩))
    · exact fun σ hσ => Or.inr (⟨σ, hσ, rfl⟩)
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at this
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h_ne_zero_hyp_20 : (2 : Ω) ≠ 0 := fun h => by simp [h] at hb2
    have := (map_ne_zero (algebraMap Ω F)).2 h_ne_zero_hyp_20
    rwa [map_ofNat] at this
  have htwo : ∀ β, (2 : F)⁻¹ ∈ M.CoreArithmeticNs16 β := fun β => (hR β _).2 fun V hH _ => by
    have := hH (2⁻¹) (by rw [map_inv₀, hb2, inv_one])
    rwa [map_inv₀, map_ofNat] at this
  have h_step_hyp_2078 : ∀ V : ValuationSubring F, ∀ i ∈ d, i.g ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := fun V i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have h_prod_hyp_2 : ∀ j (a c : F), c ≠ 0 →
      ((Pi.single j a : Fin ρ → F), (0 : F)) = (a / c) • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
    intro j a c hc
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext x
    · simp [Pi.single_apply]
    · simp
  refine ⟨d, ⟨fun i hi => ?_, ?_⟩, fun β V hV => ?_, fun β V hV => ?_, ⟨_, log_sum_prod_exists_lem, rfl⟩, fun β hβ => ⟨_, abelian_heights_eq_lem_2914 β hβ, rfl⟩,
    fun β hβ => ?_⟩
  · rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ <;> rfl
  · ext x
    simp only [sum_eq_lem_1098, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
      · exact .inr ⟨j, rfl⟩
      all_goals exact .inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨_, log_sum_prod_exists_lem, rfl⟩
      · exact ⟨_, m1 j, rfl⟩
  ·
    show d.sup (fun i => V.valuation i.s) = V.valuation (G β)
    obtain ⟨a, ha, ha0, h_le_hyp_4510, -⟩ := h_eq_hyp_9780 β
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (le_trans ((val_le_lem_4 V ha0).2 (hV _ h_le_hyp_4510)) (Finset.le_sup (f := fun i => V.valuation i.s) (val_fld_5106 a ha)))
    rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨j, a', -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
    · simp [coreArithmeticDef_64]
    · simp [coreArithmeticDef_64]
    · exact (val_le_lem_4 V (h_nonempty_hyp_28 β)).2 (hV _ (hs₀ a' ha' β))
    · simp [coreArithmeticDef_64]
    · simp [coreArithmeticDef_64]
    · simp [coreArithmeticDef_64]
  ·
    have h_step_hyp_12948 : ∀ (g : IsMultiplicativeSpectrumPoint F ρ) (a a' : F), a ∈ M.CoreArithmeticNs16 β → a' ∈ M.CoreArithmeticNs16 β → CoreArithmeticNs230 E.X M P lam G β g a a' →
        g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
          {matrixLinearDef_1624 E.X M P lam β, matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)})) := by
      rintro g a a' ha ha' ⟨o, ho, rfl⟩
      rw [smul_add, smul_add, smul_comm (G β) a, smul_comm (G β) a', sum_eq_lem_1166]
      refine add_mem (add_mem (Submodule.sum_mem _ fun j _ => ?_) ?_) ?_
      · exact matrix_linear_mem_lem_2108 (hV _ (ho j)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact matrix_linear_mem_lem_2108 (hV _ ha) (Submodule.subset_span ⟨_, .inr (.inl rfl), rfl⟩)
      · exact matrix_linear_mem_lem_2108 (hV _ ha') (Submodule.subset_span ⟨_, .inr (.inr rfl), rfl⟩)
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · show ((Pi.single j a : Fin ρ → F), (0 : F)) ∈ _
        rw [h_prod_hyp_2 j a (G β) (h_nonempty_hyp_28 β)]
        exact matrix_linear_mem_lem_2108 (hV _ (hs₀ a ha β)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact h_step_hyp_12948 _ _ _ (hc₁ σ hσ β).1 (hc₁ σ hσ β).2 (hW₁ σ hσ β)
      · exact h_step_hyp_12948 _ _ _ (hc₂ σ hσ β).1 (hc₂ σ hσ β).2 (hW₂ σ hσ β)
    · have he : ∀ j, G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := by
        intro j
        obtain ⟨a, ha, ha0, h_le_hyp_4510, -⟩ := h_eq_hyp_9780 β
        have : G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) =
            (G β / a) • ((Pi.single j a : Fin ρ → F), (0 : F)) := by
          rw [h_prod_hyp_2 j a (G β) (h_nonempty_hyp_28 β), smul_smul, div_mul_div_cancel₀ ha0, div_self (h_nonempty_hyp_28 β), one_smul]
        rw [this]
        exact matrix_linear_mem_lem_2108 (hV _ h_le_hyp_4510) (h_step_hyp_2078 V _ (val_fld_2816 j a ha))
      have step : ∀ (g : IsMultiplicativeSpectrumPoint F ρ) (o : Fin ρ → F) (u a' : F), g ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V → (∀ j, o j ∈ M.CoreArithmeticNs16 β) → u ≠ 0 →
          u⁻¹ ∈ M.CoreArithmeticNs16 β → g = G β • ((o, 0) + u • matrixLinearDef_1624 E.X M P lam β + a' • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)) →
          G β • matrixLinearDef_1624 E.X M P lam β + (a' / u) • (G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := by
        intro g o u a' hg ho hu hu' matrix_linear_eq_zero_lem_1192
        have h_finrank_le_hyp_98 : G β • ((o, 0) : IsMultiplicativeSpectrumPoint F ρ) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := by
          rw [sum_eq_lem_1166]
          exact Submodule.sum_mem _ fun j _ => matrix_linear_mem_lem_2108 (hV _ (ho j)) (he j)
        have h1 : g - G β • ((o, 0) : IsMultiplicativeSpectrumPoint F ρ) =
            u • (G β • matrixLinearDef_1624 E.X M P lam β + (a' / u) • (G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β))) := by
          rw [matrix_linear_eq_zero_lem_1192]
          match_scalars <;> field_simp
          ring
        have h2 : G β • matrixLinearDef_1624 E.X M P lam β + (a' / u) • (G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)) =
            u⁻¹ • (g - G β • ((o, 0) : IsMultiplicativeSpectrumPoint F ρ)) := by
          rw [h1, inv_smul_smul₀ hu]
        rw [h2]
        exact matrix_linear_mem_lem_2108 (hV _ hu') (sub_mem hg h_finrank_le_hyp_98)
      obtain ⟨h_eq_hyp_6080, σ₁, h_step_hyp_15786, h_step_hyp_50954, hu₁⟩ := hs₁ β
      obtain ⟨h_eq_hyp_9002, σ₂, h_lt_hyp_2044, h_step_hyp_38538, hu₂⟩ := hs₂ β
      obtain ⟨o₁, ho₁, he₁⟩ := hW₁ σ₁ h_step_hyp_15786 β
      obtain ⟨o₂, ho₂, he₂⟩ := hW₂ σ₂ h_lt_hyp_2044 β
      have X₁ := step _ o₁ _ _ (h_step_hyp_2078 V _ (val_fld_4138 σ₁ h_step_hyp_15786)) ho₁ (div_ne_zero h_step_hyp_50954 h_eq_hyp_6080) (by rwa [inv_div]) he₁
      have X₂ := step _ o₂ _ _ (h_step_hyp_2078 V _ (val_fld_5732 σ₂ h_lt_hyp_2044)) ho₂ (div_ne_zero h_step_hyp_38538 h_eq_hyp_9002) (by rwa [inv_div]) he₂
      have h_step_hyp_15664 : G β • matrixLinearDef_1624 E.X M P lam β ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V ∧ G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := by
        by_cases hc : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P
        · simp only [hc, ↓reduceIte] at X₁ X₂
          rw [mul_div_assoc, div_self (div_ne_zero h_step_hyp_50954 h_eq_hyp_6080), mul_one, neg_one_smul, ← sub_eq_add_neg] at X₁
          rw [mul_div_assoc, div_self (div_ne_zero h_step_hyp_38538 h_eq_hyp_9002), mul_one, neg_neg, one_smul] at X₂
          have h2 := hV _ (htwo β)
          constructor
          · have : G β • matrixLinearDef_1624 E.X M P lam β = (2 : F)⁻¹ • ((G β • matrixLinearDef_1624 E.X M P lam β - G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)) +
                (G β • matrixLinearDef_1624 E.X M P lam β + G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β))) := by
              rw [show ∀ x y : IsMultiplicativeSpectrumPoint F ρ, (x - y) + (x + y) = (2 : F) • x from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_ne_zero_hyp_556, one_smul]
            rw [this]
            exact matrix_linear_mem_lem_2108 h2 (add_mem X₁ X₂)
          · have : G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β) = (2 : F)⁻¹ • ((G β • matrixLinearDef_1624 E.X M P lam β + G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)) -
                (G β • matrixLinearDef_1624 E.X M P lam β - G β • matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β))) := by
              rw [show ∀ x y : IsMultiplicativeSpectrumPoint F ρ, (x + y) - (x - y) = (2 : F) • y from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_ne_zero_hyp_556, one_smul]
            rw [this]
            exact matrix_linear_mem_lem_2108 h2 (sub_mem X₂ X₁)
        · simp only [hc, ↓reduceIte, zero_div, zero_smul, add_zero] at X₁
          refine ⟨X₁, ?_⟩
          by_cases hn : β ∈ S.convexMeasureDef_14
          · have ho : ¬(S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P) := by rw [S.prop_fld_1118]; exact fun h => hc h.symm
            have hl : lam (S.matrix_linear_eq_lem_3368 β) = lam β := funext fun j => by         simpa [hc] using hF.jump β j
            have : matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β) = -matrixLinearDef_1624 E.X M P lam β := by
              simp only [matrixLinearDef_1624, matrixDef_400, hc, ho, ↓reduceIte, hl, hgen β hn, div_neg, neg_smul]
            rw [this, smul_neg]
            exact neg_mem X₁
          · have : S.matrix_linear_eq_lem_3368 β = β := not_not.1 fun h => hn ((inj_iff_lem_34 β).2 h)
            rw [this]
            exact X₁
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨j, rfl⟩ | rfl | rfl
      · exact he j
      · exact h_step_hyp_15664.1
      · exact h_step_hyp_15664.2
  ·
    obtain ⟨a, ha, ha0, h_le_hyp_4510, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := h_eq_hyp_9780 β
    obtain ⟨a', ha', h1, h2, h3⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 hβ
    refine ⟨_, val_fld_1812 a ha a' ha', ?_, h1, h2, h3⟩
    refine schemes_curves_iff_lem_180 (hR β) fun V hV => ?_
    have := mul_mem (hV _ (hs₀ a' ha' β)) (hV _ h_le_hyp_4510)
    have e : a' / G β * (G β / a) = a' / a := by field_simp [h_nonempty_hyp_28 β]
    simpa [coreArithmeticDef_64, e] using this

end Arithmetic2.Parshin.ArtinGaloisNs2
