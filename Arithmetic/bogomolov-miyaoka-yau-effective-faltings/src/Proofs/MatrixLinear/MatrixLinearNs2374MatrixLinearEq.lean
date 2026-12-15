import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs2374

open Arithmetic2.CoreArithmeticNs3662

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem matrix_linear_eq_zero_lem_198 (hL : LinearRecurrenceNs64) [MatrixLinearNs232 k' F'] (hg : 2 ≤ genus k' F')
    (b : Derivation ℤ F' F') (hb : ∀ c, b (algebraMap k' F' c) = 0)
    (hreg : ∀ P : Place k' F', P.suppSumProdDef 0 (b P.polynomial_rings_exists_lem_18)) : b = 0 := by
  obtain ⟨x, hx, -⟩ := (inferInstance : MatrixLinearNs232 k' F').prime_spectrum_abs_mem_lem
  have hnc : ∀ c : k', x ≠ algebraMap k' F' c := by
    rintro c rfl
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.val_fld_2444 k' F' x hnc
  let X : Frame k' F' := ⟨x, D, hD⟩
  let b' : Derivation k' F' F' :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := fun c f => by
        show b (c • f) = c • b f
        rw [Algebra.smul_def, Algebra.smul_def, b.leibniz, hb, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := b.map_one_eq_zero
      leibniz' := b.leibniz }
  have hmul : ∀ f, b f = b x * D f := by
    intro f
    have h := congrArg (fun e : Derivation k' F' F' => e f) (hL.val_fld_2134 k' F' D b' x hD)
    simpa [b'] using h
  have hh : b x = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have hmem : b x ∈ matrixDef_200 k' (-X.K) := by
      rw [hL.val_fld_2362 k' F']
      intro P
      have hz := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
      obtain ⟨hDz, hK⟩ := X.matrix_linear_ne_zero_lem_864 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 hL.val_fld_2682 P hz
      have mvpoly_poly_tot_deg_le_lem_206 : b x * D P.polynomial_rings_exists_lem_18 ≠ 0 := mul_ne_zero coeff_ne_zero_of_val_lem hDz
      have hr := hreg P
      rw [hmul] at hr
      have h0 := (P.matrix_linear_iff_lem_570 mvpoly_poly_tot_deg_le_lem_206).mp hr
      rw [hL.val_eq_lem_308 k' F' P _ _ coeff_ne_zero_of_val_lem hDz] at h0
      refine Or.inr ?_
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, hK]
      change 0 ≤ P.nat_deg_exists_lem (b x) + P.nat_deg_exists_lem (X.D P.polynomial_rings_exists_lem_18) at h0
      omega
    have IsPolyCoeffNatDegLePred6 : (-X.K).deg_ne_lem < 0 := by
      rw [SchemesCurvesNs8.matrix_linear_eq_lem_5160, hL.val_fld_2456 k' F' X]
      omega
    rw [hL.val_fld_1184 k' F' _ IsPolyCoeffNatDegLePred6, Submodule.mem_bot] at hmem
    exact coeff_ne_zero_of_val_lem hmem
  ext f
  rw [hmul, hh, zero_mul, Derivation.zero_apply]

theorem matrix_linear_eq_lem_294 : ConvexMeasureNs256 (0 : Derivation ℤ k k) (0 : Derivation ℤ F F) := by
  intro c
  simp

theorem artin_galois_subset_lem_46 (hL : LinearRecurrenceNs64) (hE : IsPolynomialRingsEqPred920) [MatrixLinearNs232 k F] [IsAlgClosed k']
    (i₁ i₂ : k →+* k') (j₁ j₂ : F →+* F') (h₁ : MatrixLinearNs2546 i₁ j₁) (h₂ : MatrixLinearNs2546 i₂ j₂)
    (hi : ∀ c, ∃ c₀, i₂ c = i₁ c₀) (hg : 2 ≤ genus k F) (f : F) : j₂ f ∈ Set.range j₁ := by
  obtain ⟨hA, -, hC, hD⟩ := hE
  obtain ⟨h_mem_hyp_2010, hgen, -, -, -, -, -, -⟩ := hA k F k' F' i₁ j₁ h₁
  have h_eq_hyp_6656 := (hA k F k' F' i₂ j₂ h₂).2.2.2.2.2.2.2
  have := h_mem_hyp_2010
  apply hD k F k' F' i₁ j₁ h₁
  intro d' a' ha' h_step_hyp_14332
  have hd₁ : ∀ c, d' (i₁ c) = 0 := by
    intro c
    have h := ha' (i₁ c)
    rw [← h₁.comm, h_step_hyp_14332] at h
    exact (map_eq_zero_iff (algebraMap k' F') (algebraMap k' F').injective).mp h.symm
  have hd₂ : ∀ c, d' (i₂ c) = i₂ ((0 : Derivation ℤ k k) c) := by
    intro c
    obtain ⟨c₀, hc⟩ := hi c
    rw [hc, hd₁, Derivation.zero_apply, map_zero]
  obtain ⟨a₂, ha₂, hk₂⟩ := h_eq_hyp_6656 0 0 d' matrix_linear_eq_lem_294 hd₂
  have witt_subspace_eq_zero_lem_174 : ∀ P : Place k F, P.suppSumProdDef 0 ((0 : Derivation ℤ F F) P.polynomial_rings_exists_lem_18) := fun P => by
    rw [Derivation.zero_apply]
    exact Or.inl rfl
  have h_eq_hyp_8586 := (hC k F k' F' i₁ j₁ h₁ 0 0 d' a' matrix_linear_eq_lem_294 ha'
    (fun f => by rw [h_step_hyp_14332, Derivation.zero_apply, map_zero])).1.mp witt_subspace_eq_zero_lem_174
  have h_eq_hyp_7840 := (hC k F k' F' i₂ j₂ h₂ 0 0 d' a₂ matrix_linear_eq_lem_294 ha₂ hk₂).1.mp witt_subspace_eq_zero_lem_174
  have hb : ∀ c, (a' - a₂) (algebraMap k' F' c) = 0 := by
    intro c
    rw [Derivation.sub_apply, ha' c, ha₂ c, sub_self]
  have hreg : ∀ P : Place k' F', P.suppSumProdDef 0 ((a' - a₂) P.polynomial_rings_exists_lem_18) := fun P => by
    rw [Derivation.sub_apply]
    exact P.matrix_linear_eq_lem_4472 hL.val_eq_lem_308 hL.artinGaloisDef_482 (h_eq_hyp_8586 P) (h_eq_hyp_7840 P)
  have heq : a' = a₂ :=
    sub_eq_zero.mp (matrix_linear_eq_zero_lem_198 hL (hgen ▸ hg) _ hb hreg)
  rw [heq, hk₂, Derivation.zero_apply, map_zero]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs2374

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open MatrixLinearNs2374

theorem matrix_linear_mem_lem_706 : IsPolynomialRingsEqPred210 := by
  intro hL _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj hg σ j' hj'
  have h₁ : ∀ f, j' f ∈ Set.range j :=
    artin_galois_subset_lem_46 hL hE i (i.comp σ.toRingHom) j j' hj hj' (fun c => ⟨σ c, rfl⟩) hg
  have h₂ : ∀ f, j f ∈ Set.range j' :=
    artin_galois_subset_lem_46 hL hE (i.comp σ.toRingHom) i j' j hj' hj (fun c => ⟨σ.symm c, by simp⟩) hg
  have hrange : j'.range = j.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact h₁ f
    · rintro ⟨f, rfl⟩
      exact h₂ f
  let e : F ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => j.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let e' : F ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun a b h => j'.injective (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let J : F ≃+* F := (e'.trans (RingEquiv.subringCongr hrange)).trans e.symm
  have key : ∀ f, j (J f) = j' f := by
    intro f
    have h := congrArg Subtype.val (e.apply_symm_apply (RingEquiv.subringCongr hrange (e' f)))
    exact h
  refine ⟨J, fun c => j.injective ?_⟩
  rw [key, hj'.comm, hj.comm]
  rfl

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
