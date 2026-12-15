import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

open ArtinGaloisNs302 (mvpolyPolyIdealDef_2)

private theorem mvpoly_poly_exists_of_ideal_prime_lem {F : Type} [Field F] {x y q ε σ l g : F} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hq : q ≠ 0)
    (e : q = x + ε * y) : σ * (l + g / (x * y)) + σ * ε * -g / (y * (y + ε * x)) * 1 = σ * l + σ * ε * g / (x * q) * 1 := by
  rw [show y + ε * x = ε * q by rcases hε with rfl | rfl <;> rw [e] <;> ring]
  rcases hε with rfl | rfl <;> field_simp <;> rw [e] <;> ring

theorem artin_galois_eq_lem_2868 : ArtinGaloisNs1700 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  have hM := hP.model.pre
  have hC := o.k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have val_fld_6154 := (o.abs_exists_lem_148.val_fld_6154 L Ω F t hB E.X b S M hM).1
  have matrixLinearDef_936 : ∀ β, M.gen E.X β ≠ 0 := fun β => by simpa using val_fld_6154.1.ne β
  have x0 := CoreArithmeticNs82.artin_galois_ne_zero_lem_414 (P := P) hM
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := CoreArithmeticNs82.mvpoly_poly_eq_lem_28 (P := P) o hB hM (fun β => G β / M.gen E.X β) k fun ε hε => by
    obtain ⟨g1, g2⟩ := hR.2.2 ε hε (mvpolyPolyIdealDef_2 M P ε) fun _ => rfl
    obtain ⟨m1, -, log_sum_prod_exists_lem⟩ := ((o.abs_exists_lem_148.mul L Ω F t hB E.X b S M hM).2 _ g1).2.1 _ val_fld_6154.1
    rw [show (fun β => G β / M.gen E.X β * mvpolyPolyIdealDef_2 M P ε β ^ k β) =
      (fun β => G β * mvpolyPolyIdealDef_2 M P ε β ^ k β) * (M.gen E.X)⁻¹ from funext fun β => by simp [div_eq_mul_inv, mul_right_comm]]
    refine ⟨m1, fun i => ?_⟩
    have := (o.twist L Ω F t hB hg E.X b S M hP.model P hP).1 i
    have := (log_sum_prod_exists_lem i).2.1
    have := (val_fld_6154.2.2 i).1
    have := g2 i
    omega
  have key : ∀ σ ∈ J, ∃ W : Fin ρ → F, ∀ β V, ArtinGaloisNs1958 M P β V → (W, σ) - σ • (lam β, 1) ∈ coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β)
      (insert ((matrixDef_400 M P β ^ 2)⁻¹ • up F (mvpoly_poly_coeff_ne_zero_lem P io (1 : Fin ρ → Ω) β)) (linearRecurrenceDef F (1 : Fin ρ → Ω))) := fun σ hσ => by
    obtain ⟨ε, hε, hs⟩ := mvpolyPolyDef_950 σ hσ
    have polynomialRingsDef_1212 := CoreArithmeticNs82.artin_galois_eq_lem_852 hM hP.sub hε
    have q0 : ∀ β, mvpolyPolyIdealDef_2 M P ε β ≠ 0 := fun β h => by simpa [h] using polynomialRingsDef_1212 β
    have ite : ∀ β j, algebraMap Ω F (mvpoly_poly_coeff_ne_zero_lem P io 1 β j) = if (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β then 1 else 0 := fun β j => by
      by_cases h : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P <;> by_cases h' : j = io β <;> simp [mvpoly_poly_coeff_ne_zero_lem, h, h']
    choose W hW using fun j => CoreArithmeticNs82.artin_galois_exists_of_abs_lem_6 o hB hM hP.sub hR hε (fun β => σ * lam β j +
      σ * ε * M.gen E.X β / (matrixDef_400 M P β * mvpolyPolyIdealDef_2 M P ε β) * algebraMap Ω F (mvpoly_poly_coeff_ne_zero_lem P io 1 β j)) (σ * f j) (fun β => by
        rw [hF.jump, ite, ite, hA.matrix_linear_eq_lem_3368]
        simp only [ArtinGaloisNs6.artin_galois_iff_lem_32]
        split_ifs with h
        · have a1 := x0 β
          have a2 := x0 (S.matrix_linear_eq_lem_3368 β)
          have a3 := q0 β
          rw [(o.k.loc.val_fld_974 L Ω F t hB E.X b S M hM β (ArtinGaloisNs6.artin_galois_mem_lem_1112 hP.sub h.1)).1]
          simp only [matrixDef_400, mvpolyPolyIdealDef_2, S.prop_fld_1118, h.1, h.1.symm, if_true] at a1 a2 a3 ⊢
          exact mvpoly_poly_exists_of_ideal_prime_lem hε a1 a2 a3 rfl
        · simp) (fun β => by
        have a1 := (hs β).2.1
        have a2 := matrixLinearDef_936 β
        have a3 := hR.1.ne β
        have polynomial_rings_le_lem_1128 := q0 β
        have e : σ * lam β j + σ * ε * M.gen E.X β / (matrixDef_400 M P β * mvpolyPolyIdealDef_2 M P ε β) * algebraMap Ω F (mvpoly_poly_coeff_ne_zero_lem P io 1 β j) -
            σ * f j = G β * (mvpolyPolyIdealDef_2 M P ε β ^ k β * (σ / (G β / M.gen E.X β * mvpolyPolyIdealDef_2 M P ε β ^ k β) *
              ((lam β j - f j) / M.gen E.X β + ε / (matrixDef_400 M P β * mvpolyPolyIdealDef_2 M P ε β) * algebraMap Ω F (mvpoly_poly_coeff_ne_zero_lem P io 1 β j)))) := by
          field_simp
          ring
        rw [e, map_mul, map_mul, map_mul, map_pow, polynomialRingsDef_1212, one_pow, one_mul]
        refine mul_le_of_le_one_right' (mul_le_one' a1 ((M.v _).map_add_le (hF.sum_ne_zero_of_abs_lem β j) ?_))
        rw [ite]
        split_ifs <;> simp [polynomialRingsDef_1212, CoreArithmeticNs82.artin_galois_ne_zero_lem_142 hM, ArtinGaloisNs6.val_eq_lem_172 _ hε])
      (((S.convexMeasureDef_14.finite_toSet.biUnion fun β _ => CoreArithmeticNs82.combinatoricsGraphDef_72 o.k (σ * lam β j + σ * ε * M.gen E.X β /
        (matrixDef_400 M P β * mvpolyPolyIdealDef_2 M P ε β) * algebraMap Ω F (mvpoly_poly_coeff_ne_zero_lem P io 1 β j))).union ((CoreArithmeticNs82.combinatoricsGraphDef_72 o.k σ).union
        ((CoreArithmeticNs82.combinatoricsGraphDef_72 o.k (E.h j)).union E.X.K.hasFiniteSupport))).subset fun x hx => by
        by_cases hn : M.sp x ∈ S.convexMeasureDef_14
        · exact .inl (Set.mem_biUnion hn hx)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support, ← hC.val_fld_892 Ω F] at c hx
        have a1 := (hC.val_fld_892 Ω F x _).2 (hF.reg _ x (.inl rfl) j)
        have a2 := (hC.val_fld_892 Ω F x _).2 (.inr (((o.k.loc.complex_analytic_eq_lem_98 L Ω F t hB E.X b S M hM _).1 x (.inl rfl)).trans c.2.2.2).ge)
        have a3 : E.complexAnalyticDef_2 x.R j ∈ x.R := by
          unfold Ext.complexAnalyticDef_2
          split_ifs
          exacts [x.R.zero_mem, c.2.2.1]
        have polynomial_rings_le_lem_1128 := sub_mem a3 (mul_mem a1 a2)
        rw [div_mul_cancel₀ _ (matrixLinearDef_936 _), sub_sub_cancel] at polynomial_rings_le_lem_1128
        rw [ite, if_neg fun h => hn (ArtinGaloisNs6.artin_galois_mem_lem_1112 hP.sub h.1), mul_zero, add_zero] at hx
        exact hx (mul_mem c.2.1 polynomial_rings_le_lem_1128))
    refine ⟨W, fun β V hV => ?_⟩
    have a0 := mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (x0 β))
    have m1 := Submodule.sum_mem (coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β) (insert ((matrixDef_400 M P β ^ 2)⁻¹ • up F (mvpoly_poly_coeff_ne_zero_lem P io (1 : Fin ρ → Ω) β))
      (linearRecurrenceDef F (1 : Fin ρ → Ω)))) (t := Finset.univ) fun j _ => submodule_le_lem_218 a0 (hW j β V hV) (.inr ⟨j, rfl⟩)
    have log_sum_prod_exists_lem : σ * ε * M.gen E.X β / (matrixDef_400 M P β * mvpolyPolyIdealDef_2 M P ε β) * matrixDef_400 M P β ^ 2 / (G β * matrixDef_400 M P β ^ k β) ∈ V := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hR.2.1 β)
      have := mul_mem (mul_mem (hV.1 _ (hs β)) (hV.1 _ (ArtinGaloisNs6.artin_galois_le_lem_1368 M β hε))) (pow_mem (CoreArithmeticNs82.artin_galois_mem_lem_318 hM hε hV) n)
      have a1 := x0 β
      have a2 := matrixLinearDef_936 β
      have a3 := hR.1.ne β
      have polynomial_rings_le_lem_1128 := q0 β
      convert this using 1
      simp only [hn, div_pow]
      field_simp
      ring
    convert add_mem m1 (submodule_le_lem_218 a0 log_sum_prod_exists_lem (Set.mem_insert _ _)) using 1
    rw [smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ (x0 β))]
    ext j
    · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      ring
    · simp [up, Prod.snd_sum]
  choose! W hW using key
  refine ⟨J.image fun σ => (W σ, σ), fun β V hV => ⟨?_, fun g hg => ?_⟩⟩
  · rw [Finset.sup_image, ← div_mul_eq_mul_div, ← core_arithmetic_eq_lem_9840 β V hV]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hg
    exact hW σ hσ β V hV

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
