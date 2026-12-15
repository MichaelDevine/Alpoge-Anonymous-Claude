import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGaloisEqPart4
import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGaloisEqPart9
import Proofs.MatrixLinear.ArtinGaloisNs2MapsSubmoduleMem406
import Proofs.MatrixLinear.ArtinGaloisNs2LeSubmodule4
import Proofs.MatrixLinear.WittSubspaceSystemNsMatrixLinearLt
import Proofs.ArtinGalois.ArtinGaloisNs2MatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

open ArtinGaloisNs2.ArtinGaloisNs6 ArtinGaloisNs302

theorem artin_galois_mem_lem_676 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} {b : Valuation Ω ℝ≥0}
    {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {P : Finset S.CoreArithmeticNs3758} {ω : Ω} {io : S.CoreArithmeticNs3758 → Fin ρ} {la : Fin ρ → Ω}
    (h : CoreArithmeticNs2712 b M P ω io la) {V : ValuationSubring F} (hV : MatrixLinearNs622 b V) (a : F) (j : Fin ρ) :
    a • up F (Pi.single j (1 : Ω)) ∈ coreArithmeticDef_62 V a (linearRecurrenceDef F la) := by
  have h0 : la j ≠ 0 := fun e => by simpa [e] using h.size j
  have := matrix_linear_mem_lem_2108 (hV (la j)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h.size j)))
    (supp_iff_lem_4 (V := V) a (show _ ∈ linearRecurrenceDef F la from ⟨j, rfl⟩))
  rwa [smul_comm, ← WittSubspaceSystemNs.matrix_lt_lem_112, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ h0] at this

theorem artin_galois_eq_lem_2310 : IsArtinGaloisEqPred2182 := by
  intro o hS hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G k ω la τ hF hG hR hl
  obtain ⟨d₀, hd⟩ := o.val_fld_4966 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  obtain ⟨⟨J, matrix_eq_zero_lem_168⟩, hs⟩ := hS L Ω F t hB hg E.X b S M hP.model P hP G k hR
  choose s hs using hs
  obtain ⟨Γ, hΓ⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  set B : Finset (IsMultiplicativeSpectrumPoint F ρ) := Finset.image₂ (· • ·) J (Finset.univ.image fun j => up F (Pi.single j (la j))) with h_step_hyp_16512
  have u0 := fun β => mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (CoreArithmeticNs82.artin_galois_ne_zero_lem_414 (P := P) hP.model.pre β))
  have hB' : ∀ β V, ArtinGaloisNs1958 M P β V → polynomial_rings_ne_zero_of_matrix_abs_lem B V = coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β) (linearRecurrenceDef F la) := fun β V hV => by
    rw [polynomial_rings_ne_zero_of_matrix_abs_lem, h_step_hyp_16512, Finset.coe_image₂, prod_eq_lem_320 (u0 β) (matrix_eq_zero_lem_168 β V hV), Finset.coe_image, Finset.coe_univ, Set.image_univ, linearRecurrenceDef]
  have SchemesCurvesNs650 : ∀ g ∈ B, g.2 = 0 := fun g hg => by
    simp only [h_step_hyp_16512, Finset.mem_image₂, Finset.mem_image] at hg
    obtain ⟨_, -, _, ⟨j, -, rfl⟩, rfl⟩ := hg
    simp [up]
  have gi : ∀ T : Finset (IsMultiplicativeSpectrumPoint F ρ), subsetLogPrice (T.image fun g => (coreArithmeticDef_64 g 0 0 0 : MatrixLinearBaseNs Ω F ρ)) = T := fun T => by
    rw [subsetLogPrice, Finset.image_image]
    exact Finset.image_id
  set d := (d₀.image fun i => coreArithmeticDef_64 0 i.s (la * i.e) i.φ) ∪ (Γ ∪ B).image fun g => (coreArithmeticDef_64 g 0 0 0 : MatrixLinearBaseNs Ω F ρ) with h_diff_on_diff_hyp_6
  have g1 : Γ ∪ B ⊆ subsetLogPrice d := (gi _).ge.trans (Finset.image_subset_image Finset.subset_union_right)
  have g2 : ∀ g ∈ subsetLogPrice d, g = 0 ∨ g ∈ Γ ∨ g ∈ B := fun g hg => by
    simp only [subsetLogPrice, h_diff_on_diff_hyp_6, Finset.mem_image, Finset.mem_union] at hg
    obtain ⟨_, ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩ := hg
    exacts [.inl rfl, .inr hg]
  have combinatorics_graph_eq_lem_5482 : ∀ β ∈ P, up F (mvpoly_poly_coeff_ne_zero_lem P io la β) ∈ linearRecurrenceDef F la := fun β h => ⟨io β, by simp [mvpoly_poly_coeff_ne_zero_lem, h]⟩
  have core_arithmetic_eq_lem_16174 : ∀ β, mvpoly_poly_coeff_ne_zero_lem P io la (S.matrix_linear_eq_lem_3368 β) = mvpoly_poly_coeff_ne_zero_lem P io la β := fun β => by simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_iff_lem_32, hA.matrix_linear_eq_lem_3368]
  refine ⟨d, ((P.image fun β => s β • up F (mvpoly_poly_coeff_ne_zero_lem P io la β)) ∪ B).image fun g => coreArithmeticDef_64 g 0 0 0, ⟨fun i hi => ?_, ?_⟩,
    ⟨d₀, hd, fun V => ?_, fun i hi => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), rfl⟩⟩,
    fun β V hV => ?_, fun β V hV g hg => ?_, fun β V hV => ?_, fun β V hV => ?_⟩
  · simp only [h_diff_on_diff_hyp_6, Finset.mem_image, Finset.mem_union] at hi
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := hi <;> rfl
  · have e : (la * ·) '' (sum_eq_lem_1098 d₀ : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j)) := by
      rw [hd.submodule_eq_lem_354.2, Set.image_insert_eq, mul_zero, ← Set.range_comp]
      congr 2
      ext j i
      by_cases h : i = j <;> simp [h]
    rw [sum_eq_lem_1098, h_diff_on_diff_hyp_6, Finset.image_union, Finset.coe_union, Set.union_eq_self_of_subset_right, ← e]
    · simp [sum_eq_lem_1098, Set.image_image, coreArithmeticDef_64]
    · have h0 : (0 : Fin ρ → Ω) ∈ (la * ·) '' (sum_eq_lem_1098 d₀ : Set (Fin ρ → Ω)) := e ▸ Set.mem_insert _ _
      simp only [Finset.coe_image, Set.image_image, coreArithmeticDef_64, sum_eq_lem_1098] at h0 ⊢
      rintro _ ⟨_, -, rfl⟩
      exact h0
  · simp only [mvpoly_poly_ideal_mem_lem_34, h_diff_on_diff_hyp_6, Finset.sup_union, Finset.sup_image]
    exact sup_eq_left.2 (by simp [coreArithmeticDef_64])
  · rw [← (hΓ β V hV).1, show sumDef_8 d V = (subsetLogPrice d).sup fun g => V.valuation g.2 by rw [subsetLogPrice, Finset.sup_image]; rfl]
    refine le_antisymm (Finset.sup_le fun g hg => ?_) (Finset.sup_mono (Finset.subset_union_left.trans g1))
    obtain rfl | h | h := g2 g hg
    · simp
    · exact Finset.le_sup (f := fun g : IsMultiplicativeSpectrumPoint F ρ => V.valuation g.2) h
    · simp [SchemesCurvesNs650 g h]
  · obtain rfl | h | h := g2 g hg
    · simp
    · refine matrix_linear_le_of_card_lem_2 ?_ ((hΓ β V hV).2 g h)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact supp_iff_lem_4 _ (Set.mem_insert _ _)
      · exact abelian_heights_le_lem_1046 (Set.subset_insert _ _) (artin_galois_mem_lem_676 hl
          (fun _ ha => hV.1 _ (M.core_arithmetic_mem_lem_1034 o.k.polynomial_rings_mem_of_has_deriv_deriv_lem hP.model.toCoreArithmeticNs1792 β ha)) _ j)
    · rw [SchemesCurvesNs650 g h, zero_smul, sub_zero]
      exact abelian_heights_le_lem_1046 (Set.subset_insert _ _) ((hB' β V hV).le (Submodule.subset_span h))
  · rw [← hB' β V hV, gi]
    exact le_inf (Submodule.span_mono (Finset.subset_union_right.trans g1))
      (Submodule.span_mono Finset.subset_union_right)
  · have e : ∀ β₀ ∈ P, s β₀ • up F (mvpoly_poly_coeff_ne_zero_lem P io la β₀) - (if β = β₀ ∨ S.matrix_linear_eq_lem_3368 β = β₀ then G β₀ else 0) •
        up F (mvpoly_poly_coeff_ne_zero_lem P io la β₀) ∈ coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β) (linearRecurrenceDef F la) := fun β₀ h =>
      sub_smul (s β₀) _ (up F (mvpoly_poly_coeff_ne_zero_lem P io la β₀)) ▸ submodule_le_lem_218 (u0 β) (hs β₀ β V hV) (combinatorics_graph_eq_lem_5482 β₀ h)
    rw [gi, polynomial_rings_ne_zero_of_matrix_abs_lem, Finset.coe_union, Submodule.span_union, show Submodule.span V (B : Set (IsMultiplicativeSpectrumPoint F ρ)) = _ from
      hB' β V hV]
    refine le_antisymm (sup_le (Submodule.span_le.2 fun g hg => ?_) le_sup_right) (sup_le (matrix_linear_le_of_card_lem_2 ?_) le_sup_right)
    · obtain ⟨β₀, h, rfl⟩ := Finset.mem_image.1 hg
      refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right (e β₀ h))
      split_ifs with h'
      · rcases h' with rfl | rfl
        · exact supp_iff_lem_4 _ rfl
        · exact submodule_le_lem_218 (hR.1.ne β) (hV.1 _ (hR.1.matrix_linear_eq_lem_3368 β)) (by rw [core_arithmetic_eq_lem_16174]; rfl)
      · simp
    · rintro _ rfl
      have m : ∀ β₀ ∈ P, β = β₀ ∨ S.matrix_linear_eq_lem_3368 β = β₀ → G β₀ • up F (mvpoly_poly_coeff_ne_zero_lem P io la β₀) ∈ Submodule.span V
          ↑(P.image fun β => s β • up F (mvpoly_poly_coeff_ne_zero_lem P io la β)) ⊔ coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β) (linearRecurrenceDef F la) := fun β₀ h h' => by
        have := e β₀ h
        rw [if_pos h'] at this
        exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span
          (Finset.mem_image_of_mem _ h)))).1 (Submodule.mem_sup_right this)
      by_cases h : β ∈ P
      · exact m β h (.inl rfl)
      by_cases h' : S.matrix_linear_eq_lem_3368 β ∈ P
      · have := hR.1.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)
        rw [S.prop_fld_1118, M.artin_galois_iff_lem_772] at this
        exact artin_galois_mem_of_submodule_lem_14 (hR.1.ne _) (hV.1 _ this) (core_arithmetic_eq_lem_16174 β ▸ m _ h' (.inr rfl))
      · simp [mvpoly_poly_coeff_ne_zero_lem, h, h', WittSubspaceSystemNs.tensor_liouville_eq_lem_944]

theorem artin_galois_eq_lem_1868 : IsArtinGaloisEqPred2096 := by
  intro o hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hl hd
  obtain ⟨d₀, h₀, artin_galois_eq_lem_9628, hφ⟩ := hd.core_arithmetic_eq_lem_15082
  obtain ⟨l1, sqrtNormIntegralDef⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d₀ hF hc h₀
  have pre := hP.model.pre
  have x0 := CoreArithmeticNs82.artin_galois_ne_zero_lem_414 (P := P) pre
  have matrixLinearDef_936 : ∀ β, M.gen E.X β ≠ 0 := fun β h => (o.abs_exists_lem_148.val_fld_6154 L Ω F t hB E.X b S M pre).1.1.ne β (by simp [h])
  set τ := t - algebraMap L Ω c with hτ
  have h_lt_hyp_930 : τ ≠ 0 := fun e => by
    obtain ⟨δ, h1, h2, -⟩ := hE.lift
    rw [sub_eq_zero.1 e, h2] at h1
    exact zero_ne_one h1
  have nd : ∀ β ∈ P, w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧ b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧
      b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1 := fun β h => by
    have e : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) = b.1 (w (io β)) := by
      rw [← pre.ext (S.matrix_linear_eq_lem_3368 β).1, ← hA.width β h, map_mul, artin_galois_eq_lem_1302 pre, mul_one]
    have polynomial_rings_lt_lem_158 : b.1 (w (io β)) ≠ 0 := by
      rw [← e]
      simpa [matrixDef_400, h] using x0 β
    have p := (hk.pow β h).2
    refine ⟨by simpa using polynomial_rings_lt_lem_158, (algebraMap Ω F).injective ?_, e ▸ p, ?_, ?_⟩
    · rw [← hl.node β h, hA.width β h, map_mul, Algebra.smul_def]
    · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 polynomial_rings_lt_lem_158), ← e]
      exact l1 β h
    · rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', p]
      exact pow_le_one₀ zero_le (pre.par β).1.2.2
  have combinatorics_graph_eq_of_card_prod_lem : ∀ j, b.1 (E.κ ⬝ᵥ Pi.single j (la j) * τ) ≤ 1 := fun j => by
    rw [dotProduct_single]
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, h, rfl⟩ := h
      obtain ⟨h1, h2, -, h4, h5⟩ := nd β h
      rw [show E.κ (io β) * la (io β) * τ = τ * E.κ (io β) / w (io β) * ω by rw [← h2]; field_simp, map_mul]
      exact mul_le_one' h4 h5
    · rw [hl.one j fun β h1 h2 => h ⟨β, h1, h2⟩, mul_one, mul_comm]
      exact hc.base j
  have artin_galois_le_lem_2990 : ∀ e ∈ sum_eq_lem_1098 d, e ∈ core_arithmetic_mem_lem_4 b.1 d := fun e he i hi => by
    rw [hd.submodule_eq_lem_354.1 i hi, one_smul]
    exact Submodule.subset_span he
  have e1 : linearRecurrenceDef F la ⊆ up F '' core_arithmetic_mem_lem_4 b.1 d := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, artin_galois_le_lem_2990 _ (hd.submodule_eq_lem_354.2.ge (.inr ⟨j, rfl⟩)), rfl⟩
  refine ⟨fun V hV => ?_, c, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  swap
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (hd.submodule_eq_lem_354.2.ge (Set.mem_insert _ _))
    have := core_arithmetic_eq_lem_15176 i hi
    rw [hd.submodule_eq_lem_354.1 i hi, one_smul, hd.submodule_eq_lem_354.2] at this
    clear core_arithmetic_eq_lem_15176
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain rfl | ⟨j, rfl⟩ := he
      exacts [by simp, combinatorics_graph_eq_of_card_prod_lem j]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, add_mul]; exact b.1.map_add_le hx hy
    | smul a x _ hx => rw [Subring.smul_def, dotProduct_smul, smul_eq_mul, mul_assoc, map_mul]; exact mul_le_one' a.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, ArtinGaloisNs1958 M P β V := by
    obtain ⟨β, h⟩ := o.abs_exists_lem_148.centre L Ω F t hB E.X b S M pre V hV
    rcases V.mem_or_inv_mem (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / matrixDef_400 M P β) with h' | h'
    · exact ⟨β, h, h'⟩
    · exact ⟨S.matrix_linear_eq_lem_3368 β, by rwa [M.artin_galois_iff_lem_772], by rwa [S.prop_fld_1118, ← inv_div]⟩
  have sl : IsAbsExistsPred290 E d₀ ⊆ IsAbsExistsPred290 E d := fun _ ⟨i, hi, e⟩ => (hφ i hi).elim fun j h => ⟨j, h.1, by rw [h.2, e]⟩
  have xV := ArtinGaloisNs3212.artin_galois_mem_lem_1110 hP hβ.1 β (.inl rfl)
  have IsSubmoduleAbsExistsPred58 : ∀ (a a' : F) e, a' ≠ 0 → a * algebraMap Ω F (E.κ ⬝ᵥ e * τ) / a' ∈ V →
      a • artinGaloisDef_1212 E.κ (up F e) ∈ coreArithmeticDef_62 V a' (IsAbsExistsPred290 E d) := fun a a' e h0 h => by
    convert submodule_le_lem_218 h0 h (sl (sqrtNormIntegralDef β V hβ.1).1) using 1
    rw [← map_smul, artin_galois_eq_lem_6238, MatrixLinearMapsNs2.matrix_linear_eq_lem_8516]
    simp [mul_assoc, h_lt_hyp_930]
  obtain ⟨z, m, matrix_linear_mem_lem_1776, m1, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, log_sum_prod_exists_lem⟩ : ∃ z m : F, z ^ N * (matrixDef_400 M P β ^ k β) ^ 2 ∈ V ∧ m ^ N / matrixDef_400 M P β ^ k β ∈ V ∧
      (matrixDef_400 M P β ^ 2)⁻¹ • up F (mvpoly_poly_coeff_ne_zero_lem P io (1 : Fin ρ → Ω) β) = z • up F (mvpoly_poly_coeff_ne_zero_lem P io la β) ∧
      z * algebraMap Ω F (E.κ ⬝ᵥ mvpoly_poly_coeff_ne_zero_lem P io la β * τ) ∈ V ∧ rho E.κ (up F (mvpoly_poly_coeff_ne_zero_lem P io la β)) ∈ coreArithmeticDef_62 V m (IsAbsExistsPred290 E d) := by
    by_cases h : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P
    swap
    · exact ⟨0, 0, by simp [hN.ne'], by simp [hN.ne'], by simp [mvpoly_poly_coeff_ne_zero_lem, h, WittSubspaceSystemNs.tensor_liouville_eq_lem_944], by simp,
        by simp [mvpoly_poly_coeff_ne_zero_lem, h, WittSubspaceSystemNs.tensor_liouville_eq_lem_944, ← artin_galois_eq_lem_6238]⟩
    obtain ⟨⟨h1, h2, h3, h4, -⟩, core_arithmetic_eq_lem_23628, h7⟩ : (w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧
        b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧ b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1) ∧ ω ≠ 0 ∧
        algebraMap Ω F (w (io β)) = matrixDef_400 M P β * matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) := by
      simp only [matrixDef_400, artin_galois_iff_lem_32, h, if_true]
      rcases h with h | h
      · exact ⟨nd β h, (hk.pow β h).1, (hA.width β h).symm⟩
      · exact ⟨by simpa [hA.matrix_linear_eq_lem_3368, hk.matrix_linear_eq_lem_3368] using nd _ h, (hk.pow _ h).1,
          by simpa [hA.matrix_linear_eq_lem_3368, S.prop_fld_1118, mul_comm] using (hA.width _ h).symm⟩
    have u1 := hV (ω ^ N / w (io β) ^ k β) (by simp [h3, h1])
    have core_arithmetic_eq_lem_20322 := hV (w (io β) ^ k β / ω ^ N) (by simp [h3, h1])
    have wittMvpolyPolyDef_84 := hV _ h4
    have a0 : algebraMap Ω F (la (io β)) ≠ 0 := by simpa using left_ne_zero_of_mul (h2 ▸ core_arithmetic_eq_lem_23628)
    have := x0 β
    have := x0 (S.matrix_linear_eq_lem_3368 β)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hk.one β).2
    simp only [← h2, map_div₀, map_pow, map_mul, h7] at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
    refine ⟨(matrixDef_400 M P β ^ 2 * algebraMap Ω F (la (io β)))⁻¹, algebraMap Ω F ω, ?_, ?_, ?_, ?_, ?_⟩
    · convert mul_mem core_arithmetic_eq_lem_20322 (pow_mem hβ.2 e) using 1
      simp only [inv_pow, mul_pow, div_pow]
      field_simp
      ring
    · convert mul_mem u1 (pow_mem (ArtinGaloisNs3212.artin_galois_mem_lem_1110 hP hβ.1 _ (.inr rfl)) (k β)) using 1
      simp only [← h2, map_mul, h7, mul_pow]
      field_simp
    · ext j
      · by_cases h' : j = io β <;> simp [up, mvpoly_poly_coeff_ne_zero_lem, h, h']
        field_simp
      · simp [up]
    · convert mul_mem wittMvpolyPolyDef_84 hβ.2 using 1
      simp only [mvpoly_poly_coeff_ne_zero_lem, h, if_true, dotProduct_single, map_mul]
      field_simp
    · rw [← one_smul F (rho _ _)]
      refine IsSubmoduleAbsExistsPred58 1 _ _ (by simpa using core_arithmetic_eq_lem_23628) ?_
      convert wittMvpolyPolyDef_84 using 1
      simp only [mvpoly_poly_coeff_ne_zero_lem, h, if_true, dotProduct_single, map_mul, ← h2, h7]
      field_simp
  have u0 := mul_ne_zero (hG.complex_analytic_eq_lem_98.ne β) (pow_ne_zero (k β) (x0 β))
  have combinatorics_graph_eq_lem_5482 : mvpoly_poly_coeff_ne_zero_lem P io la β ∈ sum_eq_lem_1098 d := hd.submodule_eq_lem_354.2.ge <| by
    unfold mvpoly_poly_coeff_ne_zero_lem
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  refine ⟨G β, matrixDef_400 M P β ^ k β, z, m, mvpoly_poly_coeff_ne_zero_lem P io la β, (lam β, 1), hG.complex_analytic_eq_lem_98.ne β, pow_ne_zero _ (x0 β),
    by rw [artin_galois_eq_lem_9628, h₀.size β V hβ.1], ?_, artin_galois_le_lem_2990 _ combinatorics_graph_eq_lem_5482, ⟨1, _, combinatorics_graph_eq_lem_5482, (one_smul _ _).symm⟩, pow_mem xV _, matrix_linear_mem_lem_1776, m1, rfl,
    fun g hg => abelian_heights_le_lem_1046 (Set.insert_subset_insert e1) (matrix_linear_ne_zero_lem_38 ▸ hd.sec β V hβ g hg), fun g hg => ?_, log_sum_prod_exists_lem,
    fun v core_arithmetic_eq_lem_15176 => ((hd.sub β V hβ).le.trans (sup_le le_sup_left ((abelian_heights_le_lem_1046 e1).trans le_sup_right)))
      (Submodule.subset_span core_arithmetic_eq_lem_15176),
    Submodule.mem_sup_left ((hd.sub β V hβ).ge (Submodule.mem_sup_left (supp_iff_lem_4 _ rfl)))⟩
  · rw [hd.top β V hβ, absDef_436, ← o.val_fld_116 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1, mul_comm (G β), map_div₀]
    have : V.valuation (M.gen E.X β) ≠ 0 := by simpa using matrixLinearDef_936 β
    field_simp
  · rw [← sub_add_cancel g (g.2 • (lam β, 1)), ← artin_galois_eq_lem_6238, map_add, map_smul]
    refine add_mem (artin_galois_mem_of_submodule_lem_20 _ ?_ (matrix_linear_ne_zero_lem_38 ▸ hd.sec β V hβ g hg))
      (artin_galois_mem_of_submodule_lem_4 _ (fun s hs => submodule_le_lem_218 u0 ?_ (sl hs)) (sqrtNormIntegralDef β V hβ.1).2)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · rw [map_smul, smul_smul]
        exact IsSubmoduleAbsExistsPred58 _ _ _ u0 (by rwa [mul_assoc, mul_div_cancel_left₀ _ u0])
      · exact IsSubmoduleAbsExistsPred58 _ _ _ u0 (by rw [mul_div_cancel_left₀ _ u0]; exact hV _ (combinatorics_graph_eq_of_card_prod_lem j))
    · obtain ⟨i, hi, rfl⟩ := CoreArithmeticNs206.matrix_linear_exists_lem_728 hg
      rw [← div_div_eq_mul_div, ← val_le_lem_4 V (div_ne_zero u0 (matrixLinearDef_936 β)), ← hd.top β V hβ]
      exact Finset.le_sup (f := fun i : MatrixLinearBaseNs Ω F ρ => V.valuation i.g.2) hi

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
