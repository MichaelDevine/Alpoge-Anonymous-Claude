import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1196

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem artin_galois_iff_lem_772 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) : M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) = M.CoreArithmeticNs16 β := by
  ext a
  simp only [ComplexAnalyticNs64.CoreArithmeticNs16, ComplexAnalyticNs64.Over, S.prop_fld_1118]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem inj_iff_lem_34 {S : MatrixLinearNs2202 L} (β : S.CoreArithmeticNs3758) : β ∈ S.convexMeasureDef_14 ↔ S.matrix_linear_eq_lem_3368 β ≠ β := by
  simp [MatrixLinearNs2202.convexMeasureDef_14]

theorem artin_galois_ne_zero_lem_92 {S : MatrixLinearNs2202 L} {β : S.CoreArithmeticNs3758} (h : β ∈ S.convexMeasureDef_14) : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := by
  rw [inj_iff_lem_34] at h ⊢
  intro e
  rw [S.prop_fld_1118] at e
  exact h e.symm

omit [Algebra L Ω] in
theorem artin_galois_mem_lem_772 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {β : S.CoreArithmeticNs3758} {c : Ω}
    {q : F} (hp : M.par β ∈ M.CoreArithmeticNs16 β) (hp' : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β)
    (hc : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c) (hc0 : c ≠ 0) (core_arithmetic_eq_lem_15176 : M.v β.1 (M.par β) = 1)
    (hv' : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par (S.matrix_linear_eq_lem_3368 β)) = 1) (h1 : q * M.par β ∈ M.CoreArithmeticNs16 β)
    (h2 : q * M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β) : q ∈ M.CoreArithmeticNs16 β := by
  have hpq : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 hc0
  have hpne : M.par β ≠ 0 := left_ne_zero_of_mul hpq
  have h_step_hyp_46280 : M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := right_ne_zero_of_mul hpq
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inl hq
    have e := hC.val_eq_lem_308 Ω F x _ _ hpne h_step_hyp_46280
    rw [hc, hC.val_fld_270 Ω F x c hc0] at e
    have a1 := (hp.1 x hx).resolve_left hpne
    have a2 := (hp'.1 x hx).resolve_left h_step_hyp_46280
    have e2 := hC.val_eq_lem_308 Ω F x q (M.par β) hq hpne
    have a3 := (h1.1 x hx).resolve_left (mul_ne_zero hq hpne)
    exact Or.inr (by omega)
  · have h := h1.2.1
    rwa [map_mul, core_arithmetic_eq_lem_15176, mul_one] at h
  · have h := h2.2.2
    rwa [map_mul, hv', mul_one] at h

theorem artin_galois_eq_lem_354 {K : Type} [Field K] {G G' A A' B B' p p' g l σ : K} (hG : G ≠ 0) (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hg : g ≠ 0) (h1 : σ = G * (A * (p / g) + A' * (p' / -g)))
    (h2 : σ = G' * (B * (p' / -g) + B' * (p / g))) :
    (G' * (B * (p' / -g) * (l + g / (p * p')) + B' * (p / g) * l) -
        G * (A * (p / g) * l + A' * (p' / -g) * (l + g / (p * p')))) / G = (A' - G' / G * B) / p ∧
      (A' - G' / G * B) / p * p = A' - G' / G * B ∧ (A' - G' / G * B) / p * p' = A - G' / G * B' := by
  have e : G * (A * p - A' * p') = G' * (B' * p - B * p') := by
    have h := h1.symm.trans h2
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-(l * p)) * e
  · field_simp
  · field_simp
    linear_combination (-1 : K) * e

def schemes_curves_exists_lem_2 {ρ : ℕ} {S : MatrixLinearNs2202 L} (X : Frame Ω F) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758)
    (lam : S.CoreArithmeticNs3758 → Fin ρ → F) (G a a' : S.CoreArithmeticNs3758 → F) (j : Fin ρ) (β : S.CoreArithmeticNs3758) : F :=
  G β * (a β * (matrixDef_400 M P β / M.gen X β) * lam β j +
    a' β * (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / M.gen X (S.matrix_linear_eq_lem_3368 β)) * lam (S.matrix_linear_eq_lem_3368 β) j)

omit [Algebra L Ω] in
theorem artin_galois_le_lem_3696 {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (β : S.CoreArithmeticNs3758) :
    M.v β.1 (G β) ≤ artinGaloisDef_732 M G β.1 :=
  le_ciSup (f := fun P => M.v β.1 (G ⟨β.1, P⟩))
    ⟨M.v β.1 (G β), by rintro _ ⟨P', rfl⟩; exact (hG.size β.1 P' β.2).le⟩ β.2

end ArtinGaloisNs1196

open ArtinGaloisNs1196 in
theorem artin_galois_eq_lem_6362 : IsMatrixLinearEqPred1810 := by
  intro k abs_exists_lem_148 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w₀ io hP hA f lam hF n G hG σ a a' hσ
  have hpre := hP.model.pre
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h_eq_hyp_8192 := k.loc.coord L Ω F t hB E.X b S M hpre
  have h_eq_hyp_7290 := k.loc.val_fld_974 L Ω F t hB E.X b S M hpre
  have h_le_hyp_6126 := k.loc.complex_analytic_eq_lem_98 L Ω F t hB E.X b S M hpre
  have hSp := k.loc.split L Ω F t hB E.X b S M hpre
  have hgen : ∀ β, M.gen E.X β ≠ 0 := fun β h0 => by
    have h := (h_le_hyp_6126 β).2.1
    simp [ComplexAnalyticNs64.val_le_lem_110, h0] at h
  have h_step_hyp_1820 : ConvexMeasureConeNs24 M G ∅ :=
    ⟨fun β _ h => by simp at h, fun i hi => by simp at hi, fun i _ => by have := hG.deg i; omega⟩
  have hxx : ∀ β, M.v β.1 (matrixDef_400 M P β) ≤ 1 := fun β => by
    unfold matrixDef_400
    split_ifs
    · exact (hpre.par β).1.2.1
    · simp
  have hxo : ∀ β, M.v β.1 (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β)) ≤ 1 := fun β => by
    unfold matrixDef_400
    split_ifs
    · have h := (hpre.par (S.matrix_linear_eq_lem_3368 β)).1.2.2
      rwa [S.prop_fld_1118] at h
    · simp
  have key : ∀ j, ∃ φ : F, ∀ β, (φ - schemes_curves_exists_lem_2 E.X M P lam G a a' j β) / G β ∈ M.CoreArithmeticNs16 β := by
    intro j
    refine abs_exists_lem_148.artin_galois_exists_of_abs_lem_6 L Ω F t hB E.X b S M hpre G ∅ hG.complex_analytic_eq_lem_98 h_step_hyp_1820 (schemes_curves_exists_lem_2 E.X M P lam G a a' j) ?_ ?_ ?_
    ·
      intro β
      obtain ⟨h_eq_hyp_5980, h_step_hyp_12378, h_step_hyp_20204⟩ := hσ β
      obtain ⟨h_step_hyp_1302, h_step_hyp_33398, h_eq_hyp_1278⟩ := hσ (S.matrix_linear_eq_lem_3368 β)
      rw [S.prop_fld_1118] at h_eq_hyp_1278
      rw [artin_galois_iff_lem_772] at h_step_hyp_1302 h_step_hyp_33398
      obtain ⟨R, hR⟩ := (hSp β).1
      have val_fld_892 : ∀ z, z ∈ M.CoreArithmeticNs16 β ↔ z ∈ R := fun z => by rw [← hR]; rfl
      have h_step_hyp_46212 := hF.jump β j
      unfold schemes_curves_exists_lem_2
      rw [S.prop_fld_1118]
      by_cases hc : (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β
      · rw [ite_eq_left hc] at h_step_hyp_46212
        have hn : β ∈ S.convexMeasureDef_14 := hc.1.elim (fun h => hP.sub h) fun h => by
          have h' := artin_galois_ne_zero_lem_92 (hP.sub h)
          rwa [S.prop_fld_1118] at h'
        have hx : matrixDef_400 M P β = M.par β := ite_eq_left hc.1
        have hy : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) = M.par (S.matrix_linear_eq_lem_3368 β) := ite_eq_left (by rw [S.prop_fld_1118]; exact hc.1.symm)
        obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
        have hpq : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
        rw [hx, hy, (h_eq_hyp_7290 β hn).1] at h_step_hyp_20204 h_eq_hyp_1278
        obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_354 (l := lam β j) (hG.complex_analytic_eq_lem_98.ne β) (left_ne_zero_of_mul hpq)
          (right_ne_zero_of_mul hpq) (hgen β) h_step_hyp_20204 h_eq_hyp_1278
        rw [h_step_hyp_46212, hx, hy, (h_eq_hyp_7290 β hn).1, e1]
        have hu : G (S.matrix_linear_eq_lem_3368 β) / G β ∈ R := (val_fld_892 _).1 (hG.complex_analytic_eq_lem_98.matrix_linear_eq_lem_3368 β)
        refine artin_galois_mem_lem_772 hC (hpre.par β).1 (by rw [← artin_galois_iff_lem_772]; exact (hpre.par (S.matrix_linear_eq_lem_3368 β)).1) hpp hc0
          (h_eq_hyp_8192 β).2.2.1 (h_eq_hyp_8192 (S.matrix_linear_eq_lem_3368 β)).2.2.1 ?_ ?_
        · rw [e2, val_fld_892]
          exact R.sub_mem ((val_fld_892 _).1 h_step_hyp_12378) (R.mul_mem hu ((val_fld_892 _).1 h_step_hyp_1302))
        · rw [matrix_linear_eq_lem_9940, val_fld_892]
          exact R.sub_mem ((val_fld_892 _).1 h_eq_hyp_5980) (R.mul_mem hu ((val_fld_892 _).1 h_step_hyp_33398))
      · rw [ite_eq_right hc, add_zero] at h_step_hyp_46212
        rw [h_step_hyp_46212]
        have e : G (S.matrix_linear_eq_lem_3368 β) * (a (S.matrix_linear_eq_lem_3368 β) * (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / M.gen E.X (S.matrix_linear_eq_lem_3368 β)) * lam β j +
            a' (S.matrix_linear_eq_lem_3368 β) * (matrixDef_400 M P β / M.gen E.X β) * lam β j) -
            G β * (a β * (matrixDef_400 M P β / M.gen E.X β) * lam β j +
              a' β * (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / M.gen E.X (S.matrix_linear_eq_lem_3368 β)) * lam β j) = 0 := by
          linear_combination lam β j * h_step_hyp_20204 - lam β j * h_eq_hyp_1278
        rw [e, zero_div, val_fld_892]
        exact R.zero_mem
    ·
      have second : ∀ β, M.v β.1 (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) * ((lam (S.matrix_linear_eq_lem_3368 β) j - f j) / M.gen E.X (S.matrix_linear_eq_lem_3368 β))) ≤ 1 := by
        intro β
        by_cases hn : β ∈ S.convexMeasureDef_14
        · have h_step_hyp_46212 := hF.jump β j
          rw [(h_eq_hyp_7290 β hn).1]
          by_cases hc : (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β
          · rw [ite_eq_left hc] at h_step_hyp_46212
            have hy : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) = M.par (S.matrix_linear_eq_lem_3368 β) := ite_eq_left (by rw [S.prop_fld_1118]; exact hc.1.symm)
            obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
            have hpq : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
            have hp := left_ne_zero_of_mul hpq
            have hp' := right_ne_zero_of_mul hpq
            have hg := hgen β
            have e : matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) * ((lam (S.matrix_linear_eq_lem_3368 β) j - f j) / -M.gen E.X β) =
                -(matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) * ((lam β j - f j) / M.gen E.X β)) - (M.par β)⁻¹ := by
              rw [h_step_hyp_46212, hy]
              field_simp
              ring
            rw [e]
            refine ((M.v _).map_sub _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_neg, map_mul]
              exact mul_le_one' (hxo β) (hF.sum_ne_zero_of_abs_lem β j)
            · rw [map_inv₀, (h_eq_hyp_8192 β).2.2.1, inv_one]
          · rw [ite_eq_right hc, add_zero] at h_step_hyp_46212
            rw [h_step_hyp_46212, div_neg, mul_neg, Valuation.map_neg, map_mul]
            exact mul_le_one' (hxo β) (hF.sum_ne_zero_of_abs_lem β j)
        · have ho : S.matrix_linear_eq_lem_3368 β = β := by
            by_contra h
            exact hn ((inj_iff_lem_34 β).2 h)
          have h := hxo β
          rw [ho] at h ⊢
          rw [map_mul]
          exact mul_le_one' h (hF.sum_ne_zero_of_abs_lem β j)
      have hb : ∀ β, M.v β.1 (schemes_curves_exists_lem_2 E.X M P lam G a a' j β - σ * f j) ≤ artinGaloisDef_732 M G β.1 := by
        intro β
        obtain ⟨h_eq_hyp_5980, h_step_hyp_12378, h_step_hyp_20204⟩ := hσ β
        have e : schemes_curves_exists_lem_2 E.X M P lam G a a' j β - σ * f j = G β * (a β * matrixDef_400 M P β *
            ((lam β j - f j) / M.gen E.X β) + a' β * (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) *
              ((lam (S.matrix_linear_eq_lem_3368 β) j - f j) / M.gen E.X (S.matrix_linear_eq_lem_3368 β)))) := by
          rw [h_step_hyp_20204]
          unfold schemes_curves_exists_lem_2
          ring
        rw [e, map_mul]
        refine mul_le_of_le_of_le_one (artin_galois_le_lem_3696 hG.complex_analytic_eq_lem_98 β) (((M.v _).map_add _ _).trans (max_le ?_ ?_))
        · rw [map_mul, map_mul]
          exact mul_le_one' (mul_le_one' h_eq_hyp_5980.2.1 (hxx β)) (hF.sum_ne_zero_of_abs_lem β j)
        · rw [map_mul]
          exact mul_le_one' h_step_hyp_12378.2.1 (second β)
      intro i P₁ P₂
      have e : schemes_curves_exists_lem_2 E.X M P lam G a a' j ⟨i, P₁⟩ - schemes_curves_exists_lem_2 E.X M P lam G a a' j ⟨i, P₂⟩ =
          (schemes_curves_exists_lem_2 E.X M P lam G a a' j ⟨i, P₁⟩ - σ * f j) -
            (schemes_curves_exists_lem_2 E.X M P lam G a a' j ⟨i, P₂⟩ - σ * f j) := by ring
      rw [e]
      exact ((M.v i).map_sub _ _).trans (max_le (hb ⟨i, P₁⟩) (hb ⟨i, P₂⟩))
    ·
      have hfin : ({x : Place Ω F | x.nat_deg_exists_lem (G (M.sp x)) ≠ 0} ∪
          ({x | E.X.K x ≠ 0} ∪ {x | ¬x.suppSumProdDef 0 (E.h j)})).Finite := by
        refine hG.complex_analytic_eq_lem_98.fin.union (E.X.K.hasFiniteSupport.union ?_)
        by_cases h0 : E.h j = 0
        · exact Set.finite_empty.subset fun x hx => hx (Or.inl h0)
        · exact (hC.val_fld_6160 Ω F _ h0).subset fun x hx hx0 => hx (Or.inr (by omega))
      refine hfin.subset fun x hx => ?_
      by_contra h_step_hyp_23802
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h_step_hyp_23802
      obtain ⟨h_ne_zero_hyp_1506, hK0, infPlaceFinPlaceDiscrDef⟩ := h_step_hyp_23802
      apply hx
      have h_mem_hyp_1504 : M.Over x (M.sp x) := Or.inl rfl
      have h_step_hyp_50560 : M.Over x (S.matrix_linear_eq_lem_3368 (M.sp x)) := Or.inr (S.prop_fld_1118 _).symm
      have toR : ∀ {z : F} {β'}, z ∈ M.CoreArithmeticNs16 β' → M.Over x β' → z ∈ x.R :=
        fun hz h => (hC.val_fld_892 Ω F x _).2 (hz.1 x h)
      have h_step_hyp_56698 : ∀ {z : F}, x.nat_deg_exists_lem z = 0 → z⁻¹ ∈ x.R := fun {z} hz => by
        by_cases h0 : z = 0
        · rw [h0, inv_zero]
          exact x.R.zero_mem
        · refine (hC.val_fld_892 Ω F x _).2 (Or.inr ?_)
          rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h0, hz]
          rfl
      have h_step_hyp_61504 : G (M.sp x) ∈ x.R := (hC.val_fld_892 Ω F x _).2 (Or.inr h_ne_zero_hyp_1506.ge)
      have h_step_hyp_11556 : E.complexAnalyticDef_2 x.R j ∈ x.R := by
        unfold Ext.complexAnalyticDef_2
        split_ifs
        · exact x.R.zero_mem
        · exact (hC.val_fld_892 Ω F x _).2 infPlaceFinPlaceDiscrDef
      have h_mem_hyp_36 : ∀ β', M.Over x β' → matrixDef_400 M P β' ∈ x.R := fun β' h => by
        unfold matrixDef_400
        split_ifs
        · exact toR (hpre.par β').1 h
        · exact x.R.one_mem
      have h_eq_hyp_8736 : ∀ β', M.Over x β' → lam β' j / M.gen E.X β' ∈ x.R := fun β' h => by
        have e : lam β' j / M.gen E.X β' = E.complexAnalyticDef_2 x.R j * (M.gen E.X β')⁻¹ -
            (E.complexAnalyticDef_2 x.R j - lam β' j) / M.gen E.X β' := by ring
        rw [e]
        exact sub_mem (mul_mem h_step_hyp_11556 (h_step_hyp_56698 (by rw [(h_le_hyp_6126 β').1 x h]; exact hK0)))
          ((hC.val_fld_892 Ω F x _).2 (hF.reg β' x h j))
      have e : schemes_curves_exists_lem_2 E.X M P lam G a a' j (M.sp x) = G (M.sp x) * (a (M.sp x) * matrixDef_400 M P (M.sp x) *
          (lam (M.sp x) j / M.gen E.X (M.sp x)) + a' (M.sp x) * matrixDef_400 M P (S.matrix_linear_eq_lem_3368 (M.sp x)) *
            (lam (S.matrix_linear_eq_lem_3368 (M.sp x)) j / M.gen E.X (S.matrix_linear_eq_lem_3368 (M.sp x)))) := by
        unfold schemes_curves_exists_lem_2
        ring
      rw [e]
      exact (hC.val_fld_892 Ω F x _).1 (mul_mem h_step_hyp_61504 (add_mem
        (mul_mem (mul_mem (toR (hσ _).1 h_mem_hyp_1504) (h_mem_hyp_36 _ h_mem_hyp_1504)) (h_eq_hyp_8736 _ h_mem_hyp_1504))
        (mul_mem (mul_mem (toR (hσ _).2.1 h_mem_hyp_1504) (h_mem_hyp_36 _ h_step_hyp_50560)) (h_eq_hyp_8736 _ h_step_hyp_50560))))
  choose φ hφ using key
  refine ⟨φ, fun β => ⟨fun j => (φ j - schemes_curves_exists_lem_2 E.X M P lam G a a' j β) / G β, fun j => hφ j β, ?_⟩⟩
  have h_mem_hyp_1618 := hG.complex_analytic_eq_lem_98.ne β
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [matrixLinearDef_1624, schemes_curves_exists_lem_2, Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [matrixLinearDef_1624, Prod.smul_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [(hσ β).2.2]
    ring

end Arithmetic2.Parshin.ArtinGaloisNs2
