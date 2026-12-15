import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs944

theorem artin_galois_iff_lem_772 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) : M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) = M.CoreArithmeticNs16 β := by
  ext a
  simp only [ComplexAnalyticNs64.CoreArithmeticNs16, ComplexAnalyticNs64.Over, S.prop_fld_1118, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem artin_galois_eq_lem_3676 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} (κ : Fin ρ → Ω) (g : F) (j : Fin ρ) :
    rho κ (g • ((Pi.single j 1 : Fin ρ → F), (0 : F))) = (algebraMap Ω F (κ j) * g, 0) := by
  simp [rho, Pi.single_apply, Algebra.smul_def]

theorem sum_eq_lem_244 {F : Type} [Field F] {ρ : ℕ} (IsNatDegLePred24 x g q τ : F) (a l : Fin ρ → F) (hτ : τ ≠ 0) :
    ∑ j, a j * (IsNatDegLePred24 * (x / g * l j)) = IsNatDegLePred24 * x * (q / g) + IsNatDegLePred24 * (x * (τ * (∑ j, a j * l j - q) / g) / τ) := by
  have h : ∑ j, a j * (IsNatDegLePred24 * (x / g * l j)) = IsNatDegLePred24 * x / g * ∑ j, a j * l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp
    ring

theorem artin_galois_eq_zero_lem_282 {F : Type} [Field F] (a D : F → F) (p q : F) (hq : q = a p / D p) :
    (q / (p / D p), 1 / (p / D p)) = matrixDef_2 a D p ∨ (q / (p / D p), 1 / (p / D p)) = 0 := by
  by_cases hp : p = 0
  · right; simp [hp]
  by_cases hD : D p = 0
  · right; simp [hD]
  left
  subst hq
  simp only [matrixDef_2, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

theorem artin_galois_eq_lem_1634 {F : Type} [Field F] (a D : F → F) (φ q gen k τ : F) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (hD : D φ ≠ 0)
    (hk : k = τ * (a φ - q * D φ)) :
    (q / gen, 1 / gen) = (φ * (gen * D φ)⁻¹) • matrixDef_2 a D φ - (k * (gen * D φ)⁻¹ / τ, 0) := by
  by_cases hg : gen = 0
  · simp [hg]
  subst hk
  simp only [matrixDef_2, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

end ArtinGaloisNs944

open ArtinGaloisNs944 in
theorem artin_galois_eq_lem_7098 : IsMatrixLinearEqPred2010 := by
  intro k abs_exists_lem_148 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV i hi
  obtain ⟨β, hβ⟩ := abs_exists_lem_148.centre L Ω F t hB E.X b S M hP.model.pre V hV
  set τ : Ω := t - algebraMap L Ω c with h_step_hyp_22742
  obtain ⟨mvpoly_poly_det_exists_lem_2, hdt, hdc, hlift⟩ := hE.lift
  have h_step_hyp_14214 : mvpoly_poly_det_exists_lem_2 τ = 1 := by simp [h_step_hyp_22742, hdt, hdc]
  have h_le_hyp_8702 : τ ≠ 0 := fun h => by simp [h] at h_step_hyp_14214
  have h_ne_zero_hyp_290 : algebraMap Ω F τ ≠ 0 := by simpa using h_le_hyp_8702
  have h_mem_hyp_1332 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_step_hyp_14214, map_one]
  have h_step_hyp_32778 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_mem_hyp_1618 : G β ≠ 0 := hG.complex_analytic_eq_lem_98.ne β
  obtain ⟨i', hi', hs⟩ := Finset.exists_mem_eq_sup d ⟨i, hi⟩ fun i => V.valuation i.s
  have log_height_finrank_log_le_lem_8 : V.valuation i'.s = V.valuation (G β) := by
    rw [← hs]; exact hd.size β V hβ
  have hs0 : i'.s ≠ 0 := by
    intro h; rw [h, map_zero, eq_comm, map_eq_zero] at log_height_finrank_log_le_lem_8; exact h_mem_hyp_1618 log_height_finrank_log_le_lem_8
  have hu : G β / i'.s ∈ V := (val_le_lem_4 V hs0).1 log_height_finrank_log_le_lem_8.ge
  set T : Submodule V (F × F) :=
    Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixDef_2 E.a E.X.D i''.φ} with hT
  have hdl : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, (G β * z) • matrixDef_2 E.a E.X.D φ ∈ T := by
    rintro φ ⟨j, hj, rfl⟩ z hz
    have hmem : i'.s • matrixDef_2 E.a E.X.D j.φ ∈ T := Submodule.subset_span ⟨i', hi', j, hj, rfl⟩
    have := T.smul_mem (⟨G β / i'.s * z, mul_mem hu hz⟩ : V) hmem
    convert this using 1
    change _ = (G β / i'.s * z) • i'.s • matrixDef_2 E.a E.X.D j.φ
    rw [smul_smul]
    congr 1
    field_simp
  have hcst : ∀ z ∈ V, (G β * (z / algebraMap Ω F τ), (0 : F)) ∈ T := by
    intro z hz
    obtain ⟨j, hj, h_step_hyp_16052⟩ := hd.base
    have := hdl _ ⟨j, hj, h_step_hyp_16052⟩ z hz
    convert this using 1
    simp only [matrixDef_2, h_mem_hyp_1332, h_step_hyp_32778, Prod.smul_mk, smul_eq_mul, zero_div, mul_zero]
    congr 1
    ring
  have hV' : ∀ β', (β' = β ∨ β' = S.matrix_linear_eq_lem_3368 β) → ∀ a ∈ M.CoreArithmeticNs16 β', a ∈ V := by
    rintro β' (rfl | rfl) a ha
    · exact hβ a ha
    · exact hβ a (by rwa [artin_galois_iff_lem_772] at ha)
  have h_step_hyp_15664 : ∀ β', (β' = β ∨ β' = S.matrix_linear_eq_lem_3368 β) → rho E.κ (G β • matrixLinearDef_1624 E.X M P lam β') ∈ T := by
    intro β' hβ'
    have hO := hV' β' hβ'
    have hxx : matrixDef_400 M P β' ∈ V := by
      unfold matrixDef_400; split_ifs
      · exact hO _ (hP.model.par β').1
      · exact V.one_mem
    set p := M.par β' with h_step_hyp_13888
    set q := E.a p / E.X.D p with h_step_hyp_4582
    set gen := M.gen E.X β' with h_step_hyp_36238
    set A : F := ∑ j, E.κ j • lam β' j with h_step_hyp_60346
    have hw0 := hO _ (hc.lift β')
    set polynomial_rings_lt_lem_158 := τ • (A - q) / gen with h_step_hyp_47670
    have hsplit : rho E.κ (G β • matrixLinearDef_1624 E.X M P lam β') =
        (G β * matrixDef_400 M P β') • (q / gen, 1 / gen) + (G β * (matrixDef_400 M P β' * polynomial_rings_lt_lem_158 / algebraMap Ω F τ), 0) := by
      simp only [rho, matrixLinearDef_1624, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, Pi.smul_apply]
      rw [h_step_hyp_47670, Algebra.smul_def]
      refine Prod.ext ?_ ?_
      · simp only [Algebra.smul_def, h_step_hyp_60346]
        exact sum_eq_lem_244 _ _ _ _ _ _ _ h_ne_zero_hyp_290
      · ring
    rw [hsplit]
    refine T.add_mem ?_ (by simpa [mul_div_assoc] using hcst _ (mul_mem hxx hw0))
    by_cases hn : β' ∈ S.convexMeasureDef_14
    · have hgen : gen = p / E.X.D p := by simp [h_step_hyp_36238, ComplexAnalyticNs64.gen, hn, h_step_hyp_13888]
      rcases artin_galois_eq_zero_lem_282 E.a E.X.D p q h_step_hyp_4582 with h | h
      · rw [hgen, h]
        obtain ⟨j, hj, h_step_hyp_16052⟩ := hd.node β' hn
        exact hdl _ ⟨j, hj, h_step_hyp_16052⟩ _ hxx
      · rw [hgen, h, smul_zero]; exact T.zero_mem
    · obtain ⟨j, hj, h_mem_hyp_3136, h_step_hyp_13790, -, hinv⟩ := hd.smooth β' hn
      have hk := hO _ (hc.keep β' j.φ h_mem_hyp_3136)
      have h_ne_zero_hyp_34 : j.φ ≠ 0 := fun h => h_step_hyp_13790 (by simp [h])
      rw [artin_galois_eq_lem_1634 E.a E.X.D j.φ q gen (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) h_ne_zero_hyp_290 h_ne_zero_hyp_34 h_step_hyp_13790
        (Algebra.smul_def _ _)]
      rw [smul_sub]
      refine T.sub_mem ?_ ?_
      · rw [smul_smul, mul_assoc]
        exact hdl _ ⟨j, hj, rfl⟩ _ (mul_mem hxx (mul_mem (hO _ h_mem_hyp_3136) (hO _ hinv)))
      · have := hcst _ (mul_mem hxx (mul_mem hk (hO _ hinv)))
        convert this using 1
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        congr 1
        ring
  have hgen : ∀ x ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {matrixLinearDef_1624 E.X M P lam β, matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)}), rho E.κ x ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, rfl⟩ | hx
    · rw [artin_galois_eq_lem_3676]
      have := hcst _ (hV (τ * E.κ j) (hc.base j))
      convert this using 1
      congr 1
      rw [map_mul]
      field_simp
    · rcases hx with rfl | rfl
      · exact h_step_hyp_15664 β (.inl rfl)
      · exact h_step_hyp_15664 _ (.inr rfl)
  have hmem : i.g ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  rw [hd.span β V hβ] at hmem
  suffices h : ∀ x ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {matrixLinearDef_1624 E.X M P lam β, matrixLinearDef_1624 E.X M P lam (S.matrix_linear_eq_lem_3368 β)})), rho E.κ x ∈ T from h _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero =>
    have h0 : rho E.κ (0 : IsMultiplicativeSpectrumPoint F ρ) = 0 := by ext <;> simp [rho]
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy => rw [← artin_galois_eq_lem_6238, map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    have : rho E.κ (a • x) = a • rho E.κ x := by
      change artinGaloisDef_1212 E.κ ((a : F) • x) = (a : F) • artinGaloisDef_1212 E.κ x
      exact map_smul _ _ _
    rw [this]; exact T.smul_mem a hx

end Arithmetic2.Parshin.ArtinGaloisNs2
