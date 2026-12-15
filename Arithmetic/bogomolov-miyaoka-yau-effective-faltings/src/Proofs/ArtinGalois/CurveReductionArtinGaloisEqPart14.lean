module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1850
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEq
public import Proofs.MatrixLinear.CurveReductionFieldSumEqMatrix

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem ArtinGaloisNs1850.artin_galois_eq_lem_7534 {s : ArtinGaloisNs502} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : ArtinGaloisNs1850 s) (A : ℕ) (tendsto_eq_lem_514 : CoreArithmeticStruct508 s.σ.g → R) (abs_eq_lem_636 : R) (i : CoreArithmeticStruct444 s.σ.g) :
    φ (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 i) = t.tensorLiouvilleDef_6 A (fun j => φ (tendsto_eq_lem_514 j)) (φ abs_eq_lem_636) i := by
  rcases i with i | (_ | _) <;> simp only [ArtinGaloisNs1850.tensorLiouvilleDef_6] <;> (try split_ifs) <;> simp

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type} {V : ArtinGaloisNs388 hT s d Ω} {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (ArtinGaloisNs1850 s)}

private theorem ArtinGaloisNs388.artin_galois_iff_lem_636 (V : ArtinGaloisNs388 hT s d Ω) (x : ∀ o, (V.X o).F)
    (hx : ∀ o, ht (x o) ≤ c * V.J o) : ∃ y : V.PolynomialRingsNs28, ∀ o, V.value_2 o y = x o := by
  refine ⟨⟨x, PolynomialRingsNs822.mvpoly_poly_weighted_homog_iff_lem.mpr ⟨max c 0, fun o => (hx o).trans ?_⟩⟩, fun o => rfl⟩
  have h1 := V.toArtinGaloisNs2982.matrix_linear_le_lem_14 o
  calc c * V.J o ≤ max c 0 * V.J o := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max c 0 * max 1 (V.J o) := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _)

private theorem ArtinGaloisNs388.matrix_eq_lem_16 (V : ArtinGaloisNs388 hT s d Ω) (x : V.PolynomialRingsNs28) :
    ∃ y : V.PolynomialRingsNs28, ∀ o, V.value_2 o y = (V.value_2 o x)⁻¹ :=
  ⟨⟨_, PolynomialRingsNs822.convex_measure_mem_lem_6 x.2⟩, fun _ => rfl⟩

theorem ArtinGaloisNs2524.artin_galois_prop_lem_190 (hs : s.MatrixLinearNs220) (h : ∀ o, ArtinGaloisNs2524 V pivot A c δ o)
    (hΛ : ∀ o, (h o).IsConvexMeasureExistsPred58 = Λ) :
    ∃ D : CoreArithmeticNs970 s Λ V.PolynomialRingsNs28, ∀ o, (D.schemesCurvesDef_528 (V.value_2 o)).ArtinGaloisNs2492 (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) ∧
      (h o).ArtinGaloisNs138 (D.schemesCurvesDef_528 (V.value_2 o)) := by
  classical
  obtain ⟨U, h_le_hyp_3910⟩ := V.artin_galois_iff_lem_636 (c := c) (fun o => ((h o).U : (V.X o).F)) fun o =>
    (log_le_lem_392 _).trans (h o).log_le_lem_702
  obtain ⟨q, hqv⟩ := V.artin_galois_iff_lem_636 (c := c) (fun o => ((h o).q : (V.X o).F)) fun o =>
    (log_le_lem_392 _).trans (h o).log_eventually_lem_2
  obtain ⟨prop_fld_1488, hUinv⟩ := V.matrix_eq_lem_16 U
  obtain ⟨abs_eq_lem_636, h_lt_hyp_1826⟩ := V.matrix_eq_lem_16 q
  choose t htv using fun i => V.artin_galois_iff_lem_636 (c := c) (fun o => (h o).t i) fun o => (h o).prop_fld_1630 i
  choose tendsto_eq_lem_514 h_step_hyp_8450 using fun i => V.matrix_eq_lem_16 (t i)
  simp only [h_le_hyp_3910, hqv, htv] at hUinv h_lt_hyp_1826 h_step_hyp_8450
  have h_step_hyp_31472 : U * prop_fld_1488 = 1 := Subtype.ext <| funext fun o => by
    change V.value_2 o (U * prop_fld_1488) = V.value_2 o 1
    rw [map_mul, map_one, h_le_hyp_3910, hUinv, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).val_fld_1548.ne')]
  have h_step_hyp_62604 : q * abs_eq_lem_636 = 1 := Subtype.ext <| funext fun o => by
    change V.value_2 o (q * abs_eq_lem_636) = V.value_2 o 1
    rw [map_mul, map_one, hqv, h_lt_hyp_1826, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).q_pos.ne')]
  obtain ⟨b, h_subset_hyp_30, h_step_hyp_60262, hbq, h_step_hyp_51136, hb⟩ := V.artin_galois_eq_lem_4118 hs h_step_hyp_31472 h_step_hyp_62604
  let sc : Λ → CoreArithmeticStruct444 s.σ.g → V.PolynomialRingsNs28 := fun f => f.1.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636
  have mvpoly_poly_supp_mem_lem_114 : ∀ o (f : Λ) i, V.value_2 o (sc f i) = (h o).tensorLiouvilleDef_6 f.1 i := fun o f i => by
    simp only [sc, ArtinGaloisNs1850.artin_galois_eq_lem_7534, h_step_hyp_8450, h_lt_hyp_1826]
  obtain ⟨cl, polynomial_rings_eq_lem_148, h_eq_hyp_6184, hcan⟩ := V.witt_subspace_eq_lem_1678 hb sc
  let B : Λ → Matrix (Fin (coreArithmeticDef_1262 s.σ.g 4)) (Fin (coreArithmeticDef_1262 s.σ.g 4)) V.PolynomialRingsNs28 := fun f =>
    Matrix.of fun l a => ((cl.table f (f.1.line l)).τ (f.1.deriv_supp_norm_eq_zero_lem l a)).coeff (f.1.index l)
  have hB : ∀ o (f : Λ), (B f).map (V.value_2 o) = (V.C o).primeSpectrumMatrixCoeffDef (V.f o) f.1 ((h o).tensorLiouvilleDef_6 f.1) := by
    intro o f
    ext l a
    have := (hcan o f (f.1.line l)).trace (f.1.deriv_supp_norm_eq_zero_lem l a)
    simp only [CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs704.schemesCurvesDef_528, mvpoly_poly_supp_mem_lem_114] at this
    simp only [B, Matrix.map_apply, Matrix.of_apply, ArtinGaloisNs1470.primeSpectrumMatrixCoeffDef, ← this, Polynomial.coeff_map]
  have hinv : ∀ o (f : Λ), ∃ N : Matrix (Fin (coreArithmeticDef_1262 s.σ.g 4)) (Fin (coreArithmeticDef_1262 s.σ.g 4)) (V.X o).F, N * (V.C o).primeSpectrumMatrixCoeffDef (V.f o) f.1 ((h o).tensorLiouvilleDef_6 f.1) = 1 := by
    intro o f
    have hf : f.1 ∈ (h o).IsConvexMeasureExistsPred58 := (hΛ o).symm ▸ f.2
    rcases hf with ⟨l, hl⟩ | ⟨v, core_arithmetic_eq_lem_15176⟩
    · obtain ⟨N, hN, -⟩ := ((h o).prop_fld_998 l).inverse
      exact ⟨N, by rw [← hl]; exact hN⟩
    · obtain ⟨N, hN, -⟩ := ((h o).prop_fld_1232 v).inverse
      exact ⟨N, by rw [← core_arithmetic_eq_lem_15176]; exact hN⟩
  have hleft : ∀ f : Λ, ∃ N : Matrix _ _ V.PolynomialRingsNs28, N * B f = 1 := fun f =>
    PolynomialRingsNs822.matrix_eq_of_inj_lem_4 (B f) fun o => by
      rw [Matrix.linearIndependent_cols_iff_isUnit]
      change IsUnit ((B f).map (V.value_2 o))
      rw [hB o f]
      obtain ⟨N, hN⟩ := hinv o f
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hN)
  choose N' hN' using hleft
  let θ : Λ → Fin (coreArithmeticDef_1262 s.σ.g 4) → V.PolynomialRingsNs28 := fun f a =>
    if f.1.infinite then t ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ * abs_eq_lem_636 ^ 8 else 1
  let M : Λ → Fin (coreArithmeticDef_1262 s.σ.g 4) → V.PolynomialRingsNs28 := fun f j =>
    U * q ^ (8 * f.1.combinatoricsGraphDef_18) * sc f (s.coreArithmeticDef_560 pivot) * N' f pivot j
  have h_sum_hyp_218 : ∀ (f : Λ) a, ∑ l, M f l * B f l a =
      if a = pivot then U * q ^ (8 * f.1.combinatoricsGraphDef_18) * sc f (s.coreArithmeticDef_560 a) else 0 := by
    intro f a
    have := congr_fun (congr_fun (hN' f) pivot) a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [M, mul_assoc, ← Finset.mul_sum, this]
    by_cases ha : a = pivot
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  have h_step_hyp_51922 : ∀ o (f : Λ), V.value_2 o (cl.scale f (.inr true)) = 1 := fun o f => by
    rw [polynomial_rings_eq_lem_148, mvpoly_poly_supp_mem_lem_114]
    simp [ArtinGaloisNs1850.tensorLiouvilleDef_6]
  refine ⟨⟨b, cl, θ, M⟩, fun o => ⟨⟨(hb o).artin_galois_prop_lem_1308, h_eq_hyp_6184 o _, fun f => h_step_hyp_51922 o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩⟩⟩
  · change V.value_2 o (θ f a) * V.value_2 o (cl.scale f (s.coreArithmeticDef_560 a)) = V.value_2 o b.abs_eq_lem_636 ^ (8 * f.1.combinatoricsGraphDef_18)
    rw [polynomial_rings_eq_lem_148, mvpoly_poly_supp_mem_lem_114, h_step_hyp_51136, h_lt_hyp_1826]
    simp only [θ, ArtinGaloisNs1850.tensorLiouvilleDef_6, ArtinGaloisNs1850.combinatoricsGraphDef_18, CoreArithmeticNs88.card_prod_ne_zero_lem]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, h_lt_hyp_1826, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).convex_measure_ne_zero_lem_172 _), mul_one]
    · simp
  · change V.value_2 o (cl.scale f (.inl i)) = V.value_2 o b.abs_eq_lem_636 ^ (A * f.1.combinatoricsGraphDef_18)
    rw [polynomial_rings_eq_lem_148, mvpoly_poly_supp_mem_lem_114, h_step_hyp_51136, h_lt_hyp_1826]
    simp only [ArtinGaloisNs1850.tensorLiouvilleDef_6, ArtinGaloisNs1850.combinatoricsGraphDef_18]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.value_2 o) (h_sum_hyp_218 f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.value_2 o), map_zero] at this
    change ∑ l, V.value_2 o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.deriv_supp_norm_eq_zero_lem l a)).map (V.value_2 o)).coeff
        (f.1.index l) = if a = pivot then V.value_2 o b.U * V.value_2 o b.q ^ (8 * f.1.combinatoricsGraphDef_18) *
          V.value_2 o (cl.scale f (s.coreArithmeticDef_560 a)) else 0
    rw [h_subset_hyp_30, hbq, polynomial_rings_eq_lem_148]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.value_2 o b.prop_fld_1488 = _
    rw [h_step_hyp_60262, hUinv]
  · change V.value_2 o b.abs_eq_lem_636 = _
    rw [h_step_hyp_51136, h_lt_hyp_1826]
  · have := hcan o f η
    simp only [mvpoly_poly_supp_mem_lem_114] at this
    exact this
  · change V.value_2 o (θ f a) = _
    simp only [θ]
    split_ifs
    · rw [map_mul, map_pow, htv, h_lt_hyp_1826]
    · exact map_one _
  · have mvpoly_poly_coeff_eq_lem_106 : (N' f).map (V.value_2 o) * (V.C o).primeSpectrumMatrixCoeffDef (V.f o) f.1 ((h o).tensorLiouvilleDef_6 f.1) = 1 := by
      rw [← hB o f, ← Matrix.map_mul, hN' f, Matrix.map_one _ (map_zero _) (map_one _)]
    have h_ne_zero_hyp_1820 := Matrix.left_inv_eq_left_inv hN mvpoly_poly_coeff_eq_lem_106
    change V.value_2 o (M f j) = _
    rw [h_ne_zero_hyp_1820]
    simp only [M, map_mul, map_pow, h_le_hyp_3910, hqv, mvpoly_poly_supp_mem_lem_114, Matrix.map_apply]

end Arithmetic2.CurveReduction
