import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.ArtinGaloisNs476ComplexAnalyticEq
import Proofs.MatrixLinear.MatrixLinearNs1384MatrixLinearIff
import Proofs.CoreArithmetic.ArtinGaloisNs238ComputableAbsExists
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs238
open IntermediateField GT MatrixLinearNs2160.MatrixLinearNs718.J Set Module UniformBounds UniformBounds.ArtinGaloisNs476
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n l : ℕ}
theorem artin_galois_exists_lem_804 (h : ConvexMeasureSitesNs k K l) (e : Algebra.trdeg k K = n) : ∃ (z : Fin n → K) (D : Fin n → Derivation k K K), ArtinGaloisNs1316 z D ∧ ∃ u ≠ 0, ArtinGaloisNs636 D l (fun O => (ht z O)⁻¹) u := by
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := h
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  obtain ⟨ε⟩ : Nonempty (Fin n ≃ σ) := ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  refine ⟨z ∘ ε, D ∘ ε, MatrixLinearNs1384.matrix_linear_eq_lem_3746 f ε, u, u0, fun O o => ?_⟩
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := (hu O o).mono (inv_anti₀ (val_le_lem_114 (z ∘ ε) O) (artin_galois_le_lem_3564 (range_comp_subset_range ε z)))
  exact ⟨w ∘ ε, fun i => abelianHeightsDef_260 _, by rwa [MatrixLinearNs1384.matrix_det_iff_lem_6]⟩
theorem artin_galois_eq_lem_2576 {ι : Type} [Fintype ι] {D : Fin n → Derivation k K K} {x : ι → K} {c : K} (a : c ∈ CombinatoricsGraphNs470 D l) (b : ∀ i, c * x i ∈ CombinatoricsGraphNs470 D l) : ArtinGaloisNs636 D l (fun O => (ht x O)⁻¹) c := fun O o => by
  obtain ⟨β, m, h_ne_zero_hyp_1158, e⟩ := val_exists_lem_122 x O
  have h : c * β ∈ CombinatoricsGraphNs470 D l := by
    rcases m with rfl | ⟨i, rfl⟩
    · rwa [mul_one]
    · exact b i
  have := (submodule_iff_lem_30.1 h O o).smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [mul_one, map_inv₀, e])
  rwa [mul_comm c, inv_mul_cancel_left₀ h_ne_zero_hyp_1158] at this
theorem artin_galois_exists_lem_806 (artin_galois_prop_of_mvpoly_poly_lem_186 : UniformBounds.IsPolynomialRingsNeZeroPred12) [CharZero k] [Algebra ArtinGaloisStruct462 k] (q : ArtinGaloisNs ArtinGaloisStruct462 k) (convexMeasureDef_642 : 0 < l) (h : ConvexMeasureSitesNs k K l) (e : Algebra.trdeg k K = n) : ∃ (x : Fin (n + 1) → K) (D : Fin n → Derivation k K K) (c : K) (L : ℕ),
    ArtinGaloisNs1316 (x ∘ Fin.succ) D ∧ adjoin k (range x) = ⊤ ∧ c ≠ 0 ∧ c ∈ CombinatoricsGraphNs470 D L ∧ (∀ i, c * x i ∈ CombinatoricsGraphNs470 D L) ∧ l ≤ L ∧ L ≤ (n + 3) * l := by
  obtain ⟨z, D, f, u, u0, hu⟩ := artin_galois_exists_lem_804 h e
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := deriv_val_exists_of_mvpoly_poly_lem _ (artin_galois_prop_of_mvpoly_poly_lem_186 k K f.fg _ z D f q l u u0 hu)
  rw [Fintype.card_fin] at hr hs
  have a : u ∈ CombinatoricsGraphNs470 D l := submodule_iff_lem_30.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ _))
  have b : ∀ i, z i * u ∈ CombinatoricsGraphNs470 D l := fun i => submodule_iff_lem_30.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (val_le_lem_190 _ _ i) (val_le_lem_114 _ _).le)
  refine ⟨Fin.cons (r / s) z, D, u * s, _, f, ?_, mul_ne_zero u0 s0, matrix_linear_le_lem_166 a hs, fun i => ?_, Nat.le_add_right _ _, by nlinarith⟩
  · rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact matrix_linear_le_lem_166 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact matrix_linear_le_lem_166 (b _) hs
theorem artin_galois_eq_lem_10596 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (artin_galois_prop_of_mvpoly_poly_lem_186 : UniformBounds.IsPolynomialRingsNeZeroPred12) : UniformPoints2.IsPolynomialRingsEqPred56 := by
  rintro ⟨C, mvpoly_poly_coeff_le_lem_92, hC⟩ ⟨B, artinGaloisDef_92, hB⟩
  obtain ⟨F, cF, hF⟩ := IsAbelianHeightsLePred24 mvpoly_poly_coeff_le_lem_92 artinGaloisDef_92
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, deriv_norm_integral_le_lem, core_arithmetic_eq_lem_17954, core_arithmetic_eq_lem_10620, val_iff_lem_160⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ ConvexMeasureSitesNs k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (matrixLinearDef_1116 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (matrix_linear_eq_lem_10882 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (matrix_linear_eq_lem_10882 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨convexMeasureDef_642, lv⟩, mvpolyPolySumDef_62⟩ : ∃ l, (0 < l ∧ ConvexMeasureSitesNs k K l) ∧ ∀ l', 0 < l' ∧ ConvexMeasureSitesNs k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := artin_galois_exists_lem_804 lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : IsDerivExistsPred14 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine matrix_linear_eq_lem_8472 matrix_linear_eq_lem_10882 lv (val_iff_lem_160 l convexMeasureDef_642 ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := artin_galois_exists_lem_806 artin_galois_prop_of_mvpoly_poly_lem_186 q convexMeasureDef_642 lv e
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, m1, log_sum_prod_exists_lem⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at core_arithmetic_eq_lem_17954 core_arithmetic_eq_lem_10620 m1 t0
  by_cases v : ∀ b > 0, finrank k (CombinatoricsGraphNs470 D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n deriv_norm_integral_le_lem x D L c n0 f top ?_ ⟨convexMeasureDef_642.trans_le lL, c0, artin_galois_eq_lem_2576 hc hx, fun b matrix_linear_eq_lem_4104 => ?_⟩ False.elim))
    · rcases card_le_of_mvpoly_poly_lem_20 x _ _ (matrix_linear_eq_lem_10882 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (matrix_linear_le_lem_2440 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (matrix_linear_mem_of_mvpoly_poly_lem_134 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans core_arithmetic_eq_lem_10620, p⟩
    · rw [Fintype.card_fin]
      exact (v b matrix_linear_eq_lem_4104).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b core_arithmetic_eq_lem_17954) n)
  · push Not at v
    obtain ⟨b, matrix_linear_eq_lem_4104, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ core_arithmetic_ne_zero_lem_264 _ _ (Nat.mul_pos t0 matrix_linear_eq_lem_4104) (m1 b) v
    exact .inl (log_sum_prod_exists_lem ((mvpolyPolySumDef_62 l' ⟨p0, p2⟩).trans p1))
end UniformPoints2.ArtinGaloisNs238
