import Proofs.WittSubspace.AbelianHeightsNs338MatrixLinearNs108

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Polynomial

namespace MatrixLinearNs548

def matrixLinearDef_1324 (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext <;> simp [PowerSeries.coeff_one_mul, MulOpposite.smul_eq_mul_unop]
    ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem coeff_eq_lem_416 {L : Type} [CommRing L] (f : PowerSeries L) :
    matrixLinearDef_1324 L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
      DualNumber.eps * TrivSqZeroExt.inl (PowerSeries.coeff 1 f) := by
  ext <;> simp [matrixLinearDef_1324]

theorem sum_prod_mem_lem_102 {S ι : Type} [CommRing S] [DecidableEq ι] (e : S) (he : e * e = 0)
    (a b : ι → S)
    (s : Finset ι) :
    ∏ i ∈ s, (X - C (a i + e * b i)) =
      ∏ i ∈ s, (X - C (a i)) - C e * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h_prod_mem_hyp_4 : ∀ i ∈ s, C (b i) * ∏ j ∈ (insert k s).erase i, (X - C (a j)) =
        (X - C (a k)) * (C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hik.symm,
          Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    have hC : C e * C e = (0 : S[X]) := by rw [← C_mul, he, C_0]
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, ih,
      Finset.erase_insert hk, Finset.sum_congr rfl h_prod_mem_hyp_4, ← Finset.mul_sum, C_add, C_mul]
    linear_combination (C (b k) * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) * hC

theorem coeff_sum_prod_mem_lem_4 {L : Type} [Field L] [CharZero L] {d : ℕ} (u : Fin d → ℚ)
    (γ : Fin d → PowerSeries ℚ)
    (hγ : ∀ l, PowerSeries.coeff 1 (γ l) = u l) (η : Fin d → PowerSeries L) (x z : Fin d → L)
    (hx : ∀ i, PowerSeries.coeff 0 (η i) = x i) (hz : ∀ i, PowerSeries.coeff 1 (η i) = z i)
    (h : sumDef_18 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)))
    (l : Fin d) :
    (u l : L) = -(∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff l := by
  have h2 := congrArg (fun P => ((P.map (matrixLinearDef_1324 L)).coeff l).snd) h
  have hR : (∏ i, (X - C (η i))).map (matrixLinearDef_1324 L) =
      (∏ i, (X - C (x i))).map (TrivSqZeroExt.inlHom L L) - C DualNumber.eps *
        (∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).map
            (TrivSqZeroExt.inlHom L L) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, coeff_eq_lem_416, hx, hz]
    rw [sum_prod_mem_lem_102 _ DualNumber.eps_mul_eps]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]
  have hL : (((sumDef_18 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l))).map
      (matrixLinearDef_1324 L)).coeff l).snd = u l := by
    simp only [sumDef_18, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff,
      coeff_C_mul_X_pow, Fin.val_inj]
    simp [l.isLt.ne, matrixLinearDef_1324, hγ]
  simp only [hR, hL] at h2
  rw [h2]
  simp [coeff_sub, coeff_C_mul, coeff_map, TrivSqZeroExt.fst_sum]

theorem lin_indep_eq_of_finrank_lem_2 (hA : FinrankCoeffProdStruct) {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L]
    [IsAlgClosed L] {d s : ℕ} (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ)
    (hd : Module.finrank ℚ F = d) (core_arithmetic_eq_lem_15176 : LinearIndependent ℚ v.row)
    (h_step_hyp_44144 : ∀ b, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d x₀) (v b) γ) :
    LinearIndependent ℚ (fun b => MatrixLinearNs108 x₀ (v b)) := by
  have coreArithmeticDef_2274 : ∀ b l, (v b l : L) = -(∑ i, C (σ i (MatrixLinearNs108 x₀ (v b))) *
      ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
    intro b l
    obtain ⟨γ, hγ⟩ := h_step_hyp_44144 b
    obtain ⟨η, hη, val_fld_128⟩ := hA F L d x₀ σ (v b) γ hd hγ
    exact coeff_sum_prod_mem_lem_4 (v b) γ (fun l => (hγ.1 l).2) η _ _ (fun i => (val_fld_128 i).1)
        (fun i => (val_fld_128 i).2) hη l
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hσ : ∀ i, ∑ b, (g b : L) * σ i (MatrixLinearNs108 x₀ (v b)) = 0 := by
    intro i
    have := congrArg (σ i) hg
    simpa [map_sum, map_smul, Rat.smul_def] using this
  have artin_galois_le_lem_3434 : ∑ b, g b • v.row b = 0 := by
    funext l
    have hl : ((∑ b, g b * v b l : ℚ) : L) = 0 := by
      push_cast
      simp_rw [coreArithmeticDef_2274]
      calc ∑ b, (g b : L) * -(∑ i, C (σ i (MatrixLinearNs108 x₀ (v b))) *
            ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l
          = -∑ i, (∑ b, (g b : L) * σ i (MatrixLinearNs108 x₀ (v b))) *
              (∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
            simp only [Polynomial.finsetSum_coeff, coeff_C_mul, Finset.mul_sum, Finset.sum_mul,
              mul_neg, Finset.sum_neg_distrib, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hσ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast hl
  exact Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176 g artin_galois_le_lem_3434

theorem lin_indep_eq_of_finrank_lem_4 (hA : FinrankCoeffProdStruct) {F : Type} [Field F] [NumberField F]
    (K : Type) [Field K]
    [CharZero K] [IsAlgClosed K] {d s : ℕ} (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ)
    (hd : Module.finrank ℚ F = d) (core_arithmetic_eq_lem_15176 : LinearIndependent ℚ v.row)
    (h_step_hyp_44144 : ∀ b, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (WittSubspaceNs940.coeffDef_90 d x₀) (v b) γ) :
    LinearIndependent ℚ (fun b => MatrixLinearNs108 x₀ (v b)) :=
  lin_indep_eq_of_finrank_lem_2 hA x₀ (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F K).trans hd)).symm v
      hd core_arithmetic_eq_lem_15176 h_step_hyp_44144

theorem lin_indep_matrix_eq_of_finrank_lem {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (hd : Module.finrank ℚ F = d) {T : Type} [Fintype T]
    (B : Module.Basis T ℚ F) : LinearIndependent L (Matrix.of fun k i => σ i (B k)).row := by
  set N : Matrix T (Fin d) L := Matrix.of fun k i => σ i (B k)
  have hD : LinearIndependent L (fun i => ((σ i : F →ₐ[ℚ] L) : F → L)) :=
    (linearIndependent_monoidHom F L).comp (fun i => ((σ i).toRingHom.toMonoidHom : F →* L))
      (fun i j hij => σ.injective (AlgHom.ext fun x => DFunLike.congr_fun hij x))
  have hcols : LinearIndependent L N.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hD c ?_
    have matrixLinearDef_1242 : (∑ i, c i • (σ i).toLinearMap : F →ₗ[ℚ] L) = 0 := B.ext fun k => by
      simpa [N, Matrix.col] using congrFun hc k
    funext x
    simpa using LinearMap.congr_fun matrixLinearDef_1242 x
  have hrank : N.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, (Module.finrank_eq_card_basis B).symm.trans hd]
  show d = Module.finrank L (Submodule.span L (Set.range N.row))
  rw [← Matrix.rank_eq_finrank_span_row, hrank]

theorem lin_indep_prop_of_submodule_lem_4 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (hd : Module.finrank ℚ F = d) (y : Fin s → F)
    (hy : LinearIndependent ℚ y) :
    LinearIndependent L (Matrix.of fun b i => σ i (y b)).row := by
  have hs := hy.linearIndepOn_id
  let B := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have h := lin_indep_matrix_eq_of_finrank_lem σ hd B
  have hsub : ∀ b, y b ∈ hs.extend (Set.subset_univ _) :=
      fun b => Module.Basis.subset_extend hs ⟨b, rfl⟩
  have := h.comp (fun b => ⟨y b, hsub b⟩) (fun b b' h_ne_zero_hyp_1932 => hy.injective (congrArg Subtype.val h_ne_zero_hyp_1932))
  convert this using 1
  funext b i
  simp only [B, Module.Basis.coe_extend]
  rfl

theorem matrix_det_ne_zero_lem_44 {L : Type} [Field L] {s : ℕ} {n : Type} [Fintype n]
    (M : Matrix (Fin s) n L)
    (hM : LinearIndependent L M.row) : ∃ A : Fin s → n,
        (Matrix.of fun b a => M b (A a)).det ≠ 0 := by
  have hrank : Module.finrank L (Submodule.span L (Set.range M.col)) = s := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card hM, Fintype.card_fin]
  have htop : Submodule.span L (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' L M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    have := finrank_span_eq_card hli
    rw [h_mem_hyp_2074, htop, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent L (Matrix.of fun b j => M b ((a ∘ e.symm) j)).col :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end MatrixLinearNs548

open MatrixLinearNs548 in
theorem matrix_linear_eq_lem_13198 : MatrixLinearNs548 := by
  intro hA F L _ _ _ _ d s x₀ σ v hd core_arithmetic_eq_lem_15176 h_step_hyp_44144
  have hy := lin_indep_eq_of_finrank_lem_4 hA (AlgebraicClosure L) x₀ v hd core_arithmetic_eq_lem_15176 h_step_hyp_44144
  exact matrix_det_ne_zero_lem_44 _ (lin_indep_prop_of_submodule_lem_4 σ hd _ hy)
end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
