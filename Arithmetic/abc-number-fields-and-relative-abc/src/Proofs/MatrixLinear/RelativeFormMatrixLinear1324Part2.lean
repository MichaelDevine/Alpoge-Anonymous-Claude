import Proofs.WittSubspace.RelativeFormDefsOrderPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial Arithmetic2.One Arithmetic2.AllDegreesForm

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
        Finset.erase_insert hk,
      Finset.sum_congr rfl h_prod_mem_hyp_4, ← Finset.mul_sum, C_add, C_mul]
    linear_combination (C (b k) * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) * hC

theorem coeff_sum_prod_mem_lem_4 {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} (u : Fin d → k)
    (γ : Fin d → PowerSeries k) (hγ : ∀ l, PowerSeries.coeff 1 (γ l) = u l)
    (η : Fin d → PowerSeries L)
    (x z : Fin d → L) (hx : ∀ i, PowerSeries.coeff 0 (η i) = x i)
    (hz : ∀ i, PowerSeries.coeff 1 (η i) = z i)
    (h : sumDef_18 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)))
    (l : Fin d) :
    algebraMap k L (u l) = -(∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff l := by
  have h2 := congrArg (fun P => ((P.map (matrixLinearDef_1324 L)).coeff l).snd) h
  have hR : (∏ i, (X - C (η i))).map (matrixLinearDef_1324 L) =
      (∏ i, (X - C (x i))).map (TrivSqZeroExt.inlHom L L) - C DualNumber.eps *
        (∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).map
            (TrivSqZeroExt.inlHom L L) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, coeff_eq_lem_416, hx, hz]
    rw [sum_prod_mem_lem_102 _ DualNumber.eps_mul_eps]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]
  have hL : (((sumDef_18 (fun l => PowerSeries.map (algebraMap k L) (γ l))).map
      (matrixLinearDef_1324 L)).coeff l).snd =
      algebraMap k L (u l) := by
    simp only [sumDef_18, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
        Polynomial.map_mul,
      map_C, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp [l.isLt.ne, matrixLinearDef_1324, hγ, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
  simp only [hR, hL] at h2
  rw [h2]
  simp [coeff_sub, coeff_C_mul, coeff_map, TrivSqZeroExt.fst_sum]

theorem lin_indep_eq_of_finrank_lem_2 (hA : FinrankCoeffProdStruct) {k F L : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L] {d s : ℕ} (x₀ : F)
    (σ : Fin d ≃ (F →ₐ[k] L)) (v : Matrix (Fin s) (Fin d) k) (hd : Module.finrank k F = d)
    (core_arithmetic_eq_lem_15176 : LinearIndependent k v.row) (h_step_hyp_44144 : ∀ b, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (v b) γ) :
    LinearIndependent k (fun b => MatrixLinearNs108 x₀ (v b)) := by
  have coreArithmeticDef_2274 : ∀ b l, algebraMap k L (v b l) = -(∑ i, C (σ i (MatrixLinearNs108 x₀ (v b))) *
      ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
    intro b l
    obtain ⟨γ, hγ⟩ := h_step_hyp_44144 b
    obtain ⟨η, hη, val_fld_128⟩ := hA k F L d x₀ σ (v b) γ hd hγ
    exact coeff_sum_prod_mem_lem_4 (v b) γ (fun l => (hγ.1 l).2) η _ _ (fun i => (val_fld_128 i).1)
        (fun i => (val_fld_128 i).2) hη l
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hσ : ∀ i, ∑ b, algebraMap k L (g b) * σ i (MatrixLinearNs108 x₀ (v b)) = 0 := by
    intro i
    have := congrArg (σ i) hg
    simpa [map_sum, map_smul, Algebra.smul_def] using this
  have artin_galois_le_lem_3434 : ∑ b, g b • v.row b = 0 := by
    funext l
    have hl : algebraMap k L (∑ b, g b * v b l) = 0 := by
      simp_rw [map_sum, map_mul, coreArithmeticDef_2274]
      calc ∑ b, algebraMap k L (g b) * -(∑ i, C (σ i (MatrixLinearNs108 x₀ (v b))) *
            ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l
          = -∑ i, (∑ b, algebraMap k L (g b) * σ i (MatrixLinearNs108 x₀ (v b))) *
              (∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
            simp only [Polynomial.finsetSum_coeff, coeff_C_mul, Finset.mul_sum, Finset.sum_mul,
                mul_neg,
              Finset.sum_neg_distrib, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hσ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective).mp hl
  exact Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176 g artin_galois_le_lem_3434

theorem lin_indep_matrix_eq_of_finrank_lem {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) {T : Type} [Fintype T]
    (B : Module.Basis T k F) : LinearIndependent L (Matrix.of fun t i => σ i (B t)).row := by
  set N : Matrix T (Fin d) L := Matrix.of fun t i => σ i (B t)
  have hD : LinearIndependent L (fun i => ((σ i : F →ₐ[k] L) : F → L)) :=
    (linearIndependent_monoidHom F L).comp (fun i => ((σ i).toRingHom.toMonoidHom : F →* L))
      (fun i j hij => σ.injective (AlgHom.ext fun x => DFunLike.congr_fun hij x))
  have hcols : LinearIndependent L N.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hD c ?_
    have matrixLinearDef_1242 : (∑ i, c i • (σ i).toLinearMap : F →ₗ[k] L) = 0 := B.ext fun t => by
      simpa [N, Matrix.col] using congrFun hc t
    funext x
    simpa using LinearMap.congr_fun matrixLinearDef_1242 x
  have hrank : N.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, (Module.finrank_eq_card_basis B).symm.trans hd]
  show d = Module.finrank L (Submodule.span L (Set.range N.row))
  rw [← Matrix.rank_eq_finrank_span_row, hrank]

theorem lin_indep_prop_of_submodule_lem_4 {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] [Field L]
    [Algebra k L] {d s : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) (y : Fin s → F)
    (hy : LinearIndependent k y) : LinearIndependent L (Matrix.of fun b i => σ i (y b)).row := by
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
        finrank_span_eq_card hM,
      Fintype.card_fin]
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

theorem sum_eq_lem_2404 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {d : ℕ} (x₀ : F) {ι : Type}
    [Fintype ι] (c : ι → k) (w : ι → Fin d → k) :
    MatrixLinearNs108 x₀ (∑ b, c b • w b) = ∑ b, algebraMap k F (c b) * MatrixLinearNs108 x₀ (w b) := by
  have key : ∀ μ : ℕ, aeval x₀ (hasseDeriv μ (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ))) =
      ∑ b, algebraMap k F (c b) * aeval x₀
          (hasseDeriv μ (∑ i : Fin d, C (w b i) * X ^ (i : ℕ))) := by
    intro μ
    have hsum : (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ)) =
        ∑ b, c b • ∑ i : Fin d, C (w b i) * X ^ (i : ℕ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, C_mul, Finset.smul_sum,
          smul_eq_C_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.map_smul, map_smul, Algebra.smul_def]
  simp only [MatrixLinearNs108, key]
  simp [Finset.sum_div, neg_div, mul_div_assoc, Finset.sum_neg_distrib]

theorem matrix_eq_lem_1410 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L] [Algebra k L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (C : Matrix (Fin s) (Fin s) k)
    (v : Matrix (Fin s) (Fin d) k) :
    (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ ((C * v) b))) =
      C.map (algebraMap k L) * Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ (v b)) := by
  ext b a
  have artin_galois_le_lem_3434 : (C * v) b = ∑ b', C b b' • v b' := by
    funext l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [artin_galois_le_lem_3434, sum_eq_lem_2404 x₀ (fun b' => C b b') (fun b' => v b'), map_sum]
  exact Finset.sum_congr rfl fun b' _ => by rw [map_mul, AlgHom.commutes]

end MatrixLinearNs548

open MatrixLinearNs548 in
theorem matrix_linear_eq_lem_13198 : MatrixLinearNs548 := by
  intro hA k F _ _ _ _ _ d s x₀ v hd core_arithmetic_eq_lem_15176 h_step_hyp_44144
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  let σ : Fin d ≃ (F →ₐ[k] AlgebraicClosure F) :=
    (Fintype.equivFinOfCardEq ((AlgHom.card k F (AlgebraicClosure F)).trans hd)).symm
  have hy := lin_indep_eq_of_finrank_lem_2 hA x₀ σ v hd core_arithmetic_eq_lem_15176 h_step_hyp_44144
  obtain ⟨A, h_ne_zero_hyp_1368⟩ := matrix_det_ne_zero_lem_44 _ (lin_indep_prop_of_submodule_lem_4 σ hd _ hy)
  let E := IntermediateField.normalClosure k F (AlgebraicClosure F)
  have : NumberField E := NumberField.of_module_finite k E
  let ψ : Fin s → F →ₐ[k] E := fun a =>
    (σ (A a)).codRestrict E.toSubalgebra fun x => AlgHom.fieldRange_le_normalClosure _ ⟨x, rfl⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, ψ, ?_, fun C => ?_⟩
  · intro h0
    apply h_ne_zero_hyp_1368
    have := congrArg (algebraMap E (AlgebraicClosure F)) h0
    rw [RingHom.map_det, map_zero] at this
    convert this using 2
    ext b a
    rfl
  · rw [matrix_eq_lem_1410, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField IsDedekindDomain Module

namespace WittSubspaceNs834

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def primeSpectrumIdealPrimeSpectrumDef_12 (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

variable (K) in
def artin_galois_eq_lem_5252 (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (primeSpectrumIdealPrimeSpectrumDef_12 K w)

variable (K) in
def wittSubspaceDef_518 (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

instance h_step_hyp_19932 (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (primeSpectrumIdealPrimeSpectrumDef_12 K w).asIdeal := ⟨rfl⟩

theorem fin_place_ideal_lt_lem_2 (w : FinitePlace L) : 0 < wittSubspaceDef_518 K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem witt_subspace_eq_of_fin_place_lem_20 (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = artin_galois_eq_lem_5252 K w x ^ wittSubspaceDef_518 K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      (primeSpectrumIdealPrimeSpectrumDef_12 K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem ideal_iff_of_fin_place_lem_14 (w : FinitePlace L) (v : FinitePlace K) :
    artin_galois_eq_lem_5252 K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [artin_galois_eq_lem_5252, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold artin_galois_eq_lem_5252
    congr 1
    ext1
    exact h

theorem fin_place_ideal_abs_eq_lem (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | artin_galois_eq_lem_5252 K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((ideal_iff_of_fin_place_lem_14 w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change artin_galois_eq_lem_5252 K _ = v
      rw [ideal_iff_of_fin_place_lem_14, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]

theorem fin_place_abs_sum_mem_lem (v : FinitePlace K) :
    {w : FinitePlace L | artin_galois_eq_lem_5252 K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset
      (fin_place_ideal_abs_eq_lem v).mapsTo.image_subset)
    (fin_place_ideal_abs_eq_lem v).injOn

theorem sum_mem_of_fin_place_lem_4 (v : FinitePlace K) :
    ∑ w ∈ (fin_place_abs_sum_mem_lem (L := L) v).toFinset, wittSubspaceDef_518 K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := wittSubspaceDef_518 K)
        (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (fin_place_ideal_abs_eq_lem v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]

omit [NumberField K] [NumberField L] in
theorem witt_subspace_iff_of_inf_place_lem_4 (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v

theorem inf_place_finrank_ncard_mem_lem {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c =
    s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

theorem inf_place_finrank_sum_eq_lem_2 (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) =
        finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact witt_subspace_iff_of_inf_place_lem_4 w v
  have h_sum_eq_zero_hyp : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl h_sum_eq_zero_hyp, finsum_mem_congr rfl hunr,
    inf_place_finrank_ncard_mem_lem, inf_place_finrank_ncard_mem_lem]
  rcases v.isReal_or_isComplex with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [core_arithmetic_eq_lem_15176.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 core_arithmetic_eq_lem_15176
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, core_arithmetic_eq_lem_15176.mult_eq_two, hk]
    simp

theorem inf_place_prop_of_finrank_lem (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), inf_place_finrank_sum_eq_lem_2]
  ring

end WittSubspaceNs834

open WittSubspaceNs834 in
theorem witt_subspace_eq_lem_36 : WittSubspaceNs834 := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have h_finrank_hyp_4 : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨artin_galois_eq_lem_5252 K, wittSubspaceDef_518 K, fun W => ⟨fin_place_ideal_lt_lem_2 W, witt_subspace_eq_of_fin_place_lem_20 W⟩, fun w => ?_⟩,
      fun f => ?_⟩
  · classical
    refine ⟨(fin_place_abs_sum_mem_lem (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sum_mem_of_fin_place_lem_4, h_finrank_hyp_4]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L,
        (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [inf_place_prop_of_finrank_lem, ← mul_assoc, ← Nat.cast_mul, h_finrank_hyp_4]

end Arithmetic2.RelativeForm

end
