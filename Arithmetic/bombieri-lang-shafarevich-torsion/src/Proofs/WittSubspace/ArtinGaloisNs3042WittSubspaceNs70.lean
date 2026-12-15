import Proofs.WittSubspace.ArtinGaloisNs3042FinPlaceAbs
import Proofs.ArtinGalois.ArtinGaloisNs3042Le294
import Proofs.MatrixLinear.MatrixLinearNs1614ZmodPrime26
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open NumberField Height Module PolynomialRingsNs ENNReal
noncomputable section

structure WittSubspaceNs70 where
  F : IntermediateField ℚ ArtinGaloisStruct462
  fin : FiniteDimensional ℚ F
instance (K : WittSubspaceNs70) : NumberField K.F := { to_finiteDimensional := K.fin }
def WittSubspaceNs70.gen {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) : WittSubspaceNs70 := ⟨IntermediateField.adjoin ℚ (Set.range x),
  IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral⟩
theorem WittSubspaceNs70.witt_subspace_mem_lem_370 {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) (i : ι) : x i ∈ (WittSubspaceNs70.gen x).F :=
  IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
def WittSubspaceNs70.abs_eq_lem_14 (K K' : WittSubspaceNs70) : WittSubspaceNs70 := ⟨K.F ⊔ K'.F, by have := K.fin; have := K'.fin; infer_instance⟩

def affineHeight {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) : ℝ :=
  logHeight (fun i => (⟨x i, WittSubspaceNs70.witt_subspace_mem_lem_370 x i⟩ : (WittSubspaceNs70.gen x).F)) / finrank ℚ (WittSubspaceNs70.gen x).F

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
theorem norm_prop_of_inf_place_prod_lem {α K : Type*} [Field K] [NumberField K] (a : α → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (a i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (a i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (a i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      ⨆ i, ‖φ (a i)‖ = ⨆ i, w (a i) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem finrank_prod_eq_lem_8 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : (K →+* ℂ) → ℝ) :
    ∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L)) = (∏ φ : K →+* ℂ, f φ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => DFunLike.congr_fun ψ.2 r }
      invFun := fun g => ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun ψ => rfl
      right_inv := fun g => rfl }

theorem finrank_eq_lem_292 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight a ^ finrank K L := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose b hb using hc
  have hc0 : ((c : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.2
  set d : K := ((c : 𝓞 K) : K)
  have h_step_hyp_50392 : (fun i => ((b i : 𝓞 K) : K)) = d • a := by
    funext i
    simpa [Algebra.smul_def] using hb i
  have hbL : (fun i => algebraMap K L (b i)) =
      algebraMap K L d • fun i => algebraMap K L (a i) := by
    funext i
    have hi := congr_fun h_step_hyp_50392 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hK0 : (fun i => ((b i : 𝓞 K) : K)) ≠ 0 := by
    rw [h_step_hyp_50392]
    exact smul_ne_zero hc0 ha
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => hK0 (by simp [h]; rfl)
  let b' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (b i)
  have h_le_hyp_4022 : (fun i => ((b' i : 𝓞 L) : L)) ≠ 0 := by
    intro h
    refine hK0 (funext fun i => (algebraMap K L).injective ?_)
    have hi : ((b' i : 𝓞 L) : L) = 0 := congr_fun h i
    rw [Pi.zero_apply, map_zero]
    exact hi
  have h_ne_zero_hyp_1856 : b' ≠ 0 := fun h => h_le_hyp_4022 (by simp [h]; rfl)
  have h_mem_hyp_2074 : Ideal.span (Set.range b') =
      (Ideal.span (Set.range b)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have eK := absNorm_mul_finprod_finitePlace_eq_one polynomial_rings_eq_lem_496
  have eL := absNorm_mul_finprod_finitePlace_eq_one h_ne_zero_hyp_1856
  rw [h_mem_hyp_2074, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at eL
  rw [← mulHeight_smul_eq_mulHeight a hc0, ← h_step_hyp_50392,
    ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0), ← hbL]
  change mulHeight (fun i => ((b' i : 𝓞 L) : L)) = _
  rw [NumberField.mulHeight_eq h_le_hyp_4022, NumberField.mulHeight_eq hK0,
    eq_inv_of_mul_eq_one_right eK, eq_inv_of_mul_eq_one_right eL,
    norm_prop_of_inf_place_prod_lem, norm_prop_of_inf_place_prod_lem]
  have h_mem_hyp_368 := finrank_prod_eq_lem_8 (L := L) (fun φ : K →+* ℂ => ⨆ i, ‖φ (b i)‖)
  change ∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖ = _ at h_mem_hyp_368
  change (∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖) * _ = _
  rw [h_mem_hyp_368]
  push_cast
  rw [mul_pow, inv_pow]

theorem log_height_finrank_eq_lem_46 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    logHeight (fun i => algebraMap K L (a i)) = finrank K L * logHeight a := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, finrank_eq_lem_292,
    Real.log_pow]

theorem matrix_linear_exists_lem_724 (K : WittSubspaceNs70) (x : ι → K.F) :
    affineHeight (fun i => (x i : ArtinGaloisStruct462)) = logHeight x / finrank ℚ K.F := by
  set K₀ := WittSubspaceNs70.gen (fun i => (x i : ArtinGaloisStruct462))
  have hle : K₀.F ≤ K.F :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2)
  let _ : Algebra K₀.F K.F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₀.F K.F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hx : (fun i => algebraMap K₀.F K.F ⟨x i, WittSubspaceNs70.witt_subspace_mem_lem_370 _ i⟩) = x :=
    funext fun i => Subtype.ext rfl
  have h1 := log_height_finrank_eq_lem_46 (K := K₀.F) (L := K.F)
    (fun i => (⟨x i, WittSubspaceNs70.witt_subspace_mem_lem_370 _ i⟩ : K₀.F))
  rw [hx] at h1
  have hpos : (0 : ℝ) < finrank K₀.F K.F := Nat.cast_pos.mpr Module.finrank_pos
  have h_lt_hyp_1972 : (0 : ℝ) < finrank ℚ K₀.F := Nat.cast_pos.mpr Module.finrank_pos
  have : Module.Free K₀.F K.F := Module.Free.of_divisionRing _ _
  change logHeight (fun i => (⟨x i, WittSubspaceNs70.witt_subspace_mem_lem_370 _ i⟩ : K₀.F)) / (finrank ℚ K₀.F : ℝ) = _
  rw [h1, ← Module.finrank_mul_finrank ℚ K₀.F K.F]
  push_cast
  field_simp
theorem witt_subspace_le_lem_930 (x : ι → ArtinGaloisStruct462) : 0 ≤ affineHeight x :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem witt_subspace_eq_lem_554 (x : ι → ArtinGaloisStruct462) {c : ArtinGaloisStruct462} (hc : c ≠ 0) : affineHeight (c • x) = affineHeight x := by
  let y : Option ι → ArtinGaloisStruct462 := fun o => o.elim c x
  let K := WittSubspaceNs70.gen y
  let x' : ι → K.F := fun i => ⟨x i, WittSubspaceNs70.witt_subspace_mem_lem_370 y (some i)⟩
  let c' : K.F := ⟨c, WittSubspaceNs70.witt_subspace_mem_lem_370 y none⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h1 := matrix_linear_exists_lem_724 K (c' • x')
  have h2 := matrix_linear_exists_lem_724 K x'
  rw [Height.logHeight_smul_eq_logHeight x' hc'] at h1
  exact h1.trans h2.symm
theorem witt_subspace_eq_lem_3438 (x : ι → ArtinGaloisStruct462) (n : ℕ) : affineHeight (fun i => x i ^ n) = n * affineHeight x := by
  let y : ι → (WittSubspaceNs70.gen x).F := fun i => ⟨x i, WittSubspaceNs70.witt_subspace_mem_lem_370 x i⟩
  have h := matrix_linear_exists_lem_724 (WittSubspaceNs70.gen x) (y ^ n)
  simp only [Pi.pow_apply, IntermediateField.coe_pow, logHeight_pow] at h
  rw [h, mul_div_assoc]
  rfl
theorem log_height_abs_eq_zero_lem_2 (c : ArtinGaloisStruct462) : affineHeight (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [affineHeight, logHeight_eq_zero_of_subsingleton, zero_div]
  · set y : (WittSubspaceNs70.gen fun _ : ι => c).F := ⟨c, WittSubspaceNs70.witt_subspace_mem_lem_370 _ i₀⟩
    have hy : (fun i => (⟨c, WittSubspaceNs70.witt_subspace_mem_lem_370 (fun _ : ι => c) i⟩ : (WittSubspaceNs70.gen fun _ : ι => c).F)) = y • 1 :=
      funext fun i => Subtype.ext (by simp [y])
    rw [affineHeight, hy]
    rcases eq_or_ne y 0 with hc | hc
    · rw [hc, zero_smul, logHeight_zero, zero_div]
    · rw [logHeight_smul_eq_logHeight _ hc, logHeight_one, zero_div]
theorem witt_subspace_eq_lem_3026 {x : ι → ArtinGaloisStruct462} {y : ι' → ArtinGaloisStruct462} (hx : x ≠ 0) (hy : y ≠ 0) :
    affineHeight (fun p : ι × ι' => x p.1 * y p.2) = affineHeight x + affineHeight y := by
  set K : WittSubspaceNs70 := (WittSubspaceNs70.gen x).abs_eq_lem_14 (WittSubspaceNs70.gen y)
  have IsMatrixLinearLePred76 : ∀ i, x i ∈ K.F := fun i => (le_sup_left : (WittSubspaceNs70.gen x).F ≤ _) (WittSubspaceNs70.witt_subspace_mem_lem_370 x i)
  have my : ∀ j, y j ∈ K.F := fun j => (le_sup_right : (WittSubspaceNs70.gen y).F ≤ _) (WittSubspaceNs70.witt_subspace_mem_lem_370 y j)
  set x' : ι → K.F := fun i => ⟨x i, IsMatrixLinearLePred76 i⟩
  set y' : ι' → K.F := fun j => ⟨y j, my j⟩
  have hx' : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  have hy' : y' ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨j, fun h => hj (congrArg Subtype.val h)⟩
  have e1 : affineHeight x = logHeight x' / finrank ℚ K.F := matrix_linear_exists_lem_724 K x'
  have e2 : affineHeight y = logHeight y' / finrank ℚ K.F := matrix_linear_exists_lem_724 K y'
  have matrix_linear_eq_lem_9940 : affineHeight (fun p : ι × ι' => x p.1 * y p.2) =
      logHeight (fun p : ι × ι' => x' p.1 * y' p.2) / finrank ℚ K.F :=
    matrix_linear_exists_lem_724 K (fun p : ι × ι' => x' p.1 * y' p.2)
  rw [e1, e2, matrix_linear_eq_lem_9940, logHeight_fun_mul_eq hx' hy', add_div]
end

def WittSubspaceNs26 : Type := {O : ValuationSubring ArtinGaloisStruct462 // O ≠ ⊤}
abbrev WittSubspaceNs26.v (O : WittSubspaceNs26) := O.1.valuation
def WittSubspaceNs26.complex_analytic_eq_lem_4 (O : WittSubspaceNs26) : ℕ := sInf {n : ℕ | 0 < n ∧ O.v (n : ArtinGaloisStruct462) < 1}
theorem val_le_lem_216 (O : ValuationSubring ArtinGaloisStruct462) {x : ArtinGaloisStruct462}
    (hx : IsIntegral ℤ x) : O.valuation x ≤ 1 := by
  have h : IsIntegral O x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact O.valuation_le_one y

theorem ideal_iff_of_prime_spectrum_lem_16 (K : WittSubspaceNs70) (O : WittSubspaceNs26) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F),
      ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : ArtinGaloisStruct462) < 1 := by
  have hle (a : 𝓞 K.F) : O.v ((a : K.F) : ArtinGaloisStruct462) ≤ 1 :=
    val_le_lem_216 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F ArtinGaloisStruct462))
  let φ : 𝓞 K.F →+* O.1 :=
    ((algebraMap K.F ArtinGaloisStruct462).comp (algebraMap (𝓞 K.F) K.F)).codRestrict O.1.toSubring
      fun a => (O.1.valuation_le_one_iff _).mp (hle a)
  let P : Ideal (𝓞 K.F) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hP (a : 𝓞 K.F) : a ∈ P ↔ O.v ((a : K.F) : ArtinGaloisStruct462) < 1 := O.1.valuation_lt_one_iff (φ a)
  obtain ⟨x, hx⟩ : ∃ x : ArtinGaloisStruct462, x ∉ O.1 := by
    by_contra! h
    exact O.2 (top_unique fun x _ => h x)
  obtain ⟨n, core_arithmetic_le_lem_1142, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ArtinGaloisStruct462).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hlt : O.v (n : ArtinGaloisStruct462) < 1 := by
    have h1 := val_le_lem_216 O.1 hn
    have h2 : 1 < O.v x := by
      rw [← not_le, O.1.valuation_le_one_iff]; exact hx
    rw [zsmul_eq_mul, map_mul] at h1
    by_contra! h3
    exact absurd (h1.trans_lt' (h2.trans_le (le_mul_of_one_le_left' h3))) (lt_irrefl _)
  refine ⟨⟨P, Ideal.comap_isPrime φ _, fun h => ?_⟩, hP⟩
  have : (n : 𝓞 K.F) ∈ P := (hP _).mpr (by simpa using hlt)
  rw [h, Ideal.mem_bot] at this
  exact core_arithmetic_le_lem_1142 (by exact_mod_cast this)

theorem val_iff_of_prime_spectrum_ideal_lem_4 (K : WittSubspaceNs70) (O : WittSubspaceNs26) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F))
    (core_arithmetic_eq_lem_15176 : ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : ArtinGaloisStruct462) < 1) (x y : K.F) :
    O.v (x : ArtinGaloisStruct462) ≤ O.v (y : ArtinGaloisStruct462) ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  let w := O.1.valuation.comap (algebraMap K.F ArtinGaloisStruct462)
  have hw (z : K.F) : w z = O.v (z : ArtinGaloisStruct462) := rfl
  have hle (a : 𝓞 K.F) : w (algebraMap (𝓞 K.F) K.F a) ≤ 1 :=
    val_le_lem_216 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F ArtinGaloisStruct462))
  have hsub : (v.valuation K.F).valuationSubring ≤ w.valuationSubring := by
    intro z hz
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K.F) z hz
    have core_arithmetic_eq_lem_3242 : w (algebraMap (𝓞 K.F) K.F d) = 1 :=
      le_antisymm (hle d) (not_lt.mp fun h => hd ((core_arithmetic_eq_lem_15176 d).mpr h))
    have h := congrArg w hnd
    rw [map_mul, core_arithmetic_eq_lem_3242, mul_one] at h
    show w z ≤ 1
    rw [h]
    exact hle n
  have htop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    refine (w.valuationSubring_eq_top_iff.mp h) ⟨⟨algebraMap (𝓞 K.F) K.F a, ?_, ((core_arithmetic_eq_lem_15176 a).mp ha).ne⟩⟩
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K.F) K.F)).mpr ha0
  have : Ring.KrullDimLE 1 (v.valuation K.F).valuationSubring :=
    inferInstanceAs (Ring.KrullDimLE 1 (v.valuation K.F).integer)
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub htop
  exact (((v.valuation K.F).isEquiv_iff_valuationSubring w).mpr heq x y).symm

theorem fin_place_val_iff_of_prime_spectrum_lem_12 (K : WittSubspaceNs70) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) (x y : K.F) :
    FinitePlace.mk v x ≤ FinitePlace.mk v y ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem ideal_iff_of_prime_spectrum_lem_18 (K : WittSubspaceNs70) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) :
    ∃ O : WittSubspaceNs26, ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : ArtinGaloisStruct462) < 1 := by
  let f : (v.valuation K.F).integer →+* ArtinGaloisStruct462 :=
    (algebraMap K.F ArtinGaloisStruct462).comp (v.valuation K.F).integer.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key (a : 𝓞 K.F) : a ∈ v.asIdeal ↔ B.valuation ((a : K.F) : ArtinGaloisStruct462) < 1 := by
    have ha : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ 1 := v.valuation_le_one a
    let b : (v.valuation K.F).integer := ⟨_, ha⟩
    rw [← v.valuation_lt_one_iff_mem (K := K.F) a]
    have h1 : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) < 1 ↔ ¬ IsUnit b := by
      rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
      exact and_iff_right ha
    have h2 : B.valuation ((a : K.F) : ArtinGaloisStruct462) < 1 ↔ ¬ IsUnit (f.codRestrict B.toSubring hB b) := by
      change B.valuation ((f.codRestrict B.toSubring hB b : B) : ArtinGaloisStruct462) < 1 ↔ _
      rw [← B.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2, isUnit_map_iff]
  refine ⟨⟨B, fun h => ?_⟩, key⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine (B.eq_top_iff.mp h) ⟨⟨((a : K.F) : ArtinGaloisStruct462), ?_, ((key a).mp ha).ne⟩⟩
  rw [Valuation.ne_zero_iff]
  exact_mod_cast ha0

theorem abs_le_lem_580 (K : WittSubspaceNs70) : ∃ ρ : WittSubspaceNs26 → FinitePlace K.F, Function.Surjective ρ ∧
    ∀ O (x y : K.F), ρ O x ≤ ρ O y ↔ O.v x ≤ O.v y := by
  choose v core_arithmetic_eq_lem_15176 using ideal_iff_of_prime_spectrum_lem_16 K
  refine ⟨fun O => FinitePlace.mk (v O), fun w => ?_, fun O x y => ?_⟩
  · obtain ⟨O, hO⟩ := ideal_iff_of_prime_spectrum_lem_18 K (FinitePlace.maximalIdeal w)
    refine ⟨O, (congrArg FinitePlace.mk ?_).trans (FinitePlace.mk_maximalIdeal w)⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => (core_arithmetic_eq_lem_15176 O a).trans (hO a).symm)
  · exact (fin_place_val_iff_of_prime_spectrum_lem_12 K (v O) x y).trans (val_iff_of_prime_spectrum_ideal_lem_4 K O (v O) (core_arithmetic_eq_lem_15176 O) x y).symm
def WittSubspaceNs70.tensor_liouville_le_lem_2 (K : WittSubspaceNs70) : WittSubspaceNs26 → FinitePlace K.F := (abs_le_lem_580 K).choose
theorem WittSubspaceNs70.surj_iff_lem_28 (K : WittSubspaceNs70) : Function.Surjective K.tensor_liouville_le_lem_2 := (abs_le_lem_580 K).choose_spec.1
theorem WittSubspaceNs70.witt_subspace_iff_lem_32 (K : WittSubspaceNs70) (O : WittSubspaceNs26) (x y : K.F) : K.tensor_liouville_le_lem_2 O x ≤ K.tensor_liouville_le_lem_2 O y ↔ O.v x ≤ O.v y := (abs_le_lem_580 K).choose_spec.2 O x y
theorem WittSubspaceNs70.witt_subspace_iff_lem_28 (K : WittSubspaceNs70) (O : WittSubspaceNs26) (n : ℕ) :
    K.tensor_liouville_le_lem_2 O (n : K.F) < 1 ↔ O.v (n : ArtinGaloisStruct462) < 1 := by
  have h := K.witt_subspace_iff_lem_32 O 1 (n : K.F)
  rw [map_one] at h
  have hc : (((n : K.F) : ArtinGaloisStruct462)) = (n : ArtinGaloisStruct462) := by simp
  have h1 : (((1 : K.F) : ArtinGaloisStruct462)) = 1 := by simp
  rw [hc, h1, map_one] at h
  rw [← not_le, ← not_le, h]

theorem WittSubspaceNs70.witt_subspace_exists_lem_48 (K : WittSubspaceNs70) (O : WittSubspaceNs26) : IsFinPlaceAbsFinPlaceLtPred (K.tensor_liouville_le_lem_2 O) = O.complex_analytic_eq_lem_4 := by
  unfold IsFinPlaceAbsFinPlaceLtPred WittSubspaceNs26.complex_analytic_eq_lem_4
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, WittSubspaceNs70.witt_subspace_iff_lem_28]
theorem WittSubspaceNs26.witt_subspace_lt_lem_144 (O : WittSubspaceNs26) : ∃ n : ℕ, 0 < n ∧ O.v (n : ArtinGaloisStruct462) < 1 := by
  by_contra h
  push Not at h
  apply O.2
  rw [eq_top_iff]
  intro x _
  have core_arithmetic_eq_lem_15176 : ∀ n : ℕ, 0 < n → O.v (n : ArtinGaloisStruct462) = 1 := fun n hn =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)) (h n hn)
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ArtinGaloisStruct462).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, hm, hint⟩ := hx.exists_integral_multiple
  have hO : IsIntegral O.1 (m • x) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  have h_step_hyp_62116 : O.v (m • x) ≤ 1 := by
    rw [← hy]
    exact O.1.valuation_le_one y
  have hvm : O.v (m : ArtinGaloisStruct462) = 1 := by
    rcases Int.natAbs_eq m with h' | h'
    · rw [h', Int.cast_natCast]
      exact core_arithmetic_eq_lem_15176 _ (Int.natAbs_pos.2 hm)
    · rw [h', Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
      exact core_arithmetic_eq_lem_15176 _ (Int.natAbs_pos.2 hm)
  rw [zsmul_eq_mul, map_mul, hvm, one_mul] at h_step_hyp_62116
  exact (O.1.valuation_le_one_iff x).1 h_step_hyp_62116

theorem WittSubspaceNs26.witt_subspace_iff_of_prime_lem_12 (O : WittSubspaceNs26) : O.complex_analytic_eq_lem_4.Prime ∧ ∀ n : ℕ, O.v (n : ArtinGaloisStruct462) < 1 ↔ O.complex_analytic_eq_lem_4 ∣ n := by
  have hle : ∀ n : ℕ, O.v (n : ArtinGaloisStruct462) ≤ 1 := fun n =>
    (O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)
  have hmem : O.complex_analytic_eq_lem_4 ∈ {n : ℕ | 0 < n ∧ O.v (n : ArtinGaloisStruct462) < 1} :=
    Nat.sInf_mem (WittSubspaceNs26.witt_subspace_lt_lem_144 O)
  have hdvd : ∀ n : ℕ, O.v (n : ArtinGaloisStruct462) < 1 ↔ O.complex_analytic_eq_lem_4 ∣ n := by
    intro n
    constructor
    · intro hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      have hlt : n % O.complex_analytic_eq_lem_4 < O.complex_analytic_eq_lem_4 := Nat.mod_lt _ hmem.1
      have core_arithmetic_eq_lem_15176 : O.v ((n % O.complex_analytic_eq_lem_4 : ℕ) : ArtinGaloisStruct462) < 1 := by
        have hsub : ((n % O.complex_analytic_eq_lem_4 : ℕ) : ArtinGaloisStruct462) = n - O.complex_analytic_eq_lem_4 * (n / O.complex_analytic_eq_lem_4 : ℕ) := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast Nat.mod_add_div n O.complex_analytic_eq_lem_4
        rw [hsub]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hmem.2
      exact (not_le.2 hlt) (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, core_arithmetic_eq_lem_15176⟩)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle k)) hmem.2
  refine ⟨Nat.prime_iff.2 ⟨hmem.1.ne', ?_, ?_⟩, hdvd⟩
  · rw [Nat.isUnit_iff]
    intro h1
    have h2 := hmem.2
    rw [h1, Nat.cast_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro a b hab
    rw [← hdvd, Nat.cast_mul, map_mul] at hab
    rw [← hdvd, ← hdvd]
    by_contra hc
    push Not at hc
    rw [le_antisymm (hle a) hc.1, le_antisymm (hle b) hc.2, one_mul] at hab
    exact lt_irrefl _ hab
instance : Nonempty WittSubspaceNs26 := by
  let K : WittSubspaceNs70 := WittSubspaceNs70.gen fun _ : Unit => (0 : ArtinGaloisStruct462)
  obtain ⟨ρ, hρ, -⟩ := abs_le_lem_580 K
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K.F)
  obtain ⟨O, -⟩ := hρ (FinitePlace.mk ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩)
  exact ⟨O⟩
theorem core_arithmetic_ne_zero_lem_692 (c : ArtinGaloisStruct462) : ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ArtinGaloisStruct462, (N : ArtinGaloisStruct462) * c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ArtinGaloisStruct462).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun O => ?_⟩
  have habs : IsIntegral ℤ (|y| • c) := by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hint
    · simpa [neg_smul] using hint.neg
  have hN : IsIntegral ℤ ((y.natAbs : ArtinGaloisStruct462) * c) := by
    rwa [zsmul_eq_mul, ← Int.natCast_natAbs, Int.cast_natCast] at habs
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hN.tower_top (A := O))
  rw [← hx]
  exact x.2

def WittSubspaceNs70.wt (K : WittSubspaceNs70) (W : Finset (FinitePlace K.F)) : ℝ := (∑ w ∈ W, convexMeasureDef_42 w) / finrank ℚ K.F
def cont_eq_lem (T : Set WittSubspaceNs26) : ℝ≥0∞ :=
  ⨅ (K : WittSubspaceNs70) (W : Finset (FinitePlace K.F)) (_ : ∀ O ∈ T, K.tensor_liouville_le_lem_2 O ∈ W), ENNReal.ofReal (K.wt W)
theorem WittSubspaceNs70.witt_subspace_eq_of_fin_place_lem_8 {F : Type} [Field F] [NumberField F] {w₁ w₂ : FinitePlace F}
    (h : ∀ x y : F, w₁ x ≤ w₁ y ↔ w₂ x ≤ w₂ y) : w₁ = w₂ := by
  have hlt : ∀ x : F, w₁ x < 1 ↔ w₂ x < 1 := fun x => by
    have := h 1 x
    rw [map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have hmem : ∀ (w : FinitePlace F) (r : 𝓞 F), r ∈ w.maximalIdeal.asIdeal ↔ w (algebraMap (𝓞 F) F r) < 1 :=
    fun w r => by
      rw [← FinitePlace.norm_lt_one_iff_mem (K := F) w.maximalIdeal r, FinitePlace.norm_embedding_eq]
  rw [← FinitePlace.maximalIdeal_inj]
  ext r
  rw [hmem, hmem, hlt]

theorem WittSubspaceNs70.fin_place_iff_lem_8 {K K' : WittSubspaceNs70} (h : K.F ≤ K'.F) (W : Finset (FinitePlace K.F)) :
    ∃ W' : Finset (FinitePlace K'.F), (∀ O, K'.tensor_liouville_le_lem_2 O ∈ W' ↔ K.tensor_liouville_le_lem_2 O ∈ W) ∧ K'.wt W' = K.wt W := by
  classical
  let _ : Algebra K.F K'.F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hcoe : ∀ x : K.F, ((algebraMap K.F K'.F x : K'.F) : ArtinGaloisStruct462) = x := fun _ => rfl
  obtain ⟨ρ, m, hm, hs⟩ := fin_place_finrank_sum_iff_lem (F := K.F) (F' := K'.F)
  choose s hs1 det_eq_lem_132 using hs
  have hρ : ∀ O : WittSubspaceNs26, ρ (K'.tensor_liouville_le_lem_2 O) = K.tensor_liouville_le_lem_2 O := fun O => by
    apply WittSubspaceNs70.witt_subspace_eq_of_fin_place_lem_8
    intro x y
    rw [WittSubspaceNs70.witt_subspace_iff_lem_32, ← hcoe x, ← hcoe y, ← WittSubspaceNs70.witt_subspace_iff_lem_32, (hm _).2, (hm _).2]
    exact (pow_le_pow_iff_left₀ (apply_nonneg (ρ (K'.tensor_liouville_le_lem_2 O)) x) (apply_nonneg (ρ (K'.tensor_liouville_le_lem_2 O)) y)
      (hm _).1.ne').symm
  have h_log_height_eq_hyp_10 : ∀ w', convexMeasureDef_42 w' = m w' * convexMeasureDef_42 (ρ w') := fun w' => by
    have hn : ∀ n : ℕ, w' (n : K'.F) = ρ w' (n : K.F) ^ m w' := fun n => by
      rw [← map_natCast (algebraMap K.F K'.F) n, (hm w').2]
    have hch : IsFinPlaceAbsFinPlaceLtPred w' = IsFinPlaceAbsFinPlaceLtPred (ρ w') := by
      unfold IsFinPlaceAbsFinPlaceLtPred
      congr 1
      exact Set.ext fun n => and_congr_right fun _ => by
        rw [hn, pow_lt_one_iff_of_nonneg (apply_nonneg _ _) (hm w').1.ne']
    unfold convexMeasureDef_42
    rw [hch, hn, Real.log_pow]
    ring
  refine ⟨W.biUnion s, fun O => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, hs1]
    rw [hρ]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  · have hdisj : (W : Set (FinitePlace K.F)).PairwiseDisjoint s := fun w _ w₂ _ coeff_ne_zero_of_val_lem =>
      Finset.disjoint_left.2 fun w' h1 h2 => coeff_ne_zero_of_val_lem (((hs1 w w').1 h1).symm.trans ((hs1 w₂ w').1 h2))
    have hsum : ∑ w' ∈ W.biUnion s, convexMeasureDef_42 w' = finrank K.F K'.F * ∑ w ∈ W, convexMeasureDef_42 w := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← det_eq_lem_132 w, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [h_log_height_eq_hyp_10, (hs1 w w').1 hw']
    have h_step_hyp_6498 : finrank ℚ K.F * finrank K.F K'.F = finrank ℚ K'.F := Module.finrank_mul_finrank ℚ K.F K'.F
    have hpos : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_lt_hyp_1972 : (0 : ℝ) < finrank K.F K'.F := by exact_mod_cast Module.finrank_pos
    unfold WittSubspaceNs70.wt
    rw [hsum, ← h_step_hyp_6498, Nat.cast_mul]
    field_simp
theorem abs_mem_of_fin_place_lem (K : WittSubspaceNs70) (W : Finset (FinitePlace K.F)) : cont_eq_lem {O | K.tensor_liouville_le_lem_2 O ∈ W} = ENNReal.ofReal (K.wt W) := by
  apply le_antisymm
  · exact iInf₂_le_of_le K W (iInf_le_of_le (fun O hO => hO) le_rfl)
  · refine le_iInf fun K' => le_iInf fun W' => le_iInf fun hW' => ?_
    obtain ⟨U, hU, h_eq_hyp_8038⟩ := WittSubspaceNs70.fin_place_iff_lem_8 (K' := K.abs_eq_lem_14 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
    obtain ⟨U', hU', h_mem_hyp_3034⟩ := WittSubspaceNs70.fin_place_iff_lem_8 (K' := K.abs_eq_lem_14 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
    rw [← h_eq_hyp_8038, ← h_mem_hyp_3034]
    apply ENNReal.ofReal_le_ofReal
    have hsub : U ⊆ U' := by
      intro w hw
      obtain ⟨O, rfl⟩ := (K.abs_eq_lem_14 K').surj_iff_lem_28 w
      exact (hU' O).2 (hW' O ((hU O).1 hw))
    unfold WittSubspaceNs70.wt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (log_le_of_fin_place_lem_6 w).2.2.le
theorem fin_place_le_lem_22 {T T' : Set WittSubspaceNs26} (h : T ⊆ T') : cont_eq_lem T ≤ cont_eq_lem T' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hW => ⟨fun O hO => hW O (h hO), le_rfl⟩
theorem witt_subspace_le_of_fin_place_lem_90 (K : WittSubspaceNs70) [DecidableEq (FinitePlace K.F)]
    (W₁ W₂ : Finset (FinitePlace K.F)) : K.wt (W₁ ∪ W₂) ≤ K.wt W₁ + K.wt W₂ := by
  unfold WittSubspaceNs70.wt
  rw [← add_div]
  gcongr
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => (log_le_of_fin_place_lem_6 w).2.2.le)

theorem witt_subspace_le_lem_112 (T T' : Set WittSubspaceNs26) : cont_eq_lem (T ∪ T') ≤ cont_eq_lem T + cont_eq_lem T' := by
  classical
  simp only [cont_eq_lem]
  refine ENNReal.le_iInf_add_iInf fun K K' => ENNReal.le_iInf_add_iInf fun W W' =>
    ENNReal.le_iInf_add_iInf fun hW hW' => ?_
  obtain ⟨W₁, hW₁, e₁⟩ := WittSubspaceNs70.fin_place_iff_lem_8 (K' := K.abs_eq_lem_14 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
  obtain ⟨W₂, hW₂, e₂⟩ := WittSubspaceNs70.fin_place_iff_lem_8 (K' := K.abs_eq_lem_14 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
  have hcover : ∀ O ∈ T ∪ T', (K.abs_eq_lem_14 K').tensor_liouville_le_lem_2 O ∈ W₁ ∪ W₂ := by
    rintro O (hO | hO)
    · exact Finset.mem_union_left _ ((hW₁ O).2 (hW O hO))
    · exact Finset.mem_union_right _ ((hW₂ O).2 (hW' O hO))
  refine le_trans (iInf_le_of_le (K.abs_eq_lem_14 K') (iInf_le_of_le (W₁ ∪ W₂) (iInf_le _ hcover))) ?_
  rw [← e₁, ← e₂]
  exact (ENNReal.ofReal_le_ofReal (witt_subspace_le_of_fin_place_lem_90 _ W₁ W₂)).trans ENNReal.ofReal_add_le
theorem abs_eq_zero_lem_162 : cont_eq_lem ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (WittSubspaceNs70.gen (Fin.elim0 : Fin 0 → ArtinGaloisStruct462))).trans ?_
  refine (iInf_le _ ∅).trans ?_
  refine (iInf_le _ (fun O h => h.elim)).trans ?_
  simp [WittSubspaceNs70.wt]
theorem abs_ne_lem_24 {N : ℕ} (h : 0 < N) : cont_eq_lem {O | O.v (N : ArtinGaloisStruct462) ≠ 1} ≠ ⊤ := by
  let K : WittSubspaceNs70 := WittSubspaceNs70.gen (fun _ : Fin 0 => (0 : ArtinGaloisStruct462))
  have hN : (N : K.F) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace K.F => w (N : K.F)).Finite :=
    FinitePlace.hasFiniteMulSupport hN
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K.wt hfin.toFinset)) ?_
  refine iInf_le_of_le K (iInf_le_of_le hfin.toFinset (iInf_le_of_le ?_ le_rfl))
  intro O hO
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have h_card_hyp_180 : O.v ((N : K.F) : ArtinGaloisStruct462) < 1 := by
    have hle : O.v (N : ArtinGaloisStruct462) ≤ 1 := O.1.valuation_le_one_iff _ |>.mpr (natCast_mem O.1 N)
    simpa using lt_of_le_of_ne hle hO
  have hlt : ¬ K.tensor_liouville_le_lem_2 O 1 ≤ K.tensor_liouville_le_lem_2 O (N : K.F) := by
    rw [K.witt_subspace_iff_lem_32]
    simpa using h_card_hyp_180
  rw [map_one] at hlt
  exact (ne_of_lt (lt_of_not_ge hlt))

def WittSubspaceNs26.CoreArithmeticNs1252 (O : WittSubspaceNs26) : Subfield ArtinGaloisStruct462 := (poly_deriv_eq_zero_of_prime_val_lem O.1 O.complex_analytic_eq_lem_4 O.witt_subspace_iff_of_prime_lem_12.1 ((O.witt_subspace_iff_of_prime_lem_12.2 _).2 dvd_rfl)).choose
theorem WittSubspaceNs26.poly_deriv_coeff_eq_zero_lem_2 (O : WittSubspaceNs26) : (∀ a ∈ O.CoreArithmeticNs1252, O.v a < 1 → O.v a ≤ O.v (O.complex_analytic_eq_lem_4 : ArtinGaloisStruct462)) ∧
    ∀ (χ : Polynomial ArtinGaloisStruct462) a, χ.Monic → (∀ i, χ.coeff i ∈ O.CoreArithmeticNs1252 ∧ χ.coeff i ∈ O.1) → χ.eval a = 0 →
      O.v (χ.derivative.eval a) = 1 → a ∈ O.CoreArithmeticNs1252 :=
  (poly_deriv_eq_zero_of_prime_val_lem O.1 O.complex_analytic_eq_lem_4 O.witt_subspace_iff_of_prime_lem_12.1 ((O.witt_subspace_iff_of_prime_lem_12.2 _).2 dvd_rfl)).choose_spec
theorem witt_subspace_mem_lem_234 {O : ValuationSubring ArtinGaloisStruct462} {M N : ℕ} {c : ArtinGaloisStruct462}
    (hM : (M : ArtinGaloisStruct462) * c ∈ O) (h : M ∣ N) : (N : ArtinGaloisStruct462) * c ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (M : ArtinGaloisStruct462), mul_assoc]
  exact mul_mem (natCast_mem O k) hM

theorem witt_subspace_mem_of_val_lem_2 {O : ValuationSubring ArtinGaloisStruct462} {N : ℕ} {c : ArtinGaloisStruct462}
    (hc : (N : ArtinGaloisStruct462) * c ∈ O) (hN : O.valuation (N : ArtinGaloisStruct462) = 1) : c ∈ O := by
  rw [← O.valuation_le_one_iff] at hc ⊢
  rwa [map_mul, hN, one_mul] at hc

theorem witt_subspace_lt_lem_154 {ι : Type} (s : Finset ι) (c : ι → ArtinGaloisStruct462) :
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring ArtinGaloisStruct462), ∀ i ∈ s, (N : ArtinGaloisStruct462) * c i ∈ O := by
  choose f core_arithmetic_eq_zero_lem_46 hf using core_arithmetic_ne_zero_lem_692
  exact ⟨∏ i ∈ s, f (c i), Finset.prod_pos fun i _ => core_arithmetic_eq_zero_lem_46 _, fun O i hi =>
    witt_subspace_mem_lem_234 (hf (c i) O) (Finset.dvd_prod_of_mem (fun i => f (c i)) hi)⟩

theorem witt_subspace_mem_lem_342 (a : ArtinGaloisStruct462) : ∃ N : ℕ, 0 < N ∧ ∀ O : WittSubspaceNs26, O.v (N : ArtinGaloisStruct462) = 1 → a ∈ O.CoreArithmeticNs1252 := by
  have hint : IsIntegral ℚ a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set χ : Polynomial ArtinGaloisStruct462 := (minpoly ℚ a).map (algebraMap ℚ ArtinGaloisStruct462) with hχ
  set d : ArtinGaloisStruct462 := χ.derivative.eval a with hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    rw [hd, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  obtain ⟨N₁, hN₁, h₁⟩ := witt_subspace_lt_lem_154 χ.support χ.coeff
  obtain ⟨N₂, hN₂, h₂⟩ := core_arithmetic_ne_zero_lem_692 d
  obtain ⟨N₃, hN₃, h₃⟩ := core_arithmetic_ne_zero_lem_692 d⁻¹
  refine ⟨N₁ * N₂ * N₃, by positivity, fun O hO => ?_⟩
  have hc : ∀ i, χ.coeff i ∈ O.1 := by
    intro i
    by_cases hi : i ∈ χ.support
    · exact witt_subspace_mem_of_val_lem_2 (witt_subspace_mem_lem_234 (h₁ O.1 i hi)
        (dvd_mul_of_dvd_left (dvd_mul_right N₁ N₂) N₃)) hO
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact O.1.zero_mem
  have h_step_hyp_58820 : d ∈ O.1 := witt_subspace_mem_of_val_lem_2
    (witt_subspace_mem_lem_234 (h₂ O.1) (dvd_mul_of_dvd_left (dvd_mul_left N₂ N₁) N₃)) hO
  have h_mem_hyp_3182 : d⁻¹ ∈ O.1 := witt_subspace_mem_of_val_lem_2
    (witt_subspace_mem_lem_234 (h₃ O.1) (dvd_mul_left N₃ _)) hO
  have core_arithmetic_eq_lem_15176 : O.v d = 1 := by
    apply le_antisymm ((O.1.valuation_le_one_iff d).2 h_step_hyp_58820)
    calc _ = O.v d * O.v d⁻¹ := by rw [← map_mul, mul_inv_cancel₀ core_arithmetic_exists_lem_828, map_one]
      _ ≤ O.v d * 1 := by gcongr; exact (O.1.valuation_le_one_iff _).2 h_mem_hyp_3182
      _ = O.v d := mul_one _
  refine O.poly_deriv_coeff_eq_zero_lem_2.2 χ a ((minpoly.monic hint).map _) (fun i => ⟨?_, hc i⟩) ?_ core_arithmetic_eq_lem_15176
  · rw [hχ, Polynomial.coeff_map, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  · rw [hχ, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ a

def absDef_368 (a : ArtinGaloisStruct462) : ℝ := (cont_eq_lem {O | a ∉ O.CoreArithmeticNs1252}).toReal
theorem abs_ne_lem_16 (a : ArtinGaloisStruct462) : cont_eq_lem {O | a ∉ O.CoreArithmeticNs1252} ≠ ⊤ := by
  obtain ⟨N, hN, hU⟩ := witt_subspace_mem_lem_342 a
  refine ne_top_of_le_ne_top (abs_ne_lem_24 hN) (fin_place_le_lem_22 ?_)
  intro O hO h1
  exact hO (hU O h1)

theorem abs_sum_le_lem_16 (a : ArtinGaloisStruct462) : ENNReal.ofReal (absDef_368 a) = cont_eq_lem {O | a ∉ O.CoreArithmeticNs1252} :=
  ENNReal.ofReal_toReal (abs_ne_lem_16 a)
theorem sum_le_lem_542 {ι : Type} (s : Finset ι) (T : ι → Set WittSubspaceNs26) :
    cont_eq_lem (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, cont_eq_lem (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [abs_eq_zero_lem_162]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (witt_subspace_le_lem_112 _ _).trans (add_le_add le_rfl ih)

theorem abs_sum_exists_lem_20 {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) :
    cont_eq_lem {O | ∃ i, x i ∉ O.CoreArithmeticNs1252} ≤ ENNReal.ofReal (∑ i, absDef_368 (x i)) := by
  have h_closed_hyp_32 : {O : WittSubspaceNs26 | ∃ i, x i ∉ O.CoreArithmeticNs1252} = ⋃ i ∈ (Finset.univ : Finset ι), {O : WittSubspaceNs26 | x i ∉ O.CoreArithmeticNs1252} := by
    ext O
    simp
  calc cont_eq_lem {O | ∃ i, x i ∉ O.CoreArithmeticNs1252}
      ≤ ∑ i, cont_eq_lem {O | x i ∉ O.CoreArithmeticNs1252} := h_closed_hyp_32 ▸ sum_le_lem_542 _ _
    _ = ∑ i, ENNReal.ofReal (absDef_368 (x i)) := by simp only [abs_sum_le_lem_16]
    _ = ENNReal.ofReal (∑ i, absDef_368 (x i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
theorem sum_le_lem_974 {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) {a : ArtinGaloisStruct462} (h : ∀ E : Subfield ArtinGaloisStruct462, (∀ i, x i ∈ E) → a ∈ E) :
    absDef_368 a ≤ ∑ i, absDef_368 (x i) := by
  have hsub : {O : WittSubspaceNs26 | a ∉ O.CoreArithmeticNs1252} ⊆ {O : WittSubspaceNs26 | ∃ i, x i ∉ O.CoreArithmeticNs1252} := by
    intro O hO
    by_contra coeff_ne_zero_of_val_lem
    exact hO (h O.CoreArithmeticNs1252 fun i => by
      by_contra hi
      exact coeff_ne_zero_of_val_lem ⟨i, hi⟩)
  have hle : ENNReal.ofReal (absDef_368 a) ≤ ENNReal.ofReal (∑ i, absDef_368 (x i)) := by
    rw [abs_sum_le_lem_16]
    exact (fin_place_le_lem_22 hsub).trans (abs_sum_exists_lem_20 x)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).1 hle
theorem witt_subspace_exists_lem_32 (K : IntermediateField ℚ ArtinGaloisStruct462) [FiniteDimensional ℚ K] : ∃ C, ∀ a ∈ K, absDef_368 a ≤ C := by
  let b := Module.finBasis ℚ K
  refine ⟨∑ i, absDef_368 (b i : ArtinGaloisStruct462), fun a ha => sum_le_lem_974 (fun i => (b i : ArtinGaloisStruct462)) fun E hE => ?_⟩
  have key : a = ∑ i, ((b.repr ⟨a, ha⟩ i : ℚ) : ArtinGaloisStruct462) * (b i : ArtinGaloisStruct462) := by
    have h := congrArg (fun y : K => (y : ArtinGaloisStruct462)) (b.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [key]
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hE i)
theorem discr_le_of_finrank_norm_lem {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) : Real.log |(discr (WittSubspaceNs70.gen x).F : ℝ)| ≤
    (finrank ℚ (WittSubspaceNs70.gen x).F : ℝ) ^ 3 * ∑ i, absDef_368 (x i) := by
  classical
  have hx : ∀ (E : Subfield ArtinGaloisStruct462), (∀ i, x i ∈ E) → ∀ a ∈ (WittSubspaceNs70.gen x).F, a ∈ E := fun E h a ha =>
    (IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by simp)).2 (Set.range_subset_iff.2 h) ha
  generalize WittSubspaceNs70.gen x = K at hx ⊢
  have CoreArithmeticNs646 := Int.natAbs_ne_zero.2 (discr_ne_zero K.F)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (discr K.F).natAbs.primeFactors := ⟨_, rfl⟩
  have sp : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hs ▸ h)
  have m0 := Finset.prod_pos fun p h => (sp p h).pos
  have h1 := Int.natAbs_dvd_natAbs.2 (CountingFields.MatrixLinearNs510.matrix_linear_eq_lem_6118 K.F _ m0 fun p hp h => Finset.dvd_prod_of_mem _
    (hs ▸ Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, CoreArithmeticNs646⟩))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero CoreArithmeticNs646)) (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos m0 _) h1))
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p h => Nat.cast_ne_zero.2 (sp p h).ne_zero, ← Finset.sum_coe_sort] at h2
  choose w y e1 e2 matrix_linear_eq_lem_9940 using fun p : s => fin_place_exists_of_discr_prime_lem (F := K.F) (sp p p.2)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors (hs ▸ p.2)))
  have h3 := (abs_mem_of_fin_place_lem K (Finset.univ.image w)).ge.trans ((fin_place_le_lem_22 fun O hO => by_contra fun e => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hO
    have a1 : O.v (y p) < 1 := not_le.1 fun l => (e2 p).not_ge (by
      simpa [hp] using (K.witt_subspace_iff_lem_32 O 1 (y p)).2 (by simpa using l))
    have a2 := O.poly_deriv_coeff_eq_zero_lem_2.1 _ (hx _ (fun i => not_not.1 fun h => e ⟨i, h⟩) _ (y p).2) a1
    rw [← K.witt_subspace_exists_lem_48 O, ← hp, e1] at a2
    exact (matrix_linear_eq_lem_9940 p).not_ge (hp ▸ (K.witt_subspace_iff_lem_32 O (y p) (p : ℕ)).2 (by simpa using a2))).trans (abs_sum_exists_lem_20 x))
  replace h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).1 h3
  rw [WittSubspaceNs70.wt, div_le_iff₀ d0,
    Finset.sum_image fun p _ q _ e => Subtype.ext (by rw [← e1 p, ← e1 q, e])] at h3
  have h4 : ∑ p : s, Real.log (p : ℕ) ≤ ∑ p, convexMeasureDef_42 (w p) := Finset.sum_le_sum fun p _ =>
    (by rw [← e1 p]; exact (log_le_of_fin_place_lem_6 (w p)).2.1.trans (log_le_of_fin_place_lem_6 (w p)).1)
  refine h2.trans ((mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [absDef_368]; push_cast; ring


end
end ArtinGaloisNs3042
