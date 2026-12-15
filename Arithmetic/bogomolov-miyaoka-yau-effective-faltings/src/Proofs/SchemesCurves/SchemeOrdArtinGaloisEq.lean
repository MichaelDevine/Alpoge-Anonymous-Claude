import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesOrdNs

open Arithmetic2.CoreArithmeticNs3662

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
theorem artin_galois_eq_zero_lem_4 (P : Place k F) : P.nat_deg_exists_lem 0 = 0 := by
  have h : P.IsIdealAbsExistsPred6 0 = 0 := by
    unfold Place.IsIdealAbsExistsPred6
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hb hm
    omega
  simp [Place.nat_deg_exists_lem, h, P.R.zero_mem]

theorem artin_galois_eq_zero_lem_10 (hL : LinearRecurrenceNs64) (P : Place k F) : P.nat_deg_exists_lem 1 = 0 := by
  simpa using hL.val_fld_270 k F P 1 one_ne_zero

theorem artin_galois_eq_lem_9850 (hL : LinearRecurrenceNs64) (P : Place k F) {a : F} (ha : a ≠ 0) :
    P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have h := hL.val_eq_lem_308 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, artin_galois_eq_zero_lem_10 hL] at h
  omega

theorem artin_galois_eq_lem_18 (hL : LinearRecurrenceNs64) (P : Place k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.nat_deg_exists_lem (a ^ n) = n * P.nat_deg_exists_lem a := by
  induction n with
  | zero => simp [artin_galois_eq_zero_lem_10 hL]
  | succ n ih =>
    rw [pow_succ, hL.val_eq_lem_308 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem mvpoly_poly_weighted_homog_iff_lem (hL : LinearRecurrenceNs64) (P : Place k F) (a : F) : a ∈ P.R ↔ P.suppSumProdDef 0 a :=
  hL.val_fld_892 k F P a

theorem matrix_linear_le_lem_176 (hL : LinearRecurrenceNs64) (P : Place k F) {m n : ℤ} {a b : F} (ha : P.suppSumProdDef m a)
    (hb : P.suppSumProdDef n b) : P.suppSumProdDef (m + n) (a * b) := by
  rcases ha with ha | ha
  · left; simp [ha]
  rcases hb with hb | hb
  · left; simp [hb]
  by_cases ha0 : a = 0
  · left; simp [ha0]
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · left; simp [polynomial_rings_eq_lem_496]
  right
  rw [hL.val_eq_lem_308 k F P a b ha0 polynomial_rings_eq_lem_496]
  omega

theorem matrix_linear_eq_lem_11100 (hL : LinearRecurrenceNs64) (P : Place k F) {n : ℤ} {a b : F} (ha : P.suppSumProdDef n a)
    (hb : P.suppSumProdDef n b) : P.suppSumProdDef n (a + b) :=
  hL.artinGaloisDef_482 k F P n a b ha hb

omit [MatrixLinearNs232 k F] in
theorem sum_mem_lem_1812 (P : Place k F) {m n : ℤ} {a : F} (ha : P.suppSumProdDef m a) (h : n ≤ m) : P.suppSumProdDef n a := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (le_trans h ha)

theorem artin_galois_eq_lem_1500 (hL : LinearRecurrenceNs64) (P : Place k F) (c : k) : P.suppSumProdDef 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [hL.val_fld_270 k F P c hc]

theorem core_arithmetic_eq_lem_7892 (hL : LinearRecurrenceNs64) (P : Place k F) {n : ℤ} (c : k) {a : F}
    (ha : P.suppSumProdDef n a) : P.suppSumProdDef n (algebraMap k F c * a) := by
  simpa using matrix_linear_le_lem_176 hL P (artin_galois_eq_lem_1500 hL P c) ha

theorem matrix_linear_eq_lem_9004 (hL : LinearRecurrenceNs64) (P : Place k F) {n : ℤ} {a : F} (ha : P.suppSumProdDef n a) :
    P.suppSumProdDef n (-a) := by
  have h := core_arithmetic_eq_lem_7892 hL P (-1) ha
  simpa using h

theorem matrix_linear_eq_lem_4472 (hL : LinearRecurrenceNs64) (P : Place k F) {n : ℤ} {a b : F} (ha : P.suppSumProdDef n a)
    (hb : P.suppSumProdDef n b) : P.suppSumProdDef n (a - b) := by
  rw [sub_eq_add_neg]
  exact matrix_linear_eq_lem_11100 hL P ha (matrix_linear_eq_lem_9004 hL P hb)

theorem sum_mem_lem_1008 (hL : LinearRecurrenceNs64) (P : Place k F) {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.suppSumProdDef n (f i)) : P.suppSumProdDef n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P.suppSumProdDef n) (fun _ _ ha hb => matrix_linear_eq_lem_11100 hL P ha hb) (Or.inl rfl) h

theorem schemes_curves_ne_zero_lem_128 (hL : LinearRecurrenceNs64) (P : Place k F) {t : F} (ht : P.suppSumProdDef 1 t) :
    1 + t ≠ 0 ∧ P.nat_deg_exists_lem (1 + t) = 0 := by
  have h1 : P.suppSumProdDef 0 (1 : F) := by simpa using artin_galois_eq_lem_1500 hL P (1 : k)
  have coeff_ne_zero_of_val_lem : 1 + t ≠ 0 := by
    intro h0
    have ht' : t = -1 := by linear_combination h0
    rcases ht with ht | ht
    · rw [ht] at ht'; exact one_ne_zero (neg_eq_zero.mp ht'.symm)
    · rw [ht', show (-1 : F) = algebraMap k F (-1) by simp,
        hL.val_fld_270 k F P (-1) (by simp)] at ht
      omega
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  have h0 : P.suppSumProdDef 0 (1 + t) := matrix_linear_eq_lem_11100 hL P h1 (sum_mem_lem_1812 P ht (by norm_num))
  rcases h0 with h0 | h0
  · exact absurd h0 coeff_ne_zero_of_val_lem
  by_contra hc
  have h2 : P.suppSumProdDef 1 (1 + t) := Or.inr (by omega)
  have h3 : P.suppSumProdDef 1 ((1 + t) - t) := matrix_linear_eq_lem_4472 hL P h2 ht
  simp only [add_sub_cancel_right] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [artin_galois_eq_zero_lem_10 hL] at h3; omega

theorem convex_measure_mem_lem_6 (hL : LinearRecurrenceNs64) (P : Place k F) {a : F} (ha : a ≠ 0) (h : P.nat_deg_exists_lem a = 0) :
    a⁻¹ ∈ P.R := by
  rw [mvpoly_poly_weighted_homog_iff_lem hL]
  right
  rw [artin_galois_eq_lem_9850 hL P ha, h]
  simp

theorem core_arithmetic_ne_lem_166 (hL : LinearRecurrenceNs64) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (c : k) :
    z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, artin_galois_eq_zero_lem_4] at hz; omega
  · rw [hL.val_fld_270 k F P c hc] at hz; omega

theorem core_arithmetic_mem_lem_152 (hL : LinearRecurrenceNs64) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (E : Derivation k F F) (hE : E z = 1) : ∀ f ∈ P.R, E f ∈ P.R := by
  have h := (hL.val_fld_568 k F P z (E.restrictScalars ℤ) 0 hz (by intro c; simp)).1
  intro f hf
  have := h.mpr (by simp [hE]) f hf
  simpa using this

theorem schemes_curves_prop_lem_312 (hL : LinearRecurrenceNs64) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (E : Derivation k F F) (hE : E z = 1) {g : F} (hg : P.suppSumProdDef 2 g) : P.suppSumProdDef 1 (E g) := by
  by_cases hg0 : g = 0
  · left; simp [hg0]
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; rw [artin_galois_eq_zero_lem_4] at hz; omega
  set h := g / z ^ 2 with hh
  have hgh : g = z ^ 2 * h := by rw [hh]; field_simp
  have infPlaceFinPlaceDiscrDef : h ∈ P.R := by
    rw [mvpoly_poly_weighted_homog_iff_lem hL]
    right
    rcases hg with hg | hg
    · exact absurd hg hg0
    rw [hh, div_eq_mul_inv, hL.val_eq_lem_308 k F P _ _ hg0 (inv_ne_zero (pow_ne_zero _ h_step_hyp_21172)),
      artin_galois_eq_lem_9850 hL P (pow_ne_zero _ h_step_hyp_21172), artin_galois_eq_lem_18 hL P h_step_hyp_21172, hz]
    push_cast
    omega
  have h_ideal_hyp_78 : E h ∈ P.R := core_arithmetic_mem_lem_152 hL P hz E hE h infPlaceFinPlaceDiscrDef
  have h_step_hyp_14096 : P.suppSumProdDef 1 z := Or.inr (le_of_eq hz.symm)
  have sumDef_264 : E g = z * (algebraMap k F 2 * h + z * E h) := by
    rw [hgh, E.leibniz, E.leibniz_pow, hE]
    simp only [smul_eq_mul, map_ofNat]
    ring
  rw [sumDef_264]
  have h1 : P.suppSumProdDef 0 (algebraMap k F 2 * h + z * E h) := by
    refine matrix_linear_eq_lem_11100 hL P (core_arithmetic_eq_lem_7892 hL P 2 ((mvpoly_poly_weighted_homog_iff_lem hL P h).mp infPlaceFinPlaceDiscrDef)) ?_
    simpa using matrix_linear_le_lem_176 hL P (sum_mem_lem_1812 P h_step_hyp_14096 (by norm_num)) ((mvpoly_poly_weighted_homog_iff_lem hL P _).mp h_ideal_hyp_78)
  simpa using matrix_linear_le_lem_176 hL P h_step_hyp_14096 h1

end Ord

section Lift

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F ArtinGaloisStruct462] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F ArtinGaloisStruct462 K]

theorem schemes_curves_eq_lem_2382 : Algebra.IsAlgebraic F ArtinGaloisStruct462 := by
  constructor
  intro x
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F

theorem submodule_mem_lem_4 (hS : SchemesCurvesStruct36) (h_mem_hyp_2840 : SmoothCurve.IsFunctionField F K₀)
    (hadj : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤) (y : K) :
    y ∈ Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) := by
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := schemes_curves_eq_lem_2382
  have hP := (hS.val_fld_90 F K₀ ArtinGaloisStruct462 K h_mem_hyp_2840 inferInstance hadj).1
  refine hP.out.inductionOn y ?_ ?_ ?_
  · intro m
    have : (IsScalarTower.toAlgHom F ArtinGaloisStruct462 K).toLinearMap m = m • (algebraMap K₀ K 1) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro s n hn
    rw [Algebra.smul_def]
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Submodule.subset_span ⟨s * t, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem polynomial_rings_eq_lem_5426 (W : ValuationSubring K₀) (hW : ∀ c : F, algebraMap F K₀ c ∈ W)
    (coeff_ne_zero_of_val_lem : W ≠ ⊤) : ∃ P : Place ArtinGaloisStruct462 K, P.R.comap (algebraMap K₀ K) = W := by
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := schemes_curves_eq_lem_2382
  set A := LocalSubring.map (algebraMap K₀ K) W.toLocalSubring with hA
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have h_mem_hyp_4012 : ∀ a ∈ W, algebraMap K₀ K a ∈ A.toSubring := by
    intro a ha
    rw [hA, LocalSubring.map_toSubring]
    exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have h_step_hyp_6472 : ∀ a ∈ W, algebraMap K₀ K a ∈ B := fun a ha => hle (h_mem_hyp_4012 a ha)
  have hcomap : B.comap (algebraMap K₀ K) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha => ?_, fun ha => h_step_hyp_6472 a ha⟩
    by_contra h_step_hyp_27878
    have ha0 : a ≠ 0 := by rintro rfl; exact h_step_hyp_27878 W.zero_mem
    have hinv : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left h_step_hyp_27878
    have hu : IsUnit (Subring.inclusion hle ⟨_, h_mem_hyp_4012 _ hinv⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K₀ K a, ha⟩ ?_
      apply Subtype.ext
      simp [Subring.inclusion, map_inv₀, ha0]
    have := hloc
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (isUnit_of_map_unit (Subring.inclusion hle) _ hu).exists_right_inv
    have hv1 := congrArg Subtype.val core_arithmetic_eq_lem_15176
    simp only [Subring.coe_mul, Subring.coe_one, map_inv₀] at hv1
    have hv' : (v : K) = algebraMap K₀ K a :=
      ((inv_mul_eq_one₀ (by simpa using ha0)).mp hv1).symm
    have h_det_lt_hyp_2 : (v : K) ∈ Subring.map (algebraMap K₀ K) W.toLocalSubring.toSubring := by
      have h2 := v.2
      simp only [hA, LocalSubring.map_toSubring] at h2
      exact h2
    obtain ⟨x, hx, hxv⟩ := Subring.mem_map.mp h_det_lt_hyp_2
    rw [hv'] at hxv
    have hxa : x = a := (algebraMap K₀ K).injective hxv
    subst hxa
    exact h_step_hyp_27878 hx
  have hF : ∀ c : F, algebraMap F K c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F K₀ K]; exact h_step_hyp_6472 _ (hW c)
  have hQ : ∀ c : ArtinGaloisStruct462, algebraMap ArtinGaloisStruct462 K c ∈ B := by
    intro c
    obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) c).isIntegral
    let g : F →+* B := (algebraMap F K).codRestrict B hF
    have hint : IsIntegral B (algebraMap ArtinGaloisStruct462 K c) := by
      refine ⟨p.map g, matrix_linear_eq_lem_7668.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hg : (algebraMap B K).comp g = (algebraMap ArtinGaloisStruct462 K).comp (algebraMap F ArtinGaloisStruct462) := by
        ext x
        simp [g, ← IsScalarTower.algebraMap_apply]
      rw [hg, ← Polynomial.hom_eval₂, hp, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  refine ⟨{ R := B, prop_fld_770 := hQ, ne_top := fun h => coeff_ne_zero_of_val_lem ?_ }, hcomap⟩
  rw [← hcomap, h]
  ext
  simp [ValuationSubring.mem_comap]

end Lift

section h_step_hyp_54756

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F ArtinGaloisStruct462] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F ArtinGaloisStruct462 K]

theorem witt_subspace_mem_of_submodule_lem [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (P : Place ArtinGaloisStruct462 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hy : ∀ Q : Place ArtinGaloisStruct462 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R)
    (L : IntermediateField F ArtinGaloisStruct462) [FiniteDimensional F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (k' : Fin n → K₀)
    (hrep : y = ∑ i, algebraMap ArtinGaloisStruct462 K (b i : ArtinGaloisStruct462) * algebraMap K₀ K (k' i)) :
    ∀ i, algebraMap K₀ K (k' i) ∈ P.R := by
  classical
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := schemes_curves_eq_lem_2382
  have : IsAlgClosure F ArtinGaloisStruct462 := IsAlgClosure.mk inferInstance inferInstance
  have : Normal F ArtinGaloisStruct462 := IsAlgClosure.normal F ArtinGaloisStruct462
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  let ψ : (L →ₐ[F] ArtinGaloisStruct462) → (K →ₐ[F] K) := fun τ =>
    Algebra.pushoutDesc K (IsScalarTower.toAlgHom F K₀ K)
      ((IsScalarTower.toAlgHom F ArtinGaloisStruct462 K).comp (τ.liftNormal ArtinGaloisStruct462)) (fun _ _ => mul_comm _ _)
  have h_step_hyp_53316 : ∀ τ a, ψ τ (algebraMap K₀ K a) = algebraMap K₀ K a := fun τ a => by
    simp [ψ, Algebra.pushoutDesc_left]
  have h_step_hyp_13780 : ∀ τ (c : ArtinGaloisStruct462),
      ψ τ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (τ.liftNormal ArtinGaloisStruct462 c) := by
    intro τ c
    simp [ψ, Algebra.pushoutDesc_right]
  have h_step_hyp_11716 : ∀ τ (c : L), ψ τ (algebraMap ArtinGaloisStruct462 K (c : ArtinGaloisStruct462)) = algebraMap ArtinGaloisStruct462 K (τ c) := by
    intro τ c
    rw [h_step_hyp_13780]
    congr 1
    have := τ.liftNormal_commutes ArtinGaloisStruct462 c
    simpa using this
  have hmem : ∀ τ, ψ τ y ∈ P.R := by
    intro τ
    have hcomp : ((ψ τ : K →+* K)).comp (algebraMap K₀ K) = algebraMap K₀ K := by
      ext a; exact h_step_hyp_53316 τ a
    let Q : Place ArtinGaloisStruct462 K :=
      { R := P.R.comap (ψ τ : K →+* K)
        prop_fld_770 := fun c => by
          rw [ValuationSubring.mem_comap]
          have := h_step_hyp_13780 τ c
          simp only [RingHom.coe_coe] at this ⊢
          rw [this]
          exact P.prop_fld_770 _
        ne_top := fun h => hW (by
          have h2 := congrArg (fun V => ValuationSubring.comap V (algebraMap K₀ K)) h
          simp only [ValuationSubring.comap_comap, hcomp] at h2
          rw [h2]
          ext
          simp [ValuationSubring.mem_comap]) }
    have hQ : Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) := by
      simp only [Q, ValuationSubring.comap_comap, hcomp]
    exact hy Q hQ
  have hψ : ∀ τ, ψ τ y = ∑ i, algebraMap ArtinGaloisStruct462 K (τ (b i)) * algebraMap K₀ K (k' i) := by
    intro τ
    rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, h_step_hyp_11716, h_step_hyp_53316]
  have hcard : Fintype.card (L →ₐ[F] ArtinGaloisStruct462) = n := by
    rw [AlgHom.card F L ArtinGaloisStruct462, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (L →ₐ[F] ArtinGaloisStruct462) := (Fintype.equivFinOfCardEq hcard).symm
  let M := Algebra.embeddingsMatrixReindex F ArtinGaloisStruct462 (⇑b) e
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F ArtinGaloisStruct462 (⇑b) e
    have hd := Algebra.discr_not_zero_of_basis F b
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact hd ((map_eq_zero_iff _ (algebraMap F ArtinGaloisStruct462).injective).mp h)
  let f := algebraMap ArtinGaloisStruct462 K
  let v : Fin n → K := fun i => algebraMap K₀ K (k' i)
  have core_arithmetic_eq_lem_15176 : Matrix.vecMul v (M.map f) = fun j => ψ (e j) y := by
    funext j
    rw [hψ]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, v, f,
      Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinv : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M diff_det_eq_of_matrix_lem_6,
      Matrix.map_one f (map_zero f) (map_one f)]
  have matrix_linear_eq_lem_4296 : v = Matrix.vecMul (Matrix.vecMul v (M.map f)) ((M⁻¹).map f) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  change v i ∈ P.R
  rw [matrix_linear_eq_lem_4296, core_arithmetic_eq_lem_15176]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact sum_mem fun j _ => mul_mem (hmem (e j)) (P.prop_fld_770 _)

theorem core_arithmetic_exists_of_abs_lem [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (P : Place ArtinGaloisStruct462 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hs : y ∈ Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)))
    (hy : ∀ Q : Place ArtinGaloisStruct462 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R) :
    ∃ (n : ℕ) (β : Fin n → ArtinGaloisStruct462) (k' : Fin n → K₀), (∀ i, algebraMap K₀ K (k' i) ∈ P.R) ∧
      y = ∑ i, algebraMap ArtinGaloisStruct462 K (β i) * algebraMap K₀ K (k' i) := by
  classical
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := schemes_curves_eq_lem_2382
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let L := IntermediateField.adjoin F (c.frange : Set ArtinGaloisStruct462)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have prop_fld_2202 : ∀ j, c j ∈ L := by
    intro j
    by_cases h0 : c j = 0
    · rw [h0]; exact L.zero_mem
    · exact IntermediateField.subset_adjoin F _ (Finsupp.mem_frange.mpr ⟨h0, j, rfl⟩)
  let b := Module.finBasis F L
  let r : K₀ → Fin (Module.finrank F L) → F := fun j => b.repr ⟨c j, prop_fld_2202 j⟩
  let k' : Fin (Module.finrank F L) → K₀ :=
    fun i => ∑ j ∈ c.support, algebraMap F K₀ (r j i) * j
  have hcj : ∀ j, c j = ∑ i, r j i • (b i : ArtinGaloisStruct462) := by
    intro j
    have := congrArg (fun x : L => (x : ArtinGaloisStruct462)) (b.sum_repr ⟨c j, prop_fld_2202 j⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  have hrep : y = ∑ i, algebraMap ArtinGaloisStruct462 K (b i : ArtinGaloisStruct462) * algebraMap K₀ K (k' i) := by
    rw [← hc, Finsupp.sum]
    simp only [k', map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hcj j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K,
      IsScalarTower.algebraMap_apply F K₀ K]
    ring
  exact ⟨_, fun i => (b i : ArtinGaloisStruct462), k', witt_subspace_mem_of_submodule_lem P hW y hy L b k' hrep, hrep⟩

variable [MatrixLinearNs232 ArtinGaloisStruct462 K]

theorem schemes_curves_ne_lem_20 (hL : LinearRecurrenceNs64) (X : Frame ArtinGaloisStruct462 K)
    (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : Place ArtinGaloisStruct462 K) :
    ∃ Q : Place ArtinGaloisStruct462 K, Q.R.comap (algebraMap K₀ K) ≠ P.R.comap (algebraMap K₀ K) := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hnc : ∀ c : ArtinGaloisStruct462, X.x ≠ algebraMap ArtinGaloisStruct462 K c := by
    intro c hc
    have := X.hD
    rw [hc, X.D.map_algebraMap] at this
    exact zero_ne_one this
  obtain ⟨g₀, h_step_hyp_37016, h_step_hyp_17806⟩ : ∃ g₀ : K₀, algebraMap K₀ K g₀ ∈ P.R ∧
      ∀ c : ArtinGaloisStruct462, algebraMap K₀ K g₀ ≠ algebraMap ArtinGaloisStruct462 K c := by
    by_cases hxP : X.x ∈ P.R
    · exact ⟨x₀, by rw [hx₀]; exact hxP, by rw [hx₀]; exact hnc⟩
    · refine ⟨x₀⁻¹, ?_, ?_⟩
      · rw [map_inv₀, hx₀]; exact (P.R.mem_or_inv_mem X.x).resolve_left hxP
      · intro c hc
        rw [map_inv₀, hx₀] at hc
        apply hnc c⁻¹
        rw [map_inv₀, ← hc, inv_inv]
  have hno : ¬ ∀ Q : Place ArtinGaloisStruct462 K, Q.suppSumProdDef 0 (algebraMap K₀ K g₀) := by
    intro h
    obtain ⟨c, hc⟩ := hL.val_fld_4084 ArtinGaloisStruct462 K _ h
    exact h_step_hyp_17806 c hc
  push Not at hno
  obtain ⟨Q, hQ⟩ := hno
  refine ⟨Q, fun h => hQ ?_⟩
  rw [← mvpoly_poly_weighted_homog_iff_lem hL]
  have hg : g₀ ∈ P.R.comap (algebraMap K₀ K) := h_step_hyp_37016
  rw [← h] at hg
  exact hg

theorem artin_galois_ne_zero_lem [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (hL : LinearRecurrenceNs64)
    (h_mem_hyp_2074 : ∀ y : K, y ∈ Submodule.span ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)))
    (X : Frame ArtinGaloisStruct462 K) (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : Place ArtinGaloisStruct462 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) {z : K} (hz : P.nat_deg_exists_lem z = 1)
    (E : Derivation ArtinGaloisStruct462 K K) (hE : E z = 1) :
    ∃ z₁ : K₀, algebraMap K₀ K z₁ ∈ P.R ∧ E (algebraMap K₀ K z₁) ≠ 0 ∧
      P.nat_deg_exists_lem (E (algebraMap K₀ K z₁)) = 0 := by
  classical
  obtain ⟨Q₀, h_step_hyp_43780⟩ := schemes_curves_ne_lem_20 hL X hx P
  have hQP : Q₀ ∉ ({P} : Finset (Place ArtinGaloisStruct462 K)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact h_step_hyp_43780 rfl
  obtain ⟨y, h_step_hyp_56252, h_step_hyp_55972⟩ := hL.val_fld_5480 ArtinGaloisStruct462 K {P} Q₀ (fun _ => z) (fun _ => 2) hQP
  have hyz : P.suppSumProdDef 2 (y - z) := h_step_hyp_56252 P (Finset.mem_singleton_self P)
  have h_mem_hyp_2100 : z ∈ P.R := by rw [mvpoly_poly_weighted_homog_iff_lem hL]; right; rw [hz]; norm_num
  have hy : ∀ Q : Place ArtinGaloisStruct462 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R := by
    intro Q hQ
    by_cases h_ideal_prime_le_hyp_4 : Q = P
    · rw [h_ideal_prime_le_hyp_4]
      have h_step_hyp_19990 : y = z + (y - z) := by ring
      rw [h_step_hyp_19990]
      exact add_mem h_mem_hyp_2100 ((mvpoly_poly_weighted_homog_iff_lem hL _ _).mpr (sum_mem_lem_1812 P hyz (by norm_num)))
    · rw [mvpoly_poly_weighted_homog_iff_lem hL]
      refine h_step_hyp_55972 Q (by simpa using h_ideal_prime_le_hyp_4) ?_
      rintro rfl
      exact h_step_hyp_43780 hQ
  obtain ⟨n, β, k', hk', hrep⟩ := core_arithmetic_exists_of_abs_lem (F := F) P hW y (h_mem_hyp_2074 y) hy
  have h_step_hyp_35504 : E y = 1 + E (y - z) := by rw [map_sub, hE]; ring
  obtain ⟨coeff_ne_zero_of_val_lem, h_step_hyp_30152⟩ := schemes_curves_ne_zero_lem_128 hL P (schemes_curves_prop_lem_312 hL P hz E hE hyz)
  rw [← h_step_hyp_35504] at coeff_ne_zero_of_val_lem h_step_hyp_30152
  by_contra hcon
  push Not at hcon
  have core_arithmetic_eq_lem_7230 : ∀ i, P.suppSumProdDef 1 (E (algebraMap K₀ K (k' i))) := by
    intro i
    have h0 : P.suppSumProdDef 0 (E (algebraMap K₀ K (k' i))) :=
      (mvpoly_poly_weighted_homog_iff_lem hL _ _).mp (core_arithmetic_mem_lem_152 hL P hz E hE _ (hk' i))
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · by_cases h_step_hyp_21172 : E (algebraMap K₀ K (k' i)) = 0
      · exact Or.inl h_step_hyp_21172
      · right
        have := hcon (k' i) (hk' i) h_step_hyp_21172
        omega
  have IsSumExistsPred28 : P.suppSumProdDef 1 (E y) := by
    rw [hrep, map_sum]
    refine sum_mem_lem_1008 hL P _ _ fun i _ => ?_
    rw [E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    exact core_arithmetic_eq_lem_7892 hL P _ (core_arithmetic_eq_lem_7230 i)
  rcases IsSumExistsPred28 with h | h
  · exact coeff_ne_zero_of_val_lem h
  · omega

theorem ideal_exists_of_prime_lem (hL : LinearRecurrenceNs64) (hS : SchemesCurvesStruct36) (h_mem_hyp_2840 : SmoothCurve.IsFunctionField F K₀)
    (X : Frame ArtinGaloisStruct462 K) (d : Derivation F K₀ K₀)
    (hadj : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤)
    (hx : X.x ∈ Set.range (algebraMap K₀ K))
    (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) (w : ℕ) (φ : K₀) :
    MatrixLinearNs2330 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 := by
  classical
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := schemes_curves_eq_lem_2382
  have hP := (hS.val_fld_90 F K₀ ArtinGaloisStruct462 K h_mem_hyp_2840 inferInstance hadj).1
  have h_mem_hyp_2074 := submodule_mem_lem_4 hS h_mem_hyp_2840 hadj
  have h_iff_hyp_94 : algebraMap K₀ K φ ∈ X.R w 0 ↔ ∀ P : Place ArtinGaloisStruct462 K, ∀ z : K, P.nat_deg_exists_lem z = 1 →
      P.suppSumProdDef ((w : ℤ) * P.nat_deg_exists_lem (X.D z)) (algebraMap K₀ K φ) := by
    rw [Frame.R, hL.val_fld_2362 ArtinGaloisStruct462 K]
    constructor
    · intro h P z hz
      have := h P
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.val_fld_2682 ArtinGaloisStruct462 K X P z hz] at this
      simpa using this
    · intro h P
      obtain ⟨z, hz⟩ := hL.val_fld_3306 ArtinGaloisStruct462 K P
      have := h P z hz
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.val_fld_2682 ArtinGaloisStruct462 K X P z hz]
      simpa using this
  rw [h_iff_hyp_94]
  have h_step_hyp_10822 : ∀ (P : Place ArtinGaloisStruct462 K) (z : K), P.nat_deg_exists_lem z = 1 → ∃ E : Derivation ArtinGaloisStruct462 K K,
      E z = 1 ∧ (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 := by
    intro P z hz
    obtain ⟨E, hE⟩ := hL.val_fld_2444 ArtinGaloisStruct462 K z (core_arithmetic_ne_lem_166 hL P hz)
    have h1 := hL.val_fld_2134 ArtinGaloisStruct462 K E X.D z hE
    have hDE : ∀ f, X.D f = X.D z * E f := fun f => by
      have := DFunLike.congr_fun h1 f
      simpa using this
    refine ⟨E, hE, hDE, fun h0 => ?_⟩
    have h2 := X.hD
    rw [hDE, h0, zero_mul] at h2
    exact zero_ne_one h2
  constructor
  · intro hreg P z hz
    obtain ⟨E, hE, hDE, hDz⟩ := h_step_hyp_10822 P z hz
    obtain ⟨z₁, hz₁, c, hc, hφ⟩ := hreg (P.R.comap (algebraMap K₀ K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K]
      exact P.prop_fld_770 _)
    rw [ValuationSubring.mem_comap] at hz₁ hc
    have sumDef_264 : algebraMap K₀ K φ =
        X.D z ^ w * (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) := by
      rw [hφ, map_mul, map_pow, ← hD, hDE]; ring
    rw [sumDef_264]
    have h2 : P.suppSumProdDef 0 (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) :=
      (mvpoly_poly_weighted_homog_iff_lem hL _ _).mp (mul_mem hc (P.R.pow_mem (core_arithmetic_mem_lem_152 hL P hz E hE _ hz₁) _))
    have h1 : P.suppSumProdDef ((w : ℤ) * P.nat_deg_exists_lem (X.D z)) (X.D z ^ w) := Or.inr (by rw [artin_galois_eq_lem_18 hL P hDz])
    simpa using matrix_linear_le_lem_176 hL P h1 h2
  · intro h W hW
    by_cases h_prod_eq_hyp_8 : W = ⊤
    · obtain ⟨x₀, hx₀⟩ := hx
      have core_arithmetic_eq_lem_3242 : d x₀ = 1 := by
        apply (algebraMap K₀ K).injective
        rw [← hD, hx₀, X.hD, map_one]
      refine ⟨x₀, by rw [h_prod_eq_hyp_8]; exact ValuationSubring.mem_top _, φ,
        by rw [h_prod_eq_hyp_8]; exact ValuationSubring.mem_top _, by rw [core_arithmetic_eq_lem_3242]; simp⟩
    obtain ⟨P, h_step_hyp_48220⟩ := polynomial_rings_eq_lem_5426 (K := K) W hW h_prod_eq_hyp_8
    obtain ⟨z, hz⟩ := hL.val_fld_3306 ArtinGaloisStruct462 K P
    obtain ⟨E, hE, hDE, hDz⟩ := h_step_hyp_10822 P z hz
    obtain ⟨z₁, hz₁, h_step_hyp_4904, h_step_hyp_42890⟩ :=
      artin_galois_ne_zero_lem (F := F) hL h_mem_hyp_2074 X hx P (by rw [h_step_hyp_48220]; exact h_prod_eq_hyp_8) hz E hE
    have h_norm_lt_hyp_44 : algebraMap K₀ K (d z₁) = X.D z * E (algebraMap K₀ K z₁) := by rw [← hD, hDE]
    have h_ne_zero_hyp_1456 : d z₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_norm_lt_hyp_44
      exact mul_ne_zero hDz h_step_hyp_4904 h_norm_lt_hyp_44.symm
    refine ⟨z₁, by rw [← h_step_hyp_48220]; exact hz₁, φ / d z₁ ^ w, ?_,
      (div_mul_cancel₀ φ (pow_ne_zero w h_ne_zero_hyp_1456)).symm⟩
    have h1 : algebraMap K₀ K φ / X.D z ^ w ∈ P.R := by
      rw [mvpoly_poly_weighted_homog_iff_lem hL]
      by_cases h_ne_zero_hyp_34 : algebraMap K₀ K φ = 0
      · left; rw [h_ne_zero_hyp_34, zero_div]
      rcases h P z hz with h0 | h0
      · exact absurd h0 h_ne_zero_hyp_34
      right
      rw [div_eq_mul_inv, hL.val_eq_lem_308 ArtinGaloisStruct462 K P _ _ h_ne_zero_hyp_34 (inv_ne_zero (pow_ne_zero _ hDz)),
        artin_galois_eq_lem_9850 hL P (pow_ne_zero _ hDz), artin_galois_eq_lem_18 hL P hDz]
      linarith
    have h2 : (E (algebraMap K₀ K z₁))⁻¹ ^ w ∈ P.R := P.R.pow_mem (convex_measure_mem_lem_6 hL P h_step_hyp_4904 h_step_hyp_42890) _
    have h3 : algebraMap K₀ K (φ / d z₁ ^ w) =
        (algebraMap K₀ K φ / X.D z ^ w) * (E (algebraMap K₀ K z₁))⁻¹ ^ w := by
      rw [map_div₀, map_pow, h_norm_lt_hyp_44, mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ w)]
    rw [← h_step_hyp_48220, ValuationSubring.mem_comap, h3]
    exact mul_mem h1 h2

end h_step_hyp_54756

end SchemesCurvesOrdNs

theorem SchemesCurvesOrdNs : IsSchemesCurvesEqPred388 := by
  intro hL hS F K₀ _ _ _ _ h_mem_hyp_2840 K _ _ _ _ _ _ _ _ X d hadj hx hD w φ
  exact SchemesCurvesOrdNs.ideal_exists_of_prime_lem hL hS h_mem_hyp_2840 X d hadj hx hD w φ

end Arithmetic2.Parshin.Scheme
