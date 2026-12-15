module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Arithmetic2.WittSubspaceWeightNs10.Loc

open Polynomial NumberField Arithmetic2.WittSubspaceWeightNs10.Core

theorem artin_galois_eq_lem_4660 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (mvpolyPolyDef_454 c t) = mvpolyPolyDef_454 c fun l => (t l : L) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_454]) fun i => ?_
  cases i <;> simp [mvpolyPolyDef_454, eq_ratCast]

theorem mvpoly_poly_eq_lem_1574 {γ σ ν ζ φ S : Type} [CommRing S] {δ : ℕ} (c : γ → ℤ)
    (x : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → S) :
    (mvpolyPolyDef_454 c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map id (core_arithmetic_eq_lem_15082 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      mvpolyPolyDef_454 c (x ∘ core_arithmetic_eq_lem_15082) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_454]) fun i => ?_
  cases i <;> simp [mvpolyPolyDef_454, core_arithmetic_eq_lem_15082]

theorem coeff_prop_of_deg_sum_lem {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {p : R[X]} {n : ℕ}
    (hp : p.degree < n) (x : S) : p.eval₂ f x = ∑ k : Fin n, f (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' f ((natDegree_lt_iff_degree_lt h0).2 hp) x,
      Fin.sum_univ_eq_sum_range (fun k => f (p.coeff k) * x ^ k) n]

def IsCoeffAbsPropPred {ζ : Type} {δ : ℕ} (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : IsArtinGaloisLtPred22 ζ δ → ℚ
  | .inl (i, j, k) => if j = 0 then (θ i).coeff k else (e' i).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => if j = 0 then vp else β

structure PolynomialRingsAgreeNs {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : ArtinGaloisNs950 B η ζ) (χ : B →+* R)
    (𝒞' : ArtinGaloisNs950 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  witt_subspace_eq_lem_2366 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).map χ = (𝒞'.witt_subspace_eq_lem_2366 i).map χ'
  be : ∀ x, 𝒞.be.eval₂ χ x = 𝒞'.be.eval₂ χ' x
  e : ∀ x, 𝒞.e.eval₂ χ x = 𝒞'.e.eval₂ χ' x
  y : ∀ j x, (𝒞.y j).eval₂ χ x = (𝒞'.y j).eval₂ χ' x
  mvpolyPolyDef_720 : ∀ i x, (𝒞.mvpolyPolyDef_720 i).eval₂ χ x = (𝒞'.mvpolyPolyDef_720 i).eval₂ χ' x
  submoduleDef_176 : ∀ i x, (𝒞.submoduleDef_176 i).eval₂ χ x = (𝒞'.submoduleDef_176 i).eval₂ χ' x
  θ : ∀ i x, (𝒞.θ i).eval₂ χ x = (𝒞'.θ i).eval₂ χ' x
  e' : ∀ i x, (𝒞.e' i).eval₂ χ x = (𝒞'.e' i).eval₂ χ' x

section Agree

variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : ArtinGaloisNs950 B η ζ} {χ : B →+* R} {𝒞' : ArtinGaloisNs950 B' η ζ} {χ' : B' →+* R}

def PolynomialRingsAgreeNs.prod_mem_of_submodule_lem_12 (h : PolynomialRingsAgreeNs 𝒞 χ 𝒞' χ') (S : 𝒞'.ConvexMeasureNs1308 χ' A E) : 𝒞.ConvexMeasureNs1308 χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  prod_mem_of_submodule_lem_12 := ⟨h.W.trans S.prod_mem_of_submodule_lem_12.1, fun i => (h.witt_subspace_eq_lem_2366 i).trans (S.prod_mem_of_submodule_lem_12.2 i)⟩
  mvpolyPolyDef_720 := fun i a => (h.mvpolyPolyDef_720 i _).trans (S.mvpolyPolyDef_720 i a)

theorem PolynomialRingsAgreeNs.polynomial_rings_iff_lem_112 (h : PolynomialRingsAgreeNs 𝒞 χ 𝒞' χ') (S : 𝒞'.ConvexMeasureNs1308 χ' A E) (T : AbelianHeightsNs136 R η ζ A E) :
    (h.prod_mem_of_submodule_lem_12 S).MatrixLinearNs364 T ↔ S.MatrixLinearNs364 T := by
  simp only [ArtinGaloisNs950.ConvexMeasureNs1308.MatrixLinearNs364, PolynomialRingsAgreeNs.prod_mem_of_submodule_lem_12, h.D, h.vp, h.β, h.be, h.e, h.y, h.θ, h.e', h.submoduleDef_176]

theorem PolynomialRingsAgreeNs.prime_iff_lem_2 (h : PolynomialRingsAgreeNs 𝒞 χ 𝒞' χ') (S : 𝒞'.ConvexMeasureNs1308 χ' A E) (k₂ : ℕ) :
    (h.prod_mem_of_submodule_lem_12 S).GeneralPosition k₂ ↔ S.GeneralPosition k₂ := by
  simp only [ArtinGaloisNs950.ConvexMeasureNs1308.GeneralPosition, PolynomialRingsAgreeNs.prod_mem_of_submodule_lem_12, h.D, h.vp, h.β, h.e, h.θ, h.e']

end Agree

theorem artin_galois_eq_of_mvpoly_poly_lem_292 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (mvpolyPolyDef_454 c t)).eval₂ (algebraMap ℚ L) x = P.eval₂ (mvpolyPolyDef_454 c fun l => (t l : L)) x := by
  rw [eval₂_map, artin_galois_eq_lem_4660]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_208 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ((mvpolyPolyDef_454 c t P : ℚ) : L) = mvpolyPolyDef_454 c (fun l => (t l : L)) P := by
  rw [← artin_galois_eq_lem_4660 c t, RingHom.comp_apply, eq_ratCast]

theorem polynomial_rings_eq_of_deg_lem_14 {γ σ ν η ζ φ L : Type} [Field L] [NumberField L] (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ)
    (δ : ℕ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ)
    (hθ : ∀ i, (θ i).degree < δ) (matrix_linear_eq_zero_lem_1192 : ∀ i, (e' i).degree < δ) (he : e.degree < δ)
    (t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ) (tensorLiouvilleDef_128 : t' ∘ core_arithmetic_eq_lem_15082 = t) (h_eq_hyp_5580 : ∀ v, t' (artinGaloisDef_450 none v) = IsCoeffAbsPropPred θ e' e vp β v) :
    PolynomialRingsAgreeNs (mvpolyPolyDef_878 𝒜 δ none) (mvpolyPolyDef_454 c fun l => (t' l : L)) ((artinGaloisDef_318 𝒜 𝒜.inf c t).artinGaloisDef_14 θ e' e vp β)
      (algebraMap ℚ L) := by
  have hχ : (mvpolyPolyDef_454 c fun l => (t' l : L)).comp
      (MvPolynomial.rename (R := ℤ) (Sum.map id (core_arithmetic_eq_lem_15082 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (mvpolyPolyDef_454 c t) := by
    rw [mvpoly_poly_eq_lem_1574, artin_galois_eq_lem_4660, ← tensorLiouvilleDef_128]
    rfl
  have hV : ∀ v, (mvpolyPolyDef_454 c fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (artinGaloisDef_450 none v))) =
      algebraMap ℚ L (IsCoeffAbsPropPred θ e' e vp β v) := by
    intro v
    simp [mvpolyPolyDef_454, h_eq_hyp_5580, eq_ratCast]
  have hsum : ∀ (p : ℚ[X]), p.degree < δ → ∀ (V : Fin δ → IsArtinGaloisLtPred22 ζ δ),
      (∀ k, IsCoeffAbsPropPred θ e' e vp β (V k) = p.coeff k) → ∀ x : L,
      (∑ k : Fin δ, C (MvPolynomial.X (R := ℤ) (Sum.inr (artinGaloisDef_450 (σ := σ) (ν := ν) none (V k)) : γ ⊕ _)) *
        X ^ (k : ℕ)).eval₂ (mvpolyPolyDef_454 c fun l => (t' l : L)) x = p.eval₂ (algebraMap ℚ L) x := by
    intro p hp V h_step_hyp_34172 x
    rw [coeff_prop_of_deg_sum_lem _ hp x, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hV, h_step_hyp_34172]
  simp only [mvpolyPolyDef_878, artinGaloisDef_318, ArtinGaloisNs950.artinGaloisDef_14, Option.getD_none]
  refine ⟨RingHom.congr_fun hχ 𝒜.D, by simpa [IsCoeffAbsPropPred] using hV (.inr (.inr 0)),
    by simpa [IsCoeffAbsPropPred] using hV (.inr (.inr 1)), ?_, fun i => ?_, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum e he (fun k => .inr (.inl k)) (fun k => by simp [IsCoeffAbsPropPred]) x
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum (θ i) (hθ i) (fun k => .inl (i, 0, k)) (fun k => by simp [IsCoeffAbsPropPred]) x
  · exact hsum (e' i) (matrix_linear_eq_zero_lem_1192 i) (fun k => .inl (i, 1, k)) (fun k => by simp [IsCoeffAbsPropPred]) x

theorem convex_measure_lt_lem_60 : IsCoreArithmeticEqPred1446 := by
  intro h_step_hyp_62958 convexMeasureDef_844 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N D' b hk₂ h_step_hyp_21358
  obtain ⟨sum_eq_lem_1098, core_arithmetic_eq_lem_4516⟩ := h_step_hyp_62958 γ σ ν η ζ φ 𝒜 δ k 𝒜.inf
  obtain ⟨cN, h_le_hyp_2026⟩ := convexMeasureDef_844 δ k₁ k₂ (Fintype.card η + Fintype.card ζ) hk₂
  refine ⟨cN * (sum_eq_lem_1098 + 1), ?_⟩
  intro J c t L _ _ _ ϑ τ h matrix_linear_exists_lem_288 hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := core_arithmetic_eq_lem_4516 J c t L ϑ matrix_linear_exists_lem_288
  obtain ⟨h_step_hyp_36900, h_step_hyp_35584, h_step_hyp_24756⟩ := hτ τ
  have matrix_eq_zero_lem_168 : 1 ≤ J := matrix_linear_exists_lem_288.size.1
  have hD : (artinGaloisDef_318 𝒜 𝒜.inf c t).D ≠ 0 := matrix_linear_exists_lem_288.conjecture_proved_entry.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.convexMeasureDef_152 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.mvpolyPolyDef_720 i a₀, hΘ]
    exact artin_galois_eq_of_mvpoly_poly_lem_292 c t _ ϑ
  have zmodDef_48 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (mvpolyPolyDef_454 c t)) / (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L) =
        zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) x P / mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact artin_galois_eq_of_mvpoly_poly_lem_292 c t P x) (polynomial_rings_eq_of_mvpoly_poly_lem_208 c t 𝒜.D)
  have mvpolyPolyDef_1426 : ∀ j, ‖τ (aeval (S.Θ a₀) ((artinGaloisDef_318 𝒜 𝒜.inf c t).y j) / (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (zmodDef_48 _ ϑ)).le.trans (hy j)
  have zmodZmodDef_140 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((artinGaloisDef_318 𝒜 𝒜.inf c t).submoduleDef_176 i) /
      (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (zmodDef_48 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (artinGaloisDef_318 𝒜 𝒜.inf c t).be / (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf := by
    rw [hΘ]; exact zmodDef_48 _ ϑ
  obtain ⟨θ, e', e, vp, β, h_step_hyp_12804, h_step_hyp_20206, h_eq_hyp_862, hβ⟩ :=
    h_le_hyp_2026 L η ζ A E (artinGaloisDef_318 𝒜 𝒜.inf c t) S a₀ τ (sum_eq_lem_1098 * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh h_step_hyp_36900 h_step_hyp_35584 h_step_hyp_24756 mvpolyPolyDef_1426 zmodZmodDef_140
  have IsPolyCoeffNatDegLePred6 : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (h_step_hyp_12804.1 p hp).1
  have key : (cN : ℝ) * (sum_eq_lem_1098 * J + 1) ≤ ((cN * (sum_eq_lem_1098 + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg sum_eq_lem_1098 : (0 : ℝ) ≤ sum_eq_lem_1098)]
  have h_ne_zero_hyp_1696 : β ≠ 0 := fun h0 => h_step_hyp_20206.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨IsCoeffAbsPropPred θ e' e vp β, fun v => ?_, by simpa [IsCoeffAbsPropPred] using h_ne_zero_hyp_1696, ?_, fun t' tensorLiouvilleDef_128 h_eq_hyp_5580 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [IsCoeffAbsPropPred]
      split_ifs
      · exact ((h_step_hyp_12804.1 (θ i) (by simp)).2 l).trans key
      · exact ((h_step_hyp_12804.1 (e' i) (by simp)).2 l).trans key
    · exact ((h_step_hyp_12804.1 e (by simp)).2 l).trans key
    · simp only [IsCoeffAbsPropPred]
      split_ifs
      · exact h_step_hyp_12804.2.1.trans key
      · exact h_step_hyp_12804.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [IsCoeffAbsPropPred] using this
  · have h_le_hyp_8424 := polynomial_rings_eq_of_deg_lem_14 (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => IsPolyCoeffNatDegLePred6 _ (by simp)) (fun i => IsPolyCoeffNatDegLePred6 _ (by simp)) (IsPolyCoeffNatDegLePred6 _ (by simp)) t' tensorLiouvilleDef_128 h_eq_hyp_5580
    obtain ⟨-, hCS⟩ := h_step_hyp_21358 L (mvpolyPolyDef_454 c fun l => (t' l : L))
    obtain ⟨h_step_hyp_3032, hunit⟩ := hCS A E (h_le_hyp_8424.prod_mem_of_submodule_lem_12 (S.artinGaloisDef_14 θ e' e vp β))
    have h_step_hyp_22186 : mvpolyPolyDef_454 c (fun l => (t' l : L)) D' ≠ 0 := h_step_hyp_3032 ((h_le_hyp_8424.prime_iff_lem_2 _ k₂).2 h_step_hyp_20206)
    refine ⟨fun h0 => h_step_hyp_22186 (by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_208, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, h_eq_hyp_5914, h_step_hyp_7150, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 h_step_hyp_22186)
    have h_mem_hyp_1330 : r a ∈ T.forms := hrange ▸ Set.mem_range_self a
    have hb := h_eq_hyp_862 T ((h_le_hyp_8424.polynomial_rings_iff_lem_112 _ T).1 h_eq_hyp_5914) h_step_hyp_7150 (r a) h_mem_hyp_1330
    have hra : ((mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, polynomial_rings_eq_of_mvpoly_poly_lem_208, polynomial_rings_eq_of_mvpoly_poly_lem_208, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ h_step_hyp_22186)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg sum_eq_lem_1098 : (0 : ℝ) ≤ sum_eq_lem_1098)]

end Arithmetic2.WittSubspaceWeightNs10.Loc
