import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRingsNs1378Part2

section

open MvPolynomial
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

abbrev WittSubspaceStruct322 (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

def polyDef_68 : MvPolynomial σ K →ₐ[K] MvPolynomial φ (WittSubspaceStruct322 f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

theorem matrix_linear_mem_lem_1846 (v : φ) : polyDef_68 f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [polyDef_68, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

private theorem matrix_linear_prop_lem_1408 {s : σ} (h : s ∉ Set.range f) :
    polyDef_68 f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _
        (X ⟨s, h⟩)) := by
  rw [polyDef_68, aeval_X, dite_eq_right h]

private theorem mvpoly_poly_eq_lem_600 (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (WittSubspaceStruct322 f K) (C r) =
      algebraMap K (WittSubspaceStruct322 f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (WittSubspaceStruct322 f K),
    MvPolynomial.algebraMap_eq]

private def mvpolyPolyDef_438 :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h :
    s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

private def mvpolyPolyDef_842 :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

private theorem matrix_linear_eq_of_mvpoly_poly_lem_526 (p : MvPolynomial σ K) :
    mvpolyPolyDef_842 f (mvpolyPolyDef_438 f p) = p := by
  have key : (mvpolyPolyDef_842 f).comp (mvpolyPolyDef_438 f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyDef_438, mvpolyPolyDef_842, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          mvpolyPolyDef_438, aeval_X, dite_eq_left h, mvpolyPolyDef_842, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [mvpolyPolyDef_438, aeval_X, dite_eq_right h, mvpolyPolyDef_842]
  exact DFunLike.congr_fun key p

private theorem mvpoly_poly_eq_lem_740 (p : MvPolynomial σ K) :
    polyDef_68 f p = MvPolynomial.map (algebraMap _ (WittSubspaceStruct322 f K)) (mvpolyPolyDef_438 f p) := by
  have key : (polyDef_68 f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (WittSubspaceStruct322 f K))).comp (mvpolyPolyDef_438 f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, mvpoly_poly_eq_lem_600]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [polyDef_68, mvpolyPolyDef_438, aeval_X, dite_eq_left h]
      · simp [polyDef_68, mvpolyPolyDef_438, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

theorem inj_eq_lem_152 : Function.Injective (polyDef_68 f (K := K)) := by
  intro p q h
  rw [mvpoly_poly_eq_lem_740, mvpoly_poly_eq_lem_740] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (WittSubspaceStruct322 f K)) h
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_526 f p, ← matrix_linear_eq_of_mvpoly_poly_lem_526 f q, h']

private theorem matrix_linear_eq_of_mvpoly_poly_lem_468 (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    polyDef_68 f (rename Subtype.val q) = C (algebraMap _ (WittSubspaceStruct322 f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polyDef_68, MvPolynomial.algebraMap_eq, mvpoly_poly_eq_lem_600]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, matrix_linear_prop_lem_1408 f s.2]

theorem matrix_linear_prop_of_mvpoly_poly_lem_308 {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (polyDef_68 f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (WittSubspaceStruct322 f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (WittSubspaceStruct322 f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [matrix_linear_eq_of_mvpoly_poly_lem_468 f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

def mvpolyPolyMvpolyDef_96 (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (WittSubspaceStruct322 f K) →ₐ[WittSubspaceStruct322 f K] MvPolynomial φ
        (MvPolynomial φ (WittSubspaceStruct322 f K)) :=
  aeval fun v => MvPolynomial.map (polyDef_68 f (K := K)).toRingHom (τ (X (f v)))

theorem mvpoly_poly_eq_lem_134 (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    mvpolyPolyMvpolyDef_96 f τ (polyDef_68 f Q) = MvPolynomial.map (polyDef_68 f (K := K)).toRingHom (τ Q) := by
  have key : (mvpolyPolyMvpolyDef_96 f τ).toRingHom.comp (polyDef_68 f (K := K)).toRingHom =
      (MvPolynomial.map (polyDef_68 f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, mvpolyPolyMvpolyDef_96, polyDef_68]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [matrix_linear_mem_lem_1846, mvpolyPolyMvpolyDef_96]
      · simp [matrix_linear_prop_lem_1408 f h, mvpolyPolyMvpolyDef_96, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

def mvpolyPolyDef_932 : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ
    (Polynomial (MvPolynomial φ (WittSubspaceStruct322 f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (polyDef_68 f (K := K)).toRingHom)

private theorem poly_exists_lem_28 {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

private theorem mvpoly_poly_exists_lem_100 {ι A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a =
        MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

private theorem ideal_exists_lem_50 {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

private abbrev IsMvpolyPolyExistsPred236 (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

private theorem matrix_linear_exists_of_mvpoly_poly_lem_82 (y : MvPolynomial φ (WittSubspaceStruct322 f K)) :
    ∃ d ∈ IsMvpolyPolyExistsPred236 f K, ∃ x, (polyDef_68 f (K := K)).toRingHom x =
        (polyDef_68 f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [matrix_linear_eq_of_mvpoly_poly_lem_468, matrix_linear_eq_of_mvpoly_poly_lem_468, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, matrix_linear_mem_lem_1846, mul_assoc]⟩

theorem mvpoly_poly_ideal_ne_zero_lem
    (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (WittSubspaceStruct322 f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (WittSubspaceStruct322 f K)))) ∈ Ideal.span
        (mvpolyPolyDef_932 f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧
        M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨d, hd, x, hx, e⟩ := ideal_exists_lem_50 (mvpolyPolyDef_932 f) _
    (mvpoly_poly_exists_lem_100 _ _ (poly_exists_lem_28 _ _
        (matrix_linear_exists_of_mvpoly_poly_lem_82 f))) G hmem
  obtain ⟨d₁, ⟨d₀, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hd
  set t := polyDef_68 f (K := K) (rename Subtype.val q)
  have hlift : ∀ M : Polynomial (MvPolynomial σ K),
      mvpolyPolyDef_932 f (C M) = C (M.map (polyDef_68 f (K := K)).toRingHom) := by
    intro M
    simp [mvpolyPolyDef_932]
  have hd : mvpolyPolyDef_932 f (C (Polynomial.C (rename Subtype.val q))) = C (Polynomial.C t) := by
    rw [hlift, Polynomial.map_C]
    rfl
  rw [hd, ← map_mul] at e
  set M := x.coeff 0
  have h_step_hyp_48178 : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom (polyDef_68 f (K := K)).toRingHom)
      (Polynomial.map_injective _ (inj_eq_lem_152 f))
    change mvpolyPolyDef_932 f x = mvpolyPolyDef_932 f (C M)
    rw [hlift, e]
    congr 1
    have h0 := congrArg (fun y => y.coeff 0) e
    simp only [mvpolyPolyDef_932, MvPolynomial.coeff_map] at h0
    simp at h0
    exact h0.symm
  have h_step_hyp_15050 : M.map (polyDef_68 f (K := K)).toRingHom = Polynomial.C t * p := by
    have := e
    rw [h_step_hyp_48178, hlift] at this
    exact C_injective _ _ this
  have hlc : M.leadingCoeff = rename Subtype.val q := by
    apply inj_eq_lem_152 f
    have h1 := Polynomial.leadingCoeff_map_of_injective (inj_eq_lem_152 f (K := K)) M
    rw [h_step_hyp_15050, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff,
        mul_one] at h1
    exact h1.symm
  refine ⟨M, ?_, ?_, h_step_hyp_48178 ▸ hx⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

def mvpolyPolySubmoduleDef_8 (U : Submodule K (MvPolynomial φ L)) (a : φ → ℕ) :
    Submodule K (Polynomial (MvPolynomial φ L)) :=
  Submodule.span K (Set.range fun v => Polynomial.C (X v ^ a v)) ⊔
    U.map ((Polynomial.monomial 1).restrictScalars K)

private theorem mvpoly_poly_lin_indep_eq_lem (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    LinearIndependent K (fun v => (X v ^ a v : MvPolynomial φ L)) := by
  classical
  have hinj : Function.Injective fun v => Finsupp.single v (a v) := by
    intro v w hvw
    by_contra coeff_ne_zero_of_val_lem
    have := congrArg (fun f => f v) hvw
    simp [Ne.symm coeff_ne_zero_of_val_lem] at this
    exact ha v this
  have hL : LinearIndependent L (fun v => (X v ^ a v : MvPolynomial φ L)) := by
    have := (MvPolynomial.basisMonomials φ L).linearIndependent.comp _ hinj
    convert this using 1
    funext v
    simp [X_pow_eq_monomial]
  refine hL.restrict_scalars ?_
  intro c d hcd
  simp only [Algebra.smul_def, mul_one] at hcd
  exact (algebraMap K L).injective hcd

private theorem mvpoly_poly_submodule_exists_lem {U : Submodule K (MvPolynomial φ L)}
    {a : φ → ℕ}
    {y : Polynomial (MvPolynomial φ L)} (hy : y ∈ mvpolyPolySubmoduleDef_8 U a) :
    y.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) ∧
      ∃ u ∈ U, y = Polynomial.C (y.coeff 0) + Polynomial.monomial 1 u := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hq
  have key : p = Polynomial.C (p.coeff 0) ∧
      p.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    clear hy hq
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      dsimp only
      rw [Polynomial.coeff_C_zero]
      exact ⟨rfl, Submodule.subset_span ⟨v, rfl⟩⟩
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, by simpa using Submodule.add_mem _ hx.2 hy.2⟩
      rw [Polynomial.coeff_add, map_add, ← hx.1, ← hy.1]
    | smul c x _ hx =>
      refine ⟨?_, by simpa using Submodule.smul_mem _ c hx.2⟩
      rw [Polynomial.coeff_smul, ← Polynomial.smul_C, ← hx.1]
  have hc : (p + ((Polynomial.monomial 1).restrictScalars K) u).coeff 0 = p.coeff 0 := by simp
  rw [hc]
  exact ⟨key.2, u, hu, by rw [LinearMap.restrictScalars_apply, ← key.1]⟩

theorem mvpoly_poly_submodule_exists_lem_16 [Infinite K] [Fintype φ] (h_lin_indep_not_hyp : MvpolyPolyCardStruct72)
    (hnorm : PolynomialRingsNs292) (U : Submodule K (MvPolynomial φ L)) (hU : U.FG) (a : φ → ℕ)
    (ha : ∀ v, a v ≠ 0) :
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial φ L) (s : ℕ), (∀ v, h v ∈ U) ∧
      Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
        Submodule.span L (insert (Polynomial.monomial 1 f₀)
            (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
          Submodule.span L (mvpolyPolySubmoduleDef_8 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
        ⨆ j ≤ s, Submodule.span L (mvpolyPolySubmoduleDef_8 U a :
            Set (Polynomial (MvPolynomial φ L))) ^ j := by
  classical
  let π : Polynomial (MvPolynomial φ L) →ₗ[K] MvPolynomial φ L :=
    (Polynomial.lcoeff (MvPolynomial φ L) 0).restrictScalars K
  have hπ : ∀ y, π y = y.coeff 0 := fun y => rfl
  have hli := mvpoly_poly_lin_indep_eq_lem (K := K) (L := L) a ha
  have h_poly_hyp_52 : ∀ v, Polynomial.C (X v ^ a v) ∈ mvpolyPolySubmoduleDef_8 U a := fun v =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have h_eq_hyp_8790 : (mvpolyPolySubmoduleDef_8 U a).map π =
      Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (mvpoly_poly_submodule_exists_lem hy).1
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨_, h_poly_hyp_52 v, by rw [hπ, Polynomial.coeff_C_zero]⟩
  have h_finrank_hyp_32 : Module.finrank K (Submodule.span K
      (Set.range fun v => (X v ^ a v : MvPolynomial φ L))) =
      Fintype.card φ := finrank_span_eq_card hli
  have h_submodule_eq_hyp_4 : (mvpolyPolySubmoduleDef_8 U a).FG := (Submodule.fg_span (Set.finite_range _)).sup (hU.map _)
  obtain ⟨V', s, h_le_hyp_8312, h_step_hyp_45710, h_step_hyp_52590, deriv_coeff_nat_deg_le_lem_6⟩ :=
      hnorm K L (Polynomial (MvPolynomial φ L)) (MvPolynomial φ L)
    (Fintype.card φ + 1) (mvpolyPolySubmoduleDef_8 U a) π (h_lin_indep_not_hyp L φ) h_submodule_eq_hyp_4 (by rw [h_eq_hyp_8790, h_finrank_hyp_32]; omega)
  have hq : ∀ v, ∃ q ∈ V', π q = X v ^ a v := fun v => by
    have : X v ^ a v ∈ V'.map π := by rw [h_step_hyp_52590, h_eq_hyp_8790]; exact Submodule.subset_span ⟨v, rfl⟩
    exact Submodule.mem_map.mp this
  choose q h_step_hyp_62064 h_eq_hyp_190 using hq
  have hh : ∀ v, ∃ u ∈ U, q v = Polynomial.C (X v ^ a v) + Polynomial.monomial 1 u := fun v => by
    obtain ⟨-, u, hu, heq⟩ := mvpoly_poly_submodule_exists_lem (h_le_hyp_8312 (h_step_hyp_62064 v))
    refine ⟨u, hu, ?_⟩
    rw [← h_eq_hyp_190 v, hπ]
    exact heq
  choose h h_eq_hyp_6422 h_le_hyp_5456 using hh
  have : FiniteDimensional K (mvpolyPolySubmoduleDef_8 U a) := Module.Finite.iff_fg.mpr h_submodule_eq_hyp_4
  have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le h_le_hyp_8312
  have det_exists_lem_30 : Module.finrank K (LinearMap.ker (π.domRestrict V')) ≤ 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V')
    have h2 : Module.finrank K (LinearMap.range (π.domRestrict V')) = Fintype.card φ := by
      rw [LinearMap.range_domRestrict, h_step_hyp_52590, h_eq_hyp_8790, h_finrank_hyp_32]
    omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp det_exists_lem_30
  have hw0 : π ((w : V') : Polynomial (MvPolynomial φ L)) = 0 := w.2
  obtain ⟨-, f₀, hf₀, hwf⟩ := mvpoly_poly_submodule_exists_lem (h_le_hyp_8312 (w : V').2)
  rw [← hπ, hw0, map_zero, zero_add] at hwf
  have h_mem_hyp_2074 : Submodule.span L (V' : Set (Polynomial (MvPolynomial φ L))) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
        (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) := by
    rw [Submodule.span_le]
    intro y hy
    apply Submodule.span_le_restrictScalars K L
    have hyS : π y ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
      rw [← h_eq_hyp_8790, ← h_step_hyp_52590]; exact Submodule.mem_map_of_mem hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hyS
    have hr : y - ∑ v, c v • q v ∈ V' :=
        V'.sub_mem hy (V'.sum_mem fun v _ => V'.smul_mem _ (h_step_hyp_62064 v))
    have hrk : (⟨_, hr⟩ : V') ∈ LinearMap.ker (π.domRestrict V') := by
      rw [LinearMap.mem_ker]
      change π (y - ∑ v, c v • q v) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, h_eq_hyp_190]
      rw [hc, sub_self]
    obtain ⟨d, hd⟩ := hw ⟨_, hrk⟩
    have hd' : d • ((w : V') : Polynomial (MvPolynomial φ L)) = y - ∑ v, c v • q v :=
      congrArg (fun z : LinearMap.ker (π.domRestrict V') =>
          ((z : V') : Polynomial (MvPolynomial φ L))) hd
    have hy' : y = d • Polynomial.monomial 1 f₀ +
        ∑ v, c v • (Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v)) := by
      rw [← hwf, hd']
      simp only [← h_le_hyp_5456]
      abel
    rw [hy']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)))
  refine ⟨f₀, hf₀, h, s, h_eq_hyp_6422, le_trans deriv_coeff_nat_deg_le_lem_6 ?_⟩
  gcongr ?_ * _ ⊔ _

end Arithmetic2.PolynomialRingsNs1992

end

end
