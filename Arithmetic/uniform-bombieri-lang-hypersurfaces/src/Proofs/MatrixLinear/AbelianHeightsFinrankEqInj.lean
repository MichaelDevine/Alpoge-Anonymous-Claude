module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEqPart3
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart13
public import Proofs.MatrixLinear.AbelianHeightsSumEqZero

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.MatrixLinearNs88

variable {R K ι ν κ θ : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

theorem finrank_eq_of_inj_lem (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (y : ι → K) (m : ℕ) :
    Module.finrank (matrixLinearDef_4 K h) (abs_exists_lem_108 (matrixLinearDef_4 K h) y m) = Module.finrank R (abs_exists_lem_108 R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : IsLocalization.Away h (matrixLinearDef_4 K h) := schemes_curves_eq_of_irred_lem hinj hh
  have hp : Submonoid.powers h ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hh
  rw [IsLocalization.finrank_eq (matrixLinearDef_4 K h) (Submonoid.powers h) hp]
  let f : abs_exists_lem_108 R y m →ₗ[R] abs_exists_lem_108 (matrixLinearDef_4 K h) y m :=
    { toFun := fun t => ⟨t, submodule_exists_lem_60 (B' := matrixLinearDef_4 K h) y m t.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : IsLocalizedModule (Submonoid.powers h) f :=
    { map_units := fun v => by
        obtain ⟨w, hw⟩ := (IsLocalization.map_units (matrixLinearDef_4 K h) v).exists_left_inv
        rw [Module.End.isUnit_iff]
        refine ⟨fun a b hab => ?_, fun b => ⟨w • b, ?_⟩⟩
        · have e := congrArg (w • ·) hab
          simp only [Module.algebraMap_end_apply, ← algebraMap_smul (matrixLinearDef_4 K h) (v : R), smul_smul, hw,
            one_smul] at e
          exact e
        · simp only [Module.algebraMap_end_apply, ← algebraMap_smul (matrixLinearDef_4 K h) (v : R), smul_smul,
            mul_comm _ w, hw, one_smul]
      surj := fun t => by
        obtain ⟨s, hs, hst⟩ := matrix_linear_exists_lem_1190 (Submonoid.powers h) y m t.2
        exact ⟨(⟨_, hst⟩, ⟨s, hs⟩), Subtype.ext rfl⟩
      exists_of_eq := fun {a b} hab => ⟨1, by
        have e : (a : K) = b := congrArg (fun z : abs_exists_lem_108 (matrixLinearDef_4 K h) y m => (z : K)) hab
        rw [one_smul, one_smul]
        exact Subtype.ext e⟩ }
  exact IsLocalizedModule.finrank_eq (Submonoid.powers h) f hp

theorem finrank_lt_of_inj_lem [Finite ι] (hinj : Function.Injective (algebraMap R K)) {y : ι → K} (c : ι) (hc : y c ≠ 0)
    (m : ℕ) : 0 < Module.finrank R (abs_exists_lem_108 R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Module.Finite R (abs_exists_lem_108 R y m) := Module.Finite.iff_fg.2 (submodule_eq_lem_452 y m)
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨y c ^ m, submodule_mem_lem_34 y c m⟩, fun h0 => pow_ne_zero m hc (congrArg Subtype.val h0)⟩

theorem matrix_linear_eq_lem_11130 {A : Type} [Field A] {y : ι → K} (hy : ∀ a, y a ≠ 0) (x : R →+* A)
    (s : Algebra.adjoin R (Set.range y) →ₐ[R] R) (c : ι) (hc : x (s ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩) ≠ 0) :
    ∃ e : artin_galois_eq_lem_7100 R y c →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  classical
  let u : Algebra.adjoin R (Set.range y) := ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
  have hθ : ∀ v : Submonoid.powers u, IsUnit ((Algebra.adjoin R (Set.range y)).val (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c]
  have hχ : ∀ v : Submonoid.powers u, IsUnit ((x.comp (s : Algebra.adjoin R (Set.range y) →+* R)) (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow]
    exact (isUnit_iff_ne_zero.2 hc).pow n
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  let θ : Localization.Away u →ₐ[R] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →+* A := IsLocalization.lift hχ
  have h_step_hyp_37600 : ∀ (a : Algebra.adjoin R (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin R (Set.range y)) : K) := by
    intro a v
    have core_arithmetic_eq_lem_15176 : ((v : Algebra.adjoin R (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff core_arithmetic_eq_lem_15176]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin R (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) z
    rw [h_step_hyp_37600, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : a = 0 := Subtype.ext hz
      simp [this]
    · exact absurd hz (hθ v).ne_zero
  have hle : artin_galois_eq_lem_7100 R y c ≤ θ.range := by
    rw [artin_galois_eq_lem_7100, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.Away u)
      (⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin R (Set.range y)) u₁, (h_step_hyp_37600 _ _ :)⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)).toRingHom, fun b => ?_⟩
  change χ ((e.symm.toAlgHom.comp (Subalgebra.inclusion hle)) (algebraMap R _ b)) = x b
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range y)) (Localization.Away u),
    IsLocalization.lift_eq]
  simp

theorem matrix_linear_prop_of_ideal_deriv_lem [CharZero K] {B : Type} [CommRing B] [Algebra B K] [FaithfulSMul B K]
    [IsNoetherianRing B] [Fintype ι] [LinearOrder ι] [Finite ν] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (P : SchemesCurvesNs168 B ν g y) (P' : SchemesCurvesNs168 (coreArithmeticDef_690 B K) ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.val_fld_3646 = P.val_fld_3646) (core_arithmetic_eq_lem_15176 : P'.volume = P.volume) (c₀ : ι)
    (hf : P'.IsDerivSumEqZeroPred c₀) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsWittSubspaceEqPred300 (coreArithmeticDef_690 B K) y) (hg : IsMvpolyPolyIdealEqZeroPred10 (coreArithmeticDef_690 B K) y)
    (h_step_hyp_7254 : ∀ 𝔪 : Ideal (coreArithmeticDef_690 B K), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (coreArithmeticDef_690 B K) (Set.range y) →ₐ[coreArithmeticDef_690 B K] coreArithmeticDef_690 B K,
        s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    {n₀ n r : ℕ} (hn₀ : ∀ (B' : Type) [CommRing B'] [Algebra (coreArithmeticDef_690 B K) B'] (q m : ℕ), n₀ ≤ m →
      MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := coreArithmeticDef_690 B K) y)) (Unit →₀ B'))
        (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := coreArithmeticDef_690 B K) y)) (Unit →₀ B')) q m)
    (hn : n₀ ≤ n) (hp : Module.Projective B (abs_exists_lem_108 B y n)) (hr : Module.finrank B (abs_exists_lem_108 B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → abs_exists_lem_108 B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → abs_exists_lem_108 B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.matrix_linear_mem_lem_2180 hy j.1 j.2.1 c₀ (matrix_linear_mem_lem_1108 _ y (β b))⟩) := by
  have : IsNoetherianRing (coreArithmeticDef_690 B K) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) _ inferInstance
  exact matrix_linear_prop_of_deriv_lem_2 hy P P' hd hc core_arithmetic_eq_lem_15176 c₀ hf polynomial_rings_eq_of_mvpoly_poly_lem_560
    (fun I => matrix_linear_prop_of_ideal_lem_22 hy hg I (hn₀ _ 1 n hn))
    (fun I => matrix_linear_prop_of_ideal_lem_50 hy hg I (hn₀ _ 0 n hn))
    (fun 𝔪 _ => h_step_hyp_7254 𝔪 inferInstance) hp hr l hl

theorem matrix_linear_prop_of_inj_sum_lem_4 (hS : MatrixLinearNs8.MvpolyPolyIdealStruct190) [IsNoetherianRing R] [CharZero K] [Fintype ι]
    [LinearOrder ι] [Finite ν] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, y a ≠ 0) (h_step_hyp_11542 : ∀ a, σ (y a) = y a) (c₀ : ι) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (h_mem_hyp_2074 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (matrixLinearDef_4 K (h i)) (t a)) = ⊤)
    (P : ∀ i, SchemesCurvesNs168 (matrixLinearDef_4 K (h i)) ν g y) (P' : ∀ i, SchemesCurvesNs168 (coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K) ν g y)
    (hd : ∀ i j f, (P' i).deriv j f = (P i).deriv j f) (hc : ∀ i, (P' i).val_fld_3646 = (P i).val_fld_3646)
    (core_arithmetic_eq_lem_15176 : ∀ i, (P' i).volume = (P i).volume) (hf : ∀ i, (P' i).IsDerivSumEqZeroPred c₀)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i, IsWittSubspaceEqPred300 (matrixLinearDef_4 K (h i)) y) (h_step_hyp_30618 : ∀ i, IsWittSubspaceEqPred300 (coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K) y)
    (hg : ∀ i, IsMvpolyPolyIdealEqZeroPred10 (matrixLinearDef_4 K (h i)) y) (hg' : ∀ i, IsMvpolyPolyIdealEqZeroPred10 (coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K) y)
    (h_step_hyp_7254 : ∀ i (𝔪 : Ideal (coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K)), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K) (Set.range y) →ₐ[coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K]
        coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K, s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) :
    ∃ (n r L d N : ℕ) (v : Fin L → (Fin (n + 2) → ι) → R)
      (l : ∀ i, Fin L → abs_exists_lem_108 (matrixLinearDef_4 K (h i)) y (n + 2) →ₗ[matrixLinearDef_4 K (h i)] matrixLinearDef_4 K (h i)), 0 < N ∧
      (∀ i (B' : Type) [CommRing B'] [Algebra (matrixLinearDef_4 K (h i)) B'] (q m : ℕ), n ≤ m →
        MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := matrixLinearDef_4 K (h i)) y)) (Unit →₀ B'))
          (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := matrixLinearDef_4 K (h i)) y)) (Unit →₀ B')) q m) ∧
      (∀ i, Module.Projective (matrixLinearDef_4 K (h i)) (abs_exists_lem_108 (matrixLinearDef_4 K (h i)) y n)) ∧
      (∀ i, Module.finrank (matrixLinearDef_4 K (h i)) (abs_exists_lem_108 (matrixLinearDef_4 K (h i)) y n) = r + 1) ∧
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨prodDef_62 y γ, matrix_linear_mem_lem_1108 _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      (∀ i, ∃ s : Fin L → abs_exists_lem_108 (matrixLinearDef_4 K (h i)) y (n + 2), ∀ u, u = ∑ j, l i j u • s j) ∧
      ∀ i (A : Type) [Field A] (x : matrixLinearDef_4 K (h i) →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
        LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l i j.2.2
          ⟨_, (P i).matrix_linear_mem_lem_2180 hy j.1 j.2.1 c₀ (matrix_linear_mem_lem_1108 _ y (β b))⟩) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have h_step_hyp_30736 : ∀ i, IsNoetherianRing (matrixLinearDef_4 K (h i)) := fun i => by
    have := schemes_curves_eq_of_irred_lem hinj (hh i)
    exact IsLocalization.isNoetherianRing (Submonoid.powers (h i)) _ inferInstance
  have h_step_hyp_62376 : ∀ i, IsNoetherianRing (coreArithmeticDef_690 (matrixLinearDef_4 K (h i)) K) := fun i => by
    have := h_step_hyp_30736 i
    exact IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (matrixLinearDef_4 K (h i)) (nonZeroDivisors ℤ)) _
      inferInstance
  choose n₁ hn₁ using fun i => by
    have := h_step_hyp_30736 i
    exact MatrixLinearStruct312 hS hy (hg i) (polynomial_rings_eq_of_mvpoly_poly_lem_560 i)
  choose n₂ hn₂ using fun i => by
    have := h_step_hyp_62376 i
    exact MatrixLinearStruct312 hS hy (hg' i) (h_step_hyp_30618 i)
  set n := ∑ i, (n₁ i + n₂ i) with hn
  have hle : ∀ i, n₁ i + n₂ i ≤ n := fun i =>
    Finset.single_le_sum (f := fun i => n₁ i + n₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_mem_hyp_1406 : ∀ i (B' : Type) [CommRing B'] [Algebra (matrixLinearDef_4 K (h i)) B'] (q m : ℕ), n ≤ m →
      MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := matrixLinearDef_4 K (h i)) y)) (Unit →₀ B'))
        (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := matrixLinearDef_4 K (h i)) y)) (Unit →₀ B')) q m :=
    fun i B' _ _ q m hm => hn₁ i B' q m (by have := hle i; omega)
  have h_step_hyp_27034 : ∀ i m, n ≤ m → Module.Projective (matrixLinearDef_4 K (h i)) (abs_exists_lem_108 (matrixLinearDef_4 K (h i)) y m) := fun i m hm => by
    have := h_step_hyp_30736 i
    exact matrix_linear_prop_lem_362 hy (hg i) (polynomial_rings_eq_of_mvpoly_poly_lem_560 i) fun B' _ _ => h_mem_hyp_1406 i B' 0 m hm
  obtain ⟨L, d, v, l, h_eq_hyp_6104, hlv, hls⟩ :=
    matrix_linear_prop_of_ideal_inj_lem hinj σ hR y h_step_hyp_11542 h hh t ht h_mem_hyp_2074 (n + 2) fun i => h_step_hyp_27034 i _ (by omega)
  have hpos := finrank_lt_of_inj_lem hinj c₀ (hy c₀) n
  have hr : ∀ i, Module.finrank (matrixLinearDef_4 K (h i)) (abs_exists_lem_108 (matrixLinearDef_4 K (h i)) y n) =
      Module.finrank R (abs_exists_lem_108 R y n) - 1 + 1 := fun i => by
    rw [finrank_eq_of_inj_lem hinj (hh i)]
    omega
  choose N val_fld_4070 hN using fun i => by
    have := h_step_hyp_30736 i
    exact matrix_linear_prop_of_ideal_deriv_lem hy (P i) (P' i) (hd i) (hc i) (core_arithmetic_eq_lem_15176 i) c₀ (hf i) (h_step_hyp_30618 i) (hg' i)
      (h_step_hyp_7254 i) (hn₂ i) (by have := hle i; omega) (h_step_hyp_27034 i n le_rfl) (hr i) (l i) (hls i)
  refine ⟨n, _, L, d, ∏ i, N i, v, l, Finset.prod_pos fun i _ => val_fld_4070 i, h_mem_hyp_1406, fun i => h_step_hyp_27034 i n le_rfl, hr, h_eq_hyp_6104,
    hlv, hls, fun i A _ x hx => hN i A x fun h0 => hx ?_⟩
  rw [Nat.cast_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

end Arithmetic2.AbelianHeights
