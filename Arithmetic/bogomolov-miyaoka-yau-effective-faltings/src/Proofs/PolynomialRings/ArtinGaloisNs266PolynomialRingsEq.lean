module
public import Proofs.PolynomialRings.ArtinGaloisNs266PolynomialRingsNs694
public import Proofs.MatrixLinear.MatrixLinearNs2620LinIndep88
public import Proofs.CoreArithmetic.MatrixLinearNs2620ArtinGaloisNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs266
open MvPolynomial TensorProduct

namespace PolynomialRingsNs112

theorem polynomial_rings_eq_lem_256 (k E K₀ K : Type) [Field k] [Field E] [IsAlgClosed E] [Field K₀] [Field K]
    [Algebra k E] [Algebra E K₀] [Algebra E K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (i' : K →ₐ[E] K₂), ∀ (g₀ : K₀ ≃ₐ[E] K₀) (g : K ≃ₐ[E] K),
        ∃ σ : K₂ →ₐ[E] K₂, (∀ x, σ (i x) = i (g₀ x)) ∧ ∀ y, σ (i' y) = i' (g y) := by
  haveI := MatrixLinearNs2620.artin_galois_prop_lem_2064 (E := E) (A := K₀) (B := K)
  letI : Algebra k (FractionRing (K₀ ⊗[E] K)) :=
    ((algebraMap E (FractionRing (K₀ ⊗[E] K))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K₀ ⊗[E] K), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K₀ →ₐ[E] K₀ ⊗[E] K),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K →ₐ[E] K₀ ⊗[E] K),
    fun g₀ g => ?_⟩
  let e : K₀ ⊗[E] K ≃ₐ[E] K₀ ⊗[E] K := Algebra.TensorProduct.congr g₀ g
  let σ : FractionRing (K₀ ⊗[E] K) ≃+* FractionRing (K₀ ⊗[E] K) :=
    IsFractionRing.ringEquivOfRingEquiv (e : K₀ ⊗[E] K ≃+* K₀ ⊗[E] K)
  have hσ : ∀ t, σ (algebraMap (K₀ ⊗[E] K) _ t) = algebraMap _ (FractionRing (K₀ ⊗[E] K)) (e t) := fun t =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ t
  refine ⟨{ (σ : FractionRing (K₀ ⊗[E] K) →+* FractionRing (K₀ ⊗[E] K)) with
    commutes' := fun c => ?_ }, fun x => ?_, fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_apply E (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K))]
    show σ _ = _
    rw [hσ, e.commutes]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (x ⊗ₜ[E] (1 : K))) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (g₀ x ⊗ₜ[E] (1 : K))
    rw [hσ]
    simp [e]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] y)) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] g y)
    rw [hσ]
    simp [e]

theorem sum_eq_of_matrix_det_lem_6 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : κ → ι → F) (u : ι → F) (h : ∀ β : ι → F, (∀ k, ∑ j, β j * A k j = 0) → ∑ j, β j * u j = 0) :
    ∃ ℓ : κ → F, ∀ j, u j = ∑ k, ℓ k * A k j := by
  let f : (ι → F) →ₗ[F] (κ → F) := LinearMap.pi fun k => ∑ j, A k j • LinearMap.proj j
  let g : Module.Dual F (ι → F) := ∑ j, u j • LinearMap.proj j
  have hf : ∀ β k, f β k = ∑ j, β j * A k j := fun β k => by
    simp [f, LinearMap.sum_apply, mul_comm]
  have hg : ∀ β, g β = ∑ j, β j * u j := fun β => by
    simp [g, LinearMap.sum_apply, mul_comm]
  have hmem : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro β hβ
    rw [hg]
    exact h β fun k => by rw [← hf]; exact congrFun (LinearMap.mem_ker.1 hβ) k
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨fun k => φ (Pi.single k 1), fun j => ?_⟩
  have h1 : g (Pi.single j 1) = φ (f (Pi.single j 1)) := by rw [← hφ]; rfl
  have h2 : f (Pi.single j 1) = ∑ k, A k j • Pi.single k 1 := by
    funext k'
    rw [hf]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hg, h2, map_sum] at h1
  simpa [Pi.single_apply, mul_comm] using h1

theorem polynomial_rings_prop_of_mvpoly_poly_lem_88 {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] (i : L →ₐ[E] M) {n : ℕ} {t : Fin n → L} (ht : IsTranscendenceBasis E t)
    (v : Fin n → Derivation E L L) (core_arithmetic_eq_lem_15176 : ∀ a b, v a (t b) = if a = b then 1 else 0) (D : Derivation E M M)
    (f : L) : D (i f) = ∑ a, D (i (t a)) * i (v a f) := by
  letI : Algebra L M := i.toRingHom.toAlgebra
  haveI : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  exact MatrixLinearNs2620.sum_eq_lem_2600 ht v core_arithmetic_eq_lem_15176 D f

end PolynomialRingsNs112

namespace PolynomialRingsNs112

theorem sum_mem_lem_590 {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ} (β : Fin n → L)
    (v : Fin n → Derivation E L L) (x : L) : (∑ m, β m • v m) x = ∑ m, β m * v m x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := L) (M := L)) (fun m => β m • v m)
    Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem sum_eq_zero_of_submodule_lem {E M ι : Type} [Field E] [Field M] [Algebra E M] {g : ℕ} (lam : Fin g → E)
    (w : ι → Fin g → M) (hw : ∀ j, ∑ a, lam a • w j a = 0) {x : Fin g → M}
    (hx : x ∈ Submodule.span M (Set.range w)) : ∑ a, lam a • x a = 0 := by
  let φ : (Fin g → M) →ₗ[M] M := ∑ a, algebraMap E M (lam a) • LinearMap.proj a
  have hφ : ∀ z, φ z = ∑ a, lam a • z a := fun z => by
    simp [φ, LinearMap.sum_apply, Algebra.smul_def]
  have hle : Submodule.span M (Set.range w) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.2 ((hφ _).trans (hw j)))
  exact (hφ x).symm.trans (LinearMap.mem_ker.1 (hle hx))

end PolynomialRingsNs112

variable (S : MatrixLinearNs708) {K K₀ K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

namespace PolynomialRingsNs112

theorem sum_eq_lem_246 (i : K₀ →ₐ[S.E] K₂) {n : ℕ} {t : Fin n → K₀} (ht : IsTranscendenceBasis S.E t)
    (v : Fin n → Derivation S.E K₀ K₀) (core_arithmetic_eq_lem_15176 : ∀ a b, v a (t b) = if a = b then 1 else 0)
    (D : Derivation S.E K₂ K₂) (P : S.G.CoreArithmeticNs62 K₀) (a : Fin S.ω.g) :
    S.artinGaloisDef_1510 D (S.G.map S.homogeneous (i.restrictScalars S.k) P) a =
      ∑ m, D (i (t m)) * i (S.artinGaloisDef_1510 (v m) P a) := by
  obtain ⟨o, x, ho, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  have h_le_hyp_2316 : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => (i.restrictScalars S.k) (x l) :=
    ⟨ho.1, show i (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, ho.2.2 j, map_zero]⟩
  simp only [MatrixLinearNs708.artinGaloisDef_1510]
  rw [S.G.zmod_eq_lem_400 S.homogeneous a _ (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hx) h_le_hyp_2316]
  have hv' : ∀ m, S.G.sum_eq_lem_32 S.homogeneous a ((v m).restrictScalars S.k) P =
      S.ω.value_2 a o x ((v m).restrictScalars S.k) := fun m => S.G.zmod_eq_lem_400 S.homogeneous a _ hx ho
  simp only [hv', PolynomialRingsNs1216.value_2, Derivation.restrictScalars_apply, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32,
    AlgHom.restrictScalars_apply]
  have hD : ∀ l, D (i (x l)) = ∑ m, D (i (t m)) * i (v m (x l)) := fun l =>
    polynomial_rings_prop_of_mvpoly_poly_lem_88 i ht v core_arithmetic_eq_lem_15176 D (x l)
  simp only [hD, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (aeval fun l => i (x l)) (S.ω.c a o l) = i (aeval x (S.ω.c a o l)) from
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (i.restrictScalars S.k) x _]
  ring

end PolynomialRingsNs112

namespace PolynomialRingsNs112

theorem polynomial_rings_eq_lem_962 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (f : K₀ →ₐ[S.E] L) (c : S.G.CoreArithmeticNs62 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K₀ c) = S.const L c := by
  unfold MatrixLinearNs708.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.matrix_eq_lem_46, e]

theorem matrix_linear_exists_lem_12 (Y : S.G.CoreArithmeticNs62 K) (h_step_hyp_18690 : S.CoreArithmeticNs3258 Y Y) (Z : S.G.CoreArithmeticNs62 K₀) (IsConvexMeasureExistsPred82 : S.CoreArithmeticNs18 Z) {c : K₀}
    (hc : ∀ D : Derivation S.E K₀ K₀, PolynomialRingsNs694 S Y D Z → D c = 0) (i : K₀ →ₐ[S.E] K₂) (i' : K →ₐ[S.E] K₂)
    (D : Derivation S.E K₂ K₂)
    (hD : S.artinGaloisDef_1510 D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) =
      S.artinGaloisDef_1510 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)) : D (i c) = 0 := by
  classical
  obtain ⟨o, ζ, ho, hζ, htop⟩ := IsConvexMeasureExistsPred82
  obtain ⟨n, t, ht⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (E := S.E) (C := K₀) (K := K₀) htop
  obtain ⟨bv, hbv⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := S.E) (C := K₀) (K := K₀) ht
  obtain ⟨core_arithmetic_mem_lem_184, p, e, lam, -, hNe, val_fld_4140⟩ := S.lin_indep_submodule_sum_iff_lem Y
  have he : ∀ j, ∃ D' : Derivation S.E K K, S.artinGaloisDef_1510 D' Y = fun a => algebraMap S.E K (e j a) :=
    fun j => (hNe (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have h_step_hyp_20636 : ∀ k (w : Fin S.ω.g → S.E),
      (∃ D' : Derivation S.E K K, S.artinGaloisDef_1510 D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, lam k a * w a = 0 := by
    intro k w hw
    have h1 := (val_fld_4140 S.E w).2 (by simpa using (hNe w).1 hw) k
    simpa [smul_eq_mul] using h1
  have hY' : ∀ h_step_hyp_60558 : Fin S.ω.g → S.E, (∀ w : Fin S.ω.g → S.E,
      (∃ D' : Derivation S.E K K, S.artinGaloisDef_1510 D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, h_step_hyp_60558 a * w a = 0) →
      ∑ a, h_step_hyp_60558 a • S.artinGaloisDef_1510 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y) a = 0 := by
    intro h_step_hyp_60558 h_norm_lt_hyp_6
    have hmem := (S.submodule_iff_lem_58 i' (fun _ : Unit => Y)
      (fun _ => S.artinGaloisDef_1510 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y))).1 ⟨D, fun _ => rfl⟩
    have h_mem_hyp_2002 := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := K₂) (φ := fun _ : Unit => Fin S.ω.g → K₂) ()) hmem
    rw [Submodule.map_span, ← Set.range_comp] at h_mem_hyp_2002
    refine sum_eq_zero_of_submodule_lem h_step_hyp_60558 _ (fun D' => ?_) h_mem_hyp_2002
    simp only [Function.comp_apply, LinearMap.proj_apply]
    rw [show ∑ a, h_step_hyp_60558 a • i' (S.artinGaloisDef_1510 D' Y a) = i' (∑ a, h_step_hyp_60558 a • S.artinGaloisDef_1510 D' Y a) by
      simp [map_sum, map_smul], h_step_hyp_18690 h_step_hyp_60558 h_norm_lt_hyp_6 D', map_zero]
  have hZ' : ∀ k, ∑ a, lam k a • S.artinGaloisDef_1510 D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) a = 0 :=
    fun k => by rw [hD]; exact hY' (lam k) (h_step_hyp_20636 k)
  have h_step_hyp_54974 : ∀ (β : Fin n → K₀) a, S.artinGaloisDef_1510 (∑ m, β m • bv m) Z a = ∑ m, β m * S.artinGaloisDef_1510 (bv m) Z a := by
    intro β a
    simp only [MatrixLinearNs708.artinGaloisDef_1510]
    rw [S.G.zmod_eq_lem_400 S.homogeneous a _ hζ ho]
    have hv' : ∀ m, S.G.sum_eq_lem_32 S.homogeneous a ((bv m).restrictScalars S.k) Z =
        S.ω.value_2 a o ζ ((bv m).restrictScalars S.k) := fun m => S.G.zmod_eq_lem_400 S.homogeneous a _ hζ ho
    simp only [hv', PolynomialRingsNs1216.value_2, Derivation.restrictScalars_apply, sum_mem_lem_590, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  set A : Fin p → Fin n → K₀ := fun k m => ∑ a, lam k a • S.artinGaloisDef_1510 (bv m) Z a
  have artin_galois_le_lem_3434 : ∀ β : Fin n → K₀, (∀ k, ∑ m, β m * A k m = 0) → ∑ m, β m * bv m c = 0 := by
    intro β hβ
    have h_cont_hyp_126 : PolynomialRingsNs694 S Y (∑ m, β m • bv m) Z := by
      intro h_step_hyp_60558 h_norm_lt_hyp_6
      have mvpoly_poly_submodule_exists_lem_6 : S.artinGaloisDef_1510 (∑ m, β m • bv m) Z ∈
          Submodule.span K₀ (Set.range fun j a => algebraMap S.E K₀ (e j a)) := by
        refine (val_fld_4140 K₀ _).1 fun k => ?_
        rw [← hβ k]
        simp only [h_step_hyp_54974, A, Finset.smul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm]
      refine sum_eq_zero_of_submodule_lem h_step_hyp_60558 _ (fun j => ?_) mvpoly_poly_submodule_exists_lem_6
      rw [show ∑ a, h_step_hyp_60558 a • algebraMap S.E K₀ (e j a) = algebraMap S.E K₀ (∑ a, h_step_hyp_60558 a * e j a) by
        simp [map_sum, Algebra.smul_def], h_norm_lt_hyp_6 (e j) (he j), map_zero]
    have h1 := hc _ h_cont_hyp_126
    rwa [sum_mem_lem_590] at h1
  obtain ⟨ℓ, hℓ⟩ := sum_eq_of_matrix_det_lem_6 A (fun m => bv m c) artin_galois_le_lem_3434
  have hk : ∀ k, ∑ m, D (i (t m)) * i (A k m) = 0 := by
    intro k
    rw [← hZ' k]
    simp only [sum_eq_lem_246 S i ht (fun m => bv m) hbv D Z, A, map_sum, map_smul, Finset.smul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm]
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_88 i ht (fun m => bv m) hbv D c]
  calc ∑ m, D (i (t m)) * i (bv m c) = ∑ m, D (i (t m)) * i (∑ k, ℓ k * A k m) :=
        Finset.sum_congr rfl fun m _ => by rw [← hℓ m]
    _ = ∑ k, i (ℓ k) * ∑ m, D (i (t m)) * i (A k m) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    _ = 0 := by simp [hk]

end PolynomialRingsNs112

variable (S : MatrixLinearNs708) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem polynomial_rings_prop_lem_362 (Y : S.G.CoreArithmeticNs62 K) (hY : S.CoreArithmeticNs18 Y) (h_step_hyp_18690 : S.CoreArithmeticNs3258 Y Y) (S₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E))
    (h_mem_hyp_274 : S.abelianHeightsDef_224 Y = S₀) (h_eq_hyp_2056 : MatrixLinearNs18 S₀) (Z : S.G.CoreArithmeticNs62 K₀) (IsConvexMeasureExistsPred82 : S.CoreArithmeticNs18 Z)
    (h_le_hyp_940 : S₀ ≤ S.artinGaloisDef_1462 Z) (Ψ : S.G.CoreArithmeticNs62 K₀) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K₀} (hy : Ψ.ConvexMeasureNs74 y)
    (hb : y b = 1) (h_mem_hyp_2138 : ∀ D : Derivation S.E K₀ K₀, PolynomialRingsNs694 S Y D Z → ∀ l, D (y l) = 0)
    {s : S.G.CoreArithmeticNs62 S.E} (hs : s ∈ S₀) (f : K₀ ≃ₐ[S.E] K₀)
    (hf : S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ := by
  classical
  have hsY : ∀ s' ∈ S₀, s' ∈ S.artinGaloisDef_1462 Y := fun s' hs' => by
    rw [S.artin_galois_iff_lem_514]
    intro p hp
    rw [h_mem_hyp_274] at hp ⊢
    exact S₀.add_mem hp hs'
  obtain ⟨h_step_hyp_232, h_mem_hyp_2108⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S IsConvexMeasureExistsPred82
  obtain ⟨h_step_hyp_18270, h_step_hyp_7322⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hY
  obtain ⟨K₂, _, _, _, _, i, i', hσ⟩ := PolynomialRingsNs112.polynomial_rings_eq_lem_256 S.k S.E K₀ K
  set W := S.G.map S.homogeneous (i.restrictScalars S.k) Z - S.G.map S.homogeneous (i'.restrictScalars S.k) Y
    with hW
  obtain ⟨o', w, hwo, hw⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous W
  set F := IntermediateField.adjoin S.E (Set.range w)
  haveI : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap S.E F).injective
  have h_ne_zero_hyp_1246 : ∀ s' (hs' : s' ∈ S₀), ∃ σ : K₂ →ₐ[S.E] K₂,
      (∀ x, σ (i x) = i (h_step_hyp_232 (.ofAdd ⟨s', h_le_hyp_940 hs'⟩) x)) ∧ ∀ a ∈ F, σ a = a := by
    intro s' hs'
    obtain ⟨σ, hσi, h_step_hyp_38518⟩ := hσ (h_step_hyp_232 (.ofAdd ⟨s', h_le_hyp_940 hs'⟩)) (h_step_hyp_18270 (.ofAdd ⟨s', hsY s' hs'⟩))
    refine ⟨σ, hσi, ?_⟩
    have h_step_hyp_30960 : S.G.map S.homogeneous (σ.restrictScalars S.k) W = W := by
      have e1 : (σ.restrictScalars S.k).comp (i.restrictScalars S.k) = (i.restrictScalars S.k).comp
          (((h_step_hyp_232 (.ofAdd ⟨s', h_le_hyp_940 hs'⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
        AlgHom.ext hσi
      have e2 : (σ.restrictScalars S.k).comp (i'.restrictScalars S.k) = (i'.restrictScalars S.k).comp
          (((h_step_hyp_18270 (.ofAdd ⟨s', hsY s' hs'⟩) : K ≃ₐ[S.E] K) : K →ₐ[S.E] K).restrictScalars S.k) :=
        AlgHom.ext h_step_hyp_38518
      rw [hW, map_sub, S.G.matrix_eq_lem_46, S.G.matrix_eq_lem_46, e1, e2, ← S.G.matrix_eq_lem_46, ← S.G.matrix_eq_lem_46, h_mem_hyp_2108, h_step_hyp_7322, map_add, map_add,
        PolynomialRingsNs112.polynomial_rings_eq_lem_962, PolynomialRingsNs112.polynomial_rings_eq_lem_962]
      abel
    have hfix : ∀ l, σ (w l) = w l := by
      have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ.restrictScalars S.k) hw
      rw [h_step_hyp_30960] at h1
      obtain ⟨u, -, he⟩ := hw.artin_galois_ne_zero_lem_280 h1
      have hu : u = 1 := by
        have := congrFun he o'
        simp only [hwo.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one, AlgHom.restrictScalars_apply] at this
        exact this.symm
      intro l
      have := congrFun he l
      simpa [hu] using this
    intro a ha
    have hle : Algebra.adjoin S.E (Set.range w) ≤ AlgHom.equalizer σ (AlgHom.id S.E K₂) :=
      Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hfix l
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have h₁ : σ a₁ = a₁ := hle ha₁
    have h₂ : σ a₂ = a₂ := hle ha₂
    rw [map_div₀, h₁, h₂]
  have hderiv : ∀ l, ∀ D : Derivation S.E K₂ K₂, (∀ a ∈ F, D a = 0) → D (i (y l)) = 0 := by
    intro l D hDF
    refine PolynomialRingsNs112.matrix_linear_exists_lem_12 S Y h_step_hyp_18690 Z IsConvexMeasureExistsPred82 (fun D' hD' => h_mem_hyp_2138 D' hD' l) i i' D ?_
    have h_prod_ne_zero_hyp_6 : S.artinGaloisDef_1510 D W = 0 := by
      funext a
      simp only [MatrixLinearNs708.artinGaloisDef_1510, Pi.zero_apply]
      rw [S.G.zmod_eq_lem_400 S.homogeneous a _ hw hwo]
      simp only [PolynomialRingsNs1216.value_2, Derivation.restrictScalars_apply]
      exact Finset.sum_eq_zero fun l _ => by
        rw [hDF _ (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩), mul_zero]
    have hWY : W + S.G.map S.homogeneous (i'.restrictScalars S.k) Y = S.G.map S.homogeneous (i.restrictScalars S.k) Z :=
      by rw [hW]; exact sub_add_cancel _ _
    have h1 := artin_galois_eq_lem_9202 S D W (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)
    rwa [hWY, h_prod_ne_zero_hyp_6, zero_add] at h1
  have h_step_hyp_61812 : ∀ l s' (hs' : s' ∈ S₀), h_step_hyp_232 (.ofAdd ⟨s', h_le_hyp_940 hs'⟩) (y l) = y l := by
    intro l
    obtain ⟨μ, hμ, h_norm_lt_hyp_56⟩ : IsAlgebraic F (i (y l)) :=
      MatrixLinearNs1930.matrix_linear_prop_lem_2136 (E := F) (K := K₂) fun D =>
        hderiv l (D.restrictScalars S.E) fun a ha => D.map_algebraMap ⟨a, ha⟩
    let τ' : Multiplicative S₀ →* (K₀ ≃ₐ[S.E] K₀) :=
      h_step_hyp_232.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h_le_hyp_940))
    have hroots : {θ : K₂ | Polynomial.aeval θ μ = 0}.Finite := by
      have hm : μ.map (algebraMap F K₂) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F K₂).injective).2 hμ
      refine ((μ.map (algebraMap F K₂)).roots.toFinset.finite_toSet).subset fun θ hθ => ?_
      simp only [Set.mem_setOf_eq] at hθ
      simp [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hθ]
    have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • y l).Finite := by
      refine (hroots.preimage i.injective.injOn).subset ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨σ, hσi, h_le_hyp_18⟩ := h_ne_zero_hyp_1246 _ (Multiplicative.toAdd b).2
      show Polynomial.aeval (i (τ' b • y l)) μ = 0
      have hb : τ' b • y l = h_step_hyp_232 (.ofAdd ⟨_, h_le_hyp_940 (Multiplicative.toAdd b).2⟩) (y l) := rfl
      let h_step_hyp_36522 : K₂ →ₐ[F] K₂ := { σ.toRingHom with commutes' := fun a => h_le_hyp_18 a a.2 }
      have h_step_hyp_29738 : σ (i (y l)) = h_step_hyp_36522 (i (y l)) := rfl
      rw [hb, ← hσi, h_step_hyp_29738, Polynomial.aeval_algHom_apply, h_norm_lt_hyp_56, map_zero]
    intro s' hs'
    exact MatrixLinearNs18.prime_eq_lem_4 h_eq_hyp_2056 τ' hfin (.ofAdd ⟨s', hs'⟩)
  have hfτ : (f : K₀ →ₐ[S.E] K₀) = (h_step_hyp_232 (.ofAdd ⟨s, h_le_hyp_940 hs⟩) : K₀ →ₐ[S.E] K₀) :=
    MatrixLinearNs708.ArtinGaloisNs1294.CoreArithmeticNs18.artin_galois_eq_lem_130 S IsConvexMeasureExistsPred82 (by rw [hf, h_mem_hyp_2108])
  have hfy : (fun l => ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (y l)) = y := by
    funext l
    rw [AlgHom.restrictScalars_apply, hfτ]
    exact h_step_hyp_61812 l s hs
  have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) hy
  rw [hfy] at h1
  exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext h1 hy

end Corollaries.LogCotangent.ArtinGaloisNs266
