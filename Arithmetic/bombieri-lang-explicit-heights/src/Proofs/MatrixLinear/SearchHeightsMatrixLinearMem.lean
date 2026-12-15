import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial Module Arithmetic2.V.SchemeSetting

namespace MatrixLinearNs292

theorem matrix_linear_mem_lem_1876 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : IsIntegral ℚ x) : x ∈ O := by
  obtain ⟨⟨m, hm⟩, h_step_hyp_62116⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have h1 : IsIntegral O ((m : K) * x) := by
    have := h_step_hyp_62116.tower_top (A := O)
    simpa [Submonoid.smul_def, zsmul_eq_mul] using this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hm
  have hx' : x = ((m : K) * x) * (((m : ℚ)⁻¹ : ℚ) : K) := by
    push_cast
    field_simp
  rw [hx', ← hz]
  exact mul_mem z.2 (hO _)

theorem matrix_linear_prop_lem_1710 (hT : SchemesCurvesStruct278) (hD : SchemesCurvesStruct112)
    (hF : MatrixDetInjStruct2) (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (n : ℕ) (hK : HasTrdeg k K n) (hG : 0 < n → IsSchemesCurvesExistsPred108 k K n) :
    General K := by
  intro n' δ hn'
  obtain ⟨δ₀⟩ := hD K n (hT k K n hK)
  have hnn : n' = n := Fin.equiv_iff_eq.mp ⟨δ.indexEquiv δ₀⟩
  subst hnn
  obtain ⟨-, m, ω, ⟨h_step_hyp_2520, g, hg, h_le_hyp_10964⟩, hreg⟩ := hG hn'
  obtain ⟨ev, hinj, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hF k K n' m δ
  have h0 : ev (ω 0) ≠ 0 := fun h => h_step_hyp_2520 (hinj (h.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, ?_⟩
  · have h_eq_hyp_4880 : (fun i : Fin n' => ev (ω i.succ) / ev (ω 0)) = g := by
      funext i
      rw [h_le_hyp_10964, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [h_eq_hyp_4880]
    exact hg.restrictScalars (algebraMap ℚ k).injective
  · intro i O hO
    have hk : ∀ a : k, algebraMap k K a ∈ O := fun a =>
      matrix_linear_mem_lem_1876 O hO (by
        simpa using (Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k K))
    obtain ⟨t, c, z, hc, hz, h_step_hyp_12738⟩ := hreg i O hk
    simp only [h_step_hyp_12738, map_sum, map_smul, matrix_linear_eq_of_mvpoly_poly_lem_12]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : (∏ e, (Matrix.of fun i j => δ j (z a e i)).det) ∈
        Submodule.span O {w | ∃ z : Fin m → Fin n' → O, w = ∏ e, matrixDetDerivDef δ fun a => z e a} :=
      Submodule.subset_span ⟨fun e b => ⟨z a e b, hz a e b⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨c a, hc a⟩ : O) hmem
    simpa [Algebra.smul_def] using this


variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def matrixLinearDef_450 (e : K ≃+* L) (D : Derivation ℚ L L) : Derivation ℚ K K where
  toFun x := e.symm (D (e x))
  map_add' x y := by simp
  map_smul' q x := by simp [map_rat_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

theorem matrix_linear_eq_lem_7198 (e : K ≃+* L) (D : Derivation ℚ L L) (x : K) :
    matrixLinearDef_450 e D x = e.symm (D (e x)) := rfl

theorem matrix_linear_eq_lem_1948 (e : K ≃+* L) (D : Derivation ℚ K K) :
    matrixLinearDef_450 e (matrixLinearDef_450 e.symm D) = D := by
  ext x
  simp [matrix_linear_eq_lem_7198]

theorem sum_eq_lem_2118 (e : K ≃+* L) {n : ℕ} (c : Fin n → L) (D : Fin n → Derivation ℚ L L) :
    matrixLinearDef_450 e (∑ i, c i • D i) = ∑ i, e.symm (c i) • matrixLinearDef_450 e (D i) := by
  ext x
  simp [matrix_linear_eq_lem_7198, map_sum, smul_eq_mul]

def matrixLinearDef_266 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) :
    Basis (Fin n) K (Derivation ℚ K K) :=
  Basis.mk (v := fun j => matrixLinearDef_450 e (δ j))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hL : ∑ j, e (g j) • δ j = 0 := by
        ext y
        have := congrArg (fun D : Derivation ℚ K K => e (D (e.symm y))) hg
        simpa [matrix_linear_eq_lem_7198, Derivation.coe_sum_linearMap, map_sum, smul_eq_mul] using this
      have := Fintype.linearIndependent_iff.mp δ.linearIndependent _ hL i
      simpa using this)
    (by
      rintro D -
      have h := δ.sum_repr (matrixLinearDef_450 e.symm D)
      rw [← matrix_linear_eq_lem_1948 e D, ← h, sum_eq_lem_2118]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem matrix_linear_eq_lem_1374 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) (j : Fin n)
    (x : K) : matrixLinearDef_266 e δ j x = e.symm (δ j (e x)) := by
  simp [matrixLinearDef_266, matrix_linear_eq_lem_7198]

theorem matrix_linear_eq_lem_5708 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L))
    (z : Fin n → K) : e (matrixDetDerivDef (matrixLinearDef_266 e δ) z) = matrixDetDerivDef δ fun a => e (z a) := by
  have h : (Matrix.of fun i j => matrixLinearDef_266 e δ j (z i)) =
      (e.symm : L →+* K).mapMatrix (Matrix.of fun i j => δ j (e (z i))) := by
    ext i j
    simp [matrix_linear_eq_lem_1374]
  simp only [matrixDetDerivDef]
  rw [h, ← RingHom.map_det]
  simp

theorem matrix_linear_eq_lem_8056 (e : K ≃+* L) (hK : General K) : General L := by
  intro n δ hn
  obtain ⟨m, f, hind, h_mem_hyp_2074⟩ := hK n (matrixLinearDef_266 e δ) hn
  refine ⟨m, fun i => e (f i), ?_, ?_⟩
  · convert hind.map' (f := (e : K →+* L).toRatAlgHom) e.injective using 1
    funext i
    simp [map_div₀]
  · intro i O hO
    have h_eq_hyp_4800 : ∀ q : ℚ, (q : K) ∈ O.comap (e : K →+* L) := fun q => by
      simpa [ValuationSubring.mem_comap] using hO q
    refine Submodule.span_induction
      (p := fun x _ => e x ∈ Submodule.span O
        {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrixDetDerivDef δ fun a => z e a}) ?_ ?_ ?_ ?_
      (h_mem_hyp_2074 i _ h_eq_hyp_4800)
    · rintro _ ⟨z, rfl⟩
      refine Submodule.subset_span ⟨fun b a => ⟨e (z b a), ValuationSubring.mem_comap.mp (z b a).2⟩, ?_⟩
      simp [map_prod, matrix_linear_eq_lem_5708]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have h := Submodule.smul_mem _ (⟨e a, ValuationSubring.mem_comap.mp a.2⟩ : O) hx
      simpa [Algebra.smul_def] using h

end MatrixLinearNs292

theorem matrix_linear_eq_lem_8870 : MatrixLinearNs292 := by
  intro hT hD hF
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ _ _ n hK hG
    exact MatrixLinearNs292.matrix_linear_prop_lem_1710 hT hD hF k K n hK hG
  · intro K L _ _ _ _ e hK
    exact MatrixLinearNs292.matrix_linear_eq_lem_8056 e hK

end Arithmetic2.SearchHeights
