import Mathlib
import Proofs.PolynomialRings.UMatrixLinear486
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.CoreArithmeticNs16
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L Matrix Module

section
variable {D E : PolynomialRingsNs280} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def matrixLinearDef_1570 {R : Type} (a : IsPolynomialRingsEqPred490 E.n R) (i : Fin j) : IsPolynomialRingsEqPred490 D.n R := fun k => a (e (i, k))

theorem matrix_linear_eq_lem_8990 {R : Type} (a : IsPolynomialRingsEqPred490 E.n R) : PureShimuraBounds.U.matrixLinearDef_486 e (matrixLinearDef_1570 e a) = a := funext fun k => by simp [PureShimuraBounds.U.matrixLinearDef_486, matrixLinearDef_1570]
theorem matrix_linear_eq_lem_4262 {R : Type} (p : Fin j → IsPolynomialRingsEqPred490 D.n R) : matrixLinearDef_1570 e (PureShimuraBounds.U.matrixLinearDef_486 e p) = p :=
  funext fun i => funext fun k => by simp [PureShimuraBounds.U.matrixLinearDef_486, matrixLinearDef_1570]

theorem matrix_linear_eq_lem_1738 (h : PureShimuraBounds.U.PolynomialRingsNs922 e) (R : Type) [CommRing R] (a b : IsPolynomialRingsEqPred490 E.n R) (i : Fin j) :
    matrixLinearDef_1570 e (ad E.L R a *ᵥ b) i = ad D.L R (matrixLinearDef_1570 e a i) *ᵥ matrixLinearDef_1570 e b i := by
  have := h.1 R (matrixLinearDef_1570 e a) (matrixLinearDef_1570 e b)
  rw [matrix_linear_eq_lem_8990, matrix_linear_eq_lem_8990] at this
  rw [this, matrix_linear_eq_lem_4262]

def matrixLinearDef_398 (R : Type) [CommRing R] (i : Fin j) : IsPolynomialRingsEqPred490 E.n R →ₗ[R] IsPolynomialRingsEqPred490 D.n R := LinearMap.funLeft R R fun k => e (i, k)
theorem matrix_linear_eq_lem_12640 (R : Type) [CommRing R] (i : Fin j) (a : IsPolynomialRingsEqPred490 E.n R) : matrixLinearDef_398 e R i a = matrixLinearDef_1570 e a i := rfl
end

section
variable {D : PolynomialRingsNs280}
def matrixLinearDef_1254 (U : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n where
  carrier := {x | ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U}
  add_mem' := fun {a b} ha hb u hu => by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact U.add_mem (ha u hu) (hb u hu)
  zero_mem' := fun u _ => by rw [sum_eq_zero_lem_176, zero_mulVec]; exact U.zero_mem
  smul_mem' := fun c a ha u hu => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact U.smul_mem c (ha u hu)

theorem matrix_linear_mem_lem_58 (U : MatrixLinearNs1520 D.n) : D.Sub (matrixLinearDef_1254 U) := fun x hx x' hx' u hu => by
  show ad D.L ℚ (ad D.L ℚ x *ᵥ x') *ᵥ u ∈ U
  rw [eq_sub_of_add_eq (matrix_linear_eq_lem_128 x x' u).symm]
  exact U.sub_mem (hx _ (hx' u hu)) (hx' _ (hx u hu))

theorem matrix_linear_mem_lem_1766 {U : MatrixLinearNs1520 D.n} {y₀ y : IsPolynomialRingsEqPred490 D.n ℝ} (hN : D.ArtinGaloisNs1668 U y₀) (hy : y ∈ D.submoduleAbsDef U y₀) :
    ∀ x ∈ U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := fun x hx => by
  have h : y = y₀ + (y - y₀) := (add_sub_cancel y₀ y).symm
  rw [h, matrix_linear_eq_lem_7480, add_mulVec]
  exact (matrixLinearDef_666 U).add_mem (hN.2.2 x hx) (matrix_linear_iff_lem_510 hN.2.1 _ hy.2 _ (submodule_iff_lem_144 hx))

theorem matrix_linear_mem_lem_1774 {U : MatrixLinearNs1520 D.n} {y₀ y : IsPolynomialRingsEqPred490 D.n ℝ} (hN : D.ArtinGaloisNs1668 U y₀) (hy : y ∈ D.submoduleAbsDef U y₀) : D.ArtinGaloisNs1668 U y :=
  ⟨hy.1, hN.2.1, matrix_linear_mem_lem_1766 hN hy⟩

theorem matrix_linear_mem_lem_1194 {U : MatrixLinearNs1520 D.n} {y₀ y : IsPolynomialRingsEqPred490 D.n ℝ} (hN : D.ArtinGaloisNs1668 U y₀) (hy : y ∈ D.submoduleAbsDef U y₀) (φ : ℝ →ₗ[ℚ] ℚ) :
    φ ∘ y ∈ matrixLinearDef_1254 U := fun u hu => by
  rw [← submodule_mem_lem_92]
  exact matrix_linear_iff_lem_1258.1 (matrix_linear_mem_lem_1766 hN hy u hu) φ

theorem matrix_linear_mem_lem_1314 {y : IsPolynomialRingsEqPred490 D.n ℝ} : y ∈ matrixLinearDef_666 (D.submoduleDef_14 y) := submodule_iff_lem_170.2 fun _ h => h.2

theorem matrix_linear_mem_lem_2266 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.Sub (D.submoduleDef_14 y) := submodule_mem_lem_366 fun _ h => h.1

theorem matrix_linear_mem_lem_2404 {V : MatrixLinearNs1520 D.n} {w : IsPolynomialRingsEqPred490 D.n ℝ} (h : w ∈ matrixLinearDef_666 V) : mvpoly_poly_eq_lem_10 w ∈ core_arithmetic_le_lem V :=
  convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 h (φ.comp Complex.ofRealHom.toRatAlgHom.toLinearMap)

theorem matrix_linear_eq_lem_5088 {y w : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) :
    D.pm y *ᵥ mvpoly_poly_eq_lem_10 w = (2 : ℂ)⁻¹ • (Complex.I • mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ w) + mvpoly_poly_eq_lem_10 w) := by
  have h1 : D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 w = mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ w) := by rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158]
  have h2 : D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ w) = - mvpoly_poly_eq_lem_10 w := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_10982 hy hw]; funext k; simp [mvpoly_poly_eq_lem_10]
  rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h1, h2, sub_neg_eq_add]

theorem matrix_linear_eq_zero_lem_886 {V : MatrixLinearNs1520 D.n} {y w : IsPolynomialRingsEqPred490 D.n ℝ} (hV : D.ArtinGaloisNs1668 V y) (hw : w ∈ matrixLinearDef_666 V ⊓ D.pp y) : D.pm y *ᵥ mvpoly_poly_eq_lem_10 w ∈ core_arithmetic_le_lem V := by
  rw [matrix_linear_eq_lem_5088 hV.1 hw.2]
  exact (core_arithmetic_le_lem V).smul_mem _ ((core_arithmetic_le_lem V).add_mem ((core_arithmetic_le_lem V).smul_mem _ (matrix_linear_mem_lem_2404 (matrix_linear_mem_of_submodule_lem_232 hV.2.2 w hw.1))) (matrix_linear_mem_lem_2404 hw.1))

theorem abs_eq_zero_lem_272 {y w : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) (h0 : D.pm y *ᵥ mvpoly_poly_eq_lem_10 w = 0) : w = 0 := by
  rw [matrix_linear_eq_lem_5088 hy hw, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · funext k
    have := congrArg (fun v => (v k).re) h0
    simpa [mvpoly_poly_eq_lem_10] using this

theorem finrank_le_of_submodule_lem_32 {V : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hV : D.ArtinGaloisNs1668 V y) {S : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)}
    (hS : ∀ w ∈ matrixLinearDef_666 V ⊓ D.pp y, D.pm y *ᵥ mvpoly_poly_eq_lem_10 w ∈ S) : finrank ℝ ↥(matrixLinearDef_666 V ⊓ D.pp y) ≤ 2 * finrank ℂ S := by
  let g : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℂ := ((D.pm y).mulVecLin.restrictScalars ℝ).comp (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
  have hg : ∀ w, g w = D.pm y *ᵥ mvpoly_poly_eq_lem_10 w := fun _ => rfl
  let f : ↥(matrixLinearDef_666 V ⊓ D.pp y) →ₗ[ℝ] ↥(S.restrictScalars ℝ) :=
    LinearMap.codRestrict _ (g.comp (matrixLinearDef_666 V ⊓ D.pp y).subtype) fun w => by
      show g w.1 ∈ S
      rw [hg]; exact hS w.1 w.2
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    have h0 : g a.1 = 0 := congrArg Subtype.val ha
    rw [hg] at h0
    exact Subtype.ext (abs_eq_zero_lem_272 hV.1 a.2.2 h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : finrank ℝ ↥(S.restrictScalars ℝ) = 2 * finrank ℂ S := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ↥(S.restrictScalars ℝ), Complex.finrank_real_complex,
      (Submodule.restrictScalarsEquiv ℝ ℂ (IsPolynomialRingsEqPred490 D.n ℂ) S).finrank_eq]
  omega
end

section
variable {D E : PolynomialRingsNs280} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def IsMatrixLinearIffPred106 (U : MatrixLinearNs1520 D.n) (p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ) : MatrixLinearNs1520 E.n :=
  (⨅ i, ((D.submoduleDef_14 (p i) ⊓ matrixLinearDef_1254 U).comap (matrixLinearDef_398 e ℚ i))) ⊓ ⨅ i, ⨅ i', U.comap (matrixLinearDef_398 e ℚ i - matrixLinearDef_398 e ℚ i')

theorem matrix_linear_iff_lem_940 {U : MatrixLinearNs1520 D.n} {p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ} {a : IsPolynomialRingsEqPred490 E.n ℚ} : a ∈ IsMatrixLinearIffPred106 e U p ↔
    (∀ i, matrixLinearDef_1570 e a i ∈ D.submoduleDef_14 (p i) ∧ matrixLinearDef_1570 e a i ∈ matrixLinearDef_1254 U) ∧ ∀ i i', matrixLinearDef_1570 e a i - matrixLinearDef_1570 e a i' ∈ U := by
  simp only [IsMatrixLinearIffPred106, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, matrix_linear_eq_lem_12640]

theorem matrix_linear_lt_lem_46 (hP : PureShimuraBounds.U.PolynomialRingsNs922 e) (U : MatrixLinearNs1520 D.n) (p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ) : E.Sub (IsMatrixLinearIffPred106 e U p) := by
  intro a ha b hb
  rw [matrix_linear_iff_lem_940] at ha hb ⊢
  refine ⟨fun i => ?_, fun i i' => ?_⟩ <;> simp only [matrix_linear_eq_lem_1738 e hP]
  · exact ⟨matrix_linear_mem_lem_2266 _ _ (ha.1 i).1 _ (hb.1 i).1, matrix_linear_mem_lem_58 U _ (ha.1 i).2 _ (hb.1 i).2⟩
  · have e1 : ad D.L ℚ (matrixLinearDef_1570 e a i) *ᵥ matrixLinearDef_1570 e b i - ad D.L ℚ (matrixLinearDef_1570 e a i') *ᵥ matrixLinearDef_1570 e b i' =
        ad D.L ℚ (matrixLinearDef_1570 e a i - matrixLinearDef_1570 e a i') *ᵥ matrixLinearDef_1570 e b i + ad D.L ℚ (matrixLinearDef_1570 e a i') *ᵥ (matrixLinearDef_1570 e b i - matrixLinearDef_1570 e b i') := by
      rw [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub]; abel
    rw [e1, matrix_eq_lem_1910 (matrixLinearDef_1570 e a i - matrixLinearDef_1570 e a i')]
    exact U.add_mem (U.neg_mem ((hb.1 i).2 _ (ha.2 i i'))) ((ha.1 i').2 _ (hb.2 i i'))

theorem matrix_linear_mem_lem_1282 {U : MatrixLinearNs1520 D.n} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ} (hN : D.ArtinGaloisNs1668 U y₀) (hw : ∀ i, p i ∈ D.submoduleAbsDef U y₀) :
    PureShimuraBounds.U.matrixLinearDef_486 e p ∈ matrixLinearDef_666 (IsMatrixLinearIffPred106 e U p) := by
  refine matrix_linear_iff_lem_1258.2 fun φ => (matrix_linear_iff_lem_940 e).2 ?_
  have s : ∀ i, matrixLinearDef_1570 e (φ ∘ PureShimuraBounds.U.matrixLinearDef_486 e p) i = φ ∘ p i := fun i => by
    funext k; simp [matrixLinearDef_1570, PureShimuraBounds.U.matrixLinearDef_486]
  simp only [s]
  refine ⟨fun i => ⟨matrix_linear_iff_lem_1258.1 matrix_linear_mem_lem_1314 φ, matrix_linear_mem_lem_1194 hN (hw i) φ⟩, fun i i' => ?_⟩
  have m : p i - p i' ∈ matrixLinearDef_666 U := by
    have := (matrixLinearDef_666 U).sub_mem (hw i).2 (hw i').2
    rwa [sub_sub_sub_cancel_right] at this
  have := matrix_linear_iff_lem_1258.1 m φ
  convert this using 1
  funext k; simp

theorem finrank_sum_le_lem (hP : PureShimuraBounds.U.PolynomialRingsNs922 e) (hj : 0 < j) {U : MatrixLinearNs1520 D.n} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ}
    (hN : D.ArtinGaloisNs1668 U y₀) (hw : ∀ i, p i ∈ D.submoduleAbsDef U y₀) :
    finrank ℝ ↥(matrixLinearDef_666 (IsMatrixLinearIffPred106 e U p) ⊓ E.pp (PureShimuraBounds.U.matrixLinearDef_486 e p)) ≤
      D.n + ∑ i, finrank ℝ ↥(matrixLinearDef_666 (U ⊓ D.submoduleDef_14 (p i)) ⊓ D.pp (p i)) := by
  set W := matrixLinearDef_666 (IsMatrixLinearIffPred106 e U p) ⊓ E.pp (PureShimuraBounds.U.matrixLinearDef_486 e p)
  let i₀ : Fin j := ⟨0, hj⟩
  let Ψ : ↥W →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ := (matrixLinearDef_398 e ℝ i₀).comp W.subtype
  have hK : ∀ w : ↥(LinearMap.ker Ψ), ∀ i, matrixLinearDef_1570 e w.1.1 i ∈ matrixLinearDef_666 (U ⊓ D.submoduleDef_14 (p i)) ⊓ D.pp (p i) := by
    intro w i
    have h0 : matrixLinearDef_1570 e w.1.1 i₀ = 0 := LinearMap.mem_ker.1 w.2
    constructor
    · refine matrix_linear_iff_lem_1258.2 fun φ => ?_
      have m := (matrix_linear_iff_lem_940 e).1 (matrix_linear_iff_lem_1258.1 w.1.2.1 φ)
      have z : matrixLinearDef_1570 e (φ ∘ w.1.1) i₀ = 0 := by
        show φ ∘ matrixLinearDef_1570 e w.1.1 i₀ = 0
        rw [h0]; funext k; exact φ.map_zero
      have := m.2 i i₀
      rw [z, sub_zero] at this
      exact ⟨this, (m.1 i).1⟩
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 w.1.2.2
      refine LinearMap.mem_range.2 ⟨matrixLinearDef_1570 e z i, ?_⟩
      rw [← hz]
      simp only [mulVecLin_apply]
      rw [matrix_linear_eq_lem_1738 e hP, matrix_linear_eq_lem_4262]
  let Θ : ↥(LinearMap.ker Ψ) →ₗ[ℝ] (∀ i, ↥(matrixLinearDef_666 (U ⊓ D.submoduleDef_14 (p i)) ⊓ D.pp (p i))) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((matrixLinearDef_398 e ℝ i).comp (W.subtype.comp (LinearMap.ker Ψ).subtype))
      fun w => hK w i
  have inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun w hw => by
    have h1 : ∀ i, matrixLinearDef_1570 e w.1.1 i = 0 := fun i => congrArg Subtype.val (congrFun hw i)
    have h2 : w.1.1 = 0 := by
      rw [← matrix_linear_eq_lem_8990 e w.1.1]; funext k; simp [PureShimuraBounds.U.matrixLinearDef_486, h1]
    exact Subtype.ext (Subtype.ext h2)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h3 : finrank ℝ ↥(LinearMap.range Ψ) ≤ D.n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  omega
end

theorem matrix_linear_iff_lem_274 : PureShimuraBounds.U.TensorLiouvilleNs96 := by
  intro D E j e _ hP U y₀ p hN hw
  show finrank ℝ ↥(matrixLinearDef_666 (E.submoduleDef_14 (PureShimuraBounds.U.matrixLinearDef_486 e p)) ⊓ E.pp (PureShimuraBounds.U.matrixLinearDef_486 e p)) / 2 ≤ _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hE : E.n = 0 := by simpa using (Fintype.card_congr e).symm
    have := Submodule.finrank_le (matrixLinearDef_666 (E.submoduleDef_14 (PureShimuraBounds.U.matrixLinearDef_486 e p)) ⊓ E.pp (PureShimuraBounds.U.matrixLinearDef_486 e p))
    rw [Module.finrank_fin_fun] at this
    omega
  · have hmt : E.submoduleDef_14 (PureShimuraBounds.U.matrixLinearDef_486 e p) ≤ IsMatrixLinearIffPred106 e U p := sInf_le ⟨matrix_linear_lt_lem_46 e hP U p, matrix_linear_mem_lem_1282 e hN hw⟩
    have a1 : finrank ℝ ↥(matrixLinearDef_666 (E.submoduleDef_14 (PureShimuraBounds.U.matrixLinearDef_486 e p)) ⊓ E.pp (PureShimuraBounds.U.matrixLinearDef_486 e p)) ≤
        finrank ℝ ↥(matrixLinearDef_666 (IsMatrixLinearIffPred106 e U p) ⊓ E.pp (PureShimuraBounds.U.matrixLinearDef_486 e p)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 hmt))
    have a2 := finrank_sum_le_lem e hP hj hN hw
    have a3 : ∀ i, finrank ℝ ↥(matrixLinearDef_666 (U ⊓ D.submoduleDef_14 (p i)) ⊓ D.pp (p i)) ≤
        2 * finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.submoduleDef_14 (p i)) (p i)) := fun i => by
      have hV : D.ArtinGaloisNs1668 (U ⊓ D.submoduleDef_14 (p i)) (p i) := matrix_linear_mem_lem_2098 (matrix_linear_mem_lem_1774 hN (hw i)) (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 (hw i).1))
      refine finrank_le_of_submodule_lem_32 hV fun w hw' => ?_
      have m := matrix_linear_eq_zero_lem_886 hV hw'
      rw [submodule_iff_lem_50] at m
      exact ⟨⟨m.1, LinearMap.mem_range.2 ⟨mvpoly_poly_eq_lem_10 w, rfl⟩⟩, ⟨m.2, LinearMap.mem_range.2 ⟨mvpoly_poly_eq_lem_10 w, rfl⟩⟩⟩
    have polynomial_rings_le_lem_1128 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a3 i
    rw [← Finset.mul_sum] at polynomial_rings_le_lem_1128
    omega

end PureShimuraBounds.U.CoreArithmeticNs16
