import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearEqPart2
import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisEqPart3
import Proofs.MatrixLinear.PMatrixEq466
import Proofs.SchemesCurves.MatrixLinearNs2048SchemesCurvesInj
import Proofs.ArtinGalois.MatrixLinearNs2048PrimeStruct30
import Proofs.PolynomialRings.RAbsEqZero

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1906
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P PureShimura.L
open CoreArithmeticNs3762 (WittSubspaceNs8)
open Ideal.Quotient (mk mk_surjective)
variable {s : WittSubspaceNs8} {B B₁ U U' : Type} [CommRing B] [CommRing B₁] [CommRing U] [CommRing U'] (P : MatrixLinearNs1610 B s.N s.m) (m : ℕ)
  (J : Fin s.N → Fin s.N × Fin s.N)

def PolynomialRingsNs1196 (g : CoreArithmeticNs1920 s.N U) : CoreArithmeticNs1920 s.N U :=
  of fun b c => if s.w b = 1 then ∑ k, (s.L.c c (J b).1 k : U) * g k (J b).2 else if b = c then 1 else 0
def detDef_14 (g : CoreArithmeticNs1920 s.N U) : U := m * (2 * (matrix_linear_mem_lem_2370 s.L U).det) * (g.det * (PolynomialRingsNs1196 J g).det)
abbrev IsArtinGaloisLtPred22 (s : WittSubspaceNs8) := Option (Fin s.N × Fin s.N)
abbrev MatrixLinearNs1568 (s : WittSubspaceNs8) := Option (Fin s.N ⊕ Option (Fin s.N) × Fin s.N × Fin s.N)
def artinGaloisDef_1108 (y : IsArtinGaloisLtPred22 s → U) : CoreArithmeticNs1920 s.N U := of fun i j => y (some (i, j))
def mvpoly_poly_exists_lem_76 (φ : B →+* U) (n : Fin s.N → U) (y : IsArtinGaloisLtPred22 s → U) : MatrixLinearNs1568 s → U
  | none => y none * detDef_14 m J (artinGaloisDef_1108 y) - 1
  | some (.inl b) => if s.w b = 1 then y (some (J b)) - n b else 0
  | some (.inr (none, p)) => (artinGaloisDef_1108 y * P.ad φ (φ ∘ P.h) - convexMeasureDef_422 s U * artinGaloisDef_1108 y) p.1 p.2
  | some (.inr (some i, p)) => (artinGaloisDef_1108 y * (P.c i).map φ - ad s.L U (fun a => artinGaloisDef_1108 y a i) * artinGaloisDef_1108 y) p.1 p.2
def MatrixLinearNs1282 (φ : B →+* U) (n : Fin s.N → U) (g : CoreArithmeticNs1920 s.N U) : Prop :=
  ArtinGaloisNs1534 P φ g ∧ (∀ b, s.w b = 1 → g (J b).1 (J b).2 = n b) ∧ IsUnit (detDef_14 m J g)
theorem matrix_sum_eq_lem_124 (g : CoreArithmeticNs1920 s.N U) (a : IsPolynomialRingsEqPred490 s.N U) (i j) : (ad s.L U a * g) i j = ∑ c, (∑ k, (s.L.c c i k : U) * g k j) * a c := by
  rw [ad, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc, mul_comm]; rfl
theorem matrix_linear_eq_lem_3740 (g : CoreArithmeticNs1920 s.N U) (a : IsPolynomialRingsEqPred490 s.N U) (b) :
    (PolynomialRingsNs1196 J g *ᵥ a) b = if s.w b = 1 then (ad s.L U a * g) (J b).1 (J b).2 else a b := by
  split_ifs with h <;> simp [PolynomialRingsNs1196, h, mulVec, dotProduct, matrix_sum_eq_lem_124]
theorem coreArithmeticDef_502 (L : MatrixMatrixSumStruct s.N) (ψ : U →+* U') : ψ (matrix_linear_mem_lem_2370 L U).det = (matrix_linear_mem_lem_2370 L U').det := (ψ.map_det _).trans (congrArg det (by ext; simp [matrix_linear_mem_lem_2370]))
theorem matrix_eq_lem_2756 (ψ : U →+* U') (g : CoreArithmeticNs1920 s.N U) : ψ (detDef_14 m J g) = detDef_14 m J (g.map ψ) := by
  have a : ψ.mapMatrix (matrix_linear_mem_lem_2370 s.L U) = matrix_linear_mem_lem_2370 s.L U' := by ext; simp [matrix_linear_mem_lem_2370]
  have b : ψ.mapMatrix (PolynomialRingsNs1196 J g) = PolynomialRingsNs1196 J (g.map ψ) := by ext; simp [PolynomialRingsNs1196, apply_ite ψ]
  simp only [detDef_14, map_mul, map_natCast, map_ofNat, RingHom.map_det, a, b]
  rfl
variable {P m J} {φ : B →+* U} {n : Fin s.N → U} {y y' : IsArtinGaloisLtPred22 s → U} {g g' : CoreArithmeticNs1920 s.N U}
theorem sum_prod_eq_zero_lem (ψ : U →+* U') (i) : ψ (mvpoly_poly_exists_lem_76 P m J φ n y i) = mvpoly_poly_exists_lem_76 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) i := by
  rcases i with _ | b | ⟨_ | i, p⟩
  · simp only [mvpoly_poly_exists_lem_76, map_sub, map_mul, map_one, matrix_eq_lem_2756]; rfl
  · simp [mvpoly_poly_exists_lem_76, apply_ite ψ]
  · refine congrFun₂ (show (_ - _ : CoreArithmeticNs1920 s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, matrix_linear_eq_lem_6730, core_arithmetic_eq_lem_13930]; rfl) p.1 p.2
  · refine congrFun₂ (show (_ - _ : CoreArithmeticNs1920 s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, matrix_sum_eq_lem_132]; rfl) p.1 p.2
theorem det_eq_zero_lem_2 (h : mvpoly_poly_exists_lem_76 P m J φ n y = 0) (ψ : U →+* U') : mvpoly_poly_exists_lem_76 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) = 0 :=
  funext fun i => (sum_prod_eq_zero_lem ψ i).symm.trans ((congrArg ψ (congrFun h i)).trans (map_zero ψ))
theorem det_eq_zero_lem_8 (h : IsUnit (detDef_14 m J g)) : IsUnit (m : U) ∧ CoreArithmeticNs1252 s U ∧ IsUnit g.det ∧ IsUnit (PolynomialRingsNs1196 J g).det := by
  simpa only [detDef_14, CoreArithmeticNs1252, IsUnit.mul_iff, and_assoc] using h
theorem sumDef_8 (h : mvpoly_poly_exists_lem_76 P m J φ n y = 0) : MatrixLinearNs1282 P m J φ n (artinGaloisDef_1108 y) :=
  have u : IsUnit (detDef_14 m J (artinGaloisDef_1108 y)) := .of_mul_eq_one_right _ (sub_eq_zero.1 (congrFun h none))
  ⟨matrix_linear_prop_lem_2308 ((isUnit_iff_isUnit_det _).2 (det_eq_zero_lem_8 u).2.2.1)
    (fun i => sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (some i, a, b)))))
    (sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (none, a, b))))),
    fun b e => sub_eq_zero.1 ((if_pos e).symm.trans (congrFun h (some (.inl b)))), u⟩
theorem MatrixLinearNs1282.ex (h : MatrixLinearNs1282 P m J φ n g) : ∃ y, artinGaloisDef_1108 y = g ∧ mvpoly_poly_exists_lem_76 P m J φ n y = 0 := by
  obtain ⟨u, e⟩ := h.2.2.exists_left_inv
  refine ⟨(·.elim u fun p => g p.1 p.2), rfl, funext fun i => ?_⟩
  rcases i with _ | b | ⟨_ | i, p⟩
  · exact sub_eq_zero.2 e
  · exact ite_eq_right_iff.2 fun o => sub_eq_zero.2 (h.2.1 b o)
  · exact congrFun₂ (sub_eq_zero.2 h.1.2.2) p.1 p.2
  · exact congrFun₂ (sub_eq_zero.2 (matrix_linear_eq_lem_1080 h.1 i)) p.1 p.2
theorem abs_ne_lem_66 (h : mvpoly_poly_exists_lem_76 P m J φ n y = 0) (h' : mvpoly_poly_exists_lem_76 P m J φ n y' = 0) (e : artinGaloisDef_1108 y = artinGaloisDef_1108 y') : y = y' := funext fun j => by
  rcases j with _ | p
  · exact (sumDef_8 h').2.2.mul_right_cancel ((e ▸ sub_eq_zero.1 (congrFun h none)).trans (sub_eq_zero.1 (congrFun h' none)).symm)
  · exact congrFun₂ e p.1 p.2
theorem ideal_matrix_mem_lem_2 {b : Fin s.N} (h : s.w b ≠ 1) : (((s.w b : ℕ) : U) - 1) * (((s.w b : ℕ) : U) - 1) = 1 := by
  generalize s.w b = k at h
  fin_cases k
  · simp
  · exact absurd rfl h
  · norm_num
section
variable {I : Ideal U} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (mk I)
theorem sum_eq_zero_lem_234 {M : CoreArithmeticNs1920 s.N U} {x : IsPolynomialRingsEqPred490 s.N U} {i} (h : ∀ j, M i j * x j ∈ I) : (M *ᵥ x) i ∈ I :=
  show ∑ j, M i j * x j ∈ I from I.sum_mem fun j _ => h j
theorem ideal_eq_zero_lem_16 {a : IsPolynomialRingsEqPred490 s.N U} (h : ∀ i, a i ∈ I) : q (ad s.L U a) = 0 := (matrix_sum_eq_lem_132 _ a).trans (by
  rw [show mk I ∘ a = 0 from funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)]; exact (matrixDef_478 _ _).map_zero)
include hI
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : MatrixLinearNs1282 P m J φ n g) (h' : MatrixLinearNs1282 P m J φ n g') (e : q g = q g') : g = g' := by
  obtain ⟨-, ⟨-, k⟩, u, v⟩ := det_eq_zero_lem_8 h'.2.2
  obtain ⟨-, a1, a2⟩ := artin_galois_eq_lem_1806 h.1 h'.1
  have a3 := nonsing_inv_mul_cancel_right g' g u
  have polynomial_rings_le_lem_1128 : q (g * g'⁻¹) = 1 := by rw [map_mul, e, ← map_mul, mul_nonsing_inv _ u, map_one]
  obtain ⟨D, hD⟩ : ∃ D, g * g'⁻¹ = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hD] at a1 a2 a3 polynomial_rings_le_lem_1128
  rw [map_add, map_one, add_eq_left] at polynomial_rings_le_lem_1128
  obtain ⟨a, rfl⟩ := tot_deg_ne_zero_lem_2 k (δ := D) fun x => by
    have := a1 x
    rw [add_mulVec, one_mulVec, matrix_linear_eq_lem_7480, add_mul, add_mul, mul_add, mul_add, primeDef hI (ideal_eq_zero_lem_16 (a := D *ᵥ x) fun i => sum_eq_zero_lem_234 fun j =>
      I.mul_mem_right _ (matrix_eq_zero_lem_4.1 polynomial_rings_le_lem_1128 i j)) polynomial_rings_le_lem_1128] at this
    linear_combination (norm := noncomm_ring) -this
  have polynomial_rings_le_lem_1056 : convexMeasureDef_422 s U *ᵥ a = 0 := inj_eq_lem_48 k ((matrix_eq_zero_lem_188 s a).trans (Eq.trans (by linear_combination (norm := noncomm_ring) -a2)
    (matrixDef_478 _ _).map_zero.symm))
  have : a = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 v) (funext fun b => by
    rw [mulVec_zero, matrix_linear_eq_lem_3740]
    split_ifs with o
    · have := congrFun₂ a3 (J b).1 (J b).2
      rwa [add_mul, one_mul, Matrix.add_apply, h.2.1 b o, h'.2.1 b o, add_eq_left] at this
    · rw [← one_mul (a b), ← ideal_matrix_mem_lem_2 o, mul_assoc, show _ * a b = 0 from (mulVec_diagonal _ _ _).symm.trans (congrFun polynomial_rings_le_lem_1056 b), mul_zero]
      rfl)
  rw [← a3, this, matrix_linear_eq_lem_13338, map_zero, add_zero, one_mul]
theorem artin_galois_eq_lem_6632 (ok : P.ConvexMeasureSitesNs2) {G : CoreArithmeticNs1920 s.N (U ⧸ I)} (h : MatrixLinearNs1282 P m J ((mk I).comp φ) (mk I ∘ n) G) : ∃ g, MatrixLinearNs1282 P m J φ n g ∧ q g = G := by
  have un {g : CoreArithmeticNs1920 s.N U} (e : q g = G) : IsUnit (detDef_14 m J g) := matrix_linear_eq_of_ideal_lem_44 I ((sq I).trans hI) _ (by
    rw [matrix_eq_lem_2756]; exact (show g.map (mk I) = G from e) ▸ h.2.2)
  choose g₀ e using fun i j => mk_surjective (G i j)
  obtain rfl : (of g₀).map (mk I) = G := Matrix.ext e
  obtain ⟨g, gi, c⟩ := core_arithmetic_eq_lem_3378 s B U P φ ok (det_eq_zero_lem_8 (un (g := of g₀) rfl)).2.1 I _ hI h.1
  have c := sub_eq_zero.1 ((map_sub q _ _).symm.trans (matrix_eq_zero_lem_4.2 c))
  obtain ⟨a, ha, hb⟩ : ∃ a, (∀ i, a i ∈ I) ∧ PolynomialRingsNs1196 J g *ᵥ a = fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0 :=
    ⟨(PolynomialRingsNs1196 J g)⁻¹ *ᵥ fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0, fun i => sum_eq_zero_lem_234 fun b => I.mul_mem_left _ (by
      split_ifs with o
      exacts [Ideal.Quotient.eq.1 ((h.2.1 b o).symm.trans (congrFun₂ c _ _).symm), zero_mem _]),
      by rw [mulVec_mulVec, mul_nonsing_inv _ (det_eq_zero_lem_8 (un c)).2.2.2, one_mulVec]⟩
  have hb b := (matrix_linear_eq_lem_3740 J g a b).symm.trans (congrFun hb b)
  have d := ideal_eq_zero_lem_16 ha
  have o : q (1 + ad s.L U a) = 1 := by rw [map_add, d, add_zero, map_one]
  have c' : q ((1 + ad s.L U a) * g) = (of g₀).map (mk I) := by rw [map_mul, o, one_mul]; exact c
  refine ⟨_, ⟨artin_galois_prop_lem_2432 gi ⟨ideal_eq_lem_464 hI (o ▸ isUnit_one), fun x => ?_, ?_⟩, fun b e => ?_, un c'⟩, c'⟩
  · have e1 := primeDef hI (show q (ad s.L U a * ad s.L U x - ad s.L U x * ad s.L U a) = 0 by simp only [map_sub, map_mul, d]; simp) d
    rw [add_mulVec, one_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_4996]
    linear_combination (norm := noncomm_ring) -e1
  · have e1 := matrix_eq_zero_lem_188 s a
    rw [show convexMeasureDef_422 s U *ᵥ a = 0 from funext fun b => (mulVec_diagonal _ _ _).trans (by
      by_cases e : s.w b = 1
      · simp [e]
      · simp [show a b = 0 by simpa only [if_neg e] using hb b]), matrix_linear_eq_lem_13338, map_zero] at e1
    linear_combination (norm := noncomm_ring) e1
  · have := hb b
    rw [if_pos e, if_pos e] at this
    rw [add_mul, one_mul, Matrix.add_apply, this, add_sub_cancel]
end
section
variable (P m J) (φ : B →+* B₁) (n : Fin s.N → B₁)
abbrev mvpolyPolyDef_184 := MvPolynomial (IsArtinGaloisLtPred22 s) B₁ ⧸ Ideal.span (Set.range (mvpoly_poly_exists_lem_76 P m J ((C : B₁ →+* MvPolynomial (IsArtinGaloisLtPred22 s) B₁).comp φ) (C ∘ n) X))
def polynomial_rings_eq_lem_4506 (j : IsArtinGaloisLtPred22 s) : mvpolyPolyDef_184 P m J φ n := mk _ (X j)
def matrixLinearDef_988 : B₁ →+* mvpolyPolyDef_184 P m J φ n := algebraMap _ _
theorem matrix_linear_eq_zero_lem_1130 : mvpoly_poly_exists_lem_76 P m J ((matrixLinearDef_988 P m J φ n).comp φ) (matrixLinearDef_988 P m J φ n ∘ n) (polynomial_rings_eq_lem_4506 P m J φ n) = 0 := funext fun i =>
  (sum_prod_eq_zero_lem (φ := C.comp φ) (n := C ∘ n) (y := X) (mk _) i).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
variable {P m J φ n}
theorem convex_measure_eq_lem (c : B₁ →+* U) (h : mvpoly_poly_exists_lem_76 P m J (c.comp φ) (c ∘ n) y = 0) :
    ∃ θ : mvpolyPolyDef_184 P m J φ n →+* U, θ.comp (matrixLinearDef_988 P m J φ n) = c ∧ θ ∘ polynomial_rings_eq_lem_4506 P m J φ n = y := by
  have a : (eval₂Hom c y).comp C = c := RingHom.ext (eval₂Hom_C c y)
  have b : eval₂Hom c y ∘ X = y := funext (eval₂Hom_X' c y)
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom c y) (Ideal.span_le (I := RingHom.ker _) |>.2 (Set.range_subset_iff.2 fun i =>
    (sum_prod_eq_zero_lem _ i).trans (by rw [← RingHom.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, a, b, h]; rfl))), a, b⟩
theorem matrix_linear_eq_lem_1832 {θ θ' : mvpolyPolyDef_184 P m J φ n →+* U} (a : θ.comp (matrixLinearDef_988 P m J φ n) = θ'.comp (matrixLinearDef_988 P m J φ n))
    (b : θ ∘ polynomial_rings_eq_lem_4506 P m J φ n = θ' ∘ polynomial_rings_eq_lem_4506 P m J φ n) : θ = θ' :=
  Ideal.Quotient.ringHom_ext (ringHom_ext (RingHom.congr_fun a) (congrFun b))
theorem matrix_linear_eq_zero_lem_1522 (θ : mvpolyPolyDef_184 P m J φ n →+* U) {c : B₁ →+* U} (e : θ.comp (matrixLinearDef_988 P m J φ n) = c) :
    mvpoly_poly_exists_lem_76 P m J (c.comp φ) (c ∘ n) (θ ∘ polynomial_rings_eq_lem_4506 P m J φ n) = 0 := e ▸ det_eq_zero_lem_2 (matrix_linear_eq_zero_lem_1130 P m J φ n) θ
variable (m J φ n) in
theorem schemes_curves_prop_of_mvpoly_poly_lem (ok : P.ConvexMeasureSitesNs2) : (matrixLinearDef_988 P m J φ n).Etale := RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun U _ _ I hI => ⟨fun θ θ' e => ?_, fun θ => ?_⟩, .quotient (Submodule.fg_span (Set.finite_range _))⟩
where finally
  · have a := matrix_linear_eq_zero_lem_1522 θ.toRingHom θ.comp_algebraMap
    have b := matrix_linear_eq_zero_lem_1522 θ'.toRingHom θ'.comp_algebraMap
    exact AlgHom.coe_ringHom_injective (matrix_linear_eq_lem_1832 (θ.comp_algebraMap.trans θ'.comp_algebraMap.symm)
      (abs_ne_lem_66 a b (matrix_linear_eq_of_mvpoly_poly_lem_8 ((sq I).symm.trans hI) (sumDef_8 a) (sumDef_8 b) (Matrix.ext fun i j => AlgHom.congr_fun e _))))
  · have a := matrix_linear_eq_zero_lem_1522 θ.toRingHom (c := (mk I).comp (algebraMap B₁ U)) θ.comp_algebraMap
    obtain ⟨g, h', e⟩ := artin_galois_eq_lem_6632 (φ := (algebraMap B₁ U).comp φ) (n := algebraMap B₁ U ∘ n) ((sq I).symm.trans hI) ok (sumDef_8 a)
    obtain ⟨y, rfl, h⟩ := h'.ex
    obtain ⟨η, c, rfl⟩ := convex_measure_eq_lem _ h
    exact ⟨⟨η, RingHom.congr_fun c⟩, AlgHom.coe_ringHom_injective (matrix_linear_eq_lem_1832 ((AlgHom.comp_algebraMap _).trans θ.comp_algebraMap.symm)
      (abs_ne_lem_66 (det_eq_zero_lem_2 h (mk I)) a e))⟩
end
theorem det_exists_lem_4 {K : Type} [Field K] {g : CoreArithmeticNs1920 s.N K} (u : IsUnit g) (k : IsUnit (matrix_linear_mem_lem_2370 s.L K).det) : ∃ J, (PolynomialRingsNs1196 J g).det ≠ 0 := by
  let v (p : Fin s.N × Fin s.N) (c : {b // s.w b = 1}) : K := ∑ k, (s.L.c c p.1 k : K) * g k p.2
  have e (a : IsPolynomialRingsEqPred490 s.N K) (h : ∀ b, s.w b ≠ 1 → a b = 0) (p) : v p ⬝ᵥ (fun c => a c) = (ad s.L K a * g) p.1 p.2 := by
    rw [matrix_sum_eq_lem_124, ← Fintype.sum_subtype_add_sum_subtype (s.w · = 1), Finset.sum_eq_zero fun (c : {b // ¬s.w b = 1}) _ => by
      rw [h _ c.2, mul_zero], add_zero]
    rfl
  have top : Submodule.span K (Set.range v) = ⊤ := by_contra fun o => by
    obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    let a (b : Fin s.N) : K := if h : s.w b = 1 then f fun j => if ⟨b, h⟩ = j then 1 else 0 else 0
    have r (z) : f z = z ⬝ᵥ fun c => a c := (f.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun c _ => by simp [a, c.2])
    have : a = 0 := inj_eq_lem_48 k (u.mul_right_cancel (Matrix.ext fun i j => by
      rw [← e a (fun b o => dif_neg o) (i, j), ← r, hf (Submodule.subset_span ⟨_, rfl⟩), matrix_linear_eq_lem_13338, map_zero, zero_mul]; rfl))
    exact linear_recurrence_eq_lem_96 (LinearMap.ext fun z => (r z).trans (by simp [this]))
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  let ε := Fintype.equivFinOfCardEq (α := {b // s.w b = 1}) (n := Module.finrank K (Submodule.span K (Set.range v))) (by rw [top]; simp)
  choose j hj using f1
  refine ⟨fun b => if h : s.w b = 1 then j (ε ⟨b, h⟩) else (b, b), fun o => ?_⟩
  obtain ⟨a, a0, h⟩ := exists_mulVec_eq_zero_iff.2 o
  have h b := (matrix_linear_eq_lem_3740 _ g a b).symm.trans (congrFun h b)
  have z b (o : s.w b ≠ 1) : a b = 0 := (if_neg o).symm.trans (h b)
  have : (fun c : {b // s.w b = 1} => a c) = 0 := mulVec_injective_of_isUnit (linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent K (of (f ∘ ε)).row from f2.comp ε ε.injective)) (funext fun b => by
      have := h b
      rw [if_pos b.2, dif_pos b.2, ← e a z, hj] at this
      rw [mulVec_zero]; exact this)
  exact a0 (funext fun b => if o : s.w b = 1 then congrFun this ⟨b, o⟩ else z b o)
theorem matrix_linear_eq_lem_9948 {d : Derivation ℤ U U} {a : IsPolynomialRingsEqPred490 s.N U} (h : MatrixLinearNs1282 P m J φ n g) (z : ∀ b, d (n b) = 0) (c : ArtinGaloisNs2926 P φ g d a) :
    PolynomialRingsNs1196 J g *ᵥ a = fun b => if s.w b = 1 then (g * P.convex_measure_le_lem_46 φ d) (J b).1 (J b).2 else
      (((s.w b : ℕ) : U) - 1) * (g *ᵥ (d ∘ φ ∘ P.h - P.convex_measure_le_lem_46 φ d *ᵥ φ ∘ P.h)) b := funext fun b => by
  rw [matrix_linear_eq_lem_3740]
  split_ifs with o
  · rw [← c.2, Matrix.add_apply, map_apply, h.2.1 b o, z, zero_add]
  have e : d ∘ (g *ᵥ φ ∘ P.h) = 0 := inj_eq_lem_48 (det_eq_zero_lem_8 h.2.2).2.1.2 (by rw [← matrix_eq_zero_lem_262, matrix_linear_eq_lem_9096 h.1, matrix_eq_zero_lem_174, matrix_linear_eq_lem_13338, map_zero])
  have e' : d ∘ (g *ᵥ φ ∘ P.h) = g.map d *ᵥ φ ∘ P.h + g *ᵥ d ∘ φ ∘ P.h :=
    funext fun i => congrFun₂ (matrix_eq_lem_466 d g (of fun i (_ : Unit) => φ (P.h i))) i ()
  rw [e, eq_sub_of_add_eq c.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910, matrix_linear_eq_lem_9096 h.1] at e'
  rw [show g *ᵥ (d ∘ φ ∘ P.h - P.convex_measure_le_lem_46 φ d *ᵥ φ ∘ P.h) = convexMeasureDef_422 s U *ᵥ a by rw [mulVec_sub]; linear_combination -e', convexMeasureDef_422, mulVec_diagonal,
    ← mul_assoc, ideal_matrix_mem_lem_2 o, one_mul]

variable {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {S : Finset (CoreArithmeticNs1920 s.N ℚ)}
variable (P 𝒬 S) in
structure PolynomialRingsNs2228 : Prop where
  ok : P.ConvexMeasureSitesNs2
  kl : IsUnit (matrix_linear_mem_lem_2370 s.L ℂ).det
  ex : ∀ ε : B →+* ℂ, ∃ g, MatrixLinearNs62 P 𝒬 ε g
  out : ∀ (ε : B →+* ℂ) g, ArtinGaloisNs1534 P ε g → ∃ δ ∈ S, ∀ Q ∈ 𝒬, mvpolyPolyMvpolyDef_42 P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (IsMvpolyPolyMvpolyExistsPred4 δ Q)
variable (𝒬 S) in
def ArtinGaloisMemNs (k : Type) [Field k] : Prop := ∀ δ ∈ S, ∀ Q ∈ 𝒬, ∀ e, (((IsMvpolyPolyMvpolyExistsPred4 δ Q).coeff e).num : k) = 0 → (IsMvpolyPolyMvpolyExistsPred4 δ Q).coeff e = 0
theorem coeff_iff_lem_84 : ArtinGaloisMemNs 𝒬 S ℂ := fun _ _ _ _ _ h => Rat.num_eq_zero.1 (Int.cast_eq_zero.1 h)
theorem det_card_iff_lem (gi : ArtinGaloisNs1534 P φ g) (ψ : U →+* U') : MatrixLinearNs62 P 𝒬 (ψ.comp φ) (g.map ψ) ↔ ∀ Q ∈ 𝒬, ∀ e, ψ ((mvpolyPolyMvpolyDef_42 P φ g Q).coeff e) = 0 :=
  (and_iff_right (matrix_linear_prop_lem_448 P gi ψ)).trans (forall₂_congr fun Q _ => by
    rw [← mvpoly_poly_iff_lem_138 P (matrix_linear_prop_lem_448 P gi ψ).1, ← mvpoly_poly_eq_lem_826 P φ g gi.1, MvPolynomial.ext_iff]
    simp only [coeff_map]
    rfl)
variable (P 𝒬 J) in
def CoreArithmeticOneNs (ε : B →+* ℂ) (n : Fin s.N → ℂ) (y : IsArtinGaloisLtPred22 s → ℂ) : Prop := mvpoly_poly_exists_lem_76 P 1 J ε n y = 0 ∧ MatrixLinearNs62 P 𝒬 ε (artinGaloisDef_1108 y)
variable (hy : PolynomialRingsNs2228 P 𝒬 S)
include hy
theorem artin_galois_eq_lem_8610 (gi : ArtinGaloisNs1534 P φ g) : ∃ r : U, (∀ θ : U →+* ℂ, θ r ≠ 0 → MatrixLinearNs62 P 𝒬 (θ.comp φ) (g.map θ)) ∧
    ∀ (k : Type) [Field k] (θ : U →+* k), ArtinGaloisMemNs 𝒬 S k → MatrixLinearNs62 P 𝒬 (θ.comp φ) (g.map θ) → θ r ≠ 0 := by
  classical
  choose! Q hQ e he using fun δ (h : ∃ Q ∈ 𝒬, ∃ e, (IsMvpolyPolyMvpolyExistsPred4 δ Q).coeff e ≠ 0) => h
  refine ⟨∏ δ ∈ S with ∃ Q ∈ 𝒬, ∃ e, (IsMvpolyPolyMvpolyExistsPred4 δ Q).coeff e ≠ 0, (((IsMvpolyPolyMvpolyExistsPred4 δ (Q δ)).coeff (e δ)).den * (mvpolyPolyMvpolyDef_42 P φ g (Q δ)).coeff (e δ) -
    ((IsMvpolyPolyMvpolyExistsPred4 δ (Q δ)).coeff (e δ)).num), fun θ h => ?_, fun k _ θ z h => ?_⟩
  · obtain ⟨δ, d, o⟩ := hy.out _ _ (matrix_linear_prop_lem_448 P gi θ)
    have o Q (q : Q ∈ 𝒬) e : θ ((mvpolyPolyMvpolyDef_42 P φ g Q).coeff e) = ((IsMvpolyPolyMvpolyExistsPred4 δ Q).coeff e : ℚ) := by
      rw [← coeff_map, mvpoly_poly_eq_lem_826 P φ g gi.1, o Q q, coeff_map]; rfl
    refine (det_card_iff_lem gi θ).2 fun Q' q e' => by_contra fun u => h ?_
    have b : ∃ Q ∈ 𝒬, ∃ e, (IsMvpolyPolyMvpolyExistsPred4 δ Q).coeff e ≠ 0 := ⟨Q', q, e', fun v => u (by rw [o Q' q, v, Rat.cast_zero])⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨d, b⟩) ?_
    rw [map_sub, map_mul, o _ (hQ δ b), map_natCast, map_intCast, sub_eq_zero]
    exact_mod_cast Rat.den_mul_eq_num _
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun δ d => ?_
    obtain ⟨d, b⟩ := Finset.mem_filter.1 d
    rw [map_sub, map_mul, (det_card_iff_lem gi θ).1 h _ (hQ δ b), mul_zero, zero_sub, neg_ne_zero, map_intCast]
    exact mt (z δ d _ (hQ δ b) _) (he δ b)
theorem artin_galois_eq_lem_3022 {φ : B →+* B₁} {n : Fin s.N → B₁} (c : B₁ →+* ℂ) {y} (h : CoreArithmeticOneNs P J 𝒬 (c.comp φ) (c ∘ n) y) :
    ∃ (r : mvpolyPolyDef_184 P 1 J φ n) (b : B₁), c b ≠ 0 ∧ (∀ (θ : mvpolyPolyDef_184 P 1 J φ n →+* ℂ) x, θ.comp (matrixLinearDef_988 P 1 J φ n) = x → θ r ≠ 0 →
      CoreArithmeticOneNs P J 𝒬 (x.comp φ) (x ∘ n) (θ ∘ polynomial_rings_eq_lem_4506 P 1 J φ n)) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : B₁ →+* k), x b ≠ 0 →
        ∃ θ : mvpolyPolyDef_184 P 1 J φ n →+* k, θ.comp (matrixLinearDef_988 P 1 J φ n) = x ∧ θ r ≠ 0 := by
  obtain ⟨θ, rfl, rfl⟩ := convex_measure_eq_lem c h.1
  obtain ⟨r, r1, r2⟩ := artin_galois_eq_lem_8610 hy (sumDef_8 (matrix_linear_eq_zero_lem_1130 P 1 J φ n)).1
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := PolynomialRingsNs526.R.val_lt_lem_294 (schemes_curves_prop_of_mvpoly_poly_lem 1 J φ n hy.ok) r _ (RingHom.ker_isPrime θ) (r2 ℂ θ coeff_iff_lem_84 h.2)
  exact ⟨r, b, mvpoly_poly_eq_lem_1986, fun η x e u => ⟨matrix_linear_eq_zero_lem_1522 η e, e ▸ r1 η u⟩, polynomial_rings_eq_lem_4406⟩
theorem convexMeasureDef_24 (ε : B →+* ℂ) : ∃ J, ∃ b : MvPolynomial (Fin s.N) ℂ, b ≠ 0 ∧ ∀ n, eval n b ≠ 0 → ∃ y, CoreArithmeticOneNs P J 𝒬 ε n y := by
  obtain ⟨g, h⟩ := hy.ex ε
  obtain ⟨J, d⟩ := det_exists_lem_4 h.1.1 hy.kl
  obtain ⟨y, rfl, e⟩ := MatrixLinearNs1282.ex (m := 1) (J := J) ⟨h.1, fun _ _ => rfl, ((Nat.cast_ne_zero.2 one_ne_zero).isUnit.mul
    (two_ne_zero.isUnit.mul hy.kl)).mul (((isUnit_iff_isUnit_det _).1 h.1.1).mul d.isUnit)⟩
  have a (n : Fin s.N → ℂ) : (eval n).comp (C.comp ε) = ε ∧ eval n ∘ X = n := ⟨RingHom.ext fun _ => eval_C _, funext eval_X⟩
  obtain ⟨r, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := artin_galois_eq_lem_3022 hy (φ := C.comp ε) (n := X) (eval _) (by rw [(a _).1, (a _).2]; exact ⟨e, h⟩)
  refine ⟨J, b, fun o => mvpoly_poly_eq_lem_1986 (o ▸ map_zero _), fun n u => ?_⟩
  obtain ⟨θ, u, v⟩ := polynomial_rings_eq_lem_3516 ℂ _ u
  have := polynomial_rings_eq_lem_4406 θ _ u v
  rw [(a _).1, (a _).2] at this
  exact ⟨_, this⟩
variable [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
theorem SchemesCurvesNs32 {G : Set (Fin s.N → ℕ)} (hG : ∀ ε : B →+* ℂ, ∃ J, ∃ n ∈ G, ∃ y, CoreArithmeticOneNs P J 𝒬 ε (Nat.cast ∘ n) y) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (M : V) → ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧
      CoreArithmeticOneNs P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨M, M0, h⟩ : ∃ M : ℤ, M ≠ 0 ∧ (M : B) ∈ Ideal.span {b | ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (x b) →
      ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧ CoreArithmeticOneNs P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y} := by
    by_contra! o
    obtain ⟨ε, o⟩ := matrix_linear_le_of_ideal_lem_40 _ o
    obtain ⟨J, n, hn, y, h⟩ := hG ε
    have a (x : B →+* ℂ) : x ∘ Nat.cast ∘ n = Nat.cast ∘ n := funext fun _ => map_natCast _ _
    obtain ⟨r, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := artin_galois_eq_lem_3022 hy (φ := .id B) (n := Nat.cast ∘ n) ε (a ε ▸ h)
    refine mvpoly_poly_eq_lem_1986 (o (Ideal.subset_span fun V x u => ?_))
    have := PolynomialRingsNs526.R.polynomial_rings_eq_lem_902 (V := V)
    obtain ⟨θ, c, v⟩ := polynomial_rings_eq_lem_3516 _ ((IsLocalRing.residue V).comp x) (u.map (IsLocalRing.residue V)).ne_zero
    obtain ⟨η, ⟨rfl, rfl⟩, -⟩ := PolynomialRingsNs526.R.schemes_curves_eq_lem_1304 (schemes_curves_prop_of_mvpoly_poly_lem 1 J _ _ hy.ok) V x θ c
    exact ⟨J, n, hn, _, fun j => (η _).2, a _ ▸ polynomial_rings_eq_lem_4406 (V.subtype.comp η) _ rfl fun z => v (by
      rw [RingHom.comp_apply, show η r = 0 from Subtype.ext z, map_zero])⟩
  exact ⟨M, M0, fun V x u => by_contra fun o => (Ideal.span_le (I := (IsLocalRing.maximalIdeal V).comap x)).2
    (by exact fun b q v => o (q V x v)) h (map_intCast x M ▸ u)⟩
theorem ideal_prop_lem_46 (matrix_linear_le_lem_2338 : φ.Etale) (gi : ArtinGaloisNs1534 P φ g) {k : Type} [Field k] (θ : U →+* k) (z : ArtinGaloisMemNs 𝒬 S k) (h : MatrixLinearNs62 P 𝒬 (θ.comp φ) (g.map θ)) :
    ∃ r, θ r ≠ 0 ∧ ∀ (U' : Type) [CommRing U'] (ψ : U →+* U'), IsRegular (ψ r) → MatrixLinearNs62 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  obtain ⟨r, r1, r2⟩ := artin_galois_eq_lem_8610 hy gi
  have matrix_linear_le_lem_2338 := (φ.etale_iff_formallyUnramified_and_smooth.1 matrix_linear_le_lem_2338).2
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  have := matrix_linear_eq_lem_1020 schemes_curves_eq_lem_2516 φ matrix_linear_le_lem_2338
  have := MatrixLinearStruct280 φ (RingHom.smooth_def.1 matrix_linear_le_lem_2338).2
  refine ⟨r, r2 k θ z h, fun U' _ ψ u => (det_card_iff_lem gi ψ).2 fun Q q e => u.left.mul_left_eq_zero_iff.1 ?_⟩
  rw [← map_mul, matrix_linear_eq_zero_lem_1556 (matrix_linear_ne_zero_lem_716 φ matrix_linear_le_lem_2338) (r * _) fun η => ?_, map_zero]
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun v => (det_card_iff_lem gi η).1 (r1 η v) Q q e
theorem matrix_linear_prop_of_prime_lem_14 {p e : ℕ} (hp : p.Prime) (he : 0 < e) {k : Type} [Field k] [CharP k p] {x : B →+* k} (hx : ∀ a, x a ^ p ^ e = x a)
    {g : CoreArithmeticNs1920 s.N k} (h : MatrixLinearNs62 P 𝒬 x g) (un : CoreArithmeticNs1252 s k) (z : ArtinGaloisMemNs 𝒬 S k) (lang : ∀ g : CoreArithmeticNs1920 s.N k, Lie.MatrixLinearNs34 s.L g → Commute g (convexMeasureDef_422 s k) →
      (∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : CoreArithmeticNs1920 s.N k, Lie.MatrixLinearNs34 s.L u ∧ Commute u (convexMeasureDef_422 s k) ∧
        (∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u) :
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : CoreArithmeticNs1920 s.N U) (y : U →+* k), ι.Etale ∧ MatrixLinearNs62 P 𝒬 ι g ∧ y.comp ι = x ∧
      ∀ r, y r ^ p ^ e = y r := by
  have := ExpChar.prime (R := k) hp
  have fx : (iterateFrobenius k p e).comp x = x := RingHom.ext hx
  have h' := fx ▸ matrix_linear_prop_of_mvpoly_poly_lem_518 h (iterateFrobenius k p e)
  obtain ⟨a1, a2, a3⟩ := artin_galois_eq_lem_1806 h'.1 h.1
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := lang _ ⟨a1, a2⟩ a3 fun Q q => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_246, h'.2 Q q]; exact sub_eq_zero.1 ((mvpoly_poly_iff_lem_138 P h.1.1).2 (h.2 Q q))
  have i : MatrixLinearNs62 P 𝒬 x (u * g) := ⟨artin_galois_prop_lem_2432 h.1 ⟨u1.1, u1.2, core_arithmetic_eq_lem_20322⟩, fun Q q => by rw [matrix_linear_eq_of_mvpoly_poly_lem_246, wittMvpolyPolyDef_84 Q q, ← mvpoly_poly_eq_lem_1464, h.2 Q q]⟩
  have f : (u * g).map (iterateFrobenius k p e) = u * g := by
    conv_rhs => rw [← u4, mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.1.1)]
    exact Matrix.map_mul
  obtain ⟨y, ⟨rfl, y2⟩, h_val_hyp_172⟩ := matrix_linear_eq_of_mvpoly_poly_lem_428 P (C ((2 * (matrix_linear_mem_lem_2370 s.L ℤ).det.natAbs : ℕ) : B) * 1) x _ i.1 (by
    have : (matrix_linear_mem_lem_2370 s.L k).det = ((matrix_linear_mem_lem_2370 s.L ℤ).det : k) := ((Int.castRingHom k).map_det _).symm
    rw [mul_one, eval₂Hom_C, map_natCast, Nat.cast_mul]
    refine un.1.mul (Ne.isUnit fun o => un.2.ne_zero ?_)
    rw [this, ← Int.sign_mul_natAbs (det _), Int.cast_mul, Int.cast_natCast, o, mul_zero])
  obtain ⟨U, _, ψ, η, mvpoly_poly_eq_lem_1986, rfl, polynomial_rings_eq_lem_3516⟩ := artin_galois_eq_lem_5162 B _ k _ y p e hp he (matrix_linear_prop_of_det_lem_6 core_arithmetic_eq_lem_3378 P hy.ok 1 _
    (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))) (dvd_mul_right _ _)) (RingHom.congr_fun
      (h_val_hyp_172 ((iterateFrobenius k p e).comp y) ⟨fx, (congrArg (·.map (iterateFrobenius k p e)) y2).trans f⟩))
  obtain ⟨r, r1, r2⟩ := ideal_prop_lem_46 hy mvpoly_poly_eq_lem_1986 (matrix_linear_prop_lem_448 P (matrix_linear_eq_zero_lem_1290 P _) ψ) η z (y2 ▸ i :)
  have c := IsLocalization.Away.lift_comp (S := Localization.Away r) r r1.isUnit
  exact ⟨Localization.Away r, _, _, _, _, PolynomialRingsNs526.R.schemes_curves_eq_lem_3942 mvpoly_poly_eq_lem_1986 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)),
    r2 _ _ (IsLocalization.Away.algebraMap_isUnit r).isRegular, RingHom.ext fun _ => RingHom.congr_fun c _, RingHom.congr_fun
      (IsLocalization.ringHom_ext (.powers r) (j := (iterateFrobenius k p e).comp _) (by
        rw [RingHom.comp_assoc, c]; exact RingHom.ext polynomial_rings_eq_lem_3516))⟩
variable {M : ℕ} (complexAnalyticDef_58 : PolynomialRingsNs526.MatrixLinearNs2828 (algebraMap B (Localization.Away (M : B)) ∘ P.t))
include complexAnalyticDef_58
theorem comp (d : M ∣ m) {V : ValuationSubring ℂ} (x : B →+* V) (u : IsUnit (m : V)) {n : Fin s.N → ℕ} {y} (v : ∀ j, y j ∈ V)
    (h : CoreArithmeticOneNs P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y) : ∃ (e : mvpolyPolyDef_184 P m J (.id B) (Nat.cast ∘ n)) (η : Localization.Away e →+* V),
      IsIdempotentElem e ∧ IsDomain (Localization.Away e) ∧ η.comp ((algebraMap _ _).comp (matrixLinearDef_988 P m J (.id B) (Nat.cast ∘ n))) = x ∧
        MatrixLinearNs62 P 𝒬 ((algebraMap _ (Localization.Away e)).comp (matrixLinearDef_988 P m J (.id B) (Nat.cast ∘ n)))
          (artinGaloisDef_1108 (algebraMap _ (Localization.Away e) ∘ polynomial_rings_eq_lem_4506 P m J (.id B) (Nat.cast ∘ n : _ → B))) := by
  lift y to IsArtinGaloisLtPred22 s → V using v
  have a : MatrixLinearNs1282 P 1 J x (x ∘ Nat.cast ∘ n) (artinGaloisDef_1108 y) := sumDef_8 (funext fun i => Subtype.ext ((sum_prod_eq_zero_lem V.subtype i).trans (by
    rw [show V.subtype ∘ x ∘ Nat.cast ∘ n = Nat.cast ∘ n from funext fun _ => map_natCast (V.subtype.comp x) _]
    exact congrFun h.1 i)))
  obtain ⟨-, a1, a2, a3⟩ := det_eq_zero_lem_8 a.2.2
  obtain ⟨y', b, c⟩ := MatrixLinearNs1282.ex (m := m) ⟨a.1, a.2.1, (u.mul (a1.1.mul a1.2)).mul (a2.mul a3)⟩
  obtain ⟨θ, rfl, rfl⟩ := convex_measure_eq_lem (φ := .id B) x c
  have measurableDef_2 := schemes_curves_prop_of_mvpoly_poly_lem m J (.id B) (Nat.cast ∘ n) hy.ok
  have gi := sumDef_8 (matrix_linear_eq_zero_lem_1130 P m J (.id B) (Nat.cast ∘ n))
  have l := IsLocalization.Away.lift_comp (S := Localization.Away (M : B)) (g := matrixLinearDef_988 P m J (.id B) (Nat.cast ∘ n)) (M : B)
    (by rw [map_natCast]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (det_eq_zero_lem_8 gi.2.2).1)
  obtain ⟨E, e1, e2⟩ := PolynomialRingsNs526.R.val_mem_lem _ _ _ ((PolynomialRingsNs526.R.matrix_iff_lem_170 complexAnalyticDef_58 _).2 (ArtinGaloisNs1838.E.witt_subspace_prop_lem_2 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway (M : B)))
    (l ▸ measurableDef_2))) 0 (.inl rfl)
  obtain ⟨e, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := e2 V θ (by simp)
  obtain ⟨matrix_linear_eq_lem_8308, -, core_arithmetic_eq_lem_18972, -⟩ := e1 e matrix_linear_eq_lem_9940
  obtain ⟨r, r1, r2⟩ := ideal_prop_lem_46 hy measurableDef_2 gi.1 (V.subtype.comp θ) coeff_iff_lem_84 (by
    have := h.2
    rwa [show artinGaloisDef_1108 (fun i => (y i : ℂ)) = _ from (congrArg (Matrix.map · V.subtype) b).symm] at this)
  have l := IsLocalization.Away.lift_comp (S := Localization.Away e) (g := θ) e (matrix_linear_eq_lem_662 ▸ isUnit_one)
  exact ⟨e, _, sub_eq_zero.1 (by simpa using matrix_linear_eq_lem_8308), core_arithmetic_eq_lem_18972, RingHom.ext fun _ => RingHom.congr_fun l _, r2 _ _ (.of_ne_zero fun o => r1 (by
    rw [← l, RingHom.comp_apply, RingHom.comp_apply, o, map_zero, map_zero]))⟩
omit hy [Algebra.FiniteType ℤ B] in
theorem IsCoreArithmeticEqPred10 (M0 : M ≠ 0) {t : Fin s.m → ℂ} (ht : AlgebraicIndependent ℤ t) : ∃ ε : B →+* ℂ, Function.Injective ε := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero (R := B) |>.2 M0)
  have := IsLocalization.isDomain_localization l
  obtain ⟨y, -, e⟩ := PolynomialRingsNs526.R.matrix_linear_nonempty_lem_12 complexAnalyticDef_58 (aeval t).toRingHom Ideal.isPrime_bot (((RingHom.injective_iff_ker_eq_bot _).1
    ((injective_iff_map_eq_zero _).2 fun a o => by_contra fun z => (PolynomialRingsNs526.R.surj_exists_lem_10 complexAnalyticDef_58 (.of_ne_zero z)).ne_zero o)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 ht).symm)
  exact ⟨y.comp (algebraMap _ _), ((RingHom.injective_iff_ker_eq_bot y).2 e).comp (IsLocalization.injective _ l)⟩

end PureShimuraBounds.C.PolynomialRingsNs1906
