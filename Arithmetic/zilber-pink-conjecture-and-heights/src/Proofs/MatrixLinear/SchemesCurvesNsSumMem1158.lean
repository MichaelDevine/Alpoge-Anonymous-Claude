import Mathlib
import Proofs.ArtinGalois.SchemesCurvesNsPolynomialRingsLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs
open PureShimura.ArtinGaloisNs1350

theorem sum_mem_lem_1158 {F : Type} [Field F] {ι : Type} (s : Finset ι) (r : ι → F)
    (e : ι → Derivation ℤ F F) (x : F) :
    (∑ a ∈ s, r a • e a) x = ∑ a ∈ s, r a * e a x := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
    smul_eq_mul]

theorem sum_eq_lem_1016 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Derivation ℤ Ω Ω) :
    ∃ c : Fin n → Ω, ∀ f : F, D (φ f) = ∑ a, c a * φ (d a f) := by
  letI : Algebra F Ω := φ.toAlgebra
  let Λ : KaehlerDifferential ℤ F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun a => (d a).liftKaehlerDifferential
  have hΛ : ∀ f : F, Λ (KaehlerDifferential.D ℤ F f) = fun a => d a f := by
    intro f; funext a
    simp only [Λ, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  have det_exists_lem_30 : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ω hω
    have core_arithmetic_eq_lem_7230 : ∀ μ : Module.Dual F (KaehlerDifferential ℤ F), μ ω = 0 := by
      intro μ
      have hμ : μ = ∑ a, d.repr (μ.compDer (KaehlerDifferential.D ℤ F)) a •
          (d a).liftKaehlerDifferential := by
        refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ F) (fun x => ?_)
        have h1 : μ (KaehlerDifferential.D ℤ F x) = (μ.compDer (KaehlerDifferential.D ℤ F)) x := rfl
        conv_lhs => rw [h1, ← d.sum_repr (μ.compDer (KaehlerDifferential.D ℤ F))]
        rw [sum_mem_lem_1158, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
      rw [hμ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [LinearMap.smul_apply]
      have e : (d a).liftKaehlerDifferential ω = Λ ω a := rfl
      rw [e, hω]; simp
    first
    | exact (Module.forall_dual_apply_eq_zero_iff F ω).1 core_arithmetic_eq_lem_7230
    | exact (Module.forall_dual_apply_eq_zero_iff F).1 core_arithmetic_eq_lem_7230
    | exact Module.eq_zero_of_forall_dual_eq_zero F core_arithmetic_eq_lem_7230
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ det_exists_lem_30
  let δ : Derivation ℤ F Ω := D.compAlgebraMap F
  refine ⟨fun a => δ.liftKaehlerDifferential (G (Pi.single a 1)), fun f => ?_⟩
  have e1 : D (φ f) = δ.liftKaehlerDifferential (KaehlerDifferential.D ℤ F f) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have e2 : KaehlerDifferential.D ℤ F f = G (Λ (KaehlerDifferential.D ℤ F f)) :=
    (LinearMap.congr_fun hG (KaehlerDifferential.D ℤ F f)).symm
  have matrix_linear_eq_lem_9940 : (fun a => d a f) = ∑ a, d a f • (Pi.single a (1 : F) : Fin n → F) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, hΛ, matrix_linear_eq_lem_9940, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, Algebra.smul_def]
  exact mul_comm _ _

def matrixMatrixDef_310 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons 1 v : Fin (n + 1) → Ω)
    (fun a => (Fin.cons 0 (fun b => y * P a b) : Fin (n + 1) → Ω)) : Fin (n + 1) → Fin (n + 1) → Ω)

def matrixDef_422 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons q (fun _ => 0) : Fin (n + 1) → Ω)
    (fun a => (Fin.cons (w a) (fun b => if a = b then 1 else 0) : Fin (n + 1) → Ω)) :
      Fin (n + 1) → Fin (n + 1) → Ω)

def matrixDef_880 {Ω : Type} [Field Ω] {n : ℕ} (u : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of fun i => (Fin.cons (u i) (c i) : Fin (n + 1) → Ω)

theorem det_eq_of_matrix_lem_150 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    (matrixMatrixDef_310 y v P).det = y ^ n * P.det := by
  have h0 : ∀ i : Fin n, matrixMatrixDef_310 y v P i.succ 0 = 0 := by intro i; simp [matrixMatrixDef_310]
  have hs : (matrixMatrixDef_310 y v P).submatrix (Fin.succAbove 0) Fin.succ = y • P := by
    ext a b; simp [matrixMatrixDef_310, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_smul,
    Fintype.card_fin]
  simp [matrixMatrixDef_310]

theorem det_eq_zero_lem_28 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) : (matrixDef_422 q w).det = q := by
  have h0 : ∀ j : Fin n, matrixDef_422 q w 0 j.succ = 0 := by intro j; simp [matrixDef_422]
  have hs : (matrixDef_422 q w).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext a b; simp [matrixDef_422, Fin.succAbove_zero, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_one]
  simp [matrixDef_422]

theorem matrix_linear_eq_of_sum_lem_8 {Ω : Type} [Field Ω] {n : ℕ} (u u' : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω)
    (q : Ω) (w : Fin n → Ω) (hu : ∀ i, u' i = u i * q + ∑ a, c i a * w a) :
    matrixDef_880 u' c = matrixDef_880 u c * matrixDef_422 q w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [matrixDef_880, matrixDef_422, hu]
  · simp [matrixDef_880, matrixDef_422]

theorem matrix_eq_of_sum_lem_2 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Fin n → Derivation ℤ F F) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (c : Fin (n + 1) → Fin n → Ω) (hc : ∀ i f, D i (φ f) = ∑ a, c i a * φ (d a f))
    (Z : Fin (n + 1) → Ω) (s : Fin n → F) (IsConvexMeasureExistsPred82 : ∀ b, Z b.succ = Z 0 * φ (s b)) :
    (Matrix.of fun i b => D i (Z b)) = matrixDef_880 (fun i => D i (Z 0)) c *
      matrixMatrixDef_310 (Z 0) (fun b => φ (s b)) ((Matrix.of fun a b => d a (s b)).map φ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [matrixDef_880, matrixMatrixDef_310]
  · simp only [matrixDef_880, matrixMatrixDef_310, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.map_apply]
    rw [IsConvexMeasureExistsPred82 b, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x : Fin n, c i x * (Z 0 * φ (d x (s b))) = Z 0 * (c i x * φ (d x (s b))) :=
      fun x => by ring
    simp only [e]
    ring

theorem matrix_det_eq_lem_382 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (Y Y' : Fin (n + 1) → Ω) (t t' : Fin n → F) (r : F)
    (ht : ∀ b, φ (t b) = Y b.succ / Y 0) (ht' : ∀ b, φ (t' b) = Y' b.succ / Y' 0)
    (hr : φ r = Y' 0 / Y 0) (h1 : (Matrix.of fun i b => D i (Y b)) = 1) :
    Y' 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det =
      Y 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t b)).det *
        (Matrix.of fun i b => D i (Y' b)).det := by
  have h_mem_hyp_2608 : Y 0 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h1 0) 0
    simp [h0] at e
  choose c hc using fun i => sum_eq_lem_1016 φ d (D i)
  have key : ∀ (Z : Fin (n + 1) → Ω) (s : Fin n → F), Z 0 ≠ 0 → (∀ b, φ (s b) = Z b.succ / Z 0) →
      (Matrix.of fun i b => D i (Z b)).det =
        (matrixDef_880 (fun i => D i (Z 0)) c).det * (Z 0 ^ n * φ (Matrix.of fun a b => d a (s b)).det) := by
    intro Z s h_diff_hyp hs
    have IsConvexMeasureExistsPred82 : ∀ b, Z b.succ = Z 0 * φ (s b) := by
      intro b; rw [hs b, mul_div_left_comm, div_self h_diff_hyp, mul_one]
    rw [matrix_eq_of_sum_lem_2 φ d D c hc Z s IsConvexMeasureExistsPred82, Matrix.det_mul, det_eq_of_matrix_lem_150, RingHom.map_det]
    rfl
  have detDef_12 := key Y t h_mem_hyp_2608 ht
  rw [h1, Matrix.det_one] at detDef_12
  by_cases h_step_hyp_41120 : Y' 0 = 0
  · have hz : (Matrix.of fun i b => D i (Y' b)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [h_step_hyp_41120])
    rw [hz, h_step_hyp_41120]; simp
  · have h_step_hyp_55752 : Y' 0 = Y 0 * φ r := by rw [hr, mul_div_left_comm, div_self h_mem_hyp_2608, mul_one]
    have h_eq_hyp_2396 := key Y' t' h_step_hyp_41120 ht'
    have hGK : matrixDef_880 (fun i => D i (Y' 0)) c =
        matrixDef_880 (fun i => D i (Y 0)) c * matrixDef_422 (φ r) (fun a => Y 0 * φ (d a r)) := by
      apply matrix_linear_eq_of_sum_lem_8
      intro i
      show D i (Y' 0) = D i (Y 0) * φ r +  ∑ a, c i a * (Y 0 * φ (d a r))
      rw [h_step_hyp_55752, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      have e : ∀ x : Fin n, c i x * (Y 0 * φ (d x r)) = Y 0 * (c i x * φ (d x r)) :=
        fun x => by ring
      simp only [e]; ring
    rw [hGK, Matrix.det_mul, det_eq_zero_lem_28] at h_eq_hyp_2396
    rw [h_eq_hyp_2396, h_step_hyp_55752]
    linear_combination ((Y 0 * φ r) ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det) * detDef_12

theorem matrix_linear_ne_zero_lem_392 (T : CombinatoricsGraphNs618) {f f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := by
  by_contra coeff_ne_zero_of_val_lem
  have h0 : f - f' ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  have hl : LinearIndepOn AlgebraicNumbers id ({f - f'} : Set T.R) := by
    first
    | exact LinearIndepOn.singleton h0
    | exact (linearIndepOn_singleton_iff AlgebraicNumbers).mpr h0
  have hc := T.ind _ hl
  have hz : (fun x => T.ev x (f - f')) = 0 := by funext x; simp [map_sub, h x]
  exact LinearIndependent.ne_zero (⟨f - f', Set.mem_singleton _⟩ : ({f - f'} : Set T.R)) hc hz

theorem matrix_linear_prop_lem_2330 (T : CombinatoricsGraphNs618) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[AlgebraicNumbers] T.R} (hP : PolynomialRingsNs1260 s g Φ) {j : ℕ} {f : T.R}
    (hf : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (Φ f) := by
  intro u x
  show T.ev (u • x) (Φ f) = u.1 ^ j * T.ev x (Φ f)
  rw [hP (u • x) f, hP x f, T.polynomialRingsDef_124 g u x, smul_smul, mul_comm s u, ← smul_smul]
  exact hf u (s • g • x)

theorem matrix_linear_mem_lem_1740 (T : CombinatoricsGraphNs618) {j : ℕ} {p q : T.R} (hp : T.PolynomialRingsNs64 j p) (hq : T.PolynomialRingsNs64 j q) :
    T.ι p / T.ι q ∈ T.φ.range := (T.matrix_linear_iff_lem_150 _).2 ⟨j, p, q, hp, hq, rfl⟩

theorem abs_eq_lem_1312 (T : CombinatoricsGraphNs618) (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := by
  first
  | exact IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f
  | simp [CombinatoricsGraphNs618.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem matrix_linear_eq_lem_5490 (T : CombinatoricsGraphNs618) (Φ : T.R ≃+* T.R) (p q : T.R) :
    T.ext Φ (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := by
  rw [map_div₀, abs_eq_lem_1312, abs_eq_lem_1312]

theorem matrix_linear_eq_lem_10382 (T : CombinatoricsGraphNs618) (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) (f : T.R) :
    T.ext Φ.toRingEquiv (T.ι f) = T.ι (Φ f) := abs_eq_lem_1312 T _ f

theorem matrix_linear_eq_lem_6554 (T : CombinatoricsGraphNs618) (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) (p q : T.R) :
    T.ext Φ.toRingEquiv (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := matrix_linear_eq_lem_5490 T _ p q

theorem matrix_linear_eq_lem_13064 (T : CombinatoricsGraphNs618) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : AlgebraicNumbers}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) {j : ℕ} {f : T.R}
    (hf : T.PolynomialRingsNs64 j f) : Ψ f = algebraMap AlgebraicNumbers T.R (a ^ j) * f := by
  apply matrix_linear_ne_zero_lem_392 T
  intro x
  rw [hΨ, map_mul (T.ev x), AlgHom.commutes, show T.ev (s • x) f = s.1 ^ j * T.ev x f from hf s x]
  simp [ha]

theorem matrix_linear_mem_lem_772 (T : CombinatoricsGraphNs618) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : AlgebraicNumbers}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) :
    ∀ y ∈ T.φ.range, T.ext Ψ y = y := by
  intro y hy
  obtain ⟨j, p, q, hp, hq, rfl⟩ := (T.matrix_linear_iff_lem_150 y).1 hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by rw [← ha]; rfl)
  have coeff_ne_zero_of_val_lem : T.ι (algebraMap AlgebraicNumbers T.R (a ^ j)) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω),
      map_ne_zero_iff _ (algebraMap AlgebraicNumbers T.R).injective]
    exact pow_ne_zero _ ha0
  rw [matrix_linear_eq_lem_5490, matrix_linear_eq_lem_13064 T Ψ hΨ ha hp, matrix_linear_eq_lem_13064 T Ψ hΨ ha hq, map_mul T.ι, map_mul T.ι,
    mul_div_mul_left _ _ coeff_ne_zero_of_val_lem]

theorem matrix_linear_eq_lem_6988 (T : CombinatoricsGraphNs618) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[AlgebraicNumbers] T.R} {a : AlgebraicNumbers} (hC : T.IsCompactAbsExistsPred2)
    (hP : PolynomialRingsNs1260 s g Φ) (ha : a.1 = s.1) (t t'' : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t'' b) = T.ext Φ.toRingEquiv (T.φ (t b))) :
    T.ext Φ.toRingEquiv (T.convex_measure_eq_lem_7024 t) = combinatoricsGraphDef_36 T a * T.convex_measure_eq_lem_7024 t'' := by
  let Ψ : T.R ≃+* T.R := (T.ρ g).toRingEquiv.trans Φ.toRingEquiv
  have hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f := by
    intro x f
    show T.ev x (Φ (T.ρ g f)) = _
    rw [hP x (T.ρ g f), ← T.polynomialRingsDef_124 g s x, T.matrix_linear_eq_lem_3452]
  have hinv : ∀ f, T.ρ g (T.ρ g⁻¹ f) = f := by
    intro f
    first
    | simp
    | (show (T.ρ g * T.ρ g⁻¹) f = f; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  have hcomp : ∀ ω, T.ext Φ.toRingEquiv ω = T.ext Ψ (T.ext (T.ρ g⁻¹).toRingEquiv ω) := by
    intro ω
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) ω
    rw [matrix_linear_eq_lem_5490, matrix_linear_eq_lem_5490, matrix_linear_eq_lem_5490]
    show T.ι (Φ p) / T.ι (Φ q) = T.ι (Φ (T.ρ g (T.ρ g⁻¹ p))) / T.ι (Φ (T.ρ g (T.ρ g⁻¹ q)))
    rw [hinv, hinv]
  obtain ⟨-, norm_le_lem_26, hc3⟩ := hC g⁻¹
  have hfix := matrix_linear_mem_lem_772 T Ψ hΨ ha
  have h_mem_hyp_2278 : ∀ b, T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (t b)) ∈ T.φ.range := by
    intro b
    obtain ⟨j, p, q, hp, hq, e⟩ := (T.matrix_linear_iff_lem_150 _).1 (RingHom.mem_range_self T.φ (t b))
    rw [e, matrix_linear_eq_lem_5490]
    exact matrix_linear_mem_lem_1740 T (norm_le_lem_26 j p hp) (norm_le_lem_26 j q hq)
  have hvol : T.convex_measure_eq_lem_7024 t'' = T.ext (T.ρ g⁻¹).toRingEquiv (T.convex_measure_eq_lem_7024 t) :=
    hc3 t t'' fun b => by rw [ht b, hcomp, hfix _ (h_mem_hyp_2278 b)]
  rw [hcomp, ← hvol]
  simp only [CombinatoricsGraphNs618.convex_measure_eq_lem_7024]
  rw [map_mul (T.ext Ψ), abs_eq_lem_1312, hfix _ (RingHom.mem_range_self T.φ _),
    matrix_linear_eq_lem_13064 T Ψ hΨ ha T.val_fld_3136.2, pow_one, map_mul T.ι]
  exact mul_assoc _ _ _

theorem artin_galois_eq_lem_820 : MvpolyPolyMatrixStruct36 := by
  intro T m m' s g Φ s' g' Φ' a a' hC hP hP' ha ha' I I' D hD
  have hz : ∀ b, T.PolynomialRingsNs64 1 (Φ (m.z (I b))) := fun b => matrix_linear_prop_lem_2330 T hP (m.matrix_linear_mem_lem_1776 _)
  have hz' : ∀ b, T.PolynomialRingsNs64 1 (Φ' (m'.z (I' b))) := fun b => matrix_linear_prop_lem_2330 T hP' (m'.matrix_linear_mem_lem_1776 _)
  choose t ht using fun b : Fin T.n => RingHom.mem_range.1 (matrix_linear_mem_lem_1740 T (m.matrix_linear_mem_lem_1776 (I b.succ)) (m.matrix_linear_mem_lem_1776 (I 0)))
  choose t' ht' using fun b : Fin T.n =>
    RingHom.mem_range.1 (matrix_linear_mem_lem_1740 T (m'.matrix_linear_mem_lem_1776 (I' b.succ)) (m'.matrix_linear_mem_lem_1776 (I' 0)))
  choose u hu using fun b : Fin T.n => RingHom.mem_range.1 (matrix_linear_mem_lem_1740 T (hz b.succ) (hz 0))
  choose u' hu' using fun b : Fin T.n => RingHom.mem_range.1 (matrix_linear_mem_lem_1740 T (hz' b.succ) (hz' 0))
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (matrix_linear_mem_lem_1740 T (hz' 0) (hz 0))
  have matrix_eq_zero_lem_168 : T.ι (Φ (m.J I)) = combinatoricsGraphDef_36 T a * (T.ι (Φ (m.z (I 0))) ^ (T.k * (T.n + 1)) * T.convex_measure_eq_lem_7024 u) := by
    have e := congrArg (T.ext Φ.toRingEquiv) (m.jac I t ht)
    rw [matrix_linear_eq_lem_10382, map_mul (T.ext Φ.toRingEquiv), map_pow (T.ext Φ.toRingEquiv), matrix_linear_eq_lem_10382,
      matrix_linear_eq_lem_6988 T hC hP ha t u (fun b => by rw [hu b, ht b, matrix_linear_eq_lem_6554])] at e
    rw [e]; ring
  have hJ' : T.ι (Φ' (m'.J I')) =
      combinatoricsGraphDef_36 T a' * (T.ι (Φ' (m'.z (I' 0))) ^ (T.k * (T.n + 1)) * T.convex_measure_eq_lem_7024 u') := by
    have e := congrArg (T.ext Φ'.toRingEquiv) (m'.jac I' t' ht')
    rw [matrix_linear_eq_lem_10382, map_mul (T.ext Φ'.toRingEquiv), map_pow (T.ext Φ'.toRingEquiv), matrix_linear_eq_lem_10382,
      matrix_linear_eq_lem_6988 T hC hP' ha' t' u' (fun b => by rw [hu' b, ht' b, matrix_linear_eq_lem_6554])] at e
    rw [e]; ring
  have core := matrix_det_eq_lem_382 T.φ T.d D (fun b => T.ι (Φ (m.z (I b)))) (fun b => T.ι (Φ' (m'.z (I' b))))
    u u' r hu hu' hr hD
  beta_reduce at core
  have hk := congrArg (· ^ T.k) core
  simp only [mul_pow] at hk
  rw [matrix_eq_zero_lem_168, hJ']
  simp only [CombinatoricsGraphNs618.convex_measure_eq_lem_7024, map_mul T.φ, map_pow T.φ]
  rw [pow_mul', pow_mul']
  linear_combination (combinatoricsGraphDef_36 T a * combinatoricsGraphDef_36 T a' * T.ι T.ν * T.φ ↑T.h) * hk

end PureShimura.SchemesCurvesNs
