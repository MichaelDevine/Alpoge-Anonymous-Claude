module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsValuesNs2

open MeasureTheory MvPolynomial MatrixLinearAnalyticNs Filter Topology

section Values

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
  {ε : CoreArithmeticNs3768 g M → ℂ}

theorem mvpoly_poly_eq_lem_682 (P : MvPolynomial (CoreArithmeticNs3768 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * matrixDef_362 M τ z (σ c)) P z = mvpolyPolyDef_88 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * matrixDef_362 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1114 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L)
    (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε (P * Q) z =
      mvpolyPolyDef_88 s τ σ ε P z * mvpolyPolyDef_88 s τ σ ε Q z := by
  simp [mvpolyPolyDef_88, MvPolynomial.eval₂_mul]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1056 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L)
    (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε (P + Q) z =
      mvpolyPolyDef_88 s τ σ ε P z + mvpolyPolyDef_88 s τ σ ε Q z := by
  simp [mvpolyPolyDef_88, MvPolynomial.eval₂_add]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_62
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z = 0 := by
  have hP : P ∈ mvpolyPolyIdealDef_146 L s τ M σ ε := by
    rw [← det_exists_lem_30]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← mvpoly_poly_eq_lem_682]
  exact h1

theorem diff_prop_of_mvpoly_poly_lem_2 (hτ : Siegel τ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    Differentiable ℂ (mvpolyPolyDef_88 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvpolyPolyDef_88 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvpolyPolyDef_88]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvpolyPolyDef_88 s τ σ ε (p + q) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z + mvpolyPolyDef_88 s τ σ ε q z :=
      funext fun z => polynomial_rings_eq_of_mvpoly_poly_lem_1056 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : mvpolyPolyDef_88 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvpolyPolyDef_88 s τ σ ε p z * (ε c * matrixDef_362 M τ z (σ c)) := by
      funext z
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114]
      simp [mvpolyPolyDef_88]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (diff_eq_lem_16 hτ.2 (σ c)))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1020
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε P z = mvpolyPolyDef_88 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_62 det_exists_lem_30 h0 z
  simp only [mvpolyPolyDef_88, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

theorem complex_analytic_ne_zero_of_mvpoly_poly_lem_4 (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvpolyPolyDef_88 s τ σ ε P z ≠ 0 := by
  refine convex_measure_ne_zero_of_diff_lem_2 (diff_prop_of_mvpoly_poly_lem_2 hτ P) ?_
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  apply h
  have hP : P ∈ mvpolyPolyIdealDef_146 L s τ M σ ε := by
    rw [mvpolyPolyIdealDef_146, RingHom.mem_ker]
    funext z
    rw [mvpoly_poly_eq_lem_682]
    exact core_arithmetic_eq_lem_7230 z
  rw [← det_exists_lem_30] at hP
  exact hP

def mvpolyPolyDef_264 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (k : F) : Set (Fin g → ℂ) :=
  {u | ∃ AB : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
    ρ AB.2 ≠ 0 ∧ k = ρ AB.1 / ρ AB.2 ∧ mvpolyPolyDef_88 s τ σ ε AB.2 u ≠ 0}

open Classical in
def mvpolyPolyDef_604 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (k : F) (u : Fin g → ℂ) : ℂ :=
  if h : u ∈ mvpolyPolyDef_264 s τ σ ε ρ k then
    mvpolyPolyDef_88 s τ σ ε h.choose.1 u / mvpolyPolyDef_88 s τ σ ε h.choose.2 u
  else 0

theorem polynomial_rings_eq_of_mvpoly_poly_lem_342 (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (CoreArithmeticNs3768 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_ne_zero_hyp_2002 : mvpolyPolyDef_88 s τ σ ε B u ≠ 0) :
    mvpolyPolyDef_604 s τ σ ε ρ k u = mvpolyPolyDef_88 s τ σ ε A u / mvpolyPolyDef_88 s τ σ ε B u := by
  have hu : u ∈ mvpolyPolyDef_264 s τ σ ε ρ k := ⟨(A, B), hB, hk, h_ne_zero_hyp_2002⟩
  rw [mvpolyPolyDef_604, dite_eq_left hu]
  obtain ⟨hB', hk', h_step_hyp_26846⟩ := hu.choose_spec
  have h_step_hyp_10702 : ρ (hu.choose.1 * B) = ρ (A * hu.choose.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB' hB).1 (hk'.symm.trans hk)
  have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_1020 det_exists_lem_30 h_step_hyp_10702 u
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114] at h1
  rw [div_eq_div_iff h_step_hyp_26846 h_ne_zero_hyp_2002]
  exact h1

theorem abs_ne_zero_of_mvpoly_poly_lem_8 (hτ : Siegel τ)
    (B : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    IsOpen {u | mvpolyPolyDef_88 s τ σ ε B u ≠ 0} :=
  isOpen_ne_fun (diff_prop_of_mvpoly_poly_lem_2 hτ B).continuous continuous_const

theorem polynomial_rings_prop_lem_196 (hτ : Siegel τ) (k : F) :
    IsOpen (mvpolyPolyDef_264 s τ σ ε ρ k) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨AB, hB, hk, h_ne_zero_hyp_2002⟩
  exact Filter.mem_of_superset ((abs_ne_zero_of_mvpoly_poly_lem_8 hτ AB.2).mem_nhds h_ne_zero_hyp_2002)
    fun v core_arithmetic_eq_lem_15176 => ⟨AB, hB, hk, core_arithmetic_eq_lem_15176⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_768 (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (CoreArithmeticNs3768 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_ne_zero_hyp_2002 : mvpolyPolyDef_88 s τ σ ε B u ≠ 0) :
    mvpolyPolyDef_604 s τ σ ε ρ k =ᶠ[𝓝 u]
      fun v => mvpolyPolyDef_88 s τ σ ε A v / mvpolyPolyDef_88 s τ σ ε B v := by
  filter_upwards [(abs_ne_zero_of_mvpoly_poly_lem_8 hτ B).mem_nhds h_ne_zero_hyp_2002] with v core_arithmetic_eq_lem_15176
  exact polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 hB hk core_arithmetic_eq_lem_15176

theorem diff_prop_lem_38 (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) {k : F} {u : Fin g → ℂ}
    (hu : u ∈ mvpolyPolyDef_264 s τ σ ε ρ k) :
    DifferentiableAt ℂ (mvpolyPolyDef_604 s τ σ ε ρ k) u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_ne_zero_hyp_2002⟩ := hu
  have hd : DifferentiableAt ℂ
      (fun v => mvpolyPolyDef_88 s τ σ ε A v / mvpolyPolyDef_88 s τ σ ε B v) u := by
    simp only [div_eq_mul_inv]
    exact ((diff_prop_of_mvpoly_poly_lem_2 hτ A) u).fun_mul
      (((diff_prop_of_mvpoly_poly_lem_2 hτ B) u).fun_inv h_ne_zero_hyp_2002)
  exact hd.congr_of_eventuallyEq (polynomial_rings_eq_of_mvpoly_poly_lem_768 hτ det_exists_lem_30 hB hk h_ne_zero_hyp_2002)

theorem mvpoly_poly_ne_zero_lem_24 (hτ : Siegel τ)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) {k : F}
    (hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2) :
    ∃ Q : MvPolynomial (CoreArithmeticNs3768 g M) L, (∀ᵐ u, mvpolyPolyDef_88 s τ σ ε Q u ≠ 0) ∧
      ∀ u, mvpolyPolyDef_88 s τ σ ε Q u ≠ 0 →
        mvpolyPolyDef_1036 s τ σ ε ρ k =ᶠ[𝓝 u] mvpolyPolyDef_604 s τ σ ε ρ k := by
  refine ⟨hex.choose.2, complex_analytic_ne_zero_of_mvpoly_poly_lem_4 hτ det_exists_lem_30 hex.choose_spec.1, fun u hu => ?_⟩
  have h_eq_hyp_9734 : mvpolyPolyDef_1036 s τ σ ε ρ k = fun v =>
      mvpolyPolyDef_88 s τ σ ε hex.choose.1 v / mvpolyPolyDef_88 s τ σ ε hex.choose.2 v := by
    funext v
    rw [mvpolyPolyDef_1036, dite_eq_left hex]
  rw [h_eq_hyp_9734]
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_768 hτ det_exists_lem_30 hex.choose_spec.1 hex.choose_spec.2 hu).symm

theorem polynomial_rings_mem_lem_70 (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (a : L) (u : Fin g → ℂ) :
    u ∈ mvpolyPolyDef_264 s τ σ ε ρ (algebraMap L F a) ∧
      mvpolyPolyDef_604 s τ σ ε ρ (algebraMap L F a) u = s a := by
  have h1 : ρ 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hk : algebraMap L F a = ρ (C a) / ρ 1 := by
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hu : mvpolyPolyDef_88 s τ σ ε (1 : MvPolynomial (CoreArithmeticNs3768 g M) L) u ≠ 0 := by
    simp [mvpolyPolyDef_88]
  refine ⟨⟨(C a, 1), h1, hk, hu⟩, ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 h1 hk hu]
  simp [mvpolyPolyDef_88]

theorem polynomial_rings_mem_lem_460 (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ mvpolyPolyDef_264 s τ σ ε ρ a) (hb : u ∈ mvpolyPolyDef_264 s τ σ ε ρ b) :
    u ∈ mvpolyPolyDef_264 s τ σ ε ρ (a + b) ∧
      mvpolyPolyDef_604 s τ σ ε ρ (a + b) u =
        mvpolyPolyDef_604 s τ σ ε ρ a u + mvpolyPolyDef_604 s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_ne_zero_hyp_2002⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', h_step_hyp_26846⟩ := hb
  dsimp only at hB hk h_ne_zero_hyp_2002 hB' hk' h_step_hyp_26846
  have val_fld_2436 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have core_arithmetic_eq_lem_1694 : a + b = ρ (A * B' + B * A') / ρ (B * B') := by
    rw [hk, hk', div_add_div _ _ hB hB', map_add, map_mul, map_mul, map_mul]
  have h_step_hyp_24228 : mvpolyPolyDef_88 s τ σ ε (B * B') u ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114]
    exact mul_ne_zero h_ne_zero_hyp_2002 h_step_hyp_26846
  refine ⟨⟨(A * B' + B * A', B * B'), val_fld_2436, core_arithmetic_eq_lem_1694, h_step_hyp_24228⟩, ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 val_fld_2436 core_arithmetic_eq_lem_1694 h_step_hyp_24228, polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 hB hk h_ne_zero_hyp_2002,
    polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 hB' hk' h_step_hyp_26846, polynomial_rings_eq_of_mvpoly_poly_lem_1056, polynomial_rings_eq_of_mvpoly_poly_lem_1114,
    polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114, div_add_div _ _ h_ne_zero_hyp_2002 h_step_hyp_26846]

theorem polynomial_rings_mem_lem_392 (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ mvpolyPolyDef_264 s τ σ ε ρ a) (hb : u ∈ mvpolyPolyDef_264 s τ σ ε ρ b) :
    u ∈ mvpolyPolyDef_264 s τ σ ε ρ (a * b) ∧
      mvpolyPolyDef_604 s τ σ ε ρ (a * b) u =
        mvpolyPolyDef_604 s τ σ ε ρ a u * mvpolyPolyDef_604 s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_ne_zero_hyp_2002⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', h_step_hyp_26846⟩ := hb
  dsimp only at hB hk h_ne_zero_hyp_2002 hB' hk' h_step_hyp_26846
  have val_fld_2436 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have core_arithmetic_eq_lem_1694 : a * b = ρ (A * A') / ρ (B * B') := by
    rw [hk, hk', div_mul_div_comm, map_mul, map_mul]
  have h_step_hyp_24228 : mvpolyPolyDef_88 s τ σ ε (B * B') u ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1114]
    exact mul_ne_zero h_ne_zero_hyp_2002 h_step_hyp_26846
  refine ⟨⟨(A * A', B * B'), val_fld_2436, core_arithmetic_eq_lem_1694, h_step_hyp_24228⟩, ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 val_fld_2436 core_arithmetic_eq_lem_1694 h_step_hyp_24228, polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 hB hk h_ne_zero_hyp_2002,
    polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 hB' hk' h_step_hyp_26846, polynomial_rings_eq_of_mvpoly_poly_lem_1114, polynomial_rings_eq_of_mvpoly_poly_lem_1114,
    div_mul_div_comm]

theorem polynomial_rings_mem_lem_358 {hM : 0 < M}
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    {T : Set (mvpolyPolyDef_804 hM ρ)} {u : Fin g → ℂ}
    (hT : ∀ k ∈ T, u ∈ mvpolyPolyDef_264 s τ σ ε ρ (k : F)) {k : mvpolyPolyDef_804 hM ρ}
    (hk : k ∈ Algebra.adjoin L T) : u ∈ mvpolyPolyDef_264 s τ σ ε ρ (k : F) := by
  induction hk using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap a => exact (polynomial_rings_mem_lem_70 det_exists_lem_30 a u).1
  | add x y _ _ hx hy => exact (polynomial_rings_mem_lem_460 det_exists_lem_30 hx hy).1
  | mul x y _ _ hx hy => exact (polynomial_rings_mem_lem_392 det_exists_lem_30 hx hy).1

def polynomialRingsDef_142 {hM : 0 < M} (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ mvpolyPolyDef_264 s τ σ ε ρ ((r : mvpolyPolyDef_804 hM ρ) : F)) :
    m.ring →+* ℂ where
  toFun r := mvpolyPolyDef_604 s τ σ ε ρ ((r : mvpolyPolyDef_804 hM ρ) : F) u
  map_one' := by
    have h := (polynomial_rings_mem_lem_70 det_exists_lem_30 (1 : L) u).2
    simp only [map_one] at h
    exact h
  map_mul' x y := (polynomial_rings_mem_lem_392 det_exists_lem_30 (hu x) (hu y)).2
  map_zero' := by
    have h := (polynomial_rings_mem_lem_70 det_exists_lem_30 (0 : L) u).2
    simp only [map_zero] at h
    exact h
  map_add' x y := (polynomial_rings_mem_lem_460 det_exists_lem_30 (hu x) (hu y)).2

theorem polynomial_rings_eq_lem_5556 {hM : 0 < M}
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ mvpolyPolyDef_264 s τ σ ε ρ ((r : mvpolyPolyDef_804 hM ρ) : F)) :
    (polynomialRingsDef_142 det_exists_lem_30 m u hu).comp (algebraMap L m.ring) = s :=
  RingHom.ext fun a => (polynomial_rings_mem_lem_70 det_exists_lem_30 a u).2

end Values

section Points

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
  {ε : CoreArithmeticNs3768 g M → ℂ}

theorem schemes_curves_eq_of_mvpoly_poly_lem_112 {S : Type} [CommSemiring S] (f : L →+* S) {d : ℕ}
    {B : MvPolynomial (CoreArithmeticNs3768 g M) L} (hB : B.IsHomogeneous d) (a : S)
    (x : CoreArithmeticNs3768 g M → S) :
    eval₂ f (fun c => a * x c) B = a ^ d * eval₂ f x B := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, e i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp he) (hB.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

def polynomialRingsDef_268 {hM : 0 < M} (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) :
    m.ring →ₐ[L] F :=
  (mvpolyPolyDef_804 hM ρ).val.comp m.ring.val

theorem inj_prop_lem_160 {hM : 0 < M}
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) : Function.Injective (polynomialRingsDef_268 m) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem polynomial_rings_eq_of_mvpoly_poly_lem_202 {hM : 0 < M}
    {m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g} (hm : ∀ c, IsDiffMatrixMatrixEventuallyPred hM ρ c ∈ m.ring)
    {d : ℕ} {B : MvPolynomial (CoreArithmeticNs3768 g M) L} (hB : B.IsHomogeneous d) :
    polynomialRingsDef_268 m (aeval (fun c => (⟨IsDiffMatrixMatrixEventuallyPred hM ρ c, hm c⟩ : m.ring)) B) =
      ρ B / ρ (X (IsMatrixLinearLtPred38 hM)) ^ d := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ht : (fun c => polynomialRingsDef_268 m (⟨IsDiffMatrixMatrixEventuallyPred hM ρ c, hm c⟩ : m.ring)) =
      fun c => (ρ (X (IsMatrixLinearLtPred38 hM)))⁻¹ * ρ (X c) := by
    funext c
    exact div_eq_inv_mul _ _
  rw [ht, aeval_def, schemes_curves_eq_of_mvpoly_poly_lem_112 _ hB, ← aeval_def, inv_pow, inv_mul_eq_div]
  congr 1
  exact (DFunLike.congr_fun (aeval_unique ρ) B).symm

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_122 {hM : 0 < M}
    {m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g} (hm : ∀ c, IsDiffMatrixMatrixEventuallyPred hM ρ c ∈ m.ring)
    (log_height_finrank_le_lem_62 : ∀ P ∈ RingHom.ker ρ, aeval (fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c) P = 0)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (hP : P ∈ RingHom.ker ρ) :
    aeval (fun c => (⟨IsDiffMatrixMatrixEventuallyPred hM ρ c, hm c⟩ : m.ring)) P = 0 := by
  apply Subtype.val_injective
  have h := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun c => (⟨IsDiffMatrixMatrixEventuallyPred hM ρ c, hm c⟩ : m.ring)) m.ring.val) P
  rw [ZeroMemClass.coe_zero]
  exact h.trans (log_height_finrank_le_lem_62 P hP)

theorem polynomial_rings_eq_lem_6010 [IsEmpty (Fin g)] (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) : matrixDef_362 M τ z c = 1 := by
  rw [matrixDef_362, tsum_eq_single 0 fun n hn => absurd (Subsingleton.elim n 0) hn]
  simp [dotProduct]

theorem polynomial_rings_ne_zero_of_norm_lem_2 (hM : 0 < M)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) (hε : ∀ c, ‖ε c‖ = 1)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
  intro h0
  have hbot : ∀ k : mvpolyPolyDef_804 hM ρ, ∃ a : L, algebraMap L _ a = k := by
    intro k
    have hle : mvpolyPolyDef_804 hM ρ ≤ ⊥ := by
      rw [mvpolyPolyDef_804, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      have h_deriv_hyp_28 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
      simp only [h_deriv_hyp_28, div_zero]
      exact zero_mem _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle k.2)
    exact ⟨a, Subtype.ext ha⟩
  have hempty : IsEmpty (Fin g) := ⟨fun j => by
    obtain ⟨a, ha⟩ := hbot (m.coord j)
    apply m.isTranscendenceBasis.1.transcendental j
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have h1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_62 (σ := σ) (ε := ε) det_exists_lem_30 h0 0
  rw [mvpolyPolyDef_88, eval₂_X, polynomial_rings_eq_lem_6010, mul_one] at h1
  have h2 := hε (IsMatrixLinearLtPred38 hM)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

theorem polynomial_rings_mem_lem_48 (hM : 0 < M) (hτ : Siegel τ)
    (hshift : IsMatrixExistsPred176) (h_step_hyp_7056 : IsMatrixExistsPred142)
    (det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε)
    (log_height_finrank_le_lem_62 : ∀ P ∈ RingHom.ker ρ, aeval (fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c) P = 0)
    (himage : IsMvpolyPolyPropPred86 ρ s τ σ ε) {m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g}
    (h_step_hyp_260 : IsMvpolyPolyPropPred94 hM m) (h_step_hyp_61424 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0)
    (φ : m.ring →+* ℂ) (hφ : φ.comp (algebraMap L m.ring) = s) :
    ∃ u ∈ IsMatrixAbsMatrixExistsPred2 τ M, ∀ r : m.ring,
      u ∈ mvpolyPolyDef_264 s τ σ ε ρ ((r : mvpolyPolyDef_804 hM ρ) : F) ∧
        φ r = mvpolyPolyDef_604 s τ σ ε ρ ((r : mvpolyPolyDef_804 hM ρ) : F) u := by
  set w := ρ (X (IsMatrixLinearLtPred38 hM)) with hw
  let t : CoreArithmeticNs3768 g M → m.ring := fun c => ⟨IsDiffMatrixMatrixEventuallyPred hM ρ c, h_step_hyp_260.1 c⟩
  let p : CoreArithmeticNs3768 g M → ℂ := fun c => φ (t c)
  have hφa : ∀ P, φ (aeval t P) = eval₂ s p P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hφ]
    rfl
  have matrix_linear_exists_lem_1318 : t (IsMatrixLinearLtPred38 hM) = 1 := by
    apply inj_prop_lem_160 m
    rw [map_one]
    exact div_self h_step_hyp_61424
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := congrFun h (IsMatrixLinearLtPred38 hM)
    simp only [p, matrix_linear_exists_lem_1318, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have h_mem_hyp_2200 : ∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0 := by
    intro P hP
    rw [← hφa, polynomial_rings_eq_zero_of_mvpoly_poly_lem_122 h_step_hyp_260.1 log_height_finrank_le_lem_62 hP, map_zero]
  obtain ⟨z, κ, hκ, hpz⟩ := himage p hp0 h_mem_hyp_2200
  obtain ⟨a, b, hab⟩ := hshift g M τ hM hτ z
  obtain ⟨e, he, h_step_hyp_40174⟩ := h_step_hyp_7056 g M τ σ ε hM hτ z a b
  refine ⟨z + IsMvpolyPolyMatrixLtPred12 τ M a b, hab, fun r => ?_⟩
  set u := z + IsMvpolyPolyMatrixLtPred12 τ M a b with hu
  have h_step_hyp_45388 : p = fun c => (κ * e⁻¹) * matrixDef_904 M τ σ ε u c := by
    funext c
    have h1 := congrFun hpz c
    have h2 := congrFun h_step_hyp_40174 c
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, mul_assoc κ, inv_mul_cancel_left₀ he]
  have zmodDef_48 : ∀ {d : ℕ} {A : MvPolynomial (CoreArithmeticNs3768 g M) L}, A.IsHomogeneous d →
      eval₂ s p A = (κ * e⁻¹) ^ d * mvpolyPolyDef_88 s τ σ ε A u := by
    intro d A hA
    rw [h_step_hyp_45388, schemes_curves_eq_of_mvpoly_poly_lem_112 s hA]
    rfl
  obtain ⟨d, A, B, hA, hB, h_eq_hyp_7468, hr, β, hβ, h_le_hyp_5088⟩ := h_step_hyp_260.2 (r : mvpolyPolyDef_804 hM ρ) r.2
  have h_deriv_hyp_20 : w ^ d ≠ 0 := pow_ne_zero _ h_step_hyp_61424
  have hBt : polynomialRingsDef_268 m (aeval t B) = ρ B / w ^ d := polynomial_rings_eq_of_mvpoly_poly_lem_202 h_step_hyp_260.1 hB
  have h_le_hyp_8720 : polynomialRingsDef_268 m (aeval t A) = ρ A / w ^ d := polynomial_rings_eq_of_mvpoly_poly_lem_202 h_step_hyp_260.1 hA
  have hinv : aeval t B * (⟨β, hβ⟩ : m.ring) = 1 := by
    apply inj_prop_lem_160 m
    rw [map_mul, map_one, hBt]
    change ρ B / w ^ d * ((β : mvpolyPolyDef_804 hM ρ) : F) = 1
    rw [h_le_hyp_5088, ← hw]
    field_simp
  have h_step_hyp_18696 : r * aeval t B = aeval t A := by
    apply inj_prop_lem_160 m
    rw [map_mul, hBt, h_le_hyp_8720]
    change ((r : mvpolyPolyDef_804 hM ρ) : F) * (ρ B / w ^ d) = ρ A / w ^ d
    rw [hr]
    field_simp
  have h_step_hyp_34598 : φ (aeval t B) ≠ 0 := by
    intro h
    have h1 := congrArg φ hinv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_ne_zero_hyp_2002 : mvpolyPolyDef_88 s τ σ ε B u ≠ 0 := by
    intro h
    apply h_step_hyp_34598
    rw [hφa, zmodDef_48 hB, h, mul_zero]
  have hk : (κ * e⁻¹) ^ d ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ (inv_ne_zero he))
  have h_step_hyp_18436 : φ r = mvpolyPolyDef_88 s τ σ ε A u / mvpolyPolyDef_88 s τ σ ε B u := by
    have h1 := congrArg φ h_step_hyp_18696
    rw [map_mul, hφa, hφa, zmodDef_48 hB, zmodDef_48 hA] at h1
    rw [eq_div_iff h_ne_zero_hyp_2002]
    apply mul_left_cancel₀ hk
    linear_combination h1
  exact ⟨⟨(A, B), h_eq_hyp_7468, hr, h_ne_zero_hyp_2002⟩, by rw [h_step_hyp_18436, polynomial_rings_eq_of_mvpoly_poly_lem_342 det_exists_lem_30 h_eq_hyp_7468 hr h_ne_zero_hyp_2002]⟩

end Points

end Arithmetic2.AbelianHeights.PolynomialRingsValuesNs2
