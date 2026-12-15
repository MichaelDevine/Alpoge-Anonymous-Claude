import Proofs.SchemesCurves.AbelianHeightsNs338SchemesCurves1304
import Proofs.PolynomialRings.ArtinGaloisNs1422PolynomialRings998
import Proofs.SchemesCurves.TorusFourierNs22CoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs2522ArtinGalois112
import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520Part2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

def coreArithmeticDef_2238 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def coreArithmeticDef_1894 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def coreArithmeticDef_28 (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i =>
    f i * s ^ i).sum

def IsCoreArithmeticEqPred2860 (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * coreArithmeticDef_2238 N g B i
  let u' := fun i => M / N * coreArithmeticDef_1894 N g B i
  let l := coreArithmeticDef_2238 (N * M) g L
  let l' := coreArithmeticDef_1894 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i =>
    u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (coreArithmeticDef_28 (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

private theorem core_arithmetic_eq_of_sum_lem_72 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i :=
  Finset.sum_range f

theorem core_arithmetic_eq_lem_19640 (b : CoreArithmeticStruct10 (Fin g) s) (i : Fin g) :
    coreArithmeticDef_2238 s g (artinGaloisDef_1424 b) i = b.1 i ∧
      coreArithmeticDef_1894 s g (artinGaloisDef_1424 b) i = b.2 i :=
  ⟨congrArg (fun c : CoreArithmeticStruct10 (Fin g) s =>
    (c.1 i : ℕ)) ((ArtinGaloisNs1422.IsMatrixExistsPred2 g s).symm_apply_apply b),
    congrArg (fun c : CoreArithmeticStruct10 (Fin g) s =>
      (c.2 i : ℕ)) ((ArtinGaloisNs1422.IsMatrixExistsPred2 g s).symm_apply_apply b)⟩

theorem core_arithmetic_eq_lem_1670 {f f' : ℕ → ℕ} (b : CoreArithmeticStruct10 (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧
    f' i = b.2 i) :
    coreArithmeticDef_28 s g f f' = artinGaloisDef_1424 b := by
  simp [coreArithmeticDef_28, core_arithmetic_eq_of_sum_lem_72, artinGaloisDef_1424, h]

theorem core_arithmetic_iff_of_matrix_lem [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω)
    {W : ℕ → ℕ → ℂ}
    (coreArithmeticDef_2130 : ∀ r : CoreArithmeticStruct10 (Fin g) M,
      matrixMatrixDef_44 M Ω r = W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g (artinGaloisDef_1424 r))
      (coreArithmeticDef_1894 M g (artinGaloisDef_1424 r))) 0) (l : CoreArithmeticStruct10 (Fin g) (N * M))
        (b : CoreArithmeticStruct10 (Fin g) N) :
    IsCoreArithmeticEqPred2860 g N M (wittSubspaceDef_304 (1 / M ^ 2)) W (artinGaloisDef_1424 l) (artinGaloisDef_1424 b) ↔
      core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) b = W (artinGaloisDef_1424 l)
        (artinGaloisDef_1424 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : CoreArithmeticStruct10 (Fin g) M :=
    (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have mvpoly_poly_exists_lem_126 (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) :
    (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M +
    (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by
      exact_mod_cast Nat.mod_add_div _ M
    rw [mvpoly_poly_exists_lem_126, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l) + matrixDef_680 b = matrixDef_680 r + wittSubspaceDef_170
    q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : wittSubspaceDef_304 t ^ n = wittSubspaceDef_304 (n * t) := by
    rw [wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_nat_mul, mul_left_comm]
  have col := coreArithmeticDef_2130 r
  simp only [coreArithmeticDef_28, core_arithmetic_eq_of_sum_lem_72, core_arithmetic_eq_lem_19640] at col
  simp only [IsCoreArithmeticEqPred2860, coreArithmeticDef_28, core_arithmetic_eq_of_sum_lem_72, core_arithmetic_eq_lem_19640, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (matrix_linear_ne_zero_lem_250 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (matrix_linear_ne_zero_lem_250 _)), witt_subspace_eq_lem_3402 h, complex_analytic_prop_lem_48, e,
    complex_analytic_eq_lem_534 h, ← core_arithmetic_eq_lem_17550, ← matrix_linear_eq_lem_13108, ← mul_assoc,
    ← matrix_linear_eq_lem_13108, mul_right_comm, power, power, ← matrix_linear_eq_lem_13108, matrixMatrixDef_44]
  congr 2
  simp only [wittSubspaceDef_82, dotProduct, matrixDef_680, mvpoly_poly_exists_lem_126, core_arithmetic_eq_lem_118, wittSubspaceDef_170,
    coreArithmeticDef_2590, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul,
      Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem core_arithmetic_eq_lem_68 [NeZero M] {ζ : ArtinGaloisStruct462} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : ArtinGaloisStruct462 →+* ℂ, e ζ = wittSubspaceDef_304 (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (wittSubspaceDef_304 (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [wittSubspaceDef_304]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Polynomial

theorem core_arithmetic_exists_of_prime_lem_12 {L : artinGaloisDef_1604} [NumberField L] {e E g} (X : MatrixLinearStruct148 L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : artinGaloisDef_782 →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_dvd_hyp_208 : 8 ∣ r) (u : ArtinGaloisNs1422.IsPrimePropPred2 ε fun b : CoreArithmeticStruct10 (Fin g) r =>
      X.θ (wittSubspaceDef_624 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : WittSubspaceStruct296 (Fin g) → F),
      ArtinGaloisNs1422.PolynomialRingsNs1338 E' θ' ∧
      IsWittSubspaceExistsPred124 2 θ' ∧ IsMvpolyPolyWeightedHomogNeZeroPred2 E' ∧ ∀ τ q, q ≠ 0 → IsPrimePropPred8 ε q τ.1 →
        IsArtinGaloisPropPred146 X.Φ τ 32 → ∀ a a' : WittSubspaceStruct296 (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, wittSubspaceDef_944 4 E' θ' a b ^ q = c * wittSubspaceDef_944 4 E' θ' a' b := by
  have h := ArtinGaloisNs1422.polynomial_rings_prop_lem_998 X.finrankDef_12
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := surj_norm_iff_of_prime_lem ε
  obtain ⟨m, ϑ, m0, hθ, core_arithmetic_ne_zero_lem_632⟩ := ArtinGaloisNs1422.polynomial_rings_ne_zero_lem_364 hR hρ t h h_dvd_hyp_208 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (ArtinGaloisNs1422.norm_eq_lem_316 h s).le⟩
  have k := ArtinGaloisNs1422.polynomial_rings_eq_lem_2868 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := ArtinGaloisNs1422.norm_exists_lem_244 (F := F) t
  have s := k.polynomial_rings_prop_lem_1570 t' h_dvd_hyp_208 r₀ core_arithmetic_ne_zero_lem_632
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : ArtinGaloisNs1422.PolynomialRingsNs1338 (fun s => ε (E s)) fun a => ε (ϑ a) :=
    ArtinGaloisNs1422.polynomial_rings_eq_lem_2868 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : CoreArithmeticStruct10 (Fin g) 4, ε (ϑ (a + wittSubspaceDef_624 b)) ≠ 0 := by
    obtain ⟨b, o⟩ :=
      Function.ne_iff.1 (X.finrankDef_12.sg.complex_analytic_ne_zero_lem_2 (m := 4) (by
        decide) four_ne_zero (wittSubspaceDef_998 ((4 : ℚ)⁻¹ • a)))
    rw [AbelianHeightsNs338.schemes_curves_eq_lem_1366 X.finrankDef_12, wittSubspaceDef_944, show 4 • (4 : ℚ)⁻¹ • a = a by
      module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := ArtinGaloisNs1422.polynomial_rings_prop_lem_1984 k t' s fun a => by
    obtain ⟨b, o⟩ :=
      ArtinGaloisNs1422.norm_eq_lem_122 k' two (ArtinGaloisNs1422.norm_eq_lem_316 h) (fun a =>
      (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.finrankDef_12.ex, wittSubspaceDef_304]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : WittSubspaceStruct296 (Fin g) → CoreArithmeticStruct10 (Fin g) 4 → R,
      (∀ a b, wittSubspaceDef_944 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b,
        wittSubspaceDef_944 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (wittSubspaceDef_194 (wittSubspaceDef_624 b) (4 • a)) * ϑ (4 • a + wittSubspaceDef_624 b),
      fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [wittSubspaceDef_944, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := ArtinGaloisNs1422.schemes_curves_eq_lem_700 X fx u
  simp only [v]
  refine (ArtinGaloisNs1422.polynomial_rings_exists_lem_208 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by
    simpa only [v] using ArtinGaloisNs1422.combinatorics_graph_exists_lem_188 k s' a)
    (by simpa only [v] using ArtinGaloisNs1422.combinatorics_graph_exists_lem_188 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : artinGaloisDef_1604} [NumberField L] {e : artinGaloisDef_782 →+* ℂ} {E : ℚ →
    artinGaloisDef_782} {g p : ℕ} (X : MatrixLinearStruct148 L e E (Fin g)) [Fact p.Prime]
  {ε : artinGaloisDef_782 →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_dvd_hyp_208 : 8 ∣ r)
include t r₀ h_dvd_hyp_208

theorem core_arithmetic_prop_lem_1860 (u : ArtinGaloisNs1422.IsPrimePropPred2 ε fun b : CoreArithmeticStruct10 (Fin g) r =>
    X.θ (wittSubspaceDef_624 b)) {τ} (f : IsPrimePropPred8 ε 1 τ.1)
    (fx : IsArtinGaloisPropPred146 X.Φ τ 32) {N} (n : ¬ p ∣ N) : IsArtinGaloisPropPred146 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := core_arithmetic_exists_of_prime_lem_12 X t r₀ h_dvd_hyp_208 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (ArtinGaloisNs1422.schemes_curves_eq_lem_212 h (ArtinGaloisNs1422.norm_exists_lem_244 t) s
    prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b =>
      (pow_one _).symm.trans (w b))).symm

theorem core_arithmetic_eq_lem_11822 (u : ∀ τ : primeDef_158 L, IsPrimePropPred8 ε 1 τ.1 → ∀ j,
    IsArtinGaloisPropPred146 X.Φ τ (2 ^ j)) :
    ArtinGaloisNs1422.IsPrimePropPred2 ε fun b : CoreArithmeticStruct10 (Fin g) r => X.θ (wittSubspaceDef_624 b) := fun c => by
  obtain ⟨a, -, z, m⟩ :=
    norm_exists_of_prime_lem_4 X.IsIntegralExistsPred X.finrankDef_12 (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (wittSubspaceDef_624 c)).2
  obtain ⟨d, hd⟩ := complex_analytic_mem_lem_92 r₀ (c := wittSubspaceDef_624 c + b) (by
    rw [smul_add]
    exact add_mem (matrix_linear_mem_lem_1900 r₀ c) (artin_galois_mem_lem_204
      (.trans (by decide) h_dvd_hyp_208) hb))
  have := (ArtinGaloisNs1422.polynomial_rings_prop_lem_998 X.finrankDef_12).matrixDef_210.convex_measure_exists_lem_240 (wittSubspaceDef_624 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul,
    ArtinGaloisNs1422.norm_eq_lem_316 (ArtinGaloisNs1422.polynomial_rings_prop_lem_998 X.finrankDef_12), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (artin_galois_mem_lem_204 (by
    decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end CoreArithmeticNs2522

end
