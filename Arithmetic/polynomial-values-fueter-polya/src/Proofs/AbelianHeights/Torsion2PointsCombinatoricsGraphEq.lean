module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998
public import Proofs.ZetaLSeries.CombinatoricsGraphNs40MatrixMatrixIff

@[expose] public section

namespace Corollaries.ZetaLSeriesNs34.Torsion2

open AbcStatement UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def combinatorics_graph_eq_lem_2332 (k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  ∑' v : Fin 2 → ℤ, if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0

lemma zmod_eq_lem_420 (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    (fun i => ((v ᵥ* γ.1) i : ZMod p)) =
      (fun i => (v i : ZMod p)) ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 := by
  ext i
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma abelian_heights_eq_of_inj_lem {R : Type*} [CommRing R] (g : SL(2, R)) :
    Function.Injective fun a : Fin 2 → R => a ᵥ* g.1 := by
  intro a b h
  have := congrArg (fun c => c ᵥ* (g⁻¹).1) h
  simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, g.2] using this

def matrixMatrixDetDef (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := v ᵥ* γ.1
  invFun w := w ᵥ* (γ⁻¹).1
  left_inv v := by simp [Matrix.vecMul_vecMul, Matrix.mul_adjugate, γ.2]
  right_inv w := by simp [Matrix.vecMul_vecMul, Matrix.adjugate_mul, γ.2]

lemma zmod_eq_lem_904 (k : ℕ) (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)) (τ : ℍ) :
    combinatorics_graph_eq_lem_2332 k a (γ • τ) *
        denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ ^ (-(k : ℤ)) =
      combinatorics_graph_eq_lem_2332 k (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
  set d := denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ
  have hd : d ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have h1 : combinatorics_graph_eq_lem_2332 k a (γ • τ) = d ^ (k : ℤ) * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k (v ᵥ* γ.1) τ else 0 := by
    rw [combinatorics_graph_eq_lem_2332, ← tsum_mul_left]
    congr 1
    ext v
    split_ifs
    · exact EisensteinSeries.eisSummand_SL2_apply _ _ _ _
    · simp
  have h2 : (∑' v : Fin 2 → ℤ, if (fun i => (v i : ZMod p)) = a then
      EisensteinSeries.eisSummand k (v ᵥ* γ.1) τ else 0) =
      combinatorics_graph_eq_lem_2332 k (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
    conv_rhs => rw [combinatorics_graph_eq_lem_2332, ← (matrixMatrixDetDef γ).tsum_eq]
    congr 1
    ext v
    have : (fun i => (v i : ZMod p)) = a ↔ (fun i => (((matrixMatrixDetDef γ) v) i : ZMod p)) =
        a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 := by
      change _ ↔ (fun i => ((v ᵥ* γ.1) i : ZMod p)) = _
      rw [zmod_eq_lem_420]
      exact (abelian_heights_eq_of_inj_lem _).eq_iff.symm
    exact if_congr this rfl rfl
  rw [h1, ← h2, mul_comm, ← mul_assoc, ← zpow_add₀ hd]
  simp

lemma zmod_dvd_lem_4 (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k)
    (hg : ∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = combinatorics_graph_eq_lem_2332 k a τ) (a : Fin 2 → ZMod p)
    (γ : SL(2, ℤ)) :
    (g a : ℍ → ℂ) ∣[(k : ℤ)] γ = g (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) := by
  funext τ
  have hc : (2 * Real.pi * Complex.I : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
  apply mul_left_cancel₀ hc
  rw [ModularForm.SL_slash_apply, hg, ← mul_assoc, hg, zmod_eq_lem_904]

lemma abelian_heights_dvd_lem_202 (f : ℍ → ℂ) (k : ℕ) (hk : Even k) (γ : SL(2, ℤ)) :
    f ∣[(k : ℤ)] (-γ) = f ∣[(k : ℤ)] γ := by
  funext τ
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul]
  congr 1
  have : SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-γ)) =
      -SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) := by
    ext i j
    simp
  rw [this, UpperHalfPlane.denom_neg, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast,
    hk.neg_pow]

lemma abelian_heights_eq_of_inj_lem_10 {V P : Type*} [AddCommGroup V] [AddCommGroup P] (f g : V →+ P)
    (hg : Function.Injective g) (h2 : ∀ a : V, a + a = 0 → a = 0) (h : ∀ a, f a = g a ∨ f a = -g a) :
    (∀ a, f a = g a) ∨ ∀ a, f a = -g a := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  have fa : f a = -g a := (h a).resolve_left ha
  have fb : f b = g b := (h b).resolve_right hb
  rcases h (a + b) with hab | hab
  · rw [map_add, map_add, fa, fb] at hab
    have : g (a + a) = g 0 := by rw [map_add, map_zero]; linear_combination (norm := abel_nf) -hab
    have ha0 := h2 a (hg this)
    exact ha (by rw [ha0, map_zero, map_zero])
  · rw [map_add, map_add, fa, fb] at hab
    have : g (b + b) = g 0 := by rw [map_add, map_zero]; linear_combination (norm := abel_nf) hab
    have polynomial_rings_eq_lem_496 := h2 b (hg this)
    exact hb (by rw [polynomial_rings_eq_lem_496, map_zero, map_zero, neg_zero])

lemma abelian_heights_mem_of_deriv_lem (W : WeierstrassCurve ℂ) (L : PeriodPair) (hL : IsAbelianHeightsEqPred336 W L)
    (φ : ℂ →+ W.toAffine.Point) (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) (z : ℂ) (hz : z ∉ L.lattice)
    (h : L.derivWeierstrassP z = 0) : 2 * z ∈ L.lattice := by
  have hrel := L.derivWeierstrassP_sq z hz
  rw [h, hL.1, hL.2] at hrel
  have hxz := hx z hz
  have coeff_ne_zero_of_val_lem : φ z ≠ 0 := fun h0 => hz ((det_exists_lem_30 z).1 h0)
  have hP : -φ z = φ z := by
    generalize φ z = P at hxz coeff_ne_zero_of_val_lem
    cases P with
    | zero => exact absurd rfl coeff_ne_zero_of_val_lem
    | some x y hxy =>
      have hx' : x = L.weierstrassP z - W.b₂ / 12 := hxz
      have heq := (WeierstrassCurve.Affine.equation_iff x y).1 hxy.1
      have hwp : L.weierstrassP z = x + W.b₂ / 12 := by rw [hx']; ring
      rw [hwp] at hrel
      have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆] at hrel
        linear_combination 4 * heq - hrel
      have hy : W.toAffine.negY x y = y := by
        simp only [WeierstrassCurve.Affine.negY]
        linear_combination -(pow_eq_zero_iff two_ne_zero).1 hsq
      have key : ∀ (y' : ℂ) (h' : W.toAffine.Nonsingular x y'), y' = y →
          WeierstrassCurve.Affine.Point.some x y' h' = .some x y hxy := by
        rintro _ _ rfl
        rfl
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact key _ _ hy
  rw [← det_exists_lem_30, two_mul, map_add]
  nth_rewrite 1 [← hP]
  exact neg_add_cancel _

section Points

variable (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)

noncomputable def polynomialRingsDef_88 (a : Fin 2 → ZMod p) : ℂ :=
  2 * Real.pi / μ * (((a 0).val : ℂ) * τ + (a 1).val) / p

omit [Fact p.Prime] in
lemma zmod_mem_lem (x : ℕ) : ((x % p : ℕ) : ℂ) = x - p * ((x / p : ℕ) : ℂ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div x p

lemma complex_analytic_mem_of_zmod_lem (a b : Fin 2 → ZMod p) :
    polynomialRingsDef_88 τ μ (a + b) - polynomialRingsDef_88 τ μ a - polynomialRingsDef_88 τ μ b ∈
      (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.mem_lattice]
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ : ∃ q : ℕ, q = ((a 0).val + (b 0).val) / p := ⟨_, rfl⟩
  obtain ⟨witt_subspace_eq_lem_336, polynomial_rings_eq_lem_774⟩ : ∃ q : ℕ, q = ((a 1).val + (b 1).val) / p := ⟨_, rfl⟩
  refine ⟨-(q0 : ℤ), -(witt_subspace_eq_lem_336 : ℤ), ?_⟩
  simp only [polynomialRingsDef_88, Pi.add_apply, ZMod.val_add, zmod_mem_lem, CombinatoricsGraphNs40.IsMatrixMatrixIffPred, ← polynomial_rings_eq_lem_1442, ← polynomial_rings_eq_lem_774]
  push_cast
  field_simp
  ring

lemma abelian_heights_iff_of_zmod_lem_6 (a : Fin 2 → ZMod p) :
    polynomialRingsDef_88 τ μ a ∈ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice ↔ a = 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rw [PeriodPair.mem_lattice]
    rintro ⟨m, n, h⟩
    simp only [polynomialRingsDef_88, CombinatoricsGraphNs40.IsMatrixMatrixIffPred] at h
    have h' : ((m * p - (a 0).val : ℤ) : ℂ) * τ + ((n * p - (a 1).val : ℤ) : ℂ) = 0 := by
      push_cast
      field_simp at h
      linear_combination h
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h'
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h'
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
    have hτ : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
    have h0 : ((m * p - (a 0).val : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with h | h
      · exact h
      · exact absurd h hτ
    rw [h0, zero_mul, zero_add] at core_arithmetic_eq_of_has_deriv_lem_2
    have h_eq_hyp_2556 := ZMod.val_lt (a 0)
    have h_lt_hyp_516 := ZMod.val_lt (a 1)
    have e0 : (m * p - (a 0).val : ℤ) = 0 := by exact_mod_cast h0
    have e1 : (n * p - (a 1).val : ℤ) = 0 := by exact_mod_cast core_arithmetic_eq_of_has_deriv_lem_2
    have hpz : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have v0 : (a 0).val = 0 := by
      have : m = 0 := by
        rcases lt_trichotomy m 0 with hm | hm | hm
        · nlinarith
        · exact hm
        · have : (p : ℤ) ≤ m * p := le_mul_of_one_le_left hpz.le hm
          omega
      subst this
      omega
    have v1 : (a 1).val = 0 := by
      have : n = 0 := by
        rcases lt_trichotomy n 0 with hn | hn | hn
        · nlinarith
        · exact hn
        · have : (p : ℤ) ≤ n * p := le_mul_of_one_le_left hpz.le hn
          omega
      subst this
      omega
    funext i
    fin_cases i
    · exact (ZMod.val_eq_zero _).1 v0
    · exact (ZMod.val_eq_zero _).1 v1
  · rintro rfl
    simp [polynomialRingsDef_88]

lemma zmod_mem_lem_56 (w : ℂ) (hw : (p : ℂ) * w ∈ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice) :
    ∃ a : Fin 2 → ZMod p, w - polynomialRingsDef_88 τ μ a ∈ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.mem_lattice] at hw
  obtain ⟨m, n, h⟩ := hw
  refine ⟨![(m : ZMod p), (n : ZMod p)], ?_⟩
  rw [PeriodPair.mem_lattice]
  refine ⟨m / p, n / p, ?_⟩
  have cm : (((m : ZMod p).val : ℕ) : ℂ) = ((m % p : ℤ) : ℂ) := by exact_mod_cast ZMod.val_intCast m
  have cn : (((n : ZMod p).val : ℕ) : ℂ) = ((n % p : ℤ) : ℂ) := by exact_mod_cast ZMod.val_intCast n
  have matrixLinearDef_510 : (m : ℂ) = ((m % p : ℤ) : ℂ) + p * ((m / p : ℤ) : ℂ) := by exact_mod_cast (Int.emod_add_mul_ediv m p).symm
  have deriv_norm_integral_le_lem_2 : (n : ℂ) = ((n % p : ℤ) : ℂ) + p * ((n / p : ℤ) : ℂ) := by exact_mod_cast (Int.emod_add_mul_ediv n p).symm
  simp only [polynomialRingsDef_88, CombinatoricsGraphNs40.IsMatrixMatrixIffPred, Matrix.cons_val_zero, Matrix.cons_val_one, cm, cn] at h ⊢
  rw [matrixLinearDef_510, deriv_norm_integral_le_lem_2] at h
  field_simp at h ⊢
  linear_combination h

noncomputable def combinatoricsGraphDef_254 {P : Type*} [AddCommGroup P] (φ : ℂ →+ P)
    (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice) : (Fin 2 → ZMod p) →+ P where
  toFun a := φ (polynomialRingsDef_88 τ μ a)
  map_zero' := by simp [polynomialRingsDef_88]
  map_add' a b := by
    have h := (det_exists_lem_30 _).2 (complex_analytic_mem_of_zmod_lem τ μ hμ a b)
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    rw [← h]
    congr 1
    ring

lemma inj_prop_lem_82 {P : Type*} [AddCommGroup P] (φ : ℂ →+ P)
    (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice) :
    Function.Injective (combinatoricsGraphDef_254 (p := p) τ μ hμ φ det_exists_lem_30) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact (abelian_heights_iff_of_zmod_lem_6 τ μ hμ a).1 ((det_exists_lem_30 _).1 ha)

lemma abelian_heights_mem_of_surj_lem {P : Type*} [AddCommGroup P] (φ : ℂ →+ P) (hφ : Function.Surjective φ)
    (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice) (T : P) (hT : p • T = 0) :
    T ∈ (combinatoricsGraphDef_254 (p := p) τ μ hμ φ det_exists_lem_30).range := by
  obtain ⟨w, rfl⟩ := hφ T
  have hw : (p : ℂ) * w ∈ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice := by
    rw [← det_exists_lem_30, ← nsmul_eq_mul, map_nsmul, hT]
  obtain ⟨a, ha⟩ := zmod_mem_lem_56 τ μ hμ w hw
  refine ⟨a, ?_⟩
  change φ _ = φ w
  rw [← sub_eq_zero, ← map_sub, det_exists_lem_30, ← neg_mem_iff, neg_sub]
  exact ha

end Points

end Corollaries.ZetaLSeriesNs34.Torsion2
