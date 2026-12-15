import Proofs.CoreArithmetic.CoreArithmeticNs3034CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLe206
import Proofs.CoreArithmetic.MatrixLinearNs2CombinatoricsGraphNs1016

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3034
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs2 (CoreArithmeticNs654 CombinatoricsGraphNs1016 artin_galois_eq_lem_1714)
variable {n l k : ℕ} {H : ArtinGaloisNs1828 n l} {R O : Type} [CommRing R] [CommRing O] {Λ : ArtinGaloisFramesNs l} {ρ μ : Fin l → ℤ} {S : Set (Fin l → ℤ)}
  {g g' u w : CoreArithmeticNs1920 n R} {y y' : IsPolynomialRingsEqPred490 n R} {M : CoreArithmeticNs1920 n O} {f : O →+* R}
theorem primeDef_4 : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem polynomial_rings_eq_lem (artin_galois_mem_lem_526 : Function.Injective f) : Function.Injective (f.mapMatrix : CoreArithmeticNs1920 n O → CoreArithmeticNs1920 n R) := fun _ _ h => Matrix.map_injective artin_galois_mem_lem_526 h
theorem matrix_inj_mem_lem (f : O →+* R) (h : M ∈ PolynomialRingsNs1658 H O S) : f.mapMatrix M ∈ PolynomialRingsNs1658 H R S := fun i j e => by
  rw [RingHom.mapMatrix_apply, map_apply, h i j e, map_zero]
theorem matrix_mem_of_inj_lem (artin_galois_mem_lem_526 : Function.Injective f) (h : f.mapMatrix M ∈ PolynomialRingsNs1658 H R S) : M ∈ PolynomialRingsNs1658 H O S := fun i j e =>
  artin_galois_mem_lem_526 ((h i j e).trans f.map_zero.symm)
theorem matrix_eq_lem_2750 (f : O →+* R) (y : IsPolynomialRingsEqPred490 n O) : f.mapMatrix (ad H.L O y) = ad H.L R (f ∘ y) := by
  ext; simp [ad, Matrix.sum_apply]
theorem core_arithmetic_prop_of_matrix_inj_lem (artin_galois_mem_lem_526 : Function.Injective f) (h : MatrixLinearNs2814 H.L (f.mapMatrix M)) : MatrixLinearNs2814 H.L M :=
  polynomial_rings_prop_lem_102 fun i => sub_eq_zero.1 (polynomial_rings_eq_lem artin_galois_mem_lem_526 (by rw [matrix_eq_lem_306, h, sub_self, map_zero]))
theorem matrix_linear_eq_lem_2506 (a : MatrixLinearNs34 H.L g) (b : MatrixLinearNs34 H.L g') : MatrixLinearNs34 H.L (g * g') := ⟨a.1.mul b.1, MatrixLinearNs2814.mul a.2 b.2⟩
theorem matrix_exists_lem_160 (f : O →+* R) (a : MatrixLinearNs34 H.L M) : MatrixLinearNs34 H.L (f.mapMatrix M) := ⟨a.1.map _, matrix_eq_lem_2416 f a.2⟩
theorem matrix_linear_eq_lem_110 (a : MatrixLinearNs34 H.L g) : ∃ g', MatrixLinearNs34 H.L g' ∧ g * g' = 1 ∧ g' * g = 1 :=
  let ⟨u, e⟩ := a.1; ⟨u⁻¹.1, ⟨u⁻¹.isUnit, MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.2 (e ▸ u.mul_inv)⟩, e ▸ u.mul_inv, e ▸ u.inv_mul⟩
theorem core_arithmetic_mem_lem_358 (h : g ∈ PolynomialRingsNs1658 H R (polynomial_rings_eq_lem_776 Λ μ)) (d : ℤ → R) : (g * diagonal fun i => d (H.wt i ⬝ᵥ μ)) = (diagonal fun i => d (H.wt i ⬝ᵥ μ)) * g := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a - H.wt b ∈ polynomial_rings_eq_lem_776 Λ μ
  · rw [show H.wt a ⬝ᵥ μ = H.wt b ⬝ᵥ μ from sub_eq_zero.1 ((sub_dotProduct _ _ μ).symm.trans (MatrixLinearNs2.core_arithmetic_iff_lem_902.1 c).2)]
  · rw [h a b c, mul_zero, mul_zero]

variable (H Λ ρ k) in
def ArtinGaloisNs1516 (g : CoreArithmeticNs1920 n R) (y : IsPolynomialRingsEqPred490 n R) : Prop := ad H.L R y ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ρ k) ∧ g - 1 - ad H.L R y ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ρ (k + 1))
theorem ArtinGaloisNs1516.core_arithmetic_prop_lem_12 (h : ArtinGaloisNs1516 k H Λ ρ g y) : g - 1 ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ρ k) := by simpa using add_mem (matrix_le_lem_144 h.2 k.le_succ) h.1
theorem ArtinGaloisNs1516.mul (h : ArtinGaloisNs1516 k H Λ ρ g y) (h' : ArtinGaloisNs1516 k H Λ ρ g' y') : ArtinGaloisNs1516 k H Λ ρ (g * g') (y + y') :=
  ⟨by rw [matrix_linear_eq_lem_7480]; exact add_mem h.1 h'.1, by
    rw [matrix_linear_eq_lem_7480, show g * g' - 1 - (ad H.L R y + ad H.L R y') = g - 1 - ad H.L R y + (g' - 1 - ad H.L R y') + (g - 1) * (g' - 1) by noncomm_ring]
    exact add_mem (add_mem h.2 h'.2) (matrix_le_lem_144 (core_arithmetic_eq_lem_4456 primeDef_4 h.core_arithmetic_prop_lem_12 h'.core_arithmetic_prop_lem_12) (by omega))⟩
theorem ArtinGaloisNs1516.map {y : IsPolynomialRingsEqPred490 n O} (h : ArtinGaloisNs1516 k H Λ ρ M y) (f : O →+* R) : ArtinGaloisNs1516 k H Λ ρ (f.mapMatrix M) (f ∘ y) :=
  ⟨matrix_eq_lem_2750 f y ▸ matrix_inj_mem_lem f h.1, by have := matrix_inj_mem_lem f h.2; rwa [map_sub, map_sub, map_one, matrix_eq_lem_2750] at this⟩
theorem ArtinGaloisNs1516.ex (γ : ArtinGaloisNs636 H R) (h : MatrixLinearNs2814 H.L g) (e : g - 1 ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ρ k)) : ∃ y, ArtinGaloisNs1516 k H Λ ρ g y := matrix_linear_exists_lem_836 γ (by simpa using h) e
theorem ArtinGaloisNs1516.cont_eq_zero_lem (γ : ArtinGaloisNs636 H R) (h : ArtinGaloisNs1516 k H Λ ρ g y) (h' : ArtinGaloisNs1516 k H Λ ρ g y') {i} (hi : H.wt i ∉ convex_measure_le_lem_54 Λ ρ (k + 1)) : y i = y' i :=
  sub_eq_zero.1 (γ.coreArithmeticDef_100 (y := y - y') (by have := sub_mem h'.2 h.2; rwa [sub_sub_sub_cancel_left, ← matrix_linear_eq_lem_7996] at this) hi)
theorem ArtinGaloisNs1516.exp (γ : ArtinGaloisNs636 H R) (hy : ∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ρ k → y i = 0) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ArtinGaloisNs1516 k H Λ ρ u y :=
  let ⟨u, a, b⟩ := γ.matrix_linear_exists_lem_532 hy; ⟨u, a, submodule_eq_zero_lem_20 hy, b⟩

variable (H f) in
def coreArithmeticDef_2786 : Submonoid (CoreArithmeticNs1920 n R) where
  carrier := {g | ∃ M, MatrixLinearNs34 H.L M ∧ f.mapMatrix M = g}
  one_mem' := ⟨1, ⟨isUnit_one, core_arithmetic_eq_lem_19852⟩, map_one _⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, matrix_linear_eq_lem_2506 ha hb, map_mul _ _ _⟩
theorem core_arithmetic_exists_lem_984 (h : g ∈ coreArithmeticDef_2786 H f) : ∃ g' ∈ coreArithmeticDef_2786 H f, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', b, c, d⟩ := matrix_linear_eq_lem_110 a
  exact ⟨_, ⟨M', b, rfl⟩, by rw [← map_mul, c, map_one], by rw [← map_mul, d, map_one]⟩
theorem core_arithmetic_mem_lem_636 (h : g * g' ∈ coreArithmeticDef_2786 H f) (h' : g' ∈ coreArithmeticDef_2786 H f) : g ∈ coreArithmeticDef_2786 H f := by
  obtain ⟨a, b, c, -⟩ := core_arithmetic_exists_lem_984 h'
  have := mul_mem h b
  rwa [mul_assoc, c, mul_one] at this
theorem matrix_mem_of_inj_lem_2 (γ : ArtinGaloisNs636 H O) (artin_galois_mem_lem_526 : Function.Injective f) (h : MatrixLinearNs34 H.L g) (e : ∀ a b, ∃ y, f y = g a b) : g ∈ coreArithmeticDef_2786 H f := by
  choose M hM using e
  obtain rfl : f.mapMatrix (of M) = g := Matrix.ext hM
  obtain ⟨g', -, c, -⟩ := matrix_linear_eq_lem_110 h
  have := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.2 c)
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, det_le_lem_38, ← map_intCast f, ← det_le_lem_38, ← map_mul, ← map_mul] at this
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right ((artin_galois_mem_lem_526 this).symm ▸ γ.matrix_linear_mem_lem_2370)), core_arithmetic_prop_of_matrix_inj_lem artin_galois_mem_lem_526 h.2⟩, rfl⟩

section
variable {φ : O →+* O} {ψ : R →+* R} {c : ℚ →+* R} (hψ : ∀ a, ψ (f a) = f (φ a))
include hψ
theorem matrix_mem_lem_20 (h : g ∈ coreArithmeticDef_2786 H f) : ψ.mapMatrix g ∈ coreArithmeticDef_2786 H f := by
  obtain ⟨M, a, rfl⟩ := h
  exact ⟨_, matrix_exists_lem_160 φ a, Matrix.ext fun _ _ => (hψ _).symm⟩
omit hψ in
theorem matrix_inj_exists_lem_6 (g : CoreArithmeticNs1920 n ℚ) : ψ.mapMatrix (c.mapMatrix g) = c.mapMatrix g :=
  Matrix.ext fun _ _ => congrFun (congrArg DFunLike.coe (Subsingleton.elim (ψ.comp c) c)) _
variable (γ : CoreArithmeticNs654 H O) (γ₀ : ArtinGaloisNs636 H ℚ) (artin_galois_mem_lem_526 : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
include γ γ₀ artin_galois_mem_lem_526 as
omit hψ in
theorem matrix_linear_eq_lem_192 (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) (hw : w ∈ coreArithmeticDef_2786 H f) (e : ψ.mapMatrix u = w * u) (hk : u - 1 ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ρ k)) :
    ∃ v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ u₀ ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ρ (k + 1)) := by
  have δ := (γ.map f).toArtinGaloisNs636
  obtain ⟨y, hy⟩ := ArtinGaloisNs1516.ex δ (δ.matrix_linear_iff_lem_258.1 hu).1 hk
  obtain ⟨u', hu', e1, -⟩ := δ.combinatorics_graph_eq_lem_2150 hu
  obtain ⟨W, hW, rfl⟩ := hw
  have d := sub_mem (hy.map ψ).core_arithmetic_prop_lem_12 hk
  have abelianHeightsDef_260 := add_mem d (matrix_le_lem_144 (core_arithmetic_eq_lem_4456 primeDef_4 d (δ.matrix_linear_iff_lem_258.1 hu').2) (by omega : k ≤ _))
  rw [e, mul_sub, mul_one, add_sub_cancel, sub_sub_sub_cancel_right, sub_mul, mul_assoc, e1, mul_one] at abelianHeightsDef_260
  obtain ⟨y', hy'⟩ := ArtinGaloisNs1516.ex γ.toArtinGaloisNs636 hW.2 (matrix_mem_of_inj_lem artin_galois_mem_lem_526 (by rw [map_sub, map_one]; exact abelianHeightsDef_260))
  have : ∀ i, ∃ q b, (H.wt i ∉ convex_measure_le_lem_54 Λ ρ k → q = 0 ∧ b = 0) ∧ (H.wt i ∉ convex_measure_le_lem_54 Λ ρ (k + 1) → y i = f b + c q) := fun i => by
    by_cases h : H.wt i ∈ convex_measure_le_lem_54 Λ ρ k ∧ H.wt i ∉ convex_measure_le_lem_54 Λ ρ (k + 1)
    · have z := (hy'.map f).mul hy
      rw [← e] at z
      have z := ArtinGaloisNs1516.cont_eq_zero_lem δ (hy.map ψ) z h.2
      obtain ⟨q, b, a⟩ := as (y i) (y' i) (sub_eq_of_eq_add z)
      exact ⟨q, b, fun a => absurd h.1 a, fun _ => a⟩
    · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun a => by rw [δ.coreArithmeticDef_100 hy.1 fun b => h ⟨b, a⟩, map_zero, map_zero, add_zero]⟩
  choose q b h0 h1 using this
  obtain ⟨v, core_arithmetic_eq_lem_15176, l1⟩ := ArtinGaloisNs1516.exp γ.toArtinGaloisNs636 (y := -b) fun i a => neg_eq_zero.2 (h0 i a).2
  obtain ⟨u₀, h_ne_zero_hyp_810, sqrtNormIntegralDef⟩ := ArtinGaloisNs1516.exp γ₀ (y := -q) fun i a => neg_eq_zero.2 (h0 i a).1
  have := add_mem (((l1.map f).mul hy).mul (sqrtNormIntegralDef.map c)).2 (submodule_eq_zero_lem_20 (y := f ∘ (-b) + y + c ∘ (-q)) fun i a => by simp [h1 i a])
  exact ⟨v, core_arithmetic_eq_lem_15176, u₀, h_ne_zero_hyp_810, by rwa [sub_add_cancel] at this⟩
theorem peel (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) (hw : w ∈ coreArithmeticDef_2786 H f) (e : ψ.mapMatrix u = w * u) :
    ∃ u₀ ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, u * c.mapMatrix u₀ ∈ coreArithmeticDef_2786 H f := by
  have ia : ∀ v ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring O) ρ, f.mapMatrix v ∈ coreArithmeticDef_2786 H f := fun v a => ⟨v, γ.toArtinGaloisNs636.matrix_linear_prop_lem_1686 (matrix_linear_le_lem_2096 a), rfl⟩
  have : ∀ k, ∃ v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ u₀ ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one, map_one, one_mul, mul_one]; exact ((γ.map f).matrix_linear_iff_lem_258.1 hu).2⟩
    | succ k ih =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, u₀, h₀, h⟩ := ih
      obtain ⟨v', a, -, b⟩ := core_arithmetic_exists_lem_984 (ia v core_arithmetic_eq_lem_15176)
      obtain ⟨v₁, hv₁, u₁, h₁, h⟩ := matrix_linear_eq_lem_192 γ γ₀ artin_galois_mem_lem_526 as (mul_mem (mul_mem (matrix_le_lem_206 f γ.two core_arithmetic_eq_lem_15176) hu) (matrix_le_lem_206 c γ₀.two h₀))
        (mul_mem (mul_mem (matrix_mem_lem_20 hψ (ia v core_arithmetic_eq_lem_15176)) hw) a) (by
          rw [map_mul, map_mul, matrix_inj_exists_lem_6, e]; simp only [mul_assoc]; rw [← mul_assoc v', b, one_mul]) h
      exact ⟨_, mul_mem hv₁ core_arithmetic_eq_lem_15176, _, mul_mem h₀ h₁, by simpa only [map_mul, mul_assoc] using h⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin n × Fin n => ((H.wt x.1 - H.wt x.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, core_arithmetic_eq_lem_15176, u₀, h₀, h⟩ := this B
  obtain ⟨v', a, -, b⟩ := core_arithmetic_exists_lem_984 (ia v core_arithmetic_eq_lem_15176)
  have z : f.mapMatrix v * u * c.mapMatrix u₀ = 1 := sub_eq_zero.1 (Matrix.ext fun i j => h i j fun a => by
    have := a.2; have := hB (i, j); dsimp only at this; omega)
  exact ⟨u₀, h₀, by rwa [← one_mul (u * _), ← b, mul_assoc, ← mul_assoc _ u, z, mul_one]⟩
end

theorem finrank_exists_of_card_abs_lem {F : Type} [Field F] {f : O →+* F} {φ : O →+* O} {ψ : F →+* F} {c : ℚ →+* F} (hψ : ∀ a, ψ (f a) = f (φ a))
    (γ : CoreArithmeticNs654 H O) (γ₀ : ArtinGaloisNs636 H ℚ) (artin_galois_mem_lem_526 : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
    {V : ValuationSubring F} (hV : ∀ a, a ∈ V ↔ ∃ b, f b = a) {ϖ : ℚˣ}
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.map c ϖ ^ r * Units.map f.toMonoidHom u) {g w k : CoreArithmeticNs1920 n F} (hg : MatrixLinearNs34 H.L g)
    (hk : k ∈ G H ⊤ ⊤) (e1 : g = f.mapMatrix M * k) (hs : g ∈ PolynomialRingsNs1658 H F (polynomial_rings_eq_lem_776 ⊤ μ)) (hw : w ∈ coreArithmeticDef_2786 H f) (e : ψ.mapMatrix g = w * g) :
    ∃ m ∈ G H (polynomial_rings_eq_lem_776 ⊤ μ) ⊤, g * c.mapMatrix m ∈ coreArithmeticDef_2786 H f := by
  have δ := (γ.map f).toArtinGaloisNs636
  have h_step_hyp_26718 : CoreArithmeticNs654 H V.toSubring := γ.map (f.codRestrict V.toSubring fun a => (hV _).2 ⟨a, rfl⟩)
  have PolynomialRingsNs348 : ∀ {Λ g}, g ∈ G H Λ V.toSubring → g ∈ coreArithmeticDef_2786 H f := fun h => matrix_mem_of_inj_lem_2 γ.toArtinGaloisNs636 artin_galois_mem_lem_526 (δ.matrix_linear_prop_lem_1686 h) fun a b => (hV _).1 (matrix_linear_mem_lem_2114 h_step_hyp_26718.two h a b)
  obtain ⟨ρ, abelianHeightsDef_526, r1, -⟩ := γ.submodule_eq_lem_354.refine μ
  obtain ⟨k', hk', IsCoreArithmeticLePred110, -⟩ := δ.matrix_linear_exists_lem_162 hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := h_step_hyp_26718.matrix_exists_lem_156 (μ := ρ) (fun i a _ => abelianHeightsDef_526 i a) hk'
  have z : ∀ v ∈ polynomial_rings_eq_lem_776 ⊤ μ, v ∈ (⊤ : ArtinGaloisFramesNs l) ∧ v ⬝ᵥ μ = 0 := fun v => MatrixLinearNs2.core_arithmetic_iff_lem_902.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.core_arithmetic_exists_lem_480 z (mul_mem (δ.core_arithmetic_ne_zero_lem_360 z (fun v a b => MatrixLinearNs2.core_arithmetic_iff_lem_902.2 ⟨a, b⟩) r1 hu) (δ.core_arithmetic_eq_zero_lem_90 z (matrix_linear_ne_zero_lem_222 ht)))
  obtain ⟨_, ⟨K, -, rfl⟩, linear_recurrence_eq_lem_486, -⟩ := core_arithmetic_exists_lem_984 (PolynomialRingsNs348 hk₀)
  have matrix_linear_eq_lem_9940 : g * m * N = f.mapMatrix (M * K) := by
    rw [map_mul, mul_assoc, ← e2, e1, mul_assoc, ← mul_one (u * t), ← linear_recurrence_eq_lem_486, ← mul_assoc (u * t), ← mul_assoc k, IsCoreArithmeticLePred110, one_mul]
  have artinGaloisDef_1108 := matrix_abs_lt_lem_56 hs (MatrixLinearNs2.matrix_linear_mem_lem_1222 hm) primeDef_4
  have core_arithmetic_le_lem_4728 : g * m ∈ coreArithmeticDef_2786 H f := matrix_mem_of_inj_lem_2 γ.toArtinGaloisNs636 artin_galois_mem_lem_526 (matrix_linear_eq_lem_2506 hg (δ.matrix_linear_prop_lem_1686 hm)) fun a b => by
    by_cases h : H.wt a - H.wt b ∈ polynomial_rings_eq_lem_776 ⊤ μ
    · have := matrix_abs_lt_lem_56 (S'' := {v | 0 < v ⬝ᵥ μ}) artinGaloisDef_1108 (δ.matrix_linear_iff_lem_258.1 hN).2
        (fun v x w y => by rw [Set.mem_setOf_eq, add_dotProduct, (z v x).2, zero_add]; exact y.2) a b (z _ h).2.not_gt
      rw [mul_sub, mul_one, matrix_linear_eq_lem_9940, Matrix.sub_apply, sub_eq_zero] at this
      exact ⟨_, this⟩
    · exact ⟨0, by rw [map_zero, artinGaloisDef_1108 a b h]⟩
  obtain ⟨u, hu, t, ht, k₁, hk₁, rfl⟩ := h_step_hyp_26718.matrix_exists_lem_156 (μ := ρ) (fun i a _ => abelianHeightsDef_526 i a) hm
  obtain ⟨τ, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 ht
  choose r ε hτ using fun k => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (τ k)
  have measurableDef_2 : artin_galois_eq_lem_1714 H τ = H.tensorPower r (Units.map c ϖ) * artin_galois_eq_lem_1714 H fun k => Units.map f.toMonoidHom (ε k) := by
    rw [MatrixLinearNs2.matrix_linear_iff_lem_662, MatrixLinearNs2.matrix_linear_eq_lem_1886]; exact congrArg _ (funext hτ)
  obtain ⟨y, hy, matrix_linear_eq_lem_662⟩ := MatrixLinearNs2.matrix_linear_exists_lem_1222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 (-r) (Units.map c ϖ)) hu
  have matrix_linear_eq_lem_8308 : u * H.tensorPower r (Units.map c ϖ) = H.tensorPower r (Units.map c ϖ) * y := by
    rw [← one_mul u, ← MatrixLinearNs2.combinatorics_graph_eq_lem_540 (H := H) r (Units.map c ϖ), mul_assoc _ _ u, matrix_linear_eq_lem_662, mul_assoc, mul_assoc,
      mul_eq_one_comm.1 (MatrixLinearNs2.combinatorics_graph_eq_lem_540 (H := H) (R := F) r (Units.map (c : ℚ →* F) ϖ)), mul_one]
  rw [measurableDef_2, ← mul_assoc, ← mul_assoc u, matrix_linear_eq_lem_8308, ← mul_assoc, ← mul_assoc, ← convex_measure_eq_of_matrix_lem_154] at core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_2850 := core_arithmetic_mem_lem_636 (core_arithmetic_mem_lem_636 core_arithmetic_le_lem_4728 (PolynomialRingsNs348 hk₁)) (PolynomialRingsNs348 (Λ := ⊤) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.coeff_iff_lem_50.2
    ⟨_, fun k => ⟨(hV _).2 ⟨_, rfl⟩, (hV _).2 ⟨(ε k)⁻¹.1, rfl⟩⟩, rfl⟩)))
  obtain ⟨y', hy', core_arithmetic_le_lem_1694, -⟩ := δ.combinatorics_graph_eq_lem_2150 hy
  obtain ⟨a, ha, -, a1⟩ := core_arithmetic_exists_lem_984 (matrix_mem_lem_20 hψ core_arithmetic_le_lem_2850)
  obtain ⟨u₀, h₀, core_arithmetic_le_lem_3670⟩ := peel hψ γ γ₀ artin_galois_mem_lem_526 as hy' (mul_mem (mul_mem ha hw) core_arithmetic_le_lem_2850) (by
    rw [← one_mul (ψ.mapMatrix y'), ← a1, mul_assoc, ← map_mul, mul_assoc _ y, core_arithmetic_le_lem_1694, mul_one, map_mul, matrix_inj_exists_lem_6, e]
    simp only [mul_assoc, core_arithmetic_le_lem_1694, mul_one])
  have := mul_mem core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  rw [← mul_assoc, mul_assoc _ y, core_arithmetic_le_lem_1694, mul_one, mul_assoc, ← map_mul] at this
  exact ⟨_, mul_mem (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 r ϖ)) (matrix_linear_le_lem_2096 h₀), this⟩

end PureShimura.CoreArithmeticNs3034
