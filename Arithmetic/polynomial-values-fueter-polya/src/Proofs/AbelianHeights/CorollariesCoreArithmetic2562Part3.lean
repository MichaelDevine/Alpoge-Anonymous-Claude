module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs90Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
import Proofs.CombinatoricsGraph.CorollariesGaussMvpolyPoly162
import Proofs.AbelianHeights.CorollariesLePrimeSpectrum
import Proofs.PolynomialRings.CorollariesPolynomialRings1196
import Proofs.CombinatoricsGraph.CorollariesSeriesMvpolyPolyEqPart2
import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
import Proofs.AbelianHeights.CorollariesAbelianHeights182
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart13
import Proofs.CoreArithmetic.CorollariesCoeffNormEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

@[instance_reducible]
private noncomputable def coreArithmeticDef_2562 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g i := (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2)
  one_smul i := by
    change (i.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) = i
    simp
  mul_smul g h i := by
    change (i.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) =
      (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec i.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun M => (i.1, M *ᵥ i.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma zmod_ne_zero_lem_108 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma mvpoly_poly_eq_lem_2130 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (mvpolyPolyDef_162 E y) = mvpolyPolyDef_162 E (f ∘ y) := by
  simp [mvpolyPolyDef_162, map_prod, map_sub, map_sum, map_mul]

private lemma abelian_heights_eq_zero_lem_128 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_step_hyp_2520 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_step_hyp_2520)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma abelian_heights_le_of_prime_lem_6 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} [Fact p.Prime] (κ : matrixZmodPrimeDef p →+* Ω) (z : matrixZmodPrimeDef p) : 0 ≤ ν (κ z) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine le_of_eq (abelian_heights_eq_zero_lem_128 ν hp0 ?_).symm
    rw [← map_pow]
    have h1 : (⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ : matrixZmodPrimeDef p) ^ p
        = 1 := Subtype.ext (by
      change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp)
    rw [h1, map_one]
  | zero =>
    have h : (⟨0, Subring.zero_mem _⟩ : matrixZmodPrimeDef p) = 0 := rfl
    rw [h, map_zero, AddValuation.map_zero]
    exact le_top
  | one =>
    have h : (⟨1, Subring.one_mem _⟩ : matrixZmodPrimeDef p) = 1 := rfl
    rw [h, map_one, AddValuation.map_one]
  | add x y hx hy ihx ihy =>
    have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : matrixZmodPrimeDef p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add]
    exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
  | neg x hx ih =>
    have h : (⟨-x, Subring.neg_mem _ hx⟩ : matrixZmodPrimeDef p) = -⟨x, hx⟩ := rfl
    rw [h, map_neg, AddValuation.map_neg]
    exact ih
  | mul x y hx hy ihx ihy =>
    have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : matrixZmodPrimeDef p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h, map_mul, AddValuation.map_mul]
    exact add_nonneg ihx ihy

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_lem_2
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) (core_arithmetic_eq_lem_15176 : 0 < -valPrimeSpectrumDef_6 v (jInv W) ∧ -valPrimeSpectrumDef_6 v (jInv W) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ))
    (κ : matrixZmodPrimeDef p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ (q : F) (x : Ω) (g : SL(2, ℤ)), valPrimeSpectrumDef_6 v q = -valPrimeSpectrumDef_6 v (jInv W) ∧
      x ^ p = algebraMap L Ω (algebraMap F L q) ∧
      ν x = (((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      AbelianHeightsNs90 P.e ν κ x g Λ := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  let := coreArithmeticDef_2562 p
  let Ξ : Fin 3 × (Fin 2 → ZMod p) → ℍ → ℂ := fun i τ =>
    if i.2 = 0 then 0 else (abelianHeightsDef_274 i.1 p : ℂ) * absZmodDef_24 i.1 p i.2 τ
  have matrix_linear_eq_lem_5150 : ∀ i, ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧ PolynomialRingsNs2194 p p (Ξ i) β := by
    intro i
    by_cases hb : i.2 = 0
    · have h0 : Ξ i = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_le_hyp_7008 i.1 p i.2 hb
      have h1 : Ξ i = fun τ => (abelianHeightsDef_274 i.1 p : ℂ) * absZmodDef_24 i.1 p i.2 τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) i τ, Ξ (g • i) (g • τ) = Ξ i τ := by
    intro g i τ
    change Ξ (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2) (g • τ) = Ξ i τ
    by_cases hb : i.2 = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, zmod_ne_zero_lem_108 g hb, ↓reduceIte]
      rw [h_mem_hyp_660 i.1 p g i.2 τ]
  obtain ⟨H, hH⟩ := h_step_hyp_22306 (matrixZmodPrimeDef p) (Fin 3 × (Fin 2 → ZMod p)) p p Ξ hp0 matrix_linear_eq_lem_5150 hinv
  obtain ⟨E, h_le_hyp_1616, val_fld_2826, h_lt_hyp_1960⟩ : ∃ E : Finset (Equiv.Perm (Fin 3 × (Fin 2 → ZMod p))),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        mvpolyPolyDef_162 E (fun i => Ξ i τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  choose β h_le_hyp_6160 h_step_hyp_9710 using matrix_linear_eq_lem_5150
  let S : Fin 3 × (Fin 2 → ZMod p) → PowerSeries (matrixZmodPrimeDef p) :=
    fun i => PowerSeries.mk fun r => ⟨β i r, h_le_hyp_6160 i r⟩
  have hS : ∀ i, CoreArithmeticNs868 p p (Ξ i) ((S i).map (matrixZmodPrimeDef p).subtype) := by
    intro i τ
    simpa [S, PowerSeries.coeff_map] using (h_step_hyp_9710 i).2 τ
  obtain ⟨c, hc0, hc⟩ := core_arithmetic_eq_lem_14348
  have sumDef_264 := combinatorics_graph_prop_of_mvpoly_poly_lem_46 hp0 E Ξ S hS H h_lt_hyp_1960 c hc0 hc
  let derivDef_122 : Fin 3 × (Fin 2 → ZMod p) → L := fun i =>
    if i.2 = 0 then 0 else (abelianHeightsDef_274 i.1 p : L) * zmodDef_116 P.e i.1 i.2
  have h_step_hyp_38926 : discrMatrixDef P.τ = ι (algebraMap F L (jInv W)) := by
    obtain ⟨Λ₀, h_le_hyp_13046, hτ, -⟩ := P.lattice
    have h_step_hyp_55418 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [abelian_heights_eq_lem_1470 matrix_eq_zero_lem_168 _ h_step_hyp_55418 Λ₀ h_le_hyp_13046 P.τ hτ]
    simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_step_hyp_19388 : ι.comp κ = (matrixZmodPrimeDef p).subtype := RingHom.ext hκ
  have hyL : mvpolyPolyDef_162 E derivDef_122 =
      MvPolynomial.map (Polynomial.eval₂RingHom κ (algebraMap F L (jInv W))) H := by
    apply MvPolynomial.map_injective ι ι.injective
    rw [mvpoly_poly_eq_lem_2130, MvPolynomial.map_map]
    have e1 : ι.comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv W))) =
        Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef P.τ) :=
      Polynomial.ringHom_ext (fun a => by simp [← h_step_hyp_19388]) (by simp [h_step_hyp_38926])
    have e2 : ⇑ι ∘ derivDef_122 = fun i => Ξ i P.τ := by
      funext i
      by_cases hb : i.2 = 0
      · simp [derivDef_122, Ξ, hb]
      · simp [derivDef_122, Ξ, hb, abelian_heights_eq_of_prime_zmod_lem_20 hΔ P i.1 hb]
    rw [e1, e2, h_lt_hyp_1960]
  let h_step_hyp_30312 : matrixZmodPrimeDef p →+* Ω := (algebraMap L Ω).comp κ
  let J₀ : Ω := algebraMap L Ω (algebraMap F L (jInv W))
  let y : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i => algebraMap L Ω (derivDef_122 i)
  have hy : mvpolyPolyDef_162 E y = MvPolynomial.map (Polynomial.eval₂RingHom h_step_hyp_30312 J₀) H := by
    have h := congrArg (MvPolynomial.map (algebraMap L Ω)) hyL
    rw [mvpoly_poly_eq_lem_2130, MvPolynomial.map_map] at h
    have matrix_linear_eq_lem_9940 : (algebraMap L Ω).comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv W))) =
        Polynomial.eval₂RingHom h_step_hyp_30312 J₀ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl) (by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl)
    rw [show y = (algebraMap L Ω) ∘ derivDef_122 from rfl, h, matrix_linear_eq_lem_9940]
  have hκν : ∀ z, 0 ≤ ν (h_step_hyp_30312 z) := abelian_heights_le_of_prime_lem_6 ν h_step_hyp_30312
  have he : 0 < primeSpectrumIdealPrimeSpectrumDef (F := F) w := by
    unfold primeSpectrumIdealPrimeSpectrumDef
    exact Ideal.ramificationIdx_pos _ _
  have h_step_hyp_45484 : ∀ z : F, z ≠ 0 → ν (algebraMap L Ω (algebraMap F L z)) =
      (((primeSpectrumIdealPrimeSpectrumDef (F := F) w * valPrimeSpectrumDef_6 v z : ℤ) : ℝ) : WithTop ℝ) := by
    intro z hz
    rw [hν _ ((map_ne_zero _).2 hz), abelian_heights_eq_of_prime_spectrum_lem_44 hwv]
  set Λ₀ : ℝ := max Λ 0 with h_le_hyp_13046
  have h_le_hyp_310 : 0 ≤ Λ₀ := le_max_right _ _
  have h_closed_hyp_24 : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨1, val_fld_2826⟩
  set Λ₁ : ℝ := E.card * Λ₀ with h_step_hyp_27026
  have h_le_hyp_276 : 0 ≤ Λ₁ := mul_nonneg h_closed_hyp_24.le h_le_hyp_310
  obtain ⟨q, hq, h_step_hyp_9970, h_le_hyp_12776⟩ := sum_eq_zero_of_prime_spectrum_lem v core_arithmetic_eq_lem_15176.1 c hc0 (⌈Λ₁⌉₊ : ℤ)
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    have h0 : valPrimeSpectrumDef_6 v (0 : F) = 0 := by simp [valPrimeSpectrumDef_6]
    have := core_arithmetic_eq_lem_15176.1
    rw [h0] at hq
    omega
  have h_eq_hyp_322 : ∀ d : F, d ≠ 0 → ((⌈Λ₁⌉₊ : ℕ) : ℤ) ≤ valPrimeSpectrumDef_6 v d →
      ((Λ₁ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω (algebraMap F L d)) := by
    intro d hd h
    rw [h_step_hyp_45484 d hd, WithTop.coe_le_coe]
    push_cast
    have h_step_hyp_30152 : (⌈Λ₁⌉₊ : ℝ) ≤ (valPrimeSpectrumDef_6 v d : ℝ) := by exact_mod_cast h
    have he1 : (1 : ℝ) ≤ (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) := by exact_mod_cast he
    have hnn : 0 ≤ (valPrimeSpectrumDef_6 v d : ℝ) := le_trans (Nat.cast_nonneg _) h_step_hyp_30152
    nlinarith [Nat.le_ceil Λ₁]
  have h_mem_hyp_2082 : algebraMap L Ω (algebraMap F L q) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero _).2 polynomial_rings_eq_lem_1442)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (algebraMap F L q)) hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hx
    exact h_mem_hyp_2082 hx.symm
  set ℓ : ℝ := (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W) : ℤ) / p with hℓ
  have h_step_hyp_7750 : 0 < ℓ := by
    rw [hℓ]
    have h1 : (0 : ℝ) < ((-valPrimeSpectrumDef_6 v (jInv W) : ℤ) : ℝ) := by exact_mod_cast core_arithmetic_eq_lem_15176.1
    have h2 : (0 : ℝ) < (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) := by exact_mod_cast he
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have h_le_hyp_538 : ν x = ((ℓ : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ν hx
    rw [AddValuation.map_pow, h_step_hyp_45484 q polynomial_rings_eq_lem_1442, hq] at h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx0)
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_eq_coe, hℓ, eq_div_iff (by exact_mod_cast hp0.ne')]
    push_cast at h1 ⊢
    linarith
  have hxpos : 0 < ν x := by
    rw [h_le_hyp_538]
    exact_mod_cast h_step_hyp_7750
  have matrix_eq_zero_lem_168 : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ₁ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
    refine ⟨h_step_hyp_9970, fun D hD => ?_⟩
    have e1 : x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) =
        algebraMap L Ω (algebraMap F L
          (q * jInv W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i)) := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_intCast, pow_mul, hx, J₀]
    rw [e1]
    by_cases h0 : q * jInv W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
    · rw [h0, map_zero, map_zero, AddValuation.map_zero]
      exact le_top
    · exact h_eq_hyp_322 _ h0 ((h_le_hyp_12776 D hD).resolve_left h0)
  obtain ⟨D₀, h_eq_hyp_3386⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_284 ν h_step_hyp_30312 hκν E H S hp0 c sumDef_264 hxpos hy h_le_hyp_276 matrix_eq_zero_lem_168
  set D₁ : ℕ := max D₀ ⌈Λ₀ / ℓ⌉₊ with h_le_hyp_11480
  have htail : Λ₀ ≤ ((D₁ + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ₀ / ℓ ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ h_step_hyp_7750] at h1
    push_cast
    nlinarith
  have h_abs_hyp_36 : ∀ (a : matrixZmodPrimeDef p) (r : ℕ), (((r * ℓ : ℝ)) : WithTop ℝ) ≤ ν (h_step_hyp_30312 a * x ^ r) := by
    intro a r
    rw [AddValuation.map_mul, AddValuation.map_pow, h_le_hyp_538, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact le_add_of_nonneg_left (hκν a)
  let z : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i =>
    ∑ r ∈ Finset.range (D₁ + 1), h_step_hyp_30312 (PowerSeries.coeff r (S i)) * x ^ r
  have hz : ∀ i, 0 ≤ ν (z i) := fun i => AddValuation.map_le_sum ν fun r _ =>
    le_trans (WithTop.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg r) h_step_hyp_7750.le)) (h_abs_hyp_36 _ r)
  obtain ⟨e, heE, h_step_hyp_10114⟩ := card_exists_of_coeff_lem_2 ν val_fld_2826 (y := fun i => x ^ p * y i)
    (z := z) hz h_le_hyp_276 (h_eq_hyp_3386 D₁ (le_max_left _ _))
  have h_card_hyp_58 : Λ₁ / E.card = Λ₀ := by
    rw [h_step_hyp_27026]
    field_simp
  obtain ⟨g, hg⟩ := h_le_hyp_1616 e heE
  refine ⟨q, x, g, hq, hx, h_le_hyp_538, ?_⟩
  intro k a β' ha hβ'
  refine ⟨D₁, fun D hD => ?_⟩
  refine le_trans (WithTop.coe_le_coe.2 (le_max_left Λ 0)) ?_
  set b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec a with hb
  have polynomial_rings_eq_lem_496 : b ≠ 0 := zmod_ne_zero_lem_108 g ha
  have coreArithmeticDef_1336 : e (k, a) = (k, b) := (hg (k, a)).symm
  have h_step_hyp_40776 : ∀ r, PowerSeries.coeff r (S (k, b)) = β' r := by
    have h1 : CoreArithmeticNs868 p p (Ξ (k, b)) (PowerSeries.mk fun r => (β' r : ℂ)) := by
      have e1 : Ξ (k, b) = fun τ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p b τ :=
        funext fun τ => by simp [Ξ, polynomial_rings_eq_lem_496]
      intro τ
      rw [e1]
      simpa using hβ'.2 τ
    have h2 := CoreArithmeticNs868.convex_measure_mem_lem_14 hp0 (hS (k, b)) h1
    intro r
    apply Subtype.ext
    have h3 := congrArg (PowerSeries.coeff r) h2
    simpa [PowerSeries.coeff_map] using h3
  have hm := h_step_hyp_10114 (k, a)
  rw [h_card_hyp_58, coreArithmeticDef_1336] at hm
  have h_step_hyp_46190 : y (k, a) = algebraMap L Ω ((abelianHeightsDef_274 k p : L) * zmodDef_116 P.e k a) := by
    simp [y, derivDef_122, ha]
  have hz' : z (k, b) = ∑ r ∈ Finset.range (D₁ + 1), h_step_hyp_30312 (β' r) * x ^ r := by
    simp [z, h_step_hyp_40776]
  have hsplit : algebraMap L Ω ((abelianHeightsDef_274 k p : L) * zmodDef_116 P.e k a) * x ^ p -
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β' i)) * x ^ i =
      (x ^ p * y (k, a) - z (k, b)) - ∑ i ∈ Finset.Ico (D₁ + 1) (D + 1), h_step_hyp_30312 (β' i) * x ^ i := by
    rw [h_step_hyp_46190, hz', ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD)]
    simp only [h_step_hyp_30312, RingHom.comp_apply]
    ring
  rw [hsplit]
  refine le_trans (le_min hm ?_) (AddValuation.map_sub _ _ _)
  refine AddValuation.map_le_sum ν fun i hi => le_trans ?_ (h_abs_hyp_36 _ i)
  have hi' : D₁ + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have h4 : ((D₁ + 1 : ℕ) : ℝ) * ℓ ≤ (i : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') h_step_hyp_7750.le
  exact WithTop.coe_le_coe.2 (le_trans htail h4)


end Corollaries
