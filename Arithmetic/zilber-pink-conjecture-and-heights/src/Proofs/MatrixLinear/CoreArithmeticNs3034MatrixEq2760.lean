import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs3034Prime4

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3034
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs2 (CoreArithmeticNs654 CombinatoricsGraphNs1016)
open CoreArithmeticNs1734 (MatrixLinearNs1720 Lift coeffDef_30)
open ArtinGaloisNs1838 (polynomial_rings_eq_lem_4420 LinearRecurrenceNatNs8 AbelianHeightsNs22 PolynomialRingsNs1530 cont_eq_lem_108)
variable {n l p N : ℕ} {H : ArtinGaloisNs1828 n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem matrix_eq_lem_2760 (f : O →+* R) (a : O) (M : CoreArithmeticNs1920 n O) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by ext; simp
theorem matrix_eq_lem_1406 (f : O →+* R) : f.mapMatrix (coeffDef_30 p H μ O) = coeffDef_30 p H μ R := by simp [coeffDef_30]
theorem matrix_iff_lem_152 (f : O →+* R) (ν) : f.mapMatrix (cont_eq_lem_108 p H μ N ν O) = cont_eq_lem_108 p H μ N ν R := by simp [cont_eq_lem_108]
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_152 {k : ℕ} {a b : CoreArithmeticNs1920 n R} : LinearRecurrenceNatNs8 p k a b ↔ ∃ E, a = b + (p : R) ^ k • E :=
  ⟨fun h => by
    choose E hE using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of E, eq_add_of_sub_eq' (Matrix.ext hE)⟩,
  by rintro ⟨E, rfl⟩ i j; rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
theorem matrix_linear_le_of_abs_lem_6 {ν} (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) (i) :
    0 ≤ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ≤ 4 * N := by
  have := abs_le.1 (hμ i); have := abs_le.1 (hν i)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [Int.natCast_nonneg N]
variable (p H μ σ) in
def Core : Prop := ∀ (O : Type) [CommRing O] (j : W →+* O) (φ : O →+* O) N (Γ w : CoreArithmeticNs1920 n O), MatrixLinearNs1720 p O → (polynomial_rings_eq_lem_4420 p O).IsMaximal → Lift p φ →
  CoreArithmeticNs1734.CoreArithmeticNs3786 p H (polynomial_rings_eq_lem_776 ⊤ μ) N Γ → LinearRecurrenceNatNs8 p (2 * N) (Γ.map φ) (w * Γ) → ∃ x ∈ AbelianHeightsNs22 p H μ σ N, ∃ g, MatrixLinearNs34 H.L g ∧ Γ * coeffDef_30 p H μ O ^ N = g * x.map j
variable (H) in
def LinearRecurrenceNs94 (c : ℕ) : Prop := ∃ 𝒟 : Finset (CoreArithmeticNs1920 n ℤ), ∀ (R : Type) [CommRing R] [IsLocalRing R], ConvexMeasureSitesNs2 c (⊤ : Subring R) → ∀ g : CoreArithmeticNs1920 _ R,
  MatrixLinearNs34 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k

theorem matrix_linear_prop_of_matrix_lem {V₀ : ValuationSubring ℚ} {ϖ : ℚˣ} (hϖ : ϖ.1 = p) (U : CombinatoricsGraphNs1016 V₀ ϖ) (ι : V₀.toSubring →+* W) (hι : ∀ a, σ (ι a) = ι a)
    (γ : CoreArithmeticNs654 H V₀.toSubring) {c₀ : ℕ} (hc : IsUnit (c₀.factorial : V₀.toSubring)) (artinGaloisDef_260 : LinearRecurrenceNs94 H c₀) (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hp : p.Prime) : Core p H μ σ := by
  rintro O _ j φ N Γ w P M L ⟨h1, ⟨Γ', h2⟩, h3⟩ e
  obtain ⟨F, _, _, f, ψ, V, h_step_hyp_49572, artin_galois_mem_lem_526, hψ, hV, h_irred_hyp, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, as⟩ := mvpoly_poly_exists_lem_126 P M hp L
  let c := Rat.castHom F
  obtain rfl : Units.map c ϖ = h_step_hyp_49572 := Units.ext (by rw [h_irred_hyp, ← map_natCast c, ← hϖ]; rfl)
  have h_eq_hyp_7368 := γ.map (j.comp ι)
  have δ := (h_eq_hyp_7368.map f).toArtinGaloisNs636
  have γ₀ := (γ.map V₀.toSubring.subtype).toArtinGaloisNs636
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have matrix_linear_eq_lem_1198 := pow_ne_zero N p0
  obtain ⟨g, eg⟩ : ∃ g, f.mapMatrix Γ = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ matrix_linear_eq_lem_1198 _).symm⟩
  obtain ⟨g', h_step_hyp_1498⟩ : ∃ g, f.mapMatrix Γ' = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ matrix_linear_eq_lem_1198 _).symm⟩
  have cn : ∀ {a b : CoreArithmeticNs1920 n F}, (p : F) ^ N • a = (p : F) ^ N • b → a = b := fun h => smul_right_injective _ matrix_linear_eq_lem_1198 h
  have gg : g * g' = 1 := cn (cn (by
    have := congrArg f.mapMatrix h2
    rwa [map_mul, eg, h_step_hyp_1498, matrix_eq_lem_2760, map_one, map_pow, map_natCast, smul_mul_assoc, mul_smul_comm, two_mul, pow_add, mul_smul] at this))
  have hg : MatrixLinearNs34 H.L g := ⟨.of_mul_eq_one g' gg, polynomial_rings_prop_lem_102 fun i => cn (cn (by
    have := congrArg f.mapMatrix (h1 (Pi.single i 1))
    rwa [matrix_eq_lem_2760, map_mul, map_mul, matrix_eq_lem_2750, matrix_eq_lem_2750, show f ∘ (Γ *ᵥ Pi.single i 1) = f.mapMatrix Γ *ᵥ Pi.single i 1 by ext; simp,
      show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply], eg, map_pow, map_natCast, smul_mul_assoc, smul_mulVec,
      matrix_linear_eq_zero_lem_1314, smul_mul_assoc, mul_smul_comm] at this))⟩
  have hs : g ∈ PolynomialRingsNs1658 H F (polynomial_rings_eq_lem_776 ⊤ μ) := by
    rw [← inv_smul_smul₀ matrix_linear_eq_lem_1198 g, ← eg]
    exact Submodule.smul_mem _ _ (matrix_inj_mem_lem f fun a b h => not_not.1 (mt (h3 a b) h))
  obtain ⟨E, hE⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 e
  have primeSpectrumIdealPrimeSpectrumDef_10 : ψ.mapMatrix g = f.mapMatrix (w + E * Γ') * g := cn (by
    have := congrArg f.mapMatrix hE
    rw [show f.mapMatrix (Γ.map φ) = ψ.mapMatrix (f.mapMatrix Γ) from Matrix.ext fun _ _ => (hψ _).symm, map_add, map_mul, eg, matrix_eq_lem_2760,
      matrix_eq_lem_2760, map_pow, map_pow, map_natCast, map_natCast] at this
    rw [this, map_add, map_mul, h_step_hyp_1498, add_mul, mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 gg, smul_add, mul_smul_comm, mul_smul_comm,
      mul_one, two_mul, pow_add, mul_smul])
  have hw : f.mapMatrix (w + E * Γ') ∈ coreArithmeticDef_2786 H f := matrix_mem_of_inj_lem_2 h_eq_hyp_7368.toArtinGaloisNs636 artin_galois_mem_lem_526 (by
    rw [← mul_one (f.mapMatrix _), ← gg, ← mul_assoc, ← primeSpectrumIdealPrimeSpectrumDef_10]
    exact matrix_linear_eq_lem_2506 (matrix_exists_lem_160 ψ hg) ⟨.of_mul_eq_one g (mul_eq_one_comm.1 gg), MatrixLinearNs2814.core_arithmetic_eq_lem_90 hg.2 gg⟩) fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := (hc.map (j.comp ι)).exists_left_inv
  have hr' := congrArg f hr
  rw [map_natCast, map_mul, map_natCast, map_one] at hr'
  obtain ⟨𝒟, artinGaloisDef_260⟩ := artinGaloisDef_260
  obtain ⟨d, -, k, hk, e1⟩ := ((artinGaloisDef_260 F (MatrixLinearNs2.core_arithmetic_le_lem_408 (.of_mul_eq_one_right _ hr')) g).1 hg).exists
  obtain ⟨m, hm, core_arithmetic_le_lem_4728⟩ := finrank_exists_of_card_abs_lem (M := matrix_linear_eq_of_mvpoly_poly_lem_4 r d) (c := c) hψ h_eq_hyp_7368 γ₀ artin_galois_mem_lem_526 as hV linear_recurrence_eq_zero_of_submodule_matrix_lem_4 hg (matrix_linear_eq_lem_10742 δ.two ▸ hk) (by
    rw [matrix_ne_zero_lem_26, matrix_linear_eq_of_mvpoly_poly_lem_4, smul_mul_assoc, ← e1, smul_smul, hr', one_smul]) hs hw primeSpectrumIdealPrimeSpectrumDef_10
  obtain ⟨ν, -, k₁, hk₁, k₂, hk₂, e2⟩ := γ.matrix_linear_exists_lem_1072 U hm
  obtain ⟨K, hK, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 γ.two hk₁
  obtain ⟨K', hK', rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 γ.two hk₂
  have tr : ∀ K : CoreArithmeticNs1920 n V₀.toSubring, c.mapMatrix (V₀.toSubring.subtype.mapMatrix K) = f.mapMatrix ((j.comp ι).mapMatrix K) :=
    fun K => Matrix.ext fun _ _ => (matrix_eq_lem_2036 _ (f.comp (j.comp ι)) _).symm
  have ia : ∀ K ∈ G H (polynomial_rings_eq_lem_776 ⊤ μ) ⊤, f.mapMatrix ((j.comp ι).mapMatrix K) ∈ coreArithmeticDef_2786 H f := fun K a => ⟨_, matrix_exists_lem_160 _ (γ.toArtinGaloisNs636.matrix_linear_prop_lem_1686 a), rfl⟩
  obtain ⟨A, hA, eA⟩ := mul_mem core_arithmetic_le_lem_4728 (ia _ hK')
  have matrix_linear_eq_lem_9940 := MatrixLinearNs2.combinatorics_graph_eq_lem_540 (H := H) (R := F) ν (Units.map (c : ℚ →* F) ϖ)
  nth_rw 1 [← convex_measure_eq_of_matrix_lem_154] at matrix_linear_eq_lem_9940
  rw [e2, map_mul, map_mul, tr, tr, mul_assoc, mul_assoc, mul_eq_one_comm] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 : g = f.mapMatrix A * (H.tensorPower (-ν) (Units.map c ϖ) * f.mapMatrix ((j.comp ι).mapMatrix K)) := by
    rw [eA]; simp only [mul_assoc] at matrix_linear_eq_lem_9940 ⊢; rw [matrix_linear_eq_lem_9940, mul_one]
  have mvpoly_poly_eq_lem_1986 : ∀ i, H.wt i ⬝ᵥ ν ≤ N := fun i => by
    obtain ⟨_, ⟨A', -, rfl⟩, -, a1⟩ := core_arithmetic_exists_lem_984 (f := f) ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, -, rfl⟩, a2, -⟩ := core_arithmetic_exists_lem_984 (ia _ hK)
    have : f.mapMatrix (A' * Γ * B) = (p : F) ^ N • H.tensorPower (-ν) (Units.map c ϖ) := by
      rw [map_mul, map_mul, eg, matrix_linear_eq_lem_662, mul_smul_comm, ← mul_assoc, a1, one_mul, smul_mul_assoc, mul_assoc, a2, mul_one]
    have := (MatrixLinearNs2.artin_galois_iff_lem_796 (A := V.toSubring) (ϖ := Units.map c ϖ) (r := N + H.wt i ⬝ᵥ -ν) (h_irred_hyp ▸ natCast_mem _ p) fun h => by
      obtain ⟨b, hb⟩ := (hV _).1 h
      exact nu_2 M (.of_mul_eq_one b (artin_galois_mem_lem_526 (by rw [map_mul, hb, map_natCast, ← h_irred_hyp, map_one, Units.mul_inv])))).1
        ((hV _).2 ⟨_, (congrFun (congrFun this i) i).trans (by
          rw [Matrix.smul_apply, ArtinGaloisNs1828.tensorPower, diagonal_apply_eq, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, h_irred_hyp,
            smul_eq_mul])⟩)
    rw [dotProduct_neg] at this; omega
  have polynomial_rings_eq_lem_4406 : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N := fun i => abs_le.2 ⟨by
    obtain ⟨j, hj⟩ := MatrixLinearNs2.matrix_linear_eq_lem_3368 γ.submodule_eq_lem_354 i
    have := mvpoly_poly_eq_lem_1986 j
    rw [MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 hj] at this; omega, mvpoly_poly_eq_lem_1986 i⟩
  refine ⟨_, ⟨ν, ι.mapMatrix K, ⟨matrix_surj_le_lem ι γ.two hK, Matrix.ext fun _ _ => hι _⟩, polynomial_rings_eq_lem_4406, rfl⟩, A, hA, polynomial_rings_eq_lem artin_galois_mem_lem_526 ?_⟩
  have mvpoly_poly_det_exists_lem_2 : (p : F) ^ N • (H.tensorPower (-ν) (Units.map c ϖ) * diagonal fun i => ((p : F) ^ (1 - H.wt i ⬝ᵥ μ).toNat) ^ N) = cont_eq_lem_108 p H μ N ν F := by
    rw [ArtinGaloisNs1828.tensorPower, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (hμ i)
    rw [Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, h_irred_hyp, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ p0, ← zpow_add₀ p0, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (matrix_linear_le_of_abs_lem_6 hμ polynomial_rings_eq_lem_4406 i).1,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
    congr 1; ring
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, map_mul, matrix_iff_lem_152, matrix_iff_lem_152, map_pow, matrix_eq_lem_1406, ← mvpoly_poly_det_exists_lem_2, eg, matrix_linear_eq_lem_662, coeffDef_30, diagonal_pow,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun x => _ • (_ * (_ * x))) (core_arithmetic_mem_lem_358 (matrix_inj_mem_lem f (matrix_inj_mem_lem _ (MatrixLinearNs2.matrix_linear_mem_lem_1222 hK))) fun z => ((p : F) ^ (1 - z).toNat) ^ N)

theorem prime_val_lt_lem_2 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) (s : CoreArithmeticNs1734.PolynomialRingsNs1658) (c₁ : ℕ) : ∃ c, 0 < c ∧ ∀ p (e : CoreArithmeticNs1734.Loc p), e.toPolynomialRingsNs1658 = s → c < p → c₁ < p ∧ p.Prime ∧ MatrixLinearNs1720 p e.W ∧
    (polynomial_rings_eq_lem_4420 p e.W).IsMaximal ∧ Lift p e.artinGaloisDef_1360 ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.artinGaloisDef_1360 ∧ ∃ c₀, LinearRecurrenceNs94 e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → MatrixLinearNs2206 e.H R ∧ CoreArithmeticNs654 e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.submoduleZmodDef_2
  obtain ⟨b, -, hb⟩ := core_arithmetic_mem_lem_478 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  have artinGaloisDef_260 : LinearRecurrenceNs94 e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → MatrixLinearNs2206 e.H R ∧ CoreArithmeticNs654 e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (core_arithmetic_eq_of_prime_lem_112 hp u (by omega)), core_arithmetic_eq_of_prime_lem_112 hp u (by omega)⟩
  have M : (polynomial_rings_eq_lem_4420 p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [polynomial_rings_eq_lem_4420, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := MatrixLinearNs2.core_arithmetic_eq_lem_4108 d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have witt_subspace_eq_lem_336 := q (e.W.comap c).toSubring fun u => nu_2 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, matrix_linear_prop_of_matrix_lem (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) witt_subspace_eq_lem_336.2.1 witt_subspace_eq_lem_336.2.2 artinGaloisDef_260 hμ hp, b, artinGaloisDef_260, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end PureShimura.CoreArithmeticNs3034
