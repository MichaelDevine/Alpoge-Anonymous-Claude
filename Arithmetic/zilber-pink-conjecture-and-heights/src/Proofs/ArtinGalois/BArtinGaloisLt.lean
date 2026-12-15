import Proofs.LinearRecurrence.BAbsLe986

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {S : WittSubspaceNs1120}
theorem artin_galois_lt_lem_848 {D : PolynomialRingsNs280} {U₀} (h : Top.ArtinGaloisNs1640 D U₀) : Top.IsMvpolyPolyMvpolyExistsPred18 D := let ⟨E, p, a, _⟩ := h.2; ⟨E, p, a⟩
theorem artin_galois_lt_lem_104 {p c r : ℕ} (v : ArtinGaloisNs2550 p) (h : ¬ p ∣ r) (d : c.factorial ∣ r) : c < p :=
  not_le.1 fun a => h ((v.hp.1.dvd_factorial.2 a).trans d)
theorem artin_galois_eq_lem_6664 (mvpoly_poly_deriv_eq_lem_24 : PolynomialRingsMapsNs → FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (val_iff_lem_160 : MvpolyPolyMatrixStruct6) (ne : IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (x : Ext S) : IsPrimeLePred96 S := by
  intro D U₀ s y hy k η R i σ hi hh top l _ v ε τ e hτ
  obtain ⟨r₀, _, r2, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := x.abs_exists_lem_148.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, abs_exists_lem_148⟩ := x.abs_exists_lem_148.2.1 D (artin_galois_lt_lem_848 s) r₀ r2
  obtain ⟨_, tac_step_4⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, abelianHeightsDef_526, -, tac_step_4⟩ := tac_step_4 y k η hi hh
  obtain ⟨_, st⟩ := matrix_linear_eq_lem_192 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 log h_step_hyp_59162 D l
  obtain ⟨_, pl⟩ := norm_iff_lem (mvpoly_poly_deriv_eq_lem_24 x.ar.2.1) h_step_hyp_24102
  have := hi.2.1
  have convexMeasureDef_642 := (Fact.out : l.Prime).pos
  have o : CoreArithmeticNs112 (K R (l ^ 2 * (9 * r₀)) ⊓ (IsPolynomialRingsEqPred380 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (IsPolynomialRingsEqPred380 k)) := (linear_recurrence_eq_lem_664 R (by positivity)).convex_measure_prop_lem_8
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := st R v.κ _ _ 1 (one_mem _) (inf_le_left.trans (core_arithmetic_ne_lem_180 (dvd_mul_right _ _))) le_rfl
    (fun g a b c => mul_mem (mul_mem a c) (inv_mem a)) (o.IsArtinGaloisLtPred2 h_step_hyp_24102)
  obtain ⟨k', _, o'⟩ := (o.convex_measure_prop_lem_8 (linear_recurrence_eq_lem_664 R (pow_pos convexMeasureDef_642 j))).mono polynomial_rings_le_lem_1128
  obtain ⟨r', r1, u⟩ := linear_recurrence_exists_lem_24 h_step_hyp_24102 (k ⊔ k')
  replace u := linear_recurrence_exists_lem_56 u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := pl k N g₁ _ (a3 g₁ a1) (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => linear_recurrence_le_lem_58 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (linear_recurrence_le_lem_58 le_sup_right (u q O σ a b c d))
  have core_arithmetic_ne_zero_lem_70 := artin_galois_lt_lem_104 w polynomial_rings_eq_lem_3516 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := mul_mem a1 (a2 mvpoly_poly_eq_lem_1986)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, abs_exists_lem_148, -⟩ := abs_exists_lem_148 p w y γ polynomial_rings_eq_lem_4406 (matrix_linear_mem_of_mvpoly_poly_lem_134 y hi.1 hy) ((prime_iff_lem_24 (by omega) mk).1 (core_arithmetic_ne_lem_180 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 log_sum_prod_exists_lem _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (tac_step_4 p w (mt (fun d => (d.mul_right _).mul_left _) polynomial_rings_eq_lem_3516) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 (g₁ * g).2)) (polynomial_rings_exists_lem_690 ▸ mk)
  have t := core_arithmetic_le_lem_4662 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk abs_exists_lem_148
  obtain ⟨W, -, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := t l (by omega)
  obtain ⟨W', -, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388, -⟩ := t 3 (by omega)
  refine (polynomial_rings_le_lem_1056 g mvpoly_poly_eq_lem_1986 ε e τ hτ).trans ?_
  rw [one_mul, ← linear_recurrence_eq_lem_260 v.κ mvpoly_poly_eq_lem_1152 log (core_arithmetic_ne_lem_180 (dvd_mul_right _ _) m1) e (mul_pos (mul_pos c0 abs_exists_lem_148.frob.1) one_pos), linear_recurrence_eq_lem_868 _ h_step_hyp_59162 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 e,
    ← linear_recurrence_eq_lem_868 i h_step_hyp_59162 complexAnalyticDef_66 h_le_hyp_11112 mvpolyPolyDef_388 e]
  exact top.2 ε e _ (pow_mem (core_arithmetic_ne_lem_180 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
theorem matrix_linear_ne_zero_lem_412 (x : IsDiscrPrimeValExistsPred S) {D : PolynomialRingsNs280} (s : Top.IsMvpolyPolyMvpolyExistsPred18 D) : ∃ c : ℕ, ∀ {y k η} (R : ArtinGaloisNs2828 (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).ArtinGaloisNs846 k y →
    (S.C D).PolynomialRingsNs56 k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, SchemesCurvesNs752 r (K R (N ^ j)) := by
  obtain ⟨c, n, h⟩ := x D s
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, fun {y k η} R N X a b MatrixLinearNs996 p q => ?_⟩
  obtain ⟨r, abelianHeightsDef_526, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_zmod_exists_lem_12 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos abelianHeightsDef_526 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (prime_iff_lem_24 (pow_pos MatrixLinearNs996 j) m).2 (h _ q O σ γ (pow_pos MatrixLinearNs996 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, MatrixLinearNs996.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (linear_recurrence_iff_lem_16.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine abs_le_lem_986 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (card_ne_zero_lem_44 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd MatrixLinearNs996 N.prod_primeFactors_dvd) _)
theorem abelian_heights_le_lem_14 (a a' n n' b b' c : ℕ) : ∃ e : ℕ, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => card_ne_zero_lem_44 (abs_le_lem_986 x (abs_le_lem_986 x (linear_recurrence_le_lem_46 x (I.trans (linear_recurrence_le_lem_46 x (linear_recurrence_le_lem_88 x a') (linear_recurrence_le_lem_46 x (linear_recurrence_le_lem_88 x a)
    (linear_recurrence_le_lem_46 x (card_ne_zero_lem_44 N n) (card_ne_zero_lem_44 N n'))))) d) (abs_le_lem_986 x s (abs_le_lem_986 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem artin_galois_eq_lem_918 (mvpoly_poly_deriv_eq_lem_24 : PolynomialRingsMapsNs → FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (val_iff_lem_160 : MvpolyPolyMatrixStruct6) (ne : IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) : IsArtinGaloisEqPred120 S := fun x D D' s s' => by
  obtain ⟨a, st⟩ := matrix_linear_eq_lem_192 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 log h_step_hyp_59162 D 3
  obtain ⟨a', st'⟩ := matrix_linear_eq_lem_192 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 log h_step_hyp_59162 D' 3
  obtain ⟨b, core_arithmetic_eq_lem_13686⟩ := matrix_linear_ne_zero_lem_412 x.abs_exists_lem_148.2.2.2.2.2 s
  obtain ⟨b', h_step_hyp_17642⟩ := matrix_linear_ne_zero_lem_412 x.abs_exists_lem_148.2.2.2.2.2 s'
  obtain ⟨c, pl⟩ := norm_iff_lem (mvpoly_poly_deriv_eq_lem_24 x.ar.2.1) h_step_hyp_24102
  refine (abelian_heights_le_lem_14 a a' (D.n ^ 2) (D'.n ^ 2) b b' c).imp fun e h y y' k η R R' i N r g₀ h1 h2 h3 h4 MatrixLinearNs996 abelianHeightsDef_526 u m m' => ?_
  have := h1.2.1
  have val_fld_3528 := h2.1
  have convexMeasureDef_642 := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast MatrixLinearNs996
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have core_arithmetic_le_lem_5916 : 3 ≤ X := by linarith
  have polynomial_rings_le_lem_1608 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact linear_recurrence_le_lem_46 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := core_arithmetic_eq_lem_13686 R _ X h1 h2 M0 (by linarith) polynomial_rings_le_lem_1608
  obtain ⟨t', matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := h_step_hyp_17642 R' _ X h3 h4 M0 (by linarith) polynomial_rings_le_lem_1608
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (core_arithmetic_ne_lem_180 (dvd_mul_right _ _)) (core_arithmetic_ne_lem_180 (dvd_mul_right _ _))
  have op := fun j => (linear_recurrence_eq_lem_664 R (pow_pos M0 j)).convex_measure_prop_lem_8 (linear_recurrence_eq_lem_664 R' (pow_pos M0 j))
  have mvpoly_poly_det_exists_lem_2 : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (linear_recurrence_ne_zero_lem_38 R M0).1 (linear_recurrence_ne_zero_lem_38 R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (core_arithmetic_ne_lem_180 (dvd_pow_self _ (by omega))) (core_arithmetic_ne_lem_180 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (core_arithmetic_ne_lem_180 (mvpoly_poly_det_exists_lem_2 _ _ (by omega))))) polynomial_rings_le_lem_1056
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, mvpoly_poly_eq_lem_1986, B, polynomial_rings_eq_lem_4406, j', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).IsArtinGaloisLtPred2 h_step_hyp_24102)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (core_arithmetic_ne_lem_180 (mvpoly_poly_det_exists_lem_2 j' _ (by omega))))).trans core_arithmetic_le_lem_4402
  obtain ⟨p, v, g, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (polynomial_rings_eq_lem_3516 _ (mul_mem m1 (le (a2 mvpoly_poly_eq_lem_1986)))) (by positivity)
    ((op _).mono s2) (linear_recurrence_exists_lem_56 u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      matrix_linear_eq_lem_12402 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have log_sum_prod_exists_lem := mul_mem mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406 c1)
  have abelian_heights_eq_lem_2914 := mul_mem m1 (le (a2 log_sum_prod_exists_lem))
  have val_fld_1812 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 log_sum_prod_exists_lem)
  rw [← mul_assoc] at abelian_heights_eq_lem_2914
  refine ⟨p, v, _, c2, combinatoricsGraphDef_634, mt (·.mul_right _) matrix_linear_eq_lem_12938, ⟨abelian_heights_eq_lem_2914.1, mul_assoc _ g₂ g ▸ polynomial_rings_exists_lem_148 _ log_sum_prod_exists_lem⟩, ⟨abelian_heights_eq_lem_2914.2, val_fld_2500 g c1⟩,
    linear_recurrence_iff_lem_100.2 (core_arithmetic_ne_lem_180 (dvd_mul_left _ _) val_fld_1812.1), linear_recurrence_iff_lem_100.2 (core_arithmetic_ne_lem_180 (dvd_mul_left _ _) val_fld_1812.2), combinatoricsGraphDef_290.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) polynomial_rings_le_lem_1608 (by linarith) t1 matrix_linear_lt_lem_352 ?_
  exact_mod_cast polynomial_rings_exists_lem_690.trans (Nat.mul_le_mul_left _ (polynomial_rings_le_lem_1128.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (linear_recurrence_ne_zero_lem_38 R M0).2 (linear_recurrence_ne_zero_lem_38 R' M0).2)))))
end PureShimura.ArtinGaloisNs896.B
