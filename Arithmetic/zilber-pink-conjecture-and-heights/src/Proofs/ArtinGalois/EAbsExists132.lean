import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2
import Proofs.MatrixLinear.EFinrankExistsCard
import Proofs.MatrixLinear.PolynomialRingsNs402CoreArithmeticNs1746
import Proofs.CombinatoricsGraph.ArtinGaloisNs210CombinatoricsGraphEq
import Proofs.ArtinGalois.ArtinGaloisNs896ArtinGaloisEq
import Proofs.LinearRecurrence.ArtinGaloisNs896LinearRecurrenceNs16
import Proofs.MatrixLinear.ArtinGaloisNs896GenSubmoduleMatrixIff

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.E
open Pointwise
theorem abs_exists_lem_132 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {c : ℕ} (_ : c ≤ submoduleAbsDef_18) : ∃ e ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.primeDef_268 c e := ⟨2 * c + 2 * ((c + 1).factorial * 2 ^ c) * c, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun P X hX h0 h => by
  classical
  obtain ⟨y', p, b⟩ := h _ (Nat.find_spec h0)
  refine ⟨_, Nat.find_spec h0, ?_⟩
  replace b := (Nat.cast_le.2 (Nat.find_min' h0 p)).trans b
  generalize Nat.find h0 = y at b
  have h_eq_hyp_7516 := Real.log_natCast_nonneg y
  have PolynomialRingsNs1846 : 1 ≤ X := by linarith
  rcases le_total (Real.log y) X with l | l
  · refine b.trans ((pow_le_pow_left₀ (by linarith) (show _ ≤ X ^ 2 by nlinarith) c).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ PolynomialRingsNs1846 le_self_add
  have sumDef_200 : (0 : ℝ) < y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith))
  have e := Real.pow_div_factorial_le_exp _ h_eq_hyp_7516 (c + 1)
  rw [Real.exp_log sumDef_200, div_le_iff₀ (by positivity)] at e
  have polynomial_rings_eq_lem_4406 : (y : ℝ) ≤ (2 * Real.log y) ^ c := b.trans (pow_le_pow_left₀ (by linarith) (by linarith) c)
  have k : Real.log y ≤ ((c + 1).factorial * 2 ^ c : ℕ) := le_of_mul_le_mul_left (a := Real.log y ^ c) (by
    rw [← pow_succ]
    refine e.trans ((mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_4406 (by positivity)).trans_eq ?_)
    push_cast
    ring) (pow_pos (by linarith) c)
  generalize (c + 1).factorial * 2 ^ c = K at k ⊢
  have linear_recurrence_eq_lem_500 : 2 * Real.log y ≤ X ^ (2 * K) :=
    calc _ ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by norm_num) hX _
  refine polynomial_rings_eq_lem_4406.trans ((pow_le_pow_left₀ (by linarith) linear_recurrence_eq_lem_500 c).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ PolynomialRingsNs1846 le_add_self⟩
end PureShimura.E
namespace PureShimura.CoreArithmeticNs2568.PolynomialRingsNs402
open NumberField Finset
open Module (finrank)
open E (AlgClosureLoc10)
open PolynomialRingsNs606.PolynomialRingsNs402 (artin_galois_eq_lem_8568)
theorem combinatorics_graph_eq_lem_5680 (d : ℕ) : ∃ c ≤ (d.factorial + d * d) * 2, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1010 d c := ⟨(d.factorial + d * d) * 2, le_rfl, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := schemes_curves_eq_lem_248 m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => linear_recurrence_eq_lem_500 (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := artin_galois_eq_lem_8568 (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (discr_finrank_le_of_submodule_abs_lem (T := T d) (fun z _ => m (linear_recurrence_eq_lem_486.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end PureShimura.CoreArithmeticNs2568.PolynomialRingsNs402
namespace PureShimura.E.ArtinGaloisNs210
open Polynomial
open W (CombinatoricsGraphNs186)
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
theorem ideal_det_prime_exists_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (_ : (S.C D).r 3 ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_462 S D c := ⟨(S.C D).r 3 + 4, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y k η ⟨hy, fd, _, _⟩ ⟨val_fld_3528, s, s0, hs⟩ => by
  choose N MatrixLinearNs996 b hN using fun i => mvpoly_poly_eq_lem (hs i).1 (hs i).2 val_fld_3528
  have finrankDef_12 := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => MatrixLinearNs996 i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (MatrixLinearNs996 i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (finrankDef_12.ne y hy)
  have polynomial_rings_not_lem_24 : PolynomialRingsNs1684.val_iff_lem_8 (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, matrix_linear_ne_zero_lem_350, hT⟩ := finrankDef_12.polynomial_rings_prop_of_mvpoly_poly_lem_412 y hy
  refine ⟨hy, ⟨T, matrix_linear_ne_zero_lem_350, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, polynomial_rings_not_lem_24, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := combinatorics_graph_le_of_fin_place_lem_2 v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := prime_spectrum_ideal_norm_ideal_le_lem_2 v u (d'.trans_le (min_le_right _ _))
  have matrix_linear_eq_lem_4104 := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ matrix_linear_eq_lem_4104 q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.sum_le_lem_288 _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩
end PureShimura.E.ArtinGaloisNs210
namespace PureShimura.E.ArtinGaloisNs210
open Polynomial NumberField Module
open W (CombinatoricsGraphNs186)
theorem artin_galois_exists_lem_882 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (az : PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ((S.C D).ζ 3)) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D c := by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, cl, m0, hm⟩ := PureShimuraBounds.ArtinGaloisNs2270.artin_galois_exists_lem_796 az
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  replace cl : c ≤ PureShimuraBounds.A 2 submoduleAbsDef_18 := cl.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨c + 7, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y k η ⟨hy, fd, abs_mem_lem_412, rk⟩ ⟨val_fld_3528, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, MatrixLinearNs996, e, hw, -⟩ := norm_integral_eq_of_measurable_lem (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have polynomial_rings_lt_lem_158 : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 MatrixLinearNs996 (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, CombinatoricsGraphNs186 (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.MatrixLinearNs852.mono (W.MatrixLinearNs852.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) abs_mem_lem_412
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have coreArithmeticDef_2492 : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ polynomial_rings_lt_lem_158 ▸ div_mem (coreArithmeticDef_2492 i) (coreArithmeticDef_2492 i')⟩,
    ⟨p0, _, polynomial_rings_lt_lem_158, fun i => ⟨coreArithmeticDef_2492 i, hb i⟩⟩, (discr_finrank_le_of_submodule_abs_lem (submodule_mem_lem_2 (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.MatrixLinearNs852.mono hm (le_add_of_nonneg_left p0)
    · exact W.MatrixLinearNs852.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have MatrixLinearNs352 : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have polynomial_rings_le_lem_1128 : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two MatrixLinearNs352 c)
    have polynomial_rings_le_lem_1056 : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have polynomial_rings_exists_lem_148 : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two MatrixLinearNs352 3
    have core_arithmetic_le_lem_6554 : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end PureShimura.E.ArtinGaloisNs210
namespace PureShimura.ArtinGaloisNs896
open NumberField Module
open E (AlgClosureLoc10 PolynomialRingsMapsNs)
open Cardinal
theorem artin_galois_exists_lem_622 (c₁ e : ℕ) : ∃ C ≤ 4 ^ (2 * c₁ + e + 3), 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have h_step_hyp_13280 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_le_hyp_118 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, ht ▸ le_rfl, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC
theorem artin_galois_exists_lem_556 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (h_le_hyp_9776 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_244 c) (h_step_hyp_42366 : ArtinGaloisNs1064.IsValIffPred16) (hD : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2156 c) (hR : _root_.MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.primeDef_12 c := by
  classical
  obtain ⟨c₁, _, hc₁⟩ := h_le_hyp_9776
  obtain ⟨c₂, _, hc₂⟩ := hD
  obtain ⟨C, h_step_hyp_9860, val_fld_3622, hCA⟩ := artin_galois_exists_lem_622 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, h_step_hyp_9860.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, h_le_hyp_13218⟩ := hO
  have matrix_linear_eq_lem_14132 : NumberField k := ⟨⟩
  obtain ⟨L, polynomial_rings_mem_lem_364⟩ := artin_galois_iff_lem_644 k N
  have h_step_hyp_54414 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((polynomial_rings_mem_lem_364 y).1 hy).2 σ hσ
  have h_eq_hyp_9294 : L ≤ artinGaloisDef_320 k := fun y hy => ((polynomial_rings_mem_lem_364 y).1 hy).1
  have h_step_hyp_39566 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_eq_hyp_9294).toLinearMap
      fun a b h => (IntermediateField.inclusion h_eq_hyp_9294).toRingHom.injective h
  have h_le_hyp_7124 : NumberField L := ⟨⟩
  have h_ne_zero_hyp_354 : N ≤ IsPolynomialRingsEqPred380 L := fun σ hσ => (mem_fixingSubgroup_iff LinearRecurrenceNs94).2 fun y hy => h_step_hyp_54414 σ hσ y hy
  have val_fld_4070 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le h_le_hyp_13218
    rw [finrank_eq_lem_56 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_ne_zero_hyp_354
    rw [finrank_eq_lem_56 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero val_fld_4070) this
  have h_step_hyp_54812 : ∀ (σ : LinearRecurrenceNs94) (x : ℂ), x ∈ artinGaloisDef_320 k → σ x ∈ artinGaloisDef_320 k := fun σ x hx =>
    (artin_galois_eq_lem_9510 k σ ⟨x, hx⟩) ▸ (artinGaloisDef_1356 k σ ⟨x, hx⟩).2
  have h_mem_hyp_3380 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_step_hyp_48178, hfix⟩ := (polynomial_rings_mem_lem_364 x).1 hx
    refine (polynomial_rings_mem_lem_364 _).2 ⟨h_step_hyp_54812 _ _ h_step_hyp_48178, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let matrix_linear_iff_lem_150 : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, h_mem_hyp_3380 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : LinearRecurrenceNs94))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : LinearRecurrenceNs94) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : LinearRecurrenceNs94))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : LinearRecurrenceNs94) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := matrix_linear_iff_lem_150.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_step_hyp_41162 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let MvpolyPolyStruct378 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_step_hyp_36840 : NumberField MvpolyPolyStruct378 := ⟨⟩
  have h_eq_hyp_8870 : IsGalois MvpolyPolyStruct378 L := galois_prop_lem_4 _
  let σ : L ≃ₐ[MvpolyPolyStruct378] L := artinGaloisDef_524 σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_step_hyp_29208, h_step_hyp_6874⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have h_iff_hyp_4 : ∀ b, b ∈ h_step_hyp_29208 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_step_hyp_6874, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_step_hyp_29208, b := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_828 : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_step_hyp_29208, b := Finset.prod_pos fun b hb => ((h_iff_hyp_4 b).1 hb).2.1
  have h_ne_zero_hyp_844 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr core_arithmetic_exists_lem_828) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_coeff_sum_eq_hyp_2, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hc₁ MvpolyPolyStruct378 L σ r' h_ne_zero_hyp_844
  have h_discr_prod_mem_hyp : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_step_hyp_29208, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_discr_prod_mem_hyp)
  obtain ⟨v, h_mvpoly_poly_ne_zero_hyp_6, core_arithmetic_eq_lem_15176, -, -⟩ := h_step_hyp_42366 MvpolyPolyStruct378 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_coeff_sum_eq_hyp_2
  have hρ : τ⁻¹ * v.σ ∈ N := artin_galois_mem_lem_572 k N h_le_hyp_13218 _ fun x h_step_hyp_48178 hfix => by
    have hxL : x ∈ L := (polynomial_rings_mem_lem_364 x).2 ⟨h_step_hyp_48178, hfix⟩
    have e' : v.σ x = τ x := (core_arithmetic_eq_lem_15176 ⟨x, hxL⟩).trans (h_step_hyp_41162 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_sum_eq_zero_hyp : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨h_mem_hyp_1646, h_has_deriv_hyp_8, -⟩ := hℓ
    refine ⟨h_mem_hyp_1646, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, coeff_ne_zero_of_val_lem⟩ := hR L ℓ h_mem_hyp_1646 (Int.natCast_dvd.2 h_has_deriv_hyp_8)
    exact coeff_ne_zero_of_val_lem (h_step_hyp_54414 σ' (hU ℓ O σ' h_mem_hyp_1646 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have h_ne_zero_hyp_398 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sum_eq_zero_hyp fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (h_ne_zero_hyp_398 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 h_ne_zero_hyp_398)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have h_log_le_hyp_756 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_lt_hyp_1266 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h_log_le_hyp_918 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_le_hyp_9962 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h_log_le_hyp_1004 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_diff_hyp_84 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans h_log_le_hyp_918) hS0 (by positivity)
  have h_log_le_hyp_800 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_log_hyp_304 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_step_hyp_29208, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_step_hyp_29208, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have polynomial_rings_not_lem_24 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have convexMeasureDef_106 : ∀ b ∈ h_step_hyp_29208, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((h_iff_hyp_4 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 polynomial_rings_not_lem_24) (Finset.prod_ne_zero_iff.2 convexMeasureDef_106), Real.log_mul n1 polynomial_rings_not_lem_24,
      Real.log_prod convexMeasureDef_106]
  have h_sum_hyp_226 : ∑ b ∈ h_step_hyp_29208, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_step_hyp_29208, Real.log b ≤ ∑ b ∈ h_step_hyp_29208, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((h_iff_hyp_4 b).1 hb).2.1) ((h_iff_hyp_4 b).1 hb).2.2
      _ = h_step_hyp_29208.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_6874 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_9962)
  have h_eq_hyp_2550 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_step_hyp_20274 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_le_hyp_13944 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left h_log_le_hyp_1004 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_9962) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left h_le_hyp_13944 (Nat.cast_nonneg _)
  have h_step_hyp_47926 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_log_hyp_304]
    push_cast
    nlinarith
  have h_lt_hyp_1542 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := supp_coeff_le_of_mvpoly_poly_lem_80
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ h_lt_hyp_1542 h_step_hyp_47926 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_mvpoly_poly_ne_zero_hyp_6, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_step_hyp_29208, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((h_iff_hyp_4 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩
end PureShimura.ArtinGaloisNs896
namespace PureShimura.ArtinGaloisNs896
open Matrix LieModule LieAlgebra PureShimura.L
open CoreArithmeticNs2568 (CoreArithmeticNs3798 MatrixLinearNs932)
open PolynomialRingsNs606 (CoreArithmeticNs2466 matrix_linear_prop_lem_2132)
open LieAlgebra.IsKilling
theorem matrix_exists_lem_36 (n : ℕ) : ∃ c ≤ n ^ n, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_460 n c := by
  exact ⟨n ^ n, le_rfl, fun L e 𝔰 _ hs hc => ⟨MatrixLinearNs126.fin hs hc, MatrixLinearNs126.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hs hc, MatrixLinearNs126.submodule_abs_le_of_matrix_lem hs hc⟩⟩
end PureShimura.ArtinGaloisNs896
namespace PureShimura.ArtinGaloisNs896
open Matrix
theorem linear_recurrence_eq_zero_of_card_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (D : PolynomialRingsNs280) (matrix_linear_le_lem_2338 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2344 D c) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2610 D c := by
  obtain ⟨c, _, hc⟩ := matrix_linear_le_lem_2338
  refine ⟨((c + 1) * c + 1) * c + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y U t B h h_le_hyp_10594 => ?_⟩
  have r := matrix_linear_eq_zero_lem_1132 core_arithmetic_le_lem_6338 val_fld_3346 artin_galois_eq_lem_5126 y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, matrix_linear_exists_lem_1252 artin_galois_eq_lem_5126 y U t B h h_le_hyp_10594⟩, matrix_linear_exists_lem_1268 val_fld_3346 artin_galois_eq_lem_5126 c hc y U t B h, r.2.1, r.2.2⟩
end PureShimura.ArtinGaloisNs896
