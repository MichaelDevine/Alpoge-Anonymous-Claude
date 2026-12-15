import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticInjNsPolynomialRingsNs1660

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsArtinGaloisPropPred116 tensor_liouville_le_lem_2)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80)
variable {g r : ℕ}

lemma artin_galois_exists_of_val_lem_6 {F Λ : Type} [Field F] (R : Subring F) [IsLocalRing R] {z : F} (z0 : z ≠ 0) (x : Λ → F)
    (key : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧
      (∀ m', V.valuation (x m') ≤ V.valuation (x m)) ∧ V.valuation (x m) ^ D = V.valuation z ^ k)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1)
    (hR : ∀ m (D : ℕ) (k : ℤ), (∀ i, x m ^ D / z ^ k ∈ O i) → x m ^ D / z ^ k ∈ R) :
    ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = x m ^ D := by
  have coeffDef_70 : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  choose m D k CoreArithmeticNs646 top eq using fun i => key (O i) (hO i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have mem : ∀ m', x m' ^ D j / z ^ k j ∈ R := fun m' => hR _ _ _ fun i => by
    have := hj i
    rw [div_le_div_iff₀ (by exact_mod_cast CoreArithmeticNs646 j) (by exact_mod_cast CoreArithmeticNs646 i)] at this
    have le : k j * D i ≤ k i * D j := by exact_mod_cast this
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_zpow₀, div_le_one₀ (zpow_pos (coeffDef_70 _) _)]
    refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
      ((pow_le_pow_iff_left₀ zero_le' zero_le' (CoreArithmeticNs646 i).ne').1 ?_)
    rw [pow_right_comm, eq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    exact zpow_le_zpow_right_of_le_one₀ (coeffDef_70 _) (hz i).le le
  obtain ⟨V, hV, h_step_hyp_39134, hl⟩ := core_arithmetic_le_lem_1750 R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV
  have e1 : (O j).valuation (x m') = (O j).valuation (x (m j)) := le_antisymm (top j m') (val_le_lem_290 h_step_hyp_39134 (top' _))
  have e2 : (O j).valuation (x m') ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_zpow₀] at eq' ⊢
    exact le_antisymm (val_le_lem_290 h_step_hyp_39134 eq'.le) (val_le_lem_290 h_step_hyp_39134 eq'.ge)
  have matrix_linear_eq_lem_9940 : k' * D j = k j * D' := zpow_right_injective₀ (coeffDef_70 _) (hz j).ne (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [_root_.zpow_mul, _root_.zpow_mul, ← e2, ← eq, e1, zpow_natCast, zpow_natCast, pow_right_comm])
  have matrix_linear_eq_lem_662 : V.valuation (x m') ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by
      rw [pow_right_comm, eq', ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, matrix_linear_eq_lem_9940])
  have matrix_linear_eq_lem_8308 : V.valuation (x m' ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, matrix_linear_eq_lem_662, div_self (zpow_pos (coeffDef_70 V) _).ne']
  refine ⟨m', D j, k j, CoreArithmeticNs646 j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ (zpow_ne_zero _ z0)⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, matrix_linear_eq_lem_8308, inv_one]
  · rw [c, map_zero] at matrix_linear_eq_lem_8308; exact zero_ne_one matrix_linear_eq_lem_8308

theorem matrixLinearDef_1486 (sys : IsArtinGaloisLtPred8) (act : IsArtinGaloisExistsPred200) (artin_galois_eq_lem_9628 : IsFinrankExistsPred162) (H : CurveReduction.IsIdealPrimeValExistsPred) : IsValNeZeroPred2 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C t T₁ T₂ S X Z T ξ ev N L e G 𝓗 w O D _ hL ok gt artin_galois_le_lem_2152 t0 v1 hw mm hO hz mvpolyPolyDef_720 ex
  have h := D.mod
  obtain ⟨κ, h_ne_zero_hyp_520, hκ, v2, -, finrank_log_ne_zero_of_inf_place_lem⟩ := core_arithmetic_eq_of_matrix_lem_476 lw.1 v1
  obtain ⟨c, hs⟩ := artin_galois_eq_lem_9628 g r M m n lw
  obtain ⟨-, hU, fd, -⟩ := hs 𝕃 I c₀ C t S X Z T ξ ev N G L D hL ok
  have h_eq_hyp_7516 := hL.pos
  have polynomial_rings_eq_of_inj_prod_lem : w.valuation (((2 * N) ^ X ^ c : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, Nat.cast_ofNat, v2, finrank_log_ne_zero_of_inf_place_lem, one_mul, one_pow]
  have matrixLinearDef_936 : (2 * N) ^ X ^ c ≠ 0 := by have := h.pos; positivity
  have submoduleDef_248 : ∀ {b y : 𝕃}, (2 * N) ^ X ^ c * b * y ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T → ((2 * N) ^ X ^ c : ℕ) * (b * y) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := fun hy => by
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  have x : ∀ i, ξ i ∈ PolynomialRingsNs1660 (G.K L T ξ) ev w := fun i => artin_galois_mem_of_val_lem_38 finrank_log_ne_zero_of_inf_place_lem (h.hs i).1
  have h_step_hyp_17430 : ∀ i, ξ i ∈ G.K L T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, MatrixLinearNs2108 L a → G.U L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, b, rfl⟩))
  have e2 : ∀ a, MatrixLinearNs2108 L a → G.U' L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inr ⟨a, b, rfl⟩)
  have tot_deg_exists_of_mvpoly_poly_lem_8 := mvpoly_poly_mem_lem_266 h
  have artin_galois_eq_lem_1714 := CurveReduction.artin_galois_mem_lem_198 T 0
  rcases t with ⟨U, c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, st, k, hk⟩ := ex rfl
    refine ⟨γ, st, ⟨k, hk⟩, mm γ st ⟨k, fun y hy => ?_⟩⟩
    have hy' := core_arithmetic_eq_zero_lem_438 hy (core_arithmetic_dvd_lem_10 ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) y)
    have a1 := submoduleDef_248 (hU y hy 0 (.inl rfl)).1
    have a2 := submoduleDef_248 (hU _ hy' 0 (.inl rfl)).2
    rw [pow_zero, one_mul] at a1 a2
    have witt_subspace_eq_lem_336 := witt_subspace_mem_lem_138 matrixLinearDef_936 a1
    have core_arithmetic_exists_lem_182 := witt_subspace_mem_lem_138 matrixLinearDef_936 a2
    have mvpoly_poly_eq_lem_1986 := (gt.2 y hy).1
    have polynomial_rings_eq_lem_4406 := (gt.2 _ hy').2
    rw [CurveReduction.artin_galois_mem_lem_24 _ (pow_mem artin_galois_eq_lem_1714 e) witt_subspace_eq_lem_336, CurveReduction.artin_galois_eq_zero_lem_8 _ artin_galois_eq_lem_1714, mul_right_inj' (pow_ne_zero e t0)] at mvpoly_poly_eq_lem_1986
    rw [CurveReduction.artin_galois_mem_lem_24 _ (pow_mem artin_galois_eq_lem_1714 e) core_arithmetic_exists_lem_182, CurveReduction.artin_galois_eq_zero_lem_8 _ artin_galois_eq_lem_1714, mul_right_inj' (pow_ne_zero e t0)] at polynomial_rings_eq_lem_4406
    have := val_lt_lem_106 (core_arithmetic_mem_lem_746 hO) mvpolyPolyDef_720 (sub_mem (artin_galois_mem_of_val_lem_38 polynomial_rings_eq_of_inj_prod_lem a1) (mul_mem (pow_mem (x _) k) (artin_galois_mem_of_val_lem_38 polynomial_rings_eq_of_inj_prod_lem a2)))
      (sub_mem (e1 y hy) (mul_mem (pow_mem (h_step_hyp_17430 _) k) (e2 _ hy'))) (sub_mem witt_subspace_eq_lem_336 (mul_mem (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 _) k) core_arithmetic_exists_lem_182)) (hk y hy)
    rwa [CurveReduction.artin_galois_mem_lem_14 _ witt_subspace_eq_lem_336 (mul_mem (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 _) k) core_arithmetic_exists_lem_182), CurveReduction.artin_galois_mem_lem_24 _ (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 _) k) core_arithmetic_exists_lem_182,
      CurveReduction.artin_galois_eq_zero_lem_8 _ (tot_deg_exists_of_mvpoly_poly_lem_8 _), h.mvpoly_poly_eq_lem_994, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406] at this
  · obtain ⟨N', s, hs, matrixLinearDef_216, hH, hq⟩ := mm
    refine ⟨N', s, hs, matrixLinearDef_216, hH, fun a ha => ?_⟩
    obtain ⟨-, a0, -, -, sumDef_606, IsConvexMeasureExistsPred82, hρ, -⟩ := D.ty
    obtain ⟨Q, -, coreArithmeticDef_482⟩ := D.div
    obtain ⟨⟨-, hT, -, n0, -, rat⟩, ok⟩ := ok
    obtain ⟨root, IsMatrixSumEqPred2⟩ := ok L hL
    obtain ⟨S0, MatrixLinearNs996⟩ := core_arithmetic_prop_lem_3806 sys h_eq_hyp_7516.ne' hT n0
    have S1 : CoreArithmeticNs3798 (2 * L) (G.ζ L) (G.U' L) := CoreArithmeticNs3798.tensorLiouvilleDef_10 G.j G.j.injective (by
      simpa only [root, fun a => (IsMatrixSumEqPred2 a).2] using S0)
    have WittSubspaceWeightNs10 : ArtinGaloisMemNs (2 * L) (G.U' L) := fun a => (MatrixLinearNs996 a).imp fun m hm c => hm (by rw [← (IsMatrixSumEqPred2 _).2, c, map_zero])
    have submoduleZmodSubmoduleDef : ξ I.z ≠ 0 := fun c => D.ne (by rw [← h.mvpoly_poly_eq_lem_994, c, CurveReduction.artin_galois_eq_zero_lem_6])
    have polynomial_rings_exists_lem_690 : MatrixLinearNs2108 L ((4 : ℤ) • a) := ⟨a, ha, fun j => rfl⟩
    have h_step_hyp_12138 : ∀ η, MatrixLinearNs2108 L ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η) := fun η =>
      core_arithmetic_eq_zero_lem_438 polynomial_rings_exists_lem_690 (by rw [map_add, map_smul wt (2 * L : ℤ), core_arithmetic_eq_zero_lem_704, smul_zero, add_zero])
    obtain ⟨o, μ, hμ, coreArithmeticDef_1110⟩ := abs_iff_lem_212.1 polynomial_rings_exists_lem_690
    have := val_mem_lem_18 (E := G.K L T ξ) h hw
    have key : ∀ V : ValuationSubring 𝕃, PolynomialRingsNs1660 (G.K L T ξ) ev w ⊓ (G.K L T ξ).toSubring ≤ V.toSubring →
        ∃ (η : ArtinGaloisFramesNs g) (D : ℕ) (k : ℤ), 0 < D ∧ (∀ η', V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η')) ≤
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η))) ∧
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η)) ^ D = V.valuation (ξ I.z) ^ k := fun V hV => by
      obtain ⟨ψ, t⟩ := S1.polynomial_rings_eq_lem_48 V.valuation WittSubspaceWeightNs10 (by omega) (val_eq_lem_172 V (ofNat_mem V 2)
        (hV ⟨artin_galois_mem_of_val_lem_38 (k := 2) (by simpa using v2) (by simpa using one_mem (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)), (G.K L T ξ).inv_mem (ofNat_mem _ 2)⟩)
        (mul_inv_cancel₀ two_ne_zero))
      have base : ∀ o c, ∃ n : ℤ, ψ ((L : ℤ) • matrix_det_eq_lem c + (L : ℤ) • (4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) ^ a' (none, c₁) =
          V.valuation (ξ I.z) ^ n := fun o c => by
        obtain ⟨η, hη⟩ := t.ex ((L : ℤ) • matrix_det_eq_lem c + (L : ℤ) • (4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o))
        obtain ⟨c', k, linear_recurrence_eq_lem_476, hk⟩ := core_arithmetic_exists_lem_1336 sys hT n0 hκ h_eq_hyp_7516.ne' h_ne_zero_hyp_520 o (c + (2 : ℤ) • η)
        have eq : V.valuation (G.U' L ((L : ℤ) • matrix_det_eq_lem (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o))) =
            V.valuation (ξ (I.u (o, c'))) := core_arithmetic_eq_lem_7088 _ linear_recurrence_eq_lem_476 (G.j.injective (by
          rw [map_pow, map_pow, (IsMatrixSumEqPred2 _).2, hk, ← sumDef_606]; exact congrArg (· ^ k) (rat _).2.symm))
        rw [show (L : ℤ) • matrix_det_eq_lem c + (L : ℤ) • (4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o) + (2 * L : ℤ) • matrix_det_eq_lem η =
          (L : ℤ) • matrix_det_eq_lem (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o) by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]) <;> module, eq] at hη
        have nz : (o, c') ∉ Z' := fun m => t.ne _ (by rw [← hη, IsConvexMeasureExistsPred82 _ m, map_zero])
        refine ⟨a' (o, c'), ?_⟩
        rw [← hη, ← map_pow, (hρ _ nz).1, map_mul, map_pow,
          val_eq_lem_172 V (hV ⟨x _, h_step_hyp_17430 _⟩) (hV ⟨x _, h_step_hyp_17430 _⟩) (hρ _ nz).2, mul_one, zpow_natCast]
      obtain ⟨D', CoreArithmeticNs646, hD⟩ := t.submodule_abs_le_of_matrix_lem (by exact_mod_cast hL) (by omega) ((4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o))
        ((Valuation.ne_zero_iff _).2 submoduleZmodSubmoduleDef) _ fun c => ⟨by
          simpa only [core_arithmetic_ne_zero_lem_44, neg_zero, smul_zero, add_zero] using base none c, base o c⟩
      obtain ⟨k, hk⟩ := hD (pp ((4 : ℤ) • a)) (-μ) (by rwa [abs_neg])
      rw [t.congr (b := (4 : ℤ) • a)
        (by simp only [map_add, map_smul, map_neg, core_arithmetic_eq_zero_lem_592, core_arithmetic_eq_zero_lem_768, neg_zero, smul_zero, add_zero])
        (by rw [coreArithmeticDef_1110]; simp only [map_add, map_smul, map_neg, core_arithmetic_eq_zero_lem_704, core_arithmetic_eq_lem_21690]; module)] at hk
      obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • a)
      exact ⟨η, _, k, Nat.mul_pos CoreArithmeticNs646 a0, fun η' => (t.le _ η').trans hη.ge, by rw [hη, hk]⟩
    let ι := {φ : G.K L T ξ →ₐ[CoreArithmeticNs98 T] 𝕃 // ∃ σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, tensor_liouville_le_lem_2 (G.K L T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      IsArtinGaloisPropPred116 T (G.K L T ξ) ev w (ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ)}
    choose σ s1 s2 witt_subspace_eq_lem_2272 using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, mvpolyPolyDef_720⟩⟩
    obtain ⟨η, D', k, CoreArithmeticNs646, f, f1, f2, linear_recurrence_eq_lem_96, coreArithmeticDef_570⟩ := artin_galois_exists_of_val_lem_6 _ submoduleZmodSubmoduleDef _ key (fun i : ι => ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O (σ i))
      (fun i => le_trans inf_le_left (val_le_lem_220 (artin_galois_mem_of_mvpoly_poly_lem_62 hO _) (witt_subspace_eq_lem_2272 i))) (fun i => (val_iff_lem_312 O _ _).2 (s2 i)) fun η D k hi => by
        have artinGaloisDef_1418 := (G.K L T ξ).div_mem (pow_mem (e2 _ (h_step_hyp_12138 η)) D) (zpow_mem (h_step_hyp_17430 I.z) k)
        have u1 : T 0 ^ X ^ c * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η) ∈ PolynomialRingsNs1660 (G.K L T ξ) ev w :=
          artin_galois_mem_of_val_lem_38 polynomial_rings_eq_of_inj_prod_lem (submoduleDef_248 (hU _ (h_step_hyp_12138 η) _ (.inr le_rfl)).2)
        obtain ⟨j, hj⟩ : ∃ j : ℕ, T 0 ^ j / ξ I.z ^ k ∈ PolynomialRingsNs1660 (G.K L T ξ) ev w := by
          obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · refine ⟨j, ?_⟩
            rw [zpow_natCast, ← div_pow, div_eq_of_eq_mul submoduleZmodSubmoduleDef (coreArithmeticDef_482.trans (mul_comm _ _))]
            exact pow_mem (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ x Q) j
          · refine ⟨0, ?_⟩
            rw [_root_.zpow_neg, zpow_natCast, pow_zero, div_inv_eq_mul, one_mul]; exact pow_mem (x _) j
        refine ⟨matrix_linear_prop_lem_120 H h hw hO artinGaloisDef_1418 (k := X ^ c * D + j) ?_ fun ρ t => ?_, artinGaloisDef_1418⟩
        · have := mul_mem (pow_mem u1 D) hj
          rw [mul_pow, ← pow_mul] at this
          rw [pow_add]; convert this using 1; ring
        · have le := val_le_lem_220 (artin_galois_mem_of_mvpoly_poly_lem_62 hO ρ) t
          rcases (((ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O ρ).valuation_le_one_iff _).2 (le (x I.z))).eq_or_lt with c | c
          · obtain ⟨η', D', k', D1, top, eq⟩ := key _ (le_trans inf_le_left le)
            rw [c, _root_.one_zpow, pow_eq_one_iff_of_nonneg zero_le' D1.ne'] at eq
            refine ((ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O ρ).valuation_le_one_iff _).1 ?_
            rw [map_div₀, map_zpow₀, c, _root_.one_zpow, div_one, map_pow]
            exact pow_le_one' ((top η).trans eq.le) D
          · have c' := (val_iff_lem_312 O _ _).1 c
            have e := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c', t⟩) ⟨_, artinGaloisDef_1418⟩
            exact (congrArg (· ∈ O) e).mp (hi ⟨_, ρ, rfl, c', t⟩)
    have le := val_le_lem_220 (core_arithmetic_mem_lem_746 hO) mvpolyPolyDef_720
    refine ⟨η, D', k, ⟨CoreArithmeticNs646, ?_⟩, hq a η D' k ha ⟨CoreArithmeticNs646, ?_⟩⟩
    · rw [← map_pow, ← coreArithmeticDef_570, map_mul, map_zpow₀, val_eq_lem_172 O (le f1.1) (le f2.1) (mul_inv_cancel₀ linear_recurrence_eq_lem_96), one_mul]
    · obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, k = i - j := ⟨k.toNat, (-k).toNat, (Int.toNat_sub_toNat_neg k).symm⟩
      have sumDef_204 := mul_mem (pow_mem (artin_galois_le_lem_2152 _ (h_step_hyp_12138 η)).2 D') (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 I.z) j)
      have matrix_linear_exists_lem_1364 := mul_mem (pow_mem (pow_mem artin_galois_eq_lem_1714 e) D') (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 I.z) i)
      have e' : f * ((T 0 ^ e) ^ D' * ξ I.z ^ i) =
          (T 0 ^ e * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η)) ^ D' * ξ I.z ^ j := by
        rw [mul_pow, ← coreArithmeticDef_570, zpow_sub₀ submoduleZmodSubmoduleDef, zpow_natCast, zpow_natCast]; field_simp
      have := le_antisymm (val_le_lem_78 h hw f1.1 sumDef_204 matrix_linear_exists_lem_1364 e') (val_le_lem_78 h hw f2.1 matrix_linear_exists_lem_1364 sumDef_204 (by rw [← e', inv_mul_cancel_left₀ linear_recurrence_eq_lem_96]))
      rw [CurveReduction.artin_galois_mem_lem_24 _ (pow_mem (artin_galois_le_lem_2152 _ (h_step_hyp_12138 η)).2 D') (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 I.z) j),
        CurveReduction.artin_galois_mem_lem_24 _ (pow_mem (pow_mem artin_galois_eq_lem_1714 e) D') (pow_mem (tot_deg_exists_of_mvpoly_poly_lem_8 I.z) i), CurveReduction.artin_galois_eq_zero_lem_8 _ (artin_galois_le_lem_2152 _ (h_step_hyp_12138 η)).2,
        CurveReduction.artin_galois_eq_zero_lem_8 _ (pow_mem artin_galois_eq_lem_1714 e), CurveReduction.artin_galois_eq_zero_lem_8 _ artin_galois_eq_lem_1714, CurveReduction.artin_galois_eq_zero_lem_8 _ (tot_deg_exists_of_mvpoly_poly_lem_8 _), CurveReduction.artin_galois_eq_zero_lem_8 _ (tot_deg_exists_of_mvpoly_poly_lem_8 _), h.mvpoly_poly_eq_lem_994,
        (gt.2 _ (h_step_hyp_12138 η)).2, mul_pow, mul_assoc, map_mul, map_mul w.valuation (_ ^ D') (_ ^ i),
        mul_right_inj' ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ (pow_ne_zero _ t0))), map_mul, map_pow, map_pow,
        map_pow] at this
      have s0 := (Valuation.ne_zero_iff w.valuation).2 D.ne
      rw [zpow_sub₀ s0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ s0), this]

end OptimalSubvarieties.CoreArithmeticInjNs
