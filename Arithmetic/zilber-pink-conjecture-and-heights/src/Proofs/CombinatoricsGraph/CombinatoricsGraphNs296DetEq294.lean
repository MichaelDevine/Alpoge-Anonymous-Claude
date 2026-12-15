import Proofs.CoreArithmetic.GWittSubspaceNs304
import Proofs.MatrixLinear.CombinatoricsGraphNs296MatrixLinearNs342
import Proofs.CombinatoricsGraph.PolynomialRingsNs1260CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.CombinatoricsGraphNs296
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.MatrixLinearNs1940 PureShimuraBounds.H.G
theorem det_eq_lem_294 (D : PolynomialRingsNs280) : coreArithmeticDef_2090 D (((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) * D.n) := fun U V y N coreArithmeticDef_426 matrix_linear_le_lem_84 le id pf deriv_norm_integral_le_lem_2 => by
  obtain ⟨v, coreArithmeticDef_584⟩ := MatrixLinearNs806.submodule_exists_lem_24 deriv_norm_integral_le_lem_2
  obtain ⟨M, w, tensorPower⟩ := complex_analytic_exists_lem_92 matrix_linear_le_lem_84
  have M0 : (M : ℝ) ≠ 0 := (MatrixLinearNs806.MatrixLinearNs160.tensorLiouvilleDef_20 tensorPower).ne'
  have E : MatrixLinearNs342 D (matrixLinearDef_666 U) N (card_iff_lem_18 v) := ⟨MatrixLinearNs806.MatrixLinearNs160.submoduleAbsDef_2 coreArithmeticDef_584, fun a _ m => MatrixLinearNs806.MatrixLinearNs160.core_arithmetic_eq_lem_192 coreArithmeticDef_584 a m, complex_analytic_eq_zero_lem_56 coreArithmeticDef_426⟩
  have P0 : MatrixLinearNs342 D (matrixLinearDef_666 V) M (card_iff_lem_18 w) := ⟨MatrixLinearNs806.MatrixLinearNs160.submoduleAbsDef_2 tensorPower, fun a _ m => MatrixLinearNs806.MatrixLinearNs160.core_arithmetic_eq_lem_192 tensorPower a m, complex_analytic_eq_zero_lem_56 matrix_linear_le_lem_84⟩
  have P : MatrixLinearNs342 D (matrixLinearDef_666 V) 1 ((M : ℝ)⁻¹ • card_iff_lem_18 w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.matrix_linear_eq_lem_5210 a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have IsMvpolyPolyCoeffNeZeroPred : ∀ S : CoreArithmeticNs1920 D.n ℤ, (card_iff_lem_18 S * ((M : ℝ)⁻¹ • card_iff_lem_18 w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (MatrixLinearNs806.MatrixLinearNs160.card_abs_le_lem_106 _)
  generalize (M : ℝ)⁻¹ • card_iff_lem_18 w = p at P IsMvpolyPolyCoeffNeZeroPred
  replace id : ∀ x ∈ matrixLinearDef_666 U, ∀ z ∈ matrixLinearDef_666 V, ad D.L ℝ x *ᵥ z ∈ matrixLinearDef_666 V := matrix_linear_mem_of_submodule_lem_100 fun x a z b => submodule_iff_lem_144 (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : CoreArithmeticNs1920 D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (card_iff_lem_18 v *ᵥ a) * ad D.L ℝ (card_iff_lem_18 v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (matrixDef_478 D.L ℝ ∘ₗ (card_iff_lem_18 v).mulVecLin) (matrixDef_478 D.L ℝ ∘ₗ (card_iff_lem_18 v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (card_iff_lem_18 v *ᵥ Pi.single i 1) = card_iff_lem_18 (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [matrix_sum_eq_lem_24]
      exact congrArg _ (funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (card_iff_lem_18 v *ᵥ Pi.single i 1) * ad D.L ℝ (card_iff_lem_18 v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.polynomial_rings_exists_lem, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (MatrixLinearNs2372.MatrixLinearNs440.linear_recurrence_eq_of_matrix_lem_36 _ p _ c (IsMvpolyPolyCoeffNeZeroPred _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have matrix_le_lem_204 : card_iff_lem_18 (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℝ := rfl
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := matrix_linear_prop_of_matrix_lem coreArithmeticDef_426 matrix_linear_le_lem_84 le id pf (T := card_iff_lem_18 ((matrix_linear_mem_lem_2370 D.L ℤ).adjugate * of g)) (d := (matrix_linear_mem_lem_2370 D.L ℤ).det)
    (MatrixLinearNs806.MatrixLinearNs160.tensorLiouvilleDef_20 coreArithmeticDef_584).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (det_ne_zero_lem_14 D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← matrix_le_lem_204, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show card_iff_lem_18 (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (matrix_linear_mem_lem_2370 D.L ℤ).adjugate * of g = T, (matrix_linear_mem_lem_2370 D.L ℤ).det = d at t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 ⊢
  have polynomial_rings_eq_lem_4406 : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, polynomial_rings_not_lem_24⟩ := MatrixLinearNs2372.MatrixLinearNs440.matrix_card_exists_of_norm_lem T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans polynomial_rings_eq_lem_4406))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (MatrixLinearNs2372.MatrixLinearNs440.norm_le_of_matrix_abs_lem_2 _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := matrix_exists_lem_154 (matrix_linear_eq_lem_5762 (connectedComponentIn_subset _ _ coreArithmeticDef_426.1)) matrix_linear_le_lem_2088
      have matrix_linear_eq_lem_9940 := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have matrix_linear_eq_lem_662 := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (card_iff_lem_18 T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at matrix_linear_eq_lem_662
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_9940, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at matrix_linear_eq_lem_662
      rw [← mul_right_cancel₀ hi matrix_linear_eq_lem_662, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (matrix_linear_lt_lem_352 _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, matrix_linear_eq_lem_9940, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, matrix_linear_eq_lem_9940, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have matrix_linear_eq_lem_12402 : ∀ k c, card_iff_lem_18 T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (card_iff_lem_18 T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, matrix_linear_iff_lem_854.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [matrix_eq_lem_1324, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.matrix_linear_eq_lem_5210 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (((N' : ℤ) • (1 : CoreArithmeticNs1920 D.n ℤ) - T * S) *ᵥ a))) _ (submodule_iff_lem_144 m)
    rw [matrix_linear_eq_lem_12402 k _ (by rw [matrix_eq_lem_1324, mulVec_mulVec, ← map_pow, ← map_mul, polynomial_rings_not_lem_24, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      WittSubspaceNs26.matrix_linear_mem_lem_958, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [submoduleDef_248])).trans (Rat.cast_eq_zero.1 e.symm)
end PureShimura.H.CombinatoricsGraphNs296

namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric PureShimuraBounds.H PureShimuraBounds.H.G
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 card_prop_of_matrix_lem matrix_linear_eq_of_matrix_lem_1150 finrank_exists_of_submodule_lem_12)
theorem matrix_linear_eq_lem_12738 {n c₀ : ℕ} (hc₀ : coreArithmeticDef_2256 n c₀) : let p := Fin n × Fin n
    artinGaloisDef_1152 n ((Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p) := by
  classical
  intro p G _ y A K B hA hy hB hb
  let u : CoreArithmeticNs1920 n ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ CoreArithmeticNs1920 n ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : IsMatrixLinearExistsPred384 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.nat_deg_exists_lem_2 MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_eq_lem_1530 MatrixLinearNs2372.ComplexAnalyticNs108.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_le_lem_1966 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  haveI := Fact.mk hl
  let ψ : (p → ℤ) →+ CoreArithmeticNs1920 n (ZMod l) := φ.comp ((AddMonoidHom.id _ + 4 • M).comp u')
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  have h4 : ψ _ = 0 := (Submodule.span_le (p := LinearMap.ker ψ.toIntLinearMap)).2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (hψ _).trans (Set.mem_toFinset.1 (hsub hj) :)) (hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _))
  rw [map_zsmul, hψ, mul_inv_cancel_left, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)] at h4
  exact (smul_eq_zero.1 h4).resolve_left fun h => hN (((ZMod.natCast_eq_zero_iff _ _).1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
theorem matrix_linear_eq_lem_3784 (D : PolynomialRingsNs280) : coreArithmeticDef_2042 D (Module.finrank ℝ (CoreArithmeticNs1920 D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) := by
  have hmul : ∀ γ δ : D.core_arithmetic_eq_of_matrix_lem_476 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : AbelianHeightsNs314 1 (1 : CoreArithmeticNs1920 D.n ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs1658 τ A B → ∀ k γ, ConvexMeasureNs104 A k γ →
        AbelianHeightsNs314 (B ^ ((N + 2) * k)) ((τ γ).1.1) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * k)) ((τ γ)⁻¹.1.1) := by
      rintro τ hτ k _ ⟨L, hL, h_step_hyp_36432, rfl⟩
      suffices h : AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) ((τ L.prod).1.1) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) ((τ L.prod)⁻¹.1.1) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 h.1 this, matrix_linear_eq_of_matrix_lem_1150 h.2 this⟩
      clear hL
      induction L with
      | nil =>
        rw [List.prod_nil, map_one, _root_.inv_one, List.length_nil, mul_zero, pow_zero]
        exact ⟨h1, h1⟩
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_step_hyp_36432 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_step_hyp_36432 δ List.mem_cons_self)
        have core_arithmetic_eq_lem_23628 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (matrix_linear_eq_of_matrix_lem_1150 h4 (le_self_pow₀ hB1 two_ne_zero)) h2) core_arithmetic_eq_lem_23628,
          matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem h3 (matrix_linear_eq_of_matrix_lem_1150 h5 (le_self_pow₀ hB1 two_ne_zero))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ hA k γ hγ
    obtain ⟨-, h4⟩ := word σ' hA' k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (CoreArithmeticNs1920 D.n ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (card_prop_of_matrix_lem h2 hy) h4) ?_, fun _ e => Set.eq_of_mem_singleton e ▸ ⟨matrix_linear_eq_of_matrix_lem_1150 h2 h5, matrix_linear_eq_of_matrix_lem_1150 h3 h5⟩⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (CoreArithmeticNs1920 D.n ℝ) * (k + 1))])
  set o : G → CoreArithmeticNs1920 D.n ℤ := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 with ho
  have tmul : ∀ a b : CoreArithmeticNs1920 D.n ℤ, submoduleDef_244 (a * b) = submoduleDef_244 a * submoduleDef_244 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (CoreArithmeticNs1920 D.n ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ))
  have matrix_linear_mem_lem_2754 : ∀ k m γ, k ≤ m → ConvexMeasureNs104 A k γ → ConvexMeasureNs104 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := finrank_exists_of_submodule_lem_12 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, matrix_linear_mem_lem_2754 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have core_arithmetic_exists_lem_630 : ∀ a γ, submoduleDef_244 (o (a * γ)) = submoduleDef_244 ((σ a).1.1) * submoduleDef_244 (o γ) * submoduleDef_244 ((σ' a)⁻¹.1.1) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have core_arithmetic_eq_lem_7230 : ∀ γ ∈ Submonoid.closure A, submoduleDef_244 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [core_arithmetic_exists_lem_630]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (submoduleDef_244 ((σ' a)⁻¹.1.1))).comp
        (LinearMap.mulLeft ℝ (submoduleDef_244 ((σ a).1.1))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, core_arithmetic_exists_lem_630 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => matrix_linear_mem_lem_2754 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (mvpoly_poly_submodule_exists_lem_6.symm.le (core_arithmetic_eq_lem_7230 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
