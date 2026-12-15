import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq
import Proofs.CoreArithmetic.KCoreArithmeticEqPart11
import Proofs.ArtinGalois.KArtinGalois1366

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270 AbelianHeightsNs314 PolynomialRingsNs1260 polynomial_rings_le_lem_1078)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem polynomial_rings_exists_of_inj_lem_2 {A : Type} [CommRing A] (j φ : A →+* ℂ) (hj : Function.Injective j) (w : A) (h1 : j w ≠ 0)
    (h2 : φ w ≠ 0) : ∃ (A' : Subring ℂ) (ψ : A' →+* ℂ),
      (∀ x, (∀ O : ValuationSubring ℂ, (∀ a, j a ∈ O) → (j w)⁻¹ ∈ O → x ∈ O) → x ∈ A') ∧ ∀ a, val ψ (j a) = φ a := by
  let R := Localization.Away w
  let j' : R →+* ℂ := IsLocalization.Away.lift w (g := j) h1.isUnit
  let φ' : R →+* ℂ := IsLocalization.Away.lift w (g := φ) h2.isUnit
  have e1 : ∀ a, j' (algebraMap A R a) = j a := IsLocalization.Away.lift_eq w _
  have e2 : ∀ a, φ' (algebraMap A R a) = φ a := IsLocalization.Away.lift_eq w _
  let mvpolyPolyDef_1070 : R →+* CurveReduction.IC (Set.range j') := j'.codRestrict _ fun x => CurveReduction.val_iff_lem_282.2 fun O h => h _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := CurveReduction.CombinatoricsGraphNs720.ext _ _ ℂ mvpolyPolyDef_1070 φ' (fun b => by
    obtain ⟨Q, hQ, h0⟩ := (CurveReduction.artin_galois_iff_lem_492 j').1 b.2
    exact ⟨Q, hQ, Subtype.ext ((Polynomial.hom_eval₂ Q mvpolyPolyDef_1070 (CurveReduction.IC _).subtype _).trans h0)⟩) fun x hx => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj w x
      have a1 := congrArg j' h
      have a2 := congrArg φ' h
      rw [map_mul, show j' x = 0 from congrArg Subtype.val hx, zero_mul, e1, ← map_zero j] at a1
      rw [map_mul, map_pow, e2, e2, ← hj a1, map_zero] at a2
      exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero n h2)
  refine ⟨_, ψ, fun x hx => CurveReduction.val_iff_lem_282.2 fun O h => hx O (fun a => h _ ⟨_, e1 a⟩) (h _ ⟨IsLocalization.Away.invSelf w, ?_⟩),
    fun a => by rw [← e1, ← e2]; exact (CurveReduction.matrix_linear_eq_lem_10 ψ (mvpolyPolyDef_1070 _)).trans (RingHom.congr_fun hψ _)⟩
  have := congrArg j' (IsLocalization.Away.mul_invSelf (S := R) w)
  rw [map_mul, e1, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem matrix_linear_eq_lem_3186 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a) (h1 : a ≤ 1) {k Y : ℕ} (h : k ≤ Y) :
    a ^ Y * a⁻¹ ^ k ≤ 1 :=
  (mul_le_mul' (pow_le_pow_of_le_one zero_le' h1 h) le_rfl).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow])

theorem val_mem_lem_84 {l : ℕ} (hl : 0 < l) (k : ℤ) (O : ValuationSubring ℂ) : coreArithmeticDef_2886 (2 * l) k ∈ O :=
  (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le' (n := 32 * l ^ 2) (by positivity)).1 (by
    rw [← map_pow, matrix_card_exists_lem hl, map_one])).le

theorem polynomial_rings_exists_lem_352 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (tr : ArtinGaloisNs3102) (r : ℕ) : ∃ E : ℕ, ∀ g M m (c₀ : MatrixLinearNs1568 g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ absDef_574 g r,
    OptimalSubvarieties.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : tensorLiouvilleDef_74 g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, CoreArithmeticNs1650 T (N * ξ i) X (2 ^ X)) → w ≠ 0 → CoreArithmeticNs1650 T w 1 1 → 0 < D →
    (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, ∃ f, MatrixLinearNs1270 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : ArtinGaloisFramesNs (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = matrix_linear_le_lem_562 L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧ CoreArithmeticNs1650 T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, matrixLinearDef_1624⟩ := matrixLinearDef_1624 IsMatrixSumEqPred2 tr
  obtain ⟨e', gb⟩ := SumStruct2 IsMatrixSumEqPred2 tr
  refine ⟨(e + e') * (r ^ 2 + 1), ?_⟩
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx MatrixLinearNs996 h_step_hyp_1050 hξ polynomial_rings_lt_lem_158 hw CoreArithmeticNs646 ⟨U, hU, inv⟩ hY L a y hL ha hy
  have core_arithmetic_eq_lem_13294 : j w ≠ 0 := (map_ne_zero j).2 polynomial_rings_lt_lem_158
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = mvpolyPolyDef_146 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have WittSubspaceWeightNs10 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have mvpoly_poly_eq_lem_1986 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O WittSubspaceWeightNs10)).2 (CurveReduction.artin_galois_ne_zero_lem_780 _ N)
    have polynomial_rings_eq_lem_4406 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O core_arithmetic_eq_lem_13294)).2 ((O.valuation_le_one_iff _).2 h2))
    have polynomial_rings_eq_lem_3516 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O WittSubspaceWeightNs10), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact matrixLinearDef_1624 g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_4406) (fun c => hx c ▸ (polynomial_rings_eq_lem_3516 _).trans
        ((le_self_pow₀ mvpoly_poly_eq_lem_1986 CoreArithmeticNs646.ne').trans (le_mul_of_one_le_right' polynomial_rings_eq_lem_4406))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, coreArithmeticDef_570⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O core_arithmetic_eq_lem_13294) X), mul_one, ← map_pow,
        ← map_pow j, ← coreArithmeticDef_570, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (CurveReduction.val_le_of_mvpoly_poly_lem_30 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 (CurveReduction.ArtinGaloisNs678.submoduleAbsDef_2 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize h_exp_le_hyp_114 : e' * (r ^ 2 + 1) = E' at hY
  have abelianHeightsDef_334 : (2 * N) ^ Y * w ^ Y * y ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := CurveReduction.artin_galois_iff_lem_48.2 fun O hO => by
    obtain ⟨O, rfl⟩ := CoreArithmeticInjNs.artin_galois_eq_lem_3026 j O
    have h2 : j w ∈ O := CurveReduction.artin_galois_iff_lem_48.1 hw.1 _ hO
    have := (vb O (fun i => CurveReduction.artin_galois_iff_lem_48.1 (hξ i).1 _ hO) h2 _ r (sum_mem_lem_182 M ha)).1
    rw [core_arithmetic_eq_lem_5574 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (matrix_linear_eq_lem_3186 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (matrix_linear_eq_lem_3186 (pos O WittSubspaceWeightNs10) (CurveReduction.artin_galois_ne_zero_lem_780 _ N) (show D * E ≤ Y by omega)))
      (matrix_linear_eq_lem_3186 (pos O core_arithmetic_eq_lem_13294) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨abelianHeightsDef_334, mul_mem hw.1 abelianHeightsDef_334, fun φ ρ r1 r2 => ?_⟩
  by_cases linear_recurrence_eq_lem_96 : val φ w = 0
  · rw [CurveReduction.artin_galois_mem_lem_24 φ hw.artin_galois_le_lem_2152 (CurveReduction.artin_galois_mem_lem_1018 abelianHeightsDef_334), linear_recurrence_eq_lem_96, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := polynomial_rings_exists_of_inj_lem_2 (j.comp (mvpolyPolyDef_588 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.artin_galois_le_lem_2152⟩ core_arithmetic_eq_lem_13294
    (by rwa [← CurveReduction.artin_galois_eq_lem_2930])
  replace hψ : ∀ b ∈ mvpolyPolyDef_588 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (CurveReduction.artin_galois_eq_lem_2930 φ hb).symm⟩
  have convexMeasureDef_642 : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : mvpolyPolyDef_588 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : ArtinGaloisFramesNs (g + r), matrix_linear_le_lem_562 (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : ArtinGaloisFramesNs g, 1 ≤ O.valuation (matrix_linear_le_lem_562 (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => CurveReduction.mvpoly_poly_tot_deg_le_lem_134 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, CurveReduction.mvpoly_poly_mem_lem_24 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).artin_galois_le_lem_2152⟩) (h1 ⟨w, hw.artin_galois_le_lem_2152⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N MatrixLinearNs996.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      CurveReduction.mvpoly_poly_tot_deg_le_lem_134 core_arithmetic_eq_lem_13294 (h1 ⟨w, hw.artin_galois_le_lem_2152⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have core_arithmetic_mem_lem_1174 : ∀ a, matrix_linear_le_lem_562 (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have h_mem_hyp_3112 : ∀ i, ξ i ∈ mvpolyPolyDef_588 T := fun i => CurveReduction.polynomial_rings_mem_lem_538 MatrixLinearNs996 (hξ i).artin_galois_le_lem_2152
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 linear_recurrence_eq_lem_96
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_le_hyp_11092 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (polynomial_rings_le_lem_1078 X) (one_le_pow₀ r1)
  have h_le_hyp_1686 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (CurveReduction.val_le_lem_2 φ MatrixLinearNs996 (h_mem_hyp_3112 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, abs_eq_zero_lem_310, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have h_card_le_hyp_254 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_le_hyp_11092 CoreArithmeticNs646.ne').trans (le_mul_of_one_le_left (by positivity) (polynomial_rings_le_lem_1078 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ abs_eq_zero_lem_310))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_le_hyp_11092.trans h_card_le_hyp_254)) core_arithmetic_mem_lem_1174 (fun k => by
      have zmodZmodDef_140 := mem _ fun O _ _ => val_mem_lem_84 convexMeasureDef_642 k O
      exact ⟨zmodZmodDef_140, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← CurveReduction.artin_galois_eq_zero_lem_8 ψ zmodZmodDef_140, matrix_card_exists_lem convexMeasureDef_642, CurveReduction.tensor_liouville_eq_zero_lem_2]) (by positivity))⟩)
    (fun p hp q hq => by simp only [CurveReduction.artin_galois_mem_lem_24 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, CurveReduction.artin_galois_mem_lem_24 ψ (natCast_mem A _) hp, CurveReduction.sum_mem_lem,
        CurveReduction.sum_mem_lem_4 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, core_arithmetic_mem_lem_1174 _⟩,
        (CurveReduction.artin_galois_eq_lem_2930 ψ (core_arithmetic_mem_lem_1174 _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (h_mem_hyp_3112 _)).2]; exact (h_le_hyp_1686 _).trans h_card_le_hyp_254)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, coreArithmeticDef_570⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) coreArithmeticDef_570
      simp only [CurveReduction.artin_galois_mem_lem_24 φ (h_mem_hyp_3112 _) (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ h_mem_hyp_3112 f), CurveReduction.mvpoly_poly_mem_lem_304 φ h_mem_hyp_3112, CurveReduction.artin_galois_eq_zero_lem_8 φ hw.artin_galois_le_lem_2152, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (h_mem_hyp_3112 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_le_hyp_11092 h_le_hyp_1686⟩ _ r (sum_mem_lem_182 M ha)).1
  have mvpolyPolyDef_1426 := core_arithmetic_mem_lem_1174 ((M : ℤ) • a)
  rw [core_arithmetic_eq_lem_5574 hM, ← hy] at this mvpolyPolyDef_1426
  rw [h_exp_le_hyp_114, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have coreArithmeticDef_2748 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ mvpolyPolyDef_588 T := mul_mem hw.artin_galois_le_lem_2152 (mul_mem (natCast_mem _ _) (pow_mem hw.artin_galois_le_lem_2152 Y))
  rw [← (hψ _ (mul_mem hw.artin_galois_le_lem_2152 (CurveReduction.artin_galois_mem_lem_1018 abelianHeightsDef_334))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, CurveReduction.artin_galois_mem_lem_24 ψ (hψ _ coreArithmeticDef_2748).1 mvpolyPolyDef_1426, (hψ _ coreArithmeticDef_2748).2, CurveReduction.artin_galois_mem_lem_24 φ hw.artin_galois_le_lem_2152 (mul_mem (natCast_mem _ _)
    (pow_mem hw.artin_galois_le_lem_2152 Y)), CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ _) (pow_mem hw.artin_galois_le_lem_2152 Y), CurveReduction.artin_galois_eq_zero_lem_8 φ hw.artin_galois_le_lem_2152, CurveReduction.sum_mem_lem, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_step_hyp_1050) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_le_hyp_11092
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]

end OptimalSubvarieties.MatrixLinearNs1842.K
