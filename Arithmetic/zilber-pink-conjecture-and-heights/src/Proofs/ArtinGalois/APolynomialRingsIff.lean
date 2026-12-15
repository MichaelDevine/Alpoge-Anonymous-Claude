import Proofs.ArtinGalois.ACoreArithmeticLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix Finset Polynomial PureShimura.L Module NumberField H IntermediateField
open Real (log log_le_log log_pow log_mul log_le_self log_le_sub_one_of_pos log_natCast_nonneg log_intCast_nonneg log_abs log_prod
  log_nonneg)
section
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem polynomial_rings_iff_lem_60 {q r : ℕ} (h : q.Prime) (l : v q < 1) (nd : ¬ q ∣ r) (k : ℤ) (d : k ∣ r) : v k = 1 := by
  refine (show v k ≤ 1 from intCast_mem v.integer k).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (h.coprime_iff_not_dvd.2 nd)).of_isCoprime_of_dvd_right d
  have i : ∀ (a : ℤ) (u : F), v u < 1 → v (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' (show v a ≤ 1 from intCast_mem v.integer a)).trans_lt s)
  refine (v.map_add_lt (i a _ l) (i b _ w)).ne ?_
  rw [show (a : F) * q + b * k = 1 by exact_mod_cast e, map_one]
theorem IsMatrixLinearPropPred {n c N j : ℕ} {L : MatrixMatrixSumStruct n} {h : IsPolynomialRingsEqPred490 n F} {E} {π δ : CoreArithmeticNs1920 n ℚ} {R : ℤ} {ν : ℤ[X]} (H : CoreArithmeticNs1612 L c h E) (e : E 0 = core_arithmetic_eq_lem_20068 F π)
    (d : PolynomialRingsNs1684.CoreArithmeticNs3878 (N ^ j) δ) (t : aeval ((N : ℚ) • δ) ν = (R : ℚ) • π)
    (u : ∀ k : ℤ, k ∣ (N * R.natAbs * ((2 * c).factorial * (matrix_linear_mem_lem_2370 L ℤ).det.natAbs) : ℕ) → v k = 1) :
    (∀ a, h a ∈ v.integer) ∧ (∀ i, ArtinGaloisNs846 v.integer (E i)) ∧ ∀ k : ℤ, k ∣ ((2 * c).factorial : ℕ) → v k = 1 := by
  obtain ⟨-, -, A, -, hA, -⟩ := d
  have s : ∀ (k : ℚ) (Y : CoreArithmeticNs1920 n ℚ), v k = 1 → (ArtinGaloisNs846 v.integer (core_arithmetic_eq_lem_20068 F (k • Y)) ↔ ArtinGaloisNs846 v.integer (core_arithmetic_eq_lem_20068 F Y)) := fun k Y w =>
    forall₂_congr fun a b => by
      rw [map_smul, Matrix.smul_apply, Rat.smul_def, Valuation.mem_integer_iff, map_mul, w, one_mul, Valuation.mem_integer_iff]
  have WittSubspaceWeightNs10 := u N (Int.natCast_dvd_natCast.2 ((Dvd.intro _ rfl).mul_right _))
  rw [Int.cast_natCast] at WittSubspaceWeightNs10
  have i0 : ArtinGaloisNs846 v.integer (core_arithmetic_eq_lem_20068 F (PolynomialRingsNs1684.matrixMatrixDef_106 A)) := fun a b =>
    Set.mem_of_eq_of_mem (map_intCast (algebraMap ℚ F) (A a b)) (intCast_mem v.integer _)
  rw [hA, s _ δ (by rw [Rat.cast_natCast, Nat.cast_pow, map_pow, WittSubspaceWeightNs10, one_pow]), ← s N δ (by rwa [Rat.cast_natCast])] at i0
  have core_arithmetic_le_lem_4728 := i0.mvpoly_poly_supp_le_lem_98 ν
  rw [show aeval (core_arithmetic_eq_lem_20068 F ((N : ℚ) • δ)) ν = core_arithmetic_eq_lem_20068 F (aeval ((N : ℚ) • δ) ν) from aeval_algHom_apply (core_arithmetic_eq_lem_20068 F).toRingHom.toIntAlgHom _ ν, t,
    s R π (by rw [Rat.cast_intCast]; exact u R (Int.dvd_natCast.2 ((Dvd.intro_left _ rfl).mul_right _))), ← e] at core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_2850 := H.int v (u _ (Int.dvd_natCast.2 ((Dvd.intro_left _ rfl).mul_left _))) core_arithmetic_le_lem_4728
  have u' := fun (k : ℤ) (w : k ∣ ((2 * c).factorial : ℕ)) => u k (w.trans (Int.natCast_dvd_natCast.2 ((Dvd.intro _ rfl).mul_left _)))
  exact ⟨core_arithmetic_le_lem_2850, H.convex_measure_mem_lem_12 (fun k w => by rw [Valuation.mem_integer_iff, map_inv₀, u' k w, inv_one]) core_arithmetic_le_lem_2850, u'⟩
end
theorem abelian_heights_le_lem_14 (m e n W c : ℕ) : ∃ K : ℕ, ∀ a b d l t q : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ d + l → d ≤ m → t ≤ (n + 1 : ℕ) * a + n + W →
    l ≤ (m ^ e : ℕ) * t → q ≤ (d + l + (b + t) + 2) ^ c → q ≤ (a + b + 2) ^ K :=
  ⟨_, fun a b d l t q a0 matrix_linear_eq_lem_4104 t0 d0 hd ht hl hq =>
    have z : 2 ≤ a + b + 2 := by linarith
    have T := ((((Le.c z (n + 1)).mul (j := 1) ⟨z, a0, by linarith⟩).add (Le.c z n)).add (Le.c z W)).convexMeasureDef_16 t0 ht
    hq.trans ((((((Le.c z m).add ((Le.c z (m ^ e)).mul T)).add (Le.add (i := 1) ⟨z, matrix_linear_eq_lem_4104, by linarith⟩ T)).add (Le.c z 2)).convexMeasureDef_16
      (b := d + l + (b + t) + 2) (by linarith) (by rw [Nat.cast_two]; linarith)).pow c).2.2⟩
def ConvexMeasureNs1308 (D : PolynomialRingsNs280) (c : ℕ) (π : CoreArithmeticNs1920 D.n ℚ) (q : ℕ) : Prop := ∃ (_ : Fact q.Prime) (h : IsPolynomialRingsEqPred490 D.n ℚ_[q]) (E : ℤ → CoreArithmeticNs1920 D.n ℚ_[q]),
  CoreArithmeticNs1612 D.L c h E ∧ E 0 = core_arithmetic_eq_lem_20068 _ π ∧ ∀ i a b, ‖E i a b‖ ≤ 1
theorem artin_galois_eq_lem_1714 (wr : IsFinrankNatDegExistsPred4) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (artin_galois_exists_lem_598 : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (ch : E.PolynomialRingsMapsNs) (D : PolynomialRingsNs280) : ∃ c c' : ℕ,
    ∀ 𝔱 x δ (N j : ℕ), LinearRecurrenceNs158 D 𝔱 x → LinearRecurrenceNs20 D 𝔱 δ → (∀ z, δ *ᵥ z = z → z ∈ 𝔱) → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → PolynomialRingsNs1684.CoreArithmeticNs3878 (N ^ j) δ →
      ∃ π, MatrixLinearNs342 𝔱 π ∧ ∀ r : ℕ, 0 < r → ∃ q, ConvexMeasureNs1308 D c π q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (log N + log r + 2) ^ c' := by
  classical
  obtain ⟨c, hc⟩ := artin_galois_exists_lem_732 wr D
  obtain ⟨e, he⟩ := artin_galois_exists_lem_598
  obtain ⟨cH, ch⟩ := ch
  have CoreArithmeticNs2152 : 0 < (2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z =>
    det_ne_zero_lem_14 (R := ℚ) D.mem ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))
  refine ⟨c, (abelian_heights_le_lem_14 (Fintype.card (I c → I c)) e D.n ((2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) cH).imp
    fun K hK 𝔱 x δ N j mt i f MatrixLinearNs996 g deriv_norm_integral_le_lem_2 => ?_⟩
  obtain ⟨π, R, ν, pj, MatrixLinearNs1918, PolynomialRingsNs756, t⟩ := proj artinGaloisDef_260 mt i f MatrixLinearNs996 g
  obtain ⟨h, E, H, e0⟩ := hc 𝔱 x π mt pj
  refine ⟨π, pj, fun r abelianHeightsDef_526 => ?_⟩
  have Hσ := fun σ : ℂ ≃+* ℂ => (matrix_iff_lem_146 σ.toRingHom).2 H
  have h_step_hyp_6698 : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom.mapMatrix (E 0) = E 0 := fun σ => e0 ▸ Matrix.ext fun a b => map_ratCast σ _
  choose u h_step_hyp_29036 hu using fun σ => H.IsConvexMeasureLtPred44 (Hσ σ) (h_step_hyp_6698 σ)
  obtain ⟨k, _, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := f1 ⊥ _ h (univ.image fun w : I c → I c => Function.invFun (ad D.L ℂ) (∑ i, (w i : ℤ) • E i))
    fun σ _ => mem_image.2 ⟨fun i => ⟨u σ i, h_step_hyp_29036 σ i⟩, mem_univ _, (congrArg _ (by
      rw [← mul_one (ad _ _ _), ← H.sum, mul_sum, ← sum_coe_sort (I c)]
      exact sum_congr rfl fun i _ => ((hu σ i.1).trans (Int.cast_smul_eq_zsmul _ _ _)).symm)).trans
        (Function.leftInverse_invFun (matrix_inj_exists_lem D.mem) _)⟩
  have le : adjoin ℚ (Set.range h) ≤ k := adjoin_le_iff.2 (Set.range_subset_iff.2 linear_recurrence_eq_lem_500)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  have dg := (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
    (linear_recurrence_eq_lem_486.trans (Nat.mul_le_mul IntermediateField.finrank_bot.le card_image_le))
  have log_height_discr_finrank_exists_lem : ∀ a, h a ∈ adjoin ℚ (Set.range h) := fun a => subset_adjoin _ _ ⟨a, rfl⟩
  have fx : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom ∘ h = h → ∀ b ∈ adjoin ℚ (Set.range h), σ b = b := fun σ s b m =>
    adjoin_le_subfield ℚ _ (K := σ.toRingHom.eqLocusField (.id ℂ)) (Set.range_subset_iff.2 fun a => map_ratCast σ a)
      (Set.range_subset_iff.2 (congrFun s)) m
  generalize adjoin ℚ (Set.range h) = L at this dg log_height_discr_finrank_exists_lem fx
  haveI : NumberField L := {}
  have ArtinGaloisNs1956 := Int.natAbs_pos.2 MatrixLinearNs1918
  have tac_step_4 := fun (F Γ : Type) [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) h E
    (H : CoreArithmeticNs1612 D.L c h E) e => IsMatrixLinearPropPred v H e deriv_norm_integral_le_lem_2 t
  have lt : log (N * R.natAbs * ((2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) : ℕ) ≤ (D.n + 1 : ℕ) * log N + D.n +
      ((2 * c).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs : ℕ) := by
    have := log_le_log (Nat.cast_pos.2 ArtinGaloisNs1956) (Nat.cast_le.2 PolynomialRingsNs756)
    have sqrtNormIntegralDef := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos two_pos) (D.n.cast_nonneg (α := ℝ))
    generalize (2 * c).factorial * _ = W at CoreArithmeticNs2152
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_two, log_mul two_ne_zero (by positivity)] at this
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), Nat.cast_succ]
    linarith [log_le_self (W.cast_nonneg (α := ℝ))]
  have r1 := mul_pos (mul_pos MatrixLinearNs996 ArtinGaloisNs1956) CoreArithmeticNs2152
  generalize N * R.natAbs * _ = r₁ at tac_step_4 lt r1
  have un : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr L → q ∣ r₁ := fun q qp d => by_contra fun nd => by
    obtain ⟨O, σ, v, polynomial_rings_eq_lem_5384, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_ne_zero_lem_412 _ q qp d
    obtain ⟨g1, -, g2⟩ := tac_step_4 _ _ O.valuation h E H e0 (polynomial_rings_iff_lem_60 _ qp v nd)
    exact polynomial_rings_eq_lem_4406 (fx σ (matrix_inj_exists_lem D.mem (H.convex_measure_eq_lem_4656 _ (Hσ σ) (h_step_hyp_6698 σ) g2 fun a => polynomial_rings_eq_lem_5384 _
      (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, log_height_discr_finrank_exists_lem a⟩ : L))) ((O.valuation_le_one_iff _).1 (g1 a)))) b mvpoly_poly_eq_lem_1986)
  obtain ⟨q, Q, qp, nd, hQ, hn, -, l⟩ := ch L L 1 (r * r₁) (mul_pos abelianHeightsDef_526 r1)
  haveI := Fact.mk qp
  have n1 : ¬ q ∣ r₁ := fun z => nd (z.mul_left r)
  obtain ⟨ι⟩ := IsCoreArithmeticEqPred10 (fun d => n1 (un q qp d)) (Ideal.IsMaximal.under _ Q) hn
  have core_arithmetic_eq_lem_15772 := H.convex_measure_mem_lem_12 (S := L.toSubfield.toSubring) (fun k _ => L.inv_mem (intCast_mem L k)) log_height_discr_finrank_exists_lem
  have H' := (matrix_iff_lem_146 ι).2 ((matrix_iff_lem_146 (algebraMap L ℂ) (h := fun a => ⟨_, log_height_discr_finrank_exists_lem a⟩) (E := fun i => of fun a b => ⟨_, core_arithmetic_eq_lem_15772 i a b⟩)).1 H)
  have e1 : ι.mapMatrix (of fun a b => (⟨_, core_arithmetic_eq_lem_15772 0 a b⟩ : L)) = core_arithmetic_eq_lem_20068 ℚ_[q] π := Matrix.ext fun a b =>
    (congrArg ι (Subtype.ext ((congrFun₂ e0 a b).trans (map_ratCast (algebraMap L ℂ) _).symm))).trans (map_ratCast ι (π a b))
  have matrixLinearDef_900 : ∀ q : ℕ, 0 ≤ log q := log_natCast_nonneg
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at l
  refine ⟨q, ⟨_, _, _, H', e1, (tac_step_4 _ _ NormedField.valuation _ _ H' e1 (polynomial_rings_iff_lem_60 _ qp (Padic.norm_p_lt_one (p := q)) n1)).2.1⟩,
    fun z => nd (z.mul_right _), hK _ _ _ _ _ _ (matrixLinearDef_900 _) (matrixLinearDef_900 _) (matrixLinearDef_900 _) (add_nonneg (Nat.cast_nonneg _) (by
      rw [log_abs]; exact log_intCast_nonneg _)) (by exact_mod_cast dg.trans_eq (one_mul _)) lt ((he L).trans (mul_le_mul
        (by exact_mod_cast Nat.pow_le_pow_left (dg.trans_eq (one_mul _)) e) ?_ (sum_nonneg fun q _ => matrixLinearDef_900 q) (Nat.cast_nonneg _))) l⟩
  refine (sum_le_sum_of_subset_of_nonneg (fun q m => Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors m, un q
    (Nat.prime_of_mem_primeFactors m) (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m)), r1.ne'⟩) fun q _ _ => matrixLinearDef_900 q).trans ?_
  have p0 := fun q (m : q ∈ r₁.primeFactors) => Nat.pos_of_mem_primeFactors m
  rw [← log_prod fun q m => Nat.cast_ne_zero.2 (p0 q m).ne', ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos p0)) (Nat.cast_le.2 (Nat.le_of_dvd r1 r₁.prod_primeFactors_dvd))
theorem ideal_mem_of_mvpoly_poly_lem {Q : ℕ → Prop} {a Y : ℝ} {c A p : ℕ} (CoreArithmeticNs3418 : ∀ q, Q q → 0 < q) (p0 : 0 < p) (a0 : 0 ≤ a) (MatrixLinearNs1718 : 1 ≤ Y)
    (h : ∀ r : ℕ, 0 < r → ∃ q, Q q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (a + log r + 2) ^ c) (l : (a + (p + A * log Y) + 2) ^ c ≤ Y) :
    ∀ i ≤ A, ∃ s : Finset ℕ, s.card = i ∧ ∀ q ∈ s, Q q ∧ q ≠ p ∧ (q : ℝ) ≤ Y := fun i => by
  induction i with
  | zero => exact fun _ => ⟨∅, rfl, by simp⟩
  | succ i ih =>
    intro m
    obtain ⟨s, rfl, t⟩ := ih (by omega)
    have s0 := fun q (m : q ∈ s) => Nat.cast_pos (α := ℝ).2 (CoreArithmeticNs3418 q (t q m).1)
    obtain ⟨q, u, nd, w⟩ := h (p * ∏ q ∈ s, q) (mul_pos p0 (prod_pos fun q m => CoreArithmeticNs3418 q (t q m).1))
    refine ⟨insert q s, card_insert_of_notMem fun z => nd ((dvd_prod_of_mem _ z).mul_left p), forall_mem_insert _ _ _ |>.2
      ⟨⟨u, fun z => nd (z ▸ Dvd.intro _ rfl), w.trans ((pow_le_pow_left₀ (by linarith [log_natCast_nonneg (p * ∏ q ∈ s, q)]) ?_ c).trans l)⟩, t⟩⟩
    have := sum_le_card_nsmul s (fun q : ℕ => log q) _ fun q m => log_le_log (s0 q m) (t q m).2.2
    rw [Nat.cast_mul, Nat.cast_prod, log_mul (by positivity) (prod_pos s0).ne', log_prod fun q m => (s0 q m).ne']
    rw [nsmul_eq_mul] at this
    linarith [log_le_self (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show s.card ≤ A by omega))
      (log_nonneg MatrixLinearNs1718)]

end PureShimura.CoreArithmeticNs1734.A
