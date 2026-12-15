import Proofs.MatrixLinear.MatrixLinearNs600SubmoduleEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
open Matrix Finset PureShimura.L MatrixLinearNs1282 CoreArithmeticNs3380
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {h y z : IsPolynomialRingsEqPred490 n K} {g : GL (Fin n) K} {i j : ℤ}
theorem mvpoly_poly_ideal_le_lem_22 (o : i ≤ j) : lo L h i ≤ lo L h j := iSup₂_le fun _ p _ => submodule_le_lem_150 (p.trans o)
theorem matrix_linear_mem_lem_2660 (p : y ∈ lo L h i) (q : z ∈ lo L h j) : ad L K y *ᵥ z ∈ lo L h (i + j) :=
  matrix_linear_prop_lem_12 (ad L K · *ᵥ z ∈ _) (by simp [sum_eq_zero_lem_176]) (fun x y p q => by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem p q) (fun _ a y p =>
    matrix_linear_prop_lem_12 (ad L K y *ᵥ · ∈ _) (by simp) (fun x z p q => mulVec_add (ad L K y) x z ▸ add_mem p q)
      (fun _ b _ q => submodule_le_lem_150 (add_le_add a b) (matrix_linear_ne_zero_lem_444 p q)) q) p
theorem combinatorics_graph_eq_lem_158 [CharZero K] (e : WittSubspaceNs304 L y g) (p : y ∈ lo L h j) (o : j ≤ 0) (q : z ∈ lo L h i) : g.1 *ᵥ z - z ∈ lo L h (j + i) := by
  have k : ∀ w ∈ lo L h (j + i), ad L K y *ᵥ w ∈ lo L h (j + i) := fun w m => mvpoly_poly_ideal_le_lem_22 (by omega) (matrix_linear_mem_lem_2660 p m)
  simpa [sub_add] using add_mem (matrix_linear_mem_of_submodule_lem_64 e _ k (k _ (matrix_linear_mem_lem_2660 p q))) (matrix_linear_mem_lem_2660 p q)
end
theorem matrix_linear_eq_of_prime_lem_32 {n l : ℕ} [Fact l.Prime] (g : PolynomialRingsNs2040 n l) : ∃ i : ℕ, AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ i) g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖fun i j => (g.1 i j, g⁻¹.1 i j)‖ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  have k := fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (g.1 i j, g⁻¹.1 i j)) i)).trans hi.le
  exact ⟨i, fun i j => (norm_fst_le _).trans (k i j), fun i j => (norm_snd_le _).trans (k i j)⟩

set_option maxHeartbeats 800000 in
theorem artin_galois_eq_lem_4852 (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) (convexMeasureDef_422 : IsFinrankEqPred26) (card_le_of_mvpoly_poly_lem_20 : IsArtinGaloisEqPred1374) : MatrixLinearStruct122 := by
  intro c
  obtain ⟨LinearRecurrenceNs142, polynomial_rings_exists_lem_676⟩ := prime_mem_lem_22 core_arithmetic_exists_lem_338 c
  obtain ⟨_, sum_mem_of_prime_lem_40⟩ := sum_mem_of_prime_lem_40 convexMeasureDef_422 c
  obtain ⟨MatrixLinearNs774, convexMeasureDef_422⟩ := convexMeasureDef_422 c
  refine ⟨0, fun C _ => ⟨LinearRecurrenceNs142 + 3 + 2 * MatrixLinearNs774, fun n L l _ a β B δ w t d hB u ⟨sl, _, hu, hs⟩ => ?_⟩⟩
  obtain ⟨val_lt_lem_128, polynomial_rings_exists_lem_676⟩ := polynomial_rings_exists_lem_676 d.ok.1
  obtain ⟨π, p1, p2⟩ := sum_mem_of_prime_lem_40 d
  obtain ⟨-, -, MatrixLinearNs1124, PolynomialRingsNs1080, m, hm⟩ := d.ty.1.two hB
  have convexMeasureDef_126 : ∀ {i y}, y ∈ wt L d.x i → t⁻¹.1 *ᵥ y = _ := fun m => (congrArg (·⁻¹.1 *ᵥ _) (d.tt.2.1 hB)).trans (prime_eq_lem_196 d m)
  have matrix_linear_mem_lem_432 := matrix_linear_mem_lem_1698 d d.tt.1.1 d.tt.1.2
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ artinGaloisDef 1
  have artin_galois_le_lem_2990 : ∀ y y', d.e *ᵥ y = y → d.e *ᵥ y' = y' → d.e *ᵥ ad L _ y *ᵥ y' = ad L _ y *ᵥ y' := fun y y' p p' => by
    rw [mulVec_mulVec, ← (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 y p).1, ← mulVec_mulVec, p']
  have matrix_linear_le_lem_562 : ∀ y ∈ lo L d.h (-1), d.e *ᵥ y = y → y ∈ wt L d.h (-m) ∧ (m = 0 → y = 0) := fun y p q => q ▸
    matrix_linear_prop_lem_12 (fun y => d.e *ᵥ y ∈ wt L d.h (-m) ∧ (m = 0 → d.e *ᵥ y = 0)) (by simp) (fun x y p q => mulVec_add d.e x y ▸
      ⟨add_mem p.1 q.1, fun o => by rw [p.2 o, q.2 o, add_zero]⟩) (fun j o y p => by
        by_cases z : d.e *ᵥ y = 0
        · exact ⟨z ▸ zero_mem _, fun _ => z⟩
        have k := matrix_linear_mem_of_matrix_lem_32 (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 _ d.ty.1.mem.1).1.symm p
        obtain rfl := (hm _ j (by rw [mulVec_mulVec, d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1]) k z).resolve_left (by omega)
        rw [abs_of_neg (by omega), neg_neg]
        exact ⟨k, by omega⟩) p
  have matrixLinearDef_184 : ∀ y ∈ lo L d.h (-1), ∀ y' ∈ lo L d.h (-1), d.e *ᵥ y = y → d.e *ᵥ y' = y' → ad L _ y *ᵥ y' = 0 := fun y p y' p' q q' =>
    by_contra fun z => z (by
      rw [(matrix_linear_le_lem_562 y' p' q').2 ((hm _ _ (artin_galois_le_lem_2990 y y' q q') (matrix_linear_ne_zero_lem_444 (matrix_linear_le_lem_562 y p q).1 (matrix_linear_le_lem_562 y' p' q').1) z).elim (by omega) fun o => by
        rcases abs_cases (-m + -m) with k | k <;> omega), mulVec_zero])
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ : ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 y ∧ WittSubspaceNs304 L y u := hu ▸
    List.prod_induction (fun u => ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 y ∧ WittSubspaceNs304 L y u)
      (fun _ _ ⟨y, a1, a2, a3, polynomial_rings_le_lem_1128⟩ ⟨y', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ => ⟨_, add_mem a1 mvpoly_poly_eq_lem_1986, by rw [mulVec_add, a2, polynomial_rings_eq_lem_4406], a3.add polynomial_rings_eq_lem_3516,
        artin_galois_eq_lem_10166 polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690 (matrixLinearDef_184 y a1 y' mvpoly_poly_eq_lem_1986 a2 polynomial_rings_eq_lem_4406)⟩) ⟨0, zero_mem _, mulVec_zero _, fun _ => by simp, core_arithmetic_eq_lem_23546⟩ fun g q => by
      obtain ⟨_, ⟨⟨y, rfl⟩, core_arithmetic_le_lem_1694⟩, y2, h_val_hyp_172⟩ := hs g q
      exact ⟨_, neg_neg d.h ▸ core_arithmetic_le_lem_1694, (mulVec_mulVec y d.e d.e).trans (congrArg (· *ᵥ y) d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1),
        matrix_linear_eq_lem_10578 y2 (inv_le_one_of_one_le₀ (artinGaloisDef _)), h_val_hyp_172⟩
  have st : ∀ s, s ∈ MulAction.stabilizer (PolynomialRingsNs2040 n l) (↑(u * t) : PolynomialRingsNs2040 n l ⧸ d.K') ↔ (u * t)⁻¹ * (s * (u * t)) ∈ d.K' := fun s =>
    eq_comm.trans QuotientGroup.eq
  intro S
  have IsMvpolyPolyCardExistsPred10 : ∀ s ∈ S, AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ (2 * MatrixLinearNs774 * β)) (t⁻¹ * s * t) := by
    choose ρ _ r2 matrix_linear_le_lem_238 using fun k => convexMeasureDef_422 _ L _ _ _ d.ok.1 d.h d.ty.1.sum_prop_of_coeff_lem.1 (d.IsMvpolyPolyCardExistsPred10.1 _ (by simp)) {k}
    have û := val_lt_lem_128 y u t d.tt.1.1 IsWittSubspaceLtPred50
    have ŷ := matrix_linear_mem_of_matrix_lem_40 (matrix_linear_le_lem_374 (inv_mem d.tt.1.1) (inv_mem matrix_linear_mem_lem_432.1)) core_arithmetic_le_lem_1694
    obtain ⟨X, hX⟩ := matrix_linear_eq_of_matrix_lem_4 û.1
    have h_eq_hyp_2544 := (hX (0 - 1)).1
    rw [← (hX 0).2, complex_analytic_eq_lem_660 (hX 0).1 (g' := 1) (by rw [zero_smul]; exact core_arithmetic_eq_lem_23546), complex_analytic_eq_lem_660 (hX 1).1 (g' := t⁻¹ * u * t) (by rwa [one_smul]), mul_one] at h_eq_hyp_2544
    have : ∀ s ∈ S, MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ (2 * MatrixLinearNs774 * β)) (t⁻¹ * s * t).1 := fun s k i j => by
      have f := matrix_linear_le_lem_374 (mul_mem (mul_mem (inv_mem d.tt.1.1) k.1.1) d.tt.1.1)
        (mul_mem (mul_mem (inv_mem matrix_linear_mem_lem_432.1) (matrix_linear_mem_lem_1698 d k.1.1 k.1.2).1) matrix_linear_mem_lem_432.1)
      rw [show (t⁻¹ * s * t).1 = ∑ i ∈ Icc (-c : ℤ) c, ρ i * ((u * t)⁻¹ * (s * (u * t))).1 * ρ i from matrix_linear_exists_lem_22 d.ty.1.sum_prop_of_coeff_lem.1 fun i o v p => by
        have q := matrix_linear_mem_of_matrix_lem_40 f (combinatorics_graph_eq_lem_158 û ŷ (by omega) (submodule_le_lem_150 le_rfl p))
        have q' := add_mem (combinatorics_graph_eq_lem_158 h_eq_hyp_2544 (Submodule.smul_mem _ _ ŷ) (by omega) (add_mem (mvpoly_poly_ideal_le_lem_22 (by omega) q)
          (submodule_le_lem_150 le_rfl (matrix_linear_mem_of_matrix_lem_32 f p)))) q
        rw [mulVec_sub, sub_add_cancel, sub_add_sub_cancel] at q'
        have := matrix_linear_prop_lem_12 (ρ i *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
          (fun j o y p => (matrix_linear_le_lem_238 i j y p).2 (by rintro rfl; omega)) q'
        rw [mulVec_sub, (matrix_linear_le_lem_238 i i _ (matrix_linear_mem_of_matrix_lem_32 f p)).1 rfl, sub_eq_zero] at this
        rw [sum_mulVec, sum_eq_single i (fun k _ o => by rw [← mulVec_mulVec, (matrix_linear_le_lem_238 k i v p).2 o.symm, mulVec_zero])
          fun k => (k (mem_Icc.2 o)).elim, ← mulVec_mulVec, (matrix_linear_le_lem_238 i i v p).1 rfl, ← this, ← mulVec_mulVec, mulVec_mulVec v,
          mulVec_mulVec v, ← Units.val_mul, ← Units.val_mul]
        congr 3
        group, Matrix.sum_apply]
      exact sum_le_lem_10 _ (by positivity) fun q _ => (((r2 q).mul ((st s).1 k.2).1.2.1.1 (by positivity) one_pos.le).mul (r2 q)
        (by positivity) (by positivity) i j).trans_eq (by ring)
    exact fun s k => ⟨this s k, by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem k)⟩
  refine ⟨?_, fun s k => CoreArithmeticNs3164.artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 s k) (prime_le_lem_54 (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨s, j₀, e1, e2⟩ := matrix_linear_exists_lem_928 (polynomialRingsDef_1212 l) (y := d.F) fun z => d.ty.1.mem.2.2.2.2.2 (by
    have := matrix_linear_iff_lem_1094.1 (d.ty.1.two hB).2.1
    rw [← PolynomialRingsNs1080, z, mulVec_zero, sum_eq_zero_lem_176, zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have h_eq_hyp_2100 : d.e *ᵥ s • d.F = s • d.F := by rw [mulVec_smul, d.ty.1.mem.2.2.1]
  have h_mvpoly_poly_hyp_96 := (wt L d.h 0).smul_mem s d.ty.1.sum_prop_of_coeff_lem.2.2.2.2
  replace MatrixLinearNs1124 := (wt L d.x (-2)).smul_mem s MatrixLinearNs1124
  generalize s • d.F = F at e1 e2 h_eq_hyp_2100 h_mvpoly_poly_hyp_96 MatrixLinearNs1124
  obtain ⟨X, hX⟩ := matrix_linear_eq_of_matrix_lem_4 (matrix_linear_mem_lem_2638 d.ty.1.sum_prop_of_coeff_lem.2.1 MatrixLinearNs1124 (by omega))
  have MatrixLinearNs2076 : ad L _ F *ᵥ y ∈ wt L d.x (-1) := by
    rw [← one_mulVec y, ← p1, sum_mulVec, mulVec_sum]
    refine sum_mem fun k _ => ?_
    by_cases z : ad L _ F *ᵥ π k *ᵥ y = 0
    · exact z ▸ zero_mem _
    obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := (p2 k).2 y
    have m0 : -m ≠ 0 := fun o => z (by rw [(matrix_linear_le_lem_562 y core_arithmetic_le_lem_1694 y2).2 (by omega), mulVec_zero, mulVec_zero])
    have q := abs_le.1 (d.ty.1.IsConvexMeasureLtPred44 _ _ _ (r2 y2) (matrix_linear_le_lem_238 _ (matrix_linear_le_lem_562 y core_arithmetic_le_lem_1694 y2).1) r1 (fun o => z (by rw [o, mulVec_zero])) m0).1
    have q' := abs_le.1 (d.ty.1.IsConvexMeasureLtPred44 _ _ _ (artin_galois_le_lem_2990 _ _ h_eq_hyp_2100 (r2 y2)) (matrix_linear_ne_zero_lem_444 h_mvpoly_poly_hyp_96 (matrix_linear_le_lem_238 _ (matrix_linear_le_lem_562 y core_arithmetic_le_lem_1694 y2).1)) (matrix_linear_ne_zero_lem_444 MatrixLinearNs1124 r1) z (by omega)).1
    exact (show -2 + k = -1 by omega) ▸ matrix_linear_ne_zero_lem_444 MatrixLinearNs1124 r1
  obtain ⟨Y, hY⟩ := matrix_linear_eq_of_matrix_lem_4 (matrix_linear_mem_lem_2638 d.ty.1.sum_prop_of_coeff_lem.2.1 MatrixLinearNs2076 (by omega))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (l : ℚ_[l]) ^ ((LinearRecurrenceNs142 * β + β : ℕ) - a : ℤ) := ⟨_, rfl⟩
  have convexMeasureDef_642 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have IsTensorLiouvilleLePred : ∀ (j : ℕ) (k : ℤ) z g, k ≤ -1 → z ∈ wt L d.x k → d.e *ᵥ z = z → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 z → WittSubspaceNs304 L ((j * σ) • z) g →
      t⁻¹ * g * t ∈ d.K' := fun j k z g o p q r e => by
    have := linear_recurrence_eq_lem_320 d le_rfl (polynomial_rings_exists_lem_676 _ _ β (val_lt_lem_128 _ g t d.tt.1.1 e) (by
      rw [mulVec_smul, convexMeasureDef_126 p, smul_smul, hσ, mul_assoc, ← zpow_add₀ convexMeasureDef_642, ← mul_one (_⁻¹ : ℝ)]
      refine matrix_linear_le_lem_958 ?_ r
      rw [map_mul, matrixLinearDef_216, ← zpow_natCast, ← _root_.zpow_neg]
      exact (mul_le_of_le_one_left (by positivity) (abs_le_lem_2350 _ j)).trans (zpow_le_zpow_right₀ l1 (by nlinarith))))
    exact ⟨this, abs_exists_lem_154 (norm_nonneg _) this (mul_mem (mul_mem (inv_mem matrix_linear_mem_lem_432.2) (artin_galois_iff_of_mvpoly_poly_lem_62 d e (by rw [mulVec_smul, q])).2.2.1) matrix_linear_mem_lem_432.2)⟩
  have PureShimura : ∀ j : ℕ, X (j * σ) ∈ S := fun j => by
    have e := (hX (j * σ)).1
    have k := val_lt_lem_128 y u _ (inv_mem (polynomial_rings_mem_lem_104 e)) IsWittSubspaceLtPred50
    rw [inv_inv, matrix_linear_eq_zero_lem_568 e (by
      rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_mulVec, mulVec_smul, submodule_eq_zero_of_abs_lem d.ty.1.sum_prop_of_coeff_lem.2.1 (matrix_linear_ne_zero_lem_444 MatrixLinearNs1124 MatrixLinearNs2076) (by norm_num), smul_zero, smul_zero]),
      matrix_linear_eq_zero_lem_1314, smul_mulVec] at k
    have := complex_analytic_eq_lem_660 k (artin_galois_eq_lem_10166 IsWittSubspaceLtPred50 (hY (j * σ)).1 (by
      rw [mulVec_smul, matrixLinearDef_184 y core_arithmetic_le_lem_1694 _ (zero_add (-1 : ℤ) ▸ matrix_linear_mem_lem_2660 (submodule_le_lem_150 le_rfl h_mvpoly_poly_hyp_96) core_arithmetic_le_lem_1694) y2 (artin_galois_le_lem_2990 _ _ h_eq_hyp_2100 y2), smul_zero]))
    refine ⟨⟨polynomial_rings_mem_lem_104 e, ((artin_galois_iff_of_mvpoly_poly_lem_62 d e (by rw [mulVec_smul, h_eq_hyp_2100])).2.2.2 (Submodule.smul_mem _ _ h_mvpoly_poly_hyp_96)).2⟩, (st _).2 ?_⟩
    rw [← mul_assoc (X _), mul_inv_eq_iff_eq_mul.1 this]
    simpa [mul_assoc] using mul_mem (IsTensorLiouvilleLePred j _ _ _ le_rfl MatrixLinearNs2076 (artin_galois_le_lem_2990 _ _ h_eq_hyp_2100 y2) (one_mul (1 : ℝ) ▸ (matrix_le_lem_82 _ L one_pos.le e2).suppCoeffDef h_val_hyp_172
      one_pos.le one_pos.le) (hY _).1) (IsTensorLiouvilleLePred j _ _ _ (by omega) MatrixLinearNs1124 h_eq_hyp_2100 e2 e)
  obtain ⟨i, hi⟩ := matrix_linear_eq_of_prime_lem_32 t
  obtain ⟨T, -, hT⟩ := card_le_of_mvpoly_poly_lem_20 _ L l (i + 2 * MatrixLinearNs774 * β + i) β
  have : Finite (S ⧸ (PolynomialRingsNs1298 L l).subgroupOf S) := (Subgroup.index_ne_zero_iff_finite).1 (IsArtinGaloisLtPred2 S.subtype (PolynomialRingsNs1298 L l) T fun s => (hT s s.2.1.1 (by
    have := norm_le_lem_362 (norm_le_lem_362 hi (IsMvpolyPolyCardExistsPred10 s s.2) (by positivity) (by positivity)) ⟨hi.2, hi.1⟩ (by positivity) (by positivity)
    rwa [← pow_add, ← pow_add, show t * (t⁻¹ * s * t) * t⁻¹ = s by group] at this)).imp fun _ k => ⟨k.1, linear_recurrence_eq_lem_320 d le_rfl k.2⟩).1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun j : Fin (l ^ (a - (LinearRecurrenceNs142 + 3 + 2 * MatrixLinearNs774) * β)) =>
    ((⟨_, PureShimura j⟩ : S) : S ⧸ (PolynomialRingsNs1298 L l).subgroupOf S)) fun j' j e => Fin.ext (matrix_linear_eq_of_prime_norm_lem j.2 j'.2 (p := (LinearRecurrenceNs142 + 3) * β)
      (Nat.mul_le_mul_right _ (by omega)) ?_).symm))
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)
  have k : (X ((j' : ℕ) * σ))⁻¹ * X ((j : ℕ) * σ) ∈ PolynomialRingsNs1298 L l :=
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (PolynomialRingsNs1298 L l).subgroupOf S) (a := ⟨_, PureShimura j'⟩) (b := ⟨_, PureShimura j⟩)).1 e)
  have coreArithmeticDef_2134 := d.IsMvpolyPolyCardExistsPred10.1 d.x (by simp)
  have SchemesCurvesNs450 : ∀ r : ℚ_[l], ad L _ (r • F) *ᵥ d.x = (r * (2 : ℕ)) • F := fun r => by
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1094.1 MatrixLinearNs1124, ← neg_smul, smul_smul]; norm_num
  rw [(hX _).2] at k
  have := (matrix_linear_exists_lem_1228 coreArithmeticDef_2134).add (one_mul ((l : ℝ) ^ β) ▸ ((core_arithmetic_iff_lem_560 (norm_nonneg _)).1 k).2.1.1.suppCoeffDef coreArithmeticDef_2134 one_pos.le (by positivity)) j₀
  rw [matrix_linear_eq_zero_lem_568 (hX _).1 (by rw [SchemesCurvesNs450, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, matrix_linear_eq_zero_lem_986, smul_zero, smul_zero]), neg_add_cancel_left, SchemesCurvesNs450,
    Pi.smul_apply, e1, smul_eq_mul, mul_one, ← sub_mul, map_mul, map_mul, hσ, matrixLinearDef_216, neg_sub, zpow_sub₀ (one_pos.trans_le l1).ne',
    zpow_natCast, zpow_natCast] at this
  have p : ∀ k, (0 : ℝ) < l ^ k := fun k => one_pos.trans_le (artinGaloisDef k)
  have := (mul_le_mul_of_nonneg_left (convexMeasureDef_106 d (k := 2) (by omega) 2 ⟨1, rfl⟩) (mul_nonneg ((polynomialRingsDef_1212 l).ν.nonneg _)
    (div_pos (p _) (p _)).le)).trans this
  rw [mul_inv_le_iff₀ (p _), ← mul_div_assoc, div_le_iff₀ (p _), ← pow_add, ← pow_add] at this
  exact this.trans (prime_le_lem_54 (by linarith))

end PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
