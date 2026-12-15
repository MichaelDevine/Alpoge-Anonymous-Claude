import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticEq
import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct
import Proofs.WittSubspace.CoreArithmeticInjNsArtinGaloisEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 CoreArithmeticNs1746)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma prod_exists_lem_4 {ι ι' : Type} [Finite ι] [Finite ι'] (f : Matrix ι ι' ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : Matrix ι ι' ℤ, ∀ i j, (z i j : ℚ) = d * f i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι' => f p.1 p.2
  choose z hz using hb
  exact ⟨b, nonZeroDivisors.coe_ne_zero b, fun i j => z (i, j), fun i j => by simpa using hz (i, j)⟩
lemma artin_galois_mem_lem_650 {G l : ℕ} (l1 : 1 < l) (U : Submodule ℚ (AbelianHeightsNs14 G ℚ)) (A : AbelianHeightsNs14 G ℤ)
    (h : ∀ n, ∃ B, combinatoricsGraphDef_32 B ∈ U ∧ TensorLiouvilleNs68 (l ^ n) A B) : combinatoricsGraphDef_32 A ∈ U := by
  by_contra c
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨d, d0, z, hz⟩ := prod_exists_lem_4 fun i j => φ (single i j 1)
  have k : ∀ C : AbelianHeightsNs14 G ℤ, ((∑ i, ∑ j, C i j * z i j : ℤ) : ℚ) = d * φ (combinatoricsGraphDef_32 C) := fun C => by
    rw [matrix_eq_sum_single (combinatoricsGraphDef_32 C)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (combinatoricsGraphDef_32 C i j) = (C i j : ℚ) • single i j (1 : ℚ) by simp [combinatoricsGraphDef_32], map_smul, smul_eq_mul]; ring
  have polynomial_rings_eq_lem_3802 := k A
  generalize ∑ i, ∑ j, A i j * z i j = t at polynomial_rings_eq_lem_3802
  obtain ⟨B, hB, e⟩ := h t.natAbs
  obtain ⟨C, rfl⟩ := matrix_eq_lem_1104.1 e
  have b : φ (combinatoricsGraphDef_32 B) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem hB)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Int.cast_ne_zero.2 d0) h1 (polynomial_rings_eq_lem_3802.symm.trans Int.cast_zero)
  rw [matrix_linear_eq_lem_6060, matrix_eq_lem_1510, map_add, b, zero_add, map_smul, smul_eq_mul, mul_left_comm, ← k, ← Int.cast_mul,
    Int.cast_inj] at polynomial_rings_eq_lem_3802
  have := Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.natCast_dvd.1 ⟨_, polynomial_rings_eq_lem_3802⟩ : l ^ t.natAbs ∣ t.natAbs)
  exact (Nat.lt_pow_self l1).not_ge this

def IsCoreArithmeticLePred110 (g : ℕ) (S : MatrixLinearNs1734 r ℤ) : AbelianHeightsNs14 (g + r) ℤ := reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (fromBlocks 0 0 0 (fromBlocks 0 S 0 0))
lemma sum_eq_lem_202 (S : MatrixLinearNs1734 r ℤ) (x : ArtinGaloisFramesNs (g + r)) : IsCoreArithmeticLePred110 g S *ᵥ x = ∑ i, (S *ᵥ wt x) i • low ℤ g i := by
  have e : ∀ p, (IsCoreArithmeticLePred110 g S *ᵥ x) (matrix_linear_eq_lem_9940 g r p) = ∑ q, fromBlocks 0 0 0 (fromBlocks 0 S 0 0) p q * x (matrix_linear_eq_lem_9940 g r q) := fun p => by
    change ∑ q, IsCoreArithmeticLePred110 g S (matrix_linear_eq_lem_9940 g r p) q * x q = _
    rw [← (matrix_linear_eq_lem_9940 g r).sum_comp]; simp [IsCoreArithmeticLePred110]
  refine matrix_linear_eq_lem_4300 ?_ ?_ ?_
  · simp only [map_sum, map_smul, artin_galois_eq_lem_3868, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inl i)).trans (by simp [Fintype.sum_sum_type])
  · simp only [map_sum, map_smul, core_arithmetic_eq_lem_1786]
    rw [← pi_eq_sum_univ']
    ext i; exact (e (.inr (.inl i))).trans (by simp [Fintype.sum_sum_type, mulVec, dotProduct, wt])
  · simp only [map_sum, map_smul, core_arithmetic_eq_zero_lem_834, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inr (.inr i))).trans (by simp [Fintype.sum_sum_type])
lemma matrix_linear_eq_lem_12266 (S : MatrixLinearNs1734 r ℤ) (x y : ArtinGaloisFramesNs (g + r)) : coreArithmeticDef_62 (IsCoreArithmeticLePred110 g S *ᵥ x) y = -(wt y ⬝ᵥ S *ᵥ wt x) := by
  rw [artin_galois_eq_lem_1022, sum_eq_lem_202]
  simp only [map_sum, map_smul, artin_galois_eq_lem_3868, core_arithmetic_eq_zero_lem_834, core_arithmetic_eq_lem_1786, smul_zero, Finset.sum_const_zero]
  rw [← pi_eq_sum_univ', matrix_linear_eq_zero_lem_992, zero_dotProduct, zero_add, zero_sub, dotProduct_comm]
lemma matrix_linear_eq_lem_3904 {S : MatrixLinearNs1734 r ℤ} {κ : MatrixLinearNs1734 r ℚ} {d : ℤ} (h : ∀ i j, (S i j : ℚ) = d * κ i j) :
    combinatoricsGraphDef_32 (IsCoreArithmeticLePred110 g S) = (d : ℚ) • linearRecurrenceDef 0 0 0 κ := by
  ext p q
  obtain ⟨p | p | p, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective p <;> obtain ⟨q | q | q, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective q <;>
    simp [combinatoricsGraphDef_32, IsCoreArithmeticLePred110, linearRecurrenceDef, core_arithmetic_eq_lem_17920, h]
lemma mvpolyPolySumDef_28 {G : ℕ} (N : AbelianHeightsNs14 G ℤ) (x y : ArtinGaloisFramesNs G) :
    coreArithmeticDef_62 (N *ᵥ x) y + coreArithmeticDef_62 x (N *ᵥ y) = x ⬝ᵥ (Nᵀ * J (Fin G) ℤ + J (Fin G) ℤ * N) *ᵥ y := by
  rw [coreArithmeticDef_62, coreArithmeticDef_62, ← vecMul_transpose N x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, dotProduct_add]
lemma matrix_linear_exists_lem_220 (p : artinGaloisDef_1040 (g + r)) : wt (Pi.single p 1) = 0 ∨ ∃ j, p = matrix_linear_eq_lem_9940 g r (.inr (.inr j)) ∧
    wt (Pi.single p 1) = Pi.single j 1 := by
  obtain ⟨p | p | p, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective p
  · exact .inl (by ext j; simp [wt])
  · exact .inl (by ext j; simp [wt])
  · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
lemma matrixDef_20 {L : ℤ} (c2 : IsCoprime L 2) {N : AbelianHeightsNs14 (g + r) ℤ} (h1 : ∀ x y, L ∣ coreArithmeticDef_62 (N *ᵥ x) y - coreArithmeticDef_62 (N *ᵥ y) x)
    (h2 : ∀ x o, wt x = coeffDef_70 o → L ∣ coreArithmeticDef_62 (N *ᵥ x) x) (i p : artinGaloisDef_1040 (g + r)) : L ∣ N i p := by
  have one : ∀ p : artinGaloisDef_1040 (g + r), ∃ o, wt (Pi.single p 1 : ArtinGaloisFramesNs (g + r)) = coeffDef_70 o := fun p => by
    rcases matrix_linear_exists_lem_220 p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := core_arithmetic_exists_lem_848 j; exact ⟨o, h.trans e.symm⟩
  have k : ∀ q, L ∣ coreArithmeticDef_62 (N *ᵥ Pi.single p 1) (Pi.single q 1) := fun q => by
    obtain ⟨o, ho⟩ := one p
    obtain ⟨o', ho'⟩ := one q
    by_cases c : p = q
    · subst c; exact h2 _ o ho
    obtain ⟨h_step_hyp_44458, h⟩ : ∃ o, wt (Pi.single p 1 + Pi.single q 1 : ArtinGaloisFramesNs (g + r)) = coeffDef_70 o := by
      rw [map_add]
      rcases matrix_linear_exists_lem_220 p with a | ⟨j, a, a'⟩
      · exact ⟨o', by rw [a, zero_add, ho']⟩
      rcases matrix_linear_exists_lem_220 q with b | ⟨j', b, b'⟩
      · exact ⟨o, by rw [b, add_zero, ho]⟩
      obtain ⟨o, e⟩ := core_arithmetic_exists_lem_406 (i := j) (i' := j') (by rintro rfl; exact c (a.trans b.symm))
      exact ⟨o, by rw [a', b', e]⟩
    have := dvd_add (dvd_sub (dvd_sub (h2 _ _ h) (h2 _ _ ho)) (h2 _ _ ho')) (h1 (Pi.single p 1) (Pi.single q 1))
    rw [mulVec_add, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_2212] at this
    exact c2.dvd_of_dvd_mul_left (by convert this using 1; ring)
  have := abs_dvd_lem_10 (l := L) (d := N *ᵥ Pi.single p 1) (fun n => by
    rw [coreArithmeticDef_62]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    have := (k q).neg_right
    rwa [← matrix_linear_eq_zero_lem_1124, coreArithmeticDef_62, single_one_dotProduct] at this) i
  simpa using this
lemma log_height_finrank_ne_zero_of_mvpoly_poly_lem {T : ArtinGaloisNs1088 (g + r)} (h : (matrixLinearDef_1116 T).det ≠ 0) (j : Fin r) : matrixLinearDef_1292 T *ᵥ low ℂ g j ≠ 0 := by
  have e : matrixLinearDef_1116 T *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = low ℂ g j := by ext a; simp [matrixLinearDef_1116]
  have e' : (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : AbelianHeightsNs14 (g + r) ℂ) *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 =
      -Complex.I • Pi.single (.inr (Fin.natAdd g j)) 1 := by
    ext (a | a) <;> simp [one_apply, Pi.single_apply]
    split_ifs <;> simp
  intro c
  rw [← e, mulVec_mulVec, matrixLinearDef_1292, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), ← mulVec_mulVec, e', mulVec_smul, e] at c
  simpa [low] using congrFun c (.inl (Fin.natAdd g j))

theorem ackermannBound (sys : IsArtinGaloisLtPred8) (sumDef_562 : IsPrimeCoprimeValExistsPred) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) : IsValNeZeroPred12 := by
  intro g M lw r T k _ y O π c κ a matrix_linear_nonempty_lem_12 h_eq_hyp_8952 mvpolyPolySuppDef_90 h_val_lt_hyp_20 h_eq_hyp_8246 sym IsMatrixLinearLePred76 core_arithmetic_eq_lem_15176
  obtain ⟨d, d0, S, hS⟩ := prod_exists_lem_4 κ
  have logSumDef_26 : (d : ℚ) ≠ 0 := by exact_mod_cast d0
  rw [← inv_smul_smul₀ logSumDef_26 (linearRecurrenceDef 0 0 0 κ), ← matrix_linear_eq_lem_3904 hS]
  refine (OptimalSubvarieties.submoduleDef_14 T).smul_mem _ ?_
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · rw [matrix_linear_eq_lem_3904 (κ := κ) (d := 0) fun i => hr.elim i, Int.cast_zero, zero_smul]; exact zero_mem _
  have hT := matrix_linear_nonempty_lem_12.1
  have h_mvpoly_poly_hyp_148 : (π : ℂ) ≠ 0 := by exact_mod_cast h_eq_hyp_8246
  have h_val_eq_hyp_6 := (Valuation.ne_zero_iff O.valuation).2 h_mvpoly_poly_hyp_148
  have n0 : OptimalSubvarieties.co M T (none, c none) ≠ 0 := fun e => by
    have := (core_arithmetic_eq_lem_15176 ⟨(j₀, j₀), le_rfl⟩).2
    rw [e, div_zero, map_zero] at this
    exact zpow_ne_zero _ h_val_eq_hyp_6 this.symm
  have normDef_18 := zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 n0)
  obtain ⟨κ', h_ne_zero_hyp_520, hκ, v2, -, -⟩ := core_arithmetic_eq_of_matrix_lem_476 (L := 1) (O := O) lw.1 (by simpa using h_eq_hyp_8952)
  have h_step_hyp_25772 : ∀ o c', O.valuation (coreArithmeticDef_1706 (c none) T (o, c')) ≤ O.valuation (coreArithmeticDef_1706 (c none) T (o, c o)) := fun o c' => by
    simp only [coreArithmeticDef_1706, F.linear_recurrence_le_lem, map_div₀]; exact (div_le_div_iff_of_pos_right normDef_18).2 (IsMatrixLinearLePred76 o c')
  have one : O.valuation (coreArithmeticDef_1706 (c none) T (none, c none)) = 1 := by rw [coreArithmeticDef_1706, F.linear_recurrence_le_lem, div_self n0, map_one]
  have G := core_arithmetic_prop_lem_292 O.valuation sys hT n0 hκ h_ne_zero_hyp_520 (fun c' => (h_step_hyp_25772 none c').trans one.le) fun b => by
    obtain ⟨c', h1, h2⟩ := mvpolyPolySuppDef_90 b
    refine ⟨c', h1, le_antisymm ((h_step_hyp_25772 none c').trans one.le) ?_⟩
    rw [coreArithmeticDef_1706, F.linear_recurrence_le_lem, map_div₀, one_le_div₀ normDef_18]; exact h2 _
  have hv' : ∀ o : complexAnalyticDef_96 r, ∃ j : ℤ, O.valuation (coreArithmeticDef_1706 (c none) T (o, c o)) = O.valuation (π : ℂ) ^ j ∧
      coeffDef_70 o ⬝ᵥ S *ᵥ coeffDef_70 o = d * j := by
    rintro (_ | o)
    · exact ⟨0, by rw [one, zpow_zero], by rw [mul_zero]; exact zero_dotProduct _⟩
    · refine ⟨a o, (core_arithmetic_eq_lem_15176 o).2, Int.cast_injective (α := ℚ) ?_⟩
      rw [Int.cast_mul, ← (core_arithmetic_eq_lem_15176 o).1]
      simp only [injDef_100, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hS, abs_exists_lem_424, Finset.mul_sum, suppCoeffDef,
        Option.elim_some]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have coreArithmeticDef_2286 : Sᵀ = S := by
    ext i j
    exact Int.cast_injective (α := ℚ) (by rw [transpose_apply, hS, hS, sym.apply])
  obtain ⟨p, p0, vp⟩ := val_ne_zero_lem_76 O (artin_galois_exists_lem_354 k π.2) h_mvpoly_poly_hyp_148 h_val_lt_hyp_20
  obtain ⟨u, E⟩ := prime_spectrum_val_prop_lem (O.comap (algebraMap k ℂ)) p0 (by rw [val_iff_lem_312]; simpa using vp)
  obtain ⟨ϖ, hϖ⟩ := u.valuation_exists_uniformizer k
  have lt : ∀ x : k, O.valuation (x : ℂ) < 1 ↔ u.valuation k x < 1 := fun x =>
    (val_iff_lem_312 O (algebraMap k ℂ) x).symm.trans E.lt_one_iff_lt_one
  obtain ⟨a₁, a0, ha⟩ : ∃ a₁ : ℕ, 0 < a₁ ∧ u.valuation k π = u.valuation k (ϖ ^ a₁) := by
    have z := (Valuation.ne_zero_iff (u.valuation k)).2 h_eq_hyp_8246
    have := (lt π).1 h_val_lt_hyp_20
    rw [← WithZero.exp_log z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    refine ⟨(-WithZero.log (u.valuation k π)).toNat, by omega, ?_⟩
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg,
      WithZero.exp_log z]
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (a₁ + p + M + 2 * (g + r) + 1)
  have polynomial_rings_eq_lem_1228 : O.valuation (l : ℂ) = 1 := le_antisymm (abs_ne_zero_lem_220 _ l) (not_lt.1 fun c => by
    have := Nat.le_of_dvd (by omega) (witt_subspace_dvd_of_prime_lem_14 _ lp c vp); omega)
  have matrix_linear_prop_lem_2132 : ∀ A : AbelianHeightsNs14 (g + r) ℤ, combinatoricsGraphDef_32 A ∈ combinatorics_graph_mem_lem_360 ⊥ T → combinatoricsGraphDef_32 (IsCoreArithmeticLePred110 g S * A - A * IsCoreArithmeticLePred110 g S) ∈ combinatorics_graph_mem_lem_360 ⊥ T := fun A hA =>
    artin_galois_mem_lem_650 lp.one_lt (combinatorics_graph_mem_lem_360 ⊥ T).toSubmodule _ fun n => by
      obtain ⟨N, s, cs, ⟨matrixLinearDef_216, -⟩, norm_sum_eq_lem_28, hq⟩ := sumDef_562 g r M lw (c none) T k y ⊥ l n a₁ O π ϖ matrix_linear_nonempty_lem_12 n0
        (fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero) lp (by omega)
        (by rw [map_mul, h_eq_hyp_8952, polynomial_rings_eq_lem_1228, one_mul]) ϖ.2
        (fun e => WithZero.exp_ne_zero (hϖ.symm.trans (by rw [show ϖ = 0 from Subtype.ext e, map_zero])))
        ((lt ϖ).2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        (fun x hx h => (val_iff_lem_42 O (algebraMap k ℂ) ⟨x, hx⟩ ϖ).1 ((E _ _).2 (by
          simpa [hϖ] using witt_subspace_le_lem_558 ((lt ⟨x, hx⟩).1 h) 1)))
        (by simpa using (val_iff_lem_20 O (algebraMap k ℂ) _ _).1 (E.eq_iff.2 ha))
        (fun e => by have := Nat.le_of_dvd a0 e; omega)
      have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
      generalize l ^ n = L at cs matrixLinearDef_216 norm_sum_eq_lem_28 hq lo ⊢
      have h_eq_hyp_7516 := lo.pos.ne'
      obtain ⟨h_step_hyp_61332, h_step_hyp_23622⟩ := core_arithmetic_prop_lem_3806 sys h_eq_hyp_7516 hT n0
      obtain ⟨ψ, t⟩ := h_step_hyp_61332.polynomial_rings_eq_lem_48 O.valuation h_step_hyp_23622 (by omega) v2
      obtain ⟨C, hC⟩ := (matrix_eq_lem_1104 (N := L) (A := Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) (B := 0)).1
        fun i j => by rw [sub_zero]; exact matrixLinearDef_216 i j
      have z := matrixDef_20 (L := L) (N := d • N + s • IsCoreArithmeticLePred110 g S)
        (by obtain ⟨k, hk⟩ := lo; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩) (fun x y => by
          have := mvpolyPolySumDef_28 N x y
          rw [hC, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul, matrix_linear_eq_zero_lem_1124 (N *ᵥ y) x] at this
          have s2 : wt y ⬝ᵥ S *ᵥ wt x = wt x ⬝ᵥ S *ᵥ wt y := by
            rw [dotProduct_mulVec, ← mulVec_transpose, coreArithmeticDef_2286, dotProduct_comm]
          simp only [add_mulVec, smul_mulVec, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_12266]
          exact ⟨d * (x ⬝ᵥ C *ᵥ y), by linear_combination d * this - s * s2⟩) fun x o hx => by
          obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := hv' o
          obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • x)
          obtain ⟨b, t', matrix_linear_le_lem_368, e⟩ := hq x η (L ^ 2) j ⟨by positivity, by
            rw [hη, t.weighted_homog_sum_iff_lem (by omega) (core_arithmetic_eq_lem_728 _ sys hT n0 v2 G h_eq_hyp_7516 t) (b := (4 : ℤ) • primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o))
              (by rw [map_smul, map_smul, core_arithmetic_eq_lem_21690, hx]), core_arithmetic_eq_lem_17370 _ sys hT n0 hκ h_ne_zero_hyp_520 v2 G h_eq_hyp_7516 t o _ (h_step_hyp_25772 o), mvpolyPolyDef_950]⟩
          obtain ⟨w, hw⟩ := matrix_linear_le_lem_368.symm.dvd_of_dvd_mul_left (z := s * j - coreArithmeticDef_62 (N *ᵥ x) x) ⟨b, mul_left_cancel₀
            (pow_ne_zero 2 (by omega : (L : ℤ) ≠ 0)) (by push_cast at e; linear_combination e)⟩
          simp only [add_mulVec, smul_mulVec, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_12266, hx]
          exact ⟨-(d * w), by linear_combination (-d) * hw - s * core_arithmetic_eq_lem_9840⟩
      obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := (matrix_eq_lem_1104 (N := L) (A := d • N + s • IsCoreArithmeticLePred110 g S) (B := 0)).1 fun i j => by rw [sub_zero]; exact z i j
      obtain ⟨B, hB, e⟩ := norm_sum_eq_lem_28 A hA
      obtain ⟨Y, hY⟩ := matrix_eq_lem_1104.1 e
      obtain ⟨α, β, matrixLinearDef_184⟩ := cs
      refine ⟨(-(α * d)) • B, matrix_eq_lem_1510 _ B ▸ (combinatorics_graph_mem_lem_360 ⊥ T).smul_mem _ hB,
        matrix_eq_lem_1104.2 ⟨α • (Z * A - A * Z - d • Y) + β • (IsCoreArithmeticLePred110 g S * A - A * IsCoreArithmeticLePred110 g S), ?_⟩⟩
      have h1 := congrArg (· * A) IsConvexMeasureExistsPred82
      have h2 := congrArg (A * ·) IsConvexMeasureExistsPred82
      simp only [add_mul, mul_add, zero_add, smul_mul_assoc, mul_smul_comm] at h1 h2
      have h3 := congrArg (· • (IsCoreArithmeticLePred110 g S * A - A * IsCoreArithmeticLePred110 g S)) matrixLinearDef_184
      linear_combination (norm := module) α • h1 - α • h2 - (α * d) • hY - h3
  have adm := ((val_fld_5106 g r).2.2 T hT).1
  obtain ⟨A', hA', ne⟩ : ∃ A ∈ OptimalSubvarieties.submoduleDef_14 T, A *ᵥ low ℚ g j₀ ≠ 0 := by
    by_contra! c
    refine log_height_finrank_ne_zero_of_mvpoly_poly_lem (val_fld_1812 g r T hT).1 j₀ (Submodule.span_induction (p := fun X _ => X *ᵥ low ℂ g j₀ = 0) ?_ (zero_mulVec _)
      (fun X Y _ _ a b => by rw [add_mulVec, a, b, add_zero]) (fun t X _ a => by rw [smul_mulVec, a, smul_zero]) adm.2.2)
    rintro _ ⟨A, hA, rfl⟩
    ext i
    have := congrFun (c A hA) i
    simpa [low, OptimalSubvarieties.toC] using this
  obtain ⟨e, e0, A, hA⟩ := prod_exists_lem_4 A'
  have eA : combinatoricsGraphDef_32 A = (e : ℚ) • A' := by ext i j; exact hA i j
  have polynomial_rings_le_lem_1280 : combinatoricsGraphDef_32 A ∈ OptimalSubvarieties.submoduleDef_14 T := eA ▸ (OptimalSubvarieties.submoduleDef_14 T).smul_mem _ hA'
  obtain ⟨matrix_linear_eq_lem_1168, t, ht⟩ := adm.2.1 _ polynomial_rings_le_lem_1280
  have t0 : t ≠ 0 := fun c => ne (by
    have := ht j₀
    rw [c, zero_smul, eA, smul_mulVec, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast e0))
  obtain ⟨t, rfl⟩ : ∃ t' : ℤ, (t' : ℚ) = t :=
    ⟨A (.inl (Fin.natAdd g j₀)) (.inl (Fin.natAdd g j₀)), by simpa [low, combinatoricsGraphDef_32] using congrFun (ht j₀) (.inl (Fin.natAdd g j₀))⟩
  have a1 : ∀ j, A *ᵥ low ℤ g j = t • low ℤ g j := fun j => funext fun i => Int.cast_injective (α := ℚ) (by
    simpa [low, combinatoricsGraphDef_32, Pi.single_apply] using congrFun (ht j) i)
  have artin_galois_eq_lem_1714 : ∀ X : AbelianHeightsNs14 (g + r) ℤ, combinatoricsGraphDef_32 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have a2 : Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A = 0 :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change combinatoricsGraphDef_32 _ = combinatoricsGraphDef_32 _
      have combinatoricsGraphDef_306 : combinatoricsGraphDef_32 (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by
        ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply]
      rw [artin_galois_eq_lem_1714, artin_galois_eq_lem_1714, map_add, map_mul, map_mul, map_zero, ← artin_galois_eq_lem_1714 (J _ _), combinatoricsGraphDef_306]; exact matrix_linear_eq_lem_1168)
  have a3 : ∀ x, wt (A *ᵥ x) = (-t) • wt x := fun x => funext fun j => by
    have := mvpolyPolySumDef_28 A x (low ℤ g j)
    rw [a2, zero_mulVec, dotProduct_zero, a1, matrix_linear_eq_lem_10496] at this
    simp only [artin_galois_eq_lem_1022, artin_galois_eq_lem_3868, core_arithmetic_eq_zero_lem_834, core_arithmetic_eq_lem_1786, matrix_linear_eq_zero_lem_186, dotProduct_zero, dotProduct_single_one] at this
    rw [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have matrix_linear_le_of_matrix_lem_2 : IsCoreArithmeticLePred110 g S * A - A * IsCoreArithmeticLePred110 g S = (-(2 * t)) • IsCoreArithmeticLePred110 g S := ext_iff_mulVec.2 fun x => by
    have mvpoly_poly_eq_lem_1986 : A *ᵥ (IsCoreArithmeticLePred110 g S *ᵥ x) = t • IsCoreArithmeticLePred110 g S *ᵥ x := by
      simp only [sum_eq_lem_202, mulVec_sum, mulVec_smul, a1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have polynomial_rings_eq_lem_4406 : IsCoreArithmeticLePred110 g S *ᵥ (A *ᵥ x) = (-t) • IsCoreArithmeticLePred110 g S *ᵥ x := by
      simp only [sum_eq_lem_202, a3, mulVec_smul, Finset.smul_sum, Pi.smul_apply, smul_assoc]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, smul_mulVec]; module
  have back : ∀ 𝔥 : Lie (g + r), combinatoricsGraphDef_32 (IsCoreArithmeticLePred110 g S * A - A * IsCoreArithmeticLePred110 g S) ∈ 𝔥 → combinatoricsGraphDef_32 (IsCoreArithmeticLePred110 g S) ∈ 𝔥 := fun 𝔥 h => by
    have := 𝔥.smul_mem ((-(2 * t) : ℤ) : ℚ)⁻¹ h
    rwa [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1510, inv_smul_smul₀ (by push_cast; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero t0))] at this
  have mu : tensorLiouvilleDef_70 ⊥ T = OptimalSubvarieties.submoduleDef_14 T := sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp))
  have linear_recurrence_eq_lem_486 := ((LieSubalgebra.mem_inf _ _ _).1 (back _ (matrix_linear_prop_lem_2132 A ((LieSubalgebra.mem_inf _ _ _).2
    ⟨(tensorLiouvilleDef_70 ⊥ T).le_normalizer (mu.ge polynomial_rings_le_lem_1280), LieSubalgebra.subset_lieSpan (adm.2.1 _ polynomial_rings_le_lem_1280)⟩)))).1
  rw [mu] at linear_recurrence_eq_lem_486
  refine back _ ?_
  rw [artin_galois_eq_lem_1714, map_sub, map_mul, map_mul]
  exact (LieSubalgebra.mem_normalizer_iff _ _).1 linear_recurrence_eq_lem_486 _ polynomial_rings_le_lem_1280

end OptimalSubvarieties.CoreArithmeticInjNs
