module
public import Proofs.AbelianHeights.IPolynomialRingsNs988

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.I
open H A
noncomputable section

theorem IsDisjointAbsPrimeEventuallyPred {p : ℕ} (hp : 37 ≤ p) {q : ℝ} (witt_subspace_eq_lem_336 : 1 ≤ q) (qp : q ^ 2 ≤ p) (E : Finset ℕ) :
    q ^ 2 ≤ 2 * ∑ l ∈ ((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) \ E, log l + (2 * E.card + 10 * q) * log p := by
  have x1 : 1 ≤ q ^ 2 := one_le_pow₀ witt_subspace_eq_lem_336
  have h_le_hyp_14094 : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have t := Chebyshev.theta_ge' x1
  have l1 : 1 ≤ log p := by rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have a : log (q ^ 2) ≤ log p := log_le_log (by positivity) qp
  have b : log (q ^ 2 + 2) ≤ 2 * log p := by
    rw [show 2 * log p = log (p ^ 2) by simp]; exact log_le_log (by positivity) (by nlinarith)
  rw [sqrt_sq (by positivity), Chebyshev.theta, ← sum_inter_add_sum_sdiff _ E] at t
  have c := sum_le_card_nsmul (((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) ∩ E) (fun l => log l) (log p) fun l hl => by
    have := mem_Ioc.1 (mem_filter.1 (mem_inter.1 hl).1).1
    exact log_le_log (Nat.cast_pos.2 this.1) (((Nat.le_floor_iff (by positivity)).1 this.2).trans qp)
  have d := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (card_le_card
    (inter_subset_right (s₁ := (Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) (s₂ := E)))) (zero_le_one.trans l1)
  rw [nsmul_eq_mul] at c
  nlinarith [log_two_gt_d9, mul_le_mul_of_nonneg_left a (zero_le_one.trans witt_subspace_eq_lem_336), mul_le_mul witt_subspace_eq_lem_336 l1 zero_le_one (by positivity),
    mul_le_mul_of_nonneg_right witt_subspace_eq_lem_336 (zero_le_one.trans l1)]

theorem polynomial_rings_eq_lem_1062 (hW : TensorLiouvilleNs200) (hE : Ext) (hC : ArtinGaloisNs4) (hI : IsDetExistsPred22) (Φ : MatrixLinearNs1182) (hR : IsArtinGaloisEqPred166) (hG : MatrixLinearAlgebraNs2) : TensorLiouvilleTellNs := by
  intro p _ K _ _ ι τ φ j hp hj S ce
  obtain ⟨T, _, Q, U, convexMeasureDef_830, hU, polynomial_rings_iff_lem_290, hm⟩ := coreArithmeticDef_80 hE hC hI hp hj S ce
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := det_eq_zero_lem_22 φ
  have qp : core_arithmetic_ne_zero_lem_632 φ ^ 2 ≤ p := by rw [matrix_linear_ne_zero_lem_334]; exact pow_le_pow_right₀ witt_subspace_eq_lem_336 (by split_ifs <;> simp)
  have p0 := (Fact.out : p.Prime).pos
  choose cl σ hσ using hU
  have int : ∀ (κ : K →+* ℂ) x, IsIntegral ℚ (κ x) := fun κ x => (Algebra.IsIntegral.isIntegral x).map κ.toRatAlgHom
  have mvpolyPolyAbsDef_78 : IsIntegral ℚ (discrMatrixDef τ) := hj ▸ int ι j
  let bs := finBasis ℚ K
  obtain ⟨L, _, _, hL⟩ := field (Z := (⋃ κ : K →+* ℂ, Set.range (κ ∘ bs)) ∪ {zmodDef_408 p} ∪ PolynomialRingsNs988 p τ ∪ (⋃ t, PolynomialRingsNs988 p (Q t).τ) ∪
      ⋃ l ∈ {l ≤ p | l.Prime}, ⋃ B, PolynomialRingsNs988 p (mvpolyPolyAbsDef_84 l B τ))
    (((((Set.finite_iUnion fun _ => Set.finite_range _).union (Set.finite_singleton _)).union (abs_eq_lem_1448 _)).union
      (Set.finite_iUnion fun _ => abs_eq_lem_1448 _)).union (((Set.finite_le_nat p).subset fun _ h => h.1).biUnion
        fun _ _ => Set.finite_iUnion fun _ => abs_eq_lem_1448 _)) (by
    simp only [Set.mem_union, Set.mem_iUnion]
    rintro z ((((⟨κ, i, rfl⟩ | rfl) | h) | ⟨t, h⟩) | ⟨l, hl, B, h⟩)
    · exact int _ _
    · exact artin_galois_mem_lem_454 fun O _ => combinatorics_graph_mem_lem_222 (N := p) (Subring.subset_closure rfl)
    · exact abs_mem_lem_310 mvpolyPolyAbsDef_78 z h
    · exact abs_mem_lem_310 (hσ t ▸ hj ▸ int ((σ t).toRingHom.comp ι) j) z h
    · exact abs_mem_lem_310 (artin_galois_mem_lem_454 fun O o => abelian_heights_mem_of_prime_lem_6 Φ hl.2 (o _ mvpolyPolyAbsDef_78) B) z h)
  have : NumberField L := {}
  let h_eq_hyp_6866 := algebraMap L ℂ
  have hL := hL.trans (show (L : Set ℂ) ⊆ h_eq_hyp_6866.fieldRange from fun z hz => ⟨⟨z, hz⟩, rfl⟩)
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.singleton_subset_iff] at hL
  obtain ⟨⟨⟨⟨h_step_hyp_38882, abelianHeightsDef_526⟩, r1⟩, r2⟩, matrix_linear_le_lem_238⟩ := hL
  have em : ∀ κ : K →+* ℂ, ∃ f : K →+* L, ∀ x, h_eq_hyp_6866 (f x) = κ x := fun κ => ⟨κ.codRestrict L fun x => by
    rw [← bs.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨y, e⟩ := h_step_hyp_38882 κ ⟨i, rfl⟩
    rw [map_rat_smul]
    exact L.smul_mem ((show (y : ℂ) = κ (bs i) from e) ▸ y.2), fun _ => rfl⟩
  clear_value h_eq_hyp_6866
  obtain ⟨f, hf⟩ := em ι
  choose g hg using fun t => em ((σ t).toRingHom.comp ι)
  have hj' : ∀ t, h_eq_hyp_6866 (g t j) = discrMatrixDef (Q t).τ := fun t => by rw [hg, ← hσ, ← hj]; rfl
  have hh : ∀ (f : K →+* L) x, ht (f x) = ht x := fun f x => let _ := f.toAlgebra; witt_subspace_eq_lem_1716 x
  obtain ⟨e1, IsIntegralExistsPred, pl, -⟩ := hW L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ primeSpectrumIdealPrimeSpectrumDef_10 w := fun w => Int.cast_nonneg (by linarith [(e1 w).1])
  let _ := f.toAlgebra
  obtain ⟨artin_galois_mem_lem_526, mvpoly_poly_tot_deg_exists_lem_18⟩ := hR L K
  obtain ⟨E, IsSumEqPred54, h_exp_le_hyp_114⟩ : ∃ E : Finset ℕ, E.card ≤ 5 * finrank ℚ K ∧ ∀ l ∉ E, l.Prime → ¬l ∣ 6 * p ∧
      ∀ t X, CoreArithmeticNs3616 X τ (Q t).τ → X.det ≠ l := by
    have : ∀ t, ∃ n : ℕ, ∀ (l : ℕ) X, l.Prime → CoreArithmeticNs3616 X τ (Q t).τ → X.det = l → l = n := fun t => by
      by_cases h : ∃ (l : ℕ) (X : MatrixLinearNs2774), l.Prime ∧ CoreArithmeticNs3616 X τ (Q t).τ ∧ X.det = l
      · obtain ⟨n, Y, a, b, c⟩ := h
        refine ⟨n, fun l X x y z => (Nat.prime_dvd_prime_iff_eq x a).1 (Int.natCast_dvd_natCast.1 ?_)⟩
        exact z ▸ c ▸ D.matrix_det_deriv_dvd_lem S.cm (D.det_eq_lem_88 (z ▸ (Nat.prime_iff_prime_int.1 x).squarefree)) y b
      · exact ⟨0, fun l X x y z => absurd ⟨l, X, x, y, z⟩ h⟩
    choose n hn using this
    refine ⟨{2, 3, p} ∪ univ.image n, (card_union_le _ _).trans ((add_le_add card_le_three
      (card_image_le.trans convexMeasureDef_830)).trans (by have := finrank_pos (R := ℚ) (M := K); omega)), fun l h hl => ?_⟩
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, not_or, not_exists] at h
    refine ⟨?_, fun t X a b => h.2 t (hn t l X hl a b).symm⟩
    rw [show 6 = 2 * 3 from rfl, hl.dvd_mul, hl.dvd_mul, Nat.prime_dvd_prime_iff_eq hl Fact.out,
      Nat.prime_dvd_prime_iff_eq hl Fact.out, Nat.prime_dvd_prime_iff_eq hl Fact.out]
    tauto
  have pr := IsDisjointAbsPrimeEventuallyPred hp witt_subspace_eq_lem_336 qp E
  set Ps := ((Ioc 0 ⌊core_arithmetic_ne_zero_lem_632 φ ^ 2⌋₊).filter Nat.Prime) \ E with hPs
  set y := p ^ (4 - if φ.det = 0 then 3 else 2) with hy
  have matrix_linear_mem_lem_2048 : ∀ l ∈ Ps, l.Prime ∧ l ∉ E ∧ l ≤ p ∧ l ^ 2 ≤ y := fun l h => by
    obtain ⟨a, b⟩ := mem_sdiff.1 h
    have c := (Nat.le_floor_iff (by positivity)).1 (mem_Ioc.1 (mem_filter.1 a).1).2
    exact ⟨(mem_filter.1 a).2, b, Nat.cast_le.1 (c.trans qp), by
      exact_mod_cast (le_sqrt (by positivity) (by positivity)).1 (core_arithmetic_exists_lem_182 ▸ c)⟩
  have IsCombinatoricsGraphLePred42 : {w : HeightOneSpectrum (𝓞 L) | F.matrixMatrixDef_14 w ∈ Ps}.Finite := (Ps.finite_toSet.biUnion fun l _ =>
    prime_spectrum_abs_ne_zero_lem_4 (l : L)).subset fun w h => Set.mem_biUnion h (show primeSpectrumIdealPrimeSpectrumDef_10 w ≠ 0 by linarith [(e1 w).1])
  have key : ∀ w : HeightOneSpectrum (𝓞 L), ∃ (s : T → Finset MatrixLinearNs718) (k : MatrixLinearNs718 → ℕ),
      (∀ t, ConvexMeasureSitesNs2 p h_eq_hyp_6866 (f j) (g t j) (Q t) w (s t) k ∧ (F.matrixMatrixDef_14 w ∉ Ps → s t = ∅)) ∧ (F.matrixMatrixDef_14 w ∈ Ps ∧
      (∀ ρ, IsCoreArithmeticLePred428 w ρ → ρ (f j) = f j) ∧ w.valuation L (f j) = 1 ∧ w.valuation L (f j - 1728) = 1 →
      (primeSpectrumIdealPrimeSpectrumDef_10 w : ℝ) ≤ ∑ t, ∑ R ∈ s t, (lo y (U t) τ R.τ * k R : ℝ)) := fun w => by
    refine (em' _).elim (fun h => ⟨fun _ => ∅, 0, fun t => by simp [ConvexMeasureSitesNs2], fun z => absurd z h⟩) fun ⟨a, b, c, d⟩ => ?_
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := matrix_linear_mem_lem_2048 _ a
    obtain ⟨t, s, k, ok, le⟩ := norm_iff_lem hW hE hC Φ hp h_eq_hyp_6866 S.cm ((hf j).trans hj) hj' polynomial_rings_iff_lem_290 w val_fld_1812 (h_exp_le_hyp_114 _ log_sum_prod_exists_lem m1).1 abelianHeightsDef_526 r1 r2
      (matrix_linear_le_lem_238 _ ⟨abelian_heights_eq_lem_2914, m1⟩) (h_exp_le_hyp_114 _ log_sum_prod_exists_lem m1).2 b c d
    refine ⟨Function.update (fun _ => ∅) t s, k, fun t' => ⟨?_, fun z => absurd a z⟩, fun _ => le.trans
      (le_of_eq_of_le ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ t)))⟩
    · rcases eq_or_ne t' t with rfl | n
      · rwa [Function.update_self]
      · simp [n, ConvexMeasureSitesNs2]
    · rw [Function.update_self]
  choose s k ok le using key
  have G := fun t => hG p _ y (U t) hp (Nat.one_le_pow _ _ p0) le_rfl (cl t) L h_eq_hyp_6866 τ (Q t) _ _ ((hf j).trans hj) (hj' t) S.cm
    (D.core_arithmetic_eq_lem_13136 hC S.cm (hσ t)) (fun w => s w t) k fun w => (ok w t).1
  have mvpolyPolyAbsDef_50 : ∀ t, (fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ)).support.Finite := fun t =>
    IsCombinatoricsGraphLePred42.subset fun w h => by_contra fun z => h (by simp [(ok w t).2 z])
  let b : Fin 5 → HeightOneSpectrum (𝓞 L) → ℝ := ![∑ t, fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ),
    fun w => if ∃ σ, IsCoreArithmeticLePred428 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x then primeSpectrumIdealPrimeSpectrumDef_10 w else 0,
    fun w => if valPrimeSpectrumDef_6 w (f j) < 0 ∧ valPrimeSpectrumDef_6 w (6 * p : L) = 0 then primeSpectrumIdealPrimeSpectrumDef_10 w else 0,
    fun w => max 0 (valPrimeSpectrumDef_6 w (f j) : ℝ), fun w => max 0 (valPrimeSpectrumDef_6 w (f (j - 1728)) : ℝ)]
  have fb : ∀ i ∈ univ, (b i).support.Finite := fun i _ => by
    fin_cases i
    · exact IsCombinatoricsGraphLePred42.subset fun w h => by_contra fun z => h (by simp [b, fun t => (ok w t).2 z])
    · exact artin_galois_mem_lem_526.subset fun w h => by_contra fun z => h (ite_eq_right fun ⟨σ, a, x, c⟩ => z ⟨σ, a, fun e => c (by simp [e])⟩)
    · exact (prime_spectrum_abs_ne_zero_lem_4 (f j)).subset fun w h z => h (ite_eq_right fun c => c.1.ne z)
    · exact (prime_spectrum_abs_ne_zero_lem_4 (f j)).subset fun w h z => h (by simp [b, z])
    · exact (prime_spectrum_abs_ne_zero_lem_4 (f (j - 1728))).subset fun w h z => h (by simp [b, z, -map_sub])
  have matrix_linear_eq_lem_4104 : ∀ w i, 0 ≤ b i w := fun w i => by
    have := e0 w
    fin_cases i <;> simp only [b, Fin.reduceFinMk, Matrix.cons_val, Finset.sum_apply] <;> positivity
  have main := F.card_sum_le_lem_102 (a := ∑ l ∈ Ps, fun w => if valPrimeSpectrumDef_6 w (l : L) = 0 then 0 else (primeSpectrumIdealPrimeSpectrumDef_10 w : ℝ)) (b := ∑ i, b i)
    (fun w => by have := e0 w; rw [Finset.sum_apply]; positivity) (fun w => ?_)
    ((Set.finite_iUnion fun i => fb i (mem_univ i)).subset fun w h => by
      obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply w univ b).symm.trans_ne h)
      exact Set.mem_iUnion.2 ⟨i, h⟩)
  · rw [sum_mem_of_prime_spectrum_supp_lem _ _ fb, sum_mem_of_prime_spectrum_supp_lem Ps _ fun l _ => (prime_spectrum_abs_ne_zero_lem_4 (l : L)).subset fun w h z => h (ite_eq_left z),
      sum_congr rfl fun l h => IsIntegralExistsPred l (matrix_linear_mem_lem_2048 l h).1, Fin.sum_univ_five] at main
    simp only [b, Matrix.cons_val, sum_mem_of_prime_spectrum_supp_lem _ _ fun t _ => mvpolyPolyAbsDef_50 t] at main
    have a1 := (log_height_finrank_le_lem_58 (f j)).trans_eq (hh f j)
    have a2 := ((log_height_finrank_le_lem_58 (f (j - 1728))).trans_eq (hh f _)).trans (log_le_lem_1584 j)
    have a3 := pl K f p j
    have polynomial_rings_le_lem_1128 := sum_le_sum fun t (_ : t ∈ univ) => G t
    simp only [hh, pl, ← sum_mul, ← mul_sum] at polynomial_rings_le_lem_1128
    have n1 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
    have polynomial_rings_not_lem_24 : 0 ≤ matrix_linear_eq_of_mvpoly_poly_lem_274 p j := div_nonneg (finsum_nonneg fun w => mul_nonneg (by
      have : (0 : ℝ) ≤ primeSpectrumIdealPrimeSpectrumDef_10 w := Int.cast_nonneg (by linarith [((hW K).1 w).1])
      beta_reduce; positivity) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
    have convexMeasureDef_106 : 0 ≤ discrFinrankLogDef_6 K := div_nonneg (by rw [log_abs]; exact log_intCast_nonneg _) (Nat.cast_nonneg _)
    have l1 : 1 ≤ log p := by
      have : (37 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.2 hp
      exact (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_d9.le.trans (le_trans (by norm_num) this))
    have core_arithmetic_le_lem_1308 : log p ≤ log p ^ 3 := le_self_pow₀ l1 (by simp)
    have d1 : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
    have d2 : core_arithmetic_ne_zero_lem_632 φ ≤ core_arithmetic_ne_zero_lem_632 φ * √(finrank ℚ K) := le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 d1)
    have d3 : (E.card : ℝ) ≤ 5 * finrank ℚ K := by exact_mod_cast IsSumEqPred54
    have core_arithmetic_le_lem_2090 := log_le_sub_one_of_pos (show (0 : ℝ) < 3456 by norm_num)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_274] at a3
    rw [mul_assoc]
    have c1 := mul_le_mul hm (show ht j + ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j + matrix_linear_eq_of_mvpoly_poly_lem_274 p j ≤ 2 * (ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j) by
      linarith) (by linarith) (by linarith)
    have c2 := mul_le_mul (show 2 * E.card + 10 * core_arithmetic_ne_zero_lem_632 φ ≤ 10 * (finrank ℚ K + core_arithmetic_ne_zero_lem_632 φ * √(finrank ℚ K)) by linarith)
      (show log p ≤ ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j by linarith) (by linarith) (by linarith)
    have matrix_linear_eq_lem_12938 := le_mul_of_one_le_left (show 0 ≤ ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j by linarith)
      (show 1 ≤ finrank ℚ K + core_arithmetic_ne_zero_lem_632 φ * √(finrank ℚ K) by linarith)
    rw [mul_assoc] at polynomial_rings_le_lem_1128 c2
    rw [mul_mul_mul_comm] at c1
    generalize (finrank ℚ K + core_arithmetic_ne_zero_lem_632 φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j) = Z at *
    linarith
  rw [Finset.sum_apply, Finset.sum_apply]
  have z : ∀ l ∈ Ps, l ≠ F.matrixMatrixDef_14 w → (if valPrimeSpectrumDef_6 w (l : L) = 0 then 0 else (primeSpectrumIdealPrimeSpectrumDef_10 w : ℝ)) = 0 := fun l h n => ite_eq_left (by
    simp [valPrimeSpectrumDef_6, val_eq_lem_368 w fun d => n ((Nat.prime_dvd_prime_iff_eq (F.ideal_prime_eq_lem_48 w) (matrix_linear_mem_lem_2048 l h).1).1 d).symm])
  by_cases a : F.matrixMatrixDef_14 w ∈ Ps
  swap
  · exact (sum_eq_zero fun l h => z l h fun e => a (e ▸ h)).trans_le (sum_nonneg fun i _ => matrix_linear_eq_lem_4104 w i)
  rw [sum_eq_single_of_mem _ a z]
  suffices h : ∃ i, primeSpectrumIdealPrimeSpectrumDef_10 w ≤ b i w from h.elim fun i h => le_trans (by split_ifs; exacts [e0 w, le_rfl])
    (h.trans (single_le_sum (fun i _ => matrix_linear_eq_lem_4104 w i) (mem_univ i)))
  by_cases c : ∃ σ, IsCoreArithmeticLePred428 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
  · exact ⟨1, (ite_eq_left c).ge⟩
  push Not at c
  have u : ∀ x : K, x ≠ 0 → w.valuation L (f x) < 1 → (primeSpectrumIdealPrimeSpectrumDef_10 w : ℝ) ≤ max 0 (valPrimeSpectrumDef_6 w (f x) : ℝ) := fun x n h => by
    have := core_arithmetic_eq_lem_11162 w (fun σ a => c σ a x) h
    rw [artin_galois_eq_zero_lem_4 ((map_ne_zero _).2 n), artin_galois_eq_zero_lem_4 (Nat.cast_ne_zero.2 (F.ideal_prime_eq_lem_48 w).ne_zero), WithZero.exp_le_exp,
      neg_le_neg_iff] at this
    exact le_max_of_le_right (Int.cast_le.2 this)
  have ideal_zmod_eventually_lem : j ≠ 0 := fun e => (artin_galois_ne_zero_lem_398 S.cm).1 (by rw [← hj, e, map_zero])
  have mvpolyPolyDef_950 : j - 1728 ≠ 0 := fun e => (artin_galois_ne_zero_lem_398 S.cm).2 (by rw [← hj, sub_eq_zero.1 e, map_ofNat])
  rcases lt_trichotomy (w.valuation L (f j)) 1 with h | h | h
  · exact ⟨3, u j ideal_zmod_eventually_lem h⟩
  · have e : f (j - 1728) = f j - 1728 := by rw [map_sub, map_ofNat]
    rcases (Valuation.map_sub_le _ h.le (show w.valuation L 1728 ≤ 1 from w.valuation_le_one 1728)).lt_or_eq with h' | h'
    · exact ⟨4, u _ mvpolyPolyDef_950 (e ▸ h')⟩
    · exact ⟨0, (le w ⟨a, fun σ a => c σ a j, h, h'⟩).trans_eq (by simp only [b, Matrix.cons_val, Finset.sum_apply])⟩
  · refine ⟨2, (ite_eq_left ⟨?_, by simpa [valPrimeSpectrumDef_6] using congrArg WithZero.log (val_eq_lem_368 w (h_exp_le_hyp_114 _ (matrix_linear_mem_lem_2048 _ a).2.1 (matrix_linear_mem_lem_2048 _ a).1).1)⟩).ge⟩
    rwa [artin_galois_eq_zero_lem_4 ((map_ne_zero _).2 ideal_zmod_eventually_lem), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos] at h

end
end AbelianHeightsNs304.I
