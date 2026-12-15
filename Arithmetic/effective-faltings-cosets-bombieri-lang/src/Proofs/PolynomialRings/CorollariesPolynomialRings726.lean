module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

namespace Corollaries

open MvPolynomial Finset

private noncomputable def polynomialRingsDef_726 (d e : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e + Finsupp.single 1 (d - e)

private lemma polynomial_rings_eq_lem_6116 (d e : ℕ) : polynomialRingsDef_726 d e 0 = e := by
  simp [polynomialRingsDef_726]

private lemma deg_lt_lem_20 (d e : ℕ) : polynomialRingsDef_726 d e 1 = d - e := by
  simp [polynomialRingsDef_726]

private lemma polynomial_rings_lt_of_deg_lem {d : ℕ} {m : Fin 2 →₀ ℕ} (hm : m.degree = d) :
    m 0 < d + 1 ∧ m = polynomialRingsDef_726 d (m 0) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm
  refine ⟨by omega, ?_⟩
  ext i
  fin_cases i
  · simp [polynomial_rings_eq_lem_6116]
  · simp only [Fin.mk_one, deg_lt_lem_20]
    omega

private lemma coeff_sum_mem_of_mvpoly_poly_lem_76 {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : Fin 2 → ℚ) :
    eval w f =
      ∑ e ∈ range (d + 1), f.coeff (polynomialRingsDef_726 d e) * (w 0 ^ e * w 1 ^ (d - e)) := by
  have hinj : Set.InjOn (polynomialRingsDef_726 d) (range (d + 1)) := by
    intro a _ b _ h
    simpa [polynomial_rings_eq_lem_6116] using DFunLike.congr_fun h 0
  have hsub : f.support ⊆ (range (d + 1)).image (polynomialRingsDef_726 d) := by
    intro m hm
    have IsPolyCoeffNatDegLePred6 : m.degree = d := by
      by_contra hd
      exact (mem_support_iff.mp hm) (hf.coeff_eq_zero hd)
    obtain ⟨h0, hm0⟩ := polynomial_rings_lt_of_deg_lem IsPolyCoeffNatDegLePred6
    exact mem_image.2 ⟨m 0, mem_range.2 h0, hm0.symm⟩
  rw [eval_eq', sum_subset hsub fun m _ hm => by simp [notMem_support_iff.mp hm], sum_image hinj]
  refine sum_congr rfl fun e _ => ?_
  simp [Fin.prod_univ_two, polynomial_rings_eq_lem_6116, deg_lt_lem_20]

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_76 {f : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hc : ∀ e < d + 1, f.coeff (polynomialRingsDef_726 d e) = 0) : f = 0 := by
  by_contra core_arithmetic_eq_zero_lem_46
  obtain ⟨m, hm⟩ := ne_zero_iff.mp core_arithmetic_eq_zero_lem_46
  have IsPolyCoeffNatDegLePred6 : m.degree = d := by
    by_contra hd
    exact hm (hf.coeff_eq_zero hd)
  obtain ⟨h0, hm0⟩ := polynomial_rings_lt_of_deg_lem IsPolyCoeffNatDegLePred6
  exact hm (by rw [hm0]; exact hc _ h0)

private lemma artin_galois_eq_zero_of_mvpoly_poly_lem_2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hf : f.IsHomogeneous d) (w : ι → Fin 2 → ℚ)
    (hcard : Fintype.card ι = d + 1) (hw : ∀ b, w b ≠ 0)
    (h_step_hyp_2004 : ∀ b b', b ≠ b' → w b 0 * w b' 1 ≠ w b' 0 * w b 1)
    (witt_subspace_eq_zero_lem_174 : ∀ b, eval (w b) f = 0) : f = 0 := by
  set c : ℕ → ℚ := fun e => f.coeff (polynomialRingsDef_726 d e) with hc
  set p : Polynomial ℚ := ∑ e ∈ range (d + 1), Polynomial.C (c e) * Polynomial.X ^ e with hp
  have hpc : ∀ m, p.coeff m = if m < d + 1 then c m else 0 := by
    intro m
    simp [hp, Polynomial.finsetSum_coeff]
  have hpe : ∀ b, w b 1 ≠ 0 → w b 1 ^ d * p.eval (w b 0 / w b 1) = 0 := by
    intro b hb
    rw [← witt_subspace_eq_zero_lem_174 b, coeff_sum_mem_of_mvpoly_poly_lem_76 hf, hp, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hle : e ≤ d := Nat.lt_succ_iff.mp (mem_range.mp he)
    have deriv_coeff_nat_deg_le_lem_6 : w b 1 ^ d = w b 1 ^ (d - e) * w b 1 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      deriv_coeff_nat_deg_le_lem_6, div_pow, hc]
    field_simp
  have hp0 : p = 0 := by
    set S := univ.filter fun b => w b 1 ≠ 0 with hS
    have hinj : Set.InjOn (fun b => w b 0 / w b 1) S := by
      intro b hb b' hb' h
      by_contra coeff_ne_zero_of_val_lem
      simp only [hS, mem_coe, mem_filter, mem_univ, true_and] at hb hb'
      exact h_step_hyp_2004 b b' coeff_ne_zero_of_val_lem ((div_eq_div_iff hb hb').mp h)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (S.image fun b => w b 0 / w b 1) ?_ ?_
    · rw [card_image_of_injOn hinj]
      by_cases core_arithmetic_eq_lem_7230 : ∀ b, w b 1 ≠ 0
      · have h_mvpoly_poly_hyp_42 : S = univ := filter_true_of_mem fun b _ => core_arithmetic_eq_lem_7230 b
        rw [h_mvpoly_poly_hyp_42, card_univ, hcard, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc, ite_eq_right_iff]
        omega
      · simp only [not_forall, not_not] at core_arithmetic_eq_lem_7230
        obtain ⟨b₀, hb₀⟩ := core_arithmetic_eq_lem_7230
        have hx : w b₀ 0 ≠ 0 := by
          intro h0
          apply hw b₀
          ext i
          fin_cases i <;> simp [h0, hb₀]
        have hcd : c d = 0 := by
          have h := witt_subspace_eq_zero_lem_174 b₀
          rw [coeff_sum_mem_of_mvpoly_poly_lem_76 hf, sum_eq_single d] at h
          · simpa [hb₀, hx, hc] using h
          · intro e he coeff_ne_zero_of_val_lem
            have : d - e ≠ 0 := by
              have := mem_range.mp he
              omega
            simp [hb₀, this]
          · intro h
            simp at h
        have hsub : univ.erase b₀ ⊆ S := by
          intro b hb
          simp only [hS, mem_filter, mem_univ, true_and]
          intro h1
          exact h_step_hyp_2004 b b₀ (ne_of_mem_erase hb) (by simp [h1, hb₀])
        have h_step_hyp_35856 : d ≤ S.card := by
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_univ _), card_univ, hcard] at this
          omega
        refine lt_of_lt_of_le (b := (d : WithBot ℕ)) ?_ (WithBot.coe_le_coe.mpr h_step_hyp_35856)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hpc]
        split_ifs with h
        · rw [show m = d by omega]
          exact hcd
        · rfl
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      have hb1 : w b 1 ≠ 0 := (mem_filter.mp hb).2
      exact (mul_eq_zero.mp (hpe b hb1)).resolve_left (pow_ne_zero _ hb1)
  refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_76 hf fun e he => ?_
  have h := congrArg (fun q => Polynomial.coeff q e) hp0
  simp only [hpc, he, ite_true, Polynomial.coeff_zero] at h
  exact h

private lemma matrix_linear_prop_of_mvpoly_poly_lem_348 {p : MvPolynomial (Fin 2) ℤ} {m n : ℕ} (h : p.IsHomogeneous m)
    (hmn : m = n) : p.IsHomogeneous n :=
  hmn ▸ h

private lemma mvpoly_poly_eq_lem_1246 (z : ℤ) : (z : MvPolynomial (Fin 2) ℤ).IsHomogeneous 0 := by
  convert isHomogeneous_C (Fin 2) z using 1
  simp

private lemma polynomial_rings_prop_lem_418 (A B : ℤ) (i : ℕ) (c : Fin 2) :
    (mvpolyPolyMvpolyDef_292 A B i c).IsHomogeneous (4 ^ i) := by
  induction i generalizing c with
  | zero => fin_cases c <;> simpa [mvpolyPolyMvpolyDef_292] using isHomogeneous_X ℤ _
  | succ i ih =>
    have hU := ih 0
    have hV := ih 1
    have h2 := mvpoly_poly_eq_lem_1246 2
    have h4 := mvpoly_poly_eq_lem_1246 4
    have h_dvd_hyp_98 := mvpoly_poly_eq_lem_1246 8
    have hA := mvpoly_poly_eq_lem_1246 A
    have hB := mvpoly_poly_eq_lem_1246 B
    push_cast at h2 h4 h_dvd_hyp_98
    fin_cases c
    · show (wittSubspaceDef_58 A B (mvpolyPolyMvpolyDef_292 A B i) 0).IsHomogeneous _
      simp only [wittSubspaceDef_58, Matrix.cons_val_zero]
      refine ((((matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 4 ^ (i + 1)) (hU.pow 4) ?_).sub
        (matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 4 ^ (i + 1)) (((h2.mul hA).mul (hU.pow 2)).mul (hV.pow 2))
          ?_)).sub
        (matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 4 ^ (i + 1)) (((h_dvd_hyp_98.mul hB).mul hU).mul (hV.pow 3)) ?_)).add
        (matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 4 ^ (i + 1)) ((hA.pow 2).mul (hV.pow 4)) ?_)) <;> ring
    · show (wittSubspaceDef_58 A B (mvpolyPolyMvpolyDef_292 A B i) 1).IsHomogeneous _
      simp only [wittSubspaceDef_58, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 4 ^ (i + 1)) ((h4.mul hV).mul
        (((matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 3 * 4 ^ i) (hU.pow 3) ?_).add
          (matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 3 * 4 ^ i) ((hA.mul hU).mul (hV.pow 2)) ?_)).add
          (matrix_linear_prop_of_mvpoly_poly_lem_348 (n := 3 * 4 ^ i) (hB.mul (hV.pow 3)) ?_))) ?_ <;> ring

private lemma abs_sum_mem_lem_28 (j : ℕ) : ∑ i ∈ range j, 3 * 4 ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := Nat.one_le_pow n 4 (by norm_num)
    omega

private lemma polynomial_rings_prop_lem_618 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (mvpolyPolyProdDef_4 A B j a).IsHomogeneous (4 ^ j - 1) := by
  have h3 : ∀ i : Fin j, 4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ)) =
      3 * 4 ^ (i : ℕ) := by
    intro i
    have := (a i).isLt
    rw [← mul_add, Nat.add_sub_cancel' (by omega), mul_comm]
  have hsum : ∑ i : Fin j, (4 ^ (i : ℕ) * (a i : ℕ) + 4 ^ (i : ℕ) * (3 - (a i : ℕ))) =
      4 ^ j - 1 := by
    rw [sum_congr rfl fun i _ => h3 i, Fin.sum_univ_eq_sum_range (fun i => 3 * 4 ^ i) j,
      abs_sum_mem_lem_28]
  rw [← hsum]
  exact IsHomogeneous.prod _ _ _ fun i _ =>
    ((polynomial_rings_prop_lem_418 A B i 0).pow _).mul ((polynomial_rings_prop_lem_418 A B i 1).pow _)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_756 (x : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    ((eval x p : ℤ) : ℚ) = eval (fun i => (x i : ℚ)) (map (Int.castRingHom ℚ) p) := by
  rw [eval_map, ← eq_intCast (Int.castRingHom ℚ), eval, coe_eval₂Hom, eval₂_comp_left,
    RingHom.comp_id]
  rfl

theorem polynomial_rings_eq_lem_146 : IsWittSubspaceEqPred256 := by
  intro h_step_hyp_26658 A B hAB j v core_arithmetic_eq_lem_15176 h_step_hyp_2004 diff_det_eq_of_matrix_lem_6
  set M := matrixDef_144 A B j v with hM
  have hdet' : (M.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, diff_det_eq_of_matrix_lem_6, map_zero]
  obtain ⟨lam, val_fld_4140, abelianHeightsDef_556⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet'
  set s : (Fin j → Fin 4) → MvPolynomial (Fin 2) ℚ :=
    fun a => map (Int.castRingHom ℚ) (mvpolyPolyProdDef_4 A B j a) with hs
  have core_arithmetic_eq_zero_lem_46 : ∑ a, lam a • s a ≠ 0 := by
    intro h
    apply val_fld_4140
    funext a
    exact Fintype.linearIndependent_iff.mp (h_step_hyp_26658 A B hAB j) lam h a
  have hfh : (∑ a, lam a • s a).IsHomogeneous (4 ^ j - 1) := by
    refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    rw [smul_eq_C_mul]
    exact ((polynomial_rings_prop_lem_618 A B j a).map _).C_mul _
  refine core_arithmetic_eq_zero_lem_46 (artin_galois_eq_zero_of_mvpoly_poly_lem_2 hfh (fun b i => (v b i : ℚ)) ?_ ?_ ?_ ?_)
  · have := Nat.one_le_pow j 4 (by norm_num)
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  · intro b h
    apply core_arithmetic_eq_lem_15176 b
    funext i
    simpa using congrFun h i
  · intro b b' coeff_ne_zero_of_val_lem h
    exact h_step_hyp_2004 b b' coeff_ne_zero_of_val_lem (by exact_mod_cast h)
  · intro b
    have h := congrFun abelianHeightsDef_556 b
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hM, matrixDef_144, Matrix.of_apply,
      Pi.zero_apply, eq_intCast, polynomial_rings_eq_of_mvpoly_poly_lem_756] at h
    simpa [map_sum, smul_eval, hs] using h

end Corollaries
