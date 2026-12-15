module
public import Proofs.CoreArithmetic.DMatrix10
public import Proofs.CoreArithmetic.DPolynomialRingsEq

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.D
open H
variable {Y B B' E : MatrixLinearNs2774} {x x' z z' s t : ℍ} {σ : ℂ ≃+* ℂ} {l p : ℕ}

def CoreArithmeticNs3204 (x s : ℍ) : Prop := ∃ σ : ℂ ≃+* ℂ, σ (discrMatrixDef x) = discrMatrixDef s
def PolynomialRingsLemmasNs (x : ℍ) (n : ℤ) : Prop := ∃ y Y, CoreArithmeticNs3204 x y ∧ MatrixLinearNs120 Y ∧ CoreArithmeticNs3616 Y x y ∧ Y.det = n
def CoreArithmeticNs3170 (l : ℕ) (x : ℍ) (B : MatrixLinearNs2774) : Prop :=
  ∀ y Y, CoreArithmeticNs3204 x y → MatrixLinearNs120 Y → CoreArithmeticNs3616 Y x y → (l : ℤ) ∣ Y.det → zmodZmodDef l B * (zmodZmodDef l Y).adjugate = 0

theorem CoreArithmeticNs3204.symm (h : CoreArithmeticNs3204 s t) : CoreArithmeticNs3204 t s := let ⟨σ, e⟩ := h; ⟨σ.symm, σ.symm_apply_eq.2 e.symm⟩
theorem CoreArithmeticNs3204.trans (h : CoreArithmeticNs3204 x s) (h' : CoreArithmeticNs3204 s t) : CoreArithmeticNs3204 x t :=
  let ⟨σ, e⟩ := h; let ⟨σ', e'⟩ := h'; ⟨σ.trans σ', by simp [e, e']⟩
theorem combinatorics_graph_eq_lem_462 (σ : ℂ ≃+* ℂ) (s : ℍ) : ∃ t, σ (discrMatrixDef s) = discrMatrixDef t := (core_arithmetic_eq_lem_5572.1 _).imp fun _ => Eq.symm

theorem core_arithmetic_eq_lem_13614 {a b c k : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (h : a * b = k ^ 2 * c) :
    c * a.gcd b ^ 2 = a * b := by
  have linear_recurrence_eq_lem_476 : k ≠ 0 := fun z => mul_ne_zero ha.ne_zero hb.ne_zero (by simp [h, z])
  rw [h, mul_comm, Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne_zero) linear_recurrence_eq_lem_476 fun q => ?_]
  have := congrArg (·.factorization q) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul (pow_ne_zero 2 linear_recurrence_eq_lem_476) hc.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have := ha.natFactorization_le_one q
  have := hb.natFactorization_le_one q
  have := hc.natFactorization_le_one q
  rw [Nat.factorization_gcd ha.ne_zero hb.ne_zero, Finsupp.inf_apply]
  omega

theorem core_arithmetic_eq_lem_2714 (h : IsCardLePred12 p x) {n : ℤ} (d : PolynomialRingsLemmasNs x n) : Squarefree (ordCompl[p] n.natAbs) := by
  obtain ⟨y, Y, a, b, c, rfl⟩ := d
  exact (h ![x, y, y] Y 1 Y (fun k => by
    fin_cases k
    exacts [⟨.refl _, rfl⟩, a, a]) b (det_eq_lem_88 (by simp)) b c (core_arithmetic_eq_lem_4742 _) c).1

theorem det_exists_of_prime_lem_2 [Fact l.Prime] (c : WithoutComplexMultiplication x) (g : CoreArithmeticNs3170 l x B) (g' : CoreArithmeticNs3170 l x' B') (j : CoreArithmeticNs3204 x x') (b : CoreArithmeticNs3616 B x z)
    (b' : CoreArithmeticNs3616 B' x' z') (d : B.det = l) (d' : B'.det = l) (pr : MatrixLinearNs120 E) (e : CoreArithmeticNs3616 E x x') {n : ℤ}
    (w : PolynomialRingsLemmasNs x n) (w' : (l : ℤ) ∣ n) : ∃ W, CoreArithmeticNs3616 W z z' ∧ W.det = E.det ∧ ((l : ℤ) ^ 2 ∣ E.det → zmodZmodDef l W = 0) := by
  have convexMeasureDef_642 := (artinGaloisDef l).ne_zero
  by_cases u : (l : ℤ) ∣ E.det
  · obtain ⟨Z, a, f, h⟩ := coreArithmeticDef_68 (l := l) (e.val_mem_lem (det_eq_lem_244 b)) (by
      simpa [zmod_le_lem_74, sum_zmod_le_lem_14, adjugate_mul_distrib, det_eq_of_matrix_lem_74] using congrArg adjugate (g _ _ j pr e u))
    obtain rfl : E = Z * B := smul_right_injective _ convexMeasureDef_642 (by
      simp only [← Matrix.smul_mul, ← f, Matrix.mul_assoc, adjugate_mul, d, Matrix.mul_smul, Matrix.mul_one])
    refine ⟨_, b'.val_mem_lem a, by rw [det_mul, det_mul, d, d', mul_comm], fun v => ?_⟩
    rw [det_mul, d, sq, mul_dvd_mul_iff_right convexMeasureDef_642, ← det_eq_lem_62] at v
    have := g' _ _ j.symm (det_eq_lem_290 pr) (det_eq_lem_244 e) (by rwa [det_eq_lem_62])
    rw [sum_zmod_le_lem_14, det_eq_of_matrix_lem_74] at this
    have k := det_zmod_exists_lem v
    rw [sum_zmod_le_lem_14, det_eq_of_matrix_lem_74] at k
    rw [zmod_le_lem_74, ← det_eq_of_matrix_lem_74 (zmodZmodDef l Z)]
    exact statement_type_bridge (abelian_heights_ne_zero_lem_304 pr) this (by rw [zmod_le_lem_74, ← Matrix.mul_assoc, k, Matrix.zero_mul])
  · obtain ⟨y, Y, a, polynomial_rings_eq_lem_6492, abelianHeightsDef_244, rfl⟩ := w
    obtain ⟨Y', h_step_hyp_28916, h_step_hyp_46752⟩ := core_arithmetic_exists_lem_1060 (abelianHeightsDef_244.val_mem_lem (det_eq_lem_244 e))
    obtain ⟨k, f, h⟩ := det_eq_lem_34 c polynomial_rings_eq_lem_6492 abelianHeightsDef_244 (h_step_hyp_46752.val_mem_lem e)
    have := statement_type_bridge (V := zmodZmodDef l B * (zmodZmodDef l E).adjugate) (sum_zmod_le_lem_14 l Y' ▸ abelian_heights_ne_zero_lem_304 (det_eq_lem_290 h_step_hyp_28916)) (g' _ _ (j.symm.trans a)
      h_step_hyp_28916 h_step_hyp_46752 (((artinGaloisDef l).dvd_or_dvd (by rw [← det_mul, h]; exact w'.mul_left _)).resolve_right u)) (by
        rw [Matrix.mul_assoc, ← adjugate_mul_distrib, ← zmod_le_lem_74, f, matrix_linear_eq_lem_886, adjugate_smul, Matrix.mul_smul,
          g _ _ a polynomial_rings_eq_lem_6492 abelianHeightsDef_244 w', smul_zero])
    obtain ⟨W, a, -, h⟩ := coreArithmeticDef_68 (l := l) (b'.val_mem_lem (e.val_mem_lem (det_eq_lem_244 b))) (by
      rwa [zmod_le_lem_74, zmod_le_lem_74, sum_zmod_le_lem_14, ← det_eq_of_matrix_lem_74 (zmodZmodDef l E), ← adjugate_mul_distrib])
    rw [det_mul, det_mul, det_eq_lem_62, d, d'] at h
    exact ⟨W, a, mul_left_cancel₀ (pow_ne_zero 2 convexMeasureDef_642) (by rw [← h]; ring),
      fun v => absurd ((dvd_pow_self _ two_ne_zero).trans v) u⟩

variable (hC : ArtinGaloisNs4) (hI : IsDetExistsPred22)
include hC hI

theorem finrank_eq_lem_222 (c : WithoutComplexMultiplication x) (a : CoreArithmeticNs3204 x s) (b : CoreArithmeticNs3204 x t) (pr : MatrixLinearNs120 Y) (h : CoreArithmeticNs3616 Y s t) : PolynomialRingsLemmasNs x Y.det := by
  obtain ⟨σ, e⟩ := a.symm
  obtain ⟨y, f⟩ := combinatorics_graph_eq_lem_462 σ t
  obtain ⟨Z, u, v, w⟩ := move hI (core_arithmetic_eq_lem_13136 hC c a.choose_spec) h e f
  exact ⟨y, Z, b.trans ⟨σ, f⟩, w pr, u, v⟩

theorem core_arithmetic_eq_lem_7768 (c : WithoutComplexMultiplication x) (h : ∀ n, PolynomialRingsLemmasNs x n → Squarefree (ordCompl[p] n.natAbs)) : IsCardLePred12 p x :=
  fun t X Y Z j mvpolyPolyIdealDef_20 polynomial_rings_eq_lem_6492 h_step_hyp_54236 mvpoly_poly_coeff_le_lem_128 abelianHeightsDef_244 matrixLinearDef_836 => by
    have a := h _ (finrank_eq_lem_222 hC hI c (j 0) (j 1) mvpolyPolyIdealDef_20 mvpoly_poly_coeff_le_lem_128)
    obtain ⟨k, -, e⟩ := det_eq_lem_34 (core_arithmetic_eq_lem_13136 hC c (j 0).choose_spec) h_step_hyp_54236 matrixLinearDef_836 (abelianHeightsDef_244.val_mem_lem mvpoly_poly_coeff_le_lem_128)
    refine ⟨a, core_arithmetic_eq_lem_13614 (k := ordCompl[p] k.natAbs) a (h _ (finrank_eq_lem_222 hC hI c (j 1) (j 2) polynomial_rings_eq_lem_6492 abelianHeightsDef_244))
      (h _ (finrank_eq_lem_222 hC hI c (j 0) (j 2) h_step_hyp_54236 matrixLinearDef_836)) ?_⟩
    simp only [matrix_linear_le_lem_12, sq, ← Nat.ordCompl_mul, ← Int.natAbs_mul]
    rw [← sq, ← e, det_mul, mul_comm]

theorem core_arithmetic_eventually_of_abs_lem [Fact l.Prime] (c : WithoutComplexMultiplication x) {N : ℕ} (MatrixLinearNs996 : N ≠ 0) (hN : ∀ n, PolynomialRingsLemmasNs x n → n ∣ N) {n : ℤ} (w : PolynomialRingsLemmasNs x n)
    (w' : (l : ℤ) ∣ n) : ∃ B : MatrixLinearNs2774, B.det = l ∧ CoreArithmeticNs3170 l x B := by
  obtain ⟨a, ⟨_, ⟨y, Y, j, pr, abelianHeightsDef_244, rfl⟩, u⟩, v⟩ : ∃ a, (∃ n, PolynomialRingsLemmasNs x n ∧ (l : ℤ) ^ (a + 1) ∣ n) ∧
      ¬∃ n, PolynomialRingsLemmasNs x n ∧ (l : ℤ) ^ (a + 1 + 1) ∣ n := by
    by_contra! k
    obtain ⟨m, a, b⟩ : ∃ n, PolynomialRingsLemmasNs x n ∧ (l : ℤ) ^ (N + 1) ∣ n := N.rec ⟨n, w, by simpa⟩ k
    have := Nat.le_of_dvd MatrixLinearNs996.bot_lt (by exact_mod_cast b.trans (hN m a) : l ^ (N + 1) ∣ N)
    have := Nat.lt_pow_self (n := N + 1) (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨B, d, -, e⟩ := matrix_linear_eq_lem_192 (A := (zmodZmodDef l Y).adjugate) (by
    rw [← sum_zmod_le_lem_14, det_zmod_eq_lem, det_eq_lem_62, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_pow_self _ a.succ_ne_zero).trans u)
  refine ⟨B, d, fun y' Y' j' val_fld_4360 h_step_hyp_46752 u' => statement_type_bridge (sum_zmod_le_lem_14 l Y ▸ abelian_heights_ne_zero_lem_304 (det_eq_lem_290 pr)) e (by_contra fun f => v ?_)⟩
  have h := h_step_hyp_46752.val_mem_lem (det_eq_lem_244 abelianHeightsDef_244)
  obtain ⟨R, core_arithmetic_exists_lem_564, matrixDef_284⟩ := core_arithmetic_exists_lem_1060 h
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := det_eq_lem_34 (core_arithmetic_eq_lem_17518 c abelianHeightsDef_244) core_arithmetic_exists_lem_564 matrixDef_284 h
  refine ⟨_, finrank_eq_lem_222 hC hI c j j' core_arithmetic_exists_lem_564 matrixDef_284, (artinGaloisDef l).pow_dvd_of_dvd_mul_left _ (a := k ^ 2) (fun z => f ?_) ?_⟩
  · rw [← sum_zmod_le_lem_14, ← zmod_le_lem_74, linear_recurrence_eq_lem_486, matrix_linear_eq_lem_886, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ((artinGaloisDef l).dvd_of_dvd_pow z),
      zero_smul]
  · rw [← linear_recurrence_eq_lem_500, det_mul, det_eq_lem_62, pow_succ']
    exact mul_dvd_mul u' u

theorem det_exists_of_prime_lem [Fact l.Prime] (c : WithoutComplexMultiplication x) (g : CoreArithmeticNs3170 l x B) (b : CoreArithmeticNs3616 B x z) (d : B.det = l)
    (e : σ (discrMatrixDef x) = discrMatrixDef x') (f : σ (discrMatrixDef z) = discrMatrixDef z') : ∃ B', CoreArithmeticNs3616 B' x' z' ∧ B'.det = l ∧ CoreArithmeticNs3170 l x' B' := by
  obtain ⟨B', b', d', -⟩ := move hI c b e f
  rw [d] at d'
  refine ⟨B', b', d', fun y' Y' j pr h_step_hyp_46752 u => ?_⟩
  obtain ⟨y, h⟩ := combinatorics_graph_eq_lem_462 σ.symm y'
  have c' := core_arithmetic_eq_lem_13136 hC c e
  obtain ⟨Y, abelianHeightsDef_244, detDef_12, polynomial_rings_eq_lem_6492⟩ := move hI c' h_step_hyp_46752 (σ.symm_apply_eq.2 e.symm) h
  obtain ⟨W, coreArithmeticDef_1054, -, matrixLinearDef_622⟩ := coreArithmeticDef_68 (l := l) (b.val_mem_lem (det_eq_lem_244 abelianHeightsDef_244)) (by
    rw [zmod_le_lem_74, sum_zmod_le_lem_14, g y Y ((CoreArithmeticNs3204.trans ⟨σ, e⟩ j).trans ⟨_, h⟩) (polynomial_rings_eq_lem_6492 pr) abelianHeightsDef_244 (detDef_12 ▸ u)])
  obtain ⟨W', h_cont_hyp_58, h_step_hyp_58982, -⟩ := move hI (core_arithmetic_eq_lem_17518 c abelianHeightsDef_244) coreArithmeticDef_1054 (σ.symm_apply_eq.1 h).symm f
  rw [det_mul, det_eq_lem_62, d, sq, mul_assoc, mul_right_inj' (artinGaloisDef l).ne_zero] at matrixLinearDef_622
  have k : zmodZmodDef l (B' * (B'.adjugate * W')) = 0 :=
    core_arithmetic_eq_zero_lem_196.2 ⟨W', by rw [← Matrix.mul_assoc, mul_adjugate, d', smul_one_mul]⟩
  rw [← sum_zmod_le_lem_14, ← zmod_le_lem_74]
  rcases core_arithmetic_eq_lem_140 (core_arithmetic_eq_lem_17518 c' h_step_hyp_46752) (det_eq_lem_290 pr) (det_eq_lem_244 h_step_hyp_46752) ((det_eq_lem_244 b').val_mem_lem h_cont_hyp_58) (by
    rw [det_mul, det_eq_lem_62, det_eq_lem_62, d', h_step_hyp_58982, ← matrixLinearDef_622, detDef_12]) with r | r
  · rwa [← r]
  · rwa [r, Matrix.mul_neg, ← neg_one_smul ℤ, matrix_linear_eq_lem_886, smul_eq_zero_iff_right (by simp)] at k

variable [Fact p.Prime] {K : Type} [Field K] {ι : K →+* ℂ} {φ : matrixZmodDef_32 p}

theorem det_exists_lem_60 (N : ℕ) (MatrixLinearNs996 : N ≠ 0) (hN : ∀ n, PolynomialRingsLemmasNs x n → n ∣ N) (S : CoreArithmeticNs1754 ι x φ) :
    ∃ (τ' : ℍ) (φ' : matrixZmodDef_32 p), CoreArithmeticNs1754 ι τ' φ' ∧ φ'.det = φ.det ∧ IsCardLePred12 p τ' := by
  induction N using Nat.strong_induction_on generalizing x φ with | _ N ih => ?_
  by_cases q : ∀ n, PolynomialRingsLemmasNs x n → Squarefree (ordCompl[p] n.natAbs)
  · exact ⟨x, φ, S, rfl, core_arithmetic_eq_lem_7768 hC hI S.cm q⟩
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at q
  obtain ⟨n, w, l, hl, q⟩ := q
  have := Fact.mk hl
  have complexAnalyticDef_38 : (l : ℤ) * l ∣ n := by exact_mod_cast Int.natCast_dvd.2 (q.trans (Nat.ordCompl_dvd _ _))
  have abelianHeightsDef_260 := dvd_of_mul_left_dvd complexAnalyticDef_38
  have h_mem_hyp_2182 := complexAnalyticDef_38.trans (hN n w)
  have core_arithmetic_prop_lem_3210 : (l : ZMod p) ≠ 0 := fun z => Nat.not_dvd_ordCompl Fact.out
    (Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero (by simpa) (hN n w)))
    (((ZMod.natCast_eq_zero_iff _ _).1 z).trans (dvd_of_mul_left_dvd q))
  obtain ⟨B, d, g⟩ := core_arithmetic_eventually_of_abs_lem hC hI S.cm MatrixLinearNs996 hN w abelianHeightsDef_260
  obtain ⟨z, b⟩ := IsAbsExistsPred156 (X := B) x (by rw [d]; exact_mod_cast hl.pos)
  obtain ⟨N, rfl⟩ : l ∣ N := by exact_mod_cast dvd_of_mul_left_dvd h_mem_hyp_2182
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (artinGaloisDef l).ne_zero] at h_mem_hyp_2182
  have u : IsUnit (zmodZmodDef p B).det := by rw [det_zmod_eq_lem, d]; simpa
  have WittSubspaceWeightNs10 := right_ne_zero_of_mul MatrixLinearNs996
  have submoduleDef_248 := core_arithmetic_eq_lem_17518 S.cm b
  have U := (isUnit_iff_isUnit_det _).2 u
  rw [← det_conj U φ]
  refine ih N (lt_mul_of_one_lt_left WittSubspaceWeightNs10.bot_lt hl.one_lt) (x := z) WittSubspaceWeightNs10 ?_ ⟨submoduleDef_248, fun e => S.ne ?_, ?_, fun σ h => ?_⟩
  · rintro _ ⟨z', R, ⟨σ, f⟩, core_arithmetic_exists_lem_564, matrixDef_284, rfl⟩
    obtain ⟨x', e⟩ := combinatorics_graph_eq_lem_462 σ x
    obtain ⟨B', b', d', g'⟩ := det_exists_of_prime_lem hC hI S.cm g b d e f
    obtain ⟨E, pE, IsSumEqPred54⟩ := core_arithmetic_exists_lem_1060 ((det_eq_lem_244 b').val_mem_lem (matrixDef_284.val_mem_lem b))
    obtain ⟨W, coreArithmeticDef_1054, matrixLinearDef_622, k⟩ := det_exists_of_prime_lem_2 S.cm g g' ⟨σ, e⟩ b b' d d' pE IsSumEqPred54 w abelianHeightsDef_260
    have h := hN _ ⟨x', E, ⟨σ, e⟩, pE, IsSumEqPred54, rfl⟩
    rw [Nat.cast_mul] at h
    by_cases v : (l : ℤ) ^ 2 ∣ E.det
    · obtain ⟨V, coreArithmeticDef_800, -, IsMvpolyPolyDerivEqPred2⟩ := coreArithmeticDef_68 coreArithmeticDef_1054 (k v)
      rw [← matrixLinearDef_622, IsMvpolyPolyDerivEqPred2, sq, mul_assoc, mul_dvd_mul_iff_left (artinGaloisDef l).ne_zero] at h
      exact (matrix_det_deriv_dvd_lem submoduleDef_248 core_arithmetic_exists_lem_564 matrixDef_284 coreArithmeticDef_800).trans (dvd_of_mul_left_dvd h)
    refine (matrix_det_deriv_dvd_lem submoduleDef_248 core_arithmetic_exists_lem_564 matrixDef_284 coreArithmeticDef_1054).trans (matrixLinearDef_622 ▸ ?_)
    by_cases v' : (l : ℤ) ∣ E.det
    · obtain ⟨m, hm⟩ := v'
      rw [hm, sq, mul_dvd_mul_iff_left (artinGaloisDef l).ne_zero] at v
      rw [hm, mul_dvd_mul_iff_left (artinGaloisDef l).ne_zero] at h
      exact hm ▸ ((artinGaloisDef l).coprime_iff_not_dvd.2 v).mul_dvd h_mem_hyp_2182 h
    · exact ((artinGaloisDef l).coprime_iff_not_dvd.2 v').symm.dvd_of_dvd_mul_left h
  · rw [← U.mul_right_eq_zero, ← nonsing_inv_mul_cancel_right _ (zmodZmodDef p B * φ) u, e, Matrix.zero_mul]
  · rw [trace_mul_cycle, nonsing_inv_mul _ u, Matrix.one_mul, S.tr]
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    have e := a ▸ prime_ne_zero_lem_6 r
    obtain ⟨z', f⟩ := combinatorics_graph_eq_lem_462 σ z
    obtain ⟨B', b', d', g'⟩ := det_exists_of_prime_lem hC hI S.cm g b d e f
    obtain ⟨W, coreArithmeticDef_1054, matrixLinearDef_622, -⟩ := det_exists_of_prime_lem_2 S.cm g g' ⟨σ, e⟩ b b' d d' (det_eq_lem_88 (by simp)) (core_arithmetic_eq_lem_4742 _) w abelianHeightsDef_260
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := zmod_exists_lem_50 hC hI S.cm b (det_eq_lem_88 (d ▸ (artinGaloisDef l).squarefree)) a r
      (f.trans (artin_galois_eq_lem_82 coreArithmeticDef_1054 (by simp [matrixLinearDef_622])).symm)
    refine ⟨Q, Q', M', c, a1, a2, r', U.mul_right_cancel ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, o, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u]
    rw [← Matrix.mul_assoc, o, Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, smul_comm]

omit [Fact p.Prime] in
theorem polynomial_rings_prop_lem_22 (hE : Ext) : CoreArithmeticNs2600 := fun p _ K _ _ ι x φ _ S => by
  obtain ⟨j, hj⟩ := (hE K ι).2 (discrMatrixDef x) fun σ h => by
    obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
    rw [prime_ne_zero_lem_6 r, a]
  have f : {n | PolynomialRingsLemmasNs x n}.Finite := (Set.finite_iUnion (f := fun ι' : K →+* ℂ =>
    {n | ∃ y Y, ι' j = discrMatrixDef y ∧ MatrixLinearNs120 Y ∧ CoreArithmeticNs3616 Y x y ∧ Y.det = n}) fun ι' => Set.Subsingleton.finite (by
      rintro _ ⟨y, Y, a, b, c, rfl⟩ _ ⟨y', Y', a', b', c', rfl⟩
      obtain ⟨Z, u, v, w⟩ := move (σ := .refl _) hI S.cm c rfl (a.symm.trans a')
      exact v ▸ Int.dvd_antisymm u.1.le c'.1.le (matrix_det_deriv_dvd_lem S.cm (w b) u c') (matrix_det_deriv_dvd_lem S.cm b' c' u))).subset
    fun n ⟨y, Y, ⟨σ, a⟩, b⟩ => Set.mem_iUnion.2 ⟨σ.toRingHom.comp ι, y, Y, by simp [hj, a], b⟩
  refine det_exists_lem_60 hC hI (∏ n ∈ f.toFinset, n).natAbs (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n h => ?_))
    (fun n h => Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 h))) S
  obtain ⟨_, _, _, _, c, rfl⟩ := f.mem_toFinset.1 h
  exact c.1.ne'

omit [Fact p.Prime] in
theorem det_sum_exists_lem : Dual := fun p hp K _ _ ι x φ _ S d0 ce => by
  obtain ⟨B, d, matrix_linear_eq_lem_4104, linear_recurrence_eq_lem_476⟩ := matrix_linear_eq_lem_192 d0
  obtain ⟨z, b⟩ := IsAbsExistsPred156 (X := B) x (by rw [d]; exact_mod_cast hp.out.pos)
  have submoduleDef_248 := core_arithmetic_eq_lem_17518 S.cm b
  have pB := det_eq_lem_88 (d ▸ (artinGaloisDef p).squarefree)
  refine ⟨z, !![0, 0; 1, 0], B, ⟨submoduleDef_248, fun e => by simpa using congrFun (congrFun e 1) 0, by simp, fun σ h => ?_⟩,
    by simp, core_arithmetic_eq_lem_7768 hC hI submoduleDef_248 ?_, b, d⟩
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    obtain ⟨z', f⟩ := combinatorics_graph_eq_lem_462 σ z
    obtain ⟨-, -, M', Y, m, -, -, -, y, detDef_12, m0, o⟩ := zmodZmodDef_6 hC hI S.cm b r f
    have U := (isUnit_iff_isUnit_det _).2 r.2.2.1
    obtain ⟨W, coreArithmeticDef_1054, -, matrixLinearDef_622⟩ := coreArithmeticDef_68 (l := p) (y.val_mem_lem (a ▸ det_eq_lem_244 b)) (by
      rw [zmod_le_lem_74, sum_zmod_le_lem_14]
      refine statement_type_bridge (mt U.mul_right_eq_zero.1 S.ne) ?_ ?_
      · rw [← smul_eq_zero_iff_right m0, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← o, Matrix.mul_assoc, linear_recurrence_eq_lem_476,
          Matrix.mul_zero]
      · rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, linear_recurrence_eq_lem_476, Matrix.zero_mul, smul_zero])
    rw [det_mul, det_eq_lem_62, detDef_12, d, ← sq, left_eq_mul₀ (pow_ne_zero 2 (artinGaloisDef p).ne_zero)] at matrixLinearDef_622
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := zmod_exists_lem_50 hC hI S.cm b pB a r (f.trans (artin_galois_eq_lem_82 coreArithmeticDef_1054 matrixLinearDef_622).symm)
    have e : M' 0 1 = 0 := by_contra fun e => abelian_heights_ne_zero_lem_304 (l := p) pB (ext fun i j => by
      have := congrFun (congrFun o 0) j
      simp only [mul_apply, Matrix.smul_apply, Fin.sum_univ_two, matrix_linear_eq_lem_4104, Pi.zero_apply, mul_zero, zero_mul, zero_add, smul_zero,
        mul_eq_zero_iff_left e] at this
      fin_cases i
      exacts [congrFun matrix_linear_eq_lem_4104 j, this])
    have n : M' 0 0 ≠ 0 := fun n => r'.2.2.1.ne_zero (by simp [det_fin_two, e, n])
    refine ⟨Q, Q', M', M' 1 1 / M' 0 0, a1, a2, r', ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, e, n]
  · rintro _ ⟨z', R, ⟨σ, f⟩, core_arithmetic_exists_lem_564, matrixDef_284, rfl⟩
    obtain ⟨x', e⟩ := combinatorics_graph_eq_lem_462 σ x
    obtain ⟨B', b', d', -⟩ := move hI S.cm b e f
    obtain ⟨E, pE, IsSumEqPred54⟩ := core_arithmetic_exists_lem_1060 ((det_eq_lem_244 b').val_mem_lem (matrixDef_284.val_mem_lem b))
    refine (core_arithmetic_eq_lem_2714 ce ⟨x', E, ⟨σ, e⟩, pE, IsSumEqPred54, rfl⟩).squarefree_of_dvd ((Nat.ordCompl_dvd_ordCompl_of_dvd
      (Int.natAbs_dvd_natAbs.2 (matrix_det_deriv_dvd_lem submoduleDef_248 core_arithmetic_exists_lem_564 matrixDef_284 (b'.val_mem_lem (IsSumEqPred54.val_mem_lem (det_eq_lem_244 b))))) p).trans (dvd_of_eq ?_))
    rw [det_mul, det_mul, det_eq_lem_62, d', d, Int.natAbs_mul, Int.natAbs_mul, Nat.ordCompl_mul, Nat.ordCompl_mul]
    simp [hp.out.factorization_self, Nat.div_self hp.out.pos]

end AbelianHeightsNs304.D
