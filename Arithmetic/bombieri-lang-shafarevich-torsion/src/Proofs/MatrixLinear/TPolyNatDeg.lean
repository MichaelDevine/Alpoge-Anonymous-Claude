import Proofs.CoreArithmetic.TMatrixLinearMatrix
import Proofs.ArtinGalois.TPolynomialRingsNs1260
import Proofs.ArtinGalois.XLogHeightFinrank
import Proofs.PolynomialRings.ArtinGaloisNs2890MatrixLinearNs2246

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.T
open ArtinGaloisNs2890.K
open PolynomialRingsNs (ArtinGaloisStruct462)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (ArtinGaloisStruct14 K N)}

theorem poly_nat_deg_prod_exists_lem [IsAlgClosed L] (m : ℕ) : ∀ p : Polynomial L, p.natDegree ≤ m → ∃ (c : L) (α β : Fin m → L),
    p = Polynomial.C c * ∏ j, (Polynomial.C (α j) * Polynomial.X + Polynomial.C (β j)) := by
  induction m with
  | zero => exact fun p h => ⟨_, 0, 0, by simpa using Polynomial.eq_C_of_natDegree_le_zero h⟩
  | succ m ih =>
    intro p h
    rcases le_or_gt p.natDegree m with a | a
    · obtain ⟨c, α, β, e⟩ := ih p a
      exact ⟨c, Fin.cons 0 α, Fin.cons 1 β, by simpa [Fin.prod_univ_succ] using e⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hx
    obtain ⟨c, α, β, rfl⟩ := ih q (by
      rw [(Polynomial.monic_X_sub_C x).natDegree_mul' (by rintro rfl; simp at a), Polynomial.natDegree_X_sub_C] at h
      omega)
    exact ⟨c, Fin.cons 1 α, Fin.cons (-x) β, by simp [Fin.prod_univ_succ, sub_eq_add_neg, mul_left_comm]⟩
theorem split [IsAlgClosed L] {G : MatrixLinearNs70 L 1} (h : G.IsHomogeneous m) : ∃ (c : L) (α β : Fin m → L),
    ∀ t, eval t G = c * ∏ j, (α j * t 0 + β j * t 1) := by
  obtain ⟨c, α, β, e⟩ := poly_nat_deg_prod_exists_lem m (aeval ![Polynomial.X, 1] G) (by
    simpa using aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) (by simp [Fin.forall_fin_two]))
  have u := (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
    (isHomogeneous_C_mul_X (α j) (0 : Fin 2)).add (isHomogeneous_C_mul_X (β j) 1)).C_mul c
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at u
  refine ⟨c, α, β, fun t => ?_⟩
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h e, Polynomial.homogenize_eq_of_isHomogeneous u (by simp)]
  simp
def matrix_det_sum_eq_lem (s t : ArtinGaloisStruct14 L 1) : L := s 0 * t 1 - s 1 * t 0
theorem ncard_eq_lem_16 [IsAlgClosed L] {G : MatrixLinearNs70 L 1} (h : G.IsHomogeneous m) {t : Fin (m + 1) → ArtinGaloisStruct14 L 1}
    (a : ∀ i j, i ≠ j → matrix_det_sum_eq_lem (t i) (t j) ≠ 0) (t0 : ∀ i, eval (t i) G = 0) : G = 0 := by
  obtain ⟨c, α, β, e⟩ := split h
  refine MvPolynomial.funext fun s => by_contra fun n => ?_
  rw [map_zero, e, mul_eq_zero, not_or, Finset.prod_eq_zero_iff] at n
  choose f _ hf using fun i => Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 ((e _).symm.trans (t0 i))).resolve_left n.1)
  obtain ⟨i, j, b, d⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have := hf j
  rw [← d] at this
  exact n.2 ⟨f i, Finset.mem_univ _, mul_left_cancel₀ (a i j b) (by
    unfold matrix_det_sum_eq_lem; linear_combination (s 0 * t j 1 - s 1 * t j 0) * hf i - (s 0 * t i 1 - s 1 * t i 0) * this)⟩
theorem matrix_det_ne_zero_of_sum_lem_10 {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ L) {r : ℕ} (h : r ≤ M.rank) :
    ∃ (ρ : Fin r ↪ ι) (col : Fin r → κ), (M.submatrix ρ col).det ≠ 0 := by
  have sub : ∀ {ι W : Type} [Fintype ι] [AddCommGroup W] [Module L W] (g : ι → W),
      r ≤ finrank L (Submodule.span L (Set.range g)) → ∃ j : Fin r → ι, LinearIndependent L (g ∘ j) := fun g a => by
    have := Module.Finite.span_of_finite L (Set.finite_range g)
    obtain ⟨f, b, -, c⟩ := Submodule.exists_fun_fin_finrank_span_eq L (Set.range g)
    choose j hj using b
    exact ⟨j ∘ Fin.castLE a, (funext hj ▸ c :).comp _ (Fin.castLE_injective a)⟩
  obtain ⟨ρ, a⟩ := sub M.row (M.rank_eq_finrank_span_row ▸ h)
  obtain ⟨col, b⟩ := sub (M.submatrix ρ id).col (by
    rw [← rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := M.submatrix ρ id) a, Fintype.card_fin])
  exact ⟨⟨ρ, a.injective.of_comp⟩, col, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 b)).ne_zero⟩
theorem mvpoly_poly_sum_eq_lem {G : MatrixLinearNs70 L N} (h : G.IsHomogeneous m) :
    ∃ c : (Fin m → Fin (N + 1)) → L, ∑ j, c j • ∏ a, MvPolynomial.X (j a) = G := by
  obtain ⟨c, rfl⟩ := submodule_deg_sum_eq_lem h
  refine (Submodule.mem_span_range_iff_exists_fun L).1 (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_)
  unfold mvpolyPolySumDef_62
  split_ifs with c
  · let j : Fin m ≃ Σ i, Fin (μ i) := Fintype.equivOfCardEq (by simp [c])
    refine Submodule.subset_span ⟨fun a => (j a).1, ?_⟩
    beta_reduce
    rw [j.prod_comp fun p => MvPolynomial.X p.1, Fintype.prod_sigma]
    simp
  · exact zero_mem _
theorem det_prod_ne_zero_of_lin_indep_lem {y : Fin 2 → ArtinGaloisStruct14 L 2} (h : LinearIndependent L y) (V : GL (Fin 3) L) :
    ∃ col : Fin 2 → Fin 1 → Fin 3, (of fun i j => ∏ a, (V.1 *ᵥ y i) (col j a)).det ≠ 0 := by
  obtain ⟨ρ, col, a⟩ := matrix_det_ne_zero_of_sum_lem_10 (of fun i => V.1 *ᵥ y i) (r := 2) (LinearIndependent.rank_matrix
    (h.map' V.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_iff_isUnit.2 V.isUnit)))).ge
  refine ⟨fun j _ => col j, fun z => a ?_⟩
  simp only [Fin.prod_univ_one] at z
  exact (det_permute ρ.equivOfFiniteSelfEmbedding _).trans (mul_eq_zero_of_right _ z)
section
variable {σ : K →+* ArtinGaloisStruct462} (C : ConvexMeasureNs1122 σ m)
theorem tot_deg_eq_lem_8 (t : ArtinGaloisStruct14 ArtinGaloisStruct462 1) (A : MatrixLinearNs70 ArtinGaloisStruct462 2) : eval t (bind₁ (fun i => map σ (C.ι i)) A) = eval (C.IsConvexMeasureExistsPred2 t) A := by
  simp only [matrix_linear_eq_lem_13820, eval_map]; rfl
theorem tot_deg_lt_lem : PolynomialRingsNs.PolynomialRingsNs232 (map σ C.q) ∧ (map σ C.q).totalDegree = m := PolynomialRingsNs.PolynomialRingsNs232.tot_deg_eq_lem_24 (C.hom.2.map σ) C.prime.ne_zero
include C in
theorem matrix_linear_lt_lem_4 : 0 < m := Nat.pos_of_ne_zero fun z => by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((tot_deg_lt_lem C).2.trans z)
  exact C.prime.not_unit (e ▸ (isUnit_iff_ne_zero.2 fun w => C.prime.ne_zero (by rw [e, w, map_zero])).map _)
theorem artin_galois_ne_lem_114 (i : Fin 3) (y : ArtinGaloisStruct14 ArtinGaloisStruct462 2) : ∃ j, map σ (C.ι j) - MvPolynomial.C (y j) * map σ (C.ι i) ≠ 0 := by
  by_contra! n
  obtain ⟨c, α, β, e⟩ := split ((C.hom.1 i).map σ)
  obtain ⟨t, t0, h⟩ : ∃ t : ArtinGaloisStruct14 ArtinGaloisStruct462 1, t ≠ 0 ∧ α ⟨0, matrix_linear_lt_lem_4 C⟩ * t 0 + β ⟨0, matrix_linear_lt_lem_4 C⟩ * t 1 = 0 := by
    by_cases a : α ⟨0, matrix_linear_lt_lem_4 C⟩ = 0
    exacts [⟨![1, 0], by simp, by simp [a]⟩, ⟨![-β ⟨0, matrix_linear_lt_lem_4 C⟩, α ⟨0, matrix_linear_lt_lem_4 C⟩], by simp [a], by simp; ring⟩]
  exact t0 (C.matrix_linear_eq_zero_lem_812 t fun j => by
    rw [← eval_map, sub_eq_zero.1 (n j), map_mul, e, Finset.prod_eq_zero (Finset.mem_univ ⟨0, matrix_linear_lt_lem_4 C⟩) h,
      mul_zero, mul_zero])
theorem matrix_linear_dvd_lem_74 {A : MatrixLinearNs70 ArtinGaloisStruct462 2} (h : A.IsHomogeneous k) (z : bind₁ (fun i => map σ (C.ι i)) A = 0) : map σ C.q ∣ A := by
  by_contra n
  obtain ⟨i, hi⟩ := artin_galois_ne_lem_114 C 0 0
  let φ := IsScalarTower.toAlgHom ArtinGaloisStruct462 (MatrixLinearNs70 ArtinGaloisStruct462 1) (FractionRing (MatrixLinearNs70 ArtinGaloisStruct462 1))
  have inj : Function.Injective φ := IsFractionRing.injective (MatrixLinearNs70 ArtinGaloisStruct462 1) _
  have i0 : φ (map σ (C.ι i)) ≠ 0 := (map_ne_zero_iff _ inj).2 (by simpa using hi)
  have v : ∀ {B : MatrixLinearNs70 ArtinGaloisStruct462 2} {l}, B.IsHomogeneous l → bind₁ (fun i => map σ (C.ι i)) B = 0 →
      aeval ((φ (map σ (C.ι i)))⁻¹ • fun j => φ (map σ (C.ι j))) B = 0 := fun a b => by
    rw [PolynomialRingsNs.matrix_linear_eq_lem_5798 a, ← comp_aeval_apply, aeval_eq_bind₁, b, map_zero, mul_zero]
  have : ∀ j, ∃ y, algebraMap ArtinGaloisStruct462 _ y = (φ (map σ (C.ι i)))⁻¹ * φ (map σ (C.ι j)) := fun j => by
    obtain rfl | e := eq_or_ne i j
    · exact ⟨1, by rw [map_one, inv_mul_cancel₀ i0]⟩
    obtain ⟨ρ, U, V, abelianHeightsDef_526, w⟩ := PolynomialRingsNs.elim (tot_deg_lt_lem C).1 (PolynomialRingsNs.PolynomialRingsNs232.tot_deg_eq_lem_24 h fun a => n (a ▸ dvd_zero _)).1
      (C.prime.irreducible.isRelPrime_iff_not_dvd.2 n) i j e
    have := w _ ((φ (map σ (C.ι i)))⁻¹ • fun j => φ (map σ (C.ι j))) (inv_mul_cancel₀ i0)
    rw [v h z, v (C.hom.2.map σ) (by rw [← map_bind₁, C.on, map_zero]), mul_zero, mul_zero, add_zero] at this
    exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _
      (minpoly.irreducible (IsAlgebraic.isIntegral ⟨ρ, abelianHeightsDef_526, this⟩)))
  choose y hy using this
  obtain ⟨j, hj⟩ := artin_galois_ne_lem_114 C i y
  exact hj (inj (by rw [map_sub, map_mul, map_zero, ← algebraMap_eq, φ.commutes, hy, mul_right_comm, inv_mul_cancel₀ i0,
    one_mul, sub_self]))
theorem det_prod_exists_lem (n : ℕ) {t : Fin ((n + m) * m + 1) → ArtinGaloisStruct14 ArtinGaloisStruct462 1} (a : ∀ i j, i ≠ j → matrix_det_sum_eq_lem (t i) (t j) ≠ 0) (V : GL (Fin 3) ArtinGaloisStruct462) :
    ∃ (ρ : Fin (m * n) ↪ _) (col : Fin (m * n) → Fin (n + m) → Fin 3),
      (of fun i j => ∏ a, (V.1 *ᵥ C.IsConvexMeasureExistsPred2 (t (ρ i))) (col j a)).det ≠ 0 := by
  have := PolynomialRingsNs.tot_deg_sum_eq_zero_lem_2 (tot_deg_lt_lem C).1 n
  rw [(tot_deg_lt_lem C).2] at this
  obtain ⟨A, A1, A2⟩ := this
  refine matrix_det_ne_zero_of_sum_lem_10 (of fun i (j : Fin (n + m) → Fin 3) => ∏ a, (V.1 *ᵥ C.IsConvexMeasureExistsPred2 (t i)) (j a)) ?_
  rw [rank_eq_finrank_span_cols]
  refine (Fintype.card_fin _).ge.trans (finrank_submodule_le_of_lin_indep_sum_lem (x := fun l i => eval (C.IsConvexMeasureExistsPred2 (t i)) (A l))
    (Fintype.linearIndependent_iff.2 fun c z => congrFun (A2 c ?_)) _ fun l => ?_)
  · have u := IsHomogeneous.sum Finset.univ _ _ fun l _ => (homogeneousSubmodule _ ArtinGaloisStruct462 _).smul_mem (c l) (A1 l)
    have u' := u.aeval _ fun i => (C.hom.1 i).map σ
    rw [mul_comm m (n + m)] at u'
    refine matrix_linear_dvd_lem_74 C u (ncard_eq_lem_16 u' a fun i => (tot_deg_eq_lem_8 C _ _).trans ?_)
    simpa [smul_eval] using congrFun z i
  · obtain ⟨c, e⟩ := mvpoly_poly_sum_eq_lem (one_mul (n + m) ▸ (A1 l).aeval _ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 V⁻¹).hom :)
    refine ⟨c, funext fun i => ?_⟩
    have := (congrArg (eval (V.1 *ᵥ C.IsConvexMeasureExistsPred2 (t i))) e).trans (ArtinGaloisNs82.matrix_linear_ne_zero_lem_320 _ _ _)
    rw [ArtinGaloisNs82.matrix_linear_eq_lem_10858, mulVec_mulVec, V.inv_mul, one_mulVec] at this
    simpa [smul_eval] using this
theorem matrix_linear_ne_zero_lem_574 {t : ArtinGaloisStruct14 K 1} (h : t ≠ 0) : C.IsConvexMeasureExistsPred2 (σ ∘ t) ≠ 0 := fun z =>
  h (funext fun i => (map_eq_zero σ).1 (congrFun (C.matrix_linear_eq_zero_lem_812 _ (congrFun z)) i))
def MatrixLinearNs1202 (s t : ArtinGaloisStruct14 K 1) : Prop := LinearIndependent ArtinGaloisStruct462 ![C.IsConvexMeasureExistsPred2 (σ ∘ s), C.IsConvexMeasureExistsPred2 (σ ∘ t)]
variable {C} in
theorem MatrixLinearNs1202.matrix_det_sum_eq_lem {s t : ArtinGaloisStruct14 K 1} (h : MatrixLinearNs1202 C s t) (s0 : s 0 ≠ 0) : matrix_det_sum_eq_lem s t ≠ 0 := fun z => by
  refine (LinearIndependent.pair_iff' (h.ne_zero 0)).1 h (σ (t 0 / s 0) ^ m) (funext fun i => ?_)
  rw [show σ ∘ t = σ (t 0 / s 0) • σ ∘ s from funext fun j => (congrArg σ (by
    rw [div_mul_eq_mul_div, eq_div_iff s0]
    fin_cases j
    exacts [rfl, (mul_comm _ _).trans ((sub_eq_zero.1 z).trans (mul_comm _ _))])).trans (map_mul _ _ _)]
  simp only [ConvexMeasureNs1122.IsConvexMeasureExistsPred2, ← eval_map, matrix_linear_eq_lem_136 ((C.hom.1 i).map σ), Pi.smul_apply, smul_eq_mul, cons_val_zero]
theorem IsCoreArithmeticExistsPred526 {X : Set (ArtinGaloisStruct14 K 1)} (n : ℕ) (g : GeneralPosition (n * m + 1) X) :
    ∃ s : Finset (ArtinGaloisStruct14 K 1), s.card = n ∧ ∀ x ∈ s, (x ∈ X ∧ x 0 ≠ 0) ∧ ∀ y ∈ s, x ≠ y → MatrixLinearNs1202 C x y := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    replace g := g.mono (show n * m + 1 ≤ _ by rw [add_one_mul]; omega) subset_rfl
    obtain ⟨s, rfl, b⟩ := ih g
    obtain ⟨x, c, d, x0⟩ := g.ex ((MatrixLinearNs2764.all s (p := MatrixLinearNs1202 C) fun y a => by
      have sumDef_200 := matrix_linear_ne_zero_lem_574 C fun z => (b y a).1.2 (congrFun z 0)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 sumDef_200
      obtain ⟨j, hj⟩ := artin_galois_ne_lem_114 C i fun j => C.IsConvexMeasureExistsPred2 (σ ∘ y) j / C.IsConvexMeasureExistsPred2 (σ ∘ y) i
      exact (artin_galois_ne_zero_lem_350 σ (((C.hom.1 j).map σ).sub (((C.hom.1 i).map σ).C_mul _)) hj).mono le_rfl subset_rfl fun x _ z =>
        (LinearIndependent.pair_iff' sumDef_200).2 fun t w => z (by
          rw [map_sub, map_mul, eval_C, eval_map, eval_map]
          change C.IsConvexMeasureExistsPred2 _ j - _ * C.IsConvexMeasureExistsPred2 _ i = 0
          rw [← w, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, div_mul_cancel₀ _ hi, sub_self])).core_arithmetic_eq_lem_264
      mvpoly_poly_tot_deg_ne_zero_lem_6)
    refine ⟨s.cons x fun a => (d x a).matrix_det_sum_eq_lem x0 (by simp [matrix_det_sum_eq_lem, mul_comm]), Finset.card_cons _, ?_⟩
    simp only [Finset.forall_mem_cons]
    exact ⟨⟨⟨c, x0⟩, fun a => (a rfl).elim, fun y a _ => LinearIndependent.pair_symm_iff.1 (d y a)⟩,
      fun y a => ⟨(b y a).1, fun _ => d y a, (b y a).2⟩⟩
end
theorem sum_le_lem_534 (M : ℕ) {y : ArtinGaloisStruct14 ArtinGaloisStruct462 2} (h : y ≠ 0) :
    complexAnalyticDef (fun s : Fin M => ∑ i : Fin 3, ((s : ℕ) : ArtinGaloisStruct462) ^ (i : ℕ) * y i) ≤ (2 + M ^ 2 : ℕ) + complexAnalyticDef y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := ArtinGaloisNs2890.X.ArtinGaloisStruct398 y y
  rw [show (fun s : Fin M => _) = j ∘ fun s : Fin M => ∑ i : Fin 3, ((s : ℕ) : L) ^ (i : ℕ) * y i from funext fun s => by simp,
    ArtinGaloisNs2890.X.log_height_finrank_le_lem_64, ArtinGaloisNs2890.X.log_height_finrank_le_lem_64]
  simpa only [logHeightFinrankDef_2, Fintype.sum_unique, Nat.cast_one, one_mul] using IsCombinatoricsGraphNePred (fun s : Fin M => ∑ i : Fin 3, ((s : ℕ) : L) ^ (i : ℕ) * y i) (fun _ : Unit => y)
    (fun _ z => h (by rw [z]; exact funext fun _ => map_zero j)) (fun _ => 1) (2 + M ^ 2) fun v w a s => by
      have abelianHeightsDef_260 := a.1
      rw [pow_add, mul_assoc, Fintype.prod_unique, pow_one]
      refine a.2 _ _ _ _ _ (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => v.nonneg _)) (by simp) fun i _ => ?_
      rw [map_mul]
      refine mul_le_mul ?_ (Finite.le_ciSup (fun i => v (y i)) i) (v.nonneg _) (by positivity)
      simpa using a.2 _ (Finset.range (s ^ (i : ℕ))) (fun _ => 1) 1 (M ^ 2) zero_le_one ((Finset.card_range _).trans_le
        (((Nat.pow_le_pow_left s.2.le _).trans (Nat.pow_le_pow_right s.pos (Nat.le_of_lt_succ i.2))).trans
          Nat.lt_two_pow_self.le)) fun _ _ => v.map_one.le

def CoreArithmeticNs3006 (φ : ℕ → ℕ) : Prop := ∃ c, ∀ m, 0 < m → φ m ≤ c * m ^ c
theorem PolynomialRingsNs1260.poly_coeff_mem_of_mvpoly_lem {φ : ℕ → ℕ} : PolynomialRingsNs1260 φ → CoreArithmeticNs3006 φ := fun ⟨c, h⟩ => ⟨c + φ 1 + 1, fun m a => by
  obtain rfl | b := eq_or_ne m 1
  · rw [one_pow]; omega
  · exact ((h m (by omega)).trans (Nat.pow_le_pow_right a (by omega))).trans (Nat.le_mul_of_pos_left _ (by omega))⟩

theorem IsAbsMvpolyPolyEqZeroPred : MatrixLinearNs1846 := by
  have i := PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have k := PolynomialRingsNs1260.const
  have suppCoeffSumDef_2 := ((k 2).mul i).mul (((i.pow 2).add (k 2)).pow 2)
  have pM := ((k 2).mul i).add (k 3)
  have pp := (k 2).mul ((k 2).mul (((suppCoeffSumDef_2.add i).mul i).add (k 1)))
  obtain ⟨c, hc⟩ := (((pp.mul i).add (k 1)).add (((((k 2).mul ((pM.mul i).add (k 1))).mul ((pM.pow 3).mul
    ((pp.pow 2).add (k 2)))).mul (((((i.mul suppCoeffSumDef_2).mul (i.mul suppCoeffSumDef_2)).add ((i.mul suppCoeffSumDef_2).mul (((suppCoeffSumDef_2.add i).mul
      (((k 0).add ((i.mul (k (0 + 2))).add (k 2))).add (k 2))).add (k 2)))).add (k 1)).add ((i.mul suppCoeffSumDef_2).mul (suppCoeffSumDef_2.add i)))).mul
    (((k 2).add (pM.pow 2)).add (k 1)))).poly_coeff_mem_of_mvpoly_lem
  clear i k suppCoeffSumDef_2 pM pp
  refine ⟨c, fun K _ _ σ m C X g U PolynomialRingsNs994 mvpolyPolySuppDef_90 lo => ?_⟩
  have m0 := matrix_linear_lt_lem_4 C
  replace hc := hc m m0
  beta_reduce at hc
  have hr : 2 * (m * (m ^ 2 + 2)) ^ 2 ≤ m * (2 * m * (m ^ 2 + 2) ^ 2) := le_of_eq (by ring)
  have r2 := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hr
  generalize 2 * m * (m ^ 2 + 2) ^ 2 = n at *
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * ((n + m) * m + 1)) (by omega)
  have := Fact.mk p1
  obtain ⟨s, s1, s2⟩ := IsCoreArithmeticExistsPred526 C p (mvpolyPolySuppDef_90.mono (le_trans (add_le_add_left (Nat.mul_le_mul_right m core_arithmetic_ne_zero_lem_70) 1) (by omega)) subset_rfl)
  obtain ⟨e, e1, e2⟩ : ∃ e : ZMod p → ArtinGaloisStruct14 K 1, (∀ i, e i ∈ X ∧ e i 0 ≠ 0) ∧ ∀ i j, i ≠ j → MatrixLinearNs1202 C (e i) (e j) :=
    let e : ZMod p ≃ s := Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_coe, s1])
    ⟨fun i => e i, fun i => (s2 _ (e i).2).1, fun i j a => (s2 _ (e i).2).2 _ (e j).2
      (Subtype.coe_ne_coe.2 (e.injective.ne a))⟩
  have matrix_linear_eq_lem_9940 := fun i j a => (e2 i j a).matrix_det_sum_eq_lem (e1 i).2
  obtain ⟨a, b, d, matrixLinearDef_184, ad, IsMvpolyPolyCardExistsPred10⟩ := (Fintype.two_lt_card_iff (α := ZMod p)).1 (by rw [ZMod.card]; omega)
  have key : ∀ (u : GL (Fin 2) K) a d, a ≠ b → (u.1 *ᵥ e a) 0 = 0 → (u.1 *ᵥ e b) 0 = (u.1 *ᵥ e b) 1 → (u.1 *ᵥ e d) 1 = 0 →
      ∀ t ∈ X, t ≠ 0 → MatrixLinearNs1202 C t (e d) → logHeightFinrankDef_2 (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U := fun u a d matrixLinearDef_184 h1 h2 h3 t x t0 polynomial_rings_exists_of_coeff_lem_6 => by
    let q : Option (ZMod p) → ArtinGaloisStruct14 K 1 := fun o => o.elim t e
    have witt_subspace_eq_lem_336 : ∀ o, q o ∈ X ∧ q o ≠ 0 := by
      rintro (_ | i)
      exacts [⟨x, t0⟩, ⟨(e1 i).1, fun z => (e1 i).2 (congrFun z 0)⟩]
    choose c₀ α β hs using fun s : Fin (2 * m + 3) => split (m := m) (G := bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (u.map σ)⁻¹).F
      (bind₁ (fun i => map σ (C.ι i)) (∑ i : Fin 3, MvPolynomial.C (((s : ℕ) : ArtinGaloisStruct462) ^ (i : ℕ)) * (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g).F i))) (by
        simpa only [one_mul, mul_one, aeval_eq_bind₁] using ((IsHomogeneous.sum _ _ _ fun i _ => ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g).hom i).C_mul _).aeval _
          fun i => (C.hom.1 i).map σ).aeval _ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (u.map σ)⁻¹).hom)
    obtain ⟨L, _, _, j, τ, z, rfl, hz⟩ := ArtinGaloisStruct26 σ (Sum.elim c₀ (Sum.elim (Function.uncurry α) (Function.uncurry β)))
    have tb : ∀ o s, j (tensor_liouville_eq_lem_910 (fun s => z (.inl s)) (fun s l => z (.inr (.inl (s, l)))) (fun s l => z (.inr (.inr (s, l))))
        (fun o => τ ((u.1 *ᵥ q o) 0)) (fun o => τ ((u.1 *ᵥ q o) 1)) o s) =
        ∑ i : Fin 3, ((s : ℕ) : ArtinGaloisStruct462) ^ (i : ℕ) * (g.1 *ᵥ C.IsConvexMeasureExistsPred2 (j.comp τ ∘ q o)) i := fun o s => by
      have := hs s (j.comp τ ∘ (u.1 *ᵥ q o))
      rw [ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.matrix_linear_eq_lem_10858, show (u.map (j.comp τ))⁻¹.1 *ᵥ _ = j.comp τ ∘ q o by
        rw [show j.comp τ ∘ (u.1 *ᵥ q o) = (u.map (j.comp τ)).1 *ᵥ (j.comp τ ∘ q o) from
          funext ((j.comp τ).map_mulVec _ _), mulVec_mulVec, Units.inv_mul, one_mulVec], tot_deg_eq_lem_8, map_sum] at this
      simp only [tensor_liouville_eq_lem_910, map_mul, map_prod, map_add, show ∀ i, j (z i) = _ from congrFun hz, ← ArtinGaloisNs82.matrix_linear_eq_lem_10858 g]
      exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]; rfl)
    have V : ∀ f : Fin 3 ↪ Fin (2 * m + 3), ∃ V : GL (Fin 3) ArtinGaloisStruct462, ∀ y l,
        ∑ i : Fin 3, ((f l : ℕ) : ArtinGaloisStruct462) ^ (i : ℕ) * (g.1 *ᵥ y) i = (V.1 *ᵥ y) l := fun f =>
      ⟨.mkOfDetNeZero _ (det_vandermonde_ne_zero_iff.2 ((Nat.cast_injective.comp Fin.val_injective).comp f.injective)) * g,
        fun y l => by rw [Units.val_mul, ← mulVec_mulVec]; rfl⟩
    have D := fun (μ : MatrixLinearNs36 (Option (ZMod p)) (Fin (2 * m + 3))) x (w : μ.D x = 0) => ((j.map_det _).symm.trans
      (congrArg j w)).trans (map_zero j)
    rw [← log_height_eq_zero_lem_26 τ, show τ ∘ (u.1 *ᵥ t) = ![τ ((u.1 *ᵥ q none) 0), τ ((u.1 *ᵥ q none) 1)] from
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
    refine (matrix_linear_prop_of_matrix_lem (U := (2 + (2 * m + 3) ^ 2 + 1 : ℕ) * U) (κ := n + m) (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (by omega)) PolynomialRingsNs994) (by ring) hr r2 some ((ZMod.card p).symm ▸ p2.le) (pa := some a) (pb := some b)
      (pc := none) (pd := some d) ((congrArg τ h1).trans (map_zero τ)) (congrArg τ h2) ((congrArg τ h3).trans (map_zero τ))
      (fun o w w' => (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 u).polynomial_rings_ne_zero_lem_482 (witt_subspace_eq_lem_336 o).2 ((ArtinGaloisNs82.matrix_linear_eq_lem_10858 _ _).trans (funext (Fin.forall_fin_two.2
        ⟨(map_eq_zero τ).1 w', (map_eq_zero τ).1 w⟩)))) (fun o => ⟨fun w => ?_, (ArtinGaloisNs2890.X.log_height_finrank_le_lem_64 j _).symm.trans_le
          ((congrArg complexAnalyticDef (funext (tb o))).trans_le ?_)⟩) (fun f T => ?_) fun f o => ?_).trans ?_
    · obtain ⟨V, hV⟩ := V (Fin.castLEEmb (by omega))
      exact (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 V).polynomial_rings_ne_zero_lem_482 (matrix_linear_ne_zero_lem_574 C (witt_subspace_eq_lem_336 o).2) ((ArtinGaloisNs82.matrix_linear_eq_lem_10858 _ _).trans (funext fun l => by
        rw [← hV, ← tb, w]; exact map_zero j))
    · refine ((sum_le_lem_534 _ (ArtinGaloisNs82.matrix_linear_eq_lem_10858 g _ ▸ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g).polynomial_rings_ne_zero_lem_482 (matrix_linear_ne_zero_lem_574 C (witt_subspace_eq_lem_336 o).2))).trans
        (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) PolynomialRingsNs994) (lo _ (witt_subspace_eq_lem_336 o).1))).trans_eq ?_
      rw [Nat.cast_succ, add_one_mul]
    · obtain ⟨V, hV⟩ := V f
      refine (det_prod_exists_lem C n (t := fun i => j.comp τ ∘ e (T i)) (fun i l w => by
        simpa only [matrix_det_sum_eq_lem, map_sub, map_mul, Function.comp_apply] using (map_ne_zero (j.comp τ)).2 (matrix_linear_eq_lem_9940 _ _ (T.injective.ne w))) V).imp fun ρ h =>
        h.imp fun col h w => h (Eq.trans (congrArg det (Matrix.ext fun i l => ?_)) (D _ _ w))
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, map_prod, tb, hV]
      rfl
    · obtain ⟨V, hV⟩ := V f
      cases o
      on_goal 1 => have y := det_prod_ne_zero_of_lin_indep_lem polynomial_rings_exists_of_coeff_lem_6 V
      on_goal 2 => have y := det_prod_ne_zero_of_lin_indep_lem (e2 a b matrixLinearDef_184) V
      all_goals
        refine y.imp fun col h w => h (Eq.trans (congrArg det (Matrix.ext fun i l => ?_)) (D _ _ w))
        simp only [RingHom.mapMatrix_apply, map_apply, of_apply, map_prod, tb, hV]
        fin_cases i <;> rfl
    · rw [← mul_assoc, ZMod.card]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_cast
      refine le_trans ?_ ((le_of_add_le_right hc).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_left _ Module.finrank_pos) _)))
      unfold ex
      gcongr
  let u := fun a d (h : a ≠ d) (h' : b ≠ a) (h'' : b ≠ d) => GeneralLinearGroup.mkOfDetNeZero
    !![e a 1 * matrix_det_sum_eq_lem (e b) (e d), -e a 0 * matrix_det_sum_eq_lem (e b) (e d); e d 1 * matrix_det_sum_eq_lem (e b) (e a), -e d 0 * matrix_det_sum_eq_lem (e b) (e a)] (by
      convert mul_ne_zero (matrix_linear_eq_lem_9940 _ _ h) (mul_ne_zero (matrix_linear_eq_lem_9940 _ _ h') (matrix_linear_eq_lem_9940 _ _ h'')) using 1
      simp only [det_fin_two_of, matrix_det_sum_eq_lem]; ring)
  have hu : ∀ a d h h' h'' t, (u a d h h' h'').1 *ᵥ t = ![matrix_det_sum_eq_lem t (e a) * matrix_det_sum_eq_lem (e b) (e d), matrix_det_sum_eq_lem t (e d) * matrix_det_sum_eq_lem (e b) (e a)] :=
    fun a d h h' h'' t => by
      ext i
      fin_cases i <;> simp [u, mulVec, dotProduct, Fin.sum_univ_two, matrix_det_sum_eq_lem] <;> ring
  replace key := fun a d h h' h'' => key (u a d h h' h'') a d h'.symm (by simp [hu, matrix_det_sum_eq_lem, mul_comm])
    (by simp [hu, mul_comm]) (by simp [hu, matrix_det_sum_eq_lem, mul_comm])
  refine ⟨u a d ad matrixLinearDef_184.symm IsMvpolyPolyCardExistsPred10, fun t x => ?_⟩
  obtain rfl | t0 := eq_or_ne t 0
  · rw [mulVec_zero, finrank_lt_lem_86, log_height_eq_zero_lem_14]; positivity
  by_cases polynomial_rings_exists_of_coeff_lem_6 : MatrixLinearNs1202 C t (e d)
  · exact key a d ad matrixLinearDef_184.symm IsMvpolyPolyCardExistsPred10 t x t0 polynomial_rings_exists_of_coeff_lem_6
  refine le_trans (abelian_heights_exists_lem_170 fun i => .inr ⟨i.rev, .inl (by
    rw [hu a d ad matrixLinearDef_184.symm IsMvpolyPolyCardExistsPred10, hu d a ad.symm IsMvpolyPolyCardExistsPred10 matrixLinearDef_184.symm]; fin_cases i <;> rfl)⟩)
    (key d a ad.symm IsMvpolyPolyCardExistsPred10 matrixLinearDef_184.symm t x t0 ?_)
  obtain ⟨r, w⟩ := not_forall.1 (mt (LinearIndependent.pair_iff' (matrix_linear_ne_zero_lem_574 C t0)).2 polynomial_rings_exists_of_coeff_lem_6)
  refine (LinearIndependent.pair_iff' (matrix_linear_ne_zero_lem_574 C t0)).2 fun r' w' => (e2 a d ad).ne_zero 0 ?_
  change C.IsConvexMeasureExistsPred2 _ = 0
  rw [← w', (LinearIndependent.pair_iff.1 (e2 a d ad) (-r) r' (by rw [← w', ← not_not.1 w]; module)).2, zero_smul]
theorem matrix_linear_eq_lem_9204 : IsMatrixLinearEqPred1822 := fun _ => IsAbsMvpolyPolyEqZeroPred

end ArtinGaloisNs2890.T
