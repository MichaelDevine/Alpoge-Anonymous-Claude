import Proofs.ArtinGalois.HMatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.CombinatoricsGraphNs126
open Polynomial MatrixLinearNs2372.CurveReduction

theorem measurableDef_6 {κ : Type} [Fintype κ] {w : κ → ℕ} (hw : Function.Injective w) {Y : ℕ} (hY : ∀ i, w i ≤ Y) (s : Finset (κ → ℂ))
    (hs : s.card ≤ Y) : ∃ a : Fin (Y * Y + 1), ∀ v ∈ s, ∑ i, ((a : ℕ) : ℂ) ^ w i * v i = 0 → v = 0 := by
  classical
  by_contra! h
  let q := fun v : κ → ℂ => ∑ i, monomial (w i) (v i)
  have h1 : ∀ v i, (q v).coeff (w i) = v i := fun v i => by simp [q, coeff_monomial, hw.eq_iff]
  have h2 : (∏ v ∈ s.erase 0, q v).natDegree ≤ Y * Y := (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ Y fun v _ =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (hY i)).trans
      (Nat.mul_le_mul_right Y (Finset.card_erase_le.trans hs)))
  have h3 : ∏ v ∈ s.erase 0, q v = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun a : Fin (Y * Y + 1) => ((a : ℕ) : ℂ))
    (Nat.cast_injective.comp Fin.val_injective) (fun a => by
      obtain ⟨v, v1, v2, v3⟩ := h a
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨v3, v1⟩) (by simpa [q, eval_finset_sum, mul_comm] using v2)) (by simpa using Nat.lt_succ_of_le h2)
  obtain ⟨v, v1, v2⟩ := Finset.prod_eq_zero_iff.1 h3
  exact (Finset.mem_erase.1 v1).1 (funext fun i => (h1 v i).symm.trans (by rw [v2, coeff_zero]; rfl))
theorem core_arithmetic_eq_lem_12598 {Y : ℕ} (h : 2 ≤ Y) : (Y : ℝ) + 2 ≤ 2 ^ Y := by
  induction Y, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
theorem core_arithmetic_le_lem_4040 {Y m j : ℕ} (h : 2 ≤ Y) (a : Fin (Y * Y + 1)) (hj : j ≤ Y) (hm : m ≤ Y) :
    ((a : ℕ) : ℝ) ^ j ≤ (2 ^ Y) ^ (2 * Y) ∧ (m : ℝ) * ((2 ^ Y) ^ (2 * Y) * 2 ^ Y) ≤ (2 ^ Y) ^ (2 * Y + 2) := by
  have h1 := core_arithmetic_eq_lem_12598 h
  have h2 : ((a : ℕ) : ℝ) ≤ Y * Y := by exact_mod_cast Nat.le_of_lt_succ a.2
  have h3 : (m : ℝ) ≤ Y := by exact_mod_cast hm
  have h4 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  generalize (2 : ℝ) ^ Y = u at h1
  refine ⟨(pow_le_pow_left₀ (by positivity) (show _ ≤ u ^ 2 by nlinarith) j).trans ?_, ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · rw [pow_succ' u (2 * Y + 1), pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
theorem prod_le_lem {s : Multiset ℝ} {V : ℝ} {Y : ℕ} (h : ∀ x ∈ s, 0 ≤ x ∧ x ≤ V) (hs : s.card ≤ Y) (hV : 1 ≤ V) : s.prod ≤ V ^ Y := by
  refine le_trans ?_ (pow_le_pow_right₀ hV hs)
  simpa using Multiset.prod_map_le_prod_map₀ (s := s) id (fun _ => V) (fun x hx => (h x hx).1) fun x hx => (h x hx).2
def MvpolyPolyCardStruct42 (n c : ℕ) : Prop := ∀ (κ : Type) [Fintype κ] (P : κ → MvPolynomial (Fin n) ℤ) (Y : ℕ), 2 ≤ Y → Fintype.card κ ≤ Y →
  (∀ i, MatrixLinearNs1270 (P i) Y (2 ^ Y)) → (∀ t : Fin n → ℂ, ∃ i, MvPolynomial.aeval t (P i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
    ∀ (F : Type) [Field F] (t : Fin n → F), (∀ i, MvPolynomial.aeval t (P i) = 0) → (N : F) = 0
theorem ArtinGaloisStruct12 : MvpolyPolyCardStruct42 0 1 := fun κ _ P Y _ _ h1 h2 => by
  obtain ⟨i, hi⟩ := h2 0
  obtain ⟨m, hm⟩ := MvPolynomial.C_surjective (Fin 0) (P i)
  have := h1 i 0 1 le_rfl (by simp)
  rw [← hm] at hi this
  refine ⟨m.natAbs, Int.natAbs_pos.2 (by simpa using hi), ?_, fun F _ t h => ?_⟩
  · rw [pow_one, ← Nat.cast_le (α := ℝ), Nat.cast_natAbs]
    simpa using this
  · have := h i
    rw [← hm] at this
    rw [Nat.cast_natAbs]
    rcases abs_choice m with e | e <;> simpa [e] using this
theorem matrix_linear_eq_lem_192 {n c : ℕ} (ih : MvpolyPolyCardStruct42 n c) : MvpolyPolyCardStruct42 (n + 1) (7 * c + 2) := fun κ _ P Y hY hκ h1 h2 => by
  classical
  obtain ⟨i₀, hi⟩ := h2 0
  obtain ⟨e, N, MatrixLinearNs996, e1, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := CoreArithmeticNs186.wittSubspaceDef_454 _ (P i₀) fun h => hi (by rw [h, map_zero])
  have dg : ∀ {G : MvPolynomial (Fin (n + 1)) ℤ} {B}, MatrixLinearNs1270 G Y B → G.totalDegree ≤ Y := fun h => (ArtinGaloisNs678.submoduleAbsDef_2 _ _ _ _ h).1
  have u1 := core_arithmetic_eq_lem_12598 hY
  have IsPolynomialRingsExistsPred146 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have abelianHeightsDef_260 : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let G := fun a : Fin (Y * Y + 1) => ∑ i, MvPolynomial.C ((a : ℕ) ^ w i : ℤ) * P i
  have CoreArithmeticNs3954 : ∀ a, MatrixLinearNs1270 (G a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (MatrixLinearNs1270.core_arithmetic_prop_lem_8 _ fun i _ => ((MatrixLinearNs1270.C _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (core_arithmetic_le_lem_4040 hY a (abelianHeightsDef_260 i) hκ).1) (by positivity))).mono le_rfl (core_arithmetic_le_lem_4040 hY a le_rfl hκ).2
  let sh : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] (MvPolynomial (Fin (n + 1)) ℤ)[X] :=
    MvPolynomial.aeval fun i => C (.X i) + C (.C (e i : ℤ)) * X
  have s1 : ∀ (F : Type) [Field F] (x : Fin (n + 1) → F) (r : F) g, ((sh g).map (mvpolyPolyDef_146 x)).eval r =
      MvPolynomial.aeval (fun i => x i + e i * r) g := fun F _ x r => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := ((evalRingHom r).comp (mapRingHom (mvpolyPolyDef_146 x))).comp sh.toRingHom) (g := mvpolyPolyDef_146 fun i => x i + e i * r) (by simp) (by simp [sh, mvpolyPolyDef_146]))
  have s2 : ∀ x : Fin (n + 1) → ℂ, ∀ g, ((sh g).map (mvpolyPolyDef_146 x)).natDegree ≤ g.totalDegree := fun x g => by
    have : (sh g).map (mvpolyPolyDef_146 x) = MvPolynomial.aeval (fun i => C (e i : ℂ) * X + C (x i)) (g.map (Int.castRingHom ℂ)) :=
      Polynomial.funext fun r => by
        rw [s1, ← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
        simp [add_comm]
    rw [this]
    exact (MvPolynomial.aeval_natDegree_le _ (Finset.sup_mono (MvPolynomial.support_map_subset _ g)) _
      fun i => natDegree_linear_le).trans_eq (mul_one _)
  let R := fun a => MvPolynomial.aeval (R := ℤ) (Fin.cons 0 MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℤ)
    (resultant (sh (P i₀)) (sh (G a)) (P i₀).totalDegree Y)
  have ArtinGaloisNs1956 : ∀ (F : Type) [Field F] (x : Fin n → F) a, MvPolynomial.aeval x (R a) =
      mvpolyPolyDef_146 (Fin.cons 0 x) (resultant (sh (P i₀)) (sh (G a)) (P i₀).totalDegree Y) := fun F _ x a => by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun y => MvPolynomial.aeval y _) (funext (Fin.cases (by simp) fun i => by simp))
  have f1 : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (mvpolyPolyDef_146 x)).coeff (P i₀).totalDegree = N := fun x => by
    rw [coeff_map, core_arithmetic_exists_lem_182]; simp [mvpolyPolyDef_146]
  have f2 : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (mvpolyPolyDef_146 x)).natDegree = (P i₀).totalDegree := fun x =>
    natDegree_eq_of_le_of_coeff_ne_zero (s2 x _) (by rw [f1]; exact_mod_cast MatrixLinearNs996)
  have linear_recurrence_eq_lem_228 : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (mvpolyPolyDef_146 x)).roots.card ≤ Y := fun x =>
    (card_roots' _).trans ((f2 x).trans_le (dg (h1 i₀)))
  have ArtinGaloisNs2232 : ∀ (x : Fin n → ℂ) a, MvPolynomial.aeval x (R a) = N ^ Y * (((sh (P i₀)).map (mvpolyPolyDef_146 (Fin.cons 0 x))).roots.map
      fun r => MvPolynomial.aeval (fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r) (G a)).prod := fun x a => by
    rw [ArtinGaloisNs1956, ← resultant_map_map, ← f2 (Fin.cons 0 x), resultant_eq_prod_eval _ _ _ ((s2 _ _).trans (dg (CoreArithmeticNs3954 a)))
      (IsAlgClosed.splits _), leadingCoeff, f2, f1]
    simp only [← s1]
  have WittSubspaceNs1172 : ∀ k, MatrixLinearNs1270 ((sh (P i₀)).coeff k) Y ((2 ^ Y) ^ (Y + 1)) := fun k => (matrix_linear_ne_zero_lem_334 _ _ (h1 i₀) k).mono le_rfl (by
    rw [pow_succ]; gcongr)
  have ArtinGaloisNs1226 : ∀ a, MatrixLinearNs1270 (R a) (Y ^ 7) (2 ^ Y ^ 7) := fun a x ρ r1 r2 => by
    have x1 : ∀ i, ‖(Fin.cons 0 x : Fin (n + 1) → ℂ) i‖ ≤ ρ := Fin.cases (by simpa using zero_le_one.trans r1) r2
    have n1 : ‖(N : ℂ)‖ ≤ (2 ^ Y) ^ (Y + 1) := by
      have := WittSubspaceNs1172 (P i₀).totalDegree 0 1 le_rfl (by simp)
      rw [core_arithmetic_exists_lem_182] at this
      simpa using this
    have polynomial_rings_not_lem_24 : 1 ≤ ‖(N : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs MatrixLinearNs996
    have matrix_linear_le_lem_238 : ρ ≤ ρ ^ Y := le_self_pow₀ r1 (by omega)
    have core_arithmetic_eq_lem_20322 : ∀ j, (1 : ℝ) ≤ (2 ^ Y) ^ j := fun j => one_le_pow₀ (by linarith)
    have v1 : (1 : ℝ) ≤ (2 ^ Y) ^ (Y + 3) * ρ ^ Y := one_le_mul_of_one_le_of_one_le (core_arithmetic_eq_lem_20322 _) (r1.trans matrix_linear_le_lem_238)
    rw [ArtinGaloisNs2232, norm_mul, norm_pow]
    generalize (Fin.cons 0 x : Fin (n + 1) → ℂ) = y at x1
    have IsMvpolyPolyCoeffNeZeroPred : ∀ r ∈ ((sh (P i₀)).map (mvpolyPolyDef_146 y)).roots, ‖r‖ ≤ (2 ^ Y) ^ (Y + 2) * ρ ^ Y := fun r hr => by
      have e0 := (isRoot_of_mem_roots hr).eq_zero
      rw [eval_eq_sum_range, f2, Finset.sum_range_succ, f1] at e0
      refine (coeff_nat_deg_le_of_poly_lem_54 (c := fun k => ((sh (P i₀)).map (mvpolyPolyDef_146 y)).coeff k / N) (n := (P i₀).totalDegree) (core_arithmetic_eq_lem_20322 (Y + 1)) (r1.trans matrix_linear_le_lem_238) ?_
        fun k hk => ?_).trans ?_
      · have : (N : ℂ) ≠ 0 := by exact_mod_cast MatrixLinearNs996
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        rw [div_add' _ _ _ this, mul_comm, e0, zero_div]
      · rw [norm_div, coeff_map]
        exact (div_le_self (norm_nonneg _) polynomial_rings_not_lem_24).trans ((WittSubspaceNs1172 k y ρ r1 x1).trans
          (mul_le_mul_of_nonneg_left (le_self_pow₀ (r1.trans matrix_linear_le_lem_238) (by omega)) (by positivity)))
      · have : ((P i₀).totalDegree : ℝ) ≤ Y := by exact_mod_cast dg (h1 i₀)
        rw [pow_succ' _ (Y + 1)]
        gcongr
        linarith
    have pt : ∀ r ∈ ((sh (P i₀)).map (mvpolyPolyDef_146 y)).roots, ∀ i, ‖y i + e i * r‖ ≤ (2 ^ Y) ^ (Y + 3) * ρ ^ Y := fun r hr i => by
      have a1 : (e i : ℝ) ≤ Y + 1 := by exact_mod_cast (e1 i).2.trans (Nat.succ_le_succ (dg (h1 i₀)))
      have a2 := ((x1 i).trans matrix_linear_le_lem_238).trans (le_mul_of_one_le_left (by positivity) (core_arithmetic_eq_lem_20322 (Y + 2)))
      have a3 := mul_le_mul a1 (IsMvpolyPolyCoeffNeZeroPred r hr) (norm_nonneg _) (by positivity)
      have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_right u1 ((norm_nonneg _).trans a2)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, pow_succ' _ (Y + 2), mul_assoc]
      linarith
    refine artin_galois_le_lem_50 (B := 2 ^ (Y * ((Y + 1) * Y + (2 * Y + 2) * Y + (Y + 3) * Y * Y))) (D := Y * Y * Y) (by positivity)
      ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) n1 Y) (((show ‖_‖ = _ from map_multiset_prod (normHom (α := ℂ)) _).le.trans
        (prod_le_lem (V := (2 ^ Y) ^ (2 * Y + 2) * ((2 ^ Y) ^ (Y + 3) * ρ ^ Y) ^ Y) (Y := Y) ?_
          (by simpa using linear_recurrence_eq_lem_228 y) (one_le_mul_of_one_le_of_one_le (core_arithmetic_eq_lem_20322 _) (one_le_pow₀ v1)))))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)) r1 ?_ (pow_le_pow_right₀ one_le_two ?_)
    · simp only [Multiset.forall_mem_map_iff, normHom_apply]
      exact fun r hr => ⟨norm_nonneg _, CoreArithmeticNs3954 a _ _ v1 (pt r hr)⟩
    · exact (pow_three' Y).ge.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
      ring_nf
      omega
  obtain ⟨N', n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := ih _ R (Y ^ 7) (hY.trans (Nat.le_self_pow (by norm_num) Y)) (by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    rw [Fintype.card_fin]
    ring_nf
    omega) ArtinGaloisNs1226 fun x => by
      obtain ⟨a, ha⟩ := measurableDef_6 (Fin.val_injective.comp (Fintype.equivFin κ).injective) abelianHeightsDef_260
        (((sh (P i₀)).map (mvpolyPolyDef_146 (Fin.cons 0 x))).roots.toFinset.image fun r j =>
          MvPolynomial.aeval (fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r) (P j))
        (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (linear_recurrence_eq_lem_228 _)))
      refine ⟨a, ?_⟩
      rw [ArtinGaloisNs2232]
      refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast MatrixLinearNs996)) (Multiset.prod_ne_zero fun h => ?_)
      obtain ⟨r, hr, h⟩ := Multiset.mem_map.1 h
      obtain ⟨j, hj⟩ := h2 fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r
      exact hj (congrFun (ha _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 hr)) (by simpa [G] using h)) j)
  refine ⟨e 0 * N', Nat.mul_pos (e1 0).1 n1, ?_, fun F _ t ht => ?_⟩
  · have a1 : e 0 ≤ 2 ^ Y := (e1 0).2.trans ((Nat.succ_le_succ (dg (h1 i₀))).trans Nat.lt_two_pow_self)
    refine (Nat.mul_le_mul a1 polynomial_rings_not_lem_24).trans ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right two_pos ?_))
    have := Nat.one_le_pow (7 * c) Y (by omega)
    rw [← pow_mul, pow_add]
    nlinarith [Nat.mul_le_mul this hY, Nat.mul_le_mul (Nat.mul_le_mul this hY) hY]
  · rw [Nat.cast_mul, mul_eq_zero, or_iff_not_imp_left]
    refine fun e0 => convexMeasureDef_106 F (fun i => t i.succ - e i.succ * (t 0 / e 0)) fun a => ?_
    have witt_subspace_eq_lem_2272 : (sh (G a)).natDegree ≤ Y := natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
      MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (MvPolynomial.funext fun x => by
        have := coeff_eq_zero_of_natDegree_lt (((s2 x _).trans (dg (CoreArithmeticNs3954 a))).trans_lt hk)
        rw [coeff_map] at this
        rw [map_zero, map_zero, MvPolynomial.eval_map, ← this]
        rfl)
    obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (sh (P i₀)) (sh (G a)) witt_subspace_eq_lem_336.le witt_subspace_eq_lem_2272 (Or.inr (by omega))
    have := congrArg (fun f => (f.map (mvpolyPolyDef_146 (Fin.cons 0 fun i => t i.succ - e i.succ * (t 0 / e 0)))).eval (t 0 / e 0)) h
    have e2 : (fun i => (Fin.cons 0 fun i => t i.succ - e i.succ * (t 0 / e 0) : Fin (n + 1) → F) i + e i * (t 0 / e 0)) = t :=
      funext (Fin.cases (by simp [mul_div_cancel₀ _ e0]) fun i => by simp)
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, s1, e2, map_C, eval_C] at this
    rw [ArtinGaloisNs1956, ← this]
    simp [G, ht]
theorem combinatorics_graph_exists_lem_368 (n : ℕ) : ∃ c, MvpolyPolyCardStruct42 n c := Nat.rec ⟨1, ArtinGaloisStruct12⟩ (fun _ ⟨_, h⟩ => ⟨_, matrix_linear_eq_lem_192 h⟩) n

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : IsAbsNeZeroPred40 := fun n => (combinatorics_graph_exists_lem_368 n).elim fun c h => ⟨5 * c, fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x)
  haveI : FiniteDimensional (CoreArithmeticNs98 T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have h_step_hyp_17430 : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have abelianHeightsDef_260 : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have core_arithmetic_le_lem_1694 : ∀ a, CoreArithmeticNs1650 T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (CoreArithmeticNs1650.core_arithmetic_prop_lem_8 _ fun i _ => ((CoreArithmeticNs1650.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (core_arithmetic_le_lem_4040 hY a (abelianHeightsDef_260 i) hκ).1) (by positivity))).mono le_rfl (core_arithmetic_le_lem_4040 hY a le_rfl hκ).2
  have y2 : ∀ a, deg_ne_lem T (y a) ≤ Y := fun a => by
    haveI : Module.Free (CoreArithmeticNs98 T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (h_step_hyp_17430 i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have h_val_hyp_172 : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * val φ (v i) := fun F _ A φ v core_arithmetic_eq_lem_15176 a => by
    rw [sum_mem_lem_4 φ _ fun i _ => mul_mem (natCast_mem _ _) (core_arithmetic_eq_lem_15176 i)]
    exact Finset.sum_congr rfl fun i _ => by rw [artin_galois_mem_lem_24 φ (natCast_mem _ _) (core_arithmetic_eq_lem_15176 i), sum_mem_lem, Nat.cast_pow]
  choose p p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 using fun a => CoreArithmeticNs186.core_arithmetic_eq_lem_106 _ L T hT (y a) (core_arithmetic_le_lem_1694 a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, MatrixLinearNs1270 ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (matrix_linear_le_lem_512 a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (core_arithmetic_le_lem_1694 a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have matrix_linear_eq_lem_12938 : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := measurableDef_6 (Fin.val_injective.comp (Fintype.equivFin κ).injective) abelianHeightsDef_260
      (Finset.univ.image fun (ι : E →ₐ[CoreArithmeticNs98 T] L) i => val φ (ι ⟨x i, h_step_hyp_17430 i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (CoreArithmeticNs98 T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 _ L T hT ℂ).2 φ ((p a).map (mvpolyPolyDef_146 T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show val φ (mvpolyPolyDef_146 T _) = _ from mvpoly_poly_mem_lem_304 φ (artin_galois_mem_lem_198 T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := polynomial_rings_eq_of_card_nat_deg_lem (K := CoreArithmeticNs98 T) (y a)
    rw [core_arithmetic_ne_zero_lem_70, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ mvpolyPolyDef_588 T) => abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((artin_galois_eq_lem_2930 _ (h1 i).artin_galois_le_lem_2152).trans (artin_galois_eq_lem_2930 φ (g1 _ (h1 i).artin_galois_le_lem_2152)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (h_val_hyp_172 ℂ _ φ _ (fun i => g1 _ (h1 i).artin_galois_le_lem_2152) a).symm.trans r2
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 matrix_linear_eq_lem_12938
  refine ⟨N, n1, pow_mul Y 5 c ▸ polynomial_rings_not_lem_24, fun 𝔪 h_step_hyp_60104 hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (polynomial_rings_mem_of_mvpoly_poly_lem_112 T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have polynomial_rings_eq_lem_7434 : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (polynomial_rings_mem_of_mvpoly_poly_lem_112 T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (polynomial_rings_eq_lem_7434 _).1 ((map_natCast ψ N).trans (convexMeasureDef_106 _ (fun i => val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (mvpolyPolyDef_146 T) (y a) = 0 := by rw [← eval_map, core_arithmetic_ne_zero_lem_70, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, mvpolyPolyDef_146 T ((p a).coeff k) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := fun k => artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_346 T) _
  have matrix_linear_eq_lem_9940 : val ψ (y a) = 0 := (h_val_hyp_172 _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [artin_galois_eq_lem_2930 ψ (h1 i).1, (polynomial_rings_eq_lem_7434 _).2 (hx i _), mul_zero])
  have matrix_linear_eq_lem_662 := congrArg (val ψ) e1
  rw [eval₂_eq_sum_range, sum_mem_lem_4 ψ _ fun k _ => mul_mem (e2 k) (pow_mem (core_arithmetic_le_lem_1694 a).1 k), Finset.sum_range_succ'] at matrix_linear_eq_lem_662
  simp only [artin_galois_mem_lem_24 ψ (e2 _) (pow_mem (core_arithmetic_le_lem_1694 a).1 _), artin_galois_eq_zero_lem_8 ψ (core_arithmetic_le_lem_1694 a).1, matrix_linear_eq_lem_9940] at matrix_linear_eq_lem_662
  rw [← mvpoly_poly_mem_lem_304 ψ (artin_galois_mem_lem_346 T)]
  simpa using matrix_linear_eq_lem_662⟩

end PureShimura.H.CombinatoricsGraphNs126
