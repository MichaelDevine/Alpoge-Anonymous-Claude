import Proofs.PolynomialRings.HLogStruct6
import Proofs.ArtinGalois.ArtinGaloisNs2218ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs1874MatrixLinearNs1734

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)

variable {e Q μ : ℕ} {t x : Fin e → ℂ} {δ : Fin e → Derivation ℚ ℂ ℂ}
theorem matrix_linear_eq_lem_192 (d : Dual t δ) (E : IntermediateField (mvpolyPolyDef_32 t) ℂ) [FiniteDimensional (mvpolyPolyDef_32 t) E] (l : CoreArithmeticNs3740.IsArtinGaloisMemPred48 t δ μ E.toSubfield)
    {κ : Type} {y : κ → ℂ} (m : ∀ j, y j ∈ E) {f : ℂ} (r : ArtinGaloisNs2632 Q y f) :
    FiniteDimensional E E⟮f⟯ ∧ CoreArithmeticNs3740.IsArtinGaloisMemPred48 t δ (μ * Q.factorial) E⟮f⟯.toSubfield := by
  obtain ⟨R, abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := r
  obtain ⟨P, p1⟩ := (Polynomial.mem_lifts (f := algebraMap E ℂ) (R.map (eval y))).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, eval₂_mem (s := E) (f := RingHom.id ℂ) (fun μ _ =>
      E.algebraMap_mem ⟨_, le_sup_left (a := AlgebraicNumbers) ((r2 n).2 μ)⟩) m⟩, (Polynomial.coeff_map (eval y) n).symm⟩)
  have p2 := (Polynomial.natDegree_map (algebraMap E ℂ)).symm.trans (congrArg _ p1)
  have z : P ≠ 0 := fun o => abelianHeightsDef_526 (by rw [← p1, o, Polynomial.map_zero])
  have a : Polynomial.aeval f P = 0 := by rw [← Polynomial.eval_map_algebraMap, p1, Polynomial.eval_map, matrix_linear_le_lem_238]
  have i : IsIntegral E f := IsAlgebraic.isIntegral ⟨P, z, a⟩
  exact ⟨adjoin.finiteDimensional i, (ArtinGaloisNs2218.artin_galois_eq_lem_3146 e t δ d).2 E μ _ _ inferInstance (adjoin.finiteDimensional i) l (.inr
    (Nat.factorial_dvd_factorial ((adjoin.finrank i).trans_le ((Polynomial.natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero E f z a)).trans (p2.trans_le (Polynomial.natDegree_map_le.trans r1))))))⟩
theorem matrix_linear_le_lem_224 (d : Dual t δ) {r ν : ℕ} {b : Fin r → ℂ} {F : Subfield ℂ} (E : IntermediateField F ℂ) (hF : F = mvpolyPolyDef_32 t ⊔ .closure (.range b))
    (h : ∀ i, ArtinGaloisNs2632 Q t (b i)) (fd : FiniteDimensional F E) (g : IsGalois F E) (n : Module.finrank F E ∣ ν) : ∃ E' : IntermediateField (mvpolyPolyDef_32 t) ℂ,
      FiniteDimensional (mvpolyPolyDef_32 t) E' ∧ (∀ a ∈ E, a ∈ E') ∧ CoreArithmeticNs3740.IsArtinGaloisMemPred48 t δ (Q.factorial ^ r * ν) E'.toSubfield := by
  have k : ∀ s : Finset (Fin r), ∃ G : IntermediateField (mvpolyPolyDef_32 t) ℂ, FiniteDimensional (mvpolyPolyDef_32 t) G ∧ G.toSubfield ≤ F ∧
      (∀ p ∈ s, b p ∈ G) ∧ CoreArithmeticNs3740.IsArtinGaloisMemPred48 t δ (Q.factorial ^ s.card) G.toSubfield := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (⊥ : IntermediateField (mvpolyPolyDef_32 t) ℂ).toSubfield ≤ mvpolyPolyDef_32 t := fun _ v => (mem_bot.1 v).elim fun a y => y ▸ a.2
      exact ⟨⊥, inferInstance, this.trans (le_sup_left.trans hF.ge), nofun, fun O o f v => (ArtinGaloisNs2218.artin_galois_eq_lem_3146 e t δ d).1 O o f (this v)⟩
    | insert p s v ih =>
      obtain ⟨G, _, f1, f2, linear_recurrence_eq_lem_228⟩ := ih
      obtain ⟨_, l⟩ := matrix_linear_eq_lem_192 d G linear_recurrence_eq_lem_228 (fun j => G.algebraMap_mem ⟨t j, le_sup_right (a := AlgebraicNumbers) (Subfield.subset_closure ⟨j, rfl⟩)⟩) (h p)
      exact ⟨G⟮b p⟯.restrictScalars _, FiniteDimensional.trans (mvpolyPolyDef_32 t) G G⟮b p⟯, Subfield.closure_le.2
        (Set.union_subset (Set.range_subset_iff.2 fun a => f1 a.2) (Set.singleton_subset_iff.2 (hF.ge (le_sup_right (a := mvpolyPolyDef_32 t)
          (Subfield.subset_closure ⟨p, rfl⟩))))), (Finset.forall_mem_insert _ _ _).2 ⟨mem_adjoin_simple_self G _, fun p' v' =>
            G⟮b p⟯.algebraMap_mem ⟨_, f2 p' v'⟩⟩, by rw [Finset.card_insert_of_notMem v, pow_succ]; exact l⟩
  obtain ⟨G, fg, f1, f2, linear_recurrence_eq_lem_228⟩ := k Finset.univ
  obtain rfl : G.toSubfield = F := f1.antisymm (hF.trans_le (sup_le (fun a v => G.algebraMap_mem ⟨a, v⟩)
    (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p => f2 p (Finset.mem_univ p)))))
  rw [Finset.card_fin] at linear_recurrence_eq_lem_228
  have tr : ∀ E : IntermediateField G ℂ, FiniteDimensional G E → FiniteDimensional (mvpolyPolyDef_32 t) (E.restrictScalars (mvpolyPolyDef_32 t)) := fun E _ =>
    FiniteDimensional.trans (mvpolyPolyDef_32 t) G E
  exact ⟨_, tr E fd, fun _ => id, (ArtinGaloisNs2218.artin_galois_eq_lem_3146 e t δ d).2 G _ _ E fg fd linear_recurrence_eq_lem_228 (.inl ⟨g, n⟩)⟩
theorem matrix_linear_eq_zero_of_det_lem (d : Derivation ℚ ℂ ℂ) (K : Subfield ℂ) (h : ∀ a ∈ K, d a = 0) {r : ℂ} (a : IsAlgebraic K r) : d r = 0 := by
  have := (Derivation.mk' (R := K) ⟨⟨d, map_add d⟩, fun c z => (d.leibniz c z).trans (by rw [h _ c.2, smul_zero, add_zero]; rfl)⟩
    d.leibniz).comp_aeval_eq r (minpoly K r)
  rw [minpoly.aeval, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.resolve_left ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K r))
theorem det_eq_lem_342 {q : Fin e → MvPolynomial (Fin e) MvpolyPolyStruct30} (h : ∀ j, complexAnalyticDef_58 x (q j) ≠ 0 ∧ ∀ i, j < i → (q j).degreeOf i = 0) {f} (r : IsPolynomialRingsEqZeroPred q x f) :
    ∃ ε : ℤ, |ε| ≤ 1 ∧ (Matrix.of fun i j => δ i (x j)).det = ε * ((∏ j, f j) * matrixDef_2 δ f) := by
  have linear_recurrence_eq_lem_96 : ∀ j, f j ≠ 0 := fun j z => (h j).1 (by simpa [z] using r j)
  rw [matrixDef_2, ← Matrix.det_mul_row]
  simp only [Matrix.of_apply, mul_div_cancel₀ _ (linear_recurrence_eq_lem_96 _)]
  generalize hM : (Matrix.of fun i j => δ i (x j)) = M
  rcases eq_or_ne M.det 0 with z | z
  · exact ⟨0, by simp, by simp [z]⟩
  have k : ∀ k j, j ≤ k → (M⁻¹ * Matrix.of fun i j => δ i (f j)) k j = -(1 : Matrix _ _ ℂ) k j := fun k j l => by
    have s : ∀ a, (∑ i, M⁻¹ k i • δ i) a = ∑ i, M⁻¹ k i * δ i a := fun a =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := ℂ) (M := ℂ)) _ _) a).trans (Finset.sum_apply _ _ _)
    have s' : ∀ i, (∑ i, M⁻¹ k i • δ i) (x i) = (1 : Matrix _ _ ℂ) k i := fun i => by
      rw [s, ← M.nonsing_inv_mul z.isUnit, Matrix.mul_apply, ← hM]; rfl
    refine (s _).symm.trans ?_
    generalize ∑ i, M⁻¹ k i • δ i = d at s'
    let K : Subfield ℂ :=
      { d.toLinearMap.toAddMonoidHom.ker with
        one_mem' := d.map_one_eq_zero
        mul_mem' := fun {a b} (u : d a = 0) (v : d b = 0) => show d _ = 0 by rw [d.leibniz, u, v, smul_zero, smul_zero, add_zero]
        inv_mem' := fun a (u : d a = 0) => show d _ = 0 by rw [d.leibniz_inv, u, smul_zero] }
    let P : Polynomial K := eval₂ (Polynomial.C.comp (MvpolyPolyStruct30.subtype.codRestrict K fun c => matrix_linear_eq_zero_of_det_lem d K (fun _ => id)
      (IsIntegral.tower_top (R := ℤ) c.2).isAlgebraic)) (fun i => if v : i < j then .C ⟨x i, (s' i).trans
        (Matrix.one_apply_ne (v.trans_le l).ne')⟩ else .X) (q j)
    have p : ∀ a, Polynomial.aeval (x j + a) P = complexAnalyticDef_58 (x + Pi.single j a) (q j) := fun a =>
      (eval₂_comp_left (Polynomial.aeval (x j + a) : Polynomial K →ₐ[K] ℂ).toRingHom _ _ _).trans (eval₂Hom_congr'
        (RingHom.ext fun c => Polynomial.aeval_C _ _) (fun i v _ => by
          rcases (not_lt.1 fun y => mem_vars_iff_degreeOf_ne_zero.1 v ((h j).2 i y)).eq_or_lt with rfl | y
          · simp
          · simp [y, y.ne]; rfl) rfl)
    have := matrix_linear_eq_zero_of_det_lem d K (fun _ => id) ⟨P, fun y => (h j).1 (by simpa [y] using (p 0).symm), (p _).trans (r j)⟩
    rwa [map_add, s', add_comm, add_eq_zero_iff_eq_neg] at this
  have := Matrix.det_of_upperTriangular (M := M⁻¹ * Matrix.of fun i j => δ i (f j)) fun i j (l : j < i) => by
    rw [k i j l.le, Matrix.one_apply_ne l.ne', neg_zero]
  simp only [k _ _ le_rfl, Matrix.one_apply_eq, Fin.prod_const, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    inv_mul_eq_iff_eq_mul₀ z] at this
  exact ⟨(-1) ^ e, by simp, by rw [this]; push_cast; rw [mul_left_comm, ← mul_pow]; simp⟩
theorem convexMeasureDef_102 {ι : Type} (s : Finset ι) {a : ι → ℂ} {L N : ℕ} {C : ℝ} (n : s.card ≤ N) (h : ∀ i ∈ s, ConvexMeasureNs2124 t (L * N) C (a i))
    (σ : ℂ ≃+* ℂ) : ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧ ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ AlgebraicNumbers, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S →
      ∀ i ∈ s, ‖φ (a i)‖ ≤ C := by
  choose! S s1 s2 using fun i m => h i m σ
  refine ⟨⋃ i ∈ s, S i, ?_, fun φ u v w i m => s2 i m φ u v fun y => w (Set.mem_biUnion m y)⟩
  rcases s.eq_empty_or_nonempty with rfl | o
  · simp
  obtain ⟨i, m, l⟩ := s.exists_max_image (fun i => volume (S i)) o
  refine le_trans ?_ (s1 i m)
  rw [Nat.cast_mul, mul_assoc]
  gcongr
  refine (measure_biUnion_finset_le s S).trans ((Finset.sum_le_card_nsmul _ _ _ l).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

theorem convexMeasureDef_606 (ld : IsDiffOnDiffDerivExistsPred) (tb : IsMvpolyPolyTotDegExistsPred18) : CoeffSumStruct2 := fun e => by
  classical
  obtain ⟨c₁, ar⟩ := PolynomialRingsNs132.artin_galois_le_lem_16 ld tb e
  obtain ⟨c₂, rk⟩ := MatrixLinearNs1874.matrix_linear_eq_lem_4214 e
  obtain ⟨c, hc⟩ := ((CoreArithmeticNs226.const e.factorial).mul ((((((CoreArithmeticNs226.polynomial_rings_eq_lem_6.add (.const 2)).pow c₂).add ((CoreArithmeticNs226.const 2).mul ((CoreArithmeticNs226.const e).mul
    ((CoreArithmeticNs226.const e).mul .polynomial_rings_eq_lem_6)))).add (.const 2)).pow c₁).pow e)).exists
  refine ⟨c, fun n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd convexMeasureDef_662 val_iff_lem_160 h₀ matrixLinearDef_900 => ?_⟩
  obtain ⟨E, _, m, l⟩ := matrix_linear_le_lem_224 d E₀ hF hb fd convexMeasureDef_662 val_iff_lem_160
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (mvpolyPolyDef_12 j (q j)).map (complexAnalyticDef_58 x) ≠ 0 := fun j y => (h j).2.1 ((poly_coeff_nat_deg_le_lem_32 _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have IsMvpolyPolyCoeffNeZeroPred : ∀ j f, ((mvpolyPolyDef_12 j (q j)).map (complexAnalyticDef_58 x)).eval f = 0 → ArtinGaloisNs2632 Q x f := fun j f =>
    polynomial_rings_eq_lem_2100 (z j) (witt_subspace_mem_lem_628.1.trans (h j).1) fun n => (witt_subspace_mem_lem_628.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := matrixLinearDef_900.1 O
    obtain ⟨ε, -, y⟩ := det_eq_lem_342 (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (matrix_linear_eq_lem_192 d E l (fun j => m _ (h₀ j).1)
        (IsMvpolyPolyCoeffNeZeroPred j _ ((coeff_lt_lem_54 _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, matrixDef_2]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((mvpolyPolyDef_12 j (q j)).map (complexAnalyticDef_58 x)).roots.toFinset
  refine (convexMeasureDef_102 (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (witt_subspace_mem_lem_628.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => convex_measure_le_lem_1734 (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      convex_measure_le_lem_1734 (IsMvpolyPolyCoeffNeZeroPred j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := matrixLinearDef_900.2 φ
  obtain ⟨ε, e1, y⟩ := det_eq_lem_342 (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((coeff_lt_lem_54 _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * matrixDef_2 δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * matrixDef_2 δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have witt_subspace_eq_lem_336 : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr

end PureShimura.PolynomialRingsNs1568.H.Y
