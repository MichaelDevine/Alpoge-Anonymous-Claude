import Proofs.ArtinGalois.PolynomialRingsNs1370ComplexAnalyticNs108
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight WittSubspaceNs70 valDef_34 Over)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 IsPolynomialRingsExistsPred112 MatrixLinearNs98)
noncomputable section
variable {ι τ : Type}

theorem mvpoly_poly_eq_lem_790 {k : Type} [Field k] {k₀ : Subfield k} {P : MvPolynomial τ k} (h : ArtinGaloisNs846 k₀ P) :
    ∃ P₀ : MvPolynomial τ k₀, map k₀.subtype P₀ = P :=
  ⟨∑ α ∈ P.support, monomial α ⟨_, h α⟩, by rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm⟩
theorem polynomial_rings_eq_lem_574 {k : Type} [Field k] [IsAlgClosed k] {k₀ : Subfield k} (h : ArtinGaloisNs1262 k₀) : IsAlgClosed k₀ :=
  .of_exists_root _ fun p m i => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k p (Polynomial.degree_pos_of_irreducible i).ne'
    exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ k).injective
      ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩
theorem val_le_of_mvpoly_poly_lem_18 {R Ω : Type} [CommRing R] [Field Ω] (O : ValuationSubring Ω) (ρ : R →+* Ω) {A : MvPolynomial τ R} {M : ℕ}
    (h : A.IsHomogeneous M) {y : τ → Ω} {a b : O.ValueGroup} (ha : ∀ α ∈ A.support, O.valuation (ρ (A.coeff α)) ≤ a)
    (hb : ∀ i, O.valuation (y i) ≤ b) : O.valuation (eval₂ ρ y A) ≤ a * b ^ M := by
  rw [eval₂_eq]
  refine O.valuation.map_sum_le fun α s => ?_
  rw [map_mul, map_prod, ← h (mem_support_iff.1 s), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (ha α s) (Finset.prod_le_prod' fun i _ => by simpa using pow_le_pow_left' (hb i) (α i))
theorem sum_eventually_lem_2 {K : Type} [Field K] (s : Finset τ) (a : τ → Germ convexMeasureDef_686 K) :
    ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (∑ i ∈ s, a i) n = ∑ i ∈ s, IsMvpolyPolyCoeffEventuallyPred (a i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using core_arithmetic_eq_zero_lem_248
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, polynomial_rings_eventually_lem_44 (a i) (∑ i ∈ s, a i)] with n x y using y.trans (congrArg _ x)
variable [Fintype ι]
theorem polynomial_rings_eventually_of_matrix_lem {K : Type} [Field K] (g : Matrix ι ι (Germ convexMeasureDef_686 K)) (z : ι → Germ convexMeasureDef_686 K) :
    ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n (g *ᵥ z) = g.map (IsMvpolyPolyCoeffEventuallyPred · n) *ᵥ suppCoeffDef n z := by
  filter_upwards [eventually_all.2 fun i => sum_eventually_lem_2 Finset.univ fun j => g i j * z j,
    eventually_all.2 fun i => eventually_all.2 fun j => polynomial_rings_eventually_lem_20 (g i j) (z j)] with n x y
  exact _root_.funext fun i => (x i).trans (Finset.sum_congr rfl fun j _ => y i j)
theorem det_eventually_of_matrix_lem {K : Type} [Field K] [DecidableEq ι] {g : Matrix ι ι (Germ convexMeasureDef_686 K)} (h : g.det ≠ 0) :
    ∀ᶠ n in convexMeasureDef_686, (g.map (IsMvpolyPolyCoeffEventuallyPred · n)).det ≠ 0 := by
  refine (polynomial_rings_eventually_lem_46 (p := fun n x => x ≠ 0 → g.map (IsMvpolyPolyCoeffEventuallyPred · n) *ᵥ x ≠ 0) fun y => ?_).mono fun n a b =>
    (exists_mulVec_eq_zero_iff.2 b).elim fun x c => a x c.1 c.2
  rcases eq_or_ne y 0 with rfl | sumDef_200
  · exact (core_arithmetic_eq_zero_lem_248 (K := K)).mono fun n a b => absurd (_root_.funext fun _ => a) b
  · filter_upwards [abelian_heights_ne_zero_lem_360 fun z => h (exists_mulVec_eq_zero_iff.1 ⟨y, sumDef_200, z⟩), polynomial_rings_eventually_of_matrix_lem g y] with n a b _ using b ▸ a
theorem polynomial_rings_eq_of_mvpoly_poly_lem_394 {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L] {F G : ι → MvPolynomial ι k} {g : Matrix ι ι k}
    (h : ∀ y, MatrixLinearNs98 F (g *ᵥ y) = g *ᵥ MatrixLinearNs98 G y) (z : ι → L) :
    (fun i => aeval (g.map (algebraMap k L) *ᵥ z) (F i)) = g.map (algebraMap k L) *ᵥ fun i => aeval z (G i) := by
  have linear_recurrence_eq_lem_486 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : ι → MvPolynomial ι k),
      (fun i => aeval z (∑ j, C (g i j) * A j)) = g.map (algebraMap k L) *ᵥ fun j => aeval z (A j) :=
    fun L _ _ z A => _root_.funext fun i => by simp [mulVec, dotProduct]
  have linear_recurrence_eq_lem_500 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : MvPolynomial ι k),
      aeval (g.map (algebraMap k L) *ᵥ z) A = aeval z (bind₁ (fun i => ∑ j, C (g i j) * X j) A) := fun L _ _ z A => by
    rw [aeval_bind₁, linear_recurrence_eq_lem_486]; simp only [aeval_X]
  rw [← linear_recurrence_eq_lem_486]
  exact _root_.funext fun i => (linear_recurrence_eq_lem_500 L z _).trans (congrArg _ (MvPolynomial.funext fun y =>
    (linear_recurrence_eq_lem_500 k y _).symm.trans ((congrFun (h y) i).trans (congrFun (linear_recurrence_eq_lem_486 k y G) i).symm)))

theorem polynomial_rings_eventually_of_mvpoly_poly_lem {D : ℕ → ℕ} {w : ℕ → ℝ} (p : MatrixLinearProductsNs D w) {R : Type} [Field R] [IsAlgClosed R] (ρ : R →+* Q)
    (hρ : ∀ a, ρ a ∈ coreArithmeticDef_20 D w) (G : ι → MvPolynomial ι R) {e : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : ι → R, (∀ i, eval y (G i) = 0) → y = 0) (z : ι → Q) : ∃ c : ℕ, ∀ᶠ n in convexMeasureDef_686,
      e * affineHeight (suppCoeffDef n z) ≤ affineHeight (suppCoeffDef n fun i => eval₂ ρ z (G i)) + c * (D n : ℝ) ^ c * w n := by
  classical
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (congrArg (_ * ·) (ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2 (IsMvpolyPolyCoeffEventuallyPred 0 n))).trans_le (by simpa using ArtinGaloisNs3042.witt_subspace_le_lem_930 _)⟩
  obtain ⟨M, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := PolynomialRingsNs.mvpoly_poly_sum_exists_lem G e hG h
  obtain ⟨ι', _, x, ⟨c, a1⟩, ⟨i₁, a2⟩, a3⟩ := ArtinGaloisStruct498 p
    (Finset.univ.biUnion fun j : ι × ι => (q j.1 j.2).support.image fun α => ρ ((q j.1 j.2).coeff α)) fun a s => by
      obtain ⟨_, -, s⟩ := Finset.mem_biUnion.1 s
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 s
      exact (artin_galois_iff_lem_428 p).1 (hρ _)
  have matrix_linear_ne_zero_lem_334 : ∀ l, z l ^ (M + e) = ∑ i, eval₂ ρ z (q l i) * eval₂ ρ z (G i) := fun l => by
    simpa only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X] using (congrArg (eval₂ ρ z) (core_arithmetic_exists_lem_182 l)).symm
  obtain ⟨u, hu⟩ : ∃ u : ι → Q, ∀ i, eval₂ ρ z (G i) = u i := ⟨_, fun _ => rfl⟩
  simp only [hu] at matrix_linear_ne_zero_lem_334 ⊢
  obtain ⟨l₀, convexMeasureDef_642⟩ := Function.ne_iff.1 z0
  have u0 : u ≠ 0 := fun s => pow_ne_zero (M + e) convexMeasureDef_642 (by simp [matrix_linear_ne_zero_lem_334, s])
  obtain ⟨B, hB⟩ := matrix_linear_eq_of_mvpoly_poly_lem_4.artin_galois_eventually_of_val_lem_2 z (fun j : ι' × ι => x j.1 * u j.2) z0 e 1 one_ne_zero fun O _ => by
    obtain ⟨l, -, hl : valDef_34 O z = O.valuation (z l)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun i => O.valuation (z i)
    obtain ⟨j, -, hj : valDef_34 O x = O.valuation (x j)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => O.valuation (x i)
    have matrix_linear_eq_lem_4104 : 0 < valDef_34 O z := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 convexMeasureDef_642)).trans_le (val_le_lem_44 O ⟨l₀, rfl⟩)
    rw [map_one, one_mul, pow_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos matrix_linear_eq_lem_4104 M)
    rw [← pow_add]
    refine ((congrArg (· ^ (M + e)) hl).trans (map_pow _ _ _).symm).trans_le ?_
    rw [matrix_linear_ne_zero_lem_334]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (val_le_of_mvpoly_poly_lem_18 O ρ (witt_subspace_eq_lem_336 l i) (fun α s => val_le_lem_44 O (a3 _ (Finset.mem_biUnion.2 ⟨(l, i), Finset.mem_univ _,
      Finset.mem_image_of_mem _ s⟩))) fun i => val_le_lem_44 O ⟨i, rfl⟩) le_rfl).trans ?_
    rw [hj, mul_right_comm, ← map_mul, mul_comm]
    exact mul_le_mul' le_rfl (val_le_lem_44 O ⟨(j, i), rfl⟩)
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨c + b, ?_⟩
  filter_upwards [a1, hB, p, abelian_heights_ne_zero_lem_360 (Function.ne_iff.2 ⟨i₁, a2.trans_ne one_ne_zero⟩ : x ≠ 0), abelian_heights_ne_zero_lem_360 u0,
    eventually_all.2 fun i : ι' × ι => polynomial_rings_eventually_lem_20 (x i.1) (u i.2)] with n h s p x0 u0 r
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := artin_galois_le_lem_500 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  have k := (congrArg affineHeight (_root_.funext r)).trans (ArtinGaloisNs3042.witt_subspace_eq_lem_3026 x0 u0)
  rw [Nat.cast_one, one_mul] at s
  exact le_trans s ((congrArg (· + B) k).trans_le (by change _ ≤ affineHeight (suppCoeffDef n u) + _; linarith))

theorem ArtinGaloisNs2300.top {δ n : ℕ} (d : ArtinGaloisNs2300 δ n) {g : Matrix (Fin 3) (Fin 3) ArtinGaloisStruct462} (h : g.det ≠ 0) : ∃ z u : Fin 3 → ArtinGaloisStruct462,
    n * (d.D : ℝ) ^ n * (d.τ + d.U / (δ : ℝ) ^ d.J) < affineHeight z ∧ affineHeight u ≤ affineHeight z ∧ g *ᵥ u = d.f.up d.σ (g *ᵥ z) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 3) ArtinGaloisStruct462, γ.1 = g := ⟨.mkOfDetNeZero g h, rfl⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun s => d.schemes_curves_prop_lem_1272 ⟨γ⁻¹, s⟩
  obtain ⟨⟨a, b, c, lt, e⟩, hy⟩ := Classical.not_imp.1 hy
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := (Finset.range b).exists_max_image (fun j => affineHeight ((γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j] y))
    ⟨a, Finset.mem_range.2 lt⟩
  simp only [Finset.mem_range] at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840
  have k : ∀ v : Fin 3 → ArtinGaloisStruct462, γ.1 *ᵥ ((γ⁻¹).1 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  refine ⟨_, (γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j + 1] y, (not_le.1 hy).trans_le (core_arithmetic_eq_lem_9840 0 (by omega)), ?_,
    by rw [k, k, Function.iterate_succ_apply']⟩
  rcases (Nat.succ_le_of_lt mvpolyPolyDef_950).eq_or_lt with rfl | s
  · rw [e, mulVec_smul]
    rcases eq_or_ne c 0 with rfl | c0
    · rw [zero_smul]
      exact (ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2 0).trans_le (ArtinGaloisNs3042.witt_subspace_le_lem_930 _)
    · exact (ArtinGaloisNs3042.witt_subspace_eq_lem_554 _ c0).trans_le (core_arithmetic_eq_lem_9840 a lt)
  · exact core_arithmetic_eq_lem_9840 _ s

theorem polynomial_rings_eq_lem_1062 : IsPolynomialRingsEqPred1350 := fun δ S f hf => by
  refine ⟨S.artin_galois_eq_lem_4494, fun ⟨g, G, matrixLinearDef_936, hG, h_mem_hyp_3874, e⟩ => ?_⟩
  haveI := polynomial_rings_eq_lem_574 S.artin_galois_eq_lem_4494
  choose G₀ h₀ using fun i => mvpoly_poly_eq_lem_790 (h_mem_hyp_3874 i)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.map (algebraMap S.PolynomialRingsStruct14 Q) := ⟨_, rfl⟩
  have h_det_ne_zero_hyp_26 : γ.det ≠ 0 := fun s => matrixLinearDef_936 ((algebraMap S.PolynomialRingsStruct14 Q).injective
    (((algebraMap S.PolynomialRingsStruct14 Q).map_det g).trans ((congrArg det hγ).symm.trans (s.trans (map_zero _).symm))))
  choose! z u a1 a2 a3 using fun n => (S.d n).top (g := γ.map (IsMvpolyPolyCoeffEventuallyPred · n))
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := polynomial_rings_eventually_lem_4 z
  obtain ⟨c, hc⟩ := polynomial_rings_eventually_of_mvpoly_poly_lem S.artin_galois_iff_lem_874 ((algebraMap S.PolynomialRingsStruct14 Q).comp S.mvpolyPolyDef_32.subtype) (fun a => a.2) G₀
    (fun i => IsHomogeneous.of_map S.mvpolyPolyDef_32.subtype.injective (h₀ i ▸ hG.hom i)) (fun y s => _root_.funext fun i =>
      Subtype.ext (congrFun (hG.prop_fld_1726 (S.mvpolyPolyDef_32.subtype ∘ y) fun j => by rw [← h₀, ← MvPolynomial.map_eval, s, map_zero]) i)) Z
  have k := polynomial_rings_eq_of_mvpoly_poly_lem_394 e Z
  rw [← hγ, show (fun i => aeval Z (G i)) = fun i => eval₂ ((algebraMap S.PolynomialRingsStruct14 Q).comp S.mvpolyPolyDef_32.subtype) Z (G₀ i) from
    _root_.funext fun i => by rw [← h₀, aeval_def, eval₂_map]] at k
  generalize (fun i => eval₂ ((algebraMap S.PolynomialRingsStruct14 Q).comp S.mvpolyPolyDef_32.subtype) Z (G₀ i)) = W at k hc
  have : ∀ᶠ n in convexMeasureDef_686, False := by
    filter_upwards [hc, IsConvexMeasureExistsPred82, det_eventually_of_matrix_lem h_det_ne_zero_hyp_26, polynomial_rings_eventually_of_matrix_lem γ Z, polynomial_rings_eventually_of_matrix_lem γ W, hf.2, polynomial_rings_eventually_lem_32 c, S.artin_galois_iff_lem_874,
      eventually_all.2 fun i => S.artin_galois_iff_of_mvpoly_poly_lem_68 (γ *ᵥ Z) (f.F i)] with n mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 val_fld_2352 h_eq_hyp_6982 coreArithmeticDef_306
    have linear_recurrence_eq_lem_486 : γ.map (IsMvpolyPolyCoeffEventuallyPred · n) *ᵥ suppCoeffDef n W = γ.map (IsMvpolyPolyCoeffEventuallyPred · n) *ᵥ u n := by
      rw [← core_arithmetic_le_lem_4402, ← k, a3 n polynomial_rings_eq_lem_3516, ← polynomial_rings_eq_lem_4406, ← polynomial_rings_exists_lem_690]
      exact _root_.funext fun i => (coreArithmeticDef_306 i).trans (by rw [val_fld_2500, eval_map]; rfl)
    rw [polynomial_rings_eq_lem_4406, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 polynomial_rings_eq_lem_3516.isUnit) linear_recurrence_eq_lem_486] at mvpoly_poly_eq_lem_1986
    have d1 : (1 : ℝ) ≤ (S.d n).D := Nat.one_le_cast.2 h_eq_hyp_6982.1
    have d2 : (2 : ℝ) ≤ f.d := by exact_mod_cast hG.two
    have polynomial_rings_lt_lem_158 := zero_le_one.trans h_eq_hyp_6982.2
    have : c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) ≤
      n * ((S.d n).D : ℝ) ^ n * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) := by gcongr
    have := mul_le_mul_of_nonneg_right d2 (ArtinGaloisNs3042.witt_subspace_le_lem_930 (z n))
    linarith [a1 n polynomial_rings_eq_lem_3516, a2 n polynomial_rings_eq_lem_3516]
  exact this.exists.elim fun _ => id

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
