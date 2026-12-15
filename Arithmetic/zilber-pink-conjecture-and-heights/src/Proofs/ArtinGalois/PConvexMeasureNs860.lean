import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.TensorLiouville.MixedShimuraArtinGaloisEq
import Proofs.MatrixLinear.PMatrixLinear496

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.P
open MatrixLinearNs2372 OptimalSubvarieties MvPolynomial ArtinGaloisNs298 ArtinGaloisNs298.P MixedShimura MixedShimura.TensorLiouvilleNs24
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht IsMvpolyPolyCoeffNeZeroPred CardStruct)
open PureShimuraBounds (PolynomialRingsNs712 IsCombinatoricsGraphLePred60 artinGaloisDef PolynomialRingsNs410)
attribute [local irreducible] CoreArithmeticNs1418.E
variable {R : ℕ}

structure ConvexMeasureNs860 (R : ℕ) where
  (S S' : TensorLiouvilleNs24)
  PolynomialRingsNs756 : S.MatrixLinearNs100 S'
  p : S.A
  q : S'.A
  (m m' : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ S.κ) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₃ : Fin m'
  i : S.κ
  i' : S'.κ
  G : PolynomialRingsStruct232
  k : CoreArithmeticStruct312
  pos : 1 ≤ R
  pr : CoreArithmeticInjNs2 PolynomialRingsNs756 (a e₃) R
  h𝒢 : CoreArithmeticNs1386 R 𝒢
  polynomialRingsDef_1072 : PolynomialRingsNs756.R p q
  full : S'.sd q + PolynomialRingsNs756.lam ≤ S.sd p
  alg : ∀ i, a i ∈ F.AlgebraicNumbers
  mem : p ∈ TensorLiouvilleUltraNs S.X S.θ 𝒢 (a ∘ e₁)
  IsAbsExistsPred342 : ¬ F.CoreArithmeticNs78 S.X S.θ S.sp (TensorLiouvilleUltraNs S.X S.θ 𝒢 (a ∘ e₁)) p
  ne : S.θ p i ≠ 0 ∧ S'.θ q i' ≠ 0

namespace ConvexMeasureNs860
variable (s : ConvexMeasureNs860 R)
def y : s.S.κ → ℂ := F.linear_recurrence_le_lem s.S.θ s.i s.p
def y' : s.S'.κ → ℂ := F.linear_recurrence_le_lem s.S'.θ s.i' s.q

theorem matrix_linear_prop_of_matrix_lem {T T'} (h : s.PolynomialRingsNs756.R T T') (v : T ∈ TensorLiouvilleUltraNs s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.S.artin_galois_eq_lem_88 F.AlgebraicNumbers T)
    (sd : s.S'.sd T' ≤ s.S'.sd s.q + s.S'.mvpolyPolyIdealDef_142 T') : s.S.mvpolyPolyIdealDef_142 T = 0 ∧ s.S'.mvpolyPolyIdealDef_142 T' = 0 := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := s.PolynomialRingsNs756.mem _ _ h
  have r1 : s.S'.mvpolyPolyIdealDef_142 T' ≤ s.S.mvpolyPolyIdealDef_142 T := artin_galois_le_lem_2340 s.k.hRK (s.S.model.ne _ a1) (s.S'.model.ne _ a2) a3
  have e : s.S.matrixLinearDef_510 (s.S.artin_galois_eq_lem_88 F.AlgebraicNumbers T) = s.S.mvpolyPolyIdealDef_142 T := tensor_liouville_eq_lem_356 s.G s.k a1
  suffices z : s.S.mvpolyPolyIdealDef_142 T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.IsAbsExistsPred342 ⟨_, tensor_liouville_le_lem_194 s.G a1, lo, abs_eq_lem_836 ((artin_galois_prop_of_mvpoly_poly_lem_344 _ s.S.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).submodule_mem_lem_6 subset_rfl) v,
    e.ge.trans' (Nat.one_le_iff_ne_zero.2 z), fun τ hτ => (tensor_liouville_eventually_lem_42 s.G s.k a1 hτ).1.trans ?_⟩
  have := s.full
  show _ ≤ s.S.sd s.p + s.S.matrixLinearDef_510 (s.S.artin_galois_eq_lem_88 F.AlgebraicNumbers T)
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : IsArtinGaloisPropPred116 R S I) (ia : Fin s.m' → σ) (h_step_hyp_48574 : s.S.κ → σ)
    (h_step_hyp_23426 : s.S'.κ → σ) (ha : S ∘ ia = s.a) (hy : S ∘ h_step_hyp_48574 = s.y) (hy' : S ∘ h_step_hyp_23426 = s.y') (IsAbelianHeightsLePred24 : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T : _) (T' : _), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.AlgebraicNumbers P → eval ξ P = 0 → P ∈ I) ∧ s.PolynomialRingsNs756.R T T' ∧
      T ∈ TensorLiouvilleUltraNs s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁) ∧ s.p ∈ s.S.artin_galois_eq_lem_88 F.AlgebraicNumbers T ∧ ConvexMeasureNs1122 (s.S.θ T) (ξ ∘ h_step_hyp_48574) ∧ ConvexMeasureNs1122 (s.S'.θ T') (ξ ∘ h_step_hyp_23426) ∧
      ξ (h_step_hyp_48574 s.i) = 1 ∧ ξ (h_step_hyp_23426 s.i') = 1 := by
  obtain ⟨ξ, z, mvpolyPolySuppDef_90⟩ := s.G.f.val_fld_3554 σ I F.AlgebraicNumbers hI.1 artin_galois_eq_lem_2002
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, CurveReduction.MatrixLinearNs1270 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (core_arithmetic_le_lem_5630 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (mvpolyPolySuppDef_90 _ (mvpoly_poly_mem_lem_214 _ i) ((eval_X i).trans k))))
  have matrix_linear_eq_lem_13958 : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (IsAbelianHeightsLePred24 i)
  have core_arithmetic_exists_lem_1208 : ConvexMeasureNs1122 (s.S.θ s.p) (S ∘ h_step_hyp_48574) := by rw [hy]; exact mvpoly_poly_iff_lem_150 s.ne.1
  have ev : ∀ (t : σ → ℂ) (f : MvPolynomial (Unit ⊕ s.S.κ ⊕ s.S'.κ) ℤ), aeval t (rename (Sum.elim (fun _ => ia s.e₃) (Sum.elim h_step_hyp_48574 h_step_hyp_23426)) f) =
      aeval (Sum.elim (fun _ => (t ∘ ia) s.e₃) (Sum.elim (t ∘ h_step_hyp_48574) (t ∘ h_step_hyp_23426))) f := fun t f => by
    rw [aeval_rename, Sum.comp_elim, Sum.comp_elim]; rfl
  obtain ⟨T, T', r, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := s.pr _ _ (S ∘ h_step_hyp_48574) (S ∘ h_step_hyp_23426) (ξ ∘ h_step_hyp_48574) (ξ ∘ h_step_hyp_23426) s.polynomialRingsDef_1072 core_arithmetic_exists_lem_1208 (by rw [hy']; exact mvpoly_poly_iff_lem_150 s.ne.2)
    (fun f a b => by rw [← matrix_linear_eq_lem_13958, ← ev]; exact rel _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 a _) (by rwa [ev, ha])) (fun _ => ne _) fun _ => ne _
  have one : ∀ j, S j = 1 → 1 ≤ R → ξ j = 1 := fun j e l => by
    simpa [sub_eq_zero] using rel (X j - monomial 0 1) (((CurveReduction.MatrixLinearNs1270.X j).core_arithmetic_prop_lem_12 ((mvpoly_poly_le_of_deg_lem 0).mono (by simp) le_rfl)).mono l (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by omega)
      linarith)) (by simp [e])
  refine ⟨ξ, T, T', z, mvpolyPolySuppDef_90, r, ⟨(s.PolynomialRingsNs756.mem _ _ r).1, fun P hP => ?_⟩, ⟨s.mem.1, ?_⟩, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182,
    one _ ((congrFun hy _).trans (div_self s.ne.1)) s.pos, one _ ((congrFun hy' _).trans (div_self s.ne.2)) s.pos⟩
  · obtain ⟨mvpolyPolyIdealDef_138, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) h_step_hyp_48574) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ h_step_hyp_48574)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [← artin_galois_iff_of_mvpoly_poly_lem_18 _ hk witt_subspace_eq_lem_336, ← matrix_linear_eq_lem_13958, ← ev]
    refine rel _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 mvpolyPolyIdealDef_138 _) ?_
    rw [ev, ha, artin_galois_iff_of_mvpoly_poly_lem_18 _ hk core_arithmetic_exists_lem_1208]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (mvpolyPolySuppDef_90 _ (artin_galois_eq_of_mvpoly_poly_lem_174 o h_step_hyp_48574) (by rw [eval_rename, artin_galois_iff_of_mvpoly_poly_lem_26 hk witt_subspace_eq_lem_336]; exact h))
    rwa [eval_rename, artin_galois_iff_of_mvpoly_poly_lem_26 hk core_arithmetic_exists_lem_1208] at this

theorem artin_galois_exists_lem_488 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) {i : κ} (e : y i = 1) (k : ∀ c j, x j / x c ∈ F.AlgebraicNumbers) (j : κ) : y j ∈ F.AlgebraicNumbers := by
  have := congrFun (artin_galois_eq_lem_1958 h) (j, i)
  rw [← div_one (y j), ← e]
  exact this.symm.subst (motive := (· ∈ F.AlgebraicNumbers)) (k i j)

theorem witt_subspace_mem_lem_92 {I} (hI : IsArtinGaloisPropPred116 R (Sum.elim (Sum.elim s.a s.y') s.y) I) (IsAbelianHeightsLePred24 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : s.S.κ) :
    X (.inr j) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, mvpolyPolySuppDef_90, a1, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, core_arithmetic_le_lem_6554, o, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => IsAbelianHeightsLePred24 (.inl i)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := s.PolynomialRingsNs756.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y' from funext fun i => by simpa [sub_eq_zero] using z _ (IsAbelianHeightsLePred24 (.inr i))] at core_arithmetic_le_lem_6554
  have k := (s.matrix_linear_prop_of_matrix_lem a1 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 (le_add_right (tensor_liouville_eventually_lem_42 s.G s.k (s.PolynomialRingsNs756.mem _ _ s.polynomialRingsDef_1072).2.1 ⟨polynomial_rings_eq_lem_4406, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (artin_galois_iff_of_mvpoly_poly_lem_26 hk core_arithmetic_le_lem_6554).1 ((artin_galois_iff_of_mvpoly_poly_lem_26 hk (mvpoly_poly_iff_lem_150 s.ne.2)).2 h)⟩).1)).1
  exact ArtinGaloisNs298.P.ConvexMeasureNs860.core_arithmetic_eq_lem_13896 hI mvpolyPolySuppDef_90 (j := .inr j) (artin_galois_exists_lem_488 polynomial_rings_exists_lem_148 o ((artin_galois_iff_lem_814 s.k.hRK (s.S.model.ne _ mvpoly_poly_eq_lem_1986)).1 k) j)

theorem witt_subspace_mem_lem_12 (wittSubspaceDef_750 : ∀ j, s.y j ∈ F.AlgebraicNumbers) {I} (hI : IsArtinGaloisPropPred116 R (Sum.elim (Sum.elim s.a s.y) s.y') I)
    (IsAbelianHeightsLePred24 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : s.S'.κ) : X (.inr j) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, mvpolyPolySuppDef_90, a1, -, -, polynomial_rings_exists_lem_148, core_arithmetic_le_lem_6554, -, o⟩ := s.gen hI (fun i => .inl (.inl i)) (fun i => .inl (.inr i)) .inr
    rfl rfl rfl fun i => IsAbelianHeightsLePred24 (.inl i)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := s.PolynomialRingsNs756.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y from funext fun i => by simpa [sub_eq_zero] using z _ (IsAbelianHeightsLePred24 (.inr i))] at polynomial_rings_exists_lem_148
  have k := artin_galois_le_lem_2340 s.k.hRK (s.S.model.ne _ mvpoly_poly_eq_lem_1986) (s.S'.model.ne _ polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516
  rw [(artin_galois_iff_lem_814 s.k.hRK (s.S.model.ne _ mvpoly_poly_eq_lem_1986)).2 fun c i => (congrFun (artin_galois_eq_lem_1958 polynomial_rings_exists_lem_148) (i, c)).subst
    (motive := (· ∈ F.AlgebraicNumbers)) (div_mem (wittSubspaceDef_750 i) (wittSubspaceDef_750 c)), Nat.le_zero, artin_galois_iff_lem_814 s.k.hRK (s.S'.model.ne _ polynomial_rings_eq_lem_4406)] at k
  exact ArtinGaloisNs298.P.ConvexMeasureNs860.core_arithmetic_eq_lem_13896 hI mvpolyPolySuppDef_90 (j := .inr j) (artin_galois_exists_lem_488 core_arithmetic_le_lem_6554 o k j)

def mvpoly_poly_exists_lem_6 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ s.S'.κ) ℤ) := {P | (CurveReduction.MatrixLinearNs1270 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.S'.θ s.q)) P = 0}

theorem lift (tac_step_4 : CoreArithmeticNs2920) (hR : ContainsSpecialLinear R) (c1 : Fintype.card (Fin s.m' ⊕ s.S'.κ) ≤ R) (c2 : Fintype.card s.S.κ ≤ R) :
    ¬ F.CoreArithmeticNs78 s.S'.X s.S'.θ s.S'.sp (TensorLiouvilleUltraNs s.S'.X s.S'.θ (s.mvpoly_poly_exists_lem_6 (E 3 R)) s.a) s.q := by
  rintro ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.val_fld_1576 _ _ _ s.S'.θ s.S'.𝒯 s.S'.model).2 s.i').1 W abelianHeightsDef_260 ⟨_, complexAnalyticDef_38, s.ne.2⟩
  have matrix_eq_lem_2602 : ∀ P, P ∈ F.mvpolyPolyIdealDef_66 s.S'.θ s.i' W ↔ ∀ τ ∈ W, s.S'.θ τ s.i' ≠ 0 → eval (F.linear_recurrence_le_lem s.S'.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, deriv_norm_integral_le_lem_2⟩ := tac_step_4 _ _ R hR c1 c2 (Sum.elim s.a s.y') s.y
    ((F.mvpolyPolyIdealDef_66 s.S'.θ s.i' W).comap (schemesCurvesDef_666 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (mvpoly_poly_weighted_homog_lt_lem _ _ P).symm.trans ((matrix_eq_lem_2602 _).1 (Ideal.mem_comap.1 h) _ complexAnalyticDef_38 s.ne.2),
      fun f a b => Ideal.mem_comap.2 <| (matrix_eq_lem_2602 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := mvpoly_poly_weighted_homog_eq_lem_8 CurveReduction.ArtinGaloisNs678.core_arithmetic_eq_lem_192 a s.i'
        have polyPrimeDef_4 : Le 0 (E 2 R) (E 2 R) := Le.coreArithmeticDef_56 le_rfl
        rw [mvpoly_poly_weighted_homog_lt_lem, core_arithmetic_le_lem_5630, ← core_arithmetic_ne_zero_lem_70 _ _ (div_self t2), artin_galois_iff_of_mvpoly_poly_lem_18 _ p2 (mvpoly_poly_iff_lem_150 t2)]
        refine (complexAnalyticDef_128 t1).2 P ⟨⟨p1.mono (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hR (polyPrimeDef_4.add polyPrimeDef_4).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.mul (Le.pow (polyPrimeDef_4.add Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 c1)))
            (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl)))
        · rw [← artin_galois_iff_of_mvpoly_poly_lem_18 _ p2 (mvpoly_poly_iff_lem_150 s.ne.2), core_arithmetic_ne_zero_lem_70 _ _ (div_self s.ne.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, mvpolyPolySuppDef_90, a1, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, -, core_arithmetic_le_lem_6554, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => by
      have := (deriv_norm_integral_le_lem_2 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, schemesCurvesDef_666])
      rwa [map_sub, rename_X, rename_C] at this
  have a2 := (s.PolynomialRingsNs756.mem _ _ a1).2.1
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.mvpolyPolyIdealDef_66 s.S'.θ s.i' W := fun Q => by
    have := deriv_norm_integral_le_lem_2 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, schemesCurvesDef_666, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2, fun Q hQ k hk => (artin_galois_iff_of_mvpoly_poly_lem_26 hk core_arithmetic_le_lem_6554).1 (by rw [← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have log_sum_prod_exists_lem : s.S'.matrixLinearDef_510 W ≤ s.S'.mvpolyPolyIdealDef_142 T' := (mono (W' := s.S'.artin_galois_eq_lem_88 F.AlgebraicNumbers T') s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (mvpolyPolySuppDef_90 _ (artin_galois_eq_of_mvpoly_poly_lem_174 o _) (by
      rw [eval_rename]; exact (artin_galois_iff_of_mvpoly_poly_lem_26 hk core_arithmetic_le_lem_6554).2 h))) k hk⟩).trans (tensor_liouville_eq_lem_356 (K := F.AlgebraicNumbers) s.G s.k a2).le
  have := (s.matrix_linear_prop_of_matrix_lem a1 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ((h_le_hyp_11112 T' m1).trans (Nat.add_le_add_left log_sum_prod_exists_lem _))).2
  exact absurd (complexAnalyticDef_66.trans log_sum_prod_exists_lem) (by omega)
end ConvexMeasureNs860

theorem coeff_eq_lem_6 (G : PolynomialRingsStruct232) (S : TensorLiouvilleNs24) {μ : ℕ} {𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ)} (h : CoreArithmeticNs1386 R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ}
    (s1 : ∀ i, σ (a i) = a i) (s2 : σ S.ζ = S.ζ) {p p'} (c : F.ArtinGaloisNs4 S.X S.θ σ p p') (m : p ∈ TensorLiouvilleUltraNs S.X S.θ 𝒢 a)
    (IsAbsExistsPred342 : ¬ F.CoreArithmeticNs78 S.X S.θ S.sp (TensorLiouvilleUltraNs S.X S.θ 𝒢 a) p) : S.sd p' = S.sd p ∧ p' ∈ TensorLiouvilleUltraNs S.X S.θ 𝒢 a ∧
      ¬ F.CoreArithmeticNs78 S.X S.θ S.sp (TensorLiouvilleUltraNs S.X S.θ 𝒢 a) p' ∧ IsMvpolyPolyCoeffNeZeroPred (S.θ p') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (S.θ p) i) := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ((G.f.val_fld_6206 _ _ _ S.θ S.𝒯 _ _ _ _ S.model S.spec).2.2 σ s2).2 p p' c
  obtain ⟨prop_fld_68, prop_fld_1064⟩ := (core_arithmetic_eq_lem_9840 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((artin_galois_prop_of_mvpoly_poly_lem_344 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).submodule_mem_lem_6 subset_rfl)
  exact ⟨mvpolyPolyDef_950, prop_fld_68.1 m, fun k => IsAbsExistsPred342 (prop_fld_1064 k), (artin_galois_eq_lem_1958 c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem IsConvexMeasureExistsPred2 (G₀ : PolynomialRingsStruct232) (k₀ : CoreArithmeticStruct312) (h0 : CardStruct) (tac_step_4 : CoreArithmeticNs2920) (iso : CardStruct2) (complexAnalyticDef_130 : IsCardExistsPred26) : ArtinGaloisNs26 := by
  rintro Φ S R g matrix_linear_mem_of_mvpoly_poly_lem_134 cn ⟨J, S', PolynomialRingsNs756, G, n, z, st, matrix_eq_zero_lem_168⟩ μ hμ 𝒢 h𝒢 a d t t' p hp ar h_eq_hyp_3750 IsAbsExistsPred342
  obtain ⟨-, ha, t0⟩ := artin_galois_le_lem_1020 h0 ar
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have cl : ∀ s j b p p', R < n j + s → z j ≤ b → R ≤ b → G j p p' → p ∈ TensorLiouvilleUltraNs S.X S.θ 𝒢 a → PolynomialRingsNs64 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (S.θ p))) d →
      ¬ F.CoreArithmeticNs78 S.X S.θ S.sp (TensorLiouvilleUltraNs S.X S.θ 𝒢 a) p → CoreArithmeticNs2000 (IsMvpolyPolyCoeffNeZeroPred (S.θ p)) ((d + t + 2) ^ Φ^[s * 7] b) := fun s => by
    induction s with
    | zero => exact fun j _ _ _ h => absurd (matrix_eq_zero_lem_168 j).1 (not_le.2 h)
    | succ s ih =>
    intro j b₀ p q lt surjDef_24 h_step_hyp_31594 gj hp dg IsAbsExistsPred342
    obtain ⟨-, h_cont_hyp_104, combinatoricsGraphDef_88, artin_galois_eq_lem_3910, g1, g2, coreArithmeticDef_2204⟩ := matrix_eq_zero_lem_168 j
    have matrix_linear_eq_lem_4104 : ContainsSpecialLinear b₀ := le_trans matrix_linear_mem_of_mvpoly_poly_lem_134 h_step_hyp_31594
    obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := complexAnalyticDef_130 b₀ matrix_linear_eq_lem_4104
    obtain ⟨b, hb⟩ : ∃ b, b = PureShimuraBounds.A 20 b₀ := ⟨_, rfl⟩
    have lb : b₀ ≤ b := (core_arithmetic_le_lem_4240 (m := 0) (by norm_num) b₀).trans hb.ge
    have ub : b ≤ Φ^[3] b₀ := (hb.le.trans (core_arithmetic_le_lem_4240 (by norm_num) b₀)).trans (artin_galois_le_lem_1066 g 3 b₀)
    replace matrix_linear_le_lem_238 := matrix_linear_le_lem_238 S _ (PolynomialRingsNs756 j) (cn.1.trans h_step_hyp_31594) (h_cont_hyp_104.1.trans surjDef_24) fun w x w' x' e => combinatoricsGraphDef_88 w x w' x' fun P Q u v =>
      e P Q ⟨u.1.trans surjDef_24, fun m => artin_galois_le_lem_3056 (u.2 m) surjDef_24⟩ ⟨v.1.trans surjDef_24, fun m => artin_galois_le_lem_3056 (v.2 m) surjDef_24⟩
    rw [← hb] at r1 matrix_linear_le_lem_238
    have matrix_det_ne_zero_of_lin_indep_lem_4 := matrix_linear_eq_lem_4104.mono lb
    obtain ⟨U, hU⟩ : ∃ U, U = Φ^[5] b₀ := ⟨_, rfl⟩
    have artinGaloisDef_738 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (h.trans ((core_arithmetic_le_lem_354 g matrix_det_ne_zero_of_lin_indep_lem_4 ub).trans (core_arithmetic_le_lem_5572 g (by norm_num) _))).trans_eq hU.symm
    have h_le_hyp_6934 : Φ (E 3 (E 1 b)) ≤ U := (core_arithmetic_le_lem_6324 g ((CoreArithmeticNs1418.abs_le_lem_1444 3 1 b).le.trans (core_arithmetic_le_lem_354 g matrix_det_ne_zero_of_lin_indep_lem_4 ub))).trans_eq hU.symm
    have h_step_hyp_5776 : b ≤ U := artinGaloisDef_738 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _)
    have h_eq_hyp_4538 : (b : ℝ) ≤ U := Nat.cast_le.2 h_step_hyp_5776
    have h_step_hyp_25160 := matrix_det_ne_zero_of_lin_indep_lem_4.mono h_step_hyp_5776
    have core_arithmetic_eq_lem_20322 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_hyp_25160
    obtain ⟨h_step_hyp_18308, matrix_linear_eq_zero_lem_828, -⟩ := artin_galois_le_lem_1020 h0 r1
    obtain ⟨polynomialRingsDef_1072, full⟩ := g1 _ _ gj
    have mvpoly_poly_tot_deg_eq_lem_10 := ((PolynomialRingsNs756 j).mem _ _ polynomialRingsDef_1072).2.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne _ hp.1)
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 ((S' j).model.ne _ mvpoly_poly_tot_deg_eq_lem_10)
    have polyPrimeDef_4 : Le 0 b b := Le.coreArithmeticDef_56 le_rfl
    have polynomial_rings_exists_lem_690 : 4 * b ≤ E 1 b := CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_det_ne_zero_of_lin_indep_lem_4 (Le.mul Le.abelian_heights_le_lem_14 polyPrimeDef_4).mono
    have h_le_hyp_5950 : 65536 ≤ b := matrix_det_ne_zero_of_lin_indep_lem_4
    have n0 := cn.1
    have h_ne_zero_hyp_1888 := h_cont_hyp_104.1
    have polynomial_rings_iff_lem_290 : ∀ P : ℂ → Prop, (∀ i, P (a i)) → P ρ → ∀ i, P ((Fin.cons ρ a : Fin (μ + 1) → ℂ) i) := fun P h1 h2 i => Fin.cases h2 h1 i
    let T : ConvexMeasureNs860 (E 1 b) :=
      { S := S, S' := S' j, PolynomialRingsNs756 := PolynomialRingsNs756 j, p := p, q := q, m := μ, m' := μ + 1, 𝒢 := 𝒢, a := Fin.cons ρ a, e₁ := Fin.succ, e₃ := 0, i := i, i' := i'
        G := G₀, k := k₀, pos := by omega
        pr := fun p p' u u' x x' v1 v2 v3 matrix_linear_le_lem_1238 => matrix_linear_le_lem_238 p p' u u' x x' v1 v2 v3 fun f w => matrix_linear_le_lem_1238 f (artin_galois_prop_of_mvpoly_poly_lem_40 w (by omega) (by omega))
        h𝒢 := fun P h => ⟨artin_galois_prop_of_mvpoly_poly_lem_40 (h𝒢 P h).1 (by omega) (by omega), (h𝒢 P h).2⟩
        polynomialRingsDef_1072 := polynomialRingsDef_1072, full := full, alg := polynomial_rings_iff_lem_290 (· ∈ F.AlgebraicNumbers) (fun j => dg.mvpoly_poly_exists_of_ideal_prime_lem (.inl j)) (h_step_hyp_18308.mvpoly_poly_exists_of_ideal_prime_lem ()), mem := hp, IsAbsExistsPred342 := IsAbsExistsPred342, ne := ⟨hi, hi'⟩ }
    have h_le_hyp_9428 := matrix_det_ne_zero_of_lin_indep_lem_4.E 1
    have c1 : Fintype.card (Fin (μ + 1) ⊕ S.κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c2 : Fintype.card (Fin (μ + 1) ⊕ (S' j).κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have matrix_linear_eq_lem_12938 : Fintype.card S.κ ≤ E 1 b := by omega
    have combinatoricsGraphDef_634 : Fintype.card (S' j).κ ≤ E 1 b := by omega
    have D1 : PolynomialRingsNs64 (Sum.elim T.a T.y) (d * b) := (dg.elim h_step_hyp_18308).convexMeasureDef_16 le_rfl fun k h => by
      rintro (j | j)
      exacts [polynomial_rings_iff_lem_290 (· ∈ k) (fun j => h (.inl (.inl j))) (h (.inr ())) j, h (.inl (.inr (j, i)))]
    have matrix_linear_eq_lem_8308 : E 4 (E 1 b) = E 5 b := CoreArithmeticNs1418.abs_le_lem_1444 4 1 b
    have D2 : PolynomialRingsNs64 (Sum.elim T.a T.y') (U * d) := (artin_galois_le_lem_1020 h0 (iso _ _ _ _ h_le_hyp_9428 c1 combinatoricsGraphDef_634 combinatoricsGraphDef_634 (Sum.elim T.a T.y) T.y' id _ _ (sum_eq_lem_998 h0 D1)
      fun I hI IsAbelianHeightsLePred24 j => T.witt_subspace_mem_lem_12 (fun j => D1.mvpoly_poly_exists_of_ideal_prime_lem (.inr j)) hI IsAbelianHeightsLePred24 j)).1.convexMeasureDef_16 (by
        have : E 5 b * b ≤ U := artinGaloisDef_738 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 matrix_det_ne_zero_of_lin_indep_lem_4 (Le.mono (j := 1) (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 5 b)))))
        rw [matrix_linear_eq_lem_8308]
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
      rintro (j | j)
      exacts [h (.inl (.inl j)), h (.inr j)]
    have H1 : CoreArithmeticNs2000 T.a (t + b) := polynomial_rings_iff_lem_290 (complexAnalyticDef_2 · ≤ t + b) (fun j => (ha j).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((matrix_linear_eq_zero_lem_828 ()).trans (by linarith))
    have MatrixLinearNs238 : PolynomialRingsNs64 (Sum.elim T.a (IsMvpolyPolyCoeffNeZeroPred ((S' j).θ q))) (U * d) := D2.convexMeasureDef_16 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (artin_galois_eq_lem_1958 (mvpoly_poly_iff_lem_150 hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2)))
    have prop_fld_264 : z j ≤ E 3 (E 1 b) := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 (by omega)
    have sumProdDef_16 : ((E 1 b * b + 2 : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (artinGaloisDef_738 (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) matrix_det_ne_zero_of_lin_indep_lem_4
      (Le.mono (j := 2) (Le.add (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 b))) Le.abelian_heights_le_lem_14)))))
    have combinatoricsGraphDef_120 : ((E 1 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (artinGaloisDef_738 (CoreArithmeticNs1418.up le_rfl))
    rw [add_mul, one_mul, Function.iterate_add_apply]
    rcases artin_galois_eq_lem_3910 _ prop_fld_264 (μ + 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 (by omega)) (T.mvpoly_poly_exists_lem_6 _) (fun _ h => h.1) T.a (U * d) (E 1 b * (t + b)) _ q ⟨mvpoly_poly_tot_deg_eq_lem_10, fun _ h => h.2⟩
      (artin_galois_eq_of_card_lem_6 h0 (D2.convexMeasureDef_16 le_rfl fun k h i => h (.inl i)) H1 (by positivity) (by rw [Fintype.card_fin]; show μ + 1 ≤ _; omega)) (sum_eq_lem_998 h0 MatrixLinearNs238)
      (T.lift tac_step_4 h_le_hyp_9428 c2 matrix_linear_eq_lem_12938) with h | ⟨σ, q₁, s1, val_lt_lem_128, id⟩
    · have H2 := (artin_galois_le_lem_1020 h0 h).2.1
      have w : (((U * d : ℕ) : ℝ) + E 1 b * (t + b) + 2) ^ Φ (E 3 (E 1 b)) ≤ (U * (d + t + 2)) ^ U :=
        tensorPower h_step_hyp_25160 PolynomialRingsNs1210 (by positivity) (by push_cast at sumProdDef_16 ⊢; nlinarith) h_le_hyp_6934
      have MatrixLinearNs1458 : CoreArithmeticNs2000 (Sum.elim T.a T.y') ((U * (d + t + 2)) ^ U) := by
        rintro (j | j)
        exacts [(H2 (.inl j)).trans w, (H2 (.inr (j, i'))).trans w]
      obtain ⟨WittSubspaceNs1172, SchemesCurvesNs650, -⟩ := artin_galois_le_lem_1020 h0 (iso _ _ _ _ h_le_hyp_9428 c2 matrix_linear_eq_lem_12938 matrix_linear_eq_lem_12938 (Sum.elim T.a T.y') T.y id _ _
        (artin_galois_eq_of_card_lem_6 h0 D2 MatrixLinearNs1458 (by positivity) (artinGaloisDef_738 (CoreArithmeticNs1418.up c2))) fun I hI IsAbelianHeightsLePred24 j => T.witt_subspace_mem_lem_92 hI IsAbelianHeightsLePred24 j)
      have CoreArithmeticNs626 := artin_galois_eq_lem_8114 h0 (x := T.y) (WittSubspaceNs1172.convexMeasureDef_16 le_rfl fun k h j => h (.inr j)) fun j => SchemesCurvesNs650 (.inr j)
      rw [show IsMvpolyPolyCoeffNeZeroPred T.y = _ from artin_galois_eq_lem_1958 (mvpoly_poly_iff_lem_150 hi), matrix_linear_eq_lem_8308] at CoreArithmeticNs626
      have core_arithmetic_eq_lem_18972 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (artinGaloisDef_738 (CoreArithmeticNs1418.up le_rfl))
      exact fun j => (abelian_heights_le_lem_14 h_step_hyp_25160 PolynomialRingsNs1210 ((CoreArithmeticNs626 j).trans (by gcongr))).trans (pow_le_pow_right₀ (by linarith)
        (((core_arithmetic_le_lem_354 g h_step_hyp_25160 hU.le).trans (core_arithmetic_le_lem_5572 (n := 7) g (by norm_num) _)).trans (core_arithmetic_le_lem_5572 (m := 0) g (Nat.zero_le _) _)))
    · have fx := r2 σ (s1 0)
      have h_eq_hyp_3936 := fx _ (artin_galois_le_lem_3056 cn.2.1 h_step_hyp_31594)
      obtain ⟨p₁, c, -⟩ := S.spec.galois_mem_lem_4 σ h_eq_hyp_3936 p hp.1
      obtain ⟨-, core_arithmetic_eq_lem_9840, prop_fld_68, h_step_hyp_4350⟩ := coeff_eq_lem_6 G₀ S h𝒢 (fun i => s1 i.succ) h_eq_hyp_3936 c hp IsAbsExistsPred342
      obtain ⟨j', q', l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := coreArithmeticDef_2204 _ (prop_fld_264.trans (core_arithmetic_le_lem_4074 g _).le) _ _ (g2 σ (fun x u => fx x (artin_galois_le_lem_3056 u surjDef_24)) _ _ _ _ gj c val_lt_lem_128) id
      have := ih j' (Φ^[7] b₀) p₁ q' (by omega) (sqrtNormIntegralDef.trans ((core_arithmetic_le_lem_6324 g (h_le_hyp_6934.trans hU.le)).trans (core_arithmetic_le_lem_5572 g (by norm_num) _)))
        (h_step_hyp_31594.trans (core_arithmetic_le_lem_5572 (m := 0) (n := 7) g (by norm_num) _)) core_arithmetic_le_lem_1308 core_arithmetic_eq_lem_9840 ((dg.map σ).convexMeasureDef_16 le_rfl fun k h => by
          rintro (i | i)
          · have : σ (a i) ∈ k := h (.inl i)
            rwa [show σ (a i) = a i from s1 i.succ] at this
          · rw [h_step_hyp_4350]; exact h (.inr i)) prop_fld_68
      rw [h_step_hyp_4350] at this
      exact fun j => (artin_galois_le_lem_342 h0 σ _).ge.trans (this j)
  obtain ⟨j, q, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := st p hp.1
  have dg := (artin_galois_le_lem_1020 h0 h_eq_hyp_3750).1
  have hb := cl (R + 1) j R p q (by omega) matrix_linear_mem_lem_1776 le_rfl matrix_linear_ne_zero_lem_38 hp dg IsAbsExistsPred342
  obtain ⟨U, hU⟩ : ∃ U, U = Φ^[(R + 1) * 7] R := ⟨_, rfl⟩
  rw [← hU] at hb
  have combinatoricsGraphDef_120 : E 1 R ≤ U := ((core_arithmetic_le_lem_354 (m := 0) g matrix_linear_mem_of_mvpoly_poly_lem_134 le_rfl).trans (core_arithmetic_le_lem_5572 g (by omega) _)).trans hU.ge
  have h_step_hyp_25160 : ContainsSpecialLinear U := (CoreArithmeticNs1418.ContainsSpecialLinear.E matrix_linear_mem_of_mvpoly_poly_lem_134 1).mono combinatoricsGraphDef_120
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_hyp_25160
  have w := fun e (h : e ≤ U) => tensorPower h_step_hyp_25160 PolynomialRingsNs1210 (by linarith) (le_mul_of_one_le_left (by linarith) u1) h
  obtain ⟨k, sum_exists_of_lin_indep_lem, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := artin_galois_eq_of_card_lem_6 h0 (U := U) (t := (U * (d + t + 2)) ^ U) dg (by
      rintro (i | i)
      · exact (ha i).trans (le_trans (by rw [pow_one]; linarith) (w 1 (by exact_mod_cast u1)))
      · exact (hb i).trans (w U le_rfl)) (by positivity) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      exact (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 (Le.mono (j := 2) (Le.add (Le.coreArithmeticDef_56 hμ) (Le.mul (Le.coreArithmeticDef_56 cn.1) (Le.coreArithmeticDef_56 cn.1))))).trans combinatoricsGraphDef_120)
  exact ⟨k, sum_exists_of_lin_indep_lem, y, core_arithmetic_le_lem_1694, y2, (matrix_linear_le_lem_884 h_step_hyp_25160 PolynomialRingsNs1210 h_val_hyp_172).trans (pow_le_pow_right₀ (by linarith) ((core_arithmetic_le_lem_354 g h_step_hyp_25160 hU.le).trans (core_arithmetic_le_lem_2334 g (by omega))))⟩
theorem artin_galois_eq_lem_6356 {z : ℂ} (h : PolynomialRingsNs410 R z) : PolynomialRingsNs64 (fun _ : Unit => z) R := by
  obtain ⟨P, a, b, -, c⟩ := h
  have p0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  have p1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, p0, p1⟩
  have := IntermediateField.adjoin.finiteDimensional i
  exact ⟨IntermediateField.adjoin ℚ {z}, ⟨⟩, (IntermediateField.adjoin.finrank i).le.trans ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z p0 p1)).trans (Polynomial.natDegree_map_le.trans b)), fun _ => IntermediateField.mem_adjoin_simple_self ℚ z⟩

theorem polynomial_rings_eq_lem_5784 (G₀ : PolynomialRingsStruct232) (h0 : CardStruct) : MixedShimuraBounds.IsWittSubspaceEqPred1366 := by
  intro Φ S R U g matrix_linear_mem_of_mvpoly_poly_lem_134 MatrixLinearNs646 cn htp abelian_heights_prop_of_finrank_lem_2 abelian_heights_le_lem_94 μ hμ 𝒢 h𝒢 a d t ar p hp h_eq_hyp_9032 IsAbsExistsPred342
  classical
  obtain ⟨a1, -, t0⟩ := artin_galois_le_lem_1020 h0 ar
  obtain ⟨k, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := a1.elim (artin_galois_eq_lem_6356 cn.2.1)
  have := MatrixLinearNs1842.artin_galois_prop_lem_2656 k h_eq_hyp_9032
  have fin := (MatrixLinearNs1842.finrank_ncard_le_lem k _ (MatrixLinearNs1842.artin_galois_le_lem_1782 k (IsMvpolyPolyCoeffNeZeroPred (S.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (MatrixLinearNs1842.CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (S.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : PolynomialRingsNs64 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (S.θ p))) (n * (d * R)) := ⟨_, this, (MatrixLinearNs1842.mvpoly_poly_tot_deg_iff_lem_8
    (fun L c => (G₀.f.val_fld_3218 L c).1) k h_eq_hyp_9032 hn.ge).trans (Nat.mul_le_mul_left n linear_recurrence_eq_lem_486), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (linear_recurrence_eq_lem_500 (.inl i)), MatrixLinearNs1842.artin_galois_le_lem_1782 k _ i]⟩
  have h_le_hyp_5950 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  have hb := (artin_galois_le_lem_1020 h0 (htp μ hμ 𝒢 h𝒢 a _ t _ p hp (by
    obtain ⟨k, sum_exists_of_lin_indep_lem, y, core_arithmetic_le_lem_1694, y2⟩ := ar
    exact ⟨k, sum_exists_of_lin_indep_lem, y, core_arithmetic_le_lem_1694.trans ((Nat.le_mul_of_pos_right d (by omega)).trans (Nat.le_mul_of_pos_left _ n1)), y2⟩) (sum_eq_lem_998 h0 dg) IsAbsExistsPred342)).2.1
  have h_step_hyp_25160 : ContainsSpecialLinear U := le_trans matrix_linear_mem_of_mvpoly_poly_lem_134 MatrixLinearNs646
  have g1 := h_step_hyp_25160.E 1
  have core_arithmetic_eq_lem_20322 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_hyp_25160
  have mU : (R : ℝ) ≤ U := Nat.cast_le.2 MatrixLinearNs646
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * R) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_hyp_5534 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have MatrixLinearNs1718 : ((n * (d * R) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have WittSubspaceNs1126 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * R))]
  have ComplexAnalyticNs164 : Y ≤ n * (U * (d + t + 2)) := by
    have mvpoly_poly_eq_lem_1986 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (show 0 ≤ t + 2 by linarith)]
  have artinGaloisDef_132 : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ S.X, (IsMvpolyPolyCoeffNeZeroPred (S.θ p') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (S.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.CoreArithmeticNs2664 (S.sp p') N := fun σ p' m e => by
    have v2 : (2 : ℝ) ≤ (E 1 U : ℕ) := by exact_mod_cast le_trans (by norm_num) g1
    have w := tensorPower g1 WittSubspaceNs1126 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 U)
    have abelianHeightsDef_260 := tensorPower (y := Y) (e := 1) g1 WittSubspaceNs1126 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) g1)
    obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abelian_heights_prop_of_finrank_lem_2 p' m _ _ (artin_galois_eq_of_card_lem_6 h0 (U := E 1 U)
      ((dg.map σ).convexMeasureDef_16 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (artin_galois_le_lem_342 h0 σ _).trans_le ((hb (.inr i)).trans w)) (by positivity) (by
        rw [Fintype.card_prod]
        exact CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 h_step_hyp_25160 (Le.mono (j := 1) (Le.mul (Le.coreArithmeticDef_56 (cn.1.trans MatrixLinearNs646)) (Le.coreArithmeticDef_56 (cn.1.trans MatrixLinearNs646))))))
    refine ⟨N, mvpoly_poly_eq_lem_1986.trans ?_, polynomial_rings_eq_lem_4406⟩
    rw [pow_mul, ← CoreArithmeticNs1418.abs_le_lem_1444 1 1 U]
    refine pow_le_pow_left₀ (by positivity) (abelian_heights_le_lem_14 g1 WittSubspaceNs1126 ?_) _
    generalize ((E 1 U : ℕ) * Y) ^ E 1 U = W at abelianHeightsDef_260 ⊢
    have complexAnalyticDef_38 : W ≤ (E 1 U : ℕ) * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right v2 (show 0 ≤ (E 1 U : ℕ) * W by linarith)]
  have ch : ∀ ξ ∈ MatrixLinearNs1842.CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (S.θ p)), ∃ p', IsMvpolyPolyCoeffNeZeroPred (S.θ p') = ξ ∧ S.sd p' = S.sd p ∧ p' ∈ TensorLiouvilleUltraNs S.X S.θ 𝒢 a ∧
      ¬ F.CoreArithmeticNs78 S.X S.θ S.sp (TensorLiouvilleUltraNs S.X S.θ 𝒢 a) p' ∧ ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.CoreArithmeticNs2664 (S.sp p') N := by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨p', c, -⟩ := S.spec.galois_mem_lem_4 σ (s _ (linear_recurrence_eq_lem_500 (.inr ()))) p hp.1
    obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := coeff_eq_lem_6 G₀ S h𝒢 (fun i => s _ (linear_recurrence_eq_lem_500 (.inl i))) (s _ (linear_recurrence_eq_lem_500 (.inr ()))) c hp IsAbsExistsPred342
    exact ⟨p', prop_fld_1064, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, artinGaloisDef_132 σ p' core_arithmetic_eq_lem_9840.1 prop_fld_1064⟩
  have : Nonempty S.A := ⟨p⟩
  choose! f f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360 using ch
  have c0 : 0 < E 2 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (h_step_hyp_25160.E 2)) (lt_of_lt_of_le (by norm_num) h_step_hyp_25160)
  have c1 : 2 * (E 2 U * U) ≤ E 3 U :=
    CoreArithmeticNs1418.matrix_linear_eq_lem_192 h_step_hyp_25160 (Le.mono (j := 2) (Le.mul Le.abelian_heights_le_lem_14 (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 2 U)))))
  have sumDef_200 : 1 ≤ Y ^ (E 2 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ Φ (E 3 U) * (⌊Y ^ (E 2 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 2 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := abelian_heights_le_lem_94 _ (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 MatrixLinearNs646) _ _ (by omega) c1 (artin_galois_prop_of_mvpoly_poly_lem_344 _ _ h𝒢 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 MatrixLinearNs646) (a := a) (K := ⊤) fun _ => trivial) (S.sd p)
      ⌊Y ^ (E 2 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := linear_recurrence_eq_lem_360 ξ x
        exact ⟨linear_recurrence_eq_lem_228 ξ x, f2 ξ x, N, Nat.le_floor mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨val_fld_48, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((artin_galois_eq_lem_1958 e).symm.trans
          (f1 val_fld_48 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x val_fld_48 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 val_fld_48 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact linear_recurrence_eq_lem_836 ξ (fin.mem_toFinset.1 x) j
  have IsSubmoduleMatrixMatrixIffPred := solve c0 h_le_hyp_5534 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key ComplexAnalyticNs164
  obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artinGaloisDef_132 (RingEquiv.refl ℂ) p hp.1 rfl
  have core_arithmetic_le_lem_1308 := (core_arithmetic_le_lem_4074 g (E 3 U)).le
  have h_step_hyp_39016 : ContainsSpecialLinear (Φ (E 3 U)) := (h_step_hyp_25160.E 3).mono core_arithmetic_le_lem_1308
  have h_eq_hyp_6112 := h_step_hyp_39016.E 1
  have c2 : ((Φ (E 3 U) : ℕ) : ℝ) * U ≤ E 1 (Φ (E 3 U)) := by
    exact_mod_cast CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 h_step_hyp_39016 (Le.mono (j := 1) (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 3 U).trans core_arithmetic_le_lem_1308))))
  have matrix_linear_eq_lem_12938 : Y ≤ (E 1 (Φ (E 3 U)) * (d + t + 2)) ^ 2 := (ComplexAnalyticNs164.trans (mul_le_mul_of_nonneg_right IsSubmoduleMatrixMatrixIffPred (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (matrix_linear_le_lem_884 h_eq_hyp_6112 PolynomialRingsNs1210 ?_).trans (pow_le_pow_right₀ (by linarith) ?_), polynomial_rings_eq_lem_4406⟩
  · refine ((mvpoly_poly_eq_lem_1986.trans (pow_le_pow_left₀ (by linarith) matrix_linear_eq_lem_12938 _)).trans ((pow_mul _ _ _).ge.trans
      (tensorPower h_eq_hyp_6112 PolynomialRingsNs1210 (by positivity) le_rfl (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 (c1.trans core_arithmetic_le_lem_1308))))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) h_eq_hyp_6112)
  · exact (core_arithmetic_le_lem_354 g h_eq_hyp_6112 (core_arithmetic_le_lem_354 g h_step_hyp_39016 (core_arithmetic_le_lem_6324 g (core_arithmetic_le_lem_354 (m := 0) g h_step_hyp_25160 le_rfl)))).trans (core_arithmetic_le_lem_5572 g (by norm_num) _)
end MixedShimuraBounds.P
