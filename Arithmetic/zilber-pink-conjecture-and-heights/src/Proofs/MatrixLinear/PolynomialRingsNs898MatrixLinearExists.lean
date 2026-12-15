import Proofs.PolynomialRings.PolynomialRingsNs898ArtinGaloisNs1958

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs898
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 Matrix MvPolynomial PolynomialRingsNs274
attribute [local irreducible] tensorPower
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R : ℕ}
include g
theorem matrix_linear_exists_lem_198 (fl : IsPolynomialRingsExistsPred F) (ne : IsPolynomialRingsExistsPred142 F) (h : MatrixLinearNs14 m R) (o : m.IsDiffMatrixExistsPred6 ⊤) : Ab (F (F (F R))) fun _ V => m.IsDiffMatrixExistsPred6 V := fun p a b V c i => by
  classical
  have l : R ≤ F R := polynomial_rings_le_lem_80 g 0 R
  have mvpoly_poly_eq_lem_1986 : 65536 ≤ F R := le_trans h.1 l
  have mvpolyPolyDef_182 : ∀ c, aeval m.z (monomial c (1 : AlgebraicNumbers)) = m.prod_eq_lem_2 c := fun c => by rw [aeval_monomial, map_one, one_mul]; rfl
  obtain ⟨G, g1, g2⟩ : ∃ G : Finset (MvPolynomial m.κ AlgebraicNumbers), G.card ≤ F (F R) ∧
      ∀ P, P ∈ G ↔ PolynomialRingsNs8 (F R) P ∧ (aeval m.z P = 0 ∨ ∃ c ∈ m.χ, monomial c 1 = P) := by
    obtain ⟨f, n⟩ := PolynomialRingsNs1080.mvpoly_poly_card_le_lem_4 (σ := m.κ) (PolynomialRingsNs1080.poly_abs_le_lem_6 (K := AlgebraicNumbers) (F R)) (F R)
    exact ⟨f.toFinset.filter _, (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ f).ge.trans (n.trans ((artin_galois_le_of_nat_deg_lem ((PolynomialRingsNs1080.ncard_abs_le_lem_44 _).trans
      (Nat.le_add_right _ 2)) ((artin_galois_le_of_nat_deg_lem (x := F R) (by omega) (h.2.1.trans (by omega))).trans ((polynomial_rings_le_lem_384 2 _).trans (Nat.le_add_right _ 2)))).trans
        ((mvpoly_poly_le_lem_174 (k := 4) mvpoly_poly_eq_lem_1986).trans (polynomial_rings_le_lem_80 g 1 _))))), fun P => Finset.mem_filter.trans (and_congr_left' f.mem_toFinset)⟩
  obtain ⟨N, u, e⟩ := o i
  choose P q using fun c => m.core_arithmetic_le_lem_2526 (S := (aeval m.z : _ →ₐ[AlgebraicNumbers] T.R).range.toSubring) (fun c _ => Subalgebra.algebraMap_mem _ c)
    (fun i => ⟨X i, aeval_X _ i⟩) (u c).2
  replace q : ∀ c, aeval m.z (P c) = u c := q
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show X i ^ N ∈ Ideal.span (Set.range (Subtype.val : G → _)) by
    rw [← sub_add_cancel (X i ^ N) (∑ c ∈ m.χ, P c * monomial c 1)]
    refine add_mem (((ne T m R h).1.trans_le (Ideal.span_mono (t := .range (Subtype.val : G → _)) fun P k =>
      ⟨⟨P, (g2 P).2 ⟨k.1, .inl k.2⟩⟩, rfl⟩)) (RingHom.mem_ker.2 (by
      simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, q, mvpolyPolyDef_182, e, sub_self]))) (sum_mem fun c k => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨⟨_, (g2 _).2 ⟨⟨(totalDegree_monomial_le _ _).trans (((m.deg_lt_fld_2.2 c k).trans_le h.2.2.1).trans l), fun d => ?_⟩,
          .inr ⟨c, k, rfl⟩⟩⟩, rfl⟩))
    rw [coeff_monomial]
    split_ifs
    exacts [by simpa using polynomial_rings_le_of_abs_lem_8 (K := AlgebraicNumbers) (R := F R) (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega), polynomial_rings_le_lem_102 (by omega)])
  replace hx : ∀ j, ((of fun (_ : Unit) (j : G) => j.1) *ᵥ x) j = X i ^ N := fun _ => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hx
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := fl m.κ Unit G _ (of fun _ j => j.1) (mvpoly_poly_eq_lem_1986.trans (polynomial_rings_le_lem_80 g 0 _)) (h.2.1.trans (l.trans (polynomial_rings_le_lem_80 g 0 _)))
    ((Fintype.card_coe G).trans_le g1) (fun _ j => polynomial_rings_eq_lem_1320 ((g2 _).1 j.2).1 (polynomial_rings_le_lem_80 g 0 _)) p a b V c ⊤ le_top x fun j d => ⟨by
      rw [hx, X_pow_eq_monomial, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _], trivial⟩
  have : m.z i ^ N ∈ Submodule.span (m.A V ⊤) (m.prod_eq_lem_2 '' m.χ) := by
    rw [← aeval_X (R := AlgebraicNumbers) m.z i, ← map_pow, ← hx (), ← core_arithmetic_le_lem_1694, mulVec, dotProduct, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, mul_comm]
    refine Submodule.smul_mem _ (⟨aeval m.z (y j), ?_⟩ : m.A V ⊤) (?_ : aeval m.z j.1 ∈ _)
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (m.matrix_linear_mem_lem_932 (y2 j d).1) (m.matrix_linear_mem_lem_1684 V d)
    obtain k | ⟨c, k, k'⟩ := ((g2 _).1 j.2).2
    · rw [k]; exact zero_mem _
    · rw [← k', mvpolyPolyDef_182]; exact Submodule.subset_span ⟨c, k, rfl⟩
  exact ⟨N, ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 this).imp fun _ => Eq.symm⟩
omit g in
theorem mvpoly_poly_eq_lem_1956 {α β : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] {S : β × α → Prop} (h : IsArtinGaloisEqPred1512 R S) : IsArtinGaloisEqPred1512 R fun w : α × β => S w.swap := fun _ a _ a' e =>
  have k : ∀ (a : α × β) (P : MvPolynomial (MatrixLinearNs44.ι ℂ (β × α)) ℂ), PureShimuraBounds.ev a (rename Sum.swap P) = PureShimuraBounds.ev a.swap P := fun a P =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  h () a.swap () a'.swap fun P Q p q => by
    rw [← k a P, ← k a Q, ← k a' P, ← k a' Q]
    exact e _ _ (artin_galois_prop_of_mvpoly_poly_lem_46 Sum.swap_leftInverse.injective p) (artin_galois_prop_of_mvpoly_poly_lem_46 Sum.swap_leftInverse.injective q)
theorem subsetLogPrice (en : IsMatrixLinearExistsPred330 F) (convexMeasureDef_320 : IsMatrixExistsPred116 F) (h : MatrixLinearNs14 m R) {m' : T.MatrixLinearNs1644} (h' : MatrixLinearNs14 m' R) {γ : T.G} {ξ : T.X} (j : GeneralPosition ξ) (s : PolynomialRingsNs1066 m R m' γ) :
    PolynomialRingsNs1066 m' (F (F (F R))) m γ⁻¹ := fun i => by
  have l : R ≤ F R := polynomial_rings_le_lem_80 g 0 R
  have w := K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386 (m'.κ → ℂ) (m.κ → ℂ) (F R) (le_trans h.1 l) (ideal_prime_card_le_lem.trans_le (h'.2.1.trans l)) (ideal_prime_card_le_lem.trans_le (h.2.1.trans l)) _
    (mvpoly_poly_eq_lem_1956 (convexMeasureDef_320 T m R h _ _ h'.2.1 s)) () (polynomial_rings_eq_lem_4492 m' (γ • ξ)) (polynomial_rings_eq_lem_4492 m ξ) ⟨ξ, Prod.ext rfl (funext fun i => matrixLinearDef_252 γ ξ (m'.z i))⟩
  have artin_galois_mem_lem_526 := Set.Finite.pi' fun i => convex_measure_eq_lem_120 m' (T.ρ γ (m.z i)) (γ • ξ)
  replace w := matrix_linear_eq_lem_7370 (w.2 (artin_galois_mem_lem_526.countable.mono (by
    rintro b ⟨x, e⟩ i
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨γ • x, (funext fun i => (matrixLinearDef_252 γ x (m'.z i)).symm).trans e, T.matrix_linear_eq_lem_3452 γ (m.z i) x⟩))).1 (polynomial_rings_le_lem_80 g 2 (F R))
  refine (en T m' _ (polynomial_rings_le_lem_500 h' (l.trans (polynomial_rings_le_lem_80 g 0 (F R)))) _).1 (γ • ξ) (fun _ _ e => (T.ρ γ⁻¹).injective (j (by rw [matrixLinearDef_252, matrixLinearDef_252]; exact e))) ?_
  rw [matrixLinearDef_252, inv_smul_smul]
  exact fun _ => w (i, ())
theorem mvpoly_poly_ideal_mem_lem_2 (matrix_linear_le_lem_1054 : PureShimura.ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32) (r1 : IsMatrixLinearEqPred1538 F) (fl : IsPolynomialRingsExistsPred F) (ne : IsPolynomialRingsExistsPred142 F) (en : IsMatrixLinearExistsPred330 F) (convexMeasureDef_320 : IsMatrixExistsPred116 F) : M.IsMatrixLinearEventuallyPred32 (IsCombinatoricsGraphLePred60 F) := fun T m R h => by
  have x : ∀ j, j ≤ 99 → F^[j] R ≤ IsCombinatoricsGraphLePred60 F R := fun j h => abs_exists_lem g j h
  refine ⟨fun m' γ h' s => ?_, fun x k p a b V c => supp_val_iff_lem.2 ⟨fun i => ?_, ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1.imp fun _ => .imp_right fun u i w => ?_⟩,
    fun o => polynomial_rings_le_lem_1060 (matrix_linear_exists_lem_198 g fl ne h o) (x 3 (by omega))⟩
  rotate_left
  · exact (TensorLiouvilleNs134.val_eq_zero_of_prime_lem (z := polynomial_rings_eq_lem_4492 m x i) K.CoreArithmeticNs186.norm_le_lem_130 a b c (k (i, ()))).trans_le (by split_ifs <;> simp)
  · exact (map_one _).trans_le ((TensorLiouvilleNs134.val_eq_zero_of_prime_lem (z := polynomial_rings_eq_lem_4492 m x i) K.CoreArithmeticNs186.norm_le_lem_130 a b c (k (i, ()))).trans (if_neg (u i w))).ge
  have l : R ≤ F R := polynomial_rings_le_lem_80 g 0 R
  have sqrtNormIntegralDef : R ≤ F (F R) := l.trans (polynomial_rings_le_lem_80 g 0 (F R))
  have core_arithmetic_le_lem_5916 : F (F (F R)) ≤ IsCombinatoricsGraphLePred60 F R := x 3 (by omega)
  have core_arithmetic_le_lem_5742 : F (F R) ≤ IsCombinatoricsGraphLePred60 F R := x 2 (by omega)
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (F R) := le_trans h.1 l
  have c := ideal_prime_card_le_lem.trans_le (h.2.1.trans l)
  have c' := ideal_prime_card_le_lem.trans_le (h'.2.1.trans l)
  obtain ⟨-, ⟨ξ, j⟩, -⟩ := ne T m R h
  have IsMvpolyPolyCoeffNeZeroPred : ∀ x, ArtinGaloisNs2632 ℂ (F R) (polynomial_rings_eq_lem_4492 m x) (polynomial_rings_eq_lem_4492 m' (γ • x)) := fun x i => by
    have := ((en T m R h _).2 (s i.1)).1 x
    rw [matrixLinearDef_252] at this
    exact this ()
  have s' := subsetLogPrice g en convexMeasureDef_320 h h' j s
  refine ⟨fun i => polynomial_rings_eq_lem_4984 (s' i) core_arithmetic_le_lem_5916, fun f k => polynomial_rings_eq_lem_4984 ((en T m _ (polynomial_rings_le_lem_500 h sqrtNormIntegralDef) _).1 ξ j ?_) core_arithmetic_le_lem_5916, fun x k i => polynomial_rings_le_lem_1476
    (K.CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 _ _ _ mvpoly_poly_eq_lem_1986 c c' (polynomial_rings_eq_lem_4492 m x) (polynomial_rings_eq_lem_4492 m' (γ • x)) (fun i => polynomial_rings_le_lem_1476 (k i) l) (IsMvpolyPolyCoeffNeZeroPred x) i) ((polynomial_rings_le_lem_80 g 1 (F R)).trans core_arithmetic_le_lem_5742),
    fun p a b V d => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun x => ?_⟩⟩
  · rw [matrixLinearDef_252]
    exact r1 _ _ _ mvpoly_poly_eq_lem_1986 c c' _ _ _ (IsMvpolyPolyCoeffNeZeroPred ξ) (polynomial_rings_eq_lem_1732 (((en T m' R h' f).2 k).1 (γ • ξ)))
  · rw [← core_arithmetic_le_lem_14 γ⁻¹ f, inv_inv]
    exact polynomial_rings_mem_lem_564 (T.ρ γ⁻¹).toAlgHom (fun i => polynomial_rings_le_lem_1060 ((en T m R h _).2 (s i)).2.1 (sqrtNormIntegralDef.trans core_arithmetic_le_lem_5742) p a b V d) k
  · rw [← inv_inv γ]
    exact polynomial_rings_mem_lem_564 (T.ρ γ⁻¹⁻¹).toAlgHom (fun i => polynomial_rings_le_lem_1060 ((en T m' _ (polynomial_rings_le_lem_500 h' (sqrtNormIntegralDef.trans (polynomial_rings_le_lem_80 g 0 (F (F R))))) _).2 (s' i)).2.1 core_arithmetic_le_lem_5916 p a b V d) k
  have e : ∀ V x, (m'.ArtinGaloisNs1088 V (γ • x) ↔ m.ArtinGaloisNs1088 V x) ↔ (CoreArithmeticNs3006 m'.χ V (fun i => T.ev x (T.ρ γ⁻¹ (m'.z i))) ↔ CoreArithmeticNs3006 m.χ V (polynomial_rings_eq_lem_4492 m x)) := fun V x => by
    simp only [matrixLinearDef_252, supp_val_iff_lem]; rfl
  exact (e V x).2 (polynomial_rings_le_lem_1060 (matrixLinearDef_1292 g convexMeasureDef_320 h _ h'.2.1 s (fun V w => CoreArithmeticNs3006 m'.χ V w.2 ↔ CoreArithmeticNs3006 m.χ V w.1) (fun _ _ _ _ k u =>
    (k.poly_coeff_mem_of_mvpoly_lem _ fun i => .inr (i, ())).symm.trans (u.trans (k.poly_coeff_mem_of_mvpoly_lem _ fun i => .inl (i, ())))) (ArtinGaloisNs1208.artin_galois_eq_lem_722 ((matrix_linear_le_lem_1054 T m m').1 γ)
      fun _ V k x => (e V x).1 (k.2 x))) core_arithmetic_le_lem_5742 p a b V d x)
end PureShimuraBounds.M.PolynomialRingsNs898
