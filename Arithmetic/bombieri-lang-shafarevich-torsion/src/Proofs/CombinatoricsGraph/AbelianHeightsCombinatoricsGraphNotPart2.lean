module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.AbelianHeightsShapeWittSubspaceEq
public import Proofs.WittSubspace.AbelianHeightsProductWittMvpolyPoly
public import Proofs.PolynomialRings.AbelianHeightsTotDegLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem combinatorics_graph_not_lem_4 {c c' : Bool} {t : SharpForm 𝒞 d₀ d'}
    (h : absDef_458 c t) (hc : c' ≠ c) : ¬ absDef_458 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;>
    (simp_all only [ne_eq, absDef_458]; try exact fun h' => hc h'.symm)

private def polyDef_94 (t : SharpForm 𝒞 d₀ d') : ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') :=
  ⟨(t, 0), by simp [primeDef_182]⟩

private def polyDef_116 (K : Type) [CommRing K] (c : Bool) :
    Polynomial (CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d')) :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (polyDef_94 (wittSubspaceDef_634 c k)) *
    X (polyDef_94 (den c)) ^ (d' - 1 - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

private def polyPolyDef_14 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d'))) : Polynomial (CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d')) :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (H.coeff k * X (polyDef_94 (den c)) ^ (D - k)) * Polynomial.X ^ k

private theorem combinatorics_graph_eq_of_poly_lem_6 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    detDef_34 (c.map f) d (h.map f) = f (detDef_34 c d h) := by
  unfold detDef_34
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [matrixDef_448, matrixCoeffDef_8, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private theorem matrix_det_eq_of_poly_nat_deg_lem {R : Type*} [CommRing R] {c : Polynomial R}
    (hc : c.Monic)
    {d : ℕ} (hd : c.natDegree = d) (h : Polynomial R) :
    detDef_34 c d h = (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis
      (AdjoinRoot.mk c h)).det := by
  subst hd
  have hM : matrixDef_448 c c.natDegree h =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis (AdjoinRoot.mk c h) := by
    refine Matrix.ext fun i j => ?_
    erw [Algebra.leftMulMatrix_eq_repr_mul]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm]
    rfl
  rw [detDef_34, hM]
  rfl

private theorem poly_det_eq_of_matrix_lem {L : Type*} [Field L] [IsAlgClosed L] {n : Type*}
    [Fintype n] [DecidableEq n] {d : ℕ} (hn : Fintype.card n = d) (A : Matrix n n L)
    (r : Fin d → L)
    (hA : A.charpoly = ∏ σ, (Polynomial.X - Polynomial.C (r σ))) (h : Polynomial L) :
    (Polynomial.aeval A h).det = ∏ σ, h.eval (r σ) := by
  have hsplit : Polynomial.C h.leadingCoeff *
      (h.roots.map fun β => Polynomial.X - Polynomial.C β).prod = h :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  obtain ⟨a, s, rfl⟩ : ∃ (a : L) (s : Multiset L), h = Polynomial.C a *
      (s.map fun β => Polynomial.X - Polynomial.C β).prod := ⟨_, _, hsplit.symm⟩
  have hβ : ∀ β : L, (A - Polynomial.aeval A (Polynomial.C β)).det =
      ∏ σ, (r σ - β) := by
    intro β
    have h1 := Matrix.eval_charpoly A β
    rw [hA, Polynomial.eval_prod] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [Polynomial.aeval_C, show algebraMap L (Matrix n n L) β = Matrix.scalar n β from rfl,
      show A - Matrix.scalar n β = -(Matrix.scalar n β - A) by abel, Matrix.det_neg, ← h1, hn,
      show (fun σ => r σ - β) = fun σ => -(β - r σ) by funext σ; ring, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  clear hsplit
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.aeval_C,
      Polynomial.eval_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show algebraMap L (Matrix n n L) a = Matrix.scalar n a from rfl, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hn]
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, Matrix.det_mul, ih,
      map_sub, Polynomial.aeval_X, hβ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem poly_prod_eq_lem_8 {K : Type*} [Field K] {d : ℕ} (r : Fin d → K)
    (h : Polynomial K) :
    detDef_34 (∏ σ, (Polynomial.X - Polynomial.C (r σ))) d h = ∏ σ, h.eval (r σ) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have h_step_hyp_18768 : (∏ σ, (Polynomial.X - Polynomial.C (r σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (r σ)
  rw [← combinatorics_graph_eq_of_poly_lem_6 _ h_step_hyp_18768, map_prod]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set c' := ∏ σ, (Polynomial.X - Polynomial.C (algebraMap K (AlgebraicClosure K) (r σ)))
  have hc' : c'.Monic := Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hd : c'.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  rw [matrix_det_eq_of_poly_nat_deg_lem hc' hd, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply,
    poly_det_eq_of_matrix_lem (by simp [hd]) _ (fun σ => algebraMap K (AlgebraicClosure K) (r σ))]
  · simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  · rw [← AdjoinRoot.powerBasis'_gen hc', charpoly_leftMulMatrix,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hc'.ne_zero, hc'.leadingCoeff, inv_one,
      map_one, mul_one]

private theorem witt_poly_le_of_prime_lem (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth) (hP : 𝒞.IsPrimePropPred4 p g e b P)
    (c : Bool) : ∃ H : Polynomial (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d')),
      H.natDegree ≤ p * IsPolynomialRingsLePred196 d₀ d' g e a ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, absDef_4 c v.1.1) ∧
      ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
        (ρ : WittVector p S),
        (∀ i, wittDef_36 x
          (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
        IsUnit ((x (den c)).coeff 0) →
        ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval ρ = 0 →
        (x (den c)).coeff 0 ^ (p * IsPolynomialRingsLePred196 d₀ d' g e a) * coreArithmeticDef_1616 g a b a₀ c P x ρ =
          (H.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x).toRingHom).eval (ρ.coeff 0) := by
  obtain ⟨H, IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_15176, hH⟩ := poly_prime_ne_zero_of_deg_lem c (p * IsPolynomialRingsLePred196 d₀ d' g e a)
    (mvpolyPolyProdDef_22 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) p g a b a₀ c P)
    (fun u => deg_prop_of_prime_lem_2 𝒞 d₀ d' g e b a p a₀ c P hP u) polynomial_rings_mem_of_prime_lem_16
  refine ⟨H, IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_15176, fun S _ _ x ρ log_height_finrank_le_lem_62 hu hρ => ?_⟩
  rw [hH x (ρ.coeff 0) hu.ne_zero, witt_subspace_prop_of_witt_prime_lem_12 hP x ρ log_height_finrank_le_lem_62 hu hρ]

private theorem combinatorics_graph_lt_of_poly_coeff_lem {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  classical
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, ite_eq_right (Nat.ne_of_lt h), zero_add, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · simp only [add_zero]
    · intro k _
      rw [ite_eq_right]
      intro hk
      exact h (hk ▸ k.2)

private theorem combinatorics_graph_prop_lem_380 (K : Type) [CommRing K] (c : Bool) :
    (polyDef_116 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c).Monic := by
  unfold polyDef_116
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem combinatorics_graph_eq_of_prime_lem_88 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) {c : Bool} {t : SharpForm 𝒞 d₀ d'}
    (h : absDef_458 c t) : wittDef_106 x t = x t * Ring.inverse (x (den c)) := by
  unfold wittDef_106
  cases c
  · rw [ite_eq_right (combinatorics_graph_not_lem_4 h (by decide)), ite_eq_left h]
  · rw [ite_eq_left h]

private theorem poly_coeff_eq_of_witt_lem {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (c : Bool) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S) (hu : IsUnit ((x (den c)).coeff 0))
    (hs : (polySumDef c).map (wittDef_36 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ))) :
    (polyDef_116 (MatrixLinearNs370.AlgClosureLoc6 p) c).map
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d') x).toRingHom =
      ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  have core_arithmetic_le_lem_1142 : (x (den c)).coeff 0 ≠ 0 := hu.ne_zero
  have hw : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ core_arithmetic_le_lem_1142
  have hinv : (Ring.inverse (x (den c))).coeff 0 = ((x (den c)).coeff 0)⁻¹ := by
    have h1 : (Ring.inverse (x (den c))).coeff 0 * (x (den c)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.inverse_mul_cancel _ hw, WittVector.one_coeff_zero]
    exact eq_inv_of_mul_eq_one_left h1
  have hφ : ∀ t,
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d') x).toRingHom (X (polyDef_94 t)) =
        (x t).coeff 0 := by
    intro t
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  set q := ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).map
    (WittVector.constantCoeff (p := p) (R := S)) with hq
  have h_step_hyp_62418 : q = ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0)) := by
    rw [hq, hs, Polynomial.map_prod]
    simp [Polynomial.map_sub, WittVector.constantCoeff_apply]
  have h_nat_deg_hyp_38 : q.natDegree = d' := by
    rw [h_step_hyp_62418, Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    simp
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ s : Finset (Fin d'),
      (∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0))).scaleRoots
          ((x (den c)).coeff 0) =
        ∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.one_scaleRoots]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, ih, Polynomial.X_sub_C_scaleRoots]
  rw [← nat_deg_eq_of_mvpoly_poly_lem_12 Finset.univ, ← h_step_hyp_62418]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, h_nat_deg_hyp_38, hq, Polynomial.coeff_map,
    Polynomial.coeff_map]
  unfold polyDef_116 polySumDef
  rw [combinatorics_graph_lt_of_poly_coeff_lem, combinatorics_graph_lt_of_poly_coeff_lem]
  by_cases h : i < d'
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_pow, hφ]
    rw [wittDef_36, MvPolynomial.eval₂Hom_X',
      combinatorics_graph_eq_of_prime_lem_88 x (c := c) (t := wittSubspaceDef_634 c ⟨i, h⟩) rfl,
      WittVector.constantCoeff_apply, WittVector.mul_coeff_zero, hinv]
    have he : d' - i = (d' - 1 - i) + 1 := by omega
    rw [he, pow_succ]
    field_simp
  · rw [dite_eq_right h, dite_eq_right h]
    split_ifs with h2
    · subst h2
      simp
    · simp

private theorem combinatorics_graph_eq_of_poly_nat_deg_lem {K S : Type} [CommRing K] [CommRing S]
    (φ : CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d') →+* S)
    (c : Bool) {D : ℕ} {H : Polynomial (CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d'))} (hD : H.natDegree ≤ D)
    (r : S) :
    ((polyPolyDef_14 c D H).map φ).eval (r * φ (X (polyDef_94 (den c)))) =
      φ (X (polyDef_94 (den c))) ^ D * (H.map φ).eval r := by
  unfold polyPolyDef_14
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (n := D + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
    map_pow, Polynomial.coeff_map]
  have hp : φ (X (polyDef_94 (den c))) ^ D =
      φ (X (polyDef_94 (den c))) ^ (D - k) * φ (X (polyDef_94 (den c))) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hp, mul_pow]
  ring

private theorem combinatorics_graph_mem_of_poly_coeff_lem_4 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d')))
    (hH : ∀ k, ∀ v ∈ (H.coeff k).vars, absDef_4 c v.1.1) :
    ∀ v ∈ (detDef_34 (polyDef_116 K c) d' (polyPolyDef_14 c D H)).vars, absDef_4 c v.1.1 := by
  set A := MvPolynomial.supported K {v : ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') | absDef_4 c v.1.1} with hA
  set ι : A →+* CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d') := A.val.toRingHom with hι
  have hX : ∀ t : SharpForm 𝒞 d₀ d', absDef_4 c t → (X (polyDef_94 t) : CoreArithmeticNs16 K _) ∈ A :=
    fun t ht => by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (X (polyDef_94 t) : CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d')) 0]
        exact A.zero_mem
      · exact MvPolynomial.X_mem_supported.2 ht
  have hC : ∀ a ∈ A, Polynomial.C a ∈ Polynomial.lifts ι :=
    fun a ha => Polynomial.C_mem_lifts ι ⟨a, ha⟩
  have hm : polyDef_116 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ Polynomial.lifts ι := by
    unfold polyDef_116
    refine Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts ι _)
      (Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _ (A.mul_mem
        (hX (wittSubspaceDef_634 c k) rfl) (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _))
  have hh : polyPolyDef_14 c D H ∈ Polynomial.lifts ι := by
    unfold polyPolyDef_14
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      (hC _ (A.mul_mem ?_ (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _)
    exact MvPolynomial.mem_supported.2 fun v core_arithmetic_eq_lem_15176 => hH k v core_arithmetic_eq_lem_15176
  obtain ⟨q', hq', -, h_step_hyp_18768⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hm (combinatorics_graph_prop_lem_380 K c)
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts _).1 hh
  have key : detDef_34 (polyDef_116 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c) d'
      (polyPolyDef_14 c D H) ∈ A := by
    rw [← hq', ← hh', combinatorics_graph_eq_of_poly_lem_6 ι h_step_hyp_18768]
    exact (detDef_34 q' d' h').2
  intro v core_arithmetic_eq_lem_15176
  exact MvPolynomial.mem_supported.1 key core_arithmetic_eq_lem_15176

private theorem combinatorics_graph_prop_of_prime_lem_22 (𝒞 : Cone) (d₀ d' g e b a k : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth) (hP : 𝒞.IsPrimePropPred4 p g e b P)
    (c : Bool) : ∃ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'),
      IsPrimePropPred24 (d₀ := d₀) (d' := d') p g a b
        (2 * IsPolynomialRingsLePred196 d₀ d' g e a * d' + k) a₀ c P R ∧
        ∀ v ∈ R.vars, absDef_4 c v.1.1 := by
  set a₁ := IsPolynomialRingsLePred196 d₀ d' g e a with ha₁
  obtain ⟨H, IsPolyCoeffNatDegLePred6, h_step_hyp_55882, hH⟩ := witt_poly_le_of_prime_lem 𝒞 d₀ d' g e b a a₀ p P hP c
  rw [← ha₁] at IsPolyCoeffNatDegLePred6 hH
  refine ⟨detDef_34 (polyDef_116 (MatrixLinearNs370.AlgClosureLoc6 p) c) d' (polyPolyDef_14 c (p * a₁) H) *
    X (polyDef_94 (den c)) ^ (p * k), ?_, ?_⟩
  · intro S _ _ x ρ log_height_finrank_le_lem_62 hu hs
    set φ := (ev (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d') x).toRingHom with hφ
    have hn : φ (X (polyDef_94 (den c))) = (x (den c)).coeff 0 := by
      rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
      rfl
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ σ,
        ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval (ρ σ) = 0 := by
      intro σ
      rw [hs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
    have h1 : (ev (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d') x)
        (detDef_34 (polyDef_116 (MatrixLinearNs370.AlgClosureLoc6 p) c) d' (polyPolyDef_14 c (p * a₁) H) *
          X (polyDef_94 (den c)) ^ (p * k)) =
        φ (detDef_34 (polyDef_116 (MatrixLinearNs370.AlgClosureLoc6 p) c) d' (polyPolyDef_14 c (p * a₁) H)) *
          φ (X (polyDef_94 (den c))) ^ (p * k) := by
      rw [← map_pow, ← map_mul]
      rfl
    rw [h1, hn, ← combinatorics_graph_eq_of_poly_lem_6 φ (combinatorics_graph_prop_lem_380 _ c), poly_coeff_eq_of_witt_lem c x ρ hu hs,
      poly_prod_eq_lem_8]
    have h2 : ∀ σ,
        ((polyPolyDef_14 c (p * a₁) H).map φ).eval ((ρ σ).coeff 0 * (x (den c)).coeff 0) =
        (x (den c)).coeff 0 ^ (p * a₁) * ((x (den c)).coeff 0 ^ (p * a₁) *
          coreArithmeticDef_1616 g a b a₀ c P x (ρ σ)) := by
      intro σ
      rw [← hn, combinatorics_graph_eq_of_poly_nat_deg_lem φ c IsPolyCoeffNatDegLePred6, hn, hH S x (ρ σ) log_height_finrank_le_lem_62 hu (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)]
    simp_rw [h2]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · classical
    intro v core_arithmetic_eq_lem_15176
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ core_arithmetic_eq_lem_15176) with h | h
    · exact combinatorics_graph_mem_of_poly_coeff_lem_4 c _ H h_step_hyp_55882 v h
    · have h' := MvPolynomial.vars_pow _ _ h
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at h'
      subst h'
      rfl

private theorem combinatorics_graph_eq_lem_1348 :
    Primrec₂ fun N a : ℕ => 2 * IsPolynomialRingsLePred196 N N N N a * N := by
  have matrix_linear_le_lem_250 : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x + h x :=
    fun hf hh => Primrec.nat_add.comp hf hh
  have hmul : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x * h x :=
    fun hf hh => Primrec.nat_mul.comp hf hh
  change Primrec fun x : ℕ × ℕ => 2 * IsPolynomialRingsLePred196 x.1 x.1 x.1 x.1 x.2 * x.1
  unfold IsPolynomialRingsLePred196
  repeat (first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _ |
    refine matrix_linear_le_lem_250 ?_ ?_ | refine hmul ?_ ?_)

theorem combinatorics_graph_le_lem_1542 : IsComputableExistsPred160 := by
  refine ⟨fun N a => 2 * IsPolynomialRingsLePred196 N N N N a * N, fun _ _ => 0,
    combinatorics_graph_eq_lem_1348.to_comp, (Primrec₂.const 0).to_comp, ?_⟩
  intro 𝒞 N d₀ d' g e b a a₀ h₀ h' hg he _ p _ _ _ P hP c
  have hle : 2 * IsPolynomialRingsLePred196 d₀ d' g e a * d' ≤ 2 * IsPolynomialRingsLePred196 N N N N a * N :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (polynomial_rings_le_lem_874 h₀ h' hg he le_rfl)) h'
  obtain ⟨R, hR, core_arithmetic_eq_lem_15176⟩ := combinatorics_graph_prop_of_prime_lem_22 𝒞 d₀ d' g e b a
    (2 * IsPolynomialRingsLePred196 N N N N a * N - 2 * IsPolynomialRingsLePred196 d₀ d' g e a * d') a₀ p P hP c
  rw [Nat.add_sub_cancel' hle] at hR
  exact witt_subspace_exists_of_prime_lem_12 hR core_arithmetic_eq_lem_15176

end Arithmetic2.AbelianHeights
