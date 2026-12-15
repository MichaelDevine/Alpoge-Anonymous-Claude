module
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106
import Proofs.WittSubspace.WittSubspaceNs882WittSubspaceEq
import Proofs.WittSubspace.WittSubspaceNs882PolynomialRingsLe

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ideal_eq_lem_354 (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {z z' : ArtinGaloisNs1088 p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [ideal_eq_lem_354, ideal_eq_lem_354]
  exact WittSubspaceNs882.witt_coeff_iff_lem_8.1 (h v.1.1) v.1.2 v.2

theorem witt_eq_lem_238 (φ : S →ₐ[K] S') (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    φ (ev K dep z Q) = ev K dep (ArtinGaloisNs1088.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (ArtinGaloisNs1088.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, ideal_eq_lem_354, ideal_eq_lem_354, ArtinGaloisNs1088.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem ArtinGaloisNs1088.witt_eq_lem_4 (f : S →+* S') (x y : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088.map f (x + y) = ArtinGaloisNs1088.map f x + ArtinGaloisNs1088.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem ArtinGaloisNs1088.witt_eq_lem_34 (f : S →+* S') (z : ι → ℤ) : ArtinGaloisNs1088.map f (wittDef_82 p S z) = wittDef_82 p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem witt_eq_lem_228 (z : ArtinGaloisNs1088 p ι S) (l : ι) :
    WittVector.truncate (dep l) (ArtinGaloisNs1088.map (ev K dep z : CoreArithmeticNs16 K dep →+* S) (threeSiteGhzOrWittVar p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 hj]
  exact ideal_eq_lem_354 z _

theorem witt_subspace_eq_lem_1172 (Q : CoreArithmeticNs16 K dep) : ev K dep (threeSiteGhzOrWittVar p dep K) Q = Q := by
  have : ev K dep (threeSiteGhzOrWittVar p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, WittSubspaceNs882.witt_coeff_le_lem_6]
    rfl
  exact DFunLike.congr_fun this Q

theorem polynomial_rings_iff_lem_318 (Q : CoreArithmeticNs16 K dep) : ev K dep (0 : ArtinGaloisNs1088 p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : ArtinGaloisNs1088 p ι K) = aeval (0 : ConvexMeasureNs106 dep → K) := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem witt_eq_lem_16 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (wittDef_82 p S z l) = WittVector.truncate n (wittDef_82 p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : wittDef_82 p S z' l = wittDef_82 p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [wittDef_82, wittDef_82, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem witt_coeff_eq_lem_84 (z : ι → ℤ) (l : ι) : (wittDef_82 p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem coeff_eq_lem_280 (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) : D p K I Q = (core_arithmetic_eq_of_prime_lem_4 p dep K Q).coeff I := rfl

private theorem ArtinGaloisNs1088.matrix_eq_lem_46 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : ArtinGaloisNs1088 p ι A) : ArtinGaloisNs1088.map g (ArtinGaloisNs1088.map f z) = ArtinGaloisNs1088.map (g.comp f) z := by
  funext l
  ext j
  simp only [ArtinGaloisNs1088.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem ArtinGaloisNs1088.core_arithmetic_eq_zero_lem_6 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    ArtinGaloisNs1088.map f (0 : ArtinGaloisNs1088 p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem witt_subspace_eq_lem_630 {A B : Type} [CommRing A] [CommRing B] (f : CoreArithmeticNs16 A dep →+* CoreArithmeticNs16 B dep)
    (hf : ∀ v, f (X v) = X v) : ArtinGaloisNs1088.map f (threeSiteGhzOrWittVar p dep A) = threeSiteGhzOrWittVar p dep B := by
  funext l
  ext1 j
  rw [ArtinGaloisNs1088.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 hj, WittSubspaceNs882.witt_coeff_eq_lem_34 hj, hf]
  · simp [threeSiteGhzOrWittVar, hj]

omit [Fact p.Prime] in
private theorem mvpoly_poly_eq_lem_1072 (Q : CoreArithmeticNs16 K dep) :
    ev K dep (threeSiteGhzOrWittVar p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (threeSiteGhzOrWittVar p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, WittSubspaceNs882.witt_coeff_le_lem_6, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def mvpoly_poly_eq_lem_28 (x η : ArtinGaloisNs1088 p ι S) : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem witt_subspace_eq_lem_372 (x η : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    mvpoly_poly_eq_lem_28 dep K x η (core_arithmetic_eq_of_prime_lem_4 p dep K Q) = ev K dep (x + η) Q := by
  rw [core_arithmetic_eq_of_prime_lem_4, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, mvpoly_poly_eq_lem_28, aevalTower_comp_C, witt_eq_lem_228]
  congr 1
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1088 (x η : ArtinGaloisNs1088 p ι S) (I : CombinatoricsGraphNs4 dep) (R : CoreArithmeticNs16 K dep) :
    mvpoly_poly_eq_lem_28 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, mvpoly_poly_eq_lem_28, aevalTower_C]
  simp only [map_pow, aevalTower_X, ideal_eq_lem_354]

omit [Fact p.Prime] in
private theorem coeff_sum_mem_of_supp_lem (x η : ArtinGaloisNs1088 p ι S) {G : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep} {s : Finset (CombinatoricsGraphNs4 dep)} (hs : G.support ⊆ s) :
    mvpoly_poly_eq_lem_28 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => witt_subspace_eq_lem_1088 x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem deriv_sum_eq_of_mvpoly_poly_lem_4 (x η : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) {s : Finset (CombinatoricsGraphNs4 dep)} (hs : (core_arithmetic_eq_of_prime_lem_4 p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← witt_subspace_eq_lem_372, coeff_sum_mem_of_supp_lem x η hs]
  rfl

private theorem coeff_eq_lem_798 (x : ArtinGaloisNs1088 p ι S) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    (ev K dep (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S dep) x + threeSiteGhzOrWittVar p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (core_arithmetic_eq_of_prime_lem_4 p dep K Q) =
      ev K dep (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S dep) x + threeSiteGhzOrWittVar p dep S) Q := by
    rw [core_arithmetic_eq_of_prime_lem_4, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46,
      witt_subspace_eq_lem_630 (A := CoreArithmeticNs16 K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
    rw [ArtinGaloisNs1088.map, ArtinGaloisNs1088.map, WittVector.map_coeff, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 hj]
    exact (map_C _ _).trans (congrArg C (ideal_eq_lem_354 x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem witt_subspace_eq_lem_1384 : D p K (0 : CombinatoricsGraphNs4 dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (mvpoly_poly_eq_lem_28 dep K (threeSiteGhzOrWittVar p dep K) 0 : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep →+* CoreArithmeticNs16 K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, mvpoly_poly_eq_lem_28, aevalTower_C, witt_subspace_eq_lem_1172, constantCoeff_C]
    · rw [RingHom.coe_coe, mvpoly_poly_eq_lem_28, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := witt_subspace_eq_lem_372 (threeSiteGhzOrWittVar p dep K) 0 Q
  rw [add_zero, witt_subspace_eq_lem_1172, ← RingHom.coe_coe, h] at h'
  exact h'

theorem coeff_eq_lem_818 (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← polynomial_rings_iff_lem_318 (p := p), ← coeff_eq_lem_798, ArtinGaloisNs1088.core_arithmetic_eq_zero_lem_6, zero_add, witt_subspace_eq_lem_1172]

theorem sum_mem_lem_210 [DecidableEq ι] (I : CombinatoricsGraphNs4 dep) (Q R : CoreArithmeticNs16 K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [coeff_eq_lem_280, map_mul, coeff_mul]
  rfl

theorem supp_exists_lem_6 [DecidableEq ι] {I a : CombinatoricsGraphNs4 dep} {Q : CoreArithmeticNs16 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, absDef_436 p b = absDef_436 p a + absDef_436 p I := by
  exact WittSubspaceNs882.supp_exists_of_coeff_lem ha

theorem prime_supp_abs_mem_lem [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : CombinatoricsGraphNs4 dep | absDef_436 p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : ConvexMeasureNs106 dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : ConvexMeasureNs106 dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem coeff_sum_mem_of_supp_lem_12 (I J : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) {s : Finset (CombinatoricsGraphNs4 dep)} (hs : (core_arithmetic_eq_of_prime_lem_4 p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : CoreArithmeticNs16 K dep, ev K dep (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) dep)
      (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K))) R = C (C R) := fun R => by
    rw [ArtinGaloisNs1088.matrix_eq_lem_46]
    have h := witt_eq_lem_238 (IsScalarTower.toAlgHom K (CoreArithmeticNs16 K dep) (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) dep)) (threeSiteGhzOrWittVar p dep K) R
    rw [witt_subspace_eq_lem_1172] at h
    exact h.symm
  rw [coeff_eq_lem_280 I, core_arithmetic_eq_of_prime_lem_4, ← coeff_eq_lem_798, ArtinGaloisNs1088.witt_eq_lem_4, add_assoc, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, coeff_eq_lem_798, mvpoly_poly_eq_lem_1072, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem coeff_eq_lem_344 (I J : CombinatoricsGraphNs4 dep) (R : CoreArithmeticNs16 K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : CoreArithmeticNs16 K dep, ev K dep (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (threeSiteGhzOrWittVar p dep K)) T = C T := fun T => by
    have h := witt_eq_lem_238 (IsScalarTower.toAlgHom K (CoreArithmeticNs16 K dep) (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep)) (threeSiteGhzOrWittVar p dep K) T
    rw [witt_subspace_eq_lem_1172] at h
    exact h.symm
  rw [coeff_eq_lem_280 J, core_arithmetic_eq_of_prime_lem_4, add_comm, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ R (s := insert I (core_arithmetic_eq_of_prime_lem_4 p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, mvpoly_poly_eq_lem_1072, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, mvpoly_poly_eq_lem_1072, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem sum_mem_lem_2046 [Finite ι] [DecidableEq ι] (I J : CombinatoricsGraphNs4 dep) :
    D p K I * D p K J =
      ∑ L ∈ (prime_supp_abs_mem_lem (p := p) (absDef_436 p I + absDef_436 p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    coeff_sum_mem_of_supp_lem_12 I J Q (s := (prime_supp_abs_mem_lem (p := p) (absDef_436 p I + absDef_436 p J)).toFinset ∪ (core_arithmetic_eq_of_prime_lem_4 p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := supp_exists_lem_6 (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem mvpoly_poly_eq_lem_1188 (I J : CombinatoricsGraphNs4 dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, coeff_sum_mem_of_supp_lem_12 I J Q subset_rfl, coeff_sum_mem_of_supp_lem_12 J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeff_eq_lem_344]

theorem mvpoly_poly_eq_lem_860 {A : Type} [CommRing A] (f : K →+* A) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := coeff_eq_lem_798 (threeSiteGhzOrWittVar p dep A) I Q
  rw [mvpoly_poly_eq_lem_1072] at h
  refine Eq.trans ?_ h
  rw [coeff_eq_lem_280, core_arithmetic_eq_of_prime_lem_4, ev, ev]
  exact congrArg (fun G : CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem witt_subspace_eq_lem_2376 (y : ArtinGaloisNs1088 p ι K) (x : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    ev K dep x (mvpoly_poly_eq_lem_4 dep K y Q) = ev K dep (ArtinGaloisNs1088.map (algebraMap K S) y + x) Q := by
  rw [mvpoly_poly_eq_lem_4, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  have hC : (ev K dep x : CoreArithmeticNs16 K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, witt_eq_lem_228, hC]

theorem matrix_linear_eq_zero_lem_934 : mvpoly_poly_eq_lem_4 dep K (0 : ArtinGaloisNs1088 p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [mvpoly_poly_eq_lem_4, ArtinGaloisNs1088.core_arithmetic_eq_zero_lem_6, zero_add, witt_subspace_eq_lem_1172]
  rfl

theorem artin_galois_eq_zero_lem_142 (y y' : ArtinGaloisNs1088 p ι K) (Q : CoreArithmeticNs16 K dep) : mvpoly_poly_eq_lem_4 dep K (y + y') Q = mvpoly_poly_eq_lem_4 dep K y (mvpoly_poly_eq_lem_4 dep K y' Q) := by
  conv_rhs => rw [mvpoly_poly_eq_lem_4, witt_subspace_eq_lem_2376]
  rw [mvpoly_poly_eq_lem_4, ArtinGaloisNs1088.witt_eq_lem_4, add_comm (ArtinGaloisNs1088.map _ y), add_assoc]
  rfl

theorem witt_subspace_eq_of_witt_lem_14 {y y' : ArtinGaloisNs1088 p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    mvpoly_poly_eq_lem_4 dep K y = mvpoly_poly_eq_lem_4 dep K y' := by
  refine combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [ArtinGaloisNs1088.map, ArtinGaloisNs1088.map, WittVector.map_coeff, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_iff_lem_8.1 (h l) j hj]

theorem coeff_eq_lem_68 (y : ArtinGaloisNs1088 p ι K) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    (mvpoly_poly_eq_lem_4 dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact coeff_eq_lem_798 y I Q

theorem witt_subspace_eq_lem_1702 (y : ArtinGaloisNs1088 p ι K) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    mvpoly_poly_eq_lem_4 dep K y (D p K I Q) = D p K I (mvpoly_poly_eq_lem_4 dep K y Q) := by
  rw [coeff_eq_lem_280 I (mvpoly_poly_eq_lem_4 dep K y Q), core_arithmetic_eq_of_prime_lem_4, witt_subspace_eq_lem_2376, mvpoly_poly_eq_lem_4, ← coeff_eq_lem_798, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46, add_assoc]
  rfl

theorem supp_exists_lem_38 [DecidableEq ι] {y : ArtinGaloisNs1088 p ι K} {a : CombinatoricsGraphNs4 dep} {Q : CoreArithmeticNs16 K dep} (ha : a ∈ (mvpoly_poly_eq_lem_4 dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, absDef_436 p a l ≤ absDef_436 p b l) ∧ ∀ l, y l = 0 → absDef_436 p a l = absDef_436 p b l := by
  rw [mem_support_iff, coeff_eq_lem_68, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := supp_exists_lem_6 hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : absDef_436 p c l = 0 := by
    rw [absDef_436, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
    have h_step_hyp_914 : v.1.1 ≠ l := by
      rintro rfl
      refine coeff_ne_zero_of_val_lem ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero core_arithmetic_eq_lem_15176, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176)]
    simp [h_step_hyp_914]
  rw [e, Pi.add_apply, h0, zero_add]

theorem supp_abs_eq_zero_lem [DecidableEq ι] (v u : ConvexMeasureNs106 dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : ConvexMeasureNs106 dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [coeff_eq_lem_280, WittSubspaceNs882.coeff_eq_lem_612]
  refine ⟨?_, fun h => ?_, add_mem ?_ (WittSubspaceNs882.supp_coeff_mem_lem_8 u _)⟩
  · rintro rfl
    rw [WittSubspaceNs882.coeff_eq_zero_lem_84 fun h => lt_irrefl _ h.2]
    simp
  · have coeff_ne_zero_of_val_lem : u ≠ v := by
      rintro rfl
      simp at h
    rw [WittSubspaceNs882.coeff_eq_zero_lem_84 fun core_arithmetic_eq_lem_15176 => h.elim (fun h => h core_arithmetic_eq_lem_15176.1.symm) fun h => lt_asymm h core_arithmetic_eq_lem_15176.2]
    simp [coeff_ne_zero_of_val_lem]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem witt_subspace_eq_lem_924 [DecidableEq ι] (v : ConvexMeasureNs106 dep) (Q R : CoreArithmeticNs16 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [sum_mem_lem_210, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [witt_subspace_eq_lem_1384, add_comm]

theorem deriv_prop_of_sum_lem_2 [Finite ι] [DecidableEq ι] (v : ConvexMeasureNs106 dep) (Q : CoreArithmeticNs16 K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : ConvexMeasureNs106 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : CombinatoricsGraphNs4 dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [coeff_eq_lem_280, algHom_C]
    change (C (C c) : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [witt_subspace_eq_lem_924, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : ConvexMeasureNs106 dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem deriv_eq_zero_lem_46 [Finite ι] [DecidableEq ι] {l : ι} {Q : CoreArithmeticNs16 K dep}
    (h : ∀ v : ConvexMeasureNs106 dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : ConvexMeasureNs106 dep) (core_arithmetic_eq_lem_15176 : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := deriv_prop_of_sum_lem_2 (p := p) v Q
    rw [h v core_arithmetic_eq_lem_15176, Finset.sum_eq_single v, (supp_abs_eq_zero_lem v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(supp_abs_eq_zero_lem v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans core_arithmetic_eq_lem_15176
        have h_step_hyp_24042 : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (WittSubspaceNs882.coeff_lt_lem_30 hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
