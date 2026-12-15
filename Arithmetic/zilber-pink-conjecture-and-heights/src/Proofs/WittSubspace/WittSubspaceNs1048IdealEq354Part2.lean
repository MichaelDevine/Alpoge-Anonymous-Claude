module
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106Part2
import Proofs.WittSubspace.WittSubspaceNs882WittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceNs882PolynomialRingsLePart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ideal_eq_lem_354 (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {z z' : ArtinGaloisNs1088 p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' :=
  algHom_ext fun v => by rw [ideal_eq_lem_354, ideal_eq_lem_354]; exact WittSubspaceNs882.witt_coeff_iff_lem_8.1 (h _) _ v.2
theorem witt_eq_lem_238 (φ : S →ₐ[K] S') (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    φ (ev K dep z Q) = ev K dep (ArtinGaloisNs1088.map (φ : S →+* S') z) Q := by
  rw [← AlgHom.comp_apply]; congr 1; ext v; simp [ideal_eq_lem_354, ArtinGaloisNs1088.map]
theorem ArtinGaloisNs1088.witt_eq_lem_4 (f : S →+* S') (x y : ArtinGaloisNs1088 p ι S) :
    ArtinGaloisNs1088.map f (x + y) = ArtinGaloisNs1088.map f x + ArtinGaloisNs1088.map f y :=
  _root_.funext fun _ => _root_.map_add (WittVector.map f) _ _
theorem ArtinGaloisNs1088.witt_eq_lem_34 (f : S →+* S') (z : ι → ℤ) : ArtinGaloisNs1088.map f (wittDef_82 p S z) = wittDef_82 p S' z :=
  _root_.funext fun _ => _root_.map_intCast (WittVector.map f) _
theorem witt_eq_lem_228 (z : ArtinGaloisNs1088 p ι S) (l : ι) :
    WittVector.truncate (dep l) (ArtinGaloisNs1088.map (ev K dep z : CoreArithmeticNs16 K dep →+* S) (threeSiteGhzOrWittVar p dep K) l) =
      WittVector.truncate (dep l) (z l) :=
  WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j h => by
    simp [ArtinGaloisNs1088.map, WittSubspaceNs882.witt_coeff_eq_lem_34 h, WittSubspaceNs882.wittSubspaceDef_22]; exact ideal_eq_lem_354 _ _
theorem witt_subspace_eq_lem_1172 (Q : CoreArithmeticNs16 K dep) : ev K dep (threeSiteGhzOrWittVar p dep K) Q = Q := by
  simp [ev, WittSubspaceNs882.witt_coeff_le_lem_6]
theorem polynomial_rings_iff_lem_318 (Q : CoreArithmeticNs16 K dep) : ev K dep (0 : ArtinGaloisNs1088 p ι K) Q = constantCoeff Q := by
  simp [ev]
theorem witt_eq_lem_16 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ}
    (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (wittDef_82 p S z l) = WittVector.truncate n (wittDef_82 p S z' l) := by
  have := TruncatedWittVector.charP_zmod p n
  have e : WittVector.truncate n (z l : WittVector p (ZMod p)) =
      WittVector.truncate n (z' l : WittVector p (ZMod p)) := by
    rw [_root_.map_intCast, _root_.map_intCast, CharP.intCast_eq_intCast _ (p ^ n)]
    exact_mod_cast h
  simp only [wittDef_82, ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z l),
    ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z' l)]
  exact WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => by
    simp only [WittVector.map_coeff, WittSubspaceNs882.witt_coeff_iff_lem_8.1 e j hj]
theorem witt_coeff_eq_lem_84 (z : ι → ℤ) (l : ι) : (wittDef_82 p S z l).coeff 0 = (z l : S) :=
  _root_.map_intCast (WittVector.constantCoeff (p := p)) (z l)
theorem coeff_eq_lem_280 (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) : D p K I Q = (core_arithmetic_eq_of_prime_lem_4 p dep K Q).coeff I := rfl
private theorem ArtinGaloisNs1088.matrix_eq_lem_46 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E)
    (f : A →+* B) (z : ArtinGaloisNs1088 p ι A) : ArtinGaloisNs1088.map g (ArtinGaloisNs1088.map f z) = ArtinGaloisNs1088.map (g.comp f) z := rfl
private theorem ArtinGaloisNs1088.core_arithmetic_eq_zero_lem_6 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    ArtinGaloisNs1088.map f (0 : ArtinGaloisNs1088 p ι A) = 0 :=
  _root_.funext fun _ => _root_.map_zero (WittVector.map f)
private theorem witt_subspace_eq_lem_630 {A B : Type} [CommRing A] [CommRing B] (f : CoreArithmeticNs16 A dep →+* CoreArithmeticNs16 B dep)
    (hf : ∀ v, f (X v) = X v) : ArtinGaloisNs1088.map f (threeSiteGhzOrWittVar p dep A) = threeSiteGhzOrWittVar p dep B := by
  refine _root_.funext fun l => WittVector.ext fun j => ?_
  simp only [ArtinGaloisNs1088.map, threeSiteGhzOrWittVar, WittVector.map_coeff, WittVector.coeff_mk]
  split_ifs
  exacts [hf _, _root_.map_zero f]
omit [Fact p.Prime] in
private theorem mvpoly_poly_eq_lem_1072 (Q : CoreArithmeticNs16 K dep) :
    ev K dep (threeSiteGhzOrWittVar p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  induction Q using MvPolynomial.induction_on <;>
    simp_all [ideal_eq_lem_354, WittSubspaceNs882.witt_coeff_le_lem_6, MvPolynomial.algebraMap_apply]
private theorem mvpoly_poly_eq_lem_2270 (y : ArtinGaloisNs1088 p ι S) (R : CoreArithmeticNs16 K dep) :
    ev K dep (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S dep) y) R = C (ev K dep y R) := by
  induction R using MvPolynomial.induction_on <;>
    simp_all [ideal_eq_lem_354, ArtinGaloisNs1088.map, MvPolynomial.algebraMap_apply]
omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2320 (φ : CoreArithmeticNs16 K dep →ₐ[K] S) : (φ : CoreArithmeticNs16 K dep →+* S).comp C = algebraMap K S :=
  RingHom.ext (algHom_C φ)
variable (K dep) in
private def mvpoly_poly_eq_lem_28 (x η : ArtinGaloisNs1088 p ι S) : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem witt_subspace_eq_lem_372 (x η : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    mvpoly_poly_eq_lem_28 dep K x η (core_arithmetic_eq_of_prime_lem_4 p dep K Q) = ev K dep (x + η) Q := by
  rw [core_arithmetic_eq_of_prime_lem_4, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46, show ((mvpoly_poly_eq_lem_28 dep K x η : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep →+* S).comp C)
    = (ev K dep x : CoreArithmeticNs16 K dep →+* S) from RingHom.ext fun q => by simp [mvpoly_poly_eq_lem_28]]
  refine congr($(combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, witt_eq_lem_228]
  exact congrArg _ (WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j h => by
    simp only [ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 h]
    exact aevalTower_X _ _ _)
omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_1088 (x η : ArtinGaloisNs1088 p ι S) (I : CombinatoricsGraphNs4 dep) (R : CoreArithmeticNs16 K dep) :
    mvpoly_poly_eq_lem_28 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [show monomial I R = C R * monomial I 1 by rw [C_mul_monomial, mul_one], _root_.map_mul]
  congr 1
  · exact aevalTower_C _ _ _
  · show eval₂ _ _ _ = aeval _ _
    rw [eval₂_monomial, aeval_monomial, _root_.map_one, _root_.map_one]
omit [Fact p.Prime] in
private theorem coeff_sum_mem_of_supp_lem (x η : ArtinGaloisNs1088 p ι S) {G : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep} {s : Finset (CombinatoricsGraphNs4 dep)}
    (hs : G.support ⊆ s) :
    mvpoly_poly_eq_lem_28 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  simp only [_root_.map_sum, witt_subspace_eq_lem_1088]
  exact Finset.sum_subset hs fun I _ h => by simp only [mem_support_iff, not_not] at h; simp [h]
theorem deriv_sum_eq_of_mvpoly_poly_lem_4 (x η : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) {s : Finset (CombinatoricsGraphNs4 dep)}
    (hs : (core_arithmetic_eq_of_prime_lem_4 p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← witt_subspace_eq_lem_372, coeff_sum_mem_of_supp_lem _ _ hs]; rfl
private theorem coeff_eq_lem_798 (x : ArtinGaloisNs1088 p ι S) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    (ev K dep (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S dep) x + threeSiteGhzOrWittVar p dep S) Q).coeff I =
      ev K dep x (D p K I Q) := by
  classical
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ Q (Finset.subset_insert I _)]
  simp [mvpoly_poly_eq_lem_2270, mvpoly_poly_eq_lem_1072, coeff_sum, coeff_monomial]
theorem witt_subspace_eq_lem_1384 : D p K (0 : CombinatoricsGraphNs4 dep) = 1 := by
  classical
  refine LinearMap.ext fun Q => ?_
  have := deriv_sum_eq_of_mvpoly_poly_lem_4 (threeSiteGhzOrWittVar p dep K) 0 Q (Finset.subset_insert 0 (core_arithmetic_eq_of_prime_lem_4 p dep K Q).support)
  simp only [add_zero, witt_subspace_eq_lem_1172] at this
  simp only [ev, Pi.zero_apply, WittVector.zero_coeff, aeval_zero',
    constantCoeff_monomial] at this
  simpa using this.symm
theorem coeff_eq_lem_818 (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← polynomial_rings_iff_lem_318 (p := p), ← coeff_eq_lem_798, ArtinGaloisNs1088.core_arithmetic_eq_zero_lem_6, zero_add, witt_subspace_eq_lem_1172]
theorem sum_mem_lem_210 [DecidableEq ι] (I : CombinatoricsGraphNs4 dep) (Q R : CoreArithmeticNs16 K dep) :
    D p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  simp only [coeff_eq_lem_280, _root_.map_mul, coeff_mul]
theorem supp_exists_lem_6 [DecidableEq ι] {I a : CombinatoricsGraphNs4 dep} {Q : CoreArithmeticNs16 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, absDef_436 p b = absDef_436 p a + absDef_436 p I :=
  WittSubspaceNs882.supp_exists_of_coeff_lem ha
theorem prime_supp_abs_mem_lem [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : CombinatoricsGraphNs4 dep | absDef_436 p a = w}.Finite :=
  (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun v : ConvexMeasureNs106 dep => w v.1.1)).subset
    fun a ha => ⟨zero_le, fun v => by
      show a v ≤ w v.1.1
      rw [← show absDef_436 p a = w from ha]
      exact Finsupp.le_weight _ (by simp [(Fact.out : p.Prime).ne_zero]) a⟩
private theorem coeff_sum_mem_of_supp_lem_12 (I J : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) {s : Finset (CombinatoricsGraphNs4 dep)}
    (hs : (core_arithmetic_eq_of_prime_lem_4 p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  rw [← witt_subspace_eq_lem_1172 (p := p) (D p K I (D p K J Q)), ← coeff_eq_lem_798, ← coeff_eq_lem_798, ArtinGaloisNs1088.witt_eq_lem_4,
    add_assoc, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ Q hs]
  simp [coeff_sum, mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_1172, coeff_eq_lem_798, mvpoly_poly_eq_lem_1072, coeff_map, smul_eq_C_mul,
    mul_comm]
private theorem coeff_eq_lem_344 (I J : CombinatoricsGraphNs4 dep) (R : CoreArithmeticNs16 K dep) :
    (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  conv_lhs => rw [coeff_eq_lem_280, core_arithmetic_eq_of_prime_lem_4, add_comm, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ R (Finset.subset_insert I _)]
  simp [mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_1172, mvpoly_poly_eq_lem_1072, coeff_sum, coeff_map, coeff_monomial, mul_comm _ (C _)]
theorem sum_mem_lem_2046 [Finite ι] [DecidableEq ι] (I J : CombinatoricsGraphNs4 dep) :
    D p K I * D p K J =
      ∑ L ∈ (prime_supp_abs_mem_lem (p := p) (absDef_436 p I + absDef_436 p J)).toFinset,
        (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    coeff_sum_mem_of_supp_lem_12 I J Q (Finset.subset_union_right
      (s₁ := (prime_supp_abs_mem_lem (p := p) (dep := dep) (absDef_436 p I + absDef_436 p J)).toFinset))]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  by_cases h : (D p K J (monomial L 1)).coeff I = 0
  · simp [h]
  obtain ⟨b, hb, e⟩ := supp_exists_lem_6 (mem_support_iff.2 h)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  exact (hL (by simpa using e)).elim
theorem mvpoly_poly_eq_lem_1188 (I J : CombinatoricsGraphNs4 dep) : Commute (D p K I) (D p K J) :=
  LinearMap.ext fun Q => by simp only [Module.End.mul_apply, coeff_sum_mem_of_supp_lem_12 _ _ Q subset_rfl, coeff_eq_lem_344 I J]
theorem mvpoly_poly_eq_lem_860 {A : Type} [CommRing A] (f : K →+* A) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  have matrix_linear_exists_lem_288 : ArtinGaloisNs1088.map (MvPolynomial.map (MvPolynomial.map f))
      (ArtinGaloisNs1088.map C (threeSiteGhzOrWittVar p dep K) + threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 K dep)) =
        ArtinGaloisNs1088.map C (threeSiteGhzOrWittVar p dep A) + threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 A dep) := by
    rw [ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46, map_comp_C, ← ArtinGaloisNs1088.matrix_eq_lem_46, witt_subspace_eq_lem_630 _ fun _ => map_X _ _,
      witt_subspace_eq_lem_630 _ fun _ => map_X _ _]
  rw [coeff_eq_lem_280, coeff_eq_lem_280, ← coeff_map]
  refine congrArg (fun P : CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep => P.coeff I) ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add Q R hQ hR => simp [hQ, hR]
  | mul_X Q v ih =>
    rw [_root_.map_mul, _root_.map_mul, map_X, _root_.map_mul, ih, core_arithmetic_eq_of_prime_lem_4, core_arithmetic_eq_of_prime_lem_4, ideal_eq_lem_354, ideal_eq_lem_354, ← matrix_linear_exists_lem_288,
      _root_.map_mul]; rfl
theorem witt_subspace_eq_lem_2376 (y : ArtinGaloisNs1088 p ι K) (x : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    ev K dep x (mvpoly_poly_eq_lem_4 dep K y Q) = ev K dep (ArtinGaloisNs1088.map (algebraMap K S) y + x) Q := by
  rw [mvpoly_poly_eq_lem_4, witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46, witt_subspace_eq_lem_2320]
  refine congr($(combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, witt_eq_lem_228]
theorem matrix_linear_eq_zero_lem_934 : mvpoly_poly_eq_lem_4 dep K (0 : ArtinGaloisNs1088 p ι K) = AlgHom.id K _ :=
  AlgHom.ext fun Q => by simp [mvpoly_poly_eq_lem_4, ArtinGaloisNs1088.core_arithmetic_eq_zero_lem_6, witt_subspace_eq_lem_1172]
theorem artin_galois_eq_zero_lem_142 (y y' : ArtinGaloisNs1088 p ι K) (Q : CoreArithmeticNs16 K dep) :
    mvpoly_poly_eq_lem_4 dep K (y + y') Q = mvpoly_poly_eq_lem_4 dep K y (mvpoly_poly_eq_lem_4 dep K y' Q) := by
  simp only [mvpoly_poly_eq_lem_4]
  rw [witt_eq_lem_238, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46, witt_subspace_eq_lem_2320, algebraMap_eq]
  refine congr($(combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q)
  simp only [Pi.add_apply, _root_.map_add, witt_eq_lem_228]; abel
theorem witt_subspace_eq_of_witt_lem_14 {y y' : ArtinGaloisNs1088 p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    mvpoly_poly_eq_lem_4 dep K y = mvpoly_poly_eq_lem_4 dep K y' :=
  combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => by
    simp only [Pi.add_apply, _root_.map_add]
    congr 1
    exact WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => by
      simp only [ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_iff_lem_8.1 (h l) j hj]
theorem coeff_eq_lem_68 (y : ArtinGaloisNs1088 p ι K) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    (mvpoly_poly_eq_lem_4 dep K y Q).coeff I = ev K dep y (D p K I Q) :=
  coeff_eq_lem_798 y I Q
theorem witt_subspace_eq_lem_1702 (y : ArtinGaloisNs1088 p ι K) (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) :
    mvpoly_poly_eq_lem_4 dep K y (D p K I Q) = D p K I (mvpoly_poly_eq_lem_4 dep K y Q) := by
  rw [← witt_subspace_eq_lem_1172 (p := p) (mvpoly_poly_eq_lem_4 dep K y (D p K I Q)), ← witt_subspace_eq_lem_1172 (p := p) (D p K I (mvpoly_poly_eq_lem_4 dep K y Q)), witt_subspace_eq_lem_2376,
    ← coeff_eq_lem_798, ← coeff_eq_lem_798, witt_subspace_eq_lem_2376]
  simp only [ArtinGaloisNs1088.witt_eq_lem_4, ArtinGaloisNs1088.matrix_eq_lem_46, IsScalarTower.algebraMap_eq K (CoreArithmeticNs16 K dep) (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep),
    algebraMap_eq, add_assoc]
theorem supp_exists_lem_38 [DecidableEq ι] {y : ArtinGaloisNs1088 p ι K} {a : CombinatoricsGraphNs4 dep} {Q : CoreArithmeticNs16 K dep}
    (ha : a ∈ (mvpoly_poly_eq_lem_4 dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, absDef_436 p a l ≤ absDef_436 p b l) ∧ ∀ l, y l = 0 → absDef_436 p a l = absDef_436 p b l := by
  rw [mem_support_iff, coeff_eq_lem_68, ev, aeval_def, eval₂_eq] at ha
  obtain ⟨c, hc, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := supp_exists_lem_6 hc
  refine ⟨b, hb, fun l => by simp [e], fun l hl => ?_⟩
  suffices absDef_436 p c l = 0 by simp [e, this]
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
  split_ifs with h
  · exact (coeff_ne_zero_of_val_lem (by rw [Finset.prod_eq_zero core_arithmetic_eq_lem_15176 (by simp [h, hl, Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176]),
      mul_zero])).elim
  · simp
theorem supp_abs_eq_zero_lem [DecidableEq ι] (v u : ConvexMeasureNs106 dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈
      supported K {t : ConvexMeasureNs106 dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [coeff_eq_lem_280, WittSubspaceNs882.coeff_eq_lem_612]
  refine ⟨fun h => ?_, fun h => ?_, add_mem ?_ (WittSubspaceNs882.supp_coeff_mem_lem_8 u _)⟩
  · subst h; rw [if_pos rfl, WittSubspaceNs882.coeff_eq_zero_lem_84 (by simp [WittSubspaceNs882.IsPolynomialRingsLePred]), add_zero]
  · rw [if_neg (by rintro rfl; simp at h), zero_add,
      WittSubspaceNs882.coeff_eq_zero_lem_84 (by
        rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h h1.symm, by omega])]
  · split_ifs
    exacts [one_mem _, zero_mem _]
private theorem witt_subspace_eq_lem_924 [DecidableEq ι] (v : ConvexMeasureNs106 dep) (Q R : CoreArithmeticNs16 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [sum_mem_lem_210, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
  simp [witt_subspace_eq_lem_1384, add_comm]
theorem deriv_prop_of_sum_lem_2 [Finite ι] [DecidableEq ι] (v : ConvexMeasureNs106 dep) (Q : CoreArithmeticNs16 K dep) :
    D p K (Finsupp.single v 1) Q =
      ∑ u : ConvexMeasureNs106 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [coeff_eq_lem_280, MvPolynomial.algebraMap_apply, coeff_C, eq_comm (a := (0 : CombinatoricsGraphNs4 dep))]
  | add Q R hQ hR => simp [hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q w h =>
    rw [witt_subspace_eq_lem_924, h]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, add_comm, mul_assoc]
theorem deriv_eq_zero_lem_46 [Finite ι] [DecidableEq ι] {l : ι} {Q : CoreArithmeticNs16 K dep}
    (h : ∀ v : ConvexMeasureNs106 dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : ConvexMeasureNs106 dep)
    (core_arithmetic_eq_lem_15176 : v.1.1 = l) : pderiv v Q = 0 := by
  suffices ∀ k, ∀ v : ConvexMeasureNs106 dep, v.1.1 = l → dep l - v.1.2 = k → pderiv v Q = 0 from
    this _ v core_arithmetic_eq_lem_15176 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v core_arithmetic_eq_lem_15176 hk
    have key : ∑ u : ConvexMeasureNs106 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q =
        D p K (Finsupp.single v 1) (X v) * pderiv v Q := by
      refine Finset.sum_eq_single v (fun u _ huv => ?_) (by simp)
      by_cases hb : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(supp_abs_eq_zero_lem v u).2.1 hb, zero_mul]
      push_neg at hb
      have coeff_ne_zero_of_val_lem : v.1.2 ≠ u.1.2 := fun e => huv (WittSubspaceNs882.coeff_lt_lem_30 hb.1 e.symm)
      have hu := u.2
      rw [hb.1, core_arithmetic_eq_lem_15176] at hu
      rw [ih _ (by omega) u (hb.1.trans core_arithmetic_eq_lem_15176) rfl, mul_zero]
    have := h v core_arithmetic_eq_lem_15176
    rwa [deriv_prop_of_sum_lem_2, key, (supp_abs_eq_zero_lem v v).1 rfl, one_mul] at this
end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
