import Proofs.MatrixLinear.CMatrixLinear1480

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

theorem witt_subspace_prop_lem_50 {σ : Type} (K : Subfield ℂ) (β : σ →₀ ℕ) : Over K (monomial β 1) :=
  schemes_curves_iff_lem.2 ⟨monomial β 1, by simp⟩
theorem matrix_linear_subset_of_deg_lem {A κ ι : Type} (θ : A → κ → ℂ) {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) (K : Subfield ℂ) :
    F.IsMvpolyPolyCoeffExistsPred32 (fun T => prod_eq_lem_2 α (θ T)) K ⊆ F.IsMvpolyPolyCoeffExistsPred32 θ K := by
  rintro _ ⟨k, P, a, b, rfl⟩
  exact ⟨_, bind₁ (fun i => monomial (α i) 1) P, a.aeval _ fun i => isHomogeneous_monomial _ (h i),
    artin_galois_prop_of_mvpoly_poly_lem_398 b _ fun i => witt_subspace_prop_lem_50 K _, funext fun T => by simp only [matrix_linear_eq_lem_13820, supp_iff_lem_56, one_mul]; rfl⟩
theorem artin_galois_mem_of_deg_lem {κ ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {K : Subfield ℂ} {x : κ → ℂ}
    (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) : prod_eq_lem_2 α x i / prod_eq_lem_2 α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [mvpoly_poly_iff_lem_160 (matrix_linear_prop_of_deg_lem h (x := fun k => x k / x c) ⟨x c, hc, funext fun k => (mul_div_cancel₀ _ hc).symm⟩)]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
theorem deg_abs_exists_lem (D : TensorLiouvilleNs16 g r M 𝔲) : ∃ N, ∀ i, degree (D.α i) = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
open Classical in
theorem mvpoly_poly_weighted_homog_eq_lem_6 {H ι : Type} [Monoid H] (s : Finset ι) (a : ι → ℂ) (ψ : ι → H →* ℂ) (h : ∀ x, ∑ i ∈ s, a i * ψ i x = 0)
    (f) (hf : f ∈ s.image ψ) : ∑ i ∈ s with ψ i = f, a i = 0 :=
  linearIndependent_iff'.1 (linearIndependent_monoidHom H ℂ) _ (fun f => ∑ i ∈ s with ψ i = f, a i) (funext fun x => by
    rw [Finset.sum_apply, Pi.zero_apply, ← h x, ← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem ψ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]) f hf
def IsSuppAbsLePred (𝔲 : Sub r) (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : Multiplicative (submoduleMatrixSubmoduleDef ℂ 𝔲) →* ℂ where
  toFun S := ex (core_arithmetic_le_lem_114 β S.toAdd.1)
  map_one' := (congrArg ex (map_zero _)).trans torus_fourier_ne_zero_lem
  map_mul' _ _ := (congrArg ex (map_add _ _ _)).trans (artin_galois_eq_lem_10166 _ _)
theorem matrix_linear_eq_of_deg_lem_4 {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ} (d : degree β = degree β') (h : IsSuppAbsLePred 𝔲 β = IsSuppAbsLePred 𝔲 β') : IsDegMemPred 𝔲 β β' :=
  finrank_deg_sum_iff_lem.2 ⟨d, fun S m => by_contra fun n => by
    obtain ⟨k, hk⟩ := complex_analytic_eq_lem_660 (DFunLike.congr_fun h (.ofAdd ⟨_, Submodule.subset_span
      ⟨_, 𝔲.smul_mem (matrixLinearDef_1020 β S - matrixLinearDef_1020 β' S)⁻¹ m, rfl⟩⟩))
    simp only [toAdd_ofAdd, matrix_linear_mem_lem_554, ← deg_iff_lem_10, map_smul, smul_eq_mul] at hk
    rw [← Rat.cast_sub, ← sub_div, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 n)] at hk
    have : (1 : ℚ) = 2 * k := by
      have : (1 / 2 : ℚ) = k := by exact_mod_cast hk
      linarith
    norm_cast at this
    omega⟩
theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_20 {σ τ : Type} {K : Subfield ℂ} {b : σ → ℂ} (hb : AlgebraicIndependent K b) {R : MvPolynomial (τ ⊕ σ) ℂ}
    (o : Over K R) (h : ∀ t : τ → ℂ, (∀ i, t i ≠ 0) → eval (Sum.elim t b) R = 0) : R = 0 := by
  obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 o
  let Φ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ (MvPolynomial σ K) :=
    eval₂Hom (RingHom.comp C C) (Sum.elim X fun i => C (X i))
  have e1 : (eval₂Hom (rename (R := K) Sum.inr).toRingHom fun i => X (Sum.inl i)).comp Φ = RingHom.id _ :=
    ringHom_ext (fun a => by simp [Φ]) (by rintro (i | i) <;> simp [Φ])
  have e2 : ∀ t, ((eval t).comp (map (aeval b).toRingHom)).comp Φ = (eval (Sum.elim t b)).comp (map K.subtype) :=
    fun t => ringHom_ext (fun a => by simp [Φ]; rfl) (by rintro (i | i) <;> simp [Φ])
  have : Φ Q = 0 := map_injective (aeval b).toRingHom hb (by
    rw [map_zero]
    exact funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun t ht =>
      (RingHom.congr_fun (e2 t) Q).trans ((h t fun i => ht i trivial).trans (map_zero _).symm))
  rw [show Q = 0 from (RingHom.congr_fun e1 Q).symm.trans (by rw [RingHom.comp_apply, this, map_zero]), map_zero]
theorem deg_exists_lem_10 {κ ι : Type} [Fintype ι] (A B : ι → κ →₀ ℕ) (h : ∀ i, degree (A i) = degree (B i)) :
    ∃ (α : Option ι → κ →₀ ℕ) (N : ℕ), (∀ i, degree (α i) = N) ∧ ∀ x, (∀ i, mvpolyPolyDef_182 x (B i) ≠ 0) →
      prod_eq_lem_2 α x none ≠ 0 ∧ ∀ i, prod_eq_lem_2 α x (some i) / prod_eq_lem_2 α x none = mvpolyPolyDef_182 x (A i) / mvpolyPolyDef_182 x (B i) := by
  classical
  refine ⟨fun o => o.elim (∑ i, B i) fun i => A i + ∑ j ∈ Finset.univ.erase i, B j, degree (∑ i, B i), ?_, fun x n =>
    ⟨(abs_sum_prod_mem_lem_2 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩⟩
  · rintro (_ | i)
    · rfl
    · change degree (_ + _) = _
      rw [map_add, h, ← map_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · change mvpolyPolyDef_182 x (_ + _) / mvpolyPolyDef_182 x (∑ i, B i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), matrix_linear_eq_lem_2014, matrix_linear_eq_lem_2014,
      mul_div_mul_right _ _ ((abs_sum_prod_mem_lem_2 _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i))]
theorem matrix_linear_eq_lem_354 (hR : IsFinrankSubmoduleAbsLePred) (K : Subfield ℂ) {n : ℕ} {y : Option (Fin n) → ℂ} (h : y none = 1) : artinGaloisDef_56 K y ≤ n := by
  have c : y none ≠ 0 := h ▸ one_ne_zero
  have sumDef_200 : y ≠ 0 := fun e => c (congrFun e _)
  obtain ⟨j, hj⟩ := ((hR _ _ K y y sumDef_200 sumDef_200).1 none c _).1 le_rfl
  simpa [Nat.lt_succ_iff] using Fintype.card_lt_of_injective_of_notMem j (fun a b e => hj.injective (by simp only [e]))
    (b := none) fun ⟨i, e⟩ => hj.transcendental i (by simpa only [e, div_self c] using isAlgebraic_one)

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172)
include G mvpoly_poly_eq_lem_1986 in
theorem matrix_linear_prop_lem_2142 {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯) (b : DetStruct g r M 𝒯) (artin_galois_eq_lem_5126 : IsAbsMemPred40)
    (D : TensorLiouvilleNs16 g r M 𝔲) {W : Set (ArtinGaloisNs1088 (g + r))} (h : ∀ T ∈ W, ∃ 𝔥, ConvexMeasureNs1540 𝔥 T ∧ submoduleAbsDef 𝔥 T ⊆ W) : F.IsMvpolyPolySubmoduleEqZeroPred D.θ F.AlgebraicNumbers W := by
  obtain ⟨N, hN⟩ := deg_abs_exists_lem D
  refine tensor_liouville_prop_of_cont_abs_lem G.f.val_fld_1230 (fun i T a => (h T a).elim fun _ a => (matrix_eq_lem_2576 mvpoly_poly_eq_lem_1986 a.1.1 _).continuousAt.continuousWithinAt)
    (fun T a => (h T a).elim fun _ a => D.matrix_linear_ne_zero_of_matrix_lem_2 a.1.1) fun T a => ?_
  obtain ⟨𝔥, a, s⟩ := h T a
  refine closure_mono (fun x m => ?_) (artin_galois_eq_lem_5126 g r M c 𝒯 hg 𝔥 T a)
  exact ⟨s m.1, artin_galois_mem_of_deg_lem hN (supp_abs_ne_lem b m.1.1) m.2⟩

include G l k mvpoly_poly_eq_lem_1986 in
theorem matrix_linear_eq_lem_5204 (coreArithmeticDef_2492 : ConvexMeasureNs1604) (artin_galois_eq_lem_5126 : IsAbsMemPred40) : AbsStruct78 := by
  intro g r M c 𝒯 hg 𝔲 D
  classical
  have b := coreArithmeticDef_2492 g r M c 𝒯 hg
  obtain ⟨N, hN⟩ := deg_abs_exists_lem D
  have d0 : F.IsMvpolyPolySubmoduleEqZeroPred D.θ F.AlgebraicNumbers (absDef_574 g r) :=
    matrix_linear_prop_lem_2142 G mvpoly_poly_eq_lem_1986 hg b artin_galois_eq_lem_5126 D fun T h => ⟨_, ((l.val_fld_3830 g r).2.2 T h).1, fun _ a => a.1⟩
  have pu : ∀ T ∈ absDef_574 g r, ∀ x ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) T, ConvexMeasureNs1122 (D.θ T) (D.θ x) := fun T h x a =>
    (D.sep T h x a.1).2 (artin_galois_mem_lem_1248 _ a)
  refine ⟨d0, fun K => ⟨matrix_linear_subset_of_deg_lem _ hN K, fun W => ⟨?_, ?_⟩, fun T hT => ?_⟩, fun γ hγ => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    exact ⟨⟨𝒮, s.trans (matrix_linear_subset_of_deg_lem _ hN K), rfl⟩, fun T h x a =>
      ⟨a.1, fun f m => (convex_measure_eq_zero_lem_1000 (s m) (pu T h.1 x a)).2 (h.2 f m)⟩⟩
  · rintro ⟨⟨𝒮, s, e⟩, st⟩
    refine ⟨{f ∈ F.IsMvpolyPolyCoeffExistsPred32 D.θ K | ∀ x ∈ W, f x = 0}, fun _ h => h.1, Set.Subset.antisymm
      (fun x h => ⟨(e.le h).1, fun f a => a.2 x h⟩) fun x h => e.ge ⟨h.1, fun f hf => ?_⟩⟩
    obtain ⟨m, P, hP, o, rfl⟩ := s hf
    have ev : ∀ y, eval y P = ∑ β ∈ P.support, P.coeff β * mvpolyPolyDef_182 y β := fun y => eval_eq _ _
    have coeffDef_30 : ∀ β ∈ P.support, degree β = m := fun β a => by_contra fun n => mem_support_iff.1 a (hP.coeff_eq_zero n)
    refine (ev _).trans ((Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem (IsSuppAbsLePred 𝔲)) _).symm.trans
      (Finset.sum_eq_zero fun f supp_coeff_eq_lem_2 => ?_))
    obtain ⟨δ, n, n0, hj⟩ := D.gen x h.1 (P.support.filter fun β => IsSuppAbsLePred 𝔲 β = f) fun β a β' a' =>
      matrix_linear_eq_of_deg_lem_4 ((coeffDef_30 _ (Finset.mem_filter.1 a).1).trans (coeffDef_30 _ (Finset.mem_filter.1 a').1).symm)
        ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 a').2.symm)
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.matrix_linear_ne_zero_of_matrix_lem_2 h.1)
    have : Nonempty (Fin D.n) := ⟨i₀⟩
    choose! j hj using hj
    have e1 : ∀ y, eval (D.θ y) (∑ β ∈ P.support with IsSuppAbsLePred 𝔲 β = f, C (P.coeff β) * ∏ i, X (j β i)) =
        (∑ β ∈ P.support with IsSuppAbsLePred 𝔲 β = f, P.coeff β * mvpolyPolyDef_182 (co M y) β) * mvpolyPolyDef_182 (co M y) δ := fun y => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β a => ?_
      rw [mul_assoc, ← matrix_linear_eq_lem_2014, hj β a, abs_sum_prod_mem_lem_2, map_mul, eval_C, map_prod]
      simp only [eval_X]; rfl
    refine (mul_eq_zero.1 ((e1 x).symm.trans (h.2 _ ⟨⟨n, _, IsHomogeneous.sum _ _ _ fun β _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (j β i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _) _,
      schemes_curves_iff_lem.2 ⟨∑ β ∈ P.support with IsSuppAbsLePred 𝔲 β = f, C ⟨P.coeff β, o β⟩ * ∏ i, X (j β i), by simp⟩, rfl⟩,
      fun y hy => (e1 y).trans (mul_eq_zero_of_left (mvpoly_poly_weighted_homog_eq_lem_6 _ _ _ (fun S => ?_) f supp_coeff_eq_lem_2) _)⟩))).resolve_right (supp_deg_iff_lem.2 n0)
    rw [← (e.le (st y hy ((abs_exists_lem_138 l D.symm (e.le hy).1).ge ⟨_, S.toAdd.2, rfl⟩))).2 _ hf, ev]
    exact Finset.sum_congr rfl fun β _ => by
      rw [matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 (e.le hy).1 (submodule_abs_eq_lem_4 D.symm S.toAdd.2), mul_assoc, mul_comm (mvpolyPolyDef_182 _ _)]; rfl
  · have x0 := supp_abs_ne_lem b hT
    have t0 := D.matrix_linear_ne_zero_of_matrix_lem_2 hT
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 t0
    choose cc hcc using (b.off T hT).2
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_linear_exists_of_surj_lem_2 D.symm cc
    replace IsConvexMeasureExistsPred82 := IsConvexMeasureExistsPred82 T hT hcc
    have up : artinGaloisDef_56 K (co M T) ≤ artinGaloisDef_56 K (D.θ T) + Module.finrank ℚ 𝔲 := by
      let y : Option _ → ℂ := fun o => o.elim 1 fun i => mvpolyPolyDef_182 (co M T) (Z.β i) / mvpolyPolyDef_182 (co M T) (Z.β' i)
      have := (artin_galois_le_lem_2340 k.hRK (x := y) (fun e => one_ne_zero (congrFun e none)) x0 (matrix_linear_prop_lem_1522 D Z IsConvexMeasureExistsPred82 le_sup_left
        fun i => (div_one (y (some i))).subst (motive := (· ∈ polynomialRingsDef_528 (polynomialRingsDef_528 K (D.θ T)) y)) (polynomial_rings_le_lem_372 _ y none (some i)))).trans
          (matrix_linear_eq_lem_354 k.hRK (polynomialRingsDef_528 K (D.θ T)) rfl)
      have := (k.hRK _ _ K _ _ t0 x0).2.1
      omega
    refine ⟨artin_galois_le_lem_2340 k.hRK x0 t0 fun i j => polynomial_rings_iff_lem_504 (artin_galois_mem_of_deg_lem hN x0 (polynomial_rings_le_lem_372 K _) i j), up, fun a =>
      eq_of_forall_le_iff fun n => ((((G.f.val_fld_3504 _ _ _ _ _ D.model).2 d0 K a T hT).2 c₀ hc).2 n).trans
        ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc n).symm, fun s => up.antisymm ?_⟩
    obtain ⟨j, hj⟩ := ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc _).1 le_rfl
    obtain ⟨α, n, hn, hα⟩ := deg_exists_lem_10 (Sum.elim Z.β fun i => D.α (j i)) (Sum.elim Z.β' fun _ => D.α c₀) (by
      rintro (i | i)
      exacts [Z.deg i, (D.hom _ _).1])
    have a0 := (hα (co M T) (by rintro (i | i); exacts [(IsConvexMeasureExistsPred82.2 i).2, hc])).1
    have sumDef_200 : prod_eq_lem_2 α (co M T) ≠ 0 := fun e => a0 (congrFun e _)
    obtain ⟨S, h1, h2⟩ := finrank_sum_iff_lem_2 Z
    rw [add_comm]
    refine (((k.hRK _ _ K _ _ sumDef_200 sumDef_200).1 none a0 _).2 ⟨fun i => some (finSumFinEquiv.symm i),
      AlgebraicIndependent.comp (x := fun i => prod_eq_lem_2 α (co M T) (some i) / prod_eq_lem_2 α (co M T) none)
        (ideal_iff_of_mvpoly_poly_lem_4.2 fun R o e => matrix_linear_eq_zero_of_mvpoly_poly_lem_20 hj o fun t ht => ?_) _ finSumFinEquiv.symm.injective⟩).trans
      (artin_galois_le_lem_2340 k.hRK x0 sumDef_200 fun i j => polynomial_rings_iff_lem_504 (artin_galois_mem_of_deg_lem hn x0 (polynomial_rings_le_lem_372 K _) i j))
    choose a ha using fun i => (⟨_, polynomial_rings_exists_lem_828 (div_ne_zero (ht i) (div_ne_zero (IsConvexMeasureExistsPred82.2 i).1 (IsConvexMeasureExistsPred82.2 i).2))⟩ : ∃ a, ex a = _)
    have m := (h1 _).2 ⟨a, rfl⟩
    have polynomial_rings_eq_of_matrix_lem_166 := matrix_linear_eq_lem_7250 (M := M) l mvpoly_poly_eq_lem_1986 hT (submodule_abs_eq_lem_4 D.symm m)
    have w := (abs_exists_lem_138 l D.symm hT).ge ⟨_, m, rfl⟩
    obtain ⟨a1, a2⟩ := hα (co M (T + IsMatrixCoeffMatrixEqZeroPred g (∑ j, a j • S j))) (by
      rintro (i | i) <;> rw [polynomial_rings_eq_of_matrix_lem_166]
      exacts [mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (IsConvexMeasureExistsPred82.2 i).2, mul_ne_zero (torus_fourier_ne_zero_lem_4 _) hc])
    rw [← tensor_liouville_eq_zero_of_mvpoly_poly_lem (X := absDef_574 g r) (θ := fun x => prod_eq_lem_2 α (co M x)) ⟨w.1, fun f h => (s w).2 f (matrix_linear_subset_of_deg_lem _ hn K h)⟩
      a1 some o e]
    congr 2
    funext i
    refine .symm ((a2 i).trans ?_)
    rcases i with i | i
    · rw [Sum.elim_inl, Sum.elim_inl, polynomial_rings_eq_of_matrix_lem_166, polynomial_rings_eq_of_matrix_lem_166, h2, add_comm, artin_galois_eq_lem_10166, mul_assoc, mul_div_mul_left _ _ (torus_fourier_ne_zero_lem_4 _),
        mul_div_assoc, ha]
      exact div_mul_cancel₀ _ (div_ne_zero (IsConvexMeasureExistsPred82.2 i).1 (IsConvexMeasureExistsPred82.2 i).2)
    · exact mvpoly_poly_iff_lem_160 (pu T hT _ w) _ _
  · have fwd : ∀ γ, MatrixLinearNs1276 γ → ∀ f ∈ D.polynomial_rings_iff_lem_218, ∃ f' ∈ D.polynomial_rings_iff_lem_218, ∀ T ∈ absDef_574 g r, f T = 0 ↔ f' (arithmeticAction γ.1 T) = 0 := by
      rintro γ hγ _ ⟨m, P, hP, -, rfl⟩
      obtain ⟨e, e0, h⟩ := b.mono
      obtain ⟨π, ζ, h1, h2, h3⟩ := h γ hγ
      choose ι hι using D.perm (π none)
      refine ⟨_, ⟨_, bind₁ (fun i => C (mvpolyPolyDef_182 ζ (D.α i))⁻¹ * X (ι i)) P, hP.aeval _ fun i => isHomogeneous_C_mul_X _ _,
        fun _ => trivial, rfl⟩, fun T hT => ?_⟩
      obtain ⟨s, -, hs⟩ := h3 T hT
      have s0 : s ≠ 0 := fun z => supp_abs_ne_lem b (polynomial_rings_mem_lem_578 G l hγ hT) (funext fun i => by
        simpa [z] using hs (i.1, (π i.1).symm i.2))
      have : (fun i => eval (D.θ (arithmeticAction γ.1 T)) (C (mvpolyPolyDef_182 ζ (D.α i))⁻¹ * X (ι i))) = s ^ N • D.θ T := funext fun i => by
        rw [map_mul, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (supp_deg_iff_lem.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
        change mvpolyPolyDef_182 _ _ = _ * (_ * mvpolyPolyDef_182 _ _)
        rw [hι, matrix_linear_eq_lem_2352, ← hN i, ← deg_abs_eq_lem_8, ← deg_eq_lem_64]
        congr 1
        funext k
        rw [← h2 k.1]
        exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
      simp only [matrix_linear_eq_lem_13820, this, artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
      simp [s0]
    refine ⟨fun T T' h => ⟨h.1, h.2 ▸ polynomial_rings_mem_lem_578 G l hγ h.1⟩, fun T h => ⟨_, h, rfl⟩, fun T h =>
      ⟨_, polynomial_rings_mem_lem_578 G l (matrix_linear_eq_lem_3084 l hγ) h, by simpa using (matrix_linear_eq_lem_4446 G l (matrix_linear_eq_lem_3084 l hγ) h).symm⟩, fun f h =>
        (fwd γ hγ f h).imp fun f' a => ⟨a.1, fun T T' h => h.2 ▸ a.2 T h.1⟩, fun f h =>
        (fwd _ (matrix_linear_eq_lem_3084 l hγ) f h).imp fun f' a => ⟨a.1, fun T T' h => ?_⟩⟩
    rw [h.2, a.2 _ (polynomial_rings_mem_lem_578 G l hγ h.1), matrix_linear_eq_lem_4446 G l hγ h.1]

end OptimalSubvarieties.C
