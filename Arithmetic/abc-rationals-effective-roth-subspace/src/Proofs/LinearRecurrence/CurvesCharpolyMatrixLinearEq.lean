import Proofs.CoreArithmetic.CurvesMvpolyPolyEq
import Proofs.CombinatoricsGraph.CurvesCombinatoricsGraphNat

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

section Charpoly
variable {K : Type*} [Field K]

private lemma matrix_linear_eq_lem_3504 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (μ : K) {k : ℕ}
    (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  refine le_antisymm ?_ fun v core_arithmetic_eq_lem_15176 ↦ (f.mem_maxGenEigenspace μ v).2 ⟨k, core_arithmetic_eq_lem_15176⟩
  rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
  exact fun v core_arithmetic_eq_lem_15176 ↦ Module.End.pow_map_zero_of_le hk core_arithmetic_eq_lem_15176

private lemma finrank_eq_lem_306 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have := LinearMap.finrank_range_add_finrank_ker φ
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

private lemma matrix_linear_dvd_of_surj_lem [IsAlgClosed K] {V W : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (h : g ∘ₗ π = π ∘ₗ f) : g.charpoly ∣ f.charpoly := by
  classical
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (LinearMap.charpoly_monic g).ne_zero ?_
  rw [Multiset.le_iff_count]
  intro μ
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  set k := f.maxGenEigenspaceIndex μ + g.maxGenEigenspaceIndex μ
  rw [matrix_linear_eq_lem_3504 f μ (k := k) (Nat.le_add_right _ _),
    matrix_linear_eq_lem_3504 g μ (k := k) (Nat.le_add_left _ _),
    finrank_eq_lem_306, finrank_eq_lem_306]
  have hc := Module.End.commute_pow_left_of_commute
    (f := π) (g := f - μ • 1) (g₂ := g - μ • 1)
    (by ext v; simpa using LinearMap.congr_fun h v) k
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.mapQ _ _ π ?_) fun w ↦ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨π v, LinearMap.congr_fun hc v⟩
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

private def mvpoly_poly_prod_exists_lem_6 (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] : Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

private lemma matrix_linear_eq_lem_1556 {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W]
    [Module K W] [IsScalarTower K K[X] W] [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) :
    (mvpoly_poly_prod_exists_lem_6 K W).charpoly = (mvpoly_poly_prod_exists_lem_6 K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (mvpoly_poly_prod_exists_lem_6 K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, mvpoly_poly_prod_exists_lem_6]

private lemma ideal_eq_lem_230 {d : K[X]} (hd : d ≠ 0)
    [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (mvpoly_poly_prod_exists_lem_6 K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : mvpoly_poly_prod_exists_lem_6 K (K[X] ⧸ Ideal.span {d}) =
      Algebra.lmul K (AdjoinRoot d) (AdjoinRoot.root d) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk _ (X * q) = Ideal.Quotient.mk _ X * Ideal.Quotient.mk _ q
    rw [map_mul]
  have hc := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hd, Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix] at hc
  rw [hT]
  exact hc

private lemma ideal_prod_eq_lem {n : ℕ} (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (mvpoly_poly_prod_exists_lem_6 K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly =
      ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [matrix_linear_eq_lem_1556 (Fin.consLinearEquiv K[X] fun i ↦ K[X] ⧸ Ideal.span {d i}),
      show mvpoly_poly_prod_exists_lem_6 K ((K[X] ⧸ Ideal.span {d 0}) ×
          ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (mvpoly_poly_prod_exists_lem_6 K _).prodMap (mvpoly_poly_prod_exists_lem_6 K _) from rfl, LinearMap.charpoly_prodMap,
      ideal_eq_lem_230 (hd 0), ih _ fun i ↦ hd i.succ, Fin.prod_univ_succ]

private lemma ideal_finite_lem {S : Type*} [CommRing S] [IsDomain S]
    [Algebra K[X] S] [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ}
    (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (mvpoly_poly_prod_exists_lem_6 K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hd := Ideal.smithCoeffs_ne_zero b _ hI
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨this, ?_⟩
  rw [← matrix_linear_eq_lem_1556 e, ideal_prod_eq_lem _ hd]
  refine .trans (.prod _ _ _ fun i _ ↦ associated_mul_unit_left _ _ ?_)
    (associated_norm_prod_smith b hx).symm
  exact isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 (hd i))).isUnit

private lemma matrix_linear_dvd_of_ideal_lem_2 [IsAlgClosed K] {S : Type*} [CommRing S] [Algebra K[X] S]
    [Algebra K S] [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] [Module.Finite K (S ⧸ J)] :
    (mvpoly_poly_prod_exists_lem_6 K (S ⧸ J)).charpoly ∣ (mvpoly_poly_prod_exists_lem_6 K (S ⧸ I)).charpoly :=
  matrix_linear_dvd_of_surj_lem _ _ ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K)
    (Ideal.Quotient.factor_surjective hIJ)
    (LinearMap.ext fun v ↦ (map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v).symm)

end Charpoly

theorem card_eq_of_disjoint_lem : TensorLiouvilleNs20 := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, h_step_hyp_47216⟩ := hA.prop_fld_2050
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible)
  let mvpoly_poly_card_le_lem_30 := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := .of_basis mvpoly_poly_card_le_lem_30
  have : Module.Finite K[X] (AdjoinRoot G) := .of_basis mvpoly_poly_card_le_lem_30
  set x := AdjoinRoot.mk G (derivative G ^ p) with hx
  set y := AdjoinRoot.mk G (derivDef_132 G ^ p) with hy
  set w := AdjoinRoot.mk G ((u * derivative G + v * derivDef_132 G) ^ p) with hw
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * derivDef_132 G))
  have h_step_hyp_45084 : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [hw, hx, hy, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hΔ : Δ.natDegree = a * N * (N - 1) := hA.nat_deg_eq_fld
  have h_le_hyp_10234 : Δ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) <| by
    have := h_step_hyp_47216 1 (one_dvd _) (one_dvd _)
    omega
  have h_step_hyp_7622 : Φ ≠ 0 := fun h ↦ by
    have := h_step_hyp_47216 Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hx, map_pow, map_pow, ← hA.mvpoly_poly_discr_eq_lem]
  have h_step_hyp_41738 : Algebra.norm K[X] w = Φ ^ p := by rw [hw, map_pow, map_pow]
  have hx0 : x ≠ 0 := fun h ↦ pow_ne_zero p h_le_hyp_10234 (by rw [← hnx, h, Algebra.norm_zero])
  have hw0 : w ≠ 0 := fun h ↦ pow_ne_zero p h_step_hyp_7622 (by rw [← h_step_hyp_41738, h, Algebra.norm_zero])
  obtain ⟨_, h_sum_hyp_358⟩ := ideal_finite_lem (K := K) mvpoly_poly_card_le_lem_30 hx0
  obtain ⟨_, h_mem_hyp_3452⟩ := ideal_finite_lem (K := K) mvpoly_poly_card_le_lem_30 hw0
  set J := Ideal.span {x, w}
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_ideal_hyp_148 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) :=
    Module.Finite.of_surjective ((Ideal.Quotient.factorₐ K hxJ).toLinearMap)
      (Ideal.Quotient.factor_surjective hxJ)
  have h_dvd_hyp_14 := (matrix_linear_dvd_of_ideal_lem_2 (K := K) hxJ).trans (hnx ▸ h_sum_hyp_358.dvd)
  have h_dvd_hyp_190 := (matrix_linear_dvd_of_ideal_lem_2 (K := K) h_ideal_hyp_148).trans (h_step_hyp_41738 ▸ h_mem_hyp_3452.dvd)
  set γ := gcd Δ Φ
  have h_le_hyp_8336 : γ ≠ 0 := fun h ↦ h_le_hyp_10234 ((gcd_eq_zero_iff Δ Φ).mp h).1
  obtain ⟨α, β, hαβ⟩ := (isCoprime_div_gcd_div_gcd h_step_hyp_7622).pow (m := p) (n := p)
  have h_step_hyp_2146 := EuclideanDomain.mul_div_cancel' h_le_hyp_8336 (gcd_dvd_left Δ Φ)
  have h_eq_hyp_2490 := EuclideanDomain.mul_div_cancel' h_le_hyp_8336 (gcd_dvd_right Δ Φ)
  have h_zmod_eq_zero_hyp_2 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    rw [← h_step_hyp_2146, ← h_eq_hyp_2490]
    linear_combination (-(γ ^ p)) * hαβ
  have h_dvd_hyp_54 : (mvpoly_poly_prod_exists_lem_6 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    h_zmod_eq_zero_hyp_2 ▸ dvd_add (dvd_mul_of_dvd_right h_dvd_hyp_14 α) (dvd_mul_of_dvd_right h_dvd_hyp_190 β)
  have matrix_eq_zero_lem_168 : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (mvpoly_poly_prod_exists_lem_6 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_dvd_hyp_54 (pow_ne_zero _ h_le_hyp_8336)
  have hγ : γ.natDegree + 2 * N < Δ.natDegree :=
    hΔ ▸ h_step_hyp_47216 γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [finrank_quotient_span_eq_natDegree_norm mvpoly_poly_card_le_lem_30 hx0, hnx, natDegree_pow]
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y)
  let φ : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have det_exists_lem_30 : J.restrictScalars K ≤ LinearMap.ker φ := by
    intro z hz
    obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hz
    have artin_galois_eq_lem_782 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨Ideal.Quotient.mk _ (s * AdjoinRoot.mk G (v ^ p)), ?_⟩
    simp only [L, LinearMap.mulLeft_apply, h_step_hyp_45084, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, map_add, map_mul, artin_galois_eq_lem_782]
    ring
  have h_finrank_eq_hyp_14 := LinearMap.finrank_le_finrank_of_surjective
    (f := (J.restrictScalars K).liftQ φ det_exists_lem_30 ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap) fun z ↦ by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  have hmul : p * (γ.natDegree + (2 * N + 1)) ≤ p * Δ.natDegree :=
    Nat.mul_le_mul_left p (by omega)
  rw [hQ] at hsum
  rw [mul_add] at hmul
  change p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end ExplicitBounds.Curves
