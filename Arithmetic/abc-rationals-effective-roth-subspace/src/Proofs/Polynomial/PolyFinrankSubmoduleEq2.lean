import Proofs.Polynomial.PolyFinsetCoeff10
import Proofs.Polynomial.PolyMatrixDet35

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

section Charpoly
variable {K : Type*} [Field K]

private lemma linear_map_eq_lem_18 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (μ : K) {k : ℕ}
    (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  refine le_antisymm ?_ fun v aux_sym_6589 ↦ (f.mem_maxGenEigenspace μ v).2 ⟨k, aux_sym_6589⟩
  rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
  exact fun v aux_sym_6589 ↦ Module.End.pow_map_zero_of_le hk aux_sym_6589

private lemma finrank_linear_map_eq_lem_3 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have := LinearMap.finrank_range_add_finrank_ker φ
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

private lemma of_linear_map_lem_21 [IsAlgClosed K] {V W : Type*} [AddCommGroup V]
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
  rw [linear_map_eq_lem_18 f μ (k := k) (Nat.le_add_right _ _),
    linear_map_eq_lem_18 g μ (k := k) (Nat.le_add_left _ _),
    finrank_linear_map_eq_lem_3, finrank_linear_map_eq_lem_3]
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

private def aux_sym_7516 (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] : Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

private lemma eq_of_poly_linear_map_lem_2 {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W]
    [Module K W] [IsScalarTower K K[X] W] [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) :
    (aux_sym_7516 K W).charpoly = (aux_sym_7516 K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (aux_sym_7516 K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, aux_sym_7516]

private lemma poly_ideal_eq_lem_2 {d : K[X]} (hd : d ≠ 0)
    [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (aux_sym_7516 K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : aux_sym_7516 K (K[X] ⧸ Ideal.span {d}) =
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

private lemma poly_ideal_lem {n : ℕ} (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (aux_sym_7516 K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly =
      ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [eq_of_poly_linear_map_lem_2 (Fin.consLinearEquiv K[X] fun i ↦ K[X] ⧸ Ideal.span {d i}),
      show aux_sym_7516 K ((K[X] ⧸ Ideal.span {d 0}) ×
          ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (aux_sym_7516 K _).prodMap (aux_sym_7516 K _) from rfl, LinearMap.charpoly_prodMap,
      poly_ideal_eq_lem_2 (hd 0), ih _ fun i ↦ hd i.succ, Fin.prod_univ_succ]

private lemma poly_ideal_exists_lem {S : Type*} [CommRing S] [IsDomain S]
    [Algebra K[X] S] [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ}
    (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (aux_sym_7516 K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hd := Ideal.smithCoeffs_ne_zero b _ hI
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨this, ?_⟩
  rw [← eq_of_poly_linear_map_lem_2 e, poly_ideal_lem _ hd]
  refine .trans (.prod _ _ _ fun i _ ↦ associated_mul_unit_left _ _ ?_)
    (associated_norm_prod_smith b hx).symm
  exact isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 (hd i))).isUnit

private lemma of_poly_ideal_lem_4 [IsAlgClosed K] {S : Type*} [CommRing S] [Algebra K[X] S]
    [Algebra K S] [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] [Module.Finite K (S ⧸ J)] :
    (aux_sym_7516 K (S ⧸ J)).charpoly ∣ (aux_sym_7516 K (S ⧸ I)).charpoly :=
  of_linear_map_lem_21 _ _ ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K)
    (Ideal.Quotient.factor_surjective hIJ)
    (LinearMap.ext fun v ↦ (map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v).symm)

end Charpoly

theorem aux_lem_31553 : AuxNs506 := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, h_step_41736⟩ := hA.fld_2562
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible)
  let aux_sym_5053 := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := .of_basis aux_sym_5053
  have : Module.Finite K[X] (AdjoinRoot G) := .of_basis aux_sym_5053
  set x := AdjoinRoot.mk G (derivative G ^ p) with hx
  set y := AdjoinRoot.mk G (polySumDef_37 G ^ p) with hy
  set w := AdjoinRoot.mk G ((u * derivative G + v * polySumDef_37 G) ^ p) with hw
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * polySumDef_37 G))
  have h_step_39809 : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [hw, hx, hy, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hΔ : Δ.natDegree = a * N * (N - 1) := hA.poly_fld_2
  have h_step_36501 : Δ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) <| by
    have := h_step_41736 1 (one_dvd _) (one_dvd _)
    omega
  have h_step_6692 : Φ ≠ 0 := fun h ↦ by
    have := h_step_41736 Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hx, map_pow, map_pow, ← hA.aux_sym_9128]
  have h_step_36821 : Algebra.norm K[X] w = Φ ^ p := by rw [hw, map_pow, map_pow]
  have hx0 : x ≠ 0 := fun h ↦ pow_ne_zero p h_step_36501 (by rw [← hnx, h, Algebra.norm_zero])
  have hw0 : w ≠ 0 := fun h ↦ pow_ne_zero p h_step_6692 (by rw [← h_step_36821, h, Algebra.norm_zero])
  obtain ⟨_, h_step_54562⟩ := poly_ideal_exists_lem (K := K) aux_sym_5053 hx0
  obtain ⟨_, h_step_44775⟩ := poly_ideal_exists_lem (K := K) aux_sym_5053 hw0
  set J := Ideal.span {x, w}
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_step_54908 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) :=
    Module.Finite.of_surjective ((Ideal.Quotient.factorₐ K hxJ).toLinearMap)
      (Ideal.Quotient.factor_surjective hxJ)
  have h_step_4399 := (of_poly_ideal_lem_4 (K := K) hxJ).trans (hnx ▸ h_step_54562.dvd)
  have h_step_41552 := (of_poly_ideal_lem_4 (K := K) h_step_54908).trans (h_step_36821 ▸ h_step_44775.dvd)
  set γ := gcd Δ Φ
  have h_step_29846 : γ ≠ 0 := fun h ↦ h_step_36501 ((gcd_eq_zero_iff Δ Φ).mp h).1
  obtain ⟨α, β, hαβ⟩ := (isCoprime_div_gcd_div_gcd h_step_6692).pow (m := p) (n := p)
  have h_step_1850 := EuclideanDomain.mul_div_cancel' h_step_29846 (gcd_dvd_left Δ Φ)
  have h_step_14167 := EuclideanDomain.mul_div_cancel' h_step_29846 (gcd_dvd_right Δ Φ)
  have h_step_41685 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    rw [← h_step_1850, ← h_step_14167]
    linear_combination (-(γ ^ p)) * hαβ
  have h_step_12752 : (aux_sym_7516 K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    h_step_41685 ▸ dvd_add (dvd_mul_of_dvd_right h_step_4399 α) (dvd_mul_of_dvd_right h_step_41552 β)
  have aux_sym_5952 : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (aux_sym_7516 K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_step_12752 (pow_ne_zero _ h_step_29846)
  have hγ : γ.natDegree + 2 * N < Δ.natDegree :=
    hΔ ▸ h_step_41736 γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [finrank_quotient_span_eq_natDegree_norm aux_sym_5053 hx0, hnx, natDegree_pow]
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y)
  let φ : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have aux_sym_5181 : J.restrictScalars K ≤ LinearMap.ker φ := by
    intro z hz
    obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hz
    have aux_sym_1068 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨Ideal.Quotient.mk _ (s * AdjoinRoot.mk G (v ^ p)), ?_⟩
    simp only [L, LinearMap.mulLeft_apply, h_step_39809, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, map_add, map_mul, aux_sym_1068]
    ring
  have h_step_18561 := LinearMap.finrank_le_finrank_of_surjective
    (f := (J.restrictScalars K).liftQ φ aux_sym_5181 ∘ₗ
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

end aux_sym_4781.AuxNs6255
