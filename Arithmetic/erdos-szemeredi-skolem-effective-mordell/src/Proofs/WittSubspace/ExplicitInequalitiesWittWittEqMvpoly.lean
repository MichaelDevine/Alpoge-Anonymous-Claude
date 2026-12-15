module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeightedPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A B : Type} [CommRing A] [CommRing B]

private theorem witt_eq_of_mvpoly_poly_lem_10 (f : A →+* B) (y : ArtinGaloisNs1088 p σ A) (G : MvPolynomial σ ℤ) :
    aeval (ArtinGaloisNs1088.map f y) G = WittVector.map f (aeval y G) := by
  have := DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) f).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this.symm

private theorem witt_subspace_eq_lem_456 {k : Type} [Field k] [Algebra k A] [Algebra k B] {dep : σ → ℕ}
    (f : A →ₐ[k] B) (y : ArtinGaloisNs1088 p σ A) (Q : CoreArithmeticNs16 k dep) :
    ev k dep (ArtinGaloisNs1088.map (f : A →+* B) y) Q = f (ev k dep y Q) := by
  have := DFunLike.congr_fun (comp_aeval (fun v : ConvexMeasureNs106 dep => (y v.1.1).coeff v.1.2) f) Q
  simpa [ev, ArtinGaloisNs1088.map, WittVector.map_coeff] using this.symm

private theorem witt_subspace_prop_lem_10 {𝒞 : Cone} {y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A} (hy : 𝒞.IsWittSubspacePropPred52 y)
    (f : A →+* B) : 𝒞.IsWittSubspacePropPred52 (ArtinGaloisNs1088.map f y) := by
  obtain ⟨hI, α, hα⟩ := hy
  refine ⟨fun G hG => by rw [witt_eq_of_mvpoly_poly_lem_10, hI G hG, map_zero], α, ?_⟩
  rw [witt_eq_of_mvpoly_poly_lem_10, WittVector.map_coeff]
  exact hα.map f

end Witt

private theorem poly_weighted_homog_prop_of_mvpoly_lem {σ R M : Type} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem poly_eq_zero_lem_44 {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

section Cone

variable {𝒞 : Cone} {k : Type} [Field k] {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}

private theorem witt_subspace_eq_zero_lem_26 {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.mvpolyPolyIdealDef_192 root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.mvpolyPolyIdealDef_192 root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

private theorem poly_coeff_eq_zero_of_prime_lem_2 {q : Polynomial ℤ} (h_step_hyp_25696 : Polynomial.aeval root q ∈ 𝒞.I)
    {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A)
    (hy : ∀ G ∈ 𝒞.I, aeval y G = 0) :
    Polynomial.aeval (aeval (fun l => (y l).coeff 0) root) q = 0 := by
  have h := Polynomial.aeval_algHom_apply
    (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom (aeval y root) q
  rw [Polynomial.aeval_algHom_apply (aeval y) root q, hy _ h_step_hyp_25696, map_zero] at h
  rw [← coeff_eq_of_mvpoly_poly_lem_302]
  exact h

end Cone

theorem witt_subspace_ne_zero_lem_200 : IsMvpolyPolyWeightedHomogEqZeroPred2 := by
  classical
  intro 𝒞 p _ k _ _ root q g w c witt_subspace_prop_of_mvpoly_poly_lem_138 hq h_step_hyp_25696 hsep h_step_hyp_7254 D _ x hx
  have h_step_hyp_58130 : q.map (Int.castRingHom k) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom k)).roots.toFinset with hs
  have h_step_hyp_9356 : Lagrange.nodal s id = q.map (Int.castRingHom k) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : k, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots h_step_hyp_58130, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
  choose P hPdeg h_step_hyp_14566 h_step_hyp_15192 using fun ω : s =>
    h_step_hyp_7254 ω ((hmem ω).mp ω.2) {j // aeval (fun l => (x j l).coeff 0) root = (ω : k)}
      (fun j => x j.1) (fun j => hx j.1) fun j =>
        witt_subspace_eq_zero_lem_26 (j.2.trans (Algebra.algebraMap_self_apply _).symm)
  set ρ : CoreArithmeticNs16 k 𝒞.depth := rename (IsWittSubspaceLtPred 𝒞) (map (Int.castRingHom k) root) with hρ
  have h_step_hyp_43298 : ∀ (A : Type) [CommRing A] [Algebra k A] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A),
      ev k 𝒞.depth y ρ = aeval (fun l => (y l).coeff 0) root := fun A _ _ y => by
    rw [hρ, coeff_eq_of_mvpoly_poly_lem_150, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_weighted_homog_hyp : ρ.IsWeightedHomogeneous (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) 0 :=
    weighted_homog_eq_of_mvpoly_poly_lem_14 p fun d hd =>
      witt_subspace_prop_of_mvpoly_poly_lem_138 fun h => hd (by rw [coeff_map, h, map_zero])
  have key : ∀ (A : Type) [CommRing A] [Algebra k A] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.IsWittSubspacePropPred52 y →
      (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        (aeval y (𝒞.W f)).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f')) ∧
      ∀ f (t : WittVector p A), t.coeff 0 = 1 →
        ev k _ (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l)
            (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) := by
    intro A _ _ y hy
    set r := aeval (fun l => (y l).coeff 0) root with h_step_hyp_7974
    have hr : Polynomial.aeval r (Lagrange.nodal s id) = 0 := by
      rw [h_step_hyp_9356, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
      exact poly_coeff_eq_zero_of_prime_lem_2 h_step_hyp_25696 y hy.1
    have zmodDef_48 : ∀ y' : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A,
        (fun l => (y' l).coeff 0) = (fun l => (y l).coeff 0) → ∀ f,
        ev k _ y' (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        ∑ ω : s, Polynomial.aeval r (Lagrange.basis s id ω) * ev k _ y' (P ω f) := by
      intro y' hy' f
      simp only [map_sum, map_mul, ← Polynomial.aeval_algHom_apply, h_step_hyp_43298, hy', ← h_step_hyp_7974]
    have h_step_hyp_14332 : ∀ ω : s, ∀ a : A,
        Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω}) a = 0 →
        Polynomial.aeval r (Lagrange.basis s id ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [mul_left_comm, poly_eq_zero_lem_44 ω.2 hr, mul_zero]
    have hquot : ∀ ω : s,
        (∀ f f', Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
          ((aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P ω f) -
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P ω f')) = 0) ∧
        ∀ f (t : WittVector p A), t.coeff 0 = 1 →
          Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
            (ev k _ (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) (P ω f) - ev k _ y (P ω f)) = 0 := by
      intro ω
      set I := Ideal.span {r - algebraMap k A ω}
      set π := Ideal.Quotient.mkₐ k I
      have matrix_eq_zero_lem_168 : ∀ G ∈ 𝒞.mvpolyPolyIdealDef_192 root (ω : k),
          aeval (fun l => (ArtinGaloisNs1088.map (π : A →+* A ⧸ I) y l).coeff 0) G = 0 := by
        refine witt_subspace_eq_zero_lem_26 ?_
        rw [← coeff_eq_of_mvpoly_poly_lem_302, witt_eq_of_mvpoly_poly_lem_10, WittVector.map_coeff, coeff_eq_of_mvpoly_poly_lem_302, ← h_step_hyp_7974,
          ← π.commutes]
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
      obtain ⟨h1, h2⟩ := h_step_hyp_15192 ω _ (ArtinGaloisNs1088.map (π : A →+* A ⧸ I) y) (witt_subspace_prop_lem_10 hy _) matrix_eq_zero_lem_168
      refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
      · have := h1 f f'
        rw [witt_eq_of_mvpoly_poly_lem_10, witt_eq_of_mvpoly_poly_lem_10, WittVector.map_coeff, WittVector.map_coeff, witt_subspace_eq_lem_456,
          witt_subspace_eq_lem_456] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub, map_mul, map_mul, map_pow, map_pow]
        exact sub_eq_zero.mpr this
      · have := h2 f (WittVector.map (π : A →+* A ⧸ I) t)
          (by rw [WittVector.map_coeff, ht, map_one])
        have matrix_linear_exists_lem_288 : (fun l => WittVector.map (π : A →+* A ⧸ I) t ^ 𝒞.mvpolyPolyIdealDef l *
            ArtinGaloisNs1088.map (π : A →+* A ⧸ I) y l) =
            ArtinGaloisNs1088.map (π : A →+* A ⧸ I) (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) := by
          funext l
          simp [ArtinGaloisNs1088.map]
        rw [matrix_linear_exists_lem_288, witt_subspace_eq_lem_456, witt_subspace_eq_lem_456] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub]
        exact sub_eq_zero.mpr this
    refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
    · rw [zmodDef_48 y rfl, zmodDef_48 y rfl, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      linear_combination h_step_hyp_14332 ω _ ((hquot ω).1 f f')
    · have h_step_hyp_24042 : (fun l => (t ^ 𝒞.mvpolyPolyIdealDef l * y l).coeff 0) = fun l => (y l).coeff 0 :=
        funext fun l => coeff_eq_of_witt_lem_92 ht _ _
      rw [zmodDef_48 _ h_step_hyp_24042, zmodDef_48 y rfl]
      refine Finset.sum_congr rfl fun ω _ => ?_
      linear_combination h_step_hyp_14332 ω _ ((hquot ω).2 f t ht)
  refine ⟨fun f => ∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f,
    fun f => ?_, fun f => ?_, fun j => ?_, fun A _ _ y hy => (key A y hy).1,
    fun A _ _ y hy => (key A y hy).2⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun ω _ => ?_
    simpa using (poly_weighted_homog_prop_of_mvpoly_lem h_weighted_homog_hyp _).mul (hPdeg ω f).1
  · refine Finset.sup_le fun d hd => ?_
    obtain ⟨ω, -, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
    exact (le_weightedTotalDegree _ hd).trans
      ((witt_subspace_le_of_mvpoly_poly_lem_62 (poly_weighted_homog_prop_of_mvpoly_lem
        (weighted_homog_eq_of_mvpoly_poly_lem _) _) _).trans (hPdeg ω f).2.2)
  · set r := aeval (fun l => (x j l).coeff 0) root
    have hj : r ∈ s := (hmem _).mpr (poly_coeff_eq_zero_of_prime_lem_2 h_step_hyp_25696 (x j) (hx j).1)
    obtain ⟨f, hf⟩ := h_step_hyp_14566 ⟨r, hj⟩ ⟨j, rfl⟩
    refine ⟨f, ?_⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ω : s, ev _ _ (x j) (Polynomial.aeval ρ (Lagrange.basis s id ω)) =
        (Lagrange.basis s id ω).eval r := fun ω => by
      rw [← Polynomial.aeval_algHom_apply, h_step_hyp_43298]
      exact congrFun (Polynomial.coe_aeval_eq_eval _) _
    rw [map_sum, Finset.sum_eq_single ⟨r, hj⟩ ?_ (by simp)]
    · have h1 : (Lagrange.basis s id (⟨r, hj⟩ : s)).eval r = 1 :=
        Lagrange.eval_basis_self (Set.injOn_id _) hj
      rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, h1, one_mul]
      exact hf
    · intro ω _ hω
      have h0 : (Lagrange.basis s id ω).eval r = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (j := r) (Subtype.coe_injective.ne hω) hj
      rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, h0, zero_mul]

end Arithmetic2.AbelianHeights.ExplicitInequalities
