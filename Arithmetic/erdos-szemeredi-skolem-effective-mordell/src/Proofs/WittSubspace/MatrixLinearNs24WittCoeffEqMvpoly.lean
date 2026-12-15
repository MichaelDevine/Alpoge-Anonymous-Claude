module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyStruct84

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A B : Type} [CommRing A] [CommRing B]

private theorem coeff_eq_of_mvpoly_poly_lem_302 (y : ArtinGaloisNs1088 p σ A) (G : MvPolynomial σ ℤ) :
    (aeval y G).coeff 0 = aeval (fun l => (y l).coeff 0) G := by
  have := DFunLike.congr_fun
    (comp_aeval y (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this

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

private theorem coeff_eq_of_witt_lem_92 {t : WittVector p A} (ht : t.coeff 0 = 1) (n : ℕ)
    (w : WittVector p A) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem witt_subspace_prop_lem_10 {𝒞 : Cone} {y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A} (hy : 𝒞.IsWittSubspacePropPred52 y)
    (f : A →+* B) : 𝒞.IsWittSubspacePropPred52 (ArtinGaloisNs1088.map f y) := by
  obtain ⟨hI, α, hα⟩ := hy
  refine ⟨fun G hG => by rw [witt_eq_of_mvpoly_poly_lem_10, hI G hG, map_zero], α, ?_⟩
  rw [witt_eq_of_mvpoly_poly_lem_10, WittVector.map_coeff]
  exact hα.map f

end Witt

section h_step_hyp_26134

variable {σ ι R M : Type} [CommSemiring R]

private theorem weighted_homog_prop_of_mvpoly_poly_lem_30 [AddCommMonoid M] {τ : Type} {w : σ → M}
    {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i) {G : MvPolynomial σ R} {m : M}
    (hG : G.IsWeightedHomogeneous w m) : (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

private theorem poly_weighted_homog_prop_of_mvpoly_lem [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem tot_deg_le_of_mvpoly_poly_lem_124 (φ : MvPolynomial σ R) (F : Polynomial R) :
    (Polynomial.aeval φ F).totalDegree ≤ F.natDegree * φ.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem sum_le_of_mvpoly_poly_lem_30 {w : σ → ℕ} (s : Finset ι)
    (E T : ι → MvPolynomial σ R) {N : ℕ} (hE : ∀ i ∈ s, (E i).IsWeightedHomogeneous w 0)
    (hT : ∀ i ∈ s, (T i).weightedTotalDegree w ≤ N) :
    (∑ i ∈ s, E i * T i).weightedTotalDegree w ≤ N := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add, hE i hi (mem_support_iff.mp ha), zero_add]
  exact (le_weightedTotalDegree w hb).trans (hT i hi)

end h_step_hyp_26134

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

variable (𝒞 : Cone) {k : Type} [Field k] (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)

private def IsWittSubspaceLtPred (l : 𝒞.θ ⊕ 𝒞.η) : ConvexMeasureNs106 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

private def primeCoeffDef (k : Type) [Field k] : CoreArithmeticNs16 k 𝒞.depth :=
  rename (IsWittSubspaceLtPred 𝒞) (map (Int.castRingHom k) root)

variable {𝒞 root}

private theorem coeff_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra k A]
    (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A) :
    ev k 𝒞.depth y (primeCoeffDef 𝒞 root k) = aeval (fun l => (y l).coeff 0) root := by
  rw [primeCoeffDef, ev, aeval_rename, ← algebraMap_int_eq, aeval_map_algebraMap]
  rfl

private theorem weighted_homog_eq_lem_34
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : root.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef 0) (p : ℕ) :
    (primeCoeffDef 𝒞 root k).IsWeightedHomogeneous
      (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) 0 :=
  weighted_homog_prop_of_mvpoly_poly_lem_30 (fun l => by simp [IsWittSubspaceLtPred])
    fun d hd => witt_subspace_prop_of_mvpoly_poly_lem_138 fun h => hd (by rw [coeff_map, h, map_zero])

private theorem weighted_homog_eq_lem_12 :
    (primeCoeffDef 𝒞 root k).IsWeightedHomogeneous (fun v => v.1.2) 0 :=
  weighted_homog_prop_of_mvpoly_poly_lem_30 (w := fun _ => 0) (fun l => by simp [IsWittSubspaceLtPred])
    fun d _ => by simp [Finsupp.weight_apply]

private theorem tot_deg_le_lem_10 :
    (primeCoeffDef 𝒞 root k).totalDegree ≤ root.totalDegree :=
  (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))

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

theorem witt_subspace_eq_lem_440 : IsWittSubspaceEqPred784 := by
  classical
  intro core_arithmetic_le_lem_6836 𝒞 g e b hg ⟨root, q, p₀, witt_subspace_prop_of_mvpoly_poly_lem_138, hq, h_step_hyp_25696, hA⟩ d
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_6836 𝒞
  refine ⟨max p₀ (b + c + q.natDegree * root.totalDegree), fun p _ hp => ?_⟩
  obtain ⟨hsep, h_step_hyp_47064⟩ := hA p ((le_max_left _ _).trans_lt hp)
  have hbc : b + c + q.natDegree * root.totalDegree < p := (le_max_right _ _).trans_lt hp
  intro x hx
  have h_step_hyp_58130 : q.map (Int.castRingHom (AlgClosureLoc6 p)) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom (AlgClosureLoc6 p))).roots.toFinset with hs
  have h_step_hyp_9356 : Lagrange.nodal s id = q.map (Int.castRingHom (AlgClosureLoc6 p)) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : AlgClosureLoc6 p, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots h_step_hyp_58130, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
    exact Iff.rfl
  have hcard : s.card ≤ q.natDegree := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (hq.natDegree_map _).le)
  have h_step_hyp_7254 : ∀ ω : s, 𝒞.IsMvpolyPolyPropPred168 p (𝒞.mvpolyPolyIdealDef_192 root (ω : AlgClosureLoc6 p)) g (p * e + b) c := by
    intro ω
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := h_step_hyp_47064 ω ((hmem ω).mp ω.2)
    rw [← hdim]
    exact hc p (AlgClosureLoc6 p) _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw
  choose P hPdeg h_step_hyp_14566 h_step_hyp_15192 using fun ω : s =>
    h_step_hyp_7254 ω {j // aeval (fun l => (x j l).coeff 0) root = (ω : AlgClosureLoc6 p)} (fun j => x j.1)
      (fun j => hx j.1) fun j =>
        witt_subspace_eq_zero_lem_26 (j.2.trans (Algebra.algebraMap_self_apply _).symm)
  refine ⟨fun f => ∑ ω : s,
    Polynomial.aeval (primeCoeffDef 𝒞 root (AlgClosureLoc6 p)) (Lagrange.basis s id ω) * P ω f,
    fun f => ⟨?_, ?_, ?_⟩, fun j => ?_, fun A _ _ y hy => ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun ω _ => ?_
    simpa using (poly_weighted_homog_prop_of_mvpoly_lem (weighted_homog_eq_lem_34 witt_subspace_prop_of_mvpoly_poly_lem_138 p)
      _).mul (hPdeg ω f).1
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ω _ => ?_)
    have h1 := (tot_deg_le_of_mvpoly_poly_lem_124 (primeCoeffDef 𝒞 root (AlgClosureLoc6 p))
      (Lagrange.basis s id ω)).trans
      (Nat.mul_le_mul ((Lagrange.natDegree_basis (Set.injOn_id _) ω.2).le.trans
        ((Nat.sub_le _ _).trans hcard)) tot_deg_le_lem_10)
    have h2 := (hPdeg ω f).2.1
    refine (totalDegree_mul _ _).trans ?_
    rw [mul_add, mul_one]
    linarith
  · exact sum_le_of_mvpoly_poly_lem_30 _ _ _
      (fun ω _ => poly_weighted_homog_prop_of_mvpoly_lem weighted_homog_eq_lem_12 _)
      fun ω _ => (hPdeg ω f).2.2
  · set r := aeval (fun l => (x j l).coeff 0) root
    have hj : r ∈ s := (hmem _).mpr (poly_coeff_eq_zero_of_prime_lem_2 h_step_hyp_25696 (x j) (hx j).1)
    obtain ⟨f, hf⟩ := h_step_hyp_14566 ⟨r, hj⟩ ⟨j, rfl⟩
    refine ⟨f, ?_⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ω : s, ev _ _ (x j)
        (Polynomial.aeval (primeCoeffDef 𝒞 root (AlgClosureLoc6 p)) (Lagrange.basis s id ω)) =
        (Lagrange.basis s id ω).eval r := fun ω => by
      rw [← Polynomial.aeval_algHom_apply, coeff_eq_of_prime_lem_10]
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
  set r := aeval (fun l => (y l).coeff 0) root with h_step_hyp_7974
  have hr : Polynomial.aeval r (Lagrange.nodal s id) = 0 := by
    rw [h_step_hyp_9356, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    exact poly_coeff_eq_zero_of_prime_lem_2 h_step_hyp_25696 y hy.1
  have zmodDef_48 : ∀ y' : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) A,
      (fun l => (y' l).coeff 0) = (fun l => (y l).coeff 0) → ∀ f,
      ev (AlgClosureLoc6 p) _ y' (∑ ω : s,
        Polynomial.aeval (primeCoeffDef 𝒞 root (AlgClosureLoc6 p)) (Lagrange.basis s id ω) * P ω f) =
      ∑ ω : s, Polynomial.aeval r (Lagrange.basis s id ω) * ev (AlgClosureLoc6 p) _ y' (P ω f) := by
    intro y' hy' f
    simp only [map_sum, map_mul, ← Polynomial.aeval_algHom_apply, coeff_eq_of_prime_lem_10, hy',
      ← h_step_hyp_7974]
  have h_step_hyp_14332 : ∀ ω : s, ∀ a : A, Ideal.Quotient.mk (Ideal.span {r - algebraMap (AlgClosureLoc6 p) A ω}) a = 0 →
      Polynomial.aeval r (Lagrange.basis s id ω) * a = 0 := by
    intro ω a ha
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    rw [mul_left_comm, poly_eq_zero_lem_44 ω.2 hr, mul_zero]
  have hquot : ∀ ω : s,
      (∀ f f', Ideal.Quotient.mk (Ideal.span {r - algebraMap (AlgClosureLoc6 p) A ω})
        ((aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (AlgClosureLoc6 p) _ y (P ω f) -
          (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (AlgClosureLoc6 p) _ y (P ω f')) = 0) ∧
      ∀ f (t : WittVector p A), t.coeff 0 = 1 →
        Ideal.Quotient.mk (Ideal.span {r - algebraMap (AlgClosureLoc6 p) A ω})
          (ev (AlgClosureLoc6 p) _ (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) (P ω f) - ev (AlgClosureLoc6 p) _ y (P ω f)) = 0 := by
    intro ω
    set I := Ideal.span {r - algebraMap (AlgClosureLoc6 p) A ω}
    set π := Ideal.Quotient.mkₐ (AlgClosureLoc6 p) I
    have matrix_eq_zero_lem_168 : ∀ G ∈ 𝒞.mvpolyPolyIdealDef_192 root (ω : AlgClosureLoc6 p),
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
      rw [← Ideal.Quotient.mkₐ_eq_mk (AlgClosureLoc6 p), map_sub, map_mul, map_mul, map_pow, map_pow]
      exact sub_eq_zero.mpr this
    · have := h2 f (WittVector.map (π : A →+* A ⧸ I) t) (by rw [WittVector.map_coeff, ht, map_one])
      have matrix_linear_exists_lem_288 : (fun l => WittVector.map (π : A →+* A ⧸ I) t ^ 𝒞.mvpolyPolyIdealDef l *
          ArtinGaloisNs1088.map (π : A →+* A ⧸ I) y l) =
          ArtinGaloisNs1088.map (π : A →+* A ⧸ I) (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) := by
        funext l
        simp [ArtinGaloisNs1088.map]
      rw [matrix_linear_exists_lem_288, witt_subspace_eq_lem_456, witt_subspace_eq_lem_456] at this
      rw [← Ideal.Quotient.mkₐ_eq_mk (AlgClosureLoc6 p), map_sub]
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

end Arithmetic2.AbelianHeights.MatrixLinearNs24
