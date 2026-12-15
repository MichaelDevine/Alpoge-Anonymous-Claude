import Proofs.WittSubspace.WittSubspaceNs138DefsPrime202

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} {m : ℕ}

private lemma prime_lt_lem_24 [Fact p.Prime] {σ : Type} (v : ConvexMeasureNs106 fun _ : σ => m + 1) :
    0 < primeDef_202 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma witt_subspace_prop_lem_94 {σ S : Type} [CommRing S] {a b : ℕ} {P : CoreArithmeticNs16 S fun _ : σ => m + 1}
    (h : WittSubspaceWeightNs2 p m a P) (hb : b ≤ a) : WittSubspaceWeightNs2 p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma witt_subspace_prop_lem_338 {σ S : Type} [CommRing S] {a : ℕ} {P R : CoreArithmeticNs16 S fun _ : σ => m + 1}
    (hP : WittSubspaceWeightNs2 p m a P) (hR : WittSubspaceWeightNs2 p m a R) : WittSubspaceWeightNs2 p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma sum_mem_lem_2080 {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → CoreArithmeticNs16 S fun _ : σ => m + 1) (h : ∀ i ∈ s, WittSubspaceWeightNs2 p m a (P i)) :
    WittSubspaceWeightNs2 p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact witt_subspace_prop_lem_338 (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma witt_subspace_prop_lem_450 {σ S : Type} [CommRing S] {a b : ℕ} {P R : CoreArithmeticNs16 S fun _ : σ => m + 1}
    (hP : WittSubspaceWeightNs2 p m a P) (hR : WittSubspaceWeightNs2 p m b R) : WittSubspaceWeightNs2 p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma witt_subspace_eq_lem_1728 {σ S : Type} [CommRing S] (d : CombinatoricsGraphNs4 fun _ : σ => m + 1) (r : S) :
    WittSubspaceWeightNs2 p m (Finsupp.weight (fun v => primeDef_202 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma witt_subspace_eq_zero_lem_52 {σ S : Type} [CommRing S] {w : ℕ} {P : CoreArithmeticNs16 S fun _ : σ => m + 1}
    (h : WittSubspaceWeightNs2 p m (w + 1) P) : poly_tot_deg_mem_of_mvpoly_lem p m w P = 0 := by
  ext d
  simp only [poly_tot_deg_mem_of_mvpoly_lem, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma witt_subspace_prop_of_prime_lem_66 [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : CoreArithmeticNs16 S fun _ : σ => m + 1} (h : constantCoeff P = 0) : WittSubspaceWeightNs2 p m 1 P := by
  classical
  intro d hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.1 core_arithmetic_exists_lem_828
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 core_arithmetic_eq_lem_15176
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • primeDef_202 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero core_arithmetic_eq_lem_15176 (prime_lt_lem_24 v).ne')

private lemma witt_subspace_eq_zero_lem_50 {σ S : Type} [CommRing S] {P : CoreArithmeticNs16 S fun _ : σ => m + 1}
    (h : WittSubspaceWeightNs2 p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma witt_subspace_prop_lem_956 {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (ConvexMeasureNs106 fun _ : σ => m + 1) → ConvexMeasureNs106 fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : CoreArithmeticNs16 S fun _ : σ => m + 1} (h : WittSubspaceWeightNs2 p m a P) : WittSubspaceWeightNs2 p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine sum_mem_lem_2080 _ _ fun d hd => ?_
  rw [rename_monomial]
  refine witt_subspace_prop_lem_94 (witt_subspace_eq_lem_1728 _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma sum_eq_lem_2014 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma witt_subspace_eq_lem_2642 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (C a : CoreArithmeticNs16 S fun _ : ι => m + 1) = C a := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [aeval_C, algebraMap_eq]

private lemma sum_eq_lem_1368 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : κ => m + 1)) := by
  rw [map_mul, witt_subspace_eq_lem_2642, sum_eq_lem_2014, Finset.mul_sum]
  rfl

private lemma polynomial_rings_eq_lem_5162 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : CoreArithmeticNs16 S fun _ : ι => m + 1) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 p m A P).map f = matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [witt_subspace_eq_lem_2642, MvPolynomial.map_C, MvPolynomial.map_C, witt_subspace_eq_lem_2642]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (sum_eq_lem_2014 A v)).trans ?_).trans
      (congrArg (matrix_linear_prop_of_mvpoly_poly_lem_16 p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [sum_eq_lem_2014, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma sum_eq_of_prime_lem_2 [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : CoreArithmeticNs16 S fun _ : ι => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m B (matrix_linear_prop_of_mvpoly_poly_lem_16 p m A P) = matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, sum_eq_lem_2014, sum_eq_lem_2014, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    sum_eq_lem_1368 B _ (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def wittSubspaceDef_1038 {σ τ : Type} (v : ConvexMeasureNs106 fun _ : τ => m + 1) : ConvexMeasureNs106 fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def det_ne_zero_of_lin_indep_lem {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma witt_subspace_prop_lem_464 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (matrixDef_200 : IsWittTeichmullerMvpolyEqPred) {x : ArtinGaloisNs1088 p ι S} {A B : ι → κ → S}
    {y y' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1)} (hy : PolynomialRingsNs100 p m x A y) (hy' : PolynomialRingsNs100 p m 0 B y') :
    PolynomialRingsNs100 p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : PolynomialRingsNs100 p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : matrix_linear_prop_of_mvpoly_poly_lem_16 p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : ConvexMeasureNs106 fun _ : ι ⊕ ι => m + 1)) =
          matrix_linear_prop_of_mvpoly_poly_lem_16 p m A (X (⟨(l, j), h⟩ : ConvexMeasureNs106 fun _ : ι => m + 1)) :=
        (sum_eq_lem_2014 _ _).trans (sum_eq_lem_2014 A ⟨(l, j), h⟩).symm
      change WittSubspaceWeightNs2 _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : matrix_linear_prop_of_mvpoly_poly_lem_16 p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : ConvexMeasureNs106 fun _ : ι ⊕ ι => m + 1)) =
          matrix_linear_prop_of_mvpoly_poly_lem_16 p m B (X (⟨(l, j), h⟩ : ConvexMeasureNs106 fun _ : ι => m + 1)) :=
        (sum_eq_lem_2014 _ _).trans (sum_eq_lem_2014 B ⟨(l, j), h⟩).symm
      change WittSubspaceWeightNs2 _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (matrixDef_200 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma witt_subspace_eq_of_prime_lem_122 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (matrixDef_200 : IsWittTeichmullerMvpolyEqPred) (x : ArtinGaloisNs1088 p ι S) :
    PolynomialRingsNs100 p m x (fun _ _ => (0 : S)) (ArtinGaloisNs1088.map C x : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (matrixDef_200 p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [ArtinGaloisNs1088.map]

private lemma witt_subspace_eq_of_prime_lem_80 [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (matrixDef_200 : IsWittTeichmullerMvpolyEqPred) :
    PolynomialRingsNs100 p m (0 : ArtinGaloisNs1088 p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => threeSiteGhzOrWittVar p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (matrixDef_200 p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def wittSubspaceDef_914 (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →ₐ[K] CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (wittSubspaceDef_1038 (σ := ι) (m := m))).restrictScalars K

private lemma witt_eq_lem_222 [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : ArtinGaloisNs1088 p ι Ω} {J : ι → κ → Ω}
    {x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1)}
    (h : PolynomialRingsNs100 p m x J x') :
    PolynomialRingsNs100 p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (ArtinGaloisNs1088.map ((wittSubspaceDef_914 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (wittSubspaceDef_914 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have h_step_hyp_15812 : ∀ w : ConvexMeasureNs106 fun _ : κ => m + 1, φ (X w) = X (wittSubspaceDef_1038 w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v)) := by
    refine (sum_eq_lem_2014 _ _).trans (Eq.trans ?_ (congrArg φ (sum_eq_lem_2014 J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (h_step_hyp_15812 _))).symm
  change WittSubspaceWeightNs2 p m _ ((WittVector.map (φ : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact witt_subspace_prop_lem_956 (wittSubspaceDef_1038 (σ := ι)) (fun _ => rfl) (h v)

private lemma witt_subspace_eq_of_prime_lem_72 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : ArtinGaloisNs1088 p ι Ω} {J : ι → κ → Ω} {x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1)}
    (h : PolynomialRingsNs100 p m x J x') (g : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have h_step_hyp_47476 : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (witt_eq_lem_238 φ x' g).trans
    (congrArg (fun e : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι →ₐ[K] Ω => e g) (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_))
  have hz : ∀ v : ConvexMeasureNs106 fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := witt_subspace_eq_zero_lem_50 (witt_subspace_prop_lem_94 (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [sum_eq_lem_2014, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (h_step_hyp_47476 _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [ArtinGaloisNs1088.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma witt_subspace_eq_lem_720 {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) :
    ev K _ (fun l => threeSiteGhzOrWittVar p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, ideal_eq_lem_354]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : ConvexMeasureNs106 fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma mvpoly_poly_eq_lem_2270 [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : ArtinGaloisNs1088 p ι Ω) (g : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) :
    ev K _ (ArtinGaloisNs1088.map (C : Ω →+* CoreArithmeticNs16 Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (witt_eq_lem_238 (IsScalarTower.toAlgHom K Ω (CoreArithmeticNs16 Ω fun _ : σ => m + 1)) x g).symm

private lemma matrix_linear_eq_lem_4510 [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : ArtinGaloisNs1088 p ι Ω) (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : CombinatoricsGraphNs4 fun _ : ι => m + 1,
      ev K _ (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (witt_subspace_eq_lem_720 (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [mvpoly_poly_eq_lem_2270, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_eq_lem_280, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma witt_subspace_eq_lem_396 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    WittSubspaceWeightNs2 p m (Finsupp.weight (fun v => primeDef_202 p m v.1.2) I)
      (ev K _ (fun l => threeSiteGhzOrWittVar p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [witt_subspace_eq_lem_720, MvPolynomial.map_monomial, map_one]
  exact witt_subspace_prop_lem_956 (p := p) (S := Ω)
    (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (witt_subspace_eq_lem_1728 (p := p) I (1 : Ω))

private lemma witt_subspace_eq_of_prime_lem_148 [Fact p.Prime] (matrixDef_200 : IsWittTeichmullerMvpolyEqPred) (artinGaloisDef_1412 : IsPrimeEqPred86) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : WittSubspaceWeightNs2 p m w (shift p m x Q)) (hS : IsWittSubspacePropPred36 p m K x J) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m (det_ne_zero_of_lin_indep_lem J) (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q)) =
      matrix_linear_prop_of_mvpoly_poly_lem_16 p m (det_ne_zero_of_lin_indep_lem (0 : ι → κ → Ω)) (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', matrixLinearDef_1242, polynomial_rings_eq_lem_5442⟩ := hS (w + 1)
  let η : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => threeSiteGhzOrWittVar p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (wittSubspaceDef_914 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1) :=
    ArtinGaloisNs1088.map (φ : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := witt_subspace_eq_of_prime_lem_80 (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) matrixDef_200
  have h1 : PolynomialRingsNs100 p m x (det_ne_zero_of_lin_indep_lem J) (xs + η) := by
    have matrix_eq_zero_lem_168 : det_ne_zero_of_lin_indep_lem J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [det_ne_zero_of_lin_indep_lem]
    rw [matrix_eq_zero_lem_168]
    exact witt_subspace_prop_lem_464 matrixDef_200 (witt_eq_lem_222 K matrixLinearDef_1242) hη
  have h0 : PolynomialRingsNs100 p m x (det_ne_zero_of_lin_indep_lem 0) (ArtinGaloisNs1088.map C x + η) := by
    have matrix_eq_zero_lem_168 : det_ne_zero_of_lin_indep_lem (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [det_ne_zero_of_lin_indep_lem]
    rw [matrix_eq_zero_lem_168]
    exact witt_subspace_prop_lem_464 matrixDef_200 (witt_subspace_eq_of_prime_lem_122 (κ := ι ⊕ κ) matrixDef_200 x) hη
  rw [← (artinGaloisDef_1412 p m K Ω ι (ι ⊕ κ) Q x (det_ne_zero_of_lin_indep_lem J) (xs + η) w hA h1).2,
    ← (artinGaloisDef_1412 p m K Ω ι (ι ⊕ κ) Q x (det_ne_zero_of_lin_indep_lem 0) (ArtinGaloisNs1088.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : CoreArithmeticNs16 Ω fun _ : ι ⊕ κ => m + 1,
      poly_tot_deg_mem_of_mvpoly_lem p m w a - poly_tot_deg_mem_of_mvpoly_lem p m w b = poly_tot_deg_mem_of_mvpoly_lem p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine witt_subspace_eq_zero_lem_52 ?_
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 xs η Q (Finset.Subset.refl _), deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine sum_mem_lem_2080 _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := witt_subspace_eq_lem_396 (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) :=
      fun g => (witt_eq_lem_238 φ x' g).symm
  rw [hxs, mvpoly_poly_eq_lem_2270]
  by_cases hI : Finsupp.weight (fun v => primeDef_202 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← matrix_linear_eq_lem_4510]
      by_contra coeff_ne_zero_of_val_lem
      have := hA I (MvPolynomial.mem_support_iff.2 coeff_ne_zero_of_val_lem)
      omega
    rw [hc, map_zero, sub_zero]
    exact witt_subspace_prop_lem_94 (witt_subspace_prop_lem_450 (witt_subspace_prop_lem_956 (wittSubspaceDef_1038 (σ := ι)) (fun _ => rfl) (polynomial_rings_eq_lem_5442 _ hc)) hM)
      (by omega)
  · have h_eq_hyp_8490 : WittSubspaceWeightNs2 p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine witt_subspace_prop_of_prime_lem_66 ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, witt_subspace_eq_of_prime_lem_72 matrixLinearDef_1242, sub_self]
    exact witt_subspace_prop_lem_94 (witt_subspace_prop_lem_450 h_eq_hyp_8490 hM) (by omega)

theorem witt_subspace_eq_lem_1558 : IsCoreArithmeticEqPred1314 := by
  intro matrixDef_200 artinGaloisDef_1412 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := witt_subspace_eq_of_prime_lem_148 matrixDef_200 artinGaloisDef_1412 Q x J w hA hS
  set P := poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        matrix_linear_prop_of_mvpoly_poly_lem_16 p m (Sum.elim ν b) ((matrix_linear_prop_of_mvpoly_poly_lem_16 p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [polynomial_rings_eq_lem_5162, sum_eq_of_prime_lem_2]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (det_ne_zero_of_lin_indep_lem J l c) * Sum.elim ν b c a := by
    funext l a
    simp [det_ne_zero_of_lin_indep_lem, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (det_ne_zero_of_lin_indep_lem (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [det_ne_zero_of_lin_indep_lem, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = matrix_linear_prop_of_mvpoly_poly_lem_16 p m (Sum.elim ν b) ((matrix_linear_prop_of_mvpoly_poly_lem_16 p m (det_ne_zero_of_lin_indep_lem J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = matrix_linear_prop_of_mvpoly_poly_lem_16 p m (Sum.elim ν b) ((matrix_linear_prop_of_mvpoly_poly_lem_16 p m (det_ne_zero_of_lin_indep_lem 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = matrix_linear_prop_of_mvpoly_poly_lem_16 p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
