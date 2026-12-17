module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.WittVector.WittMvpolyPolyEqZero2
public import Proofs.WittVector.WittMvpolyPolyNeZero
public import Proofs.MvPolynomial.MvpolyPolyRingHomLe

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem aux_lem_2134 {c c' : Bool} {t : AuxNs1303 𝒞 d₀ d'}
    (h : aux_sym_8554 c t) (hc : c' ≠ c) : ¬ aux_sym_8554 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;>
    (simp_all only [ne_eq, aux_sym_8554]; try exact fun h' => hc h'.symm)

private def auxDef_8925 (t : AuxNs1303 𝒞 d₀ d') : aux_sym_384 (aux_sym_7386 𝒞 d₀ d') :=
  ⟨(t, 0), by simp [aux_sym_7386]⟩

private def polySumDef_33 (K : Type) [CommRing K] (c : Bool) :
    Polynomial (AuxStruct4 K (aux_sym_7386 𝒞 d₀ d')) :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (auxDef_8925 (auxDef_8348 c k)) *
    X (auxDef_8925 (den c)) ^ (d' - 1 - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

private def polySumDef_35 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (AuxStruct4 K (aux_sym_7386 𝒞 d₀ d'))) : Polynomial (AuxStruct4 K (aux_sym_7386 𝒞 d₀ d')) :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (H.coeff k * X (auxDef_8925 (den c)) ^ (D - k)) * Polynomial.X ^ k

private theorem eq_of_poly_ring_hom_lem_58 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    aux_sym_9797 (c.map f) d (h.map f) = f (aux_sym_9797 c d h) := by
  unfold aux_sym_9797
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [polyMatrixDef_5, polyCoeffDef_13, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private theorem det_eq_of_poly_lem {R : Type*} [CommRing R] {c : Polynomial R}
    (hc : c.Monic)
    {d : ℕ} (hd : c.natDegree = d) (h : Polynomial R) :
    aux_sym_9797 c d h = (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis
      (AdjoinRoot.mk c h)).det := by
  subst hd
  have hM : polyMatrixDef_5 c c.natDegree h =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis (AdjoinRoot.mk c h) := by
    refine Matrix.ext fun i j => ?_
    erw [Algebra.leftMulMatrix_eq_repr_mul]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm]
    rfl
  rw [aux_sym_9797, hM]
  rfl

private theorem poly_det_eq_of_matrix_lem_3 {L : Type*} [Field L] [IsAlgClosed L] {n : Type*}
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

private theorem poly_eval_eq_lem_7 {K : Type*} [Field K] {d : ℕ} (r : Fin d → K)
    (h : Polynomial K) :
    aux_sym_9797 (∏ σ, (Polynomial.X - Polynomial.C (r σ))) d h = ∏ σ, h.eval (r σ) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have h_step_16576 : (∏ σ, (Polynomial.X - Polynomial.C (r σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (r σ)
  rw [← eq_of_poly_ring_hom_lem_58 _ h_step_16576, map_prod]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set c' := ∏ σ, (Polynomial.X - Polynomial.C (algebraMap K (AlgebraicClosure K) (r σ)))
  have hc' : c'.Monic := Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hd : c'.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  rw [det_eq_of_poly_lem hc' hd, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply,
    poly_det_eq_of_matrix_lem_3 (by simp [hd]) _ (fun σ => algebraMap K (AlgebraicClosure K) (r σ))]
  · simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  · rw [← AdjoinRoot.powerBasis'_gen hc', charpoly_leftMulMatrix,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hc'.ne_zero, hc'.leadingCoeff, inv_one,
      map_one, mul_one]

private theorem witt_poly_eq_zero_lem_2 (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth) (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P)
    (c : Bool) : ∃ H : Polynomial (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d')),
      H.natDegree ≤ p * auxDef_13207 d₀ d' g e a ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, aux_sym_107 c v.1.1) ∧
      ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
        (ρ : WittVector p S),
        (∀ i, wittRingHomEvalDef x
          (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
        IsUnit ((x (den c)).coeff 0) →
        ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval ρ = 0 →
        (x (den c)).coeff 0 ^ (p * auxDef_13207 d₀ d' g e a) * auxDef_7641 g a b a₀ c P x ρ =
          (H.map (ev (aux_sym_1256.aux_sym_7932 p) _ x).toRingHom).eval (ρ.coeff 0) := by
  obtain ⟨H, aux_sym_8921, aux_sym_6589, hH⟩ := poly_prime_ne_zero_lem_2 c (p * auxDef_13207 d₀ d' g e a)
    (auxDef_4955 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (aux_sym_1256.aux_sym_7932 p) p g a b a₀ c P)
    (fun u => le_of_prime_lem_66 𝒞 d₀ d' g e b a p a₀ c P hP u) eq_of_prime_lem_88
  refine ⟨H, aux_sym_8921, aux_sym_6589, fun S _ _ x ρ aux_sym_8683 hu hρ => ?_⟩
  rw [hH x (ρ.coeff 0) hu.ne_zero, coeff_of_witt_prime_lem hP x ρ aux_sym_8683 hu hρ]

private theorem coeff_sum_lt_lem_2 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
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

private theorem poly_lem_40 (K : Type) [CommRing K] (c : Bool) :
    (polySumDef_33 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c).Monic := by
  unfold polySumDef_33
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem eq_of_prime_lem_115 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) {c : Bool} {t : AuxNs1303 𝒞 d₀ d'}
    (h : aux_sym_8554 c t) : wittDef_32 x t = x t * Ring.inverse (x (den c)) := by
  unfold wittDef_32
  cases c
  · rw [ite_eq_right (aux_lem_2134 h (by decide)), ite_eq_left h]
  · rw [ite_eq_left h]

private theorem poly_coeff_of_witt_lem_3 {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (aux_sym_1256.aux_sym_7932 p) S] (c : Bool) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S) (hu : IsUnit ((x (den c)).coeff 0))
    (hs : (polySumDef_4 c).map (wittRingHomEvalDef x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ))) :
    (polySumDef_33 (aux_sym_1256.aux_sym_7932 p) c).map
        (ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d') x).toRingHom =
      ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  have aux_sym_1930 : (x (den c)).coeff 0 ≠ 0 := hu.ne_zero
  have hw : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ aux_sym_1930
  have hinv : (Ring.inverse (x (den c))).coeff 0 = ((x (den c)).coeff 0)⁻¹ := by
    have h1 : (Ring.inverse (x (den c))).coeff 0 * (x (den c)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.inverse_mul_cancel _ hw, WittVector.one_coeff_zero]
    exact eq_inv_of_mul_eq_one_left h1
  have hφ : ∀ t,
      (ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d') x).toRingHom (X (auxDef_8925 t)) =
        (x t).coeff 0 := by
    intro t
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  set q := ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).map
    (WittVector.constantCoeff (p := p) (R := S)) with hq
  have h_step_55263 : q = ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0)) := by
    rw [hq, hs, Polynomial.map_prod]
    simp [Polynomial.map_sub, WittVector.constantCoeff_apply]
  have h_step_32603 : q.natDegree = d' := by
    rw [h_step_55263, Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    simp
  have aux_sym_3318 : ∀ s : Finset (Fin d'),
      (∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0))).scaleRoots
          ((x (den c)).coeff 0) =
        ∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.one_scaleRoots]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, ih, Polynomial.X_sub_C_scaleRoots]
  rw [← aux_sym_3318 Finset.univ, ← h_step_55263]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, h_step_32603, hq, Polynomial.coeff_map,
    Polynomial.coeff_map]
  unfold polySumDef_33 polySumDef_4
  rw [coeff_sum_lt_lem_2, coeff_sum_lt_lem_2]
  by_cases h : i < d'
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_pow, hφ]
    rw [wittRingHomEvalDef, MvPolynomial.eval₂Hom_X',
      eq_of_prime_lem_115 x (c := c) (t := auxDef_8348 c ⟨i, h⟩) rfl,
      WittVector.constantCoeff_apply, WittVector.mul_coeff_zero, hinv]
    have he : d' - i = (d' - 1 - i) + 1 := by omega
    rw [he, pow_succ]
    field_simp
  · rw [dite_eq_right h, dite_eq_right h]
    split_ifs with h2
    · subst h2
      simp
    · simp

private theorem eval_of_poly_ring_hom_lem {K S : Type} [CommRing K] [CommRing S]
    (φ : AuxStruct4 K (aux_sym_7386 𝒞 d₀ d') →+* S)
    (c : Bool) {D : ℕ} {H : Polynomial (AuxStruct4 K (aux_sym_7386 𝒞 d₀ d'))} (hD : H.natDegree ≤ D)
    (r : S) :
    ((polySumDef_35 c D H).map φ).eval (r * φ (X (auxDef_8925 (den c)))) =
      φ (X (auxDef_8925 (den c))) ^ D * (H.map φ).eval r := by
  unfold polySumDef_35
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (n := D + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
    map_pow, Polynomial.coeff_map]
  have hp : φ (X (auxDef_8925 (den c))) ^ D =
      φ (X (auxDef_8925 (den c))) ^ (D - k) * φ (X (auxDef_8925 (den c))) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hp, mul_pow]
  ring

private theorem mem_of_poly_coeff_lem_14 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (AuxStruct4 K (aux_sym_7386 𝒞 d₀ d')))
    (hH : ∀ k, ∀ v ∈ (H.coeff k).vars, aux_sym_107 c v.1.1) :
    ∀ v ∈ (aux_sym_9797 (polySumDef_33 K c) d' (polySumDef_35 c D H)).vars, aux_sym_107 c v.1.1 := by
  set A := MvPolynomial.supported K {v : aux_sym_384 (aux_sym_7386 𝒞 d₀ d') | aux_sym_107 c v.1.1} with hA
  set ι : A →+* AuxStruct4 K (aux_sym_7386 𝒞 d₀ d') := A.val.toRingHom with hι
  have hX : ∀ t : AuxNs1303 𝒞 d₀ d', aux_sym_107 c t → (X (auxDef_8925 t) : AuxStruct4 K _) ∈ A :=
    fun t ht => by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (X (auxDef_8925 t) : AuxStruct4 K (aux_sym_7386 𝒞 d₀ d')) 0]
        exact A.zero_mem
      · exact MvPolynomial.X_mem_supported.2 ht
  have hC : ∀ a ∈ A, Polynomial.C a ∈ Polynomial.lifts ι :=
    fun a ha => Polynomial.C_mem_lifts ι ⟨a, ha⟩
  have hm : polySumDef_33 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ Polynomial.lifts ι := by
    unfold polySumDef_33
    refine Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts ι _)
      (Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _ (A.mul_mem
        (hX (auxDef_8348 c k) rfl) (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _))
  have hh : polySumDef_35 c D H ∈ Polynomial.lifts ι := by
    unfold polySumDef_35
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      (hC _ (A.mul_mem ?_ (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _)
    exact MvPolynomial.mem_supported.2 fun v aux_sym_6589 => hH k v aux_sym_6589
  obtain ⟨q', hq', -, h_step_16576⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hm (poly_lem_40 K c)
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts _).1 hh
  have key : aux_sym_9797 (polySumDef_33 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c) d'
      (polySumDef_35 c D H) ∈ A := by
    rw [← hq', ← hh', eq_of_poly_ring_hom_lem_58 ι h_step_16576]
    exact (aux_sym_9797 q' d' h').2
  intro v aux_sym_6589
  exact MvPolynomial.mem_supported.1 key aux_sym_6589

private theorem aux_lem_29672 (𝒞 : Cone) (d₀ d' g e b a k : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth) (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P)
    (c : Bool) : ∃ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'),
      wittPolyPrimeDef_12 (d₀ := d₀) (d' := d') p g a b
        (2 * auxDef_13207 d₀ d' g e a * d' + k) a₀ c P R ∧
        ∀ v ∈ R.vars, aux_sym_107 c v.1.1 := by
  set a₁ := auxDef_13207 d₀ d' g e a with ha₁
  obtain ⟨H, aux_sym_8921, h_step_49496, hH⟩ := witt_poly_eq_zero_lem_2 𝒞 d₀ d' g e b a a₀ p P hP c
  rw [← ha₁] at aux_sym_8921 hH
  refine ⟨aux_sym_9797 (polySumDef_33 (aux_sym_1256.aux_sym_7932 p) c) d' (polySumDef_35 c (p * a₁) H) *
    X (auxDef_8925 (den c)) ^ (p * k), ?_, ?_⟩
  · intro S _ _ x ρ aux_sym_8683 hu hs
    set φ := (ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d') x).toRingHom with hφ
    have hn : φ (X (auxDef_8925 (den c))) = (x (den c)).coeff 0 := by
      rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
      rfl
    have aux_sym_5102 : ∀ σ,
        ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval (ρ σ) = 0 := by
      intro σ
      rw [hs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
    have h1 : (ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d') x)
        (aux_sym_9797 (polySumDef_33 (aux_sym_1256.aux_sym_7932 p) c) d' (polySumDef_35 c (p * a₁) H) *
          X (auxDef_8925 (den c)) ^ (p * k)) =
        φ (aux_sym_9797 (polySumDef_33 (aux_sym_1256.aux_sym_7932 p) c) d' (polySumDef_35 c (p * a₁) H)) *
          φ (X (auxDef_8925 (den c))) ^ (p * k) := by
      rw [← map_pow, ← map_mul]
      rfl
    rw [h1, hn, ← eq_of_poly_ring_hom_lem_58 φ (poly_lem_40 _ c), poly_coeff_of_witt_lem_3 c x ρ hu hs,
      poly_eval_eq_lem_7]
    have h2 : ∀ σ,
        ((polySumDef_35 c (p * a₁) H).map φ).eval ((ρ σ).coeff 0 * (x (den c)).coeff 0) =
        (x (den c)).coeff 0 ^ (p * a₁) * ((x (den c)).coeff 0 ^ (p * a₁) *
          auxDef_7641 g a b a₀ c P x (ρ σ)) := by
      intro σ
      rw [← hn, eval_of_poly_ring_hom_lem φ c aux_sym_8921, hn, hH S x (ρ σ) aux_sym_8683 hu (aux_sym_5102 σ)]
    simp_rw [h2]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · classical
    intro v aux_sym_6589
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ aux_sym_6589) with h | h
    · exact mem_of_poly_coeff_lem_14 c _ H h_step_49496 v h
    · have h' := MvPolynomial.vars_pow _ _ h
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at h'
      subst h'
      rfl

private theorem computable_lem_197 :
    Primrec₂ fun N a : ℕ => 2 * auxDef_13207 N N N N a * N := by
  have aux_sym_1264 : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x + h x :=
    fun hf hh => Primrec.nat_add.comp hf hh
  have hmul : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x * h x :=
    fun hf hh => Primrec.nat_mul.comp hf hh
  change Primrec fun x : ℕ × ℕ => 2 * auxDef_13207 x.1 x.1 x.1 x.1 x.2 * x.1
  unfold auxDef_13207
  repeat (first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _ |
    refine aux_sym_1264 ?_ ?_ | refine hmul ?_ ?_)

theorem aux_lem_16639 : computableDef_134 := by
  refine ⟨fun N a => 2 * auxDef_13207 N N N N a * N, fun _ _ => 0,
    computable_lem_197.to_comp, (Primrec₂.const 0).to_comp, ?_⟩
  intro 𝒞 N d₀ d' g e b a a₀ h₀ h' hg he _ p _ _ _ P hP c
  have hle : 2 * auxDef_13207 d₀ d' g e a * d' ≤ 2 * auxDef_13207 N N N N a * N :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (aux_le_lem_4770 h₀ h' hg he le_rfl)) h'
  obtain ⟨R, hR, aux_sym_6589⟩ := aux_lem_29672 𝒞 d₀ d' g e b a
    (2 * auxDef_13207 N N N N a * N - 2 * auxDef_13207 d₀ d' g e a * d') a₀ p P hP c
  rw [Nat.add_sub_cancel' hle] at hR
  exact exists_of_prime_lem_12 hR aux_sym_6589

end aux_sym_5167.aux_sym_6953
