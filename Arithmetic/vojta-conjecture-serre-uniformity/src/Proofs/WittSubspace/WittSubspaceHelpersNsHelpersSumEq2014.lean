module
public import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66.WittSubspaceHelpersNs
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma sum_eq_lem_2014 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_2642 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (C s : CoreArithmeticNs16 S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma sum_eq_of_prime_lem_2 {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : CoreArithmeticNs16 S fun _ : ι => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m B (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J P) = matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (matrix_linear_prop_of_mvpoly_poly_lem_16 p m B).comp (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J) = matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, sum_eq_lem_2014, sum_eq_lem_2014, map_sum]
    simp only [map_mul, witt_subspace_eq_lem_2642, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [sum_eq_lem_2014]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma polynomial_rings_eq_lem_446 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : CoreArithmeticNs16 S fun _ : ι => m + 1) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J P).map f = matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J).toRingHom =
      (matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, witt_subspace_eq_lem_2642,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sum_eq_lem_2014,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma witt_eq_lem_238 {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    f (ev K dep z Q) = ev K dep (ArtinGaloisNs1088.map (f : S →+* S') z) Q := by
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma witt_subspace_eq_of_coeff_lem_6 {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : ArtinGaloisNs1088 p ι S) (Q : MatrixLinearNs166 K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (ArtinGaloisNs1088.map (f : S →+* S') x) Q := by
  have h := witt_eq_lem_238 (MvPolynomial.mapAlgHom (σ := ConvexMeasureNs106 fun _ : ι => m + 1) f)
    (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x + threeSiteGhzOrWittVar p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : ArtinGaloisNs1088.map ((MvPolynomial.mapAlgHom (σ := ConvexMeasureNs106 fun _ : ι => m + 1) f :
      CoreArithmeticNs16 S (fun _ : ι => m + 1) →ₐ[K] CoreArithmeticNs16 S' fun _ : ι => m + 1) :
      CoreArithmeticNs16 S (fun _ : ι => m + 1) →+* CoreArithmeticNs16 S' fun _ : ι => m + 1)
      (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x + threeSiteGhzOrWittVar p _ S) =
      ArtinGaloisNs1088.map (C : S' →+* CoreArithmeticNs16 S' fun _ : ι => m + 1) (ArtinGaloisNs1088.map (f : S →+* S') x) + threeSiteGhzOrWittVar p _ S' := by
    funext l
    simp only [ArtinGaloisNs1088.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_3470 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : CoreArithmeticNs16 S fun _ : ι => m + 1) : (poly_tot_deg_mem_of_mvpoly_lem p m w P).map f = poly_tot_deg_mem_of_mvpoly_lem p m w (P.map f) := by
  classical
  ext a
  simp only [poly_tot_deg_mem_of_mvpoly_lem, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma core_arithmetic_eq_of_matrix_lem_280 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : CoreArithmeticNs16 S fun _ : ι => m + 1} (h : WittSubspaceWeightNs2 p m w P) : WittSubspaceWeightNs2 p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma core_arithmetic_eq_lem_17674 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : ArtinGaloisNs1088 p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : MatrixLinearNs166 K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.combinatorics_graph_eq_of_supp_zmod_lem_2
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [ArtinGaloisNs1088.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma coeff_eq_lem_622 {ι S : Type} [CommRing S] (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_452 {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    ev K _ (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (coeff_eq_lem_622 (p := p) v)

lemma matrix_linear_eq_lem_4510 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S)
    (Q : MatrixLinearNs166 K (m + 1) ι) (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x) (threeSiteGhzOrWittVar p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, witt_subspace_eq_lem_452, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [coeff_eq_lem_280, h, map_zero]

lemma supp_exists_lem_24 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : ArtinGaloisNs1088 p ι S) (Q : MatrixLinearNs166 K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, absDef_436 p a l ≤ absDef_436 p b l := by
  intro a ha
  rw [mem_support_iff, matrix_linear_eq_lem_4510] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := supp_exists_lem_6 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma coeff_eq_lem_506 {ι K : Type} [Field K] (Q : MatrixLinearNs166 K (m + 1) ι)
    (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : ArtinGaloisNs1088 p ι K) Q = Q := by
    have h0 : ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => m + 1) (0 : ArtinGaloisNs1088 p ι K) + threeSiteGhzOrWittVar p _ K =
        threeSiteGhzOrWittVar p _ K := by
      funext l
      simp [ArtinGaloisNs1088.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev]
    congr 2
    funext v
    exact coeff_eq_lem_622 v
  have h2 := matrix_linear_eq_lem_4510 (p := p) (m := m) (0 : ArtinGaloisNs1088 p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma core_arithmetic_le_lem_5336 {ι : Type} [DecidableEq ι] (a : CombinatoricsGraphNs4 fun _ : ι => m + 1)
    (v : ConvexMeasureNs106 fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ absDef_436 p a v.1.1 := by
  classical
  rw [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  by_cases core_arithmetic_eq_lem_15176 : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) core_arithmetic_eq_lem_15176)
    simp
  · rw [Finsupp.notMem_support_iff.mp core_arithmetic_eq_lem_15176, zero_mul]
    exact Nat.zero_le _

lemma witt_subspace_exists_lem_122 {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : ArtinGaloisNs1088 p ι Ω)
    (Q : MatrixLinearNs166 K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, WittSubspaceWeightNs2 p m w (shift p m x Q) ∧ poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q) ≠ 0 := by
  classical
  have coeff_ne_zero_of_val_lem : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (absDef_436 p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := supp_exists_lem_6 ha'
      have hle : absDef_436 p I ≤ absDef_436 p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have IsSumExistsPred28 := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, absDef_436 p a' l = 0 := by
        intro l
        have h1 := IsSumExistsPred28 l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra core_arithmetic_eq_lem_15176
      have h1 := core_arithmetic_le_lem_5336 (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at core_arithmetic_eq_lem_15176
      omega
    have h_step_hyp_8570 : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeff_eq_lem_506 (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, coeff_eq_of_mvpoly_poly_lem_16]
    rw [matrix_linear_eq_lem_4510, h_step_hyp_8570] at h1
    simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp coeff_ne_zero_of_val_lem)
  obtain ⟨a₀, ha₀, artin_galois_exists_of_submodule_matrix_lem⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => primeDef_202 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => primeDef_202 p m v.1.2) a₀,
    fun a ha => artin_galois_exists_of_submodule_matrix_lem a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : CoreArithmeticNs16 Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [coeff_eq_of_mvpoly_poly_lem_16] at h1
  rw [poly_tot_deg_mem_of_mvpoly_lem, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma sum_eq_lem_90 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep)
    (U : Finset ι) :
    ∑ k ∈ U, absDef_436 p a k =
      Finsupp.weight (fun v : ConvexMeasureNs106 dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_186 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma supp_le_of_mvpoly_poly_lem {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma witt_subspace_le_of_prime_lem_24 {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := supp_le_of_mvpoly_poly_lem ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma supp_sum_le_of_mvpoly_poly_lem_2 {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact supp_le_of_mvpoly_poly_lem ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma supp_sum_exists_lem {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : CoreArithmeticNs16 S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, absDef_436 p a k ≤ ∑ l ∈ V, absDef_436 p b l := by
  classical
  set h_step_hyp_59156 : ConvexMeasureNs106 (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set h_step_hyp_8540 : ConvexMeasureNs106 (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1), ∀ a ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v)).support,
      Finsupp.weight h_step_hyp_59156 a ≤ h_step_hyp_8540 v := by
    intro v a ha
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have h_step_hyp_21172 := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst h_step_hyp_21172
    rw [zero_add]
    erw [witt_subspace_eq_lem_186]
    simp only [h_step_hyp_59156, h_step_hyp_8540]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have h_step_hyp_18768 : ∀ (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) (c : S), ∀ a ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (monomial b c)).support,
      Finsupp.weight h_step_hyp_59156 a ≤ Finsupp.weight h_step_hyp_8540 b := by
    intro b c a ha
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (CoreArithmeticNs16 S fun _ : κ => m + 1) c).support, Finsupp.weight h_step_hyp_59156 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := supp_sum_le_of_mvpoly_poly_lem_2 h_step_hyp_59156 b.support (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v)) ^ b v) (fun v => b v * h_step_hyp_8540 v)
      (fun v _ => witt_subspace_le_of_prime_lem_24 h_step_hyp_59156 (hX v) (b v))
    have := supp_le_of_mvpoly_poly_lem h_step_hyp_59156 h1 (by simpa [Finsupp.prod, matrix_linear_prop_of_mvpoly_poly_lem_16] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sum_eq_lem_90, sum_eq_lem_90]
  exact h_step_hyp_18768 b _ a hab

lemma sum_eq_lem_1924 {ι : Type} [Fintype ι] [DecidableEq ι] (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    deg_ne_lem p (1 : ι → ℝ) I = ((∑ i, absDef_436 p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, absDef_436 p I i) = ∑ i ∈ Finset.univ, absDef_436 p I i from rfl, sum_eq_lem_90]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma poly_weighted_homog_prop_of_mvpoly_lem {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma supp_mem_lem_70 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : CoreArithmeticNs16 S fun _ : ι => m + 1) :
    ∀ a ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (poly_tot_deg_mem_of_mvpoly_lem p m w P)).support,
      Finsupp.weight (fun v => primeDef_202 p m v.1.2) a = w := by
  intro a ha
  have hom := poly_weighted_homog_prop_of_mvpoly_lem
    (w := fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => primeDef_202 p m v.1.2)
    (w' := fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => primeDef_202 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => primeDef_202 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => primeDef_202 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def primeDef_206 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    ConvexMeasureNs106 (fun _ : μ => m + 1) → ConvexMeasureNs106 (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma inj_prop_lem_218 (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (primeDef_206 m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [primeDef_206, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma witt_subspace_eq_lem_86 {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : CoreArithmeticNs16 S fun _ : μ => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun i j => a (e.symm i) (e.symm j)) (rename (primeDef_206 m e) P) =
      rename (primeDef_206 m e) (matrix_linear_prop_of_mvpoly_poly_lem_16 p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [primeDef_206]
  · exact (rename_X (R := S) (primeDef_206 m e) (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma matrix_linear_eq_lem_8226 {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : CombinatoricsGraphNs4 fun _ : μ => m + 1) (i : μ) :
    absDef_436 p (Finsupp.mapDomain (primeDef_206 m e) I) (e i) = absDef_436 p I i := by
  unfold absDef_436
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [primeDef_206]

lemma coeff_prod_eq_of_supp_lem (hT : CoreArithmeticNs3920) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : CoreArithmeticNs16 S fun _ : μ => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => absDef_436 p I' (e.symm i)) ≤
      toLex (fun i => absDef_436 p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 p m a P).coeff I = (∏ i, a i i ^ absDef_436 p I i) * P.coeff I := by
  classical
  have h_step_hyp_57022 : ∀ J : CombinatoricsGraphNs4 fun _ : μ => m + 1,
      absDef_436 p (Finsupp.mapDomain (primeDef_206 m e) J) = fun i => absDef_436 p J (e.symm i) := by
    intro J
    funext i
    simpa using matrix_linear_eq_lem_8226 (p := p) e J (e.symm i)
  have key := hT p m n S (rename (primeDef_206 m e) P) (Finsupp.mapDomain (primeDef_206 m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [witt_subspace_eq_lem_86, coeff_rename_mapDomain _ (inj_prop_lem_218 m e),
      coeff_rename_mapDomain _ (inj_prop_lem_218 m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [matrix_linear_eq_lem_8226]
  · intro I' hI'
    rw [support_rename_of_injective (inj_prop_lem_218 m e), Finset.mem_image] at hI'
    obtain ⟨J, matrix_eq_zero_lem_168, rfl⟩ := hI'
    rw [h_step_hyp_57022, h_step_hyp_57022]
    exact hI J matrix_eq_zero_lem_168
  · intro i j hij
    apply ha
    simpa using hij

lemma coeff_prod_eq_of_supp_lem_2 (hT : CoreArithmeticNs3920) {r' r : ℕ} {S : Type} [CommRing S]
    (P : CoreArithmeticNs16 S fun _ : Fin r' ⊕ Fin r => m + 1) (I : CombinatoricsGraphNs4 fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => absDef_436 p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => absDef_436 p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 p m a P).coeff I = (∏ i, a i i ^ absDef_436 p I i) * P.coeff I :=
  coeff_prod_eq_of_supp_lem hT finSumFinEquiv P I a hI ha


end Helpers

end Arithmetic2.V.WittSubspaceNs66.WittSubspaceHelpersNs
