import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

namespace ArtinGaloisNs2754

theorem gen {A B : Type} [CommRing A] [CommRing B] {t : Finset A} (ht : Algebra.adjoin ℤ (t : Set A) = ⊤)
    (f : A →+* B) (S : Subring B) (h : ∀ x ∈ t, f x ∈ S) (a : A) : f a ∈ S := by
  have m : a ∈ Algebra.adjoin ℤ (t : Set A) := by rw [ht]; exact Algebra.mem_top
  induction m using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => rw [eq_intCast (algebraMap ℤ A) r, map_intCast]; exact intCast_mem S r
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy

theorem artin_galois_eq_lem_84 {A K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] (x : K) (h : ∀ O : ValuationSubring K, (∀ a, algebraMap A K a ∈ O) → x ∈ O) :
    ∃ a, algebraMap A K a = x := by
  have h1 : x ∈ (integralClosure (Subring.closure (Set.range (algebraMap A K))) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  let φ : A →+* Subring.closure (Set.range (algebraMap A K)) :=
    (algebraMap A K).codRestrict _ fun a => Subring.subset_closure ⟨a, rfl⟩
  have hs : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have le : Subring.closure (Set.range (algebraMap A K)) ≤ (algebraMap A K).range :=
      Subring.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩)
    obtain ⟨a, rfl⟩ := le hy
    exact ⟨a, rfl⟩
  have h2 : IsIntegral (Subring.closure (Set.range (algebraMap A K))) x := h1
  obtain ⟨p, pm, combinatorics_graph_eq_lem_5482⟩ := h2
  obtain ⟨q, rfl, -, injDef_100⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective φ hs p)) pm
  have e : (algebraMap (Subring.closure (Set.range (algebraMap A K))) K).comp φ = algebraMap A K :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e] at combinatorics_graph_eq_lem_5482
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ⟨q, injDef_100, combinatorics_graph_eq_lem_5482⟩

theorem lift {A K : Type} [CommRing A] [Field K] [Algebra A K] {n : ℕ} (inj : Function.Injective (algebraMap A K))
    (γ : GL (Fin n) K) (h : ∀ i j, ∃ a, algebraMap A K a = γ.val i j)
    (h' : ∀ i j, ∃ a, algebraMap A K a = (γ⁻¹).val i j) : ∃ g : GL (Fin n) A, g.val.map (algebraMap A K) = γ.val := by
  choose M hM using h
  choose M' hM' using h'
  have e1 : (Matrix.of M).map (algebraMap A K) = γ.val := Matrix.ext hM
  have e2 : (Matrix.of M').map (algebraMap A K) = (γ⁻¹).val := Matrix.ext hM'
  have polynomial_rings_eq_lem : ∀ N N' : Matrix (Fin n) (Fin n) A, N.map (algebraMap A K) = N'.map (algebraMap A K) → N = N' :=
    fun N N' e => Matrix.ext fun i j => inj (congrFun (congrFun e i) j)
  refine ⟨⟨Matrix.of M, Matrix.of M', polynomial_rings_eq_lem _ _ ?_, polynomial_rings_eq_lem _ _ ?_⟩, e1⟩
  · rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.mul_inv γ
  · rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.inv_mul γ

theorem ideal_exists_of_prime_lem (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) (combinatorics_graph_eq_lem_5482 : IsMvpolyPolyExistsPred140) (polynomialRingsDef_692 : ArtinGaloisStruct560) (sh : MatrixLinearNs1664) (absDef_436 : IsMvpolyPolyExistsPred132) (n d : ℕ) (hd : 3 ≤ d)
    (A K Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [scheme_eq_lem_284 : Algebra.FiniteType ℤ A] [Field K]
    [CharZero K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] :
    ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
      IsSmoothForm F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀ := by
  classical
  obtain ⟨t, ht⟩ := scheme_eq_lem_284.out
  have inj := IsFractionRing.injective A K
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have fg : (⊤ : IntermediateField ℚ K).FG := by
    refine ⟨t.image (algebraMap A K), top_le_iff.1 fun x _ => ?_⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A x
    have m : ∀ c, algebraMap A K c ∈ IntermediateField.adjoin ℚ ((t.image (algebraMap A K) : Finset K) : Set K) :=
      gen ht (algebraMap A K)
        (IntermediateField.adjoin ℚ ((t.image (algebraMap A K) : Finset K) : Set K)).toSubfield.toSubring
        fun y hy => IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
    exact div_mem (m a) (m b)
  have good : ∀ F : MvPolynomial (Fin n) A, IsSmoothForm F → ∀ O : ValuationSubring K,
      (∀ a, algebraMap A K a ∈ O) → ArtinGaloisNs3078 O (map (algebraMap A K) F) := by
    intro F hF O h
    let ψ : A →+* O := (algebraMap A K).codRestrict O h
    have e : O.subtype.comp ψ = algebraMap A K := RingHom.ext fun _ => rfl
    exact ⟨map ψ F, by rw [map_map, e], ((artin_galois_le_lem_2234 n A F).2.2.2.2.2.1 _ ψ).2.2.2.2 hF⟩
  obtain ⟨ι, hι⟩ : ∃ ι : A →+* Ω, (algebraMap K Ω).comp (algebraMap A K) = ι := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := combinatorics_graph_eq_lem_5482 n d hd Ω (t.image ι)
  have cls : ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d → IsSmoothForm F →
      ∃ g : GL (Fin n) Ω, subst g.val (map ι F) ∈ s := by
    intro F h1 h2
    let φ : A →+* Subring.closure ((t.image ι : Finset Ω) : Set Ω) := ι.codRestrict _
      (gen ht ι _ fun y hy => Subring.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
    have e : (Subring.subtype _).comp φ = ι := RingHom.ext fun _ => rfl
    obtain ⟨g, hg⟩ := hs (map φ F) (h1.map φ) (((artin_galois_le_lem_2234 n A F).2.2.2.2.2.1 _ φ).2.2.2.2 h2)
    rw [map_map, e] at hg
    exact ⟨g, hg⟩
  have key : ∀ G : MvPolynomial (Fin n) Ω, ∃ u : Set (MvPolynomial (Fin n) A), u.Finite ∧
      ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d → IsSmoothForm F → ∀ g : GL (Fin n) Ω,
        subst g.val (map ι F) = G → ∃ F₀ ∈ u, ∃ g : GL (Fin n) A, F = subst g.val F₀ := by
    intro G
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := absDef_436 n d K Ω (algebraMap A K '' (t : Set A)) (map (algebraMap A K) ''
      {F : MvPolynomial (Fin n) A | F.IsHomogeneous d ∧ IsSmoothForm F ∧
        ∃ g : GL (Fin n) Ω, subst g.val (map ι F) = G}) hd (polynomialRingsDef_692 K fg) (t.finite_toSet.image _)
      (by
        rintro _ ⟨F, ⟨h1, h2, -⟩, rfl⟩
        exact ⟨h1.map _, fun O h => good F h2 O (gen ht _ O.toSubring fun y hy => h ⟨y, hy, rfl⟩)⟩)
      (by
        rintro _ ⟨F, ⟨-, -, g, hg⟩, rfl⟩ _ ⟨F', ⟨-, -, g', hg'⟩, rfl⟩
        refine ⟨g * g'⁻¹, ?_⟩
        rw [map_map, map_map, hι, Units.val_mul, ← (artin_galois_le_lem_2234 n Ω (map ι F)).2.1, hg, ← hg', (artin_galois_le_lem_2234 n Ω (map ι F')).2.1,
          Units.mul_inv, (artin_galois_le_lem_2234 n Ω (map ι F')).1])
    refine ⟨_, core_arithmetic_eq_lem_20322.preimage (map_injective (algebraMap A K) inj).injOn, fun F h1 h2 g hg => ?_⟩
    obtain ⟨F₀, m, γ, e⟩ := wittMvpolyPolyDef_84 _ ⟨F, ⟨h1, h2, g, hg⟩, rfl⟩
    obtain ⟨F₁, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩, rfl⟩ := u1 m
    have hγ : ∀ i j (O : ValuationSubring K), (∀ a, algebraMap A K a ∈ O) → γ.val i j ∈ O ∧ (γ⁻¹).val i j ∈ O :=
      fun i j O h => sh n d K O _ γ hd (linear_recurrence_eq_lem_486.map _) (good F₁ linear_recurrence_eq_lem_500 O h) (by rw [← e]; exact good F h2 O h) i j
    obtain ⟨g₀, e1⟩ := lift inj γ (fun i j => artin_galois_eq_lem_84 _ fun O h => (hγ i j O h).1)
      fun i j => artin_galois_eq_lem_84 _ fun O h => (hγ i j O h).2
    refine ⟨F₁, m, g₀, map_injective (algebraMap A K) inj ?_⟩
    rw [((artin_galois_le_lem_2234 n A F₁).2.2.2.2.2.1 K (algebraMap A K)).1, e1]
    exact e
  choose u u1 core_arithmetic_eq_lem_20322 using key
  refine ⟨(s.finite_toSet.biUnion fun G _ => u1 G).toFinset, fun F h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := cls F h1 h2
  obtain ⟨F₀, m, r⟩ := core_arithmetic_eq_lem_20322 _ F h1 h2 g rfl
  exact ⟨F₀, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion (Finset.mem_coe.2 hg) m), r⟩

end ArtinGaloisNs2754

theorem artin_galois_eq_lem_3976 : IsMvpolyPolyEqPred100 → IsMvpolyPolyExistsPred140 → ArtinGaloisStruct560 → MatrixLinearNs1664 → IsMvpolyPolyExistsPred132 → Quantitative.ArtinGaloisNs2364 :=
  fun artin_galois_le_lem_2234 combinatorics_graph_eq_lem_5482 polynomialRingsDef_692 sh absDef_436 n d hd A _ _ _ _ _ =>
    ArtinGaloisNs2754.ideal_exists_of_prime_lem artin_galois_le_lem_2234 combinatorics_graph_eq_lem_5482 polynomialRingsDef_692 sh absDef_436 n d hd A (FractionRing A) (AlgebraicClosure (FractionRing A))

end SmoothHypersurfaces
