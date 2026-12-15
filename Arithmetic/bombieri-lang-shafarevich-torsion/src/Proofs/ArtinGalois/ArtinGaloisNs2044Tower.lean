import Proofs.ArtinGalois.ArtinGaloisNs2044ArtinGaloisNs2326
import Proofs.CoreArithmetic.CombinatoricsGraphNs244PolynomialRingsNe

namespace LinearRecurrenceNs142.ArtinGaloisNs2044

open Polynomial Module IntermediateField

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {P : Subfield Ω} {P' : Subfield Ω'}
  {O : ValuationSubring P} {O' : ValuationSubring P'}

theorem AbelianHeightsNs16.tower (S : AbelianHeightsNs16 O O') {ι κ : Type} {b : ι → S.A} (hb : LinearIndependent S.k b)
    {c : κ → Ω} (hc : LinearIndependent S.K c) :
    LinearIndependent P fun x : ι × κ => S.a (b x.1) * c x.2 :=
  linearIndependent_smul (b := fun i => (⟨S.a (b i), S.artin_galois_mem_lem_1294 _⟩ : S.K))
    (LinearIndependent.of_comp S.K.val.toLinearMap (S.lin_indep_submodule_disjoint_exists_lem _ _ hb)) hc

theorem artin_galois_exists_of_lin_indep_lem_4 (S : AbelianHeightsNs16 O O') {T κ : Type} [CommRing T] [Algebra S.A T] [Countable κ]
    (c : Basis κ S.A T) {τ : T →+* Ω} {τ' : T →+* Ω'}
    (h : ∀ y, τ (algebraMap S.A T y) = S.a y) (h' : ∀ y, τ' (algebraMap S.A T y) = S.a' y)
    (hc : LinearIndependent S.K fun i => τ (c i))
    (hc' : LinearIndependent S.symm.K fun i => τ' (c i)) (t : T) :
    ∃ S₁ φ, Le S S₁ φ ∧ τ t ∈ Set.range S₁.a := by
  let _ : Algebra S.k T := ((algebraMap S.A T).comp (algebraMap S.k S.A)).toAlgebra
  have : IsScalarTower S.k S.A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let b := Basis.ofVectorSpace S.k S.A
  obtain ⟨S₁, ψ, h1, h2, -⟩ := artin_galois_exists_of_lin_indep_lem S.mat (τ := τ) (τ' := τ')
    (fun c => (h _).trans (S.comm c)) (fun c => (h' _).trans (S.comm' c)) (b.smulTower c)
    (by simpa only [Basis.smulTower_apply, Algebra.smul_def, map_mul, h] using!
      S.tower b.linearIndependent hc)
    (by simpa only [Basis.smulTower_apply, Algebra.smul_def, map_mul, h'] using!
      S.symm.tower b.linearIndependent hc')
  exact ⟨S₁, ψ.comp (algebraMap S.A T), ⟨fun y => (h1 _).trans (h y), fun y => (h2 _).trans (h' y)⟩,
    ψ t, h1 t⟩

theorem artin_galois_eq_of_lin_indep_lem {K : Type} [Field K] [Algebra K Ω] {x : Ω} (hx : Transcendental K x) :
    LinearIndependent K fun i : ℕ => x ^ i := by
  exact lin_indep_prop_lem_44 ((basisMonomials K).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))) fun i => by simp

theorem artin_galois_exists_lem_204 (S : AbelianHeightsNs16 O O') {x : Ω} (hx : Transcendental S.K x) {x' : Ω'}
    (hx' : Transcendental S.symm.K x') : ∃ S₁ φ, Le S S₁ φ ∧ x ∈ Set.range S₁.a := by
  simpa using artin_galois_exists_of_lin_indep_lem_4 S (basisMonomials S.A) (τ := eval₂RingHom S.a x)
    (τ' := eval₂RingHom S.a' x') (by simp) (by simp) (by simpa using artin_galois_eq_of_lin_indep_lem hx)
    (by simpa using artin_galois_eq_of_lin_indep_lem hx') X

theorem AbelianHeightsNs16.degree_2 (S : AbelianHeightsNs16 O O') {x : Ω} (hx : IsIntegral S.K x) {g g' : S.A[X]}
    (h : (g * g').map S.a = (minpoly S.K x).map (algebraMap S.K Ω)) (h0 : g.natDegree ≠ 0) :
    g'.natDegree = 0 := by
  let a : S.A →+* S.K := S.a.codRestrict S.K S.artin_galois_mem_lem_1294
  have h1 : minpoly S.K x = g.map a * g'.map a :=
    map_injective _ (algebraMap S.K Ω).injective (by
      rw [← h, ← Polynomial.map_mul, Polynomial.map_map]; rfl)
  rcases (minpoly.irreducible hx).isUnit_or_isUnit h1 with h2 | h2
  · exact absurd ((natDegree_map a).symm.trans (natDegree_eq_zero_of_isUnit h2)) h0
  · exact (natDegree_map a).symm.trans (natDegree_eq_zero_of_isUnit h2)

variable {p : ℕ} [Fact p.Prime] (h : CoeffValStruct2 p O) (h' : CoeffValStruct2 p O') (hr : CombinatoricsGraphNs340 O) (hr' : CombinatoricsGraphNs340 O')
include h h' hr hr'

theorem artin_galois_exists_lem_426 [IsAlgClosed Ω'] (S₀ : AbelianHeightsNs16 O O') {x : Ω} (hx : IsIntegral S₀.K x) :
    ∃ S₁ φ, Le S₀ S₁ φ ∧ x ∈ Set.range S₁.a := by
  obtain ⟨S, φ, h1, g, h2⟩ := artin_galois_eq_of_poly_coeff_lem h h' hr' S₀ ((minpoly S₀.K x).map (algebraMap _ Ω))
    fun n => by rw [coeff_map]; exact SetLike.coe_mem _
  rw [← h1.K] at hx h2
  have hg : g.Monic := S.a.injective.monic_map_iff.2 (h2 ▸ (minpoly.monic hx).map _)
  have hd : g.natDegree = (minpoly S.K x).natDegree := by
    rw [← natDegree_map S.a, h2, natDegree_map]
  have h3 : g.eval₂ S.a x = 0 := by
    rw [← eval_map, h2, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨x', h4⟩ := IsAlgClosed.exists_eval₂_eq_zero S.a' g
    (natDegree_pos_iff_degree_pos.1 (hd ▸ minpoly.natDegree_pos hx)).ne'
  let a' : S.A →+* S.symm.K := S.a'.codRestrict S.symm.K S.symm.artin_galois_mem_lem_1294
  have h5 : aeval x' (g.map a') = 0 := by
    rw [aeval_def, eval₂_map]
    exact h4
  have hx' : IsIntegral S.symm.K x' := ⟨g.map a', hg.map _, h5⟩
  have hd' : g.natDegree = (minpoly S.symm.K x').natDegree := by
    obtain ⟨q, hq⟩ := minpoly.dvd _ _ h5
    obtain ⟨S₂, ψ, e1, u, e2⟩ := artin_galois_eq_of_poly_coeff_lem h' h hr S.symm
      ((minpoly S.symm.K x').map (algebraMap _ Ω')) fun n => by
        rw [coeff_map]; exact SetLike.coe_mem _
    obtain ⟨S₃, χ, matrix_linear_eq_lem_9940, v, matrix_linear_eq_lem_662⟩ := artin_galois_eq_of_poly_coeff_lem h' h hr S₂ (q.map (algebraMap _ Ω')) fun n => by
      rw [coeff_map, e1.K]; exact SetLike.coe_mem _
    have matrix_linear_eq_lem_8308 := e1.trans matrix_linear_eq_lem_9940
    have core_arithmetic_eq_lem_18972 : u.map χ * v = g.map (χ.comp ψ) := map_injective _ S₃.a.injective (by
      rw [Polynomial.map_mul, Polynomial.map_map,
        show S₃.a.comp χ = S₂.a from RingHom.ext matrix_linear_eq_lem_9940.left, e2, matrix_linear_eq_lem_662, ← Polynomial.map_mul, ← hq,
        Polynomial.map_map]
      exact (congrArg (Polynomial.map · g) (RingHom.ext fun y => (matrix_linear_eq_lem_8308.left y).symm)).trans
        (Polynomial.map_map _ _ _).symm)
    have h_eq_hyp_5750 : S₃.symm.K = S.K := matrix_linear_eq_lem_8308.symm.K
    have witt_subspace_eq_lem_2668 : (u.map χ).natDegree = (minpoly S.symm.K x').natDegree := by
      rw [natDegree_map, ← natDegree_map S₂.a, e2, natDegree_map]
    have core_arithmetic_eq_lem_2660 := S₃.symm.degree_2 (x := x) (h_eq_hyp_5750 ▸ hx) (g := u.map χ) (g' := v) (by
      rw [h_eq_hyp_5750, ← h2]
      exact (congrArg _ core_arithmetic_eq_lem_18972).trans ((Polynomial.map_map _ _ _).trans
        (congrArg (Polynomial.map · g) (RingHom.ext matrix_linear_eq_lem_8308.right))))
      (witt_subspace_eq_lem_2668 ▸ (minpoly.natDegree_pos hx').ne')
    have artin_galois_ne_zero_lem_828 := mul_ne_zero_iff.1 (core_arithmetic_eq_lem_18972 ▸ (hg.map (χ.comp ψ)).ne_zero : u.map χ * v ≠ 0)
    have h_eq_hyp_3380 := (natDegree_mul artin_galois_ne_zero_lem_828.1 artin_galois_ne_zero_lem_828.2).symm.trans
      ((congrArg natDegree core_arithmetic_eq_lem_18972).trans (natDegree_map (χ.comp ψ)))
    exact h_eq_hyp_3380.symm.trans ((congrArg _ core_arithmetic_eq_lem_2660).trans witt_subspace_eq_lem_2668)
  obtain ⟨S₁, ψ, core_arithmetic_eq_lem_23628, h7⟩ := artin_galois_exists_of_lin_indep_lem_4 S (AdjoinRoot.powerBasis' hg).basis
    (τ := AdjoinRoot.lift S.a x h3) (τ' := AdjoinRoot.lift S.a' x' h4)
    (fun _ => AdjoinRoot.lift_of _) (fun _ => AdjoinRoot.lift_of _)
    (by
      simpa [PowerBasis.basis_eq_pow, Function.comp_def] using!
        (linearIndependent_pow (K := S.K) x).comp (Fin.cast hd) (Fin.cast_injective _))
    (by
      simpa [PowerBasis.basis_eq_pow, Function.comp_def] using!
        (linearIndependent_pow (K := S.symm.K) x').comp (Fin.cast hd') (Fin.cast_injective _))
    (AdjoinRoot.root g)
  exact ⟨S₁, _, h1.toLe.trans core_arithmetic_eq_lem_23628, by simpa using h7⟩

theorem matrix_linear_eq_lem_192 [IsAlgClosed Ω']
    (hl : ∀ a : ℕ → Ω', ∃ x : Ω', Transcendental (Subfield.closure (P' ∪ Set.range a)) x)
    (S : AbelianHeightsNs16 O O') (x : Ω) : ∃ S₁ φ, Le S S₁ φ ∧ x ∈ Set.range S₁.a := by
  by_cases hx : IsAlgebraic S.K x
  · exact artin_galois_exists_lem_426 h h' hr hr' S hx.isIntegral
  · obtain ⟨e, he⟩ := exists_surjective_nat S.A
    obtain ⟨x', hx'⟩ := hl (S.a' ∘ e)
    have h1 : Subfield.closure (P' ∪ Set.range (S.a' ∘ e)) = S.symm.K.toSubfield := by
      rw [he.range_comp]
      exact congrArg (fun s => Subfield.closure (s ∪ _)) Subtype.range_coe.symm
    rw [h1] at hx'
    exact artin_galois_exists_lem_204 S hx hx'

omit h h' hr hr' in
theorem core_arithmetic_eq_of_matrix_lem_12 {A : Type} [Field A] (a : A →+* Ω) (u : ℕ → A) (t : LinearRecurrenceNs8) :
    t.eval (fun i => a (u i)) = a (t.eval u) := by
  induction t <;> simp [LinearRecurrenceNs8.eval, *]

omit h h' hr hr' in
theorem AbelianHeightsNs16.ArtinGaloisStruct12 (S : AbelianHeightsNs16 O O') {t : S.A} (ht : S.a t ∈ P) : S.a' t ∈ P' := by
  obtain ⟨c, rfl⟩ := S.lin_indep_submodule_disjoint_exists_lem.convex_measure_mem_lem_12 ht
  exact S.comm' c ▸ (S.f' c).2

omit h h' hr hr' in
theorem AbelianHeightsNs16.int (S : AbelianHeightsNs16 O O') {t : S.A} (ht : S.a t ∈ Subtype.val '' (O : Set P)) :
    S.a' t ∈ Subtype.val '' (O' : Set P') := by
  obtain ⟨y, h1, h2⟩ := ht
  obtain ⟨c, rfl⟩ := S.lin_indep_submodule_disjoint_exists_lem.convex_measure_mem_lem_12 (h2 ▸ y.2 : S.a t ∈ P)
  obtain rfl : y = S.f c := Subtype.ext (h2.trans (S.comm c))
  exact ⟨_, (S.mat.int c).1 h1, (S.comm' c).symm⟩

theorem polynomial_rings_eq_zero_lem_428 [IsAlgClosed Ω] [IsAlgClosed Ω']
    (hl : ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x)
    (hl' : ∀ a : ℕ → Ω', ∃ x : Ω', Transcendental (Subfield.closure (P' ∪ Set.range a)) x)
    (φ : LinearRecurrenceNs106) (S : AbelianHeightsNs16 O O') (u : ℕ → S.A) :
    (φ.MatrixLinearNs622 P (Subtype.val '' (O : Set P)) fun i => S.a (u i)) ↔
      φ.MatrixLinearNs622 P' (Subtype.val '' (O' : Set P')) fun i => S.a' (u i) := by
  induction φ generalizing S with
  | eq a b => simp only [LinearRecurrenceNs106.MatrixLinearNs622, core_arithmetic_eq_of_matrix_lem_12, S.a.injective.eq_iff, S.a'.injective.eq_iff]
  | base a =>
    simp only [LinearRecurrenceNs106.MatrixLinearNs622, core_arithmetic_eq_of_matrix_lem_12]
    exact ⟨S.ArtinGaloisStruct12, S.symm.ArtinGaloisStruct12⟩
  | int a =>
    simp only [LinearRecurrenceNs106.MatrixLinearNs622, core_arithmetic_eq_of_matrix_lem_12]
    exact ⟨S.int, S.symm.int⟩
  | not φ ih => exact not_congr (ih S u)
  | and φ ψ ih ih' => exact and_congr (ih S u) (ih' S u)
  | core_arithmetic_eq_lem_22754 l φ ih => exact ih S _
  | ex φ ih =>
    have key : ∀ S₁ ψ, Le S S₁ ψ → ∀ y : S₁.A,
        (φ.MatrixLinearNs622 P (Subtype.val '' (O : Set P)) fun i => Nat.casesOn i (S₁.a y) fun i => S.a (u i)) ↔
          φ.MatrixLinearNs622 P' (Subtype.val '' (O' : Set P'))
            fun i => Nat.casesOn i (S₁.a' y) fun i => S.a' (u i) := fun S₁ ψ h1 y => by
      convert ih S₁ (fun i => Nat.casesOn i y fun i => ψ (u i)) using 2 <;> funext i <;> cases i <;>
        simp [h1.left, h1.right]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨S₁, ψ, h1, y, rfl⟩ := matrix_linear_eq_lem_192 h h' hr hr' hl' S x
      exact ⟨_, (key S₁ ψ h1 y).1 hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨S₁, ψ, h1, y, rfl⟩ := matrix_linear_eq_lem_192 h' h hr' hr hl S.symm x
      exact ⟨_, (key S₁.symm ψ ⟨h1.2, h1.1⟩ y).2 hx⟩

omit h h' hr hr' in
theorem artin_galois_iff_lem_550 {P O : Set Ω} {P' O' : Set Ω'} (h : IsMatrixExpNormExistsPred10 p P O)
    (h' : IsMatrixExpNormExistsPred10 p P' O') (φ : LinearRecurrenceNs106) :
    (φ.MatrixLinearNs622 P O fun _ => 0) ↔ φ.MatrixLinearNs622 P' O' fun _ => 0 := by
  obtain ⟨_, P, O, rfl, rfl, h1, h2, h3⟩ := h
  obtain ⟨_, P', O', rfl, rfl, h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := h'
  have := h1.char
  have := h_eq_hyp_8490.char
  obtain ⟨S, -⟩ := artin_galois_exists_of_lin_indep_lem (core_arithmetic_prop_lem_3348 h1 h_eq_hyp_8490 (Rat.castHom P) (Rat.castHom P'))
    (τ := P.subtype.comp (Rat.castHom P)) (τ' := P'.subtype.comp (Rat.castHom P'))
    (fun _ => rfl) (fun _ => rfl) (Basis.singleton Unit ℚ)
    (linearIndependent_unique_iff.2 (by simp)) (linearIndependent_unique_iff.2 (by simp))
  simpa using polynomial_rings_eq_zero_lem_428 h1 h_eq_hyp_8490 h2 h2' h3 h_eq_hyp_9622 φ S fun _ => 0

end LinearRecurrenceNs142.ArtinGaloisNs2044

namespace LinearRecurrenceNs142

theorem artin_galois_iff_lem_550 {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {P O : Set Ω}
    {P' O' : Set Ω'} (h : IsMatrixExpNormExistsPred10 p P O) (h' : IsMatrixExpNormExistsPred10 p P' O') (φ : LinearRecurrenceNs106) :
    (φ.MatrixLinearNs622 P O fun _ => 0) ↔ φ.MatrixLinearNs622 P' O' fun _ => 0 :=
  ArtinGaloisNs2044.artin_galois_iff_lem_550 h h' φ

end LinearRecurrenceNs142
