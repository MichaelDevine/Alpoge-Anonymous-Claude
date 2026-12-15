import Proofs.ArtinGalois.ArtinGaloisNs1182ConvexMeasureNonempty

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1182
open IntermediateField SmoothCurve MilnorWood ArtinGaloisNs1868.V Module CategoryTheory AlgebraicGeometry

section
variable {k M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field M] [Algebra k M] [CoreArithmeticNs2252 k M]

theorem artin_galois_mem_lem_652 (h : CoreArithmeticNs50.ArtinGaloisNs8) {t : M} (ht : Transcendental k t) (x : M) :
    IsIntegral (Algebra.adjoin k {t}) x ↔ ∀ Q : CoreArithmeticNs226 k M, Q.1 t ≤ 1 → Q.1 x ≤ 1 := by
  rw [← (h k M ⊤ (fun _ => trivial) t ht).2.2.2.1 x, artin_galois_eq_lem_6526]
  exact Iff.rfl

theorem matrix_linear_eq_lem_7640 (h : CoreArithmeticNs50.ArtinGaloisNs8) {t : M} (ht : Transcendental k t) (m : ℕ) :
    IsSubmoduleCoeffWittLtPred k t m = matrixDef_200 (m • (val_iff_lem_160 k t)⁻) := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  refine (congrArg (Submodule.span k) (Set.ext fun f => ?_)).trans (Submodule.span_eq _)
  rw [Set.mem_ofPred, artin_galois_mem_lem_652 h ht, artin_galois_mem_lem_652 h (fun c => ht (IsAlgebraic.inv_iff.1 c)), SetLike.mem_coe,
    artin_galois_iff_lem_392, ← forall_and]
  refine forall_congr' fun P => ?_
  have p0 : 0 < P.1 t := zero_lt_iff.2 (by simpa using t0)
  rw [Finsupp.smul_apply, WithZero.exp_nsmul, deg_le_lem_64 t0 P, map_inv₀, inv_le_one₀ p0, map_div₀, map_pow,
    div_le_one₀ (pow_pos p0 _)]
  rcases lt_trichotomy (P.1 t) 1 with c | c | c
  · simp [c.le, c.not_ge]
  · simp [c]
  · simp [c.le, c.not_ge]

theorem finrank_mem_lem_8 (h : CoreArithmeticNs50.ArtinGaloisNs8) {g : ℕ} (hg : IsFinrankEventuallyPred k M g) : ArtinGaloisNs1868.V.genus k M = g := by
  obtain ⟨⟨t, ht⟩, hg⟩ := hg
  obtain ⟨ht, _, hg⟩ := hg t ht
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k) (F := M)
  obtain ⟨m, h1, h2⟩ := (hg.and (Filter.eventually_ge_atTop N.toNat)).exists
  have hd : (m • (val_iff_lem_160 k t)⁻).degree = m * finrank k⟮t⟯ M := by rw [map_nsmul, finrank_deg_eq_lem_2 ht, nsmul_eq_mul]
  have hp : 0 < finrank k⟮t⟯ M := finrank_pos
  have h3 := hN (m • (val_iff_lem_160 k t)⁻) (by rw [hd]; nlinarith [Int.toNat_le.1 h2])
  rw [matrix_linear_eq_lem_7640 h ht] at h1
  rw [hd, tensorLiouvilleDef_12] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h4
  omega

end

variable {F E E' : Type} [Field F] [Field E] [Field E']

theorem matrix_linear_eq_lem_478 [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E'] (C : SmoothCurve E) :
    ∃ (C' : SmoothCurve E') (p : C'.X ⟶ C.X) (i : C.field →+* C'.field) (e : C.CoreArithmeticNs62 → C'.CoreArithmeticNs62), IsSchemesCurvesEqPred p ∧
      C'.genus = C.genus ∧ (∀ a, i (algebraMap E _ a) = algebraMap E' _ (algebraMap E E' a)) ∧
      adjoin E' (Set.range i) = ⊤ ∧ (∀ x, p ⁻¹' {x.polynomial_rings_prop_lem_22} = {(e x).polynomial_rings_prop_lem_22}) ∧
      ∀ x (O : ValuationSubring C'.field), Over E' O →
        (O.toSubring = localRing (e x).polynomial_rings_prop_lem_22 ↔ ∀ f, i f ∈ O ↔ f ∈ localRing x.polynomial_rings_prop_lem_22) := by
  obtain ⟨⟨C', p, hp⟩, hC⟩ := core_arithmetic_eq_lem_21906 E E' C
  obtain ⟨hg, e, he, -⟩ := hC C' p hp
  obtain ⟨i, h1, h2, h3⟩ := core_arithmetic_eq_lem_1570.val_fld_248 E E' C C' p hp
  obtain ⟨-, u, hu⟩ := core_arithmetic_eq_lem_1570.val_fld_5968 E C
  obtain ⟨-, v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_1570.val_fld_5968 E' C'
  refine ⟨C', p, i, e, hp, hg, h1, h2, he, fun x O hO => ⟨fun h f => ?_, fun h => ?_⟩⟩
  · have : p (e x).polynomial_rings_prop_lem_22 = x.polynomial_rings_prop_lem_22 := (he x).ge rfl
    rw [← this, ← (h3 _ f).1, ← h]
    exact Iff.rfl
  · obtain ⟨y, hy⟩ := v.surjective ⟨O, hO⟩
    have a : O.toSubring = localRing y := by rw [← (core_arithmetic_eq_lem_15176 y).1, hy]
    have b : p y = x.polynomial_rings_prop_lem_22 := u.injective (Subtype.ext (SetLike.ext fun f => by
      change f ∈ (u _).1.toSubring ↔ f ∈ (u _).1.toSubring
      rw [(hu _).1, (hu _).1, ← h, ← (h3 _ f).1, ← a]
      exact Iff.rfl))
    rw [a, show y = (e x).polynomial_rings_prop_lem_22 from (he x).le b]

def schemesCurvesDef_708 [Algebra F E] [Algebra E E'] [Algebra F E'] [IsScalarTower F E E'] {P : Pair F} {m : ℕ}
    (τ : P.MatrixLinearNs30 E m) {C' : SmoothCurve E'} {p : C'.X ⟶ τ.C.X} (e : τ.C.CoreArithmeticNs62 → C'.CoreArithmeticNs62) (hp : IsSchemesCurvesEqPred p)
    (he : ∀ x, p ⁻¹' {x.polynomial_rings_prop_lem_22} = {(e x).polynomial_rings_prop_lem_22}) : P.MatrixLinearNs30 E' m where
  C := C'
  p := p ≫ τ.p
  x := e τ.x
  y j := e (τ.y j)
  change := by
    have := IsPullback.paste_horiz hp τ.change
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at this
  point := by rw [Scheme.Hom.comp_apply, show p (e τ.x).polynomial_rings_prop_lem_22 = τ.x.polynomial_rings_prop_lem_22 from (he _).ge rfl, τ.point]
  injective j j' h := τ.injective ((core_arithmetic_eq_lem_1570.val_fld_1562 E ⟨τ.C, τ.x, ∅, by simp, by simp⟩ 0).1 (by
    have a : ∀ x, p (e x).polynomial_rings_prop_lem_22 = x.polynomial_rings_prop_lem_22 := fun x => (he x).ge rfl
    change (τ.y j).polynomial_rings_prop_lem_22 = (τ.y j').polynomial_rings_prop_lem_22
    rw [← a, ← a (τ.y j')]
    exact congrArg (fun z => p z.polynomial_rings_prop_lem_22) h))
  divisor := by
    ext w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, τ.divisor]
    exact exists_congr fun j => ⟨fun h => ((he _).le h.symm).symm, fun h => ((he _).ge h.symm).symm⟩

theorem polynomial_rings_eq_lem_5426 {k : Type} [Field k] [IsAlgClosed k] (C : SmoothCurve k) [CoreArithmeticNs2252 k C.field] : ∃ y : C.CoreArithmeticNs62 →
    CoreArithmeticNs226 k C.field, Function.Injective y ∧ ∀ x, (y x).1.valuationSubring.toSubring = localRing x.polynomial_rings_prop_lem_22 := by
  obtain ⟨-, -, ⟨⟨t, ht⟩, -⟩, e, he⟩ := IsCombinatoricsGraphIffPred16 k C
  have : ∀ x, ∃ P : CoreArithmeticNs226 k C.field, ∀ f, f ∈ (e x).1 ↔ P.1 f ≤ 1 := fun x => coeff_exists_of_nat_deg_lem_2 _ (fun c => by
    obtain ⟨a, ha⟩ := (e x).2.2 t (by rw [c]; trivial)
    rcases (mvpoly_poly_val_iff_lem _ _).1 ha with d | d
    · exact ht ⟨a, (sub_eq_zero.1 d).symm⟩
    · exact d (by rw [c]; trivial)) (e x).2.1
  choose y hy using this
  refine ⟨y, fun x x' h => e.injective (Subtype.ext (SetLike.ext fun f => by rw [hy, hy, h])), fun x => ?_⟩
  rw [← he]
  exact SetLike.ext fun f => (hy x f).symm

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1182
