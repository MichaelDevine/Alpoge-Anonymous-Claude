module
public import Proofs.MatrixLinear.CurveReductionMvpolyPolyInf
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart5
public import Proofs.WittSubspace.CurveReductionArtinGaloisNs1010
public import Proofs.ArtinGalois.CurveReductionCoeffSumMem

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {φ A : Type} [CommRing A]

def wittSubspaceDef_150 (p : ℕ) [Fact p.Prime] (Z : Set A) : WittSubspaceNs32.CoreArithmeticNs1146 (MatrixLinearNs370.AlgClosureLoc6 p) (PrimePrimeStruct2 p A) where
  level := wittSubmoduleWittDef_2 p Z
  mono _ _ h := submodule_le_lem_70 subset_rfl h
  one_mem := witt_subspace_mem_lem_490
  mul_mem := witt_subspace_mem_lem_228

private lemma artin_galois_mem_of_prime_lem_50 {p : ℕ} [Fact p.Prime] {Z : Set A} {a : A} (ha : a ∈ Z) :
    IsWittSubspaceLtPred p a ∈ (wittSubspaceDef_948 p Z).F 1 0 := by
  have h := (submodule_iff_lem_26 (p := p) (Z := Z) (a := 1) (b := 0)).2 (by simpa using submodule_mem_lem_422 (p := p) ha)
  simpa using h

private lemma artin_galois_mem_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] {Z : Set A} {q : A[X]} {B : ℕ} {a : ℤ}
    (hq : q.natDegree ≤ B) (ha : 1 + (B : ℤ) ≤ a) (IsConvexMeasureExistsPred82 : ∀ e, q.coeff e ∈ Z) :
    q.map (IsWittSubspaceLtPred p) ∈ ((wittSubspaceDef_948 p Z).coreArithmeticDef_1730 1).F a 0 := by
  refine ((wittSubspaceDef_948 p Z).coreArithmeticDef_1730 1).mono (by push_cast; omega) le_rfl
    ((wittSubspaceDef_948 p Z).core_arithmetic_mem_of_coeff_nat_deg_lem_2 1 (a := 1) (b := 0) (n := B) (natDegree_map_le.trans hq) fun e => ?_)
  rw [coeff_map]
  exact artin_galois_mem_of_prime_lem_50 (IsConvexMeasureExistsPred82 e)

private lemma artin_galois_mem_of_prime_lem_52 {p : ℕ} [Fact p.Prime] {Z : Set A} {Q : (PrimePrimeStruct2 p A)[X]} {n : ℕ}
    (hQ : Q ∈ ((wittSubspaceDef_948 p Z).coreArithmeticDef_1730 1).F n 0) : Q ∈ WittSubspaceNs32.submoduleDef_124 (wittSubspaceDef_150 p Z) n := by
  intro j
  refine ⟨fun hj => ?_, fun hj => (wittSubspaceDef_948 p Z).eq_zero_of_neg (by omega) (hQ j)⟩
  have h := hQ j
  have he : (n : ℤ) - ((1 : ℕ) : ℤ) * j = ((n - j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  rw [he, submodule_iff_lem_26] at h
  have h' : Q.coeff j ∈ wittSubmoduleWittDef_2 p Z (n - j) := by simpa using h
  exact h'

theorem CoreArithmeticNs3828.ArtinGaloisNs2492.sum_prod_exists_of_prime_lem [Finite φ] {b : CoreArithmeticNs1012 s A} {t : CoreArithmeticNs3828 s φ A}
    {c : CoreArithmeticStruct222 s φ} (hb : b.ArtinGaloisNs2492) (ht : t.ArtinGaloisNs2492 c b) :
    ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : CoreArithmeticStruct444 s.σ.g → ℕ,
      ∃ Q ∈ WittSubspaceNs32.submoduleDef_124 (wittSubspaceDef_150 p (t.core_arithmetic_le_lem_12 c b f)) (D * (∑ i, β i + 1)),
        ∀ (x : ArtinGaloisNs1010 p A) (C : IsMvpolyPolyInfPlaceExistsPred4 (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).core),
          Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮(b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C η⟯ C.K
              (∏ i, (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C ((t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).scale f) η i ^ β i) =
            aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C η))
              (Q.map (Pi.evalRingHom (fun _ => MatrixLinearNs370.AlgClosureLoc6 p) x)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun v : φ × s.CoreArithmeticStruct60 × CoreArithmeticStruct444 s.σ.g × Fin s.coreArithmeticDef_822 =>
    (((t.table v.1 v.2.1).χ v.2.2.1).coeff v.2.2.2).natDegree).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun v : φ × s.CoreArithmeticStruct60 × (CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822) =>
    ((t.table v.1 v.2.1).τ v.2.2).natDegree).bddAbove
  refine ⟨1 + (B₁ + B₂), fun p _ f η hη β => ?_⟩
  have IsConvexMeasureExistsPred82 : (t.table f η).coeffDef_2 ⊆ t.core_arithmetic_le_lem_12 c b f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_eq_hyp_6184 := ht f η hη
  have hn := s.deg_abs_le_lem_2 η
  obtain ⟨Q, hQ, h_step_hyp_59266⟩ := sum_prod_exists_of_coeff_nat_deg_lem ((wittSubspaceDef_948 p (t.core_arithmetic_le_lem_12 c b f)).coreArithmeticDef_1730 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (IsWittSubspaceLtPred p)))
    (τ := fun γ => ((t.table f η).τ γ).map (IsWittSubspaceLtPred p))
    (c₀ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (c₁ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_eq_hyp_6184.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_eq_hyp_6184.monic c).2)
    (fun c i hi => by
      rw [coeff_map, coe_mapRingHom]
      exact artin_galois_mem_of_prime_coeff_lem (hB₁ ⟨(f, η, c, ⟨i, hi.trans hn⟩), rfl⟩) (by push_cast; omega)
        fun e => IsConvexMeasureExistsPred82 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, i), rfl⟩⟩)))
    (fun γ => artin_galois_mem_of_prime_coeff_lem (hB₂ ⟨(f, η, γ), rfl⟩) (by push_cast; omega)
      fun e => IsConvexMeasureExistsPred82 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((wittSubspaceDef_948 p (t.core_arithmetic_le_lem_12 c b f)).coreArithmeticDef_1730 1).F ((1 + (B₁ + B₂)) * (∑ i, β i + 1) : ℕ) 0 :=
    ((wittSubspaceDef_948 p (t.core_arithmetic_le_lem_12 c b f)).coreArithmeticDef_1730 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, artin_galois_mem_of_prime_lem_52 hQ', fun x C => ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (Pi.evalRingHom (fun _ => MatrixLinearNs370.AlgClosureLoc6 p) x).comp (IsWittSubspaceLtPred p) = x.combinatoricsGraphDef_30 :=
    RingHom.ext fun _ => rfl
  have hb' : (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).ArtinGaloisNs2492 := CoreArithmeticNs1012.ArtinGaloisNs2492.map (f := x.combinatoricsGraphDef_30) hb
  have hh := CoreArithmeticNs1012.ArtinGaloisNs2492.matrix_linear_prop_lem_1154 (C := C) hb' (ht.map hb x.combinatoricsGraphDef_30 f η hη)
  refine h_step_hyp_59266 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact hh.eqn c'
  · rw [Polynomial.map_map, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact hh.trace γ

end Arithmetic2.CurveReduction
