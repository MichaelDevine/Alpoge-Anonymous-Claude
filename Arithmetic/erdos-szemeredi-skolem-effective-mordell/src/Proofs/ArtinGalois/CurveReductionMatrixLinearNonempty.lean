module
public import Proofs.ArtinGalois.CurveReductionCoeffMemPrime
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLtPart3
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.ArtinGalois.CurveReductionPrimeExistsPred196
public import Proofs.ArtinGalois.CurveReductionWittSubspaceEq
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart10

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

theorem ArtinGaloisNs388.matrix_linear_nonempty_lem_18 (V : ArtinGaloisNs388 hT s d Ω) {b : CoreArithmeticNs1012 s V.PolynomialRingsNs28}
    (hb : ∀ o, (V.C o).ArtinGaloisNs766 (V.f o) (b.schemesCurvesDef_528 (V.value_2 o))) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : CoreArithmeticNs244 V.PolynomialRingsNs28, ∀ o, (P.schemesCurvesDef_528 (V.value_2 o)).ArtinGaloisNs2492 (b.schemesCurvesDef_528 (V.value_2 o)) A B s.artinGaloisDef_754 ∧
      ∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.value_2 o b.U) ≤ 1 →
        ∀ z ∈ (P.schemesCurvesDef_528 (V.value_2 o)).core_arithmetic_le_lem_12 (b.schemesCurvesDef_528 (V.value_2 o)) A s.artinGaloisDef_754, FinitePlace.mk l z ≤ 1 := by
  have key : ∀ o, CoreArithmeticNs3424 (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362) ((V.C o).polyCoeffDef_4 A B) ∧
      IsCoprime ((V.C o).polyCoeffDef_4 A B) ((V.C o).matrix_linear_eq_lem_10600 A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).artin_galois_eq_lem_4474 (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).convex_measure_eq_lem_122), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.artin_galois_prop_of_coprime_lem A B (fun o => (key o).1) (fun o => (key o).2)
  refine ⟨P, fun o => ⟨ArtinGaloisNs1470.ArtinGaloisNs1794.artin_galois_prop_lem_1308 (hP o) (hb o) (key o).1, fun l hl hp hU z hz => ?_⟩⟩
  have hf : ∀ i, V.f o i ∈ (V.X o).submodule_eq_lem_8 l hl i.1.1 := fun i => by
    rw [← (V.C o).artin_galois_eq_lem_9740 (V.admissible o) hl hT]
    exact MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.1 ((V.reduced o i.1).mem i.2) l
  have hcan : (V.C o).ArtinGaloisNs1794 ((V.C o).pair l).1 ((V.C o).pair l).2 (P.schemesCurvesDef_528 (V.value_2 o)) := by
    rw [hp]
    exact hP o
  have hle := ArtinGaloisNs1470.ArtinGaloisNs1794.matrix_linear_le_lem_42 (V.admissible o) hl hcan (hb o) hf hU
  rw [hp] at hle
  exact hle z hz

end Arithmetic2.CurveReduction
