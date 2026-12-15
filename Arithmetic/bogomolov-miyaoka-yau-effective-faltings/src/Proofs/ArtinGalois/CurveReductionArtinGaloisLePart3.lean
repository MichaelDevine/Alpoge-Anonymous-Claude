module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNonempty
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart6
public import Proofs.CoreArithmetic.CurveReductionNatDegNe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type}

private theorem artin_galois_le_lem_2380 (hG : CoreArithmeticNs3170 G) {x k : ℕ} (hk : k ≤ 5) (hx : x ≤ jump^[k] G ((jump^[5] G)^[1] b)) :
    x ≤ jump^[6] G b :=
  hG.core_arithmetic_le_lem_1664 (by norm_num) (hG.core_arithmetic_le_lem_6656 hk hx)

private theorem artin_galois_le_lem_3624 {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) (hG : CoreArithmeticNs3170 G) {k : ℕ} (hk : k ≤ 5) {q : R[X]}
    (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ jump^[k] G ((jump^[5] G)^[1] b)) : ∀ z ∈ mvpolyPolyDef_422 q, ν.size z ≤ jump^[6] G b := by
  rintro _ ⟨i, rfl⟩
  exact hG.core_arithmetic_le_lem_1664 (by norm_num) (ν.coeff_abs_le_of_finrank_lem (hG.abs_le_lem_2052 5) (hG.core_arithmetic_le_lem_6656 hk hq) i)

private theorem artin_galois_le_lem_1720 {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) (hG : CoreArithmeticNs3170 G) {k : ℕ} (hk : k ≤ 5)
    {q : R[X][Y]} (hq : ν.CombinatoricsGraphNs350.size q ≤ jump^[k] G ((jump^[5] G)^[1] b)) :
    ∀ z ∈ coeffDef_48 q, ν.size z ≤ jump^[6] G b := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hG.core_arithmetic_le_lem_1664 (by norm_num)
    (ν.coeff_abs_le_of_finrank_lem (hG.abs_le_lem_2052 5) (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem (hG.abs_le_lem_2052 5) (hG.core_arithmetic_le_lem_6656 hk hq) j) i)

theorem ArtinGaloisNs388.CoreArithmeticNs3446.matrix_linear_nonempty_lem_18 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs388 hT s d Ω} (hV : V.CoreArithmeticNs3446 b) {t : CoreArithmeticNs1012 s V.PolynomialRingsNs28}
    (ht : ∀ o, (V.C o).ArtinGaloisNs766 (V.f o) (t.schemesCurvesDef_528 (V.value_2 o)))
    (hU : ∀ o, (coreArithmeticDef_1356 (V.X o).F (V.J o)).size (V.value_2 o t.U) ≤ b) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : CoreArithmeticNs244 V.PolynomialRingsNs28, ∀ o, (P.schemesCurvesDef_528 (V.value_2 o)).ArtinGaloisNs2492 (t.schemesCurvesDef_528 (V.value_2 o)) A B s.artinGaloisDef_754 ∧
      (∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.value_2 o t.U) ≤ 1 →
        ∀ z ∈ (P.schemesCurvesDef_528 (V.value_2 o)).core_arithmetic_le_lem_12 (t.schemesCurvesDef_528 (V.value_2 o)) A s.artinGaloisDef_754, FinitePlace.mk l z ≤ 1) ∧
      (P.schemesCurvesDef_528 (V.value_2 o)).CoreArithmeticNs3446 (coreArithmeticDef_2662 _) (jump^[6] G b) ∧
      ∀ z ∈ (P.schemesCurvesDef_528 (V.value_2 o)).core_arithmetic_le_lem_12 (t.schemesCurvesDef_528 (V.value_2 o)) A s.artinGaloisDef_754,
        (coreArithmeticDef_1356 (V.X o).F (V.J o)).size z ≤ jump^[6] G b := by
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
  obtain ⟨w, hw, h_deriv_hyp_20⟩ := PolynomialRingsNs822.nat_deg_le_lem_40 P.n fun o => (hP o).nonzero.matrix_linear_ne_zero_lem_18
  let P' : CoreArithmeticNs244 V.PolynomialRingsNs28 := { P with prop_fld_1234 := w, prop_fld_352 := P.n.natDegree }
  have hcan : ∀ o, (V.C o).ArtinGaloisNs1794 A B (P'.schemesCurvesDef_528 (V.value_2 o)) := fun o =>
    ⟨(hP o).num, (hP o).den, (hP o).n_eq, hw.map _, (hP o).polar, (hP o).eqn, (hP o).lcInv, (hP o).wronskian,
      (hP o).degree_lt, (hP o).artin_galois_eq_lem_1140⟩
  have hb : b ≤ (jump^[5] G)^[1] b := (hG.abs_le_lem_2052 5).core_arithmetic_le_lem_262 1 b
  have hs' : s.CoreArithmeticNs3446 ((jump^[5] G)^[1] b) := hs.mono hb
  have h_step_hyp_47216 : ∀ o, (V.C o).ArtinGaloisNs30 (V.J o) ((jump^[5] G)^[1] b) := fun o => by
    rw [Function.iterate_one]
    exact ArtinGaloisNs2982.CoreArithmeticNs3446.artin_galois_prop_lem_22 hG hs hd hV.val_fld_2044 o
  have hn : ∀ o, (coreArithmeticDef_1356 (V.X o).F (V.J o)).witt_subspace_eq_of_mvpoly_poly_lem.size (P'.schemesCurvesDef_528 (V.value_2 o)).n ≤ jump^[6] G b := fun o =>
    artin_galois_le_lem_2380 hG (k := 1) (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_118 hG hs' (h_step_hyp_47216 o) (hcan o))
  have hnd : P.n.natDegree ≤ jump^[6] G b := PolynomialRingsNs822.coeff_mem_lem_72.nat_deg_abs_le_lem_2 fun o =>
    ((coreArithmeticDef_1356 (V.X o).F (V.J o)).nat_deg_le_lem_62 _).trans (hn o)
  refine ⟨P', fun o => ⟨ArtinGaloisNs1470.ArtinGaloisNs1794.artin_galois_prop_lem_1308 (hcan o) (ht o) (key o).1, fun l hl hp hU' z hz => ?_,
    ?_, fun z hz => ?_⟩⟩
  · have hf : ∀ i, V.f o i ∈ (V.X o).submodule_eq_lem_8 l hl i.1.1 := fun i => by
      rw [← (V.C o).artin_galois_eq_lem_9740 (V.admissible o) hl hT]
      exact MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.1 ((V.reduced o i.1).mem i.2) l
    have hc : (V.C o).ArtinGaloisNs1794 ((V.C o).pair l).1 ((V.C o).pair l).2 (P'.schemesCurvesDef_528 (V.value_2 o)) := by
      rw [hp]
      exact hcan o
    have hle := ArtinGaloisNs1470.ArtinGaloisNs1794.matrix_linear_le_lem_42 (V.admissible o) hl hc (ht o) hf hU'
    rw [hp] at hle
    exact hle z hz
  · set ν := coreArithmeticDef_1356 (V.X o).F (V.J o)
    refine ⟨(core_arithmetic_le_lem_4440 ν _).trans
        (artin_galois_le_lem_2380 hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_346 hG (h_step_hyp_47216 o) (hcan o))),
      (core_arithmetic_le_lem_4440 ν _).trans
        (artin_galois_le_lem_2380 hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_2590 hG (h_step_hyp_47216 o) (hcan o))),
      (core_arithmetic_le_lem_4440 ν _).trans
        (artin_galois_le_lem_2380 hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_890 hG hs' (h_step_hyp_47216 o) (hcan o))),
      (core_arithmetic_le_lem_4440 ν _).trans
        (artin_galois_le_lem_2380 hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_2210 hG hs' (h_step_hyp_47216 o) (hcan o))),
      (core_arithmetic_le_lem_5066 ν _).trans (hn o), ?_, hnd,
      (core_arithmetic_le_lem_5066 ν _).trans
        (artin_galois_le_lem_2380 hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_3768 hG hs' (h_step_hyp_47216 o) (hcan o) (key o).1.coeff_le_lem_2)),
      (core_arithmetic_le_lem_4440 ν _).trans
        (artin_galois_le_lem_2380 hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_2258 hG hs' (h_step_hyp_47216 o) (hcan o))),
      nat_deg_le_lem_276 _⟩
    rw [nat_deg_le_lem_46]
    exact natDegree_map_le.trans (h_deriv_hyp_20.trans hnd)
  · set ν := coreArithmeticDef_1356 (V.X o).F (V.J o)
    simp only [CoreArithmeticNs244.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
    rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
    · exact hG.computable_le_lem_6 6 (hU o)
    · rw [(ht o).mvpolyPolyDef_636 A] at hz
      exact artin_galois_le_lem_1720 ν hG (k := 0) (by norm_num) (hG.computable_le_lem_6 0 ((h_step_hyp_47216 o).mvpolyPolyDef_636 A)) z hz
    · exact artin_galois_le_lem_1720 ν hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_346 hG (h_step_hyp_47216 o) (hcan o)) z hz
    · exact artin_galois_le_lem_1720 ν hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_2590 hG (h_step_hyp_47216 o) (hcan o)) z hz
    · exact artin_galois_le_lem_1720 ν hG (by norm_num)
        (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_890 hG hs' (h_step_hyp_47216 o) (hcan o)) z hz
    · exact artin_galois_le_lem_1720 ν hG (by norm_num)
        (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_2210 hG hs' (h_step_hyp_47216 o) (hcan o)) z hz
    · exact artin_galois_le_lem_3624 ν hG (k := 1) (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_118 hG hs' (h_step_hyp_47216 o) (hcan o)) z hz
    · exact artin_galois_le_lem_3624 ν hG (by norm_num)
        (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_3768 hG hs' (h_step_hyp_47216 o) (hcan o) (key o).1.coeff_le_lem_2) z hz
    · exact artin_galois_le_lem_3624 ν hG (by norm_num)
        (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_1162 hG hs' (h_step_hyp_47216 o) (hcan o)) z hz
    · exact artin_galois_le_lem_1720 ν hG (by norm_num) (ArtinGaloisNs1470.ArtinGaloisNs30.artin_galois_le_lem_3722 hG hs' (h_step_hyp_47216 o) (ht o)
        (fun a => (hV.basis o a).mono hb) A i) z hz

end Arithmetic2.CurveReduction
