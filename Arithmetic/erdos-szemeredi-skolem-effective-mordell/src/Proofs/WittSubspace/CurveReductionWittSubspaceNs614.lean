module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.ArtinGalois.CurveReductionWittSubspaceEq
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart10
import Proofs.CoreArithmetic.CurveReductionAbsLt340
import Proofs.ArtinGalois.CurveReductionPoints2
import Proofs.ArtinGalois.CurveReductionPrimeSpectrumCoeff
import Proofs.WittSubspace.CurveReductionFinPlaceIff

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ}

structure CoreArithmeticNs704.WittSubspaceNs614 {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ}
    (t : CoreArithmeticNs704 κ N F) (η : Frame F K) (u : κ → K) : Prop where
  eqn : ∀ c, t.χ c = η.coeffSumDef (u c)
  trace : ∀ γ, t.τ γ = η.artinGaloisDef_116 (∏ c, u c ^ (γ c : ℕ))

theorem ArtinGaloisNs388.witt_subspace_eq_lem_1678 {Ω φ : Type} (V : ArtinGaloisNs388 hT s d Ω) {b : CoreArithmeticNs1012 s V.PolynomialRingsNs28}
    (hb : ∀ o, (V.C o).ArtinGaloisNs766 (V.f o) (b.schemesCurvesDef_528 (V.value_2 o))) (sc : φ → CoreArithmeticStruct444 s.σ.g → V.PolynomialRingsNs28) :
    ∃ t : CoreArithmeticNs3828 s φ V.PolynomialRingsNs28, t.scale = sc ∧
      (∀ o (c : CoreArithmeticStruct222 s φ), (t.schemesCurvesDef_528 (V.value_2 o)).ArtinGaloisNs2492 c (b.schemesCurvesDef_528 (V.value_2 o))) ∧
      ∀ o f η, ((t.schemesCurvesDef_528 (V.value_2 o)).table f η).WittSubspaceNs614 ((V.C o).matrixDef_10 η)
        fun c => V.value_2 o (sc f c) • (V.C o).artin_galois_prop_lem_426 (V.f o) η c := by
  have h_mem_hyp_2310 : b.ArtinGaloisNs2492 :=
    CoreArithmeticNs1012.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 PolynomialRingsNs822.coeff_mem_lem_72 fun o => (hb o).artin_galois_prop_lem_1308
  have hn : 0 < s.σ.coreArithmeticDef_362 := by have := s.σ.polynomial_rings_le_lem_472; omega
  have key := fun (f : φ) (η : s.CoreArithmeticStruct60) =>
    artin_galois_eq_lem_7480 (F := fun o => (V.X o).F) (K := fun o => (V.X o).K) (J := V.J)
      (x := fun o => (V.C o).artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (y := fun o => (V.C o).artinGaloisDef_428 (s.coreArithmeticDef_2152 η))
      (η := fun o => (V.C o).matrixDef_10 η) (D := (8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) s.coreArithmeticDef_822 hn
      (s.abs_lt_lem_340 η) (CoreArithmeticNs1012.core_arithmetic_prop_lem_1332 h_mem_hyp_2310.branch (sc f) η)
      (fun o => by rw [← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816]; exact (hb o).artin_galois_eq_lem_3658 _ η)
      (fun o => by rw [← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816]; exact (hb o).convex_measure_ne_zero_of_norm_lem _ η)
      (fun o => by rw [← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816]; exact ((hb o).combinatorics_graph_le_lem_650 _ η).symm)
      (fun o c => by
        rw [← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816, (hb o).tensor_liouville_eq_lem_180]
        exact ((V.C o).witt_subspace_prop_lem_222 (fun i => (V.bounded i).mem o) η c).smul _)
  choose tb val_prod_le_lem_4 using key
  refine ⟨⟨sc, tb⟩, rfl, fun o c f η _ => ?_, fun o f η => ⟨fun c => ?_, fun γ => ?_⟩⟩
  · change ((tb f η).schemesCurvesDef_528 (V.value_2 o)).CoreArithmeticNs294
      ((b.schemesCurvesDef_528 (V.value_2 o)).matrixDef_10 (fun i => V.value_2 o (sc f i)) η) _ _
    rw [CoreArithmeticNs1012.core_arithmetic_eq_lem_20816]
    exact (val_prod_le_lem_4 f η o).1
  · change ((tb f η).schemesCurvesDef_528 (V.value_2 o)).χ c = _
    rw [(val_prod_le_lem_4 f η o).2.1 c, ← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816, (hb o).tensor_liouville_eq_lem_180]
  · change ((tb f η).schemesCurvesDef_528 (V.value_2 o)).τ γ = _
    rw [(val_prod_le_lem_4 f η o).2.2 γ, ← CoreArithmeticNs1012.core_arithmetic_eq_lem_20816]
    simp only [(hb o).tensor_liouville_eq_lem_180]

variable {F K κ : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ} {t : CoreArithmeticNs704 κ N F}
  {η : Frame F K} {u : κ → K}

theorem CoreArithmeticNs704.WittSubspaceNs614.matrix_linear_le_lem_42 (h : t.WittSubspaceNs614 η u) {l : HeightOneSpectrum (𝓞 F)}
    (hu : ∀ c, u c ∈ η.valPrimeDef l) : ∀ z ∈ t.coeffDef_2, FinitePlace.mk l z ≤ 1 := by
  rintro z (hz | hz)
  · obtain ⟨c, mvpolyPolyAbsDef_78, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    exact (fin_place_val_iff_of_prime_spectrum_lem_10 l _).2 (Frame.coeff_prop_lem_48 (hu c) mvpolyPolyAbsDef_78.2 mvpolyPolyAbsDef_78.1)
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    exact (fin_place_val_iff_of_prime_spectrum_lem_10 l _).2
      (Frame.artin_galois_eq_lem_9058 (prod_mem fun c _ => pow_mem (hu c) _) i)

theorem CoreArithmeticNs704.WittSubspaceNs614.card_le_of_inf_place_lem_2 (h : t.WittSubspaceNs614 η u) {v : InfinitePlace F} {B D n : ℕ}
    (hD : ∀ c, η.MatrixLinearNs102 D (u c)) (hn : η.degree_2 ≤ n) (hB : n * D ≤ B) (hB' : Fintype.card κ * N * D ≤ B) {M : ℝ}
    (hM : 1 ≤ M) (hu : ∀ c, η.matrixMatrixDef_2 v B (u c) ≤ M) :
    ∀ z ∈ t.coeffDef_2, v z ≤ IsCoeffNormSumLePred B * 2 ^ n * M ^ (n + Fintype.card κ * N) := by
  have hC : (0 : ℝ) ≤ IsCoeffNormSumLePred B := zero_le_one.trans (coeff_nat_deg_norm_le_lem_2 B)
  rintro z (hz | hz)
  · obtain ⟨c, mvpolyPolyAbsDef_78, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    refine ((hD c).coeff_le_lem_100 ((Nat.mul_le_mul_right D hn).trans hB) mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2).trans ?_
    have h1 : max 1 (η.matrixMatrixDef_2 v B (u c)) ≤ M := max_le hM (hu c)
    have h2 : max 1 (η.matrixMatrixDef_2 v B (u c)) ^ η.degree_2 ≤ M ^ (n + Fintype.card κ * N) :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 _).trans (pow_le_pow_right₀ hM (by omega))
    have h3 : (2 : ℝ) ^ η.degree_2 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    gcongr
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    have hsum : ∑ c, (γ c : ℕ) ≤ Fintype.card κ * N := by
      calc ∑ c, (γ c : ℕ) ≤ ∑ _c : κ, N := Finset.sum_le_sum fun c _ => (γ c).isLt.le
        _ = Fintype.card κ * N := by simp
    have hb : η.MatrixLinearNs102 B (∏ c, u c ^ (γ c : ℕ)) :=
      (Frame.sum_prod_prop_lem_2 hD _).mono ((Nat.mul_le_mul_right D hsum).trans hB')
    have hs : η.matrixMatrixDef_2 v B (∏ c, u c ^ (γ c : ℕ)) ≤ M ^ (n + Fintype.card κ * N) := by
      refine (Frame.prod_le_lem_48 _ _).trans ?_
      simp only [Frame.artin_galois_eq_lem_4876]
      calc ∏ c, η.matrixMatrixDef_2 v B (u c) ^ (γ c : ℕ) ≤ ∏ c, M ^ (γ c : ℕ) := by
            gcongr
            all_goals first | exact hu _ | exact Frame.artin_galois_le_lem_22 (η := η) (v := v) (B := B) _ |
              exact fun c _ => pow_nonneg (Frame.artin_galois_le_lem_22 (η := η) (v := v) (B := B) _) _
        _ = M ^ (∑ c, (γ c : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ (n + Fintype.card κ * N) := pow_le_pow_right₀ hM (by omega)
    have IsPolyCoeffNatDegLePred6 : (η.degree_2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
    refine (hb.coeff_le_lem_98 i).trans ?_
    gcongr
    exact Frame.artin_galois_le_lem_22 _

end Arithmetic2.CurveReduction
