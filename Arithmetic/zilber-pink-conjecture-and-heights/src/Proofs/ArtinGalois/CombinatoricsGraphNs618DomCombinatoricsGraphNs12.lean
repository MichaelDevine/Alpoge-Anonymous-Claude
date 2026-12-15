module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ValuesMatrixLinearIff
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.CombinatoricsGraph.FieldAbsLe292

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ArtinGaloisDomNs
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

def CombinatoricsGraphNs12 (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem polynomial_rings_eq_lem_5534 : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by rw [pow_zero]
    _ = 1 := by rw [house_pow, pow_zero]

theorem polynomial_rings_eq_zero_lem_522 : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simpa using this

theorem coeff_abs_le_lem (H : ℝ) : CombinatoricsGraphNs12 H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [polynomial_rings_eq_lem_5534]
  · simp [coeff_one, polynomial_rings_eq_zero_lem_522]

theorem artin_galois_prop_lem_1008 {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : CombinatoricsGraphNs12 H a p) (hq : CombinatoricsGraphNs12 H b q) :
    CombinatoricsGraphNs12 H (a + b) (p * q) := by
  intro n
  rw [coeff_mul]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, house (p.coeff x.1 * q.coeff x.2)
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (H ^ a * (a.choose x.1 : ℝ)) * (H ^ b * (b.choose x.2 : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => (house_mul_le _ _).trans ?_
        exact mul_le_mul (hp _) (hq _) (house_nonneg _) (by positivity)
    _ = H ^ (a + b) * ((a + b).choose n : ℝ) := by
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum, pow_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        ring

theorem abs_eq_lem_128 {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : CombinatoricsGraphNs12 H a p) : CombinatoricsGraphNs12 H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using coeff_abs_le_lem (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact artin_galois_prop_lem_1008 hH ih hp

theorem sum_prod_mem_lem_234 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, CombinatoricsGraphNs12 H (a i) (f i)) : CombinatoricsGraphNs12 H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_abs_le_lem (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact artin_galois_prop_lem_1008 hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem coeff_abs_le_lem_20 {H : ℝ} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : CombinatoricsGraphNs12 H 1 (AnalyticZeroFree.IsNatDegLePred6 x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [AnalyticZeroFree.IsNatDegLePred6, coeff_C] using h2
  · simpa [AnalyticZeroFree.IsNatDegLePred6, coeff_C, coeff_X] using h1
  · simp [AnalyticZeroFree.IsNatDegLePred6, coeff_C, coeff_X, polynomial_rings_eq_zero_lem_522, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem coeff_le_lem_52 {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : CombinatoricsGraphNs12 H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section IsLogExistsPred52
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

def matrixSumDef_12 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.submoduleZmodDef_2 v a 0, E.submoduleZmodDef_2 v a 1)

def matrixSumDef_16 (E : h.ArtinGaloisNs1830 k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, AnalyticZeroFree.IsNatDegLePred6 (matrixSumDef_12 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44 s e (matrixSumDef_12 E) p).coeff r) c

theorem combinatorics_graph_le_lem_808 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (a b : Fin 2) : E.g v a b = algebraMap (𝓞 L) L (E.submoduleZmodDef_2 v a b) := by
  rw [E.cast v]
  rfl

theorem artin_galois_eq_lem_9938 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (AnalyticZeroFree.IsNatDegLePred6 x).map f = AnalyticZeroFree.IsNatDegLePred6 (f x.1, f x.2) := by
  simp [AnalyticZeroFree.IsNatDegLePred6]

theorem artin_galois_eq_lem_8992 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44 s e q p).map f = AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44 s e (fun v a => (f (q v a).1, f (q v a).2)) p := by
  simp only [AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, artin_galois_eq_lem_9938]

theorem artin_galois_eq_lem_3578 (E : h.ArtinGaloisNs1830 k) :
    ArtinGaloisNs1896.ArtinGaloisNs2712.coreArithmeticDef_1212 E = fun v a => (algebraMap (𝓞 L) L (matrixSumDef_12 E v a).1, algebraMap (𝓞 L) L (matrixSumDef_12 E v a).2) := by
  funext v a
  simp only [ArtinGaloisNs1896.ArtinGaloisNs2712.coreArithmeticDef_1212, matrixSumDef_12, combinatorics_graph_le_lem_808]

theorem artin_galois_eq_lem_2876 (E : h.ArtinGaloisNs1830 k) (s : Fin k → ℕ) (e : ℕ) :
    toF (matrixSumDef_16 E s e) = ArtinGaloisNs1896.ArtinGaloisNs2712.IsMatrixCoeffSumLePred2 E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, AnalyticZeroFree.IsNatDegLePred6 (matrixSumDef_12 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (ArtinGaloisNs1896.ArtinGaloisNs2712.sumProdDef_20 E s * X ^ (j : ℕ)).coeff r
    rw [← Polynomial.coeff_map, ArtinGaloisNs1896.ArtinGaloisNs2712.sum_prod_eq_lem_144, artin_galois_eq_lem_3578]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, artin_galois_eq_lem_9938, Polynomial.map_X]
  · show algebraMap (𝓞 L) L ((AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44 s e (matrixSumDef_12 E) p).coeff r) =
      (AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44 s e (ArtinGaloisNs1896.ArtinGaloisNs2712.coreArithmeticDef_1212 E) p).coeff r
    rw [← Polynomial.coeff_map, artin_galois_eq_lem_8992, artin_galois_eq_lem_3578]

theorem sum_le_lem_312 (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (ArtinGaloisNs1896.ArtinGaloisNs2712.IsMatrixCoeffSumLePred2 E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ E.H := Nat.cast_nonneg _
  have h_le_hyp_338 : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have matrixLinearDef_1242 : ∀ v a, CombinatoricsGraphNs12 (E.H : ℝ) 1 (AnalyticZeroFree.IsNatDegLePred6 (ArtinGaloisNs1896.ArtinGaloisNs2712.coreArithmeticDef_1212 E v a)) := by
    intro v a
    refine coeff_abs_le_lem_20 ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [combinatorics_graph_le_lem_808]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [combinatorics_graph_le_lem_808]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((ArtinGaloisNs1896.ArtinGaloisNs2712.sumProdDef_20 E s * X ^ (j : ℕ)).coeff r) ≤ _
    have hπ : CombinatoricsGraphNs12 (E.H : ℝ) (∑ v, s v) (ArtinGaloisNs1896.ArtinGaloisNs2712.sumProdDef_20 E s) := by
      rw [ArtinGaloisNs1896.ArtinGaloisNs2712.sum_prod_eq_lem_144]
      have := sum_prod_mem_lem_234 h_ne_zero_hyp_280 Finset.univ (fun v => s v * 1)
        (fun v => AnalyticZeroFree.IsNatDegLePred6 (ArtinGaloisNs1896.ArtinGaloisNs2712.coreArithmeticDef_1212 E v 0) ^ s v) (fun v _ => abs_eq_lem_128 h_ne_zero_hyp_280 (s v) (matrixLinearDef_1242 v 0))
      simpa using this
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (coeff_le_lem_52 h_ne_zero_hyp_280 hπ _).trans (pow_le_pow_right₀ h_le_hyp_338 (by omega))
    · rw [polynomial_rings_eq_zero_lem_522]
      positivity
  · show house ((AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44 s e (ArtinGaloisNs1896.ArtinGaloisNs2712.coreArithmeticDef_1212 E) p).coeff r) ≤ _
    have hc := artin_galois_prop_lem_1008 h_ne_zero_hyp_280 (artin_galois_prop_lem_1008 h_ne_zero_hyp_280 (abs_eq_lem_128 h_ne_zero_hyp_280 (p.2 : ℕ) (matrixLinearDef_1242 p.1 0))
      (abs_eq_lem_128 h_ne_zero_hyp_280 (AnalyticZeroFree.CoreArithmeticVecNs.sumDef_36 s e p.1 - p.2) (matrixLinearDef_1242 p.1 1)))
      (sum_prod_mem_lem_234 h_ne_zero_hyp_280 (Finset.univ.erase p.1) (fun u => 3 * s u * 1)
        (fun u => AnalyticZeroFree.IsNatDegLePred6 (ArtinGaloisNs1896.ArtinGaloisNs2712.coreArithmeticDef_1212 E u 0) ^ (3 * s u)) fun u _ => abs_eq_lem_128 h_ne_zero_hyp_280 _ (matrixLinearDef_1242 u 0))
    simp only [mul_one] at hc
    rw [AnalyticZeroFree.CoreArithmeticVecNs.sum_mem_lem_1612 he p] at hc
    exact coeff_le_lem_52 h_ne_zero_hyp_280 hc _

theorem inj_prop_of_sum_lem_2 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (matrixSumDef_16 E s e).mulVec := by
  intro x y hxy
  have hd : (matrixSumDef_16 E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hL : (ArtinGaloisNs1896.ArtinGaloisNs2712.IsMatrixCoeffSumLePred2 E s e).mulVec (fun i => algebraMap (𝓞 L) L ((x - y) i)) = 0 := by
    rw [← artin_galois_eq_lem_2876]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (matrixSumDef_16 E s e) (x - y) r
    rw [hd] at this
    simpa [toF, Function.comp_def] using this.symm
  have h0 := ArtinGaloisNs1896.ArtinGaloisNs2712.artin_galois_eq_zero_of_sum_lem_4 E h₀ he hL
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simpa using this)

end IsLogExistsPred52

end ArtinGaloisDomNs

namespace ArtinGaloisNs1896
open ArtinGaloisDomNs NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem matrix_inj_sum_prop_lem : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.ArtinGaloisNs1830 k), E.MatrixLinearNs2764 (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.ArtinGaloisStruct66 E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ MatrixLinearNs556 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (matrixDef_8 h.ω MatrixLinearNs556).mulVec ∧
        IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω MatrixLinearNs556)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((polyDef_126 E s n e).convex_measure_eq_lem_4092 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) =>
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF MatrixLinearNs556) =
          polyDef_126 E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, h_step_hyp_46074⟩ := abs_le_lem_292 h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨matrixSumDef_16 E s e, inj_prop_of_matrix_lem_14 h.ω (inj_prop_of_sum_lem_2 E h₀ he), ?_, ?_⟩
  · intro p q
    show |(((h.ω.repr (matrixSumDef_16 E s e p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast]
    refine (h_step_hyp_46074 _ _).trans ?_
    have hg : house ((matrixSumDef_16 E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (artin_galois_eq_lem_2876 E s e) p.1) q.1
      simp only [toF, Matrix.map_apply] at this
      have hx : ((matrixSumDef_16 E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (matrixSumDef_16 E s e p.1 q.1) := rfl
      rw [hx, this]
      exact sum_le_lem_312 E he p.1 q.1
    have hw : house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
      Finset.single_le_sum (f := fun d => house ((h.ω d : 𝓞 L) : L)) (fun d _ => house_nonneg _)
        (Finset.mem_univ q.2)
    have hm : house (((matrixSumDef_16 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S := by
      have hmul : (((matrixSumDef_16 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) =
          ((matrixSumDef_16 E s e p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by push_cast; rfl
      rw [hmul]
      exact (house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((matrixSumDef_16 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left hm hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast; ring
  · rw [artin_galois_eq_lem_2876]
    have core_arithmetic_exists_lem_630 : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := fun p => by
      push_cast
      ring
    simp only [core_arithmetic_exists_lem_630]
    exact ArtinGaloisNs1896.ArtinGaloisNs2712.sum_eq_lem_2504 E h₀ hW n he

end ArtinGaloisNs1896

namespace ArtinGaloisNs2212

alias matrix_inj_sum_prop_lem := ArtinGaloisNs1896.matrix_inj_sum_prop_lem

end ArtinGaloisNs2212
end AnalyticZeroFree.Field
