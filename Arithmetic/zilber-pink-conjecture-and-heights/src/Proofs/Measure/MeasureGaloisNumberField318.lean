module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Galois.GaloisNumberFieldMatrixLe24
public import Proofs.Galois.GaloisNumberFieldPolyIff2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.NumberField.NumberFieldRingHomAlgHomLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace MeasureGaloisNs3
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

def AuxNs188 (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem aux_eq_lem_12361 : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by rw [pow_zero]
    _ = 1 := by rw [house_pow, pow_zero]

theorem aux_eq_zero_lem_2164 : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simpa using this

theorem poly_lem_5 (H : ℝ) : AuxNs188 H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [aux_eq_lem_12361]
  · simp [coeff_one, aux_eq_zero_lem_2164]

theorem aux_lem_10225 {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : AuxNs188 H a p) (hq : AuxNs188 H b q) :
    AuxNs188 H (a + b) (p * q) := by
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

theorem of_poly_lem_26 {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : AuxNs188 H a p) : AuxNs188 H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using poly_lem_5 (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_10225 hH ih hp

theorem sum_prod_mem_of_poly_lem_7 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, AuxNs188 H (a i) (f i)) : AuxNs188 H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_lem_5 (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_lem_10225 hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem aux_lem_12944 {H : ℝ} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : AuxNs188 H 1 (aux_sym_9833.polyDef_48 x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [aux_sym_9833.polyDef_48, coeff_C] using h2
  · simpa [aux_sym_9833.polyDef_48, coeff_C, coeff_X] using h1
  · simp [aux_sym_9833.polyDef_48, coeff_C, coeff_X, aux_eq_zero_lem_2164, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem coeff_le_of_poly_lem_9 {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : AuxNs188 H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section nnrealDef_178
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

def auxDef_6228 (E : h.AuxNs4061 k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.aux_sym_9587 v a 0, E.aux_sym_9587 v a 1)

def matrixCoeffSumDef_2 (E : h.AuxNs4061 k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, aux_sym_9833.polyDef_48 (auxDef_6228 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (aux_sym_9833.AuxNs4795.auxDef_6335 s e (auxDef_6228 E) p).coeff r) c

theorem aux_sym_3134 (E : h.AuxNs4061 k) (v : Fin k) (a b : Fin 2) : E.g v a b = algebraMap (𝓞 L) L (E.aux_sym_9587 v a b) := by
  rw [E.cast v]
  rfl

theorem eq_of_ring_hom_lem_432 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (aux_sym_9833.polyDef_48 x).map f = aux_sym_9833.polyDef_48 (f x.1, f x.2) := by
  simp [aux_sym_9833.polyDef_48]

theorem eq_of_ring_hom_lem_383 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (aux_sym_9833.AuxNs4795.auxDef_6335 s e q p).map f = aux_sym_9833.AuxNs4795.auxDef_6335 s e (fun v a => (f (q v a).1, f (q v a).2)) p := by
  simp only [aux_sym_9833.AuxNs4795.auxDef_6335, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, eq_of_ring_hom_lem_432]

theorem alg_hom_eq_lem_135 (E : h.AuxNs4061 k) :
    AuxNs4158.AuxNs5904.auxDef_5831 E = fun v a => (algebraMap (𝓞 L) L (auxDef_6228 E v a).1, algebraMap (𝓞 L) L (auxDef_6228 E v a).2) := by
  funext v a
  simp only [AuxNs4158.AuxNs5904.auxDef_5831, auxDef_6228, aux_sym_3134]

theorem aux_eq_lem_4755 (E : h.AuxNs4061 k) (s : Fin k → ℕ) (e : ℕ) :
    toF (matrixCoeffSumDef_2 E s e) = AuxNs4158.AuxNs5904.matrixCoeffSumDef E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, aux_sym_9833.polyDef_48 (auxDef_6228 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (AuxNs4158.AuxNs5904.polyProdDef_13 E s * X ^ (j : ℕ)).coeff r
    rw [← Polynomial.coeff_map, AuxNs4158.AuxNs5904.prod_eq_lem_131, alg_hom_eq_lem_135]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, eq_of_ring_hom_lem_432, Polynomial.map_X]
  · show algebraMap (𝓞 L) L ((aux_sym_9833.AuxNs4795.auxDef_6335 s e (auxDef_6228 E) p).coeff r) =
      (aux_sym_9833.AuxNs4795.auxDef_6335 s e (AuxNs4158.AuxNs5904.auxDef_5831 E) p).coeff r
    rw [← Polynomial.coeff_map, eq_of_ring_hom_lem_383, alg_hom_eq_lem_135]

theorem sum_le_lem_88 (E : h.AuxNs4061 k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (AuxNs4158.AuxNs5904.matrixCoeffSumDef E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have h_step_8519 : (0 : ℝ) ≤ E.H := Nat.cast_nonneg _
  have h_step_1207 : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have aux_sym_8385 : ∀ v a, AuxNs188 (E.H : ℝ) 1 (aux_sym_9833.polyDef_48 (AuxNs4158.AuxNs5904.auxDef_5831 E v a)) := by
    intro v a
    refine aux_lem_12944 ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [aux_sym_3134]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [aux_sym_3134]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((AuxNs4158.AuxNs5904.polyProdDef_13 E s * X ^ (j : ℕ)).coeff r) ≤ _
    have hπ : AuxNs188 (E.H : ℝ) (∑ v, s v) (AuxNs4158.AuxNs5904.polyProdDef_13 E s) := by
      rw [AuxNs4158.AuxNs5904.prod_eq_lem_131]
      have := sum_prod_mem_of_poly_lem_7 h_step_8519 Finset.univ (fun v => s v * 1)
        (fun v => aux_sym_9833.polyDef_48 (AuxNs4158.AuxNs5904.auxDef_5831 E v 0) ^ s v) (fun v _ => of_poly_lem_26 h_step_8519 (s v) (aux_sym_8385 v 0))
      simpa using this
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (coeff_le_of_poly_lem_9 h_step_8519 hπ _).trans (pow_le_pow_right₀ h_step_1207 (by omega))
    · rw [aux_eq_zero_lem_2164]
      positivity
  · show house ((aux_sym_9833.AuxNs4795.auxDef_6335 s e (AuxNs4158.AuxNs5904.auxDef_5831 E) p).coeff r) ≤ _
    have hc := aux_lem_10225 h_step_8519 (aux_lem_10225 h_step_8519 (of_poly_lem_26 h_step_8519 (p.2 : ℕ) (aux_sym_8385 p.1 0))
      (of_poly_lem_26 h_step_8519 (aux_sym_9833.AuxNs4795.sumDef_10 s e p.1 - p.2) (aux_sym_8385 p.1 1)))
      (sum_prod_mem_of_poly_lem_7 h_step_8519 (Finset.univ.erase p.1) (fun u => 3 * s u * 1)
        (fun u => aux_sym_9833.polyDef_48 (AuxNs4158.AuxNs5904.auxDef_5831 E u 0) ^ (3 * s u)) fun u _ => of_poly_lem_26 h_step_8519 _ (aux_sym_8385 u 0))
    simp only [mul_one] at hc
    rw [aux_sym_9833.AuxNs4795.finset_sum_eq_lem_126 he p] at hc
    exact coeff_le_of_poly_lem_9 h_step_8519 hc _

theorem matrix_injective_of_sum_lem_2 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (matrixCoeffSumDef_2 E s e).mulVec := by
  intro x y hxy
  have hd : (matrixCoeffSumDef_2 E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hL : (AuxNs4158.AuxNs5904.matrixCoeffSumDef E s e).mulVec (fun i => algebraMap (𝓞 L) L ((x - y) i)) = 0 := by
    rw [← aux_eq_lem_4755]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (matrixCoeffSumDef_2 E s e) (x - y) r
    rw [hd] at this
    simpa [toF, Function.comp_def] using this.symm
  have h0 := AuxNs4158.AuxNs5904.eq_zero_of_matrix_sum_lem E h₀ he hL
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simpa using this)

end nnrealDef_178

end MeasureGaloisNs3

namespace AuxNs4158
open MeasureGaloisNs3 NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem matrix_sum_le_lem : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.AuxNs4061 k), E.aux_sym_10349 (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.AuxStruct61 E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ aux_sym_1905 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (aux_decl_305 h.ω aux_sym_1905).mulVec ∧
        matrixDef_16 (aux_sym_9362 ℚ (aux_decl_305 h.ω aux_sym_1905)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((iInfDef_7 E s n e).aux_sym_6126 (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) =>
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF aux_sym_1905) =
          iInfDef_7 E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, h_step_40667⟩ := aux_le_lem_1289 h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨matrixCoeffSumDef_2 E s e, matrix_injective_lem_8 h.ω (matrix_injective_of_sum_lem_2 E h₀ he), ?_, ?_⟩
  · intro p q
    show |(((h.ω.repr (matrixCoeffSumDef_2 E s e p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast]
    refine (h_step_40667 _ _).trans ?_
    have hg : house ((matrixCoeffSumDef_2 E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (aux_eq_lem_4755 E s e) p.1) q.1
      simp only [toF, Matrix.map_apply] at this
      have hx : ((matrixCoeffSumDef_2 E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (matrixCoeffSumDef_2 E s e p.1 q.1) := rfl
      rw [hx, this]
      exact sum_le_lem_88 E he p.1 q.1
    have hw : house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
      Finset.single_le_sum (f := fun d => house ((h.ω d : 𝓞 L) : L)) (fun d _ => house_nonneg _)
        (Finset.mem_univ q.2)
    have hm : house (((matrixCoeffSumDef_2 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S := by
      have hmul : (((matrixCoeffSumDef_2 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) =
          ((matrixCoeffSumDef_2 E s e p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by push_cast; rfl
      rw [hmul]
      exact (house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((matrixCoeffSumDef_2 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left hm hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast; ring
  · rw [aux_eq_lem_4755]
    have aux_sym_5024 : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := fun p => by
      push_cast
      ring
    simp only [aux_sym_5024]
    exact AuxNs4158.AuxNs5904.sum_lem_258 E h₀ hW n he

end AuxNs4158

namespace AuxNs4812

alias matrix_sum_le_lem := AuxNs4158.matrix_sum_le_lem

end AuxNs4812
end aux_sym_9833.Field
