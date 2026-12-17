module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

section
variable {K : Type} [Field K]

private theorem aux_lem_14782 {R S : ℝ} {x : K} (h : ringHomComplexNormDef_2 R x) (hRS : R ≤ S) :
    ringHomComplexNormDef_2 S x := ⟨h.1, fun σ => (h.2 σ).trans hRS⟩

private theorem aux_lem_21408 {R S : ℝ} {x y : K} (hR : 0 ≤ R) (h : ringHomComplexNormDef_2 R x)
    (h' : ringHomComplexNormDef_2 S y) : ringHomComplexNormDef_2 (R * S) (x * y) :=
  ⟨h.1.mul h'.1, fun σ => by
    rw [map_mul, norm_mul]; exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) hR⟩

private theorem aux_lem_21390 {R : ℝ} {x : K} (h : ringHomComplexNormDef_2 R x) (n : ℕ) :
    ringHomComplexNormDef_2 (R ^ n) (x ^ n) :=
  ⟨h.1.pow n, fun σ => by
    rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.2 σ) n⟩

private theorem card_sum_mem_of_finset_lem_4 {ι : Type} (s : Finset ι) {R : ℝ} {x : ι → K}
    (h : ∀ i ∈ s, ringHomComplexNormDef_2 R (x i)) : ringHomComplexNormDef_2 (s.card * R) (∑ i ∈ s, x i) :=
  ⟨IsIntegral.sum _ fun i hi => (h i hi).1, fun σ => by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul s _ R fun i hi => (h i hi).2 σ⟩

private theorem aux_lem_25608 (n : ℕ) : ringHomComplexNormDef_2 (n : ℝ) (n : K) :=
  ⟨by exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ))), fun σ => by simp⟩

private theorem coeff_le_lem_14 (L r j t : ℕ) :
    ∃ a : ℕ, a ≤ (L + r) ^ j ∧ ((C (L : K) * X + C (r : K)) ^ j).coeff t = (a : K) := by
  have hm : ((C (L : K) * X + C (r : K)) ^ j) =
      ((C L * X + C r : ℕ[X]) ^ j).map (Nat.castRingHom K) := by simp
  refine ⟨((C L * X + C r : ℕ[X]) ^ j).coeff t, ?_, by rw [hm, coeff_map]; rfl⟩
  have he : ((C L * X + C r : ℕ[X]) ^ j).eval 1 = (L + r) ^ j := by simp
  rw [← he, eval_eq_sum, Polynomial.sum_def]
  by_cases ht : t ∈ ((C L * X + C r : ℕ[X]) ^ j).support
  · simpa using Finset.single_le_sum (f := fun n => ((C L * X + C r : ℕ[X]) ^ j).coeff n * 1 ^ n)
      (fun _ _ => Nat.zero_le _) ht
  · rw [notMem_support_iff.1 ht]; exact Nat.zero_le _
end

theorem aux_lem_16504 : numberFieldPolyCoeffDef_8 := by
  classical
  intro K _ _ N M L R n α P hn hinj aux_sym_8036 hα hd hc hL h_step_12634 r hr
  let lin : K[X] := C (L : K) * X + C (r : K)
  let G : K → K[X] := fun b => ∑ i ∈ Finset.univ.filter (fun i => α i ^ L = b), C (α i ^ r) * (P i).comp lin
  let S : Finset K := (Finset.univ.image fun i => α i ^ L).filter fun b => G b ≠ 0
  let e := S.equivFin.symm
  have hS : ∀ s, (∃ i, α i ^ L = e s) ∧ G (e s) ≠ 0 := fun s => by
    have := Finset.mem_filter.1 (e s).2
    exact ⟨by simpa using this.1, this.2⟩
  have hM : (1 : ℝ) ≤ M + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
  refine ⟨S.card, fun s => e s, fun s => G (e s), ?_, ⟨?_, ?_⟩, fun s => (hS s).2, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · intro s; obtain ⟨i, hi⟩ := (hS s).1; simp only [← hi]; exact pow_ne_zero _ (aux_sym_8036 i)
  · intro s t hst m hm h
    obtain ⟨i, hi⟩ := (hS s).1
    obtain ⟨j, hj⟩ := (hS t).1
    simp only [← hi, ← hj, ← div_pow, ← pow_mul] at h
    have := h_step_12634 _ ⟨_, Nat.mul_pos hL hm, h⟩
    rw [div_pow, hi, hj, div_eq_one_iff_eq (by rw [← hj]; exact pow_ne_zero _ (aux_sym_8036 j))] at this
    exact hst (e.injective (Subtype.ext this))
  · intro s
    obtain ⟨i, -⟩ := (hS s).1
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hd i)
    have : (G (e s)).natDegree ≤ N - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans
        (natDegree_comp_le.trans ?_)
      have h1 : lin.natDegree ≤ 1 := natDegree_linear_le
      have := hd i
      calc _ ≤ (P i).natDegree * 1 := Nat.mul_le_mul_left _ h1
        _ ≤ _ := by omega
    change (G (e s)).natDegree < N
    omega
  · intro s; obtain ⟨i, hi⟩ := (hS s).1
    simp only [← hi]; push_cast; exact aux_lem_21390 (hα i) L
  · intro s t
    simp only [G, finsetSum_coeff]
    have h_step_12338 : ∀ i, ringHomComplexNormDef_2 ((M + 1 : ℝ) ^ L * (N * (R * (2 * L) ^ N)))
        ((C (α i ^ r) * (P i).comp lin).coeff t) := by
      intro i
      rw [coeff_C_mul]
      refine aux_lem_21408 (by positivity) (aux_lem_14782 (aux_lem_21390 (hα i) r) (pow_le_pow_right₀ hM hr.le)) ?_
      rw [comp, eval₂_eq_sum_range' _ (hd i), finsetSum_coeff]
      have := card_sum_mem_of_finset_lem_4 (Finset.range N) (R := R * (2 * L) ^ N)
        (x := fun j => (C ((P i).coeff j) * lin ^ j).coeff t) (fun j hj => by
          rw [coeff_C_mul]
          refine aux_lem_21408 (by positivity) (hc i j) ?_
          obtain ⟨a, ha, ha'⟩ := coeff_le_lem_14 (K := K) L r j t
          rw [ha']
          refine aux_lem_14782 (aux_lem_25608 a) ?_
          have : a ≤ (2 * L) ^ N := ha.trans ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (Finset.mem_range.1 hj).le))
          exact_mod_cast this)
      simpa using this
    refine aux_lem_14782 (card_sum_mem_of_finset_lem_4 _ fun i _ => h_step_12338 i) ?_
    have hcard : (((Finset.univ.filter (fun i => α i ^ L = e s)).card : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simpa using hn)
    unfold auxDef_1790
    push_cast
    calc _ ≤ (N : ℝ) * ((M + 1 : ℝ) ^ L * (N * (R * (2 * L) ^ N))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  · intro m
    unfold expPolySum_2
    rw [Equiv.sum_comp e (fun b : S => (G b).eval (m : K) * (b : K) ^ m),
      Finset.sum_coe_sort S (fun b => (G b).eval (m : K) * b ^ m),
      Finset.sum_filter_of_ne (p := fun b => G b ≠ 0) (fun b _ h h0 => h (by rw [h0]; simp)),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image fun i => α i ^ L)
        (g := fun i => α i ^ L) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [G, eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.1 hi).2]
    simp [lin, eval_comp, pow_add, pow_mul]
    ring

end aux_sym_5167.AuxNs191.AuxNs380
