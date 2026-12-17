import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly
import Proofs.Derivation.DerivationPolyPowerSeriesEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs4676

open Finset aux_sym_8266.aux_sym_6392.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def auxDef_10168 (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem eq_of_derivation_complex_lem_11 (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem eq_of_derivation_complex_lem_16 (D : Derivation ℂ B B) (k : ℕ) (a b : B) : auxDef_10168 D k (a + b) = auxDef_10168 D k a + auxDef_10168 D k b := by
  simp [auxDef_10168, map_add, smul_add]

theorem sum_eq_of_derivation_complex_lem {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    auxDef_10168 D k (∑ i ∈ s, f i) = ∑ i ∈ s, auxDef_10168 D k (f i) := by
  simp [auxDef_10168, map_sum, smul_sum]

theorem eq_of_derivation_complex_lem_23 (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : auxDef_10168 D k (c • b) = c • auxDef_10168 D k b := by
  simp [auxDef_10168, map_smul, smul_comm c]

theorem complex_lem_349 (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := aux_sym_8266.G.AuxNs2443.aux_lem_32740 (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem sum_eq_of_derivation_complex_lem_4 (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    auxDef_10168 D k (a * b) = ∑ aux_sym_9412 ∈ antidiagonal k, auxDef_10168 D aux_sym_9412.1 a * auxDef_10168 D aux_sym_9412.2 b := by
  unfold auxDef_10168
  rw [← eq_of_derivation_complex_lem_11, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    aux_sym_8266.G.AuxNs2443.sum_mem_of_derivation_lem_3, smul_sum]
  refine sum_congr rfl fun aux_sym_9412 hij => ?_
  obtain ⟨i, j⟩ := aux_sym_9412
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← eq_of_derivation_complex_lem_11, ← eq_of_derivation_complex_lem_11, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    complex_lem_349]
  rfl

def derivationComplexProdDef {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • derivationComplexListDef δ μ b

theorem eq_of_derivation_complex_lem_8 (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : derivationComplexListDef δ μ b = b := rfl

theorem eq_of_derivation_complex_lem_14 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    derivationComplexListDef δ μ b = (⇑(δ 0))^[μ 0] (derivationComplexListDef (fun j => δ j.succ) μ.tail b) := by
  unfold derivationComplexListDef
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem eq_of_derivation_complex_lem_15 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    derivationComplexProdDef δ μ b = auxDef_10168 (δ 0) (μ 0) (derivationComplexProdDef (fun j => δ j.succ) μ.tail b) := by
  unfold derivationComplexProdDef auxDef_10168
  rw [eq_of_derivation_complex_lem_14, eq_of_derivation_complex_lem_11, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem eq_of_derivation_complex_lem_6 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    derivationComplexProdDef δ μ (a + b) = derivationComplexProdDef δ μ a + derivationComplexProdDef δ μ b := by
  induction n with
  | zero => simp [derivationComplexProdDef, eq_of_derivation_complex_lem_8, smul_add]
  | succ n ih => rw [eq_of_derivation_complex_lem_15, eq_of_derivation_complex_lem_15, eq_of_derivation_complex_lem_15, ih, eq_of_derivation_complex_lem_16]

theorem eq_of_derivation_complex_lem_24 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    derivationComplexProdDef δ μ (c • b) = c • derivationComplexProdDef δ μ b := by
  induction n with
  | zero => simp [derivationComplexProdDef, eq_of_derivation_complex_lem_8]
  | succ n ih => rw [eq_of_derivation_complex_lem_15, eq_of_derivation_complex_lem_15, ih, eq_of_derivation_complex_lem_23]

theorem sum_eq_of_derivation_complex_lem_2 {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : derivationComplexProdDef δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, derivationComplexProdDef δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := eq_of_derivation_complex_lem_6 δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, eq_of_derivation_complex_lem_6, ih]

theorem eq_zero_of_derivation_complex_lem_5 (D : Derivation ℂ B B) (k : ℕ) : auxDef_10168 D k (0 : B) = 0 := by
  simp [auxDef_10168]

theorem eq_zero_of_derivation_complex_lem_4 (D : Derivation ℂ B B) (k : ℕ) : auxDef_10168 D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [auxDef_10168]
  · simp only [auxDef_10168, ← eq_of_derivation_complex_lem_11, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [eq_of_derivation_complex_lem_11, map_zero, smul_zero]
    simp

theorem eq_zero_of_derivation_complex_lem_2 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    derivationComplexProdDef δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [derivationComplexProdDef, eq_of_derivation_complex_lem_8, this]
  | succ n ih =>
    rw [eq_of_derivation_complex_lem_15, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, eq_zero_of_derivation_complex_lem_4]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, eq_zero_of_derivation_complex_lem_5, if_neg this]

theorem finsupp_eq_lem_71 {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem aux_eq_lem_13106 {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem sum_eq_of_derivation_complex_lem_3 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    derivationComplexProdDef δ μ (a * b) = ∑ p ∈ antidiagonal μ, derivationComplexProdDef δ p.1 a * derivationComplexProdDef δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [derivationComplexProdDef, eq_of_derivation_complex_lem_8]
  | succ n ih =>
    rw [eq_of_derivation_complex_lem_15, ih, sum_eq_of_derivation_complex_lem]
    simp only [sum_eq_of_derivation_complex_lem_4]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← aux_eq_lem_13106, hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, finsupp_eq_lem_71, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [eq_of_derivation_complex_lem_15, eq_of_derivation_complex_lem_15]

theorem complex_eq_of_ring_hom_lem_20 (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem eq_of_derivation_ring_hom_lem_12 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    derivationRingHomComplexDef δ α b μ = α (derivationComplexProdDef δ μ b) := by
  unfold derivationRingHomComplexDef derivationComplexProdDef
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := complex_eq_of_ring_hom_lem_20 α _ hP (derivationComplexListDef δ μ b)
  push_cast at this
  rw [this]

theorem coeff_eq_of_derivation_ring_hom_lem {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (derivationRingHomComplexDef δ α b) = α (derivationComplexProdDef δ μ b) :=
  eq_of_derivation_ring_hom_lem_12 δ α b μ

def derivationRingHomComplexDef_2 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := derivationRingHomComplexDef δ α
  map_one' := by
    ext μ
    rw [coeff_eq_of_derivation_ring_hom_lem, eq_zero_of_derivation_complex_lem_2, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [coeff_eq_of_derivation_ring_hom_lem, sum_eq_of_derivation_complex_lem_3, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, coeff_eq_of_derivation_ring_hom_lem, coeff_eq_of_derivation_ring_hom_lem]
  map_zero' := by
    ext μ
    have h := eq_of_derivation_complex_lem_6 δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [coeff_eq_of_derivation_ring_hom_lem, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, coeff_eq_of_derivation_ring_hom_lem, coeff_eq_of_derivation_ring_hom_lem, coeff_eq_of_derivation_ring_hom_lem, eq_of_derivation_complex_lem_6, map_add]

end

end aux_sym_8266.aux_sym_6392.AuxNs4676

namespace aux_sym_8266.aux_sym_6392.Z

theorem aux_lem_3228 : aux_sym_8426 := by
  intro B _ _ n δ _ α
  exact ⟨AuxNs4676.derivationRingHomComplexDef_2 δ α, fun _ => rfl⟩

end aux_sym_8266.aux_sym_6392.Z
