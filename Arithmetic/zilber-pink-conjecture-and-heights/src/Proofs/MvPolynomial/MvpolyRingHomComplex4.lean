module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private def auxDef_9848 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) :
    auxDef_9213 m ≃ auxDef_9213 (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem aux_eq_lem_11075 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (s : auxDef_9213 m) :
    auxDef_8973 (auxDef_9848 σ m s) = σ (auxDef_8973 s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem aux_eq_lem_11420 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (s : auxDef_9213 m) :
    (auxDef_9848 σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem aux_eq_lem_14400 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ)
    (n : auxDef_9213 m → Fin g → ℤ) (s : auxDef_9213 m) :
    auxDef_12507 (n ∘ (auxDef_9848 σ m).symm) (auxDef_9848 σ m s) = auxDef_12507 n s := by
  funext j
  simp [auxDef_12507, aux_eq_lem_11075, hσ]

private theorem aux_eq_lem_4441 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ)
    (n : auxDef_9213 m → Fin g → ℤ) :
    matrixSumDef_12 (n ∘ (auxDef_9848 σ m).symm) = matrixSumDef_12 n := by
  unfold matrixSumDef_12
  exact (Fintype.sum_equiv (auxDef_9848 σ m) _ _ fun s => by
    rw [aux_eq_lem_14400 σ hσ]).symm

private theorem aux_eq_lem_4273 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ)
    (n : auxDef_9213 m → Fin g → ℤ) :
    sumDef_227 (n ∘ (auxDef_9848 σ m).symm) = sumDef_227 n := by
  unfold sumDef_227
  exact (Fintype.sum_equiv (auxDef_9848 σ m) _ _ fun s => by
    rw [aux_eq_lem_14400 σ hσ, aux_eq_lem_11420]).symm

private theorem sum_eq_lem_680 (hM : 0 < M)
    {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ} (n : auxDef_9213 m → Fin g → ℤ) :
    complexExpSumDef_4 n = complexExpDef_8 M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((auxDef_8973 s).1 j : ℕ) : ℤ)) * (((auxDef_8973 s).2 j : ℕ) : ℤ)) := by
  have aux_sym_7333 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [complexExpSumDef_4, complexExpDef_8, ← Complex.exp_int_mul]
  congr 1
  simp only [auxDef_12507, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem complex_exp_of_ring_hom_lem (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complexExpDef_8 M 1) = complexExpDef_8 M k) (t : ℤ) :
    φ (complexExpDef_8 M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, complexExpDef_8, Complex.exp_int_mul]

private theorem complex_lem_51 (M k a b r d : ℕ) (t : ℤ) (aux_sym_7333 : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem complex_exp_eq_of_ring_hom_lem (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complexExpDef_8 M 1) = complexExpDef_8 M k)
    {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ} (n : auxDef_9213 m → Fin g → ℤ) :
    φ (complexExpSumDef_4 n) = (∏ s : auxDef_9213 m, complexExpSumDef_5 M k (auxDef_8973 s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, auxDef_12507 n s j *
        ((k * ((auxDef_8973 s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have aux_sym_7333 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [sum_eq_lem_680 hM, complex_exp_of_ring_hom_lem φ k hφ]
  simp only [complexExpSumDef_5, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((auxDef_8973 s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [auxDef_12507, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact complex_lem_51 M k _ _ _ _ _ aux_sym_7333 (Nat.mod_add_div _ _)

private theorem prod_mem_lem_29 (k : ℕ)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (complexExpSumDef_5 M k) (complexExpSumDef_5 M k) x ^ m x =
      ∏ s : auxDef_9213 m, complexExpSumDef_5 M k (auxDef_8973 s) := by
  rw [Fintype.prod_sigma]
  simp only [auxDef_8973, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem aux_lem_32180 (g M : ℕ) (hM : 0 < M) : matrixRingHomCoprimeDef_2 g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := auxDef_9848 σ m
  let E : (auxDef_9213 m → Fin g → ℤ) ≃
      (auxDef_9213 (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have h_step_2547 : Finite {n : auxDef_9213 m → Fin g → ℤ //
      matrixSumDef_12 n = A ∧ sumDef_227 n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : auxDef_9213 m → Fin g → ℤ //
      matrixSumDef_12 n = A ∧ sumDef_227 n = v}
  have hcoeff : matrixComplexSumDef_21 (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : auxDef_9213 m → Fin g → ℤ // matrixSumDef_12 n = A ∧ sumDef_227 n = v},
        complexExpSumDef_4 (E n.1) := by
    have key : ∀ n, (matrixSumDef_12 n = A ∧ sumDef_227 n = v) ↔
        (matrixSumDef_12 (E n) = A ∧ sumDef_227 (E n) = v) := fun n => by
      rw [hE, aux_eq_lem_4441 σ hσ1, aux_eq_lem_4273 σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : auxDef_9213
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // matrixSumDef_12 n' = A ∧
        sumDef_227 n' = v} => complexExpSumDef_4 n'.1).symm
  rw [hcoeff, matrixComplexSumDef_21, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    prod_mem_lem_29]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [complex_exp_eq_of_ring_hom_lem hM φ k hφ, hE, complexExpSumDef_4]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, aux_eq_lem_14400 σ hσ1, aux_eq_lem_11075, hσ, auxDef_13416]

end aux_sym_5167.aux_sym_6953
