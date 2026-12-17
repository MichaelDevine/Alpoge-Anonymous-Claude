import Proofs.IntermediateField.IntermediateFieldMvpolyComplexLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs6
import Proofs.MvPolynomial.MvpolyPolyFinsetEq6
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly130

section

namespace aux_sym_4781.aux_sym_8528.AuxNs3049

open MvPolynomial IntermediateField AuxNs6562

section Constants

theorem mvpoly_lem_218 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) :
    aux_sym_270 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, (aux_sym_4781.mvpoly_lem_55 c).trans_le h⟩

theorem le_of_mvpoly_lem_30 {X a : ℕ} {σ : Type} {c : ℤ}
    (h : aux_sym_270 X a (C c : MvPolynomial σ ℤ)) : c.natAbs ≤ X ^ a :=
  (aux_sym_4781.mvpoly_lem_55 c).symm.trans_le h.2

end Constants

section h_step_26727

variable (h_step_52281 : auxDef_4380) {X s : ℕ} (hX : 2 ≤ X)
include h_step_52281 hX

private theorem finset_sum_lem_14 {a : ℕ} (f : ℕ → auxDef_9537 s) :
    ∀ n : ℕ, (∀ k < n, AuxNs211 X a (f k)) → AuxNs211 X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using aux_lem_13898 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    simpa using aux_lem_25441 h_step_52281 hX
      (finset_sum_lem_14 f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)

end h_step_26727

theorem alg_hom_lem_35 {s : ℕ} (P : mvpolyDef_89 s) :
    ((ringHomDef P : auxDef_9537 s) : auxDef_5737 s) =
      algebraMap (localizationDef_13 s) (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem ring_hom_complex_eq_of_poly_lem (h_step_52281 : auxDef_4380) {X β n s : ℕ} (hX : 2 ≤ X)
    (q : Polynomial (mvpolyDef_89 s)) (hq : AuxNs6277 X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ)
    (hh : h₀.natAbs ≤ X ^ β) (τ : auxDef_9537 s) (hτ : AuxNs211 X β τ) :
    ∃ z : auxDef_9537 s, AuxNs211 X ((n + 1) * β + (n + 1)) z ∧
      (z : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(τ : auxDef_5737 s)⟯ ∧
      ∀ (χ : auxDef_9537 s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp ringHomDef) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), ringHomDef (q.coeff k) * (h₀ : auxDef_9537 s) ^ (n - k) * τ ^ k,
    ?_, ?_, ?_⟩
  · refine finset_sum_lem_14 h_step_52281 hX _ (n + 1) fun k hk => ?_
    refine aux_lem_21221 h_step_52281 hX (aux_lem_9339 h_step_52281 hX (aux_lem_9339 h_step_52281 hX (aux_lem_26649 h_step_52281 hX (hq.2 k))
      (aux_lem_144 h_step_52281 hX (aux_lem_342 h₀ hh) (n - k))) (aux_lem_144 h_step_52281 hX hτ k)) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    ring
  · have hP (P : mvpolyDef_89 s) : ((ringHomDef P : auxDef_9537 s) : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(τ : auxDef_5737 s)⟯ := by
      rw [alg_hom_lem_35]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (intCast_mem _ _) _))
      (pow_mem (mem_adjoin_simple_self _ _) _)
  · intro χ c hc
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_intCast, hc, RingHom.comp_apply, mul_pow,
      ← pow_sub_mul_pow (h₀ : ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring

theorem intermediate_field_finrank_le_of_poly_lem {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω)
    (hq : q.Monic) (hn : q.natDegree ≤ n) (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, aux_sym_6094⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, aux_sym_6094, by rwa [← Polynomial.aeval_def]⟩
  have aux_sym_8921 : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y aux_sym_6094.ne_zero hp0)
    omega
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hint
  have : Module.Free K K⟮y⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F K⟮y⟯ := Module.Finite.trans K _
  refine ⟨K⟮y⟯.restrictScalars F, fun x hx => K⟮y⟯.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K y, inferInstanceAs (FiniteDimensional F K⟮y⟯), ?_⟩
  calc Module.finrank F (K⟮y⟯.restrictScalars F)
      = Module.finrank F K * Module.finrank K K⟮y⟯ := (Module.finrank_mul_finrank F K K⟮y⟯).symm
    _ ≤ Module.finrank F K * n := by
      rw [adjoin.finrank hint]
      exact Nat.mul_le_mul_left _ aux_sym_8921

section AuxNs972

variable {s r : ℕ} (e : Fin s → ℕ)

def matrixDef_287 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim
    (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def matrixDef_325 : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1)
      fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem eq_of_matrix_lem_328 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (i : Fin s) (l : n) :
    (matrixDef_287 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [matrixDef_287, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem of_matrix_lem_80 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (j : Fin (r + 1)) (l : n) :
    (matrixDef_287 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [matrixDef_287, Matrix.mul_apply, Pi.single_apply]

theorem aux_eq_lem_2151 : matrixDef_287 (r := r) e * matrixDef_325 (r := r) e = 1 := by
  ext (i | j) l
  · rw [eq_of_matrix_lem_328]
    simp [matrixDef_325, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [of_matrix_lem_80]
    cases j using Fin.cases <;> simp [matrixDef_325, Matrix.one_apply, Pi.single_apply, eq_comm]

def auxDef_4346 (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem aux_eq_lem_2504 : matrixDef_325 (r := r) e * matrixDef_287 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (auxDef_4346 s r).symm).mp (aux_eq_lem_2151 e)

theorem eq_of_matrix_lem_215 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (i : Fin s) :
    (M * matrixDef_325 (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [matrixDef_325, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem sum_of_matrix_lem_7 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) :
    (M * matrixDef_325 (r := r) e) l (Sum.inr 0) =
      M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [matrixDef_325, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem eq_of_matrix_lem_393 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) (j : Fin r) : (M * matrixDef_325 (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [matrixDef_325, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end AuxNs972

end aux_sym_4781.aux_sym_8528.AuxNs3049
