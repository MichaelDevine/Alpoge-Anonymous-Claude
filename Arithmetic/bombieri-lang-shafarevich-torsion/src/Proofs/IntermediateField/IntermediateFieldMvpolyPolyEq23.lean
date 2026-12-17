module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs
public import Proofs.MvPolynomial.MvpolyPolyLe

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs279
open MvPolynomial IntermediateField

section Constants

theorem mvpoly_lem_55 {σ : Type} (c : ℤ) : mvpolyCoeffSumDef_18 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_18
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem mvpoly_lem_218 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : aux_sym_270 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [mvpoly_lem_55]; exact h⟩

theorem le_of_mvpoly_lem_30 {X a : ℕ} {σ : Type} {c : ℤ} (h : aux_sym_270 X a (C c : MvPolynomial σ ℤ)) :
    c.natAbs ≤ X ^ a := by
  rw [← mvpoly_lem_55 (σ := σ)]; exact h.2

end Constants

section h_step_26727
variable (h_step_52281 : auxDef_4380) {X s : ℕ} (hX : 2 ≤ X)
include h_step_52281 hX

theorem aux_lem_21221 {a b : ℕ} {y : auxDef_9537 s} (hy : AuxNs211 X a y) (hab : a ≤ b) : AuxNs211 X b y :=
  (h_step_52281 s X a b y y hX).1 hy hab

theorem aux_lem_9339 {a b : ℕ} {y y' : auxDef_9537 s} (hy : AuxNs211 X a y) (hy' : AuxNs211 X b y') : AuxNs211 X (a + b) (y * y') :=
  (h_step_52281 s X a b y y' hX).2.2.2.1 hy hy'

theorem aux_lem_25441 {a b : ℕ} {y y' : auxDef_9537 s} (hy : AuxNs211 X a y) (hy' : AuxNs211 X b y') :
    AuxNs211 X (max a b + 1) (y + y') :=
  (h_step_52281 s X a b y y' hX).2.2.1 hy hy'

theorem aux_lem_20114 {b : ℕ} {P : mvpolyDef_89 s} (h : aux_sym_270 X b P) : AuxNs211 X b (ringHomDef P) :=
  (h_step_52281 s X b b 0 0 hX).2.2.2.2.1 P h

theorem aux_lem_13898 (a : ℕ) : AuxNs211 X a (0 : auxDef_9537 s) := by
  have h := aux_lem_20114 h_step_52281 hX (mvpoly_lem_218 (σ := Fin s) (X := X) (a := a) (c := 0) (by simp))
  rwa [map_zero, map_zero] at h

theorem aux_lem_4770 : AuxNs211 X 0 (1 : auxDef_9537 s) := by
  have h := aux_lem_20114 h_step_52281 hX (mvpoly_lem_218 (σ := Fin s) (X := X) (a := 0) (c := 1) (by simp))
  rwa [map_one, map_one] at h

theorem aux_lem_144 {a : ℕ} {y : auxDef_9537 s} (hy : AuxNs211 X a y) : ∀ n : ℕ, AuxNs211 X (n * a) (y ^ n)
  | 0 => by simpa using aux_lem_4770 h_step_52281 hX
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_9339 h_step_52281 hX (aux_lem_144 hy n) hy

theorem finset_sum_lem_14 {a : ℕ} (f : ℕ → auxDef_9537 s) :
    ∀ n : ℕ, (∀ k < n, AuxNs211 X a (f k)) → AuxNs211 X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using aux_lem_13898 h_step_52281 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := finset_sum_lem_14 f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := aux_lem_25441 h_step_52281 hX h1 (h n (Nat.lt_succ_self n))
    rwa [max_eq_left (Nat.le_add_right a n)] at this

end h_step_26727

theorem alg_hom_lem_35 {s : ℕ} (P : mvpolyDef_89 s) :
    ((ringHomDef P : auxDef_9537 s) : auxDef_5737 s) = algebraMap (localizationDef_13 s) (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem ring_hom_complex_eq_of_poly_lem (h_step_52281 : auxDef_4380) {X β n s : ℕ} (hX : 2 ≤ X) (q : Polynomial (mvpolyDef_89 s))
    (hq : AuxNs6277 X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ) (hh : h₀.natAbs ≤ X ^ β) (τ : auxDef_9537 s)
    (hτ : AuxNs211 X β τ) :
    ∃ z : auxDef_9537 s, AuxNs211 X ((n + 1) * β + (n + 1)) z ∧ (z : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(τ : auxDef_5737 s)⟯ ∧
      ∀ (χ : auxDef_9537 s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp ringHomDef) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), ringHomDef (q.coeff k) * ringHomDef (C h₀) ^ (n - k) * τ ^ k, ?_, ?_, ?_⟩
  · refine finset_sum_lem_14 h_step_52281 hX _ (n + 1) fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h1 := aux_lem_20114 h_step_52281 hX (hq.2 k)
    have h2 := aux_lem_144 h_step_52281 hX (aux_lem_20114 h_step_52281 hX (mvpoly_lem_218 (σ := Fin s) hh)) (n - k)
    have h3 := aux_lem_144 h_step_52281 hX hτ k
    refine aux_lem_21221 h_step_52281 hX (aux_lem_9339 h_step_52281 hX (aux_lem_9339 h_step_52281 hX h1 h2) h3) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk']; ring
  · have h_step_48269 : (τ : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(τ : auxDef_5737 s)⟯ := mem_adjoin_simple_self _ _
    have hP : ∀ P : mvpolyDef_89 s, ((ringHomDef P : auxDef_9537 s) : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(τ : auxDef_5737 s)⟯ := fun P => by
      rw [alg_hom_lem_35]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (hP _) _)) (pow_mem h_step_48269 _)
  · intro χ c hc
    have hC : χ (ringHomDef (C h₀)) = h₀ := by simp
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hC, hc, RingHom.comp_apply, mul_pow, ← pow_sub_mul_pow (h₀ : ℂ) hk']
    ring

theorem intermediate_field_finrank_le_of_poly_lem {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)
    [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω) (hq : q.Monic) (hn : q.natDegree ≤ n)
    (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, aux_sym_6094⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, aux_sym_6094, by rw [← Polynomial.aeval_def]; exact hp0⟩
  have aux_sym_8921 : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y aux_sym_6094.ne_zero hp0)
    omega
  have : FiniteDimensional K (adjoin K {y}) := adjoin.finiteDimensional hint
  have : Module.Free K (adjoin K {y}) := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F (adjoin K {y}) := Module.Finite.trans K _
  refine ⟨(adjoin K {y}).restrictScalars F, fun x hx => ?_, mem_adjoin_simple_self K y,
    (inferInstance : FiniteDimensional F (adjoin K {y})), ?_⟩
  · exact (adjoin K {y}).algebraMap_mem ⟨x, hx⟩
  · have h1 : Module.finrank F ((adjoin K {y}).restrictScalars F) =
        Module.finrank F K * Module.finrank K (adjoin K {y}) := by
      rw [Module.finrank_mul_finrank F K (adjoin K {y})]; rfl
    rw [h1, adjoin.finrank hint]
    exact Nat.mul_le_mul_left _ aux_sym_8921

section AuxNs972
variable {s r : ℕ} (e : Fin s → ℕ)

def matrixDef_287 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def matrixDef_325 : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1) fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem eq_of_matrix_lem_328 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (i : Fin s) (l : n) :
    (matrixDef_287 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [matrixDef_287, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem of_matrix_lem_80 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (j : Fin (r + 1))
    (l : n) : (matrixDef_287 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [matrixDef_287, Matrix.mul_apply, Pi.single_apply]

theorem aux_eq_lem_2151 : matrixDef_287 (r := r) e * matrixDef_325 (r := r) e = 1 := by
  ext x y
  rcases x with i | j
  · rw [eq_of_matrix_lem_328]
    simp [matrixDef_325, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [of_matrix_lem_80]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [matrixDef_325, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [matrixDef_325, Matrix.one_apply, Pi.single_apply, eq_comm]

def auxDef_4346 (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem aux_eq_lem_2504 : matrixDef_325 (r := r) e * matrixDef_287 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (auxDef_4346 s r).symm).mp (aux_eq_lem_2151 e)

theorem eq_of_matrix_lem_215 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) (i : Fin s) :
    (M * matrixDef_325 (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [matrixDef_325, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem sum_of_matrix_lem_7 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) :
    (M * matrixDef_325 (r := r) e) l (Sum.inr 0) = M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [matrixDef_325, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem eq_of_matrix_lem_393 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (j : Fin r) : (M * matrixDef_325 (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [matrixDef_325, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end AuxNs972

end aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs279
