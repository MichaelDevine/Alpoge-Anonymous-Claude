import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace aux_sym_8266.aux_sym_6392.AuxNs1963

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A MvPolynomial

noncomputable section

abbrev aux_sym_3135 : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def aux_sym_6084 (i : Fin 4) : aux_sym_3135 := X (Sum.inl (Fin.castAdd 4 i))

def aux_sym_3897 (i : Fin 4) : aux_sym_3135 := X (Sum.inl (Fin.natAdd 4 i))

def aux_sym_1291 (j : Fin 9) : aux_sym_3135 := X (Sum.inr j)

def aux_sym_3866 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def aux_sym_7616 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def aux_sym_403 (i : Fin 4) : aux_sym_3135 := C 3 * aux_sym_6084 i ^ 2 + C 2 * aux_sym_1291 (aux_sym_3866 i) * aux_sym_6084 i + aux_sym_1291 (aux_sym_7616 i)

def aux_sym_5989 (i : Fin 4) : Derivation ℤ aux_sym_3135 aux_sym_3135 :=
  (C 2 * aux_sym_3897 i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + aux_sym_403 i • pderiv (Sum.inl (Fin.natAdd 4 i))

def derivationSumDef_10 (v : Fin 4 → ℤ) : Derivation ℤ aux_sym_3135 aux_sym_3135 := ∑ i, v i • aux_sym_5989 i

def aux_sym_4076 {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : aux_sym_3135 →ₐ[ℤ] aux_sym_7951 :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (aux_sym_7047 l1 r j))))

lemma aux_ne_lem_95 (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma aux_ne_lem_114 (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => aux_ne_lem_95 j i h.symm


section Gen

variable {l : ℂ} {Λ : AuxNs420 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma aux_eq_lem_13524 : Λ.aux_sym_3081 3 = Λ.aux_sym_3081 2 := by simp [AuxNs420.aux_sym_3081, AuxNs420.aux_sym_7739]

lemma poly_aeval_lem_11 (H : AuxNs327 Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (aux_sym_1878 i) (Polynomial.derivative (Λ.aux_sym_3081 i)) =
      C 3 * aux_sym_1878 i ^ 2 + C 2 * C (ι (aux_sym_7047 l1 r (aux_sym_3866 i))) * aux_sym_1878 i + C (ι (aux_sym_7047 l1 r (aux_sym_7616 i))) := by
  have aux_sym_3145 : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.aux_sym_3081 j = aux_sym_8266.f l := by
    intro j hj
    have : Λ.aux_sym_7739 j = Λ.L1 := by simp [AuxNs420.aux_sym_7739, hj]
    simp only [AuxNs420.aux_sym_3081, this, Λ.aux_sym_10249]
  have hf : ∀ j, Polynomial.aeval (aux_sym_1878 j) (Polynomial.derivative (aux_sym_8266.f l)) =
      C 3 * aux_sym_1878 j ^ 2 + C 2 * C (-(1 + l)) * aux_sym_1878 j + C l := by
    intro j
    simp only [aux_sym_8266.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (aux_sym_1878 j) (Polynomial.derivative (Λ.aux_sym_3081 2)) =
      C 3 * aux_sym_1878 j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * aux_sym_1878 j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, aux_sym_3145 0 (by decide), hf]
    simp [aux_sym_3866, aux_sym_7616, aux_sym_7047, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, aux_sym_3145 1 (by decide), hf]
    simp [aux_sym_3866, aux_sym_7616, aux_sym_7047, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [aux_sym_3866, aux_sym_7616, aux_sym_7047]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, aux_eq_lem_13524, hg]
    simp [aux_sym_3866, aux_sym_7616, aux_sym_7047]

end Gen

lemma sum_eq_of_derivation_finset_lem_15 {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section h_step_48319

variable {l : ℂ} {Λ : AuxNs420 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma aux_eq_lem_8799 (v : Fin 4 → ℤ) (i : Fin 4) : derivationSumDef_10 v (aux_sym_6084 i) = C (v i) * (C 2 * aux_sym_3897 i) := by
  fin_cases i <;> simp [derivationSumDef_10, aux_sym_5989, aux_sym_6084, sum_eq_of_derivation_finset_lem_15, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma aux_eq_lem_9381 (v : Fin 4 → ℤ) (i : Fin 4) : derivationSumDef_10 v (aux_sym_3897 i) = C (v i) * aux_sym_403 i := by
  fin_cases i <;> simp [derivationSumDef_10, aux_sym_5989, aux_sym_3897, sum_eq_of_derivation_finset_lem_15, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma aux_eq_zero_lem_1284 (v : Fin 4 → ℤ) (j : Fin 9) : derivationSumDef_10 v (aux_sym_1291 j) = 0 := by
  simp [derivationSumDef_10, aux_sym_5989, aux_sym_1291, sum_eq_of_derivation_finset_lem_15, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma eq_of_complex_lem_814 (w : Fin 4 → ℂ) (i : Fin 4) : Λ.aux_sym_3308 w (aux_sym_1878 i) = w i • (2 * aux_sym_5721 i) := by
  fin_cases i <;> simp [AuxNs420.aux_sym_3308, AuxNs420.aux_sym_2286, aux_sym_1878, sum_eq_of_derivation_finset_lem_15, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma poly_aeval_eq_of_complex_lem_7 (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_3308 w (aux_sym_5721 i) = w i • Polynomial.aeval (aux_sym_1878 i) (Polynomial.derivative (Λ.aux_sym_3081 i)) := by
  fin_cases i <;> simp [AuxNs420.aux_sym_3308, AuxNs420.aux_sym_2286, aux_sym_5721, sum_eq_of_derivation_finset_lem_15, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma aux_lem_13682 (w : Fin 4 → ℂ) (c : ℂ) : Λ.aux_sym_3308 w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end h_step_48319

section complexDef_562

variable {l : ℂ} {Λ : AuxNs420 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma complex_eq_lem_161 (a : ℤ) : ((a : aux_sym_7951)) = C (a : ℂ) := (map_intCast (C : ℂ →+* aux_sym_7951) a).symm

omit [NumberField K1] in
lemma aux_eq_lem_1050 (k : Fin 8) : aux_sym_4076 ι l1 r (X (Sum.inl k)) = X k := by simp [aux_sym_4076]

omit [NumberField K1] in
lemma aux_eq_lem_15545 (j : Fin 9) : aux_sym_4076 ι l1 r (X (Sum.inr j)) = C (ι (aux_sym_7047 l1 r j)) := by simp [aux_sym_4076]

lemma aux_sym_8825 (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma complex_eq_lem_708 (a : ℤ) : aux_sym_4076 ι l1 r (C a) = C (a : ℂ) := by
  rw [aux_sym_4076, aeval_C, eq_intCast, complex_eq_lem_161]

lemma complex_eq_lem_108 (H : AuxNs327 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    aux_sym_4076 ι l1 r (derivationSumDef_10 v (X s)) = Λ.aux_sym_3308 (fun i => (v i : ℂ)) (aux_sym_4076 ι l1 r (X s)) := by
  rcases s with k | j
  · rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change aux_sym_4076 ι l1 r (derivationSumDef_10 v (aux_sym_6084 i)) = Λ.aux_sym_3308 _ (aux_sym_4076 ι l1 r (aux_sym_6084 i))
      have hx : aux_sym_4076 ι l1 r (aux_sym_6084 i) = aux_sym_1878 i := by simp [aux_sym_4076, aux_sym_6084, aux_sym_1878]
      rw [aux_eq_lem_8799, hx, eq_of_complex_lem_814]
      simp [aux_sym_4076, aux_sym_3897, aux_sym_5721, smul_eq_C_mul, complex_eq_lem_708]
    · change aux_sym_4076 ι l1 r (derivationSumDef_10 v (aux_sym_3897 i)) = Λ.aux_sym_3308 _ (aux_sym_4076 ι l1 r (aux_sym_3897 i))
      have hy : aux_sym_4076 ι l1 r (aux_sym_3897 i) = aux_sym_5721 i := by simp [aux_sym_4076, aux_sym_3897, aux_sym_5721]
      rw [aux_eq_lem_9381, hy, poly_aeval_eq_of_complex_lem_7, poly_aeval_lem_11 H]
      simp [aux_sym_4076, aux_sym_403, aux_sym_6084, aux_sym_1291, aux_sym_1878, smul_eq_C_mul, complex_eq_lem_708, map_ofNat]
      ring
  · change aux_sym_4076 ι l1 r (derivationSumDef_10 v (aux_sym_1291 j)) = Λ.aux_sym_3308 _ (aux_sym_4076 ι l1 r (aux_sym_1291 j))
    have hz : aux_sym_4076 ι l1 r (aux_sym_1291 j) = C (ι (aux_sym_7047 l1 r j)) := by simp [aux_sym_4076, aux_sym_1291]
    rw [aux_eq_zero_lem_1284, map_zero, hz, aux_lem_13682]

lemma complex_eq_lem_532 (H : AuxNs327 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : aux_sym_3135) :
    aux_sym_4076 ι l1 r (derivationSumDef_10 v P) = Λ.aux_sym_3308 (fun i => (v i : ℂ)) (aux_sym_4076 ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : aux_sym_3135) = algebraMap ℤ aux_sym_3135 a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, complex_eq_lem_708, aux_lem_13682]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, complex_eq_lem_108 H v s]

lemma complex_eq_lem_31 (H : AuxNs327 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : aux_sym_3135) :
    aux_sym_4076 ι l1 r ((⇑(derivationSumDef_10 v))^[k] P) = (⇑(Λ.aux_sym_3308 (fun i => (v i : ℂ))))^[k] (aux_sym_4076 ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', complex_eq_lem_532 H, ih]

def auxDef_3839 : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma mvpoly_complex_eq_lem_26 (F : MvPolynomial (Fin 4) ℤ) :
    aux_sym_4076 ι l1 r (rename auxDef_3839 F) = mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [complex_eq_lem_708, mvpolyAlgHomComplexDef_14]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, auxDef_3839, aux_eq_lem_1050]
    simp [mvpolyAlgHomComplexDef_14]

lemma aeval_eq_lem_164 (P : aux_sym_3135) :
    aeval Λ.aux_decl_421 (aux_sym_4076 ι l1 r P) = aeval (Sum.elim Λ.aux_decl_421 (fun j => ι (aux_sym_7047 l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [complex_eq_lem_708]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [aux_eq_lem_1050, aeval_X, aeval_X]; rfl
    · rw [aux_eq_lem_15545, aeval_C, aeval_X]; rfl

end complexDef_562

section AuxNs6656

variable {l : ℂ} {Λ : AuxNs420 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma eq_zero_of_complex_lem_63 (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma weierstrass_eq_zero_of_complex_lem_3 (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (aux_sym_1134 L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [eq_zero_of_complex_lem_63 L w hw] at h
  simp only [aux_sym_1134, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma aux_mem_lem_1843 (i : Fin 4) : Λ.complexDef_473 i ∈ (Λ.aux_sym_7739 i).lattice ∧ Λ.complexDef_473 i / 2 ∉ (Λ.aux_sym_7739 i).lattice := by
  fin_cases i <;>
    simp [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma aux_eq_zero_lem_99 (i : Fin 4) : Λ.aux_decl_421 (Fin.natAdd 4 i) = 0 := by
  simp only [AuxNs420.aux_decl_421, AuxNs420.aux_sym_18, Fin.addCases_right, AuxNs420.complexDef_3]
  rw [eq_zero_of_complex_lem_63 _ _ (aux_mem_lem_1843 i).1, zero_div]

lemma eval_eq_zero_lem_14 (i : Fin 4) : (Λ.aux_sym_3081 i).eval (Λ.aux_decl_421 (Fin.castAdd 4 i)) = 0 := by
  simp only [AuxNs420.aux_decl_421, AuxNs420.aux_sym_18, Fin.addCases_left, AuxNs420.aux_decl_281, AuxNs420.aux_sym_3081]
  exact weierstrass_eq_zero_of_complex_lem_3 _ _ _ (aux_mem_lem_1843 i).1 (aux_mem_lem_1843 i).2

def auxDef_13952 (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma mvpoly_aeval_eq_lem_126 (H : AuxNs327 Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, auxDef_13952 s ∧ Λ.aux_decl_421 (Fin.castAdd 4 i) = ι (aeval (aux_sym_7047 l1 r) s) := by
  have hr := eval_eq_zero_lem_14 (Λ := Λ) i
  set x := Λ.aux_decl_421 (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.aux_sym_3081 i = aux_sym_8266.f l := by
      have : Λ.aux_sym_7739 i = Λ.L1 := by simp [AuxNs420.aux_sym_7739, hi]
      simp only [AuxNs420.aux_sym_3081, this, Λ.aux_sym_10249]
    rw [hf] at hr
    simp only [aux_sym_8266.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, aux_sym_7047]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, aux_sym_7047, H.hl]⟩
  · have hf : Λ.aux_sym_3081 i = Λ.aux_sym_3081 2 := by
      have h1 : Λ.aux_sym_7739 i = Λ.L2 := by simp [AuxNs420.aux_sym_7739, hi]
      have h2 : Λ.aux_sym_7739 2 = Λ.L2 := by simp [AuxNs420.aux_sym_7739]
      simp only [AuxNs420.aux_sym_3081, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, aux_sym_7047]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, aux_sym_7047]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, aux_sym_7047]⟩

end AuxNs6656

section h_step_5592

variable {l : ℂ} {Λ : AuxNs420 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def aux_sym_6534 (Λ : AuxNs420 l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma complex_lem_164 (a : ℕ) : Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416 = fun i => ((aux_sym_6534 Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [AuxNs420.aux_sym_3055, AuxNs420.aux_sym_2416, AuxNs420.aux_sym_3725, aux_sym_6534]

lemma aeval_eq_of_mvpoly_lem_121 {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem aux_eq_lem_12113 (H : AuxNs327 Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, auxDef_13952 (lam s)) ∧
      aux_sym_9676 Λ F a k = ι (aeval (aux_sym_7047 l1 r) (bind₁ lam ((⇑(derivationSumDef_10 (aux_sym_6534 Λ a)))^[k] (rename auxDef_3839 F)))) := by
  choose aux_sym_10991 aux_sym_9291 aux_sym_1515 using mvpoly_aeval_eq_lem_126 H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases aux_sym_10991 (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.aux_decl_421 (fun j => ι (aux_sym_7047 l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (aux_sym_7047 l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [aux_sym_1515 i, aeval_eq_of_mvpoly_lem_121]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact aux_eq_zero_lem_99 i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases aux_sym_8825 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact aux_sym_9291 i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold aux_sym_9676
    rw [complex_lem_164, ← mvpoly_complex_eq_lem_26 (ι := ι) (l1 := l1) (r := r), ← complex_eq_lem_31 H, aeval_eq_lem_164, aeval_eq_of_mvpoly_lem_121,
      aeval_bind₁]
    have e : Sum.elim Λ.aux_decl_421 (fun j => ι (aux_sym_7047 l1 r j)) =
        fun s => aeval (fun j => ι (aux_sym_7047 l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end h_step_5592

end

end aux_sym_8266.aux_sym_6392.AuxNs1963
