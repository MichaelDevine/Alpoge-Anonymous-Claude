module
public import Proofs.Prime.PrimeEnnrealNnrealEq4
public import Proofs.Ideal.IdealRingHomPrime

@[expose] public section

noncomputable section

open scoped NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs6869

variable {P : Nat.Primes} {M : aux_sym_3844.{0} (aux_sym_7243 P)} (j : ℕ)

theorem aux_sym_4288 {ξ : AuxNs4528 (primeDef_6 P) M} (hξ : ξ.AuxNs1207) :
    ((AuxNs4528.aux_decl_111 (Λ := primeDef_6 P) (M := M))^[j] ξ).AuxNs1207 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact aux_lem_7058 (K := aux_sym_7243 P) (p := (P : ℕ)) j hξ

theorem aux_sym_347 (ξ : AuxNs4528 (primeDef_6 P) M) (s : OnePoint (aux_sym_7243 P)) :
    ((AuxNs4528.aux_decl_111 (Λ := primeDef_6 P) (M := M))^[j] ξ).aux_sym_347 s = ξ.aux_sym_347 ((primeDef_6 P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact aux_eq_lem_13029 (K := aux_sym_7243 P) (p := (P : ℕ)) j ξ s

theorem aux_sym_4301 (ξ : AuxNs4528 (primeDef_6 P) M) : aux_sym_2804 ((AuxNs4528.aux_decl_111 (Λ := primeDef_6 P) (M := M))^[j] ξ) = aux_sym_2804 ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact aux_eq_lem_16220 (K := aux_sym_7243 P) (p := (P : ℕ)) j ξ

theorem aux_eq_lem_7964 (ξ : AuxNs4528 (primeDef_6 P) M) (y : M.F) :
    aux_sym_6129 ((AuxNs4528.aux_decl_111 (Λ := primeDef_6 P) (M := M))^[j] ξ) (AuxNs4528.aux_sym_2745 (primeDef_6 P) y) = aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 (primeDef_6 P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact aux_eq_lem_15898 (K := aux_sym_7243 P) (p := (P : ℕ)) j ξ y

theorem aux_sym_9200 (ξ : AuxNs4528 (primeDef_6 P) M) (s : OnePoint (aux_sym_7243 P)) (z : M.F) (r : ℝ≥0) :
    AuxNs4528.aux_sym_281 s (r • z) ((AuxNs4528.aux_decl_111 (Λ := primeDef_6 P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * AuxNs4528.aux_sym_281 ((primeDef_6 P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := nnreal_lem_38 (K := aux_sym_7243 P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [aux_eq_lem_8050] at h
  exact h

theorem aux_lem_32589 : (primeDef_6 P).up j ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := aux_eq_lem_2871 (K := aux_sym_7243 P) (p := (P : ℕ)) j (0 : aux_sym_7243 P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem aux_eq_lem_13926 (a : aux_sym_7243 P) :
    (primeDef_6 P).up j (a : OnePoint (aux_sym_7243 P)) = ((a ^ ((P : ℕ) ^ j) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact aux_eq_lem_2871 (K := aux_sym_7243 P) (p := (P : ℕ)) j a

theorem aux_eq_lem_219 : (primeDef_6 P).up j (OnePoint.infty : OnePoint (aux_sym_7243 P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact aux_eq_lem_11389 (K := aux_sym_7243 P) (p := (P : ℕ)) j

theorem aux_sym_7060 {ξ : AuxNs4528 (primeDef_6 P) M} (hξ : ξ.AuxNs1207) :
    ((AuxNs4528.aux_decl_111 (Λ := primeDef_6 P) (M := M))^[j] ξ).aux_sym_92 = (P : ℝ) ^ j * ξ.aux_sym_92 := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := aux_lem_3952 (K := aux_sym_7243 P) (p := (P : ℕ)) j hξ
  rw [aux_eq_lem_8050] at h
  exact h

end aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs
