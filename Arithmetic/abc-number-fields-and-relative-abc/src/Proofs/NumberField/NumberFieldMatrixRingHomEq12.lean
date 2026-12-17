import Proofs.NumberField.NumberFieldNnreal10

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4018

theorem matrix_lem_51 (K : Type) [CommRing K] :
    aux_sym_9362 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem aux_ne_lem_227 (A : AuxStruct6) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.AuxNs457 U) (h' : A.AuxNs457 U') :
    A.B.matrixEnnrealNnrealDef_2 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U') (AuxStruct26.AuxNs457.aux_sym_6126 h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem matrix_lem_135 (A : AuxStruct6) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.matrixEnnrealNnrealDef_2 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U') =
      (A.B.pl P).T.rel (A.B.aux_sym_2528 P (U ⊔ U')) (A.B.aux_sym_2528 P U ⊔ A.B.aux_sym_2528 P U') := by
  rw [AuxNs4244.matrixEnnrealNnrealDef_2, matrix_lem_51, AuxStruct26.Sub.matrix_eq_lem_72, A.B.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72]
  simp only [AuxStruct26.Sub.aux_lem_78]

theorem aux_lem_23932 (A : AuxStruct6) (P : A.aux_sym_7730) (U U' : A.M.Sub Unit) :
    AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊔ U')) (A.aux_sym_27 P U ⊔ A.aux_sym_27 P U') =
      ((A.aux_sym_81 P).M.rel (A.aux_sym_27 P (U ⊔ U')) (A.aux_sym_27 P U ⊔ A.aux_sym_27 P U')).toReal := by
  have le : A.aux_sym_27 P U ⊔ A.aux_sym_27 P U' ≤ A.aux_sym_27 P (U ⊔ U') := (A.aux_sym_27 P).mono.le_map_sup U U'
  rw [aux_sym_3844.aux_eq_lem_3923 le, aux_sym_3844.aux_eq_lem_7888 le]

theorem aux_lem_15217 (A : AuxStruct6) (P : A.aux_sym_7730) (U U' : A.M.Sub Unit) :
    AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊓ U')) (A.aux_sym_27 P U ⊓ A.aux_sym_27 P U') =
      AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊔ U')) (A.aux_sym_27 P U ⊔ A.aux_sym_27 P U') := by
  have le₁ : A.aux_sym_27 P U ⊔ A.aux_sym_27 P U' ≤ A.aux_sym_27 P (U ⊔ U') := (A.aux_sym_27 P).mono.le_map_sup U U'
  have le₂ : A.aux_sym_27 P (U ⊓ U') ≤ A.aux_sym_27 P U ⊓ A.aux_sym_27 P U' := (A.aux_sym_27 P).mono.map_inf_le U U'
  rw [AuxStruct315.aux_eq_lem_10867, aux_sym_3844.aux_eq_lem_3923 le₁, aux_sym_3844.aux_eq_lem_3923 le₂]
  have above := AuxStruct315.aux_sym_4634 U U'
  have below := AuxStruct315.aux_sym_4634 (A.aux_sym_27 P U) (A.aux_sym_27 P U')
  simp only [aux_sym_3844.aux_eq_lem_4150, A.aux_sym_9838] at above below ⊢
  linarith

theorem aux_lem_504 (A : AuxStruct6) {U U' : A.M.Sub Unit} (h : A.AuxNs457 U) (h' : A.AuxNs457 U') (P : Nat.Primes)
    (s : Finset (A.AuxStruct4 →+* AuxNs265 P)) :
    ∑ τ ∈ s, AuxStruct315.aux_decl_247 (A.aux_sym_27 ⟨P, τ⟩ (U ⊔ U')) (A.aux_sym_27 ⟨P, τ⟩ U ⊔ A.aux_sym_27 ⟨P, τ⟩ U') ≤ A.dim * A.B.auxDef_9267 P U U' := by
  have bound := A.B.aux_sym_8319 P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U')
  have fin := aux_ne_lem_227 A P h h'
  rw [← AuxNs4244.matrixEnnrealNnrealDef_2] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => aux_sym_3844.aux_ne_lem_71 _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    matrix_lem_135] at real
  simp only [matrix_lem_51, AuxStruct26.Sub.matrix_eq_lem_72, A.B.aux_sym_1430, AuxStruct26.Sub.aux_lem_78] at real
  rw [Finset.sum_congr rfl fun τ _ => aux_lem_23932 A ⟨P, τ⟩ U U']
  exact real

end AuxNs4018

open AuxNs4018 in
theorem aux_lem_28872 : AuxNs4018 := by
  intro A U U' h h'
  have sup : A.AuxNs1162 (fun P => AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊔ U')) (A.aux_sym_27 P U ⊔ A.aux_sym_27 P U')) (fun ℓ => A.B.auxDef_9267 ℓ U U') :=
    ⟨fun P => by simp only [aux_lem_23932]; exact ENNReal.toReal_nonneg, aux_lem_504 A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [aux_lem_15217] using sup

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
