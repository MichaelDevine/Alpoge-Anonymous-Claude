import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLogPart2

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F}
namespace CoreArithmeticNs788

theorem core_arithmetic_le_of_matrix_prime_lem_6 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.convex_measure_le_of_mono_lem (lin_indep_eq_lem ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem core_arithmetic_eq_of_matrix_prime_lem_8 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.tensorPower s X) = (B.pl ℓ).T.tensorPower s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.tensorPower, P.tensorPower, h.e_op, ← CoreArithmeticNs1216.convex_measure_eq_of_matrix_lem_154 (t := lin_indep_eq_lem ω t) (hX := (P.mem X).1 hX)]

end CoreArithmeticNs788

end Arithmetic2.AllDegreesForm

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F}
namespace CoreArithmeticNs2482

private theorem core_arithmetic_le_of_matrix_prime_lem_2 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem matrix_eq_of_prime_lem_18 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrix_eq_fld_2 ℓ (0 : Matrix κ ι ℤ) S
  rw [CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54] at h
  simpa [matrixMatrixDef_262] using h

private theorem sum_le_of_matrix_prime_lem_2 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_eq_of_prime_lem_18]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrix_eq_lem_1298 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = matrixMatrixDef_262 (𝓞 F) (matrixDef_76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matrixMatrixDef_262 (𝓞 F) (matrixDef_76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, matrixDef_76, matrixMatrixDef_262, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem core_arithmetic_le_of_matrix_prime_lem_4 (B : CoreArithmeticNs2482 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sum_le_of_matrix_prime_lem_2 B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sum_le_of_matrix_prime_lem_2 B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrix_eq_lem_1298, B.op_mul, B.op_mul, B.matrix_eq_fld_2, B.matrix_eq_fld_2]
  have artin_galois_le_lem_3434 : (n.pt.1.pow ι).map (matrixDef_76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 (matrixDef_76 ℤ fun _ : Unit => i) n.pt.1
  have mvpoly_poly_supp_mem_lem_114 := (core_arithmetic_le_of_matrix_prime_lem_2 B ℓ _ artin_galois_le_lem_3434).trans (hn (t k i))
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ mvpoly_poly_supp_mem_lem_114).trans ?_
  simpa [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 (matrixDef_76 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end CoreArithmeticNs2482

end Arithmetic2.AllDegreesForm

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F}
namespace CoreArithmeticNs788

theorem core_arithmetic_prop_of_prime_lem_76 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.ConvexMeasureReductionNs2 y) :
    B.IsStable ℓ ((B.pl ℓ).nu_2 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_eq_hyp_2112 := v.prop_fld_572 y.matrix_linear_eq_lem_3254 (FilteredRingGrading.convex_measure_eq_lem_798 hy.1 _)
  change B.op ℓ t (v.val_fld_6074 y.matrix_linear_eq_lem_3254).pt.1 ≤ (v.val_fld_6074 y.matrix_linear_eq_lem_3254).pt.1
  set N := (v.val_fld_6074 y.matrix_linear_eq_lem_3254).pt.1
  have hS : ∀ S, B.op ℓ t (v.IsPolynomialRingsExistsPred102 S) ≤ v.IsPolynomialRingsExistsPred102 S := fun S => by
    rw [← B.prop_fld_2220 ℓ S]
    refine (B.matrix_fld_12 ℓ t S).trans (B.IsPolynomialRingsExistsPred102 ℓ |>.monotone ?_)
    have ht : matrixLinearDef_18 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, matrixLinearDef_18]
    rw [ht]
    exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ S).trans_eq (CoreArithmeticNs170.Sub.matrix_eq_lem S)
  have hC : ∀ S, B.op ℓ t (v.IsPolynomialRingsExistsPred102 S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.matrix_mem_fld_2 _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (y.matrix_linear_eq_lem_3254.step β))) ≤ N := fun β => by
    rw [h.core_arithmetic_eq_of_matrix_prime_lem_8 ℓ t (-β) (v.pure _).1]
    exact ((v.T.submodule_abs_le_lem_32 (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_eq_hyp_2112.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_eq_hyp_2112
  have h2 := (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 (lin_indep_eq_lem ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end CoreArithmeticNs788

end Arithmetic2.AllDegreesForm

end

end
