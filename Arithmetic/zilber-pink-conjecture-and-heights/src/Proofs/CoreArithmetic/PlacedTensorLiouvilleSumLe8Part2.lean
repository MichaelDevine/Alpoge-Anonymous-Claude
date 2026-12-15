module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCombinatoricsGraphIffPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTransferPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs3494Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace CoreArithmeticNs414

noncomputable def sum_le_lem_8 (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem abs_le_lem_658 (T : (∀ v, Y v) → ℚ) : 0 ≤ sum_le_lem_8 T :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_lem_2458 (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ sum_le_lem_8 T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem exp_le_lem_192 (n : ℕ) (T : (∀ v, Y v) → ℚ) : sum_le_lem_8 (tensorPower n T) = sum_le_lem_8 T ^ n := by
  simp only [sum_le_lem_8, tensorPower, Rat.cast_prod, abs_prod, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem exp_card_le_lem_20 (n : ℕ) (T : (∀ v, Y v) → ℚ) : sum_le_lem_8 (tensorPower n T) ≤ Real.exp (sum_le_lem_8 T * n) :=
  (exp_le_lem_192 n T).le.trans (exp_le_of_log_prime_lem (abs_le_lem_658 T) n)

theorem card_eq_lem_40 (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def disjointDef (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem core_arithmetic_eq_lem_20848 (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    tensorPower l (tensorPower m T) z = tensorPower (l * m) T fun v => disjointDef l m _ (z v) := by
  simp only [tensorPower]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [disjointDef]

theorem core_arithmetic_exists_lem_1370 (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v)
      (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, tensorPower (l * m + r) S x =
        tensorPower r S (fun v => g₀ v (x v)) * tensorPower l (tensorPower m S) fun v => g₁ v (x v) := by
  refine ⟨fun _ x i => x (Fin.natAdd (l * m) i),
    fun _ x i j => x (Fin.castAdd r (finProdFinEquiv (i, j))), fun x => ?_⟩
  simp only [tensorPower, Fin.prod_univ_add]
  refine (mul_comm _ _).trans (congrArg (_ * ·) ?_)
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]

theorem core_arithmetic_eq_lem_1244 (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ)
    (z : ∀ v, Fin n → X v × Y v) :
    tensorPower n (tensorKronecker S T) z =
      tensorKronecker (tensorPower n S) (tensorPower n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [tensorPower, tensorKronecker, prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

theorem core_arithmetic_prop_lem_2364 {A : Type} [DecidableEq A] (n : ℕ) :
    tensorPower n (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) = core_arithmetic_prop_lem_1934 (A := Fin n → A) univ := by
  funext z
  simp only [tensorPower, core_arithmetic_prop_lem_1934, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end CoreArithmeticNs414

open CoreArithmeticNs414

variable {O : TensorLiouvilleNs156} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

theorem TensorLiouvilleNs62.mono {θ acc acc' : ℝ} {J : ℕ} (h : TensorLiouvilleNs62 θ acc J S T)
    (ha : acc ≤ acc') :
    TensorLiouvilleNs62 θ acc' J S T :=
  h.imp fun _ ⟨e, W, hx⟩ => ⟨e, W, fun x => (hx x).trans ha⟩

theorem CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_8 (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      TensorLiouvilleNs44 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (tensorPower n S) (tensorPower n T)) :
    CoreArithmeticNs2010 O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with val_fld_128
  have h0 : 0 < η' := by positivity
  obtain ⟨n₀, hn₀, hh⟩ :=
    (TensorLiouvilleNs156.CoreArithmeticNs3494.exp_le_lem_188 (h η' h0) one_le_two).core_arithmetic_eq_lem_264 (O.core_arithmetic_le_lem_5686 ((9 + 4 / η' ^ 2) / η'))
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨⟨h2C, hA⟩, hl⟩ := hh C hC n hn
  obtain ⟨a, ha, hd⟩ := convex_measure_eq_lem_3700 h0 hC (by linarith) hl
  obtain ⟨J, matrix_eq_zero_lem_168, hap⟩ := (hA θ).card_le_lem_240 (hT.tensorPower n) a
  refine ⟨J, matrix_eq_zero_lem_168.trans ?_, hap.mono ?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.cast_nonneg ha _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, val_fld_128]
    congr 1
    field_simp
    push_cast
    ring
  · simp only [neg_mul]
    linarith [exp_le_lem_278 (a := 2 * C * n) (b := C * n) (by nlinarith) le_rfl]

theorem CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_10 (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.CoreArithmeticNs3494 fun C n => ∀ θ : ℝ,
      TensorLiouvilleNs44 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower n S) (tensorPower n T)) :
    CoreArithmeticNs2010 O S T :=
  CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_8 hT fun η hη =>
    ((h η hη).core_arithmetic_eq_lem_264 (TensorLiouvilleNs156.core_arithmetic_le_lem_5686 O (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
      (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (exp_le_lem_484 hη hn.2))

theorem CoreArithmeticNs2010.approx (h : CoreArithmeticNs2010 O S T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      TensorLiouvilleNs44 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower n S) (tensorPower n T) := by
  exact ⟨sum_le_lem_8 T, abs_le_lem_658 T, fun η hη => TensorLiouvilleNs156.CoreArithmeticNs3494.mono (h η hη) fun _ _ n hn θ =>
    let ⟨_, matrix_eq_zero_lem_168, hA⟩ := hn θ
    (hA.card_abs_sum_le_lem_20 (Real.one_le_exp (mul_nonneg (abs_le_lem_658 T) n.cast_nonneg))
      (exp_card_le_lem_20 n T)).mono le_rfl matrix_eq_zero_lem_168 le_rfl⟩

end PlacedTensorLiouville
