import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.MatrixLinear.CMvpolyPoly182

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
namespace MixedShimuraBounds.PolynomialRingsNs882
open PureShimuraBounds PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open OptimalSubvarieties.C (matrix_linear_eq_lem_3008)
variable {κ κ₂ ι : Type} {n n' m m' m₂ Z : ℕ}

theorem mono_eq_lem_66 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem mvpoly_poly_coeff_ne_zero_lem {π₁ : κ₂ → κ} {π₂ : κ₂ → ι} {a a' : κ → ℂ} {b b' : ι → ℂ} {u : ι} (mvpoly_poly_ideal_mem_lem_34 : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
    (h : ConvexMeasureNs1122 (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : ConvexMeasureNs1122 a a' := by
  obtain ⟨s, -, e⟩ := matrix_linear_eq_lem_3008 h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact matrix_linear_eq_lem_3008 ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem sum_le_lem_438 {α : Type} [MatrixLinearNs44 ℂ α] {S S' : α → Prop} (h : IsArtinGaloisEqPred1512 Z S) (l : Z ≤ n) (e : ∀ w, S' w ↔ S w) : IsArtinGaloisEqPred1512 n S' :=
  P.matrix_linear_eq_lem_5486 (fun _ _ _ _ q k => (e _).2 (h _ _ _ _ q ((e _).1 k))) l
variable (z : ContainsSpecialLinear Z)
include z
theorem sum_eq_lem_42 (l : n ≤ Z) {a b : Fin n → ℂ} (u : ∀ i, PolynomialRingsNs410 Z (a i)) (v : ∀ i, PolynomialRingsNs410 Z (b i)) : PolynomialRingsNs410 (A 1 Z) (∑ i, a i * b i) :=
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) n 0 := ⟨l⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) a 0 := ⟨fun i => u i.1⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) b 0 := ⟨fun i => v i.1⟩
  have := K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 z) 99 (b := ∑ i, a i * b i)
  polynomial_rings_le_lem_1476 (this ()) (polynomial_rings_le_lem_248 z 99)
theorem IsSubmoduleMatrixMatrixIffPred (l : n ≤ Z) {b : ι → Fin n → ℂ} {t : ι → ℂ} {s : Fin n → ℂ} (u : ∀ p i, PolynomialRingsNs410 Z (b p i)) (v : ∀ p, PolynomialRingsNs410 Z (t p))
    (h : ∀ x, (∀ p, ∑ i, x i * b p i = t p) ↔ x = s) (i) : PolynomialRingsNs410 (A 4 Z) (s i) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) n 0 := ⟨l⟩
  have : ∀ p, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (b p) 0 := fun p => ⟨fun i => u p i.1⟩
  have : ∀ p, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (t p) 0 := fun p => ⟨fun _ => v p⟩
  have d : IsArtinGaloisEqPred1512 (A 1 Z) fun x : Unit × (Fin n → ℂ) => ∀ p, ∑ i, x.2 i * b p i = t p := polynomial_rings_prop_of_abs_lem_6 z
  have c : diff_deriv_eq_lem ℂ (Fin n → ℂ) ≤ A 1 Z := polynomial_rings_le_of_abs_lem_2 z _
  have r : ArtinGaloisNs2632 ℂ (A 2 (A 1 Z)) () s := ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit _ _ ((coreArithmeticDef_2880 z).abs_lt_lem_418 1) (Nat.zero_le _) c _ d () () s ((h s).2 rfl)).2
    ((Set.countable_singleton s).mono fun x e => (h x).1 e)).1
  rw [mono_eq_lem_66] at r
  have q : IsArtinGaloisEqPred1018 ℂ (A 1 (A 3 Z)) s := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit _ _ ((coreArithmeticDef_2880 z).abs_lt_lem_418 3) (Nat.zero_le _) (c.trans (MixedShimuraBounds.core_arithmetic_le_lem_4240 (by omega) Z)) _ _ (·.elim) r
  rw [mono_eq_lem_66] at q
  exact q (i, ())
theorem core_arithmetic_exists_of_card_lem_4 [Fintype κ] [Fintype κ₂] (π₁ π₂ : κ₂ → κ) (α : Fin n → κ → ℕ) (α' : Fin n' → κ → ℕ) {S : (κ₂ × Fin m₂ → ℂ) → Prop}
    {G : (Fin m₂ → ℂ) × (Fin m → ℂ) → Prop} {G' : (Fin m₂ → ℂ) × (Fin m' → ℂ) → Prop}
    (l : Fintype.card κ ≤ Z ∧ Fintype.card κ₂ ≤ Z ∧ n ≤ Z ∧ n' ≤ Z ∧ m ≤ Z ∧ m' ≤ Z ∧ m₂ ≤ Z) (a : ∀ i k, α i k ≤ Z) (a' : ∀ i k, α' i k ≤ Z)
    (s : IsArtinGaloisEqPred1512 Z S) (g : IsArtinGaloisEqPred1512 Z G) (g' : IsArtinGaloisEqPred1512 Z G') : IsArtinGaloisEqPred1512 (A 1 Z) fun w : (Fin n × Fin m → ℂ) × (Fin n' × Fin m' → ℂ) =>
      ∃ (c c' : κ → ℂ) (η : Fin m₂ → ℂ) (t : Fin m → ℂ) (t' : Fin m' → ℂ), S (fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧ G (η, t) ∧ G' (η, t') ∧
        (∀ i, w.1 i = (∏ k, c k ^ α i.1 k) * t i.2) ∧ ∀ i, w.2 i = (∏ k, c' k ^ α' i.1 k) * t' i.2 := by
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338, core_arithmetic_le_lem_4034, core_arithmetic_le_lem_1406⟩ := l
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (Fintype.card κ) 0 := ⟨l1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (Fintype.card κ₂) 0 := ⟨sqrtNormIntegralDef⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) n 0 := ⟨core_arithmetic_le_lem_1308⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) n' 0 := ⟨core_arithmetic_le_lem_2090⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) m 0 := ⟨core_arithmetic_le_lem_6338⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) m' 0 := ⟨core_arithmetic_le_lem_4034⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) m₂ 0 := ⟨core_arithmetic_le_lem_1406⟩
  have : ∀ i k, CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (α i k) 0 := fun i k => ⟨a i k⟩
  have : ∀ i k, CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (α' i k) 0 := fun i k => ⟨a' i k⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 z) s).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 z) g).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 z) g').comp
  exact polynomial_rings_prop_of_abs_lem_6 z
theorem card_le_lem_444 {g r M : ℕ} (a : g ≤ Z) (b : r ≤ Z) (c : M ≤ Z) : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ A 1 Z :=
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) g 0 := ⟨a⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) r 0 := ⟨b⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) M 0 := ⟨c⟩
  (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (Fintype.card_option.trans_le (Nat.succ_le_succ
    ((Fintype.card_subtype_le _).trans_eq (by simp)))) (by simp)).trans (polynomial_rings_le_of_abs_lem_2 z ((r * r + 1) * M ^ (g + g))))

end MixedShimuraBounds.PolynomialRingsNs882
