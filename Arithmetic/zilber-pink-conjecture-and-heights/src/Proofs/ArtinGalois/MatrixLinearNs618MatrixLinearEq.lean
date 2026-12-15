import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.CoreArithmetic.KArtinGaloisIff
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs618
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4)
open MatrixLinearNs806 (matrix_norm_iff_of_prime_lem artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2)
open MatrixLinearNs806.ArtinGaloisNs1886 (core_arithmetic_eq_lem_20128)
open CoreArithmeticNs1734.K (complex_analytic_iff_lem_66 core_arithmetic_eq_lem_13728 core_arithmetic_eq_lem_21856 core_arithmetic_eq_lem_25606 core_arithmetic_iff_lem_334 core_arithmetic_le_lem_6248 core_arithmetic_exists_lem_1384)
variable {D : PolynomialRingsNs280} {n d M N Q p j : ℕ} {α β β' : CoreArithmeticNs1920 D.n ℚ} {γ δ : matrixLinearDef_768 D.n} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {V : ValuationSubring ℂ} {v : CoreArithmeticNs226 p}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem matrix_linear_eq_of_prime_val_lem_2 (h : IsPrimeValExistsPred4 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : IsPrimeValExistsPred4 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem matrix_linear_eq_lem_8618 (k : ∀ p V, P p V) : IsPrimeValExistsPred4 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem matrix_linear_eq_lem_4194 (h : IsPrimeValExistsPred4 P) (k : IsPrimeValExistsPred4 Q) : IsPrimeValExistsPred4 fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem matrix_linear_eq_lem_12162 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, IsPrimeValExistsPred4 (P i)) : IsPrimeValExistsPred4 fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
end
theorem tensor_liouville_prop_lem_2 (l : V.valuation p < 1) (c : d.Coprime p) : V.valuation d = 1 := by
  refine ((V.valuation_le_one_iff _).2 (natCast_mem V d)).eq_of_not_lt fun k => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have i : ∀ (a : ℤ) (x : ℂ), V.valuation x < 1 → V.valuation (a * x) < 1 := fun a x h => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a))).trans_lt h
  have := V.valuation.map_add_lt (i a _ k) (i b _ l)
  rw [show (a * d + b * p : ℂ) = 1 by exact_mod_cast e, map_one] at this
  exact lt_irrefl _ this
theorem coeff_mem_of_mvpoly_poly_lem {u x : ℂ} (h : V.valuation u = 1) (a : u * x ∈ V) : x ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff] at a
theorem coprime_mem_lem (h : 0 < d) : IsPrimeValExistsPred4 fun p _ => d.Coprime p := ⟨d, h, fun _ a b _ _ => (a.coprime_iff_not_dvd.2 b).symm⟩
theorem matrix_linear_mem_lem_436 {c : ℂ} (h : IsAlgebraic ℚ c) : IsPrimeValExistsPred4 fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine matrix_linear_eq_of_prime_val_lem_2 (coprime_mem_lem (Int.natAbs_pos.2 d0)) fun p V _ l a => coeff_mem_of_mvpoly_poly_lem (tensor_liouville_prop_lem_2 l a) ?_
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul d.sign).tower_top (A := V))
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at e
  exact e ▸ w.2
theorem core_arithmetic_mem_lem_1012 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : MatrixLinearNs774 M γ.1 1 := (core_arithmetic_iff_lem_334.1 h).2
theorem core_arithmetic_exists_lem_1084 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (c : MatrixLinearNs774 M γ.1 1) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 h).1, c⟩
theorem abs_sum_mem_lem_20 {n : ℕ} {A : CoreArithmeticNs1920 n ℤ} (c : MatrixLinearNs774 M A 1) (e : ℕ) : MatrixLinearNs774 M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact artin_galois_eq_lem_6518
  | succ e a => simpa [pow_succ] using matrix_dvd_lem_12 a c
theorem card_sum_le_lem_134 {n : ℕ} (a : M ∈ IsSumEqZeroPred4 n p) (b : N ∈ IsSumEqZeroPred4 n p) : M * N ∈ IsSumEqZeroPred4 n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem core_arithmetic_lt_lem_556 {n : ℕ} (a : M ∈ IsSumEqZeroPred4 n p) (j : ℕ) : M ^ j ∈ IsSumEqZeroPred4 n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem card_prod_zmod_mem_lem (n : ℕ) (h : 0 < Q) : IsPrimeValExistsPred4 fun p _ => Q ∈ IsSumEqZeroPred4 n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem nat_deg_exists_lem {n : ℕ} (hp : p.Prime) (a : M ∈ IsSumEqZeroPred4 n p) {A B : CoreArithmeticNs1920 n ℤ} (c : MatrixLinearNs774 M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ MatrixLinearNs774 M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) c)
    have c' := matrix_norm_iff_of_prime_lem.1 (core_arithmetic_eq_lem_21510 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have matrix_linear_eq_lem_9940 : MatrixLinearNs774 l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := matrix_norm_iff_of_prime_lem.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => abs_sum_mem_lem_20 (core_arithmetic_eq_lem_21510 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : CoreArithmeticNs1920 n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact abs_sum_mem_lem_20 matrix_linear_eq_lem_9940 e i j)
        (by rw [pow_mul]; exact abs_sum_mem_lem_20 e2 _ i j)
section
variable {C : D.LinearRecurrenceNs6} {σ : ℂ ≃+* ℂ} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ}
theorem core_arithmetic_exists_lem_754 (m : C.SchemesCurvesNs244 σ y y' u) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : C.SchemesCurvesNs244 σ y (arithmeticAction γ y') fun N => γ.1 * u N := ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u m).2.2.1 γ h).1
theorem core_arithmetic_exists_lem_518 {z : IsPolynomialRingsEqPred490 D.n ℝ} (m : C.SchemesCurvesNs244 σ y y' u) (m' : C.SchemesCurvesNs244 σ y z u') :
    ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, z = arithmeticAction β y' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u' N) (β.1 * u N) := by
  simpa using (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u m).2.1 1 (one_mem _) z u' ((WittSubspaceNs26.core_arithmetic_eq_lem_248 y).symm ▸ m')
theorem core_arithmetic_eq_lem_6782 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.SchemesCurvesNs244 σ y y' u) (c : MatrixLinearNs774 M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (core_arithmetic_eq_lem_20128 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem core_arithmetic_exists_lem_942 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs774 M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (core_arithmetic_eq_lem_6782 p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using core_arithmetic_exists_lem_754 m (core_arithmetic_le_lem_6248 d a), by simpa using matrix_dvd_lem_12 (core_arithmetic_mem_lem_1012 a) c⟩
end
theorem matrix_linear_eq_zero_lem_1428 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (c2 : F.ArtinGaloisNs674) : CombinatoricsGraphNs560 := fun D C c M cm p d => by
  let S : Set ℂ := {C.ζ 3, C.ζ M} ∪ .range fun q : _ × _ => C.θ M c q.1 / C.θ M c q.2
  have := ((Set.toFinite _).union (Set.finite_range _) : S.Finite).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ h => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨q, rfl⟩)
    exacts [(C.base 3 three_pos dvd_rfl).2.isIntegral, (C.base M p d).2.isIntegral,
      (mem_algebraicClosure_iff.1 (MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C p d cm _ _)).isIntegral]
  replace h := fun a m => h a (IntermediateField.subset_adjoin ℚ S m)
  obtain ⟨u, m, k⟩ := core_arithmetic_exists_lem_942 p d (h _ (.inl (.inr rfl))) cm.1 fun i j => h _ (.inr ⟨(i, j), rfl⟩)
  refine ⟨h _ (.inl (.inl rfl)), ⟨u, m⟩, fun u' m' => core_arithmetic_dvd_lem_168 ?_ k⟩
  obtain ⟨β, a, b, e⟩ := core_arithmetic_exists_lem_518 m m'
  simpa [MatrixLinearNs826.MatrixLinearNs2068.ncard_supp_eq_zero_of_lin_indep_lem c2 a cm.1 b.symm] using e M p

def CoreArithmeticNs1746 (V : ValuationSubring ℂ) (r : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ w ∈ V, z = r * w}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, h, rfl⟩; exact ⟨_, neg_mem h, (mul_neg _ _).symm⟩
abbrev coeff_sum_mem_lem_80 : CoreArithmeticNs1920 n ℚ →+* CoreArithmeticNs1920 n ℂ := (Rat.castHom ℂ).mapMatrix
abbrev core_arithmetic_eq_lem_5790 : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n ℚ := (Int.castRingHom ℚ).mapMatrix
def submoduleZmodDef_2 : matrixLinearDef_768 n →* CoreArithmeticNs1920 n ℚ := (core_arithmetic_eq_lem_5790 (n := n)).toMonoidHom.comp (Units.coeHom _)
section
variable {r a z : ℂ} {A : CoreArithmeticNs1920 n ℂ} {x : IsPolynomialRingsEqPred490 n ℂ}
theorem witt_subspace_ne_zero_lem_262 (h : a ∈ V) (k : z ∈ CoreArithmeticNs1746 V r) : a * z ∈ CoreArithmeticNs1746 V r := let ⟨_, b, e⟩ := k; ⟨_, mul_mem h b, by rw [e, mul_left_comm]⟩
theorem artin_galois_mem_lem_178 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ CoreArithmeticNs1746 V r) (i) : (A *ᵥ x) i ∈ CoreArithmeticNs1746 V r :=
  sum_mem (t := .univ) fun j _ => witt_subspace_ne_zero_lem_262 (h i j) (k j)
theorem artin_galois_mem_lem_394 (h : ∀ i k, A i k ∈ CoreArithmeticNs1746 V r) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ CoreArithmeticNs1746 V r :=
  sum_mem (t := .univ) (f := fun j => A i j * x j) fun j _ => mul_comm (x j) _ ▸ witt_subspace_ne_zero_lem_262 (k j) (h i j)
theorem artin_galois_mem_lem_1150 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ V :=
  sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)
theorem artin_galois_mem_lem_632 (A : CoreArithmeticNs1920 n ℤ) (i k) : coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 A) i k ∈ V := by simp
theorem artin_galois_mem_lem_350 {A B : CoreArithmeticNs1920 n ℤ} (c : MatrixLinearNs774 N A B) (i k) : (coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 A) - coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 B)) i k ∈ CoreArithmeticNs1746 V N :=
  let ⟨w, e⟩ := c i k; ⟨w, intCast_mem V w, by simpa using congrArg (Int.cast : ℤ → ℂ) e⟩
theorem core_arithmetic_eq_of_det_lem_16 {G : Type} [Group G] (f : G →* CoreArithmeticNs1920 n ℚ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
theorem matrix_linear_eq_lem_11738 (α : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (α *ᵥ x)) = coeff_sum_mem_lem_80 α *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) := funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct]
end
def MatrixLinearNs650 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0
def IsArtinGaloisIffPred112 (V : ValuationSubring ℂ) (β : CoreArithmeticNs1920 D.n ℚ) : Prop := ∀ x, (∀ i, x i ∈ V) → MatrixLinearNs650 D x → ∀ i, (coeff_sum_mem_lem_80 β *ᵥ x) i ∈ V
variable {x : IsPolynomialRingsEqPred490 D.n ℂ}
theorem combinatorics_graph_iff_lem_384 : MatrixLinearNs2764 v D j α β ↔ ∀ x, (∀ i, x i ∈ v.V) → MatrixLinearNs650 D x → ∀ i, (coeff_sum_mem_lem_80 α *ᵥ x - coeff_sum_mem_lem_80 β *ᵥ x) i ∈ CoreArithmeticNs1746 v.V (p ^ j : ℕ) := by
  simp only [← sub_mulVec, ← map_sub, Nat.cast_pow]; rfl
theorem artin_galois_iff_lem_202 : MatrixLinearNs2764 v D j α 1 ↔ ∀ x, (∀ i, x i ∈ v.V) → MatrixLinearNs650 D x → ∀ i, (coeff_sum_mem_lem_80 α *ᵥ x - x) i ∈ CoreArithmeticNs1746 v.V (p ^ j : ℕ) := by
  simp only [combinatorics_graph_iff_lem_384, map_one, one_mulVec]
theorem artin_galois_eq_lem_768 {A B : CoreArithmeticNs1920 D.n ℤ} (c : MatrixLinearNs774 (p ^ j) A B) : MatrixLinearNs2764 v D j (core_arithmetic_eq_lem_5790 A) (core_arithmetic_eq_lem_5790 B) :=
  combinatorics_graph_iff_lem_384.2 fun x a _ => sub_mulVec (coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 A)) _ x ▸ artin_galois_mem_lem_394 (artin_galois_mem_lem_350 c) a
theorem core_arithmetic_eq_of_matrix_lem_304 (h : L.MatrixLinearNs2814 D.L α) : L.MatrixLinearNs2814 D.L (coeff_sum_mem_lem_80 α) := fun y => by
  have e : ∀ x, coeff_sum_mem_lem_80 (ad D.L ℚ x) = ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sum_mem_lem_2116, L.sum_mem_lem_2116, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg coeff_sum_mem_lem_80 (h (Pi.single i 1))
  rw [map_mul, map_mul, e, e, matrix_linear_eq_lem_11738, show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (Pi.single i 1)) = Pi.single i 1 from funext fun k => by
    by_cases c : k = i <;> simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, c]] at this
  rw [mulVec_smul, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc, this]
theorem artin_galois_exists_lem_996 (h : α * β = 1) (x : IsPolynomialRingsEqPred490 D.n ℂ) : coeff_sum_mem_lem_80 α *ᵥ coeff_sum_mem_lem_80 β *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, h, map_one, one_mulVec]
theorem artin_galois_eq_lem_4190 (h : ArtinGaloisNs3002 D D d α) (c : MatrixLinearNs650 D x) : MatrixLinearNs650 D (coeff_sum_mem_lem_80 α *ᵥ x) := fun y u => by
  have t : coeff_sum_mem_lem_80 α⁻¹ *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 α⁻¹ y) := funext fun i => by simp [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_10, mulVec, dotProduct]
  rw [PolynomialRingsNs280.artinGaloisDef_152, ← artin_galois_exists_lem_996 (core_arithmetic_eq_lem_13728 h) (mvpoly_poly_eq_lem_10 y), ← (core_arithmetic_eq_of_matrix_lem_304 h.2.1.1).matrix_linear_le_of_matrix_lem_2, t]
  exact (congrArg _ (c _ ((core_arithmetic_eq_lem_25606 h).2.1.2 y u))).trans (mulVec_zero _)
theorem artin_galois_iff_lem_752 {a : IsPolynomialRingsEqPred490 D.n ℚ} : MatrixLinearNs650 D (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) ↔ ∀ y ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D y a := forall₂_congr fun y _ => by
  rw [PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_400, ← L.matrix_linear_eq_of_matrix_lem_1158, MatrixLinearNs806.CoreArithmeticNs3214, funext_iff, funext_iff]; simp [mvpoly_poly_eq_lem_10]
theorem coprime_eq_lem_20 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ArtinGaloisNs3002 D D 1 (submoduleZmodDef_2 γ) := CoreArithmeticNs1734.K.matrix_linear_mem_lem_924 h
theorem artin_galois_eq_of_coprime_lem_4 (h : ArtinGaloisNs3002 D D d α) (c : d.Coprime p) : IsArtinGaloisIffPred112 v.V α := fun _ a _ => artin_galois_mem_lem_1150 (fun i k => coeff_mem_of_mvpoly_poly_lem (tensor_liouville_prop_lem_2 v.lt c) (by
  obtain ⟨A, e⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
  have := artin_galois_mem_lem_632 (V := v.V) A i k
  rw [show core_arithmetic_eq_lem_5790 A = _ from e] at this
  simpa using this)) a
theorem card_prop_lem_20 (p0 : p ≠ 0) (h : ArtinGaloisNs3002 D D d β) (k : IsArtinGaloisIffPred112 v.V β) (k' : IsArtinGaloisIffPred112 v.V β⁻¹) (a : ArtinGaloisNs3002 D D N α) (o : MatrixLinearNs2764 v D j α 1) :
    MatrixLinearNs2764 v D j (β⁻¹ * α * β) 1 := artin_galois_iff_lem_202.2 fun x m c i => by
  choose w hw e using artin_galois_iff_lem_202.1 o _ (k x m c) (artin_galois_eq_lem_4190 h c)
  replace e : coeff_sum_mem_lem_80 α *ᵥ coeff_sum_mem_lem_80 β *ᵥ x - coeff_sum_mem_lem_80 β *ᵥ x = ((p ^ j : ℕ) : ℂ) • w := funext e
  refine ⟨_, k' w hw (fun y u => (smul_eq_zero.1 ?_).resolve_left ((Nat.cast_ne_zero (R := ℂ)).2 (pow_ne_zero j p0))) i,
    congrFun (g := ((p ^ j : ℕ) : ℂ) • coeff_sum_mem_lem_80 β⁻¹ *ᵥ w) ?_ i⟩
  · rw [← mulVec_smul, ← e, mulVec_sub, artin_galois_eq_lem_4190 a (artin_galois_eq_lem_4190 h c) y u, artin_galois_eq_lem_4190 h c y u, sub_zero]
  · rw [← mulVec_smul, ← e, mulVec_sub, artin_galois_exists_lem_996 (core_arithmetic_eq_lem_21856 h), map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
def artinGaloisDef_1006 (v : CoreArithmeticNs226 p) (D : PolynomialRingsNs280) (M j : ℕ) : Subgroup (matrixLinearDef_768 D.n) where
  carrier := convex_measure_le_lem_54 v D M j
  mul_mem' {γ δ} a b := ⟨mul_mem a.1 b.1, artin_galois_iff_lem_202.2 fun x m c i => by
    have := add_mem (artin_galois_mem_lem_178 (artin_galois_mem_lem_632 γ.1) (artin_galois_iff_lem_202.1 b.2 x m c) i) (artin_galois_iff_lem_202.1 a.2 x m c i)
    rw [mulVec_sub, mulVec_mulVec, ← map_mul] at this
    exact (congrArg (· ∈ _) ((sub_add_sub_cancel _ _ _).trans (congrArg (fun t => (coeff_sum_mem_lem_80 t *ᵥ x - x) i) (submoduleZmodDef_2.map_mul γ δ).symm))).mp this⟩
  one_mem' := ⟨one_mem _, (map_one core_arithmetic_eq_lem_5790) ▸ artin_galois_eq_lem_768 artin_galois_eq_lem_6518⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, artin_galois_iff_lem_202.2 fun x m c i => by
    have := neg_mem (artin_galois_mem_lem_178 (artin_galois_mem_lem_632 γ⁻¹.1) (artin_galois_iff_lem_202.1 a.2 x m c) i)
    rwa [mulVec_sub, artin_galois_exists_lem_996 (α := core_arithmetic_eq_lem_5790 γ⁻¹.1) (β := matrixMatrixDef_106 γ.1) (L.matrix_linear_eq_lem_8980 γ).2, Pi.sub_apply, neg_sub] at this⟩
theorem polynomial_rings_lt_lem_186 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * p ^ j)) : γ ∈ convex_measure_le_lem_54 v D M j :=
  ⟨core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) h, (map_one core_arithmetic_eq_lem_5790) ▸ artin_galois_eq_lem_768 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) (core_arithmetic_mem_lem_1012 h))⟩
theorem artin_galois_exists_of_coprime_lem_2 (p0 : p ≠ 0) (h : ArtinGaloisNs3002 D D d α) (c : d.Coprime p) (u : δ ∈ convex_measure_le_lem_54 v D (M * d ^ 2) j) :
    ∃ γ ∈ convex_measure_le_lem_54 v D M j, α⁻¹ * submoduleZmodDef_2 δ * α = submoduleZmodDef_2 γ :=
  let ⟨γ, a, e⟩ := core_arithmetic_exists_lem_1384 h u.1
  ⟨γ, ⟨a, (show matrixMatrixDef_106 γ.1 = α⁻¹ * submoduleZmodDef_2 δ * α from e) ▸ card_prop_lem_20 p0 h (artin_galois_eq_of_coprime_lem_4 h c) (artin_galois_eq_of_coprime_lem_4 (core_arithmetic_eq_lem_25606 h) c) (coprime_eq_lem_20 u.1) u.2⟩, e.symm⟩

variable {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {C : D.LinearRecurrenceNs6} {g : T.G} {A : Subgroup T.G} {f : T.R}
def polynomialRingsDef_2 (o : ArtinGaloisNs300 T D) (S : Subgroup (matrixLinearDef_768 D.n)) : Subgroup T.G where
  carrier := {g | ∃ γ ∈ S, o.mat g = submoduleZmodDef_2 γ}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, by rw [map_mul, map_mul, b, d]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, map_one]⟩
  inv_mem' := fun ⟨_, a, b⟩ => ⟨_, inv_mem a, by rw [core_arithmetic_eq_of_det_lem_16, core_arithmetic_eq_of_det_lem_16, b]⟩
theorem artinGaloisDef_1432 (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = submoduleZmodDef_2 γ := by
  rw [is.core_arithmetic_eq_of_matrix_lem_476 g]; simp only [Matrix.one_mul, Matrix.mul_one]; rfl
theorem inj_exists_lem_16 : Function.Injective (submoduleZmodDef_2 : matrixLinearDef_768 n → _) := fun _ _ e => Units.ext (CoreArithmeticNs1734.K.matrix_eq_lem_362 e)
theorem artin_galois_iff_lem_384 (o : ArtinGaloisNs300 T D) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ∃ g, o.mat g = submoduleZmodDef_2 γ := (o.inj.2 _).2 ⟨1, coprime_eq_lem_20 h⟩
theorem polynomial_rings_exists_lem_396 (l : IsMatrixLinearIffPred94 v o M j A) (e : o.mat g = submoduleZmodDef_2 γ) : g ∈ A ↔ γ ∈ convex_measure_le_lem_54 v D M j :=
  (l g).trans ⟨fun ⟨_, a, b⟩ => inj_exists_lem_16 (e.symm.trans b) ▸ a, fun a => ⟨γ, a, e⟩⟩
theorem artin_galois_mem_lem_242 (e : o.mat g = submoduleZmodDef_2 γ) (x : T.X) : o.pr (g • x) = arithmeticAction γ (o.pr x) := by rw [o.eqv, e]; exact CoreArithmeticNs1734.K.core_arithmetic_eq_lem_4192 γ _
theorem core_arithmetic_mem_lem_118 (m : T.MatrixLinearNs1644) (i : m.κ) : m.z i ∈ T.polynomial_rings_exists_lem m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem artin_galois_exists_lem_764 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem sum_exists_lem_6 (op : A ∈ T.Op) (le : A ≤ m.Γ) (h : ∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ g f = f) (x : T.X) : ∃ a ∈ A, g • x = a • x :=
  m.sep A op le x _ fun f r => (congrArg (T.ev (g • x)) (h f r).symm).trans (T.matrix_linear_eq_lem_3452 g f x)
end PureShimura.MatrixLinearNs832.MatrixLinearNs618
