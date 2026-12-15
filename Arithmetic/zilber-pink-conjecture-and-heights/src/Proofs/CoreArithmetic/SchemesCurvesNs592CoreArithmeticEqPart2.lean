import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.LinearRecurrence.CoreArithmeticNs2402MultiplicativeSpectrumPoint
import Proofs.MatrixLinear.MatrixLinearNs1352WittSubspaceEq
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
variable {n l p c : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' : CoreArithmeticNs1920 n A}

theorem core_arithmetic_eq_of_prime_lem_112 (hp : p.Prime) (h : c < p) (j : (p : A) ∈ (⊥ : Ideal A).jacobson) : IsUnit (c.factorial : A) := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : A) c.factorial :=
    Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt h)
  have := Ideal.mem_jacobson_bot.1 j (-u)
  rw [show (p : A) * -u + 1 = v * c.factorial by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem polynomial_rings_le_lem_838 {c' : ℕ} (h : c' ≤ c) (u : IsUnit (c.factorial : A)) : IsUnit (c'.factorial : A) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem core_arithmetic_eq_lem_15074 (u : IsUnit (c.factorial : A)) (f : A →+* B) : IsUnit (c.factorial : B) := map_natCast f _ ▸ u.map f
theorem IsAnalyticLtPred (u : IsUnit (c.factorial : A)) : MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring A) := let ⟨b, e⟩ := u.exists_left_inv; ⟨b, trivial, e⟩
theorem matrix_linear_eq_lem_128 (P : MatrixLinearNs1720 p A) : (p : A) ∈ (⊥ : Ideal A).jacobson :=
  haveI := P.2; IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem core_arithmetic_iff_lem_800 : IsArtinGaloisNeZeroPred6 H ⊤ g ↔ MatrixLinearNs34 H.L g := ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩
theorem matrix_exists_lem_160 (a : MatrixLinearNs34 H.L g) (f : A →+* B) : MatrixLinearNs34 H.L (g.map f) := (polynomial_rings_prop_lem_392 (core_arithmetic_iff_lem_800.2 a) f).1
theorem core_arithmetic_iff_lem_672 {S} : g ∈ PolynomialRingsNs1658 H A S ↔ IsMultiplicativeSpectrumPoint H S g := forall₂_congr fun _ _ => not_imp_comm
theorem core_arithmetic_iff_lem_902 {v} : v ∈ MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ ↔ v ⬝ᵥ μ = 0 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem polynomial_rings_mem_lem_516 (γ : MatrixLinearNs1452.ArtinGaloisNs636 H A) (h : g ∈ G H Λ ⊤) : g⁻¹ ∈ G H Λ ⊤ :=
  let ⟨_, a, e, _⟩ := γ.matrix_linear_exists_lem_162 h; inv_eq_right_inv e ▸ a
theorem core_arithmetic_eq_lem_4420 (γ : MatrixLinearNs1452.ArtinGaloisNs636 H A) (h : g ∈ G H Λ ⊤) : IsArtinGaloisNeZeroPred6 H Λ g := ⟨γ.matrix_linear_prop_lem_1686 h, core_arithmetic_iff_lem_672.1 (γ.matrix_linear_le_lem_1216 h).2⟩

structure CoreArithmeticNs1482 (H : ArtinGaloisNs1828 n l) (c : ℕ) : Prop where
  submoduleZmodDef_2 : ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → MatrixLinearNs2206 H R ∧ MatrixLinearNs1452.MatrixLinearNs2.CoreArithmeticNs654 H R
  loc : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (c.factorial : R) → ∀ g : CoreArithmeticNs1920 n R, MatrixLinearNs34 H.L g →
    ∀ (F : Type) [Field F] (f : R →+* F), g.map f ∈ G H ⊤ (⊤ : Subring F) → g ∈ G H ⊤ (⊤ : Subring R)
theorem core_arithmetic_ne_zero_lem_632 (h : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (σ : MatrixLinearNs1452.Std H) : ∃ c, 0 < c ∧ CoreArithmeticNs1482 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, submoduleZmodDef_2⟩ := σ.submoduleZmodDef_2
  refine ⟨c + c', by omega, submoduleZmodDef_2 _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (submoduleZmodDef_2 _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := polynomial_rings_le_lem_838 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (IsAnalyticLtPred v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (IsAnalyticLtPred v) 1).1 (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 γ.two] at hk hk₁
  have t : ∀ {δ : CoreArithmeticNs1920 n ℤ} {g k : CoreArithmeticNs1920 n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (IsAnalyticLtPred (core_arithmetic_eq_lem_15074 v f)) _).1 (matrix_exists_lem_160 a f)).unique
    ⟨d, _, MatrixLinearNs1452.matrix_linear_eq_lem_10742 (γ.map f).two ▸ MatrixLinearNs1452.matrix_surj_le_lem f γ.two hk, t e⟩
    ⟨d₁, _, MatrixLinearNs1452.matrix_linear_eq_lem_10742 (γ.map f).two ▸ mul_mem (MatrixLinearNs1452.matrix_surj_le_lem f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toArtinGaloisNs636.matrix_linear_exists_lem_162 hk₁
  have : g = k' * k := matrix_eq_lem_2352 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem CoreArithmeticNs1482.mono (κ : CoreArithmeticNs1482 H c) {c' : ℕ} (h : c ≤ c') : CoreArithmeticNs1482 H c' :=
  ⟨fun R _ u => κ.submoduleZmodDef_2 R (polynomial_rings_le_lem_838 h u), fun R _ _ u => κ.loc R (polynomial_rings_le_lem_838 h u)⟩
theorem core_arithmetic_eq_of_matrix_lem_476 [IsLocalRing A] (γ : MatrixLinearNs2206 H A) (δ : MatrixLinearNs1452.MatrixLinearNs2.CoreArithmeticNs654 H A) (h : g ∈ G H ⊤ ⊤) (a : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g) :
    g ∈ G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) ⊤ := by
  have s := core_arithmetic_iff_lem_672.2 a.2
  obtain ⟨u, hu, u', hu', m, hm, e⟩ := γ.core_arithmetic_exists_lem_710 δ h (MatrixLinearNs1452.matrix_eq_lem_2896 (ν := μ) (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a))
    (.inr (MatrixLinearNs1452.matrix_linear_le_lem_1716 (MatrixLinearNs1452.mono_le_lem_8 s fun v z => (core_arithmetic_iff_lem_902.1 z).ge)).2))
  obtain ⟨v, core_arithmetic_eq_lem_15176, -, e'⟩ := γ.toArtinGaloisNs636.combinatorics_graph_eq_lem_2150 hu
  have matrix_linear_le_lem_2338 := (γ.toArtinGaloisNs636.matrix_linear_le_lem_1216 hm).2
  have : g - m = m * (u' - 1) - (v - 1) * g := by
    rw [sub_mul, e, ← mul_assoc, ← mul_assoc, e']; noncomm_ring
  rw [sub_eq_zero.1 (MatrixLinearNs1452.convex_measure_le_lem_3750 (S' := {w | w ⬝ᵥ μ ≠ 0}) (sub_mem s matrix_linear_le_lem_2338) (this ▸ sub_mem
    (MatrixLinearNs1452.matrix_abs_lt_lem_56 matrix_linear_le_lem_2338 (γ.toArtinGaloisNs636.matrix_linear_iff_lem_258.1 hu').2 fun x a y b => ?_) (MatrixLinearNs1452.matrix_abs_lt_lem_56 (γ.toArtinGaloisNs636.matrix_linear_iff_lem_258.1 core_arithmetic_eq_lem_15176).2 s fun x a y b => ?_))
    fun v a b => b (core_arithmetic_iff_lem_902.1 a))]
  · exact hm
  · have := core_arithmetic_iff_lem_902.1 a; have := b.2; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
  · have := core_arithmetic_iff_lem_902.1 b; have := a.2; rw [dotProduct_neg] at this; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
theorem CoreArithmeticNs1482.matrix_linear_prop_of_mvpoly_poly_lem_2 [IsDomain A] (κ : CoreArithmeticNs1482 H c) (u : IsUnit (c.factorial : A)) (a : MatrixLinearNs34 H.L g) {F : Type} [Field F] (f : A →+* F) :
    g.map f ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A (FractionRing A)) ∈ G H ⊤ ⊤ := by
  haveI := RingHom.ker_isPrime f
  let R := Localization.AtPrime (RingHom.ker f)
  have v := core_arithmetic_eq_lem_15074 u (algebraMap A R)
  have t : ∀ (K : Type) [Field K] (s : A →+* K), (∀ y : (RingHom.ker f).primeCompl, IsUnit (s y)) →
      (g.map s ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A R) ∈ G H ⊤ ⊤) := fun K _ s hs => by
    have e : (g.map (algebraMap A R)).map (IsLocalization.lift hs) = g.map s := Matrix.ext fun i j => IsLocalization.lift_eq hs _
    exact e ▸ ⟨κ.loc R v _ (matrix_exists_lem_160 a _) K _, MatrixLinearNs1452.matrix_surj_le_lem _ (κ.submoduleZmodDef_2 R v).1.two⟩
  exact (t F f fun y => Ne.isUnit y.2).trans (t _ _ fun y => Ne.isUnit fun z => y.2 (by
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective A _) _ z]; exact zero_mem _)).symm
theorem CoreArithmeticNs1482.mvpoly_poly_ideal_eq_zero_lem_18 (κ : CoreArithmeticNs1482 H c) (u : IsUnit (c.factorial : A)) (a : MatrixLinearNs34 H.L g) {Q : Ideal A} (q : Q.IsPrime) {F F' : Type} [Field F]
    [Field F'] {f : A →+* F} {f' : A →+* F'} (e : ∀ x ∈ Q, f x = 0) (e' : ∀ x ∈ Q, f' x = 0) (h : g.map f ∈ G H ⊤ ⊤) :
    g.map f' ∈ G H ⊤ ⊤ :=
  (κ.matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_eq_lem_15074 u (Ideal.Quotient.mk Q)) (matrix_exists_lem_160 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f' e')).2
    ((κ.matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_eq_lem_15074 u (Ideal.Quotient.mk Q)) (matrix_exists_lem_160 a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f e)).1 h)

theorem convexMeasureDef_4 (h : MatrixLinearNs1452.IsArtinGaloisExistsPred448) : IsSchemesCurvesMemPred28 := fun _ _ _ σ => let ⟨c, c0, κ⟩ := core_arithmetic_ne_zero_lem_632 h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_eq_of_prime_lem_112 hp hc j) a f').2 ((κ.matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_eq_of_prime_lem_112 hp hc j) a f).1 hf)⟩⟩

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
