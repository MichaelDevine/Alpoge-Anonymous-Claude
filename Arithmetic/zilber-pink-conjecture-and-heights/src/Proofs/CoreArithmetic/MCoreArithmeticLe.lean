import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.ArtinGalois.MArtinGaloisExists
import Proofs.MatrixLinear.MNormAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 PureShimuraBounds PureShimuraBounds.CoreArithmeticNs3752
variable [Sc] {D : PolynomialRingsNs280}
omit [Sc] in
theorem core_arithmetic_le_lem_1066 {R : ℕ} (s : (CoreArithmeticNs3798 D.L).p R) (i j k) : |D.L.c i j k| ≤ R := Int.natCast_natAbs _ ▸ Int.ofNat_le.2 (s.2 i j k)
theorem prime_exists_lem_38 (h : ArtinGaloisNs1596 D) :
    CoreArithmeticNs3752.WittSubspaceNs304 (CoreArithmeticNs3798 D.L) 76 CoreArithmeticNs3798 fun r : ℕ => ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, PolynomialRingsNs1402 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  have p := fun R => PureShimuraBounds.W.prime_exists_lem_24 (D := D) (R := R) K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224 K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386 K.CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36 K.CoreArithmeticNs186.polynomialRingsDef_528 K.CoreArithmeticNs186.norm_le_lem_130
  refine WittSubspaceNs304.abelianHeightsDef_120 (j := 74) ?_ fun R b s => p R b s.1 (core_arithmetic_le_lem_1066 s) h
  obtain ⟨H, e⟩ := (Set.finite_range fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs).bddAbove
  exact (p (65536 + D.n + H) (by unfold PureShimuraBounds.ContainsSpecialLinear; omega) (by omega)
    (core_arithmetic_le_lem_1066 ⟨show D.n ≤ _ by omega, fun i j k => le_add_left (e ⟨(i, j, k), rfl⟩)⟩) h).imp fun _ => And.right
theorem core_arithmetic_le_lem_2218 {n r R : ℕ} (a : n ≤ R) (b : r ≤ R) : PureShimuraBounds.W.IsFinrankHasSumSumExistsPred n R + n * n + n.factorial * r ^ n ≤ MatrixLinearNs2282 99 R := by
  have x : ∀ {m}, m ≤ R → AbelianHeightsNs314 (CoreArithmeticNs3798 R) (CoreArithmeticNs3798 m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have p := fun {a b i j} x y => @AbelianHeightsNs314.add (CoreArithmeticNs3798 R) i j a b _ x y
  have m := fun {a b i j} x y => @AbelianHeightsNs314.mul (CoreArithmeticNs3798 R) i j a b _ x y
  have w := fun {a b i j} x y => @AbelianHeightsNs314.pow (CoreArithmeticNs3798 R) i j a b _ x y
  have s := fun {a i} x => @AbelianHeightsNs314.computable_eq_lem_30 (CoreArithmeticNs3798 R) i a _ x
  have f := fun {a i} x => @AbelianHeightsNs314.computable_abs_exists_lem (CoreArithmeticNs3798 R) i a _ x
  have q := m (x a) (x a)
  have u := w (s (m (x a) (x le_rfl))) q
  exact le_trans ((p (p (m (f q) (w (s (m q (m u u))) q)) q) (m (f (x a)) (w (x b) (x a)))).le R le_rfl) (mono_eq_lem_126 (by decide) le_rfl)
theorem core_arithmetic_exists_of_prime_norm_lem_6 {r : ℕ} [Fact r.Prime] {Z₀} (h₀ : PolynomialRingsNs1402 D (K := ℚ_[r]) Z₀) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    CoreArithmeticNs3752.WittSubspaceNs304 ((CoreArithmeticNs3798 D.L).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 r)) 99 CoreArithmeticNs3798 fun c : ℕ => ∀ D' ι (X : ℕ), W.IsMatrixPrimeNormExistsPred4 D D' ι X X → ∃ (Z : _) (ν : CoreArithmeticNs1920 D'.n ℚ_[r] → ℝ → Prop),
    PolynomialRingsNs1402 D' (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (tot_deg_exists_of_mvpoly_poly_lem_8 D' (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c :=
  .convexMeasureDef_16 (abelian_heights_eq_lem_2592 h₀) fun R s => (PureShimuraBounds.W.abelian_heights_eq_lem_2592 h₀ (core_arithmetic_le_lem_1066 s.1) hz).imp fun c h => ⟨h.1.trans (core_arithmetic_le_lem_2218 s.1.1 s.2), h.2⟩
end PureShimura.CoreArithmeticNs3740.M
