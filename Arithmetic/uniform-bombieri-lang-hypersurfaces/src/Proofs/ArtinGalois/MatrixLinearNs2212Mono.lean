import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212ArtinGalois1038
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs568NatDegNe
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace MatrixLinearNs2212

variable {σ κ K K' K'' : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [Field K'] [Algebra ArtinGaloisStruct462 K'] [Field K''] [Algebra ArtinGaloisStruct462 K''] {g g' : ℕ}
theorem PolynomialRingsNs8.mono {P : MvPolynomial σ ArtinGaloisStruct462} (h : PolynomialRingsNs8 g P) (e : g ≤ g') : PolynomialRingsNs8 g' P := ⟨h.1.trans e, fun m => (h.2 m).mono e⟩
theorem ArtinGaloisNs164.convexMeasureDef_16 {I : Ideal (MvPolynomial σ ArtinGaloisStruct462)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, PolynomialRingsNs8 g P) : ArtinGaloisNs164 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem ArtinGaloisNs164.mono {I : Ideal (MvPolynomial σ ArtinGaloisStruct462)} (h : ArtinGaloisNs164 g I) (e : g ≤ g') : ArtinGaloisNs164 g' I := .convexMeasureDef_16 h fun _ p => p.2.mono e
theorem ArtinGaloisNs164.le {I J : Ideal (MvPolynomial σ ArtinGaloisStruct462)} (h : ArtinGaloisNs164 g I) (e : ∀ P ∈ I, PolynomialRingsNs8 g P → P ∈ J) : I ≤ J :=
  (le_of_eq h).trans (Ideal.span_le.2 fun P p => e P p.1 p.2)
theorem ArtinGaloisNs120.convexMeasureDef_16 {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, totalDegree P ≤ g) : ArtinGaloisNs120 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem ArtinGaloisNs120.mono {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} (h : ArtinGaloisNs120 g I) (e : g ≤ g') : ArtinGaloisNs120 g' I := .convexMeasureDef_16 h fun _ p => p.2.trans e
theorem ArtinGaloisNs164.artin_galois_le_of_mvpoly_poly_lem_4 {I : Ideal (MvPolynomial σ ArtinGaloisStruct462)} (h : ArtinGaloisNs164 g I) : ArtinGaloisNs120 g I := .convexMeasureDef_16 h fun _ p => p.2.1
theorem PolynomialRingsNs64.mono {y : κ → K} {a : K} (h : PolynomialRingsNs64 y g a) (e : g ≤ g') : PolynomialRingsNs64 y g' a := h.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩
theorem CoreArithmeticNs930.mono [Fintype σ] {a : σ → K} (h : CoreArithmeticNs930 g a) (e : g ≤ g') : CoreArithmeticNs930 g' a := ⟨h.1.trans e, h.2.mono e⟩
theorem PolynomialRingsNs2.mono {w : σ → K} {a : K} (h : PolynomialRingsNs2 g w a) (e : g ≤ g') : PolynomialRingsNs2 g' w a := let ⟨p, q, a, b, c⟩ := h; ⟨p, q, a.mono e, b.mono e, c⟩
theorem CoreArithmeticNs3798.norm_sum_le_lem {z : σ → K} {z' : σ → K'} (h : CoreArithmeticNs3798 g' z z') (e : g ≤ g') : CoreArithmeticNs3798 g z z' := fun P p => h P (p.mono e)
theorem CoreArithmeticNs3798.symm {z : σ → K} {z' : σ → K'} (h : CoreArithmeticNs3798 g z z') : CoreArithmeticNs3798 g z' z := fun P p => (h P p).symm
theorem CoreArithmeticNs3798.trans {z : σ → K} {z' : σ → K'} {h_step_hyp_54474 : σ → K''} (h : CoreArithmeticNs3798 g z z') (h' : CoreArithmeticNs3798 g z' h_step_hyp_54474) : CoreArithmeticNs3798 g z h_step_hyp_54474 := fun P p => (h P p).trans (h' P p)
theorem CoreArithmeticNs3798.map (f : K →ₐ[ArtinGaloisStruct462] K') (z : σ → K) : CoreArithmeticNs3798 g z (f ∘ z) := fun P _ => by
  rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm]
  exact (map_eq_zero_iff f f.injective).symm
theorem CoreArithmeticNs2824.mono {S : Set (σ → K)} (h : CoreArithmeticNs2824 g S) (e : g ≤ g') : CoreArithmeticNs2824 g' S := fun z z' p => h z z' (p.norm_sum_le_lem e)
theorem CoreArithmeticNs4008.norm_sum_le_lem {p} {z : σ → K} (h : CoreArithmeticNs4008 g' p z) (e : g ≤ g') : CoreArithmeticNs4008 g p z := ⟨h.1, fun P q => h.2 P (q.mono e)⟩
theorem CoreArithmeticNs4008.matrix_linear_le_lem_2338 {p} {z : σ → K} {z' : σ → K'} (h : CoreArithmeticNs4008 g p z) (h' : CoreArithmeticNs4008 g p z') : CoreArithmeticNs3798 g z z' :=
  fun P q => ⟨fun e => h'.1 (h.2 P q e), fun e => h.1 (h'.2 P q e)⟩
theorem CoreArithmeticNs4008.self (z : σ → K) : CoreArithmeticNs4008 g (polyIdealPrimeDef ArtinGaloisStruct462 z) z := ⟨le_rfl, fun _ _ e => e⟩
theorem ArtinGaloisNs164.polynomial_rings_prop_lem_664 {I : Ideal (MvPolynomial σ ArtinGaloisStruct462)} (h : ArtinGaloisNs164 g I) : CoreArithmeticNs2824 g {z : σ → K | I ≤ polyIdealPrimeDef ArtinGaloisStruct462 z} :=
  fun _ _ s e => h.le fun P p q => (s P q).1 (e p)
theorem LinearRecurrenceNs128.norm_sum_le_lem {O : ValuationSubring K} {O' : ValuationSubring K'} {z : σ → K} {z'} (h : LinearRecurrenceNs128 g' O z O' z') (e : g ≤ g') : LinearRecurrenceNs128 g O z O' z' :=
  fun P Q p q => h P Q (p.mono e) (q.mono e)
theorem artin_galois_le_lem_1626 {q : ℤ} (h : q.natAbs < g) : MatrixLinearNs1586 g (q : ArtinGaloisStruct462) := ((ArtinGaloisNs2964.abelian_heights_le_lem_14 _).2.2.2.2.1 q le_rfl).mono h
theorem artin_galois_eq_zero_lem_864 (h : 1 ≤ g) : MatrixLinearNs1586 g (0 : ArtinGaloisStruct462) := by simpa using artin_galois_le_lem_1626 (q := 0) h
theorem deg_le_lem_48 (h : 2 ≤ g) : MatrixLinearNs1586 g (1 : ArtinGaloisStruct462) := by simpa using artin_galois_le_lem_1626 (q := 1) h
theorem mvpoly_poly_le_of_deg_lem {c : ArtinGaloisStruct462} {m : σ →₀ ℕ} (h : 1 ≤ g) (a : MatrixLinearNs1586 g c) (b : m.degree ≤ g) : PolynomialRingsNs8 g (monomial m c) :=
  ⟨(totalDegree_monomial_le _ _).trans b, fun n => by rw [coeff_monomial]; split_ifs; exacts [a, artin_galois_eq_zero_lem_864 h]⟩
theorem mvpoly_poly_le_lem_318 {c : ArtinGaloisStruct462} (h : 1 ≤ g) (a : MatrixLinearNs1586 g c) : PolynomialRingsNs8 g (C c : MvPolynomial σ ArtinGaloisStruct462) := mvpoly_poly_le_of_deg_lem h a (by simp)
theorem mvpoly_poly_le_lem_204 (h : 1 ≤ g) : PolynomialRingsNs8 g (0 : MvPolynomial σ ArtinGaloisStruct462) := by simpa using mvpoly_poly_le_lem_318 (σ := σ) h (artin_galois_eq_zero_lem_864 h)
theorem mvpoly_poly_le_lem_338 (h : 2 ≤ g) : PolynomialRingsNs8 g (1 : MvPolynomial σ ArtinGaloisStruct462) := mvpoly_poly_le_lem_318 (by omega) (deg_le_lem_48 h)
theorem mvpoly_poly_eq_lem_2430 (h : 2 ≤ g) (i : σ) : PolynomialRingsNs8 g (X i : MvPolynomial σ ArtinGaloisStruct462) := mvpoly_poly_le_of_deg_lem (by omega) (deg_le_lem_48 h) (by simp; omega)
theorem PolynomialRingsNs8.core_arithmetic_eq_lem_22754 {P : MvPolynomial σ ArtinGaloisStruct462} (h : PolynomialRingsNs8 g P) (o : 1 ≤ g) {f : σ → κ} (i : f.Injective) : PolynomialRingsNs8 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases e : ∃ u : σ →₀ ℕ, u.mapDomain f = m
    · obtain ⟨u, rfl⟩ := e; rw [coeff_rename_mapDomain _ i]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u p => (e ⟨u, p⟩).elim]; exact artin_galois_eq_zero_lem_864 o⟩
theorem artin_galois_le_lem_3234 {w : σ → K} {P} (h : PolynomialRingsNs8 g P) (o : 2 ≤ g) : PolynomialRingsNs2 g w (aeval w P) := ⟨P, 1, h, mvpoly_poly_le_lem_338 o, by simp, by simp⟩
theorem artin_galois_eq_lem_7196 (w : σ → K) (o : 2 ≤ g) (i) : PolynomialRingsNs2 g w (w i) := by simpa using artin_galois_le_lem_3234 (w := w) (mvpoly_poly_eq_lem_2430 o i) o
end MatrixLinearNs2212
