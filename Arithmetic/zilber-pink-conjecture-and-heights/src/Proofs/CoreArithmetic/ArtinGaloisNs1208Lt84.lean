import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94
import Proofs.MatrixLinear.MatrixLinearNs1644IdealCoeffMem
import Proofs.PolynomialRings.ArtinGaloisNs1208PolynomialRingsEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.TensorLiouvilleNs16.T
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {A Δ : Subgroup T.G} {x y : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T} {f : T.R}
  {η : T.G} {t : ℂˣ}
theorem val_lt_lem_84 (h : m.ArtinGaloisNs1088 V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) V (m.artin_galois_mem_lem_456 h.1) (m.val_exists_lem_148.1 a).2
theorem cen (h : m.ArtinGaloisNs1088 V x) : ∃ P : Ideal (m.A V ⊤), P.IsPrime ∧ m.coreArithmeticDef_62 V ⊤ ≤ P ∧ ∀ a, a ∈ P ↔ V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨P, a, b⟩ := polynomial_rings_prop_lem_22 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.artin_galois_mem_lem_456 h.1 a a.2
  refine ⟨P, a, Ideal.span_le.2 fun a ⟨c, u, e⟩ => (b a).2 ?_, b⟩
  change V.valuation (T.ev x a.1) < 1
  rw [e, AlgHom.commutes]
  exact u
theorem convex_measure_eq_lem_1706 (h : m.ArtinGaloisNs1088 V x) (v : V.valuation t.1 = 1) : m.ArtinGaloisNs1088 V (t • x) := ⟨fun i => by
  rw [show T.ev (t • x) (m.z i) = _ from m.matrix_linear_mem_lem_1776 i t x]
  exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 v.le) _) (h.1 i), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.deg_eq_lem c t x)).trans (by
    rw [map_mul, map_pow, v, one_pow, one_mul]; exact k.2)⟩⟩
theorem abelian_heights_le_lem_94 (K : CoreArithmeticNs2718 m V Δ) (h : m.ArtinGaloisNs1088 V x) (u : η ∈ Δ) (v : V.valuation t.1 = 1) : m.ArtinGaloisNs1088 V (t • η • x) := convex_measure_eq_lem_1706 (((K η u).1.2 x).2 h) v
theorem core_arithmetic_mem_lem_462 (h : PolynomialRingsNs2168 V Δ x f) (u : η ∈ Δ) : PolynomialRingsNs2168 V Δ x (T.ρ η f) := fun g k t v => by
  rw [artin_galois_eq_lem_146, T.polynomialRingsDef_124, ← mul_smul η⁻¹]; exact h _ (mul_mem (inv_mem u) k) t v
theorem core_arithmetic_mem_lem_310 (G : ArtinGaloisNs636 m V p) (c : m.κ →₀ ℕ) (I : MatrixLinearNs1568 m) : complexAnalyticDef_2 m c I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ =>
  mul_mem (m.matrix_linear_mem_lem_1684 V c) (mul_mem (m.core_arithmetic_mem_lem_880 V _) (m.artin_galois_le_lem_876 (h.2.gen.1 I)))
theorem core_arithmetic_eq_lem_7934 {σ : Type} (τ : T.R →ₐ[AlgebraicNumbers] MvPowerSeries σ ℂ) (h : ∀ i, PolynomialRingsNs1006 V (τ (m.z i))) (a : f ∈ m.A V ⊤) : PolynomialRingsNs1006 V (τ f) :=
  (coeff_iff_lem_56 (S := V.toSubring)).1 (m.core_arithmetic_le_lem_2526 (S := (absDef_26 σ V.toSubring).comap (τ : T.R →+* MvPowerSeries σ ℂ))
    (fun c k => show τ _ ∈ absDef_26 σ _ from τ.commutes c ▸ poly_coeff_prod_mem_lem k) (fun i => show τ _ ∈ absDef_26 σ _ from coeff_iff_lem_56.2 (h i)) a)
theorem linear_recurrence_le_lem (h : m.WittSubspaceNs42 AlgebraicNumbers x) (f : T.R) : T.ev x f ∈ AlgebraicNumbers := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ AlgebraicNumbers := m.core_arithmetic_le_lem_2526 (S := AlgebraicNumbers.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ AlgebraicNumbers from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral AlgebraicNumbers (T.ev x f) := (m.artin_galois_mem_lem_254 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbers fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)

theorem matrix_linear_eq_lem_120 (artin_galois_le_lem_2234 : IsMatrixLinearEqPred912) (G : ArtinGaloisNs636 m V p) (k : IsMvpolyPolyPropPred34 m V x I τ) (σ : WittSubspaceNs304 T) (c0 : ∀ f, constantCoeff (σ f) = T.ev x f)
    (i : ∀ b, PolynomialRingsNs1006 V (σ (m.z (I b)))) (f : T.R) : (PolynomialRingsNs1006 V (τ f) → PolynomialRingsNs1006 V (σ f)) ∧
      ((∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → ∀ b, V.valuation (coeff (.single b 1) (σ f)) < 1) := by
  obtain ⟨c, hc, u⟩ := k.2.1
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by rw [map_sub, c0, constantCoeff_C, sub_self]
  have i' : ∀ b, PolynomialRingsNs1006 V (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) := fun b =>
    (coeff_iff_lem_56 (S := V.toSubring)).1 (sub_mem (coeff_iff_lem_56.2 (i b)) (poly_coeff_prod_mem_lem (k.1.1 _)))
  rw [artin_galois_le_lem_2234 T m V p G c hc x I τ (fun e => by simp [e] at u) k.2.2 _ σ c0 f]
  refine ⟨coeff_mem_lem_82 V.toSubring z i', fun h b => ?_⟩
  rw [coeff_sum_eq_lem_4 z]
  exact V.valuation.map_sum_lt one_ne_zero fun a _ => core_arithmetic_eq_of_matrix_lem_334 V (h a) (i' a _)
theorem matrix_eq_lem_1402 (c0 : ∀ f, constantCoeff (τ f) = T.ev (t • x) f) : ∃ σ : WittSubspaceNs304 T, (∀ f, constantCoeff (σ f) = T.ev x f) ∧
    ∀ j f, T.PolynomialRingsNs64 j f → σ f = τ f * C (t⁻¹.1 ^ j) := by
  refine ⟨(Polynomial.eval₂AlgHom τ (C t⁻¹.1) fun _ => .all _ _).comp T.artinGaloisDef_1432, fun f => ?_, fun j f h => ?_⟩
  · refine (Polynomial.hom_eval₂ (T.artinGaloisDef_1432 f) (τ : T.R →+* PolynomialRingsNs8 T ℂ) constantCoeff _).trans ?_
    rw [show constantCoeff.comp (τ : T.R →+* PolynomialRingsNs8 T ℂ) = (T.ev (t • x) : T.R →+* ℂ) from RingHom.ext c0, constantCoeff_C, artin_galois_eq_lem_920, inv_smul_smul]
  · change (T.artinGaloisDef_1432 f).eval₂ (τ : T.R →+* PolynomialRingsNs8 T ℂ) _ = _
    rw [artin_galois_eq_lem_9866 h, Polynomial.eval₂_monomial, map_pow]; rfl
theorem mvpoly_poly_eq_lem_4 (G : ArtinGaloisNs636 m V p) (a : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (hA : ψ f ∈ O)
    (hs : ∀ a ∈ m.coreArithmeticDef_62 V ⊤, O.valuation (ψ a.1) < 1) (h : ∀ b : m.A V ⊤, (∀ (L : Type) [Field L] (ψ : T.R →+* L) (O : ValuationSubring L),
      (∀ g ∈ m.Γ, O.valuation (ψ (T.ρ g f)) < 1) → O.valuation (ψ b.1) < 1) → b ∈ m.coreArithmeticDef_62 V ⊤) : O.valuation (ψ f) < 1 := by
  obtain ⟨_, _, _, _, -, G⟩ := G
  obtain ⟨w, u⟩ := G.matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (Polynomial.X - Polynomial.C f)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e k
  refine val_lt_of_poly_coeff_lem ψ O (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C ((T.ρ (g i) : T.R →+* T.R) f)) ?_ hA
    fun n l => hs ⟨_, G.convex_measure_mem_lem_12 u (k n) (poly_coeff_prod_mem_lem_8 (w.toSubring.comap T.ι) (fun i => u.int (m.coeff_mem_lem_184 (g i).2 (m.val_exists_lem_148.1 a).2)) n)⟩
      (h _ fun L _ ψ O s => poly_coeff_lt_of_card_lem ψ O (fun i => s _ (g i).2) (by simpa using l))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)]

end PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
