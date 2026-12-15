import Proofs.CoreArithmetic.PolynomialRingsNs526CoreArithmeticNs1994
import Proofs.ComplexAnalytic.MatrixLinearNs14ComplexAnalyticNs58
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.CoreArithmetic.HMatrixLinearNs130
import Proofs.CoreArithmetic.PolynomialRingsNs526MatrixDetNe
import Proofs.MatrixLinear.PolynomialRingsNs1846MatrixLinearNs98

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open ArtinGaloisNs1350.CombinatoricsGraphNs618 (inj_eq_lem_352 polynomial_rings_eq_of_mvpoly_poly_lem_898 artin_galois_exists_lem_764 matrix_linear_eq_lem_8470 artin_galois_eq_lem_2514 zmod_eq_lem_358 tot_deg_le_of_mvpoly_poly_lem_204 matrix_linear_mem_lem_526 artin_galois_eq_lem_4754 artin_galois_eq_lem_9866 coeff_eq_lem_306)
namespace PolynomialRingsNs1846
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ε : m.κ ≃ Fin (C.r 3)} {W : ArtinGaloisNs530 D C s K}
  {ψ : W.F ≃+* T.F} {σ : ℂ ≃+* ℂ} {y y' x x' : IsPolynomialRingsEqPred490 D.n ℝ} {u v : ℕ → CoreArithmeticNs1920 D.n ℤ} {M : ℕ} {a b : W.F} {z w : ℂ}
theorem core_arithmetic_mem_lem_2 (m₀ : C.SchemesCurvesNs244 σ y y' u) (mk : C.SchemesCurvesNs244 σ x x' v) (l : ConvexMeasureNs412 M) (c : MatrixLinearNs774 M (v M) (u M)) {L : ℕ} (p : 0 < L) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ w, C.SchemesCurvesNs244 σ (arithmeticAction γ x) x' w ∧ MatrixLinearNs774 L (w L) (u L) := by
  obtain ⟨u', mu, val_eq_of_prime_lem_22⟩ := core_arithmetic_eq_lem_90 m₀
  obtain ⟨v', mv, core_arithmetic_iff_lem_206⟩ := core_arithmetic_eq_lem_90 mk
  have t := mul_pos l.1 p
  obtain ⟨x₁, w', h_step_hyp_27342, c'⟩ := core_arithmetic_exists_lem_286 mu t (l.2.mul_right L) (C.wf _ _ _ _ mk).2.1
  obtain ⟨γ, coreArithmeticDef_2204, rfl, h_step_hyp_18350⟩ := core_arithmetic_exists_lem_518 mv h_step_hyp_27342
  obtain ⟨w, submodule_eq_lem_196, IsSumEqZeroPred24⟩ := core_arithmetic_eq_lem_90 h_step_hyp_27342
  refine ⟨γ, core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 coreArithmeticDef_2204).1, matrix_norm_iff_of_prime_lem.2 ?_⟩, w, submodule_eq_lem_196, matrix_norm_iff_of_prime_lem.2 ?_⟩
  · rw [← mul_one (r M γ.1), ← (core_arithmetic_iff_lem_206 M l.1).1, ← mul_assoc, ← map_mul, ← matrix_norm_iff_of_prime_lem.1 (h_step_hyp_18350 M l.1), matrix_norm_iff_of_prime_lem.1 c,
      matrix_norm_iff_of_prime_lem.1 (ideal_prime_eq_zero_lem h_step_hyp_27342 mu t (dvd_mul_right M L) c'), (val_eq_of_prime_lem_22 M l.1).1, map_one]
  · rw [← mul_one (r L (w L)), ← (val_eq_of_prime_lem_22 L p).1, ← mul_assoc, ← matrix_norm_iff_of_prime_lem.1 (ideal_prime_eq_zero_lem h_step_hyp_27342 mu t (dvd_mul_left L M) c'), (IsSumEqZeroPred24 L p).1, one_mul]
theorem combinatorics_graph_eq_lem_3368 (h : W.PolynomialRingsNs1928 y a z) (h' : W.PolynomialRingsNs1928 y a w) : z = w := h.2.choose_spec.symm.trans h'.2.choose_spec
theorem core_arithmetic_eq_lem_15990 (h : W.PolynomialRingsNs1928 y a z) (h' : W.PolynomialRingsNs1928 y b w) : W.PolynomialRingsNs1928 y (a - b) (z - w) := by
  obtain ⟨t, p, rfl⟩ := h
  obtain ⟨-, q, rfl⟩ := h'
  exact ⟨t, sub_mem p q, map_sub (W.ev y) ⟨a, p⟩ ⟨b, q⟩⟩
theorem schemes_curves_iff_lem_6 : a ∈ W.ConvexMeasureSitesNs M ↔ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, W.π (matrixMatrixDef_106 γ.1) a = a := by
  simp only [ArtinGaloisNs530.ConvexMeasureSitesNs, Subring.mem_iInf]
  rfl
theorem combinatorics_graph_exists_lem_32 (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm
theorem lift {Φ : T.R ≃+* T.R} (h : ∀ j f, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j (Φ f)) : ∃ Ψ : W.F ≃+* W.F, ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)) := by
  have h' : ∀ j f, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j (Φ.symm f) := fun j f d => by
    have := congrArg (·.coeff j) (artin_galois_eq_lem_4754 Φ.toRingHom h (Φ.symm f))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, artin_galois_eq_lem_9866 d, Polynomial.coeff_monomial_same,
      Polynomial.coeff_map] at this
    rw [(RingEquiv.symm_apply_eq _).2 this]
    exact coeff_eq_lem_306 _ j
  refine tensor_liouville_le_lem_2 (T.φ.comp ψ.toRingHom) (T.ext Φ) (fun a => ?_) fun a => ?_ <;>
    obtain ⟨j, f, g, polynomial_rings_prop_lem_664, dg, e⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨ψ a, rfl⟩
  · obtain ⟨b, q⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨j, _, _, h j f polynomial_rings_prop_lem_664, h j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ (ψ.symm b)) = T.ext Φ (T.φ (ψ a)) by rw [ψ.apply_symm_apply, q, e, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470]⟩
  · obtain ⟨b, q⟩ := (T.matrix_linear_iff_lem_150 _).2 ⟨j, _, _, h' j f polynomial_rings_prop_lem_664, h' j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ a) = T.ext Φ (T.φ (ψ (ψ.symm b))) by
      rw [ψ.apply_symm_apply, q, e, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, Φ.apply_symm_apply, Φ.apply_symm_apply]⟩
variable (o) in
def IsCombinatoricsGraphExistsPred16 (C : D.LinearRecurrenceNs6) (σ : ℂ ≃+* ℂ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (Φ : T.R ≃+* T.R) : Prop := ∀ N (A : Subgroup T.G), 0 < N →
  (∀ g, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, 1 * o.mat g = matrixMatrixDef_106 γ.1 * 1 → g ∈ A) → ∀ x x' v, C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 1 (o.pr x)) (mvpoly_poly_eq_lem_4 1 (o.pr x')) v →
    MatrixLinearNs774 (3 * N) (v (3 * N)) (u (3 * N)) → ∃ s : ℂˣ, T.CombinatoricsGraphNs820 σ Φ A x (s • x')
variable (IsMatrixLinearExistsPred212 : CoreArithmeticNs1994 o m ε W ψ)
include IsMatrixLinearExistsPred212
theorem submodule_eq_lem_444 (h : a ∈ W.ConvexMeasureSitesNs M) {G : T.G} {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (e : o.mat G = matrixMatrixDef_106 γ.1) :
    T.ext (T.ρ G).toRingEquiv (T.φ (ψ a)) = T.φ (ψ a) := by
  have p := IsMatrixLinearExistsPred212.pi G⁻¹ a
  rw [inv_inv, combinatorics_graph_exists_lem_32, e, core_arithmetic_eq_lem_376, schemes_curves_iff_lem_6.1 h _ (inv_mem g)] at p
  exact p.symm
variable {Φ : T.R ≃+* T.R} {Ψ : W.F ≃+* W.F} (m₀ : C.SchemesCurvesNs244 σ y y' u) (hd : ∀ j f, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j (Φ f)) (mv : IsCombinatoricsGraphExistsPred16 o C σ u Φ)
  (hΨ : ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)))
include m₀ hd mv hΨ
theorem val_lt_lem_128 (l : ConvexMeasureNs412 M) (h : a ∈ W.ConvexMeasureSitesNs M) : W.CoreArithmeticNs3204 σ M (u M) a (Ψ a) := fun x x' v z mk c ev => by
  obtain ⟨X, rfl⟩ := o.im.1.ge ev.1
  obtain ⟨X', rfl⟩ := o.im.1.ge (C.wf _ _ _ _ mk).2.1
  obtain ⟨j, f, -, g, -, polynomial_rings_prop_lem_664, dg, matrixLinearDef_936, e1, e2⟩ := (IsMatrixLinearExistsPred212.ev X a z).1 ev
  obtain ⟨A₁, matrix_linear_le_lem_2040, a1⟩ := T.val_lt_lem_294 f
  obtain ⟨A₂, polynomial_rings_le_lem_1078, a2⟩ := T.val_lt_lem_294 g
  obtain ⟨N, MatrixLinearNs996, hN⟩ := (o.op _).1 ((T.up _ matrix_linear_le_lem_2040).2.1 _ polynomial_rings_le_lem_1078)
  obtain ⟨γ, artinGaloisDef_1108, w, submodule_eq_lem_196, mvpolyPolyDef_574⟩ := core_arithmetic_mem_lem_2 m₀ mk l c (mul_pos three_pos MatrixLinearNs996)
  obtain ⟨G, hG⟩ := (o.inj.2 _).2 ⟨1, matrix_linear_mem_lem_924 artinGaloisDef_1108⟩
  obtain ⟨t, ht⟩ := mv N ((A₁ ⊓ A₂).comap (MulAut.conj G⁻¹).toMonoidHom) MatrixLinearNs996 (fun h δ matrixLinearDef_510 e => by
    obtain ⟨δ', h_step_hyp_23984, e'⟩ := core_arithmetic_exists_lem_1384 (M := N) (matrix_linear_mem_lem_924 artinGaloisDef_1108) (δ := δ) (by rwa [one_pow, mul_one])
    rw [one_mul, mul_one] at e
    exact hN (G⁻¹ * h * G⁻¹⁻¹) δ' h_step_hyp_23984 (by rw [inv_inv, map_mul, map_mul, e', combinatorics_graph_exists_lem_32, hG, e])) (G • X) X' w
      (by rwa [matrix_linear_ne_zero_lem_240, matrix_linear_ne_zero_lem_240, o.eqv, hG, core_arithmetic_eq_lem_4192]) mvpolyPolyDef_574
  have k : ∀ f, (∀ h ∈ A₁ ⊓ A₂, T.ρ h f = f) → T.ev (t • X') (Φ (T.ρ G f)) = σ (T.ev X f) := fun f hf => (ht _ fun h q => by
    conv_rhs => rw [← hf (G⁻¹ * h * G⁻¹⁻¹) q, ← artin_galois_exists_lem_764, inv_inv, mul_assoc, mul_inv_cancel_left, artin_galois_exists_lem_764]).trans (by rw [T.matrix_linear_eq_lem_3452])
  have bot : ∀ f, f ∈ T.polynomial_rings_exists_lem ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  rw [(o.im.2 X' (t • X')).2 ⟨t, rfl⟩]
  refine (IsMatrixLinearExistsPred212.ev _ _ _).2 ⟨j, Φ (T.ρ G f), bot _, Φ (T.ρ G g), bot _, hd _ _ (artin_galois_eq_lem_2514 polynomial_rings_prop_lem_664), hd _ _ (artin_galois_eq_lem_2514 dg), ?_, ?_, ?_⟩
  · rw [k g fun h q => a2 h q.2]
    exact (map_ne_zero σ).2 matrixLinearDef_936
  · have := congrArg (T.ext (T.ρ G).toRingEquiv) e1
    rw [map_mul, submodule_eq_lem_444 IsMatrixLinearExistsPred212 h artinGaloisDef_1108 hG, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470] at this
    rw [hΨ, ← matrix_linear_eq_lem_8470, ← matrix_linear_eq_lem_8470, ← map_mul]
    exact congrArg _ this
  · rw [k g fun h q => a2 h q.2, k f fun h q => a1 h q.1, ← map_mul, e2]
omit m₀ hd mv hΨ
theorem combinatorics_graph_eq_of_matrix_sum_lem (mvpolyPolyDef_720 : MatrixLinearNs14.IsComplexAnalyticExistsPred80) (l : ConvexMeasureNs412 M) (h : a ∈ W.ConvexMeasureSitesNs M) : ∃ A : Finset AlgebraicNumbers, ∀ {σ : ℂ ≃+* ℂ} {y y' u Φ} {Ψ : W.F ≃+* W.F},
    (∀ c ∈ A, σ c = c) → σ (C.ζ M) = C.ζ M → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → (∀ j f, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j (Φ f)) → IsCombinatoricsGraphExistsPred16 o C σ u Φ →
      (∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a))) → Ψ a = a := by
  classical
  obtain ⟨j, f₀, g₀, polynomial_rings_prop_lem_664, dg, e⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨ψ a, rfl⟩
  obtain rfl | matrixLinearDef_936 := eq_or_ne g₀ 0
  · rw [map_zero, div_zero, map_eq_zero, map_eq_zero] at e
    exact ⟨∅, fun _ _ _ _ _ _ _ => by rw [e, map_zero]⟩
  let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, 1 * o.mat g = matrixMatrixDef_106 γ.1 * 1}, fun ⟨γ, p, q⟩ ⟨δ, p', q'⟩ => ⟨γ * δ, mul_mem p p', by
    rw [one_mul, mul_one] at *
    rw [map_mul, q, q', core_arithmetic_eq_lem_18252]⟩⟩, 1, one_mem _, by rw [map_one, Units.val_one, matrix_eq_lem_350]⟩, fun ⟨γ, p, q⟩ => ⟨γ⁻¹, inv_mem p, by
    rw [one_mul, mul_one] at *
    rw [combinatorics_graph_exists_lem_32, q, core_arithmetic_eq_lem_376]⟩⟩
  obtain ⟨w, wt⟩ := (C.base M l.1 l.2).1.full
  obtain ⟨b, c, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := mvpolyPolyDef_720 T D D o 1 C 3 m M w ⟨1, complex_analytic_ne_zero_lem_18⟩ three_pos dvd_rfl IsMatrixLinearExistsPred212.is.1 l.1 l.2 wt A fun _ => Iff.rfl
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wt.1.ne'
  obtain ⟨ι, _, G, ⟨i₀, hi⟩, n⟩ := m.norm (Polynomial.C g₀)
  have n0 := n 0
  simp only [Polynomial.map_C, ← map_prod, Polynomial.coeff_C_zero, Polynomial.C_inj, RingHom.coe_coe] at n0 hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi] at n0
  have dp : ∀ t : Finset ι, ∃ J, T.PolynomialRingsNs64 J (∏ i ∈ t, T.ρ (G i) g₀) := fun t => Finset.prod_induction _ (fun f => ∃ J, T.PolynomialRingsNs64 J f)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, zmod_eq_lem_358 p q⟩) ⟨0, map_one (algebraMap ArtinGaloisNs1350.AlgebraicNumbers T.R) ▸ matrix_linear_mem_lem_526 1⟩ fun _ _ => ⟨j, artin_galois_eq_lem_2514 dg⟩
  obtain ⟨J, polynomialRingsDef_188⟩ := dp (Finset.univ.erase i₀)
  have h0 : ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (T.ρ _).injective).2 matrixLinearDef_936
  generalize ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ = h₁ at n0 polynomialRingsDef_188 h0
  have mvpoly_poly_det_exists_lem_2 : ∀ f, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 (w.succ * (j + J)) (f * h₁ * (g₀ * h₁) ^ w) := fun f p =>
    (show j + J + (j + J) * w = w.succ * (j + J) by rw [Nat.succ_eq_add_one]; ring) ▸ zmod_eq_lem_358 (zmod_eq_lem_358 p polynomialRingsDef_188) (tot_deg_le_of_mvpoly_poly_lem_204 (zmod_eq_lem_358 dg polynomialRingsDef_188) w)
  have e2 : T.φ (ψ a) * T.ι (g₀ * h₁ * (g₀ * h₁) ^ w) = T.ι (f₀ * h₁ * (g₀ * h₁) ^ w) := by
    rw [e, mul_assoc g₀, mul_assoc f₀, map_mul, map_mul _ f₀, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ inj_eq_lem_352).2 matrixLinearDef_936)]
  have g2 : g₀ * h₁ * (g₀ * h₁) ^ w ≠ 0 := mul_ne_zero (mul_ne_zero matrixLinearDef_936 h0) (pow_ne_zero _ (mul_ne_zero matrixLinearDef_936 h0))
  have fg : g₀ * h₁ * (g₀ * h₁) ^ w ∈ T.polynomial_rings_exists_lem A := fun g ⟨γ, p, q⟩ => by
    rw [map_mul, map_pow, n0 g ((IsMatrixLinearExistsPred212.is.1.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, core_arithmetic_le_lem_6248 l.2 p, q⟩)]
  have d1 := mvpoly_poly_det_exists_lem_2 f₀ polynomial_rings_prop_lem_664
  have d2 := mvpoly_poly_det_exists_lem_2 g₀ dg
  generalize g₀ * h₁ * (g₀ * h₁) ^ w = g at e2 g2 fg d2
  generalize f₀ * h₁ * (g₀ * h₁) ^ w = f at e2 d1
  have artin_galois_prop_of_ideal_lem_22 : f ∈ T.polynomial_rings_exists_lem A := fun t ⟨γ, p, q⟩ => inj_eq_lem_352 (by
    have := congrArg (T.ext (T.ρ t).toRingEquiv) e2
    rw [map_mul, submodule_eq_lem_444 IsMatrixLinearExistsPred212 h p ((one_mul _).symm.trans (q.trans (mul_one _))), matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470] at this
    exact this.symm.trans ((congrArg (fun r => T.φ (ψ a) * T.ι r) (fg t ⟨γ, p, q⟩)).trans e2))
  obtain ⟨P, p1, p2⟩ := polynomial_rings_eq_lem_4406 _ f artin_galois_prop_of_ideal_lem_22 d1
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := polynomial_rings_eq_lem_4406 _ g fg d2
  refine ⟨P.coeffs ∪ Q.coeffs, fun {σ y y' u Φ Ψ} hA hz m₀ c1 hd mv hΨ => ψ.injective (T.φ.injective ?_)⟩
  have key : Φ f * g = f * Φ g := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun X' => by
    obtain ⟨u', mu, -⟩ := core_arithmetic_eq_lem_90 m₀
    obtain ⟨x₁, v', h_step_hyp_63414, -⟩ := core_arithmetic_exists_lem_286 mu three_pos dvd_rfl (o.im.1.le ⟨X', rfl⟩)
    obtain ⟨v₁, h_step_hyp_31044, -⟩ := core_arithmetic_eq_lem_90 h_step_hyp_63414
    have matrix_linear_le_lem_2088 := mul_pos three_pos l.1
    obtain ⟨γ, -, v, mk, IsNormLePred22⟩ := core_arithmetic_mem_lem_2 m₀ h_step_hyp_31044 ⟨three_pos, dvd_rfl⟩
      (core_arithmetic_dvd_lem_168 (C.wf _ _ _ _ h_step_hyp_31044).2.2.1 (matrix_eq_lem_450 (C.wf _ _ _ _ m₀).2.2.1)) matrix_linear_le_lem_2088
    obtain ⟨X, hX⟩ := o.im.1.ge (C.wf _ _ _ _ mk).1
    rw [← hX] at mk
    obtain ⟨t, ht⟩ := mv M A l.1 (fun g γ p q => ⟨γ, p, q⟩) X X' v (by rwa [matrix_linear_ne_zero_lem_240, matrix_linear_ne_zero_lem_240]) IsNormLePred22
    obtain ⟨-, -, ρ, IsCoreArithmeticExistsPred468, hρ⟩ := (C.ex M σ l.1 l.2 hz).2 _ _ _ mk (core_arithmetic_dvd_lem_168 (ideal_prime_eq_zero_lem mk m₀ matrix_linear_le_lem_2088 (dvd_mul_left M 3) IsNormLePred22) c1)
    have q : ∀ I, σ (T.ev X (b I)) = σ (c X) / (c X' * ρ ^ T.k) * T.ev X' (b I) := fun I => by
      have := ((mvpoly_poly_eq_lem_1986 I).2.2 X').1
      rw [((mvpoly_poly_eq_lem_1986 I).2.2 X).2, ((mvpoly_poly_eq_lem_1986 I).2.2 X').2, matrix_linear_ne_zero_lem_240, matrix_linear_ne_zero_lem_240, hρ]
      simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    have linear_recurrence_eq_lem_486 := (hd _ _ d1 t X').symm.trans ((ht f artin_galois_prop_of_ideal_lem_22).trans (p2 ▸ polynomial_rings_eq_of_mvpoly_poly_lem_1266 p1 σ (fun a m => hA a (Finset.mem_union_left _ m)) _ _ b _ q))
    have linear_recurrence_eq_lem_500 := (hd _ _ d2 t X').symm.trans ((ht g fg).trans (core_arithmetic_exists_lem_182 ▸ polynomial_rings_eq_of_mvpoly_poly_lem_1266 witt_subspace_eq_lem_336 σ (fun a m => hA a (Finset.mem_union_right _ m)) _ _ b _ q))
    rw [map_mul, map_mul]
    exact mul_left_cancel₀ (pow_ne_zero (w.succ * (j + J)) t.ne_zero) (by linear_combination T.ev X' g * linear_recurrence_eq_lem_486 - T.ev X' f * linear_recurrence_eq_lem_500)
  have matrix_linear_eq_lem_9940 := congrArg (T.ext Φ) e2
  have matrix_linear_eq_lem_662 := congrArg T.ι key
  rw [map_mul, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, ← hΨ] at matrix_linear_eq_lem_9940
  rw [map_mul, map_mul, ← matrix_linear_eq_lem_9940, ← e2, mul_right_comm] at matrix_linear_eq_lem_662
  exact mul_right_cancel₀ ((map_ne_zero_iff _ inj_eq_lem_352).2 g2) (mul_right_cancel₀ ((map_ne_zero_iff _ inj_eq_lem_352).2 ((map_ne_zero_iff _ Φ.injective).2 g2)) matrix_linear_eq_lem_662)
end PolynomialRingsNs1846
end PureShimura.PolynomialRingsNs526
