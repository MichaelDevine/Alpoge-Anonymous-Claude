import Proofs.CoreArithmetic.PolynomialRingsNs526CoreArithmeticNs1994
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2132

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.PolynomialRingsNs1210
open PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 Subring
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open ArtinGaloisNs1350.CombinatoricsGraphNs618 (inj_eq_lem_352 matrix_linear_eq_lem_8470 artin_galois_eq_lem_146 artin_galois_exists_lem_764 artin_galois_eq_lem_12 zmod_eq_lem_358 tot_deg_le_of_mvpoly_poly_lem_204 artin_galois_eq_lem_2514 matrix_linear_mem_lem_526 coeff_eq_lem_306 artin_galois_eq_lem_9866 artin_galois_eq_lem_9130 finrank_inj_card_eq_lem polynomial_rings_eq_of_mvpoly_poly_lem_898 SchemesCurvesNs450)
open MatrixLinearNs2048 (Val)
open ConvexMeasureNs1604 (ConvexMeasureCellNs8)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ε : m.κ ≃ Fin (C.r 3)} {W : ArtinGaloisNs530 D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem integral_lt_lem_6 (h : T.PolynomialRingsNs64 j f) (h' : T.PolynomialRingsNs64 j f') : T.PolynomialRingsNs64 j (f + f') := fun s x => by simp only [map_add, h s x, h' s x, mul_add]
theorem polynomial_rings_lt_lem_178 : T.PolynomialRingsNs64 0 1 := fun s x => by simp
theorem core_arithmetic_eq_lem_9990 : T.PolynomialRingsNs64 j 0 := fun s x => by simp
theorem core_arithmetic_ne_zero_lem_506 (h : T.PolynomialRingsNs64 1 z) (n : ℕ) : T.PolynomialRingsNs64 n (z ^ n) := by have := tot_deg_le_of_mvpoly_poly_lem_204 h n; rwa [one_mul] at this
theorem core_arithmetic_eq_lem_10994 (n : f' ≠ 0) (h' : T.PolynomialRingsNs64 j' f') (h : T.PolynomialRingsNs64 (j + j') (f * f')) : T.PolynomialRingsNs64 j f := by
  have e : T.artinGaloisDef_1432 f = Polynomial.monomial j f := mul_right_cancel₀ (b := Polynomial.monomial j' f') (by simpa using n) (by
    rw [Polynomial.monomial_mul_monomial, ← artin_galois_eq_lem_9866 h, map_mul, artin_galois_eq_lem_9866 h'])
  have := coeff_eq_lem_306 f j
  rwa [e, Polynomial.coeff_monomial_same] at this
theorem core_arithmetic_ne_zero_lem_582 (n : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ inj_eq_lem_352).2 n
theorem polynomial_rings_ne_zero_lem_326 (n : T.ev x f ≠ 0) : f ≠ 0 := fun e => n (by rw [e, map_zero])
theorem core_arithmetic_exists_lem_1114 (f : T.R) : f ∈ T.polynomial_rings_exists_lem ⊥ := fun g m => by rw [Subgroup.mem_bot.1 m, map_one]; rfl
theorem mvpoly_poly_exists_lem_126 (a : T.F) : ∃ j p q, T.PolynomialRingsNs64 j p ∧ T.PolynomialRingsNs64 j q ∧ q ≠ 0 ∧ T.φ a * T.ι q = T.ι p := by
  obtain ⟨j, p, q, u, v, w⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨a, rfl⟩
  by_cases c : q = 0
  · exact ⟨0, 0, 1, core_arithmetic_eq_lem_9990, polynomial_rings_lt_lem_178, one_ne_zero, by simp [w, c]⟩
  · exact ⟨j, p, q, u, v, c, by rw [w, div_mul_cancel₀ _ (core_arithmetic_ne_zero_lem_582 c)]⟩
theorem IsMvpolyPolySuppLePred16 {S : Subring T.R} (co : ∀ f ∈ S, ∀ j, (T.artinGaloisDef_1432 f).coeff j ∈ S) (z : S) (matrix_linear_mem_lem_1776 : T.PolynomialRingsNs64 1 z.1) (b : S) :
    ∃ (N : ℕ) (b' : S), T.PolynomialRingsNs64 N b'.1 ∧ ∀ (X : Type) [CommRing X] (v : S →+* X), v z = 1 → v b' = v b := by
  have e : ∑ j ∈ Finset.range ((T.artinGaloisDef_1432 b.1).natDegree + 1), (⟨_, co _ b.2 j⟩ : S) = b := Subtype.ext (by
    simpa [Polynomial.eval_eq_sum_range] using artin_galois_eq_lem_9130 b.1)
  refine ⟨(T.artinGaloisDef_1432 b.1).natDegree, ∑ j ∈ Finset.range ((T.artinGaloisDef_1432 b.1).natDegree + 1), ⟨_, co _ b.2 j⟩ * z ^ ((T.artinGaloisDef_1432 b.1).natDegree - j),
    Finset.sum_induction _ (fun c : S => T.PolynomialRingsNs64 _ c.1) (fun _ _ => integral_lt_lem_6) core_arithmetic_eq_lem_9990 fun j k => ?_, fun X _ v u => .trans ?_ (congrArg v e)⟩
  · have := zmod_eq_lem_358 (coeff_eq_lem_306 b.1 j) (core_arithmetic_ne_zero_lem_506 matrix_linear_mem_lem_1776 ((T.artinGaloisDef_1432 b.1).natDegree - j))
    rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 k)] at this
  · simp only [map_sum, map_mul, map_pow, u, one_pow, mul_one]
theorem core_arithmetic_exists_lem_514 {d : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} (o : ArtinGaloisNs300 T D) (h : ArtinGaloisNs3002 D D d α) : ∃ g, o.mat g = α := (o.inj.2 α).2 ⟨d, h⟩
theorem matrix_iff_lem_96 (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) : g ∈ A ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using L g
theorem matrix_linear_prop_lem_2062 (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ∃ g ∈ A, o.mat g = matrixMatrixDef_106 γ.1 :=
  let ⟨g, u⟩ := core_arithmetic_exists_lem_514 o (matrix_linear_mem_lem_924 h); ⟨g, (matrix_iff_lem_96 L).2 ⟨γ, h, u⟩, u⟩
theorem matrix_linear_exists_lem_1156 (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) : a ∈ W.ConvexMeasureSitesNs M ↔ ∀ g ∈ A, W.π (o.mat g) a = a := schemes_curves_iff_lem_6.trans
  ⟨fun h _ k => let ⟨γ, u, v⟩ := (matrix_iff_lem_96 L).1 k; v ▸ h γ u, fun h _ k => let ⟨g, u, v⟩ := matrix_linear_prop_lem_2062 L k; v ▸ h g u⟩
theorem combinatorics_graph_le_lem_3084 (h : Is o 1 C 3 m) (v : ConvexMeasureNs412 M) (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) : A ≤ m.Γ := fun _ k =>
  let ⟨γ, u, w⟩ := (matrix_iff_lem_96 L).1 k; (matrix_iff_lem_96 h.core_arithmetic_eq_of_matrix_lem_476).2 ⟨γ, core_arithmetic_le_lem_6248 v.2 u, w⟩
theorem core_arithmetic_eq_lem_20876 (h : Is o 1 C 3 m) (v : ConvexMeasureNs412 M) (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) : m.ConvexMeasureSitesNs A :=
  ⟨(o.op A).2 ⟨M, v.1, fun _ γ u w => (matrix_iff_lem_96 L).2 ⟨γ, u, w⟩⟩, combinatorics_graph_le_lem_3084 h v L, ⟨fun g k c => by
    obtain ⟨γ, u, w⟩ := (matrix_iff_lem_96 L).1 k
    obtain ⟨δ, u', w'⟩ := (matrix_iff_lem_96 h.core_arithmetic_eq_of_matrix_lem_476).1 c.2
    obtain ⟨γ', p, q⟩ := core_arithmetic_exists_lem_264 (M := M) (matrix_linear_mem_lem_924 u') (δ := γ) (by simpa using u)
    refine (matrix_iff_lem_96 (g := c.1 * g.1 * c.1⁻¹) L).2 ⟨γ', p, ?_⟩
    rw [← w, ← w'] at q
    rw [map_mul, map_mul]
    exact (congrArg (· * o.mat c.1⁻¹) q).trans (by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])⟩⟩
theorem matrix_abs_exists_lem_16 (o : ArtinGaloisNs300 T D) (M : ℕ) : ∃ A, ConvexMeasureCellNs8 (D' := D) o 1 M A :=
  ⟨⟨⟨⟨{g | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1}, fun ⟨γ, u, w⟩ ⟨δ, u', w'⟩ => ⟨γ * δ, mul_mem u u', by rw [map_mul, w, w', core_arithmetic_eq_lem_18252]⟩⟩,
    1, one_mem _, (map_one _).trans matrix_eq_lem_350.symm⟩, fun ⟨γ, u, w⟩ => ⟨γ⁻¹, inv_mem u, by
      rw [← core_arithmetic_eq_lem_376, ← w]; exact (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm⟩⟩,
    fun g => by simp only [Matrix.one_mul, Matrix.mul_one]; rfl⟩
theorem inj (ψ : W.F ≃+* T.F) (h : T.φ (ψ a) = T.φ (ψ b)) : a = b := ψ.injective (T.φ.injective h)
def CoreArithmeticNs578 (ψ : W.F ≃+* T.F) (z : T.R) (e : T.R →+* W.F) : Prop := z ≠ 0 ∧ ∀ j f, T.PolynomialRingsNs64 j f → T.φ (ψ (e f)) = T.ι f / T.ι z ^ j
theorem CoreArithmeticNs578.iff (h : CoreArithmeticNs578 ψ z e) (d : T.PolynomialRingsNs64 j f) : T.φ (ψ a) * T.ι z ^ j = T.ι f ↔ e f = a := by
  rw [← eq_div_iff (pow_ne_zero _ (core_arithmetic_ne_zero_lem_582 h.1)), ← h.2 j f d]
  exact ⟨fun u => (inj ψ u).symm, fun u => u ▸ rfl⟩
theorem CoreArithmeticNs578.mvpoly_poly_eq_lem (h : CoreArithmeticNs578 ψ z e) (d : T.PolynomialRingsNs64 1 z) : e z = 1 := (h.iff d).1 (by simp)

variable (t : CoreArithmeticNs1994 o m ε W ψ)
include t
theorem submoduleDef_176 (g g' : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ (o.mat g') i)) =
    T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (T.ρ g'⁻¹ (m.z (ε.symm i))) := by
  rw [map_div₀, map_div₀, ← t.matrixDef_896, ← t.matrixDef_896, mul_div_mul_right _ _ (core_arithmetic_ne_zero_lem_582 T.val_fld_3136.1)]
theorem matrix_linear_mem_lem_1776 (g : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (m.z (ε.symm i)) := by
  have := submoduleDef_176 t g 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem artin_galois_prop_of_ideal_lem_22 (i l) : T.φ (ψ (W.f i l)) = T.ι (m.z (ε.symm l)) / T.ι (m.z (ε.symm i)) := by
  have := matrix_linear_mem_lem_1776 t 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem polynomial_rings_iff_lem_164 : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  have := t.matrixDef_896 1 i
  rw [map_one o.mat, inv_one, map_one T.ρ, AlgEquiv.one_apply] at this
  rw [← map_ne_zero_iff _ inj_eq_lem_352 (x := m.z _), ← this]
  simp [T.val_fld_3136.1]
theorem expDef_4 (n : W.ζ 1 i ≠ 0) : ∃ e, CoreArithmeticNs578 ψ (m.z (ε.symm i)) e :=
  let ⟨e, h⟩ := ArtinGaloisNs1350.CombinatoricsGraphNs618.expDef_4 (m.matrix_linear_mem_lem_1776 _) ((polynomial_rings_iff_lem_164 t).1 n)
  ⟨ψ.symm.toRingHom.comp e, h.1, fun j f d => (congrArg T.φ (ψ.apply_symm_apply _)).trans (h.2 j f d)⟩
theorem core_arithmetic_eq_lem_6128 (u : T.φ (ψ a) * T.ι f' = T.ι f) (g : T.G) : T.φ (ψ (W.π (o.mat g) a)) * T.ι (T.ρ g⁻¹ f') = T.ι (T.ρ g⁻¹ f) := by
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) u
  rwa [map_mul, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, ← t.pi] at this
variable (h : CoreArithmeticNs578 ψ (m.z (ε.symm i)) e)
include h
theorem core_arithmetic_eq_lem_6890 (c : AlgebraicNumbers) : e (algebraMap _ _ c) = algebraMap _ _ c := (h.iff (matrix_linear_mem_lem_526 c)).1 (by rw [t.cs, pow_zero, mul_one])
theorem core_arithmetic_mem_lem_562 (l) : e (m.z (ε.symm l)) = W.f i l := inj ψ (by rw [h.2 1 _ (m.matrix_linear_mem_lem_1776 _), artin_galois_prop_of_ideal_lem_22 t, pow_one])
theorem core_arithmetic_mem_lem_244 : ∀ f ∈ m.A V ⊤, e f ∈ W.Z V.toSubring i := m.core_arithmetic_le_lem_2526 (S := (W.Z V.toSubring i).comap e)
  (fun c u => show e _ ∈ _ from (core_arithmetic_eq_lem_6890 t h c).symm ▸ le_sup_left (a := IsAbelianHeightsLePred24 _ _) (matrix_linear_mem_lem_932 u))
  fun k => show e (m.z k) ∈ W.Z _ i by rw [← ε.symm_apply_apply k, core_arithmetic_mem_lem_562 t h]; exact schemes_curves_le_lem_324 _
theorem convex_measure_le_lem_2940 (u : IsIntegral (m.A V ⊤) f) : e f ∈ W.artinGaloisDef_822 (W.Z V.toSubring i) := u.map_of_comp_eq (e.restrict _ _ (core_arithmetic_mem_lem_244 t h)) e rfl
theorem artin_galois_eq_lem_2932 (k : g ∈ m.Γ) (f : T.R) : W.π (o.mat g) (e f) = e (T.ρ g⁻¹ f) := by
  obtain ⟨N, c, u, rfl⟩ := T.matrixLinearDef_1292 f
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ((h.iff (artin_galois_eq_lem_2514 (u j))).1 ?_).symm
  have := core_arithmetic_eq_lem_6128 t ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff (u j)).2 rfl)) g
  rwa [map_pow, m.core_arithmetic_mem_lem_118 _ _ (inv_mem k), map_pow] at this
theorem core_arithmetic_exists_lem_606 (v : ConvexMeasureNs412 M) (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) : ∀ f ∈ m.B V A, e f ∈ W.B V.toSubring M i := fun f u =>
  ⟨(matrix_linear_exists_lem_1156 L).2 fun g k => by rw [artin_galois_eq_lem_2932 t h (combinatorics_graph_le_lem_3084 t.is.1 v L k), (m.val_exists_lem_148.1 u).1 _ (inv_mem k)], convex_measure_le_lem_2940 t h (m.val_exists_lem_148.1 u).2⟩
theorem core_arithmetic_exists_lem_1032 (u : a ∈ W.Z V.toSubring i) : ∃ j, ∃ f ∈ m.A V ⊤, T.PolynomialRingsNs64 j f ∧ e f = a := by
  obtain ⟨f, k, rfl⟩ := schemes_curves_le_lem_160 (S := (m.A V ⊤).map e) (abelian_heights_le_lem_778 fun c v => ⟨_, m.matrix_linear_mem_lem_932 v, core_arithmetic_eq_lem_6890 t h c⟩) (fun l => ⟨_, m.core_arithmetic_mem_lem_880 V _, core_arithmetic_mem_lem_562 t h l⟩) u
  obtain ⟨N, b, p, q⟩ := IsMvpolyPolySuppLePred16 (fun _ => m.coeff_mem_lem_6) ⟨_, m.core_arithmetic_mem_lem_880 V (ε.symm i)⟩ (m.matrix_linear_mem_lem_1776 _) ⟨f, k⟩
  exact ⟨N, b, b.2, p, q _ (e.comp (Subring.subtype _)) (h.mvpoly_poly_eq_lem (m.matrix_linear_mem_lem_1776 _))⟩
theorem core_arithmetic_exists_lem_1198 (u : a ∈ W.artinGaloisDef_822 (W.Z V.toSubring i)) : ∃ j f, IsIntegral (m.A V ⊤) f ∧ T.PolynomialRingsNs64 j f ∧ e f = a := by
  obtain ⟨n, v⟩ := abs_eq_lem_1514 (S := (m.A V ⊤).map T.ι) ⟨_, m.core_arithmetic_mem_lem_880 V (ε.symm i), rfl⟩ (schemes_curves_prop_lem_280 (T.φ.comp ψ.toRingHom) (fun s k => artin_galois_mem_lem_808 (by
    obtain ⟨j, f, p, q, r⟩ := core_arithmetic_exists_lem_1032 t h k
    exact ⟨j, f, p, ((mul_comm _ _).trans ((h.iff q).2 r)).symm⟩)) u)
  have v' : IsIntegral (m.A V ⊤) (T.ι (m.z (ε.symm i)) ^ n * T.φ (ψ a)) :=
    v.map_of_comp_eq ((m.A V ⊤).equivMapOfInjective T.ι inj_eq_lem_352).symm.toRingHom (.id _) (RingHom.ext fun b =>
      congrArg Subtype.val (((m.A V ⊤).equivMapOfInjective T.ι inj_eq_lem_352).apply_symm_apply b))
  obtain ⟨f, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (v'.tower_top (A := T.R))
  obtain ⟨j, p, q, dp, dq, q0, w⟩ := mvpoly_poly_exists_lem_126 (ψ a)
  have d : T.PolynomialRingsNs64 n f := core_arithmetic_eq_lem_10994 q0 dq (by
    rw [show f * q = m.z (ε.symm i) ^ n * p from inj_eq_lem_352 (by rw [map_mul, map_mul, r, mul_assoc, w, map_pow])]
    exact zmod_eq_lem_358 (core_arithmetic_ne_zero_lem_506 (m.matrix_linear_mem_lem_1776 _) n) dp)
  exact ⟨n, f, isIntegral_algebraMap_iff.1 (r.symm ▸ v'), d, (h.iff d).1 ((mul_comm _ _).trans r.symm)⟩
theorem core_arithmetic_exists_lem_332 (v : ConvexMeasureNs412 M) (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) (u : a ∈ W.B V.toSubring M i) : ∃ j, ∃ f ∈ m.B V A, T.PolynomialRingsNs64 j f ∧ e f = a := by
  obtain ⟨j, f, p, q, rfl⟩ := core_arithmetic_exists_lem_1198 t h u.2
  refine ⟨j, f, m.val_exists_lem_148.2 ⟨fun g k => inj_eq_lem_352 (((h.iff (artin_galois_eq_lem_2514 q)).2 ?_).symm.trans ((h.iff q).2 rfl)), p⟩, q, rfl⟩
  rw [← (matrix_linear_exists_lem_1156 L).1 u.1 _ (inv_mem k), artin_galois_eq_lem_2932 t h (combinatorics_graph_le_lem_3084 t.is.1 v L (inv_mem k)), inv_inv]
omit t h
theorem convex_measure_eq_lem_2560 : IsAbsIffPred12 := fun _ _ _ _ _ _ m _ _ _ _ _ _ t _ _ n _ =>
  let ⟨_, h⟩ := expDef_4 t n
  ⟨⟨fun u => let ⟨j, f, p, q, r⟩ := core_arithmetic_exists_lem_1032 t h u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ core_arithmetic_mem_lem_244 t h f p⟩,
    ⟨fun u => let ⟨j, f, p, q, r⟩ := core_arithmetic_exists_lem_1198 t h u; ⟨j, f, m.val_exists_lem_148.2 ⟨core_arithmetic_exists_lem_1114 f, p⟩, q, (h.iff q).2 r⟩,
      fun ⟨_, _, p, q, r⟩ => (h.iff q).1 r ▸ convex_measure_le_lem_2940 t h (m.val_exists_lem_148.1 p).2⟩, fun _ _ v L =>
    ⟨fun u => let ⟨j, f, p, q, r⟩ := core_arithmetic_exists_lem_332 t h v L u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ core_arithmetic_exists_lem_606 t h v L f p⟩⟩

end PureShimura.PolynomialRingsNs526.PolynomialRingsNs1210
