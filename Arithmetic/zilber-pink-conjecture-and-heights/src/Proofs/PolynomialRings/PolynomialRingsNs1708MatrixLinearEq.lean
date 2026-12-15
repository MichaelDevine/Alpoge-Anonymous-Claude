import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.ArtinGalois.PolynomialRingsNs1708SumIff76
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.KPolynomialRingsNs1906
import Proofs.MatrixLinear.PMatrixLinearEqPart5

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1708
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 PureShimuraBounds.K.P
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 AlgebraicNumbers)
open CoreArithmeticNs3762 (WittSubspaceNs8 coeff_deg_sum_mem_lem)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 IsMatrixLinearEqPred1538 IsMultiplicativeSpectrumPoint GeneralPosition IsPolynomialRingsExistsPred142 IsMatrixLinearExistsPred330)
variable {s : Sc} {i j k R R' N n : ℕ} {α β γ σ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℂ γ] [Fintype σ] {a : α} {u : β} {c : ℂ}
theorem matrix_linear_eq_lem_7370 (h : ArtinGaloisNs2632 ℂ R a u) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' a u := fun x => (h x).imp fun _ p => ⟨polynomial_rings_eq_lem_1320 p.1 l, p.2⟩
theorem polynomial_rings_eq_lem_1490 (h : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 i) a u) (l : i ≤ j := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 j) a u := matrix_linear_eq_lem_7370 h (s.up l)
theorem polynomial_rings_eq_lem_1738 {f : σ → β} (h : ∀ i, ArtinGaloisNs2632 ℂ R a (f i)) : ArtinGaloisNs2632 ℂ R a f := fun x => h x.1 x.2
theorem polynomial_rings_eq_lem_4326 {v : γ} (h : ArtinGaloisNs2632 ℂ R a u) (h' : ArtinGaloisNs2632 ℂ R a v) : ArtinGaloisNs2632 ℂ R a (u, v) := Sum.rec h h'
theorem polynomial_rings_exists_lem_258 {G : CoreArithmeticNs1920 N ℂ} (h : ∀ i j, ArtinGaloisNs2632 ℂ R a (G i j)) : ArtinGaloisNs2632 ℂ R a G := fun x => h x.1 x.2.1 x.2.2

variable (r1 : IsMatrixLinearEqPred1538 s.F) (a2 : ∀ x, A 2 x ≤ s.F x)
include r1
theorem core_arithmetic_eq_lem_154 (φ : β → ℂ → ℂ) [h : CoreArithmeticNs226 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a u) (e : φ u c = 0)
    (o : ∃ t, φ u t ≠ 0) (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) a c := by
  have h' := h.up (l.trans l')
  have c1 := (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h'.c).le
  rw [s.computable_eq_lem_30]
  exact r1 α β _ (s.abs_lt_lem_418 k) (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 c1).le (CoreArithmeticNs1070.r c1).le a u c hu (polynomial_rings_eq_lem_2100 h'.h e o)
theorem coreArithmeticDef_584 (φ : β → ℂ) [h : CoreArithmeticNs226 ℂ s (fun p : (α × β) × ℂ => p.2 - φ p.1.2) j] (hu : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a u)
    (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) a (φ u) :=
  core_arithmetic_eq_lem_154 r1 (fun u t => t - φ u) (h := h) hu (sub_self _) ⟨φ u + 1, by simp⟩ l l'
theorem val_iff_lem_160 [CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) 1] [CoreArithmeticNs1070 s n 1] {x y z w : ℂ} (o : x * (y * z) ^ n = w) (i : y * z ≠ 0) (hy : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a y) (hz : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a z)
    (l : 20 ≤ k) : (ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a w → ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) a x) ∧ (ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a x → ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) a w) := by
  have e : (x + 1) * (y * z) ^ n - w ≠ 0 := by rw [add_mul, o, one_mul, add_sub_cancel_left]; exact pow_ne_zero _ i
  refine ⟨fun h => core_arithmetic_eq_lem_154 r1 (fun (u : ℂ × ℂ × ℂ) t => t * (u.2.1 * u.2.2) ^ n - u.1) (polynomial_rings_eq_lem_4326 h (polynomial_rings_eq_lem_4326 hy hz)) (sub_eq_zero.2 o) ⟨x + 1, e⟩,
    fun h => ?_⟩
  have := coreArithmeticDef_584 r1 (fun u : ℂ × ℂ × ℂ => u.1 * (u.2.1 * u.2.2) ^ n) (polynomial_rings_eq_lem_4326 h (polynomial_rings_eq_lem_4326 hy hz))
  rw [← o]
  exact this
include a2
theorem fin (S : β → ℂ → Prop) [h : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ (p : (α × β) × ℂ) => S p.1.2 p.2) j] (hu : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a u) (e : S u c)
    (o : {t | S u t}.Countable) (l : j ≤ k := by decide) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 2)) a c := by
  have h' := h.up l
  have c1 := (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h'.c).le
  have w := ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 (α × β) ℂ _ (s.abs_lt_lem_418 k) c1 (CoreArithmeticNs1070.r h'.c).le _ h'.h () (a, u) c e).2 o).1
  have c2 := c1.trans (s.up (j := k + 1))
  rw [s.computable_eq_lem_30]
  exact r1 α β _ (s.abs_lt_lem_418 _) (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 c2).le (CoreArithmeticNs1070.r c2).le a u c (polynomial_rings_eq_lem_1490 hu) (matrix_linear_eq_lem_7370 w ((a2 _).trans (s.computable_eq_lem_30 k).ge))
variable [ArtinGaloisNs1484 artinGaloisDef_1422 s] [CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) 1] [CoreArithmeticNs1070 s N 0]
theorem IsSubmoduleMatrixMatrixIffPred {G Y : CoreArithmeticNs1920 N ℂ} {r v : IsPolynomialRingsEqPred490 N ℂ} (e : r ᵥ* G = v) (y : G * Y = 1) (hG : ∀ i j, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 30) a (G i j))
    (core_arithmetic_eq_lem_15176 : ∀ i, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 30) a (v i)) (i : Fin N) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 32) a (r i) :=
  fin r1 a2 (fun (u : CoreArithmeticNs1920 N ℂ × IsPolynomialRingsEqPred490 N ℂ) t => ∃ r : IsPolynomialRingsEqPred490 N ℂ, r ᵥ* u.1 = u.2 ∧ r i = t) (polynomial_rings_eq_lem_4326 (polynomial_rings_exists_lem_258 hG) (polynomial_rings_eq_lem_1738 core_arithmetic_eq_lem_15176)) ⟨r, e, rfl⟩
    ((Set.countable_singleton (r i)).mono fun t ⟨r', e', q⟩ => q.symm.trans (congrFun (by
      rw [← vecMul_one r', ← vecMul_one r, ← y, ← vecMul_vecMul, ← vecMul_vecMul, e]
      exact congrArg (· ᵥ* Y) e') i))
theorem val {L : MatrixMatrixSumStruct N} [PolynomialRingsNs1906 s L 0] [CoreArithmeticNs1070 s R 0] {Q : MvPolynomial (Fin N) ℤ} (q : MatrixLinearNs466 R Q) (o : 1 ≤ R) {cc : Fin N → CoreArithmeticNs1920 N ℂ} {G g : CoreArithmeticNs1920 N ℂ}
    (𝒟 : Finset (CoreArithmeticNs1920 N ℚ)) (d : ∀ h, Lie.MatrixLinearNs34 L h → ∃ δ ∈ 𝒟, ∃ k, artin_galois_le_lem_2234 (Int.castRingHom ℂ) k Q = MvPolynomial.map (Int.castRingHom ℂ) Q ∧
      h = k * coeff_deg_sum_mem_lem δ) (det_eq_lem_344 : IsUnit g) (convexMeasureDef_662 : ∀ x, g * cont_eq_lem_14 cc x = ad L ℂ (g *ᵥ x) * g) (hc : ∀ j i k, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 60) a (cc j i k))
    (hG : ∀ i j, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 60) a (G i j)) (e) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 62) a ((artin_galois_le_lem_2234 (Int.castRingHom ℂ) (g * G) Q).coeff e) := by
  have dg := mvpoly_poly_coeff_mem_lem_2 ((mvpoly_poly_tot_deg_le_lem_62 (Int.castRingHom ℂ) (g * G) Q).trans q.1)
  have u := (isUnit_iff_isUnit_det _).1 det_eq_lem_344
  by_cases m : e ∈ Set.range (mvpolyPolyDef_182 : CoreArithmeticNs2062 (Fin N) R → _)
  · obtain ⟨m, rfl⟩ := m
    have p : PolynomialRingsNs8 R (MvPolynomial.map (Int.castRingHom ℂ) Q) := ⟨(Finset.sup_mono (support_map_subset _ Q)).trans q.1,
      fun m => by rw [MvPolynomial.coeff_map]; exact polynomial_rings_le_of_abs_lem_8 (q.2 m) o⟩
    have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := s) p
    refine fin r1 a2 (fun (u : (Fin N → CoreArithmeticNs1920 N ℂ) × CoreArithmeticNs1920 N ℂ) t => ∃ (g : CoreArithmeticNs1920 N ℂ) (f : CoreArithmeticNs2062 (Fin N) R → ℂ), (IsUnit g.det ∧
      ∀ x : IsPolynomialRingsEqPred490 N ℂ, g * ∑ i, x i • u.1 i = ad L ℂ (g *ᵥ x) * g) ∧ (∀ x : IsPolynomialRingsEqPred490 N ℂ, eval x (combinatorics_graph_eq_lem_5482 f) =
        eval ((g * u.2) *ᵥ x) (MvPolynomial.map (Int.castRingHom ℂ) Q)) ∧ f m = t) (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_1738 fun j => polynomial_rings_exists_lem_258 (hc j)) (polynomial_rings_exists_lem_258 hG))
      ⟨g, _, ⟨u, convexMeasureDef_662⟩, fun x => (congrArg _ dg).trans (mvpoly_poly_eq_lem_960 _ _ _ x), rfl⟩
      ((𝒟.finite_toSet.image fun δ => (artin_galois_le_lem_2234 (Int.castRingHom ℂ) (coeff_deg_sum_mem_lem δ * g * G) Q).coeff (mvpolyPolyDef_182 m)).countable.mono ?_)
    rintro _ ⟨g', f, ⟨u', l'⟩, e, rfl⟩
    obtain ⟨δ, p, k, w, t⟩ := d (g' * g⁻¹) ⟨((isUnit_iff_isUnit_det _).2 u').mul (isUnit_nonsing_inv_iff.2 det_eq_lem_344), mvpoly_poly_ne_zero_lem_320 u convexMeasureDef_662 l'⟩
    refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff (mvpolyPolyDef_182 m)) ?_) (coeff_eq_zero_lem_318 f m)⟩
    refine Eq.trans ?_ (MvPolynomial.funext fun x => (mvpoly_poly_eq_lem_960 _ (g' * G) Q x).trans (e x).symm)
    show _ = artin_galois_le_lem_2234 _ _ _
    rw [← nonsing_inv_mul_cancel_right _ g' u, t, mul_assoc k, mul_assoc k, matrix_linear_eq_lem_10842 _ k, w, matrix_linear_eq_lem_1518]
  · rw [show (artin_galois_le_lem_2234 (Int.castRingHom ℂ) (g * G) Q).coeff e = 0 from (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff e) dg.symm).trans (mvpoly_poly_coeff_eq_zero_lem_10 _ m)]
    exact polynomial_rings_eq_lem_1490 (core_arithmetic_eq_lem_154 r1 (fun (_ : CoreArithmeticNs1920 N ℂ) t => t) (polynomial_rings_exists_lem_258 hG) rfl ⟨1, one_ne_zero⟩)
omit a2 [ArtinGaloisNs1484 artinGaloisDef_1422 s] in
theorem matrix_linear_exists_lem_284 [CoreArithmeticNs1070 s n 0] {B : Type} [CommRing B] {P : MatrixLinearNs1610 B N n} (ok : P.ConvexMeasureSitesNs2) (ε : B →+* ℂ) {w : Fin N → List (Fin n)} {b : Fin N → Fin n}
    (bs : ∀ i, (w i).length ≤ 2 ∧ P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i) = Pi.single i 1) (hd : ∀ k i x, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a (ε x) → ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) a (ε (P.d i x)))
    (hj : ∀ u e i, u.length ≤ 3 → ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 32) a (ε (P.mvpoly_poly_ideal_eq_zero_lem_10 u e i)))
    (linear_recurrence_eq_lem_500 : ∀ b j k, (P.l b ᵥ* P.c j) k = ∑ i, (P.l i k * P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b j - P.l i j * P.mvpoly_poly_ideal_eq_zero_lem_10 [i] b k)) :
    (∀ i j k, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 32) a (ε (P.Γ i j k))) ∧ ∀ j i k, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 37) a (ε (P.c j i k)) := by
  have g : ∀ i j k, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 32) a (ε (P.Γ i j k)) := fun i j k => by
    have := hj (i :: w j) (b j) k (Nat.succ_le_succ (bs j).1)
    rwa [show P.mvpoly_poly_ideal_eq_zero_lem_10 (i :: w j) (b j) k = P.d i (P.mvpoly_poly_ideal_eq_zero_lem_10 (w j) (b j) k) + (P.mvpoly_poly_ideal_eq_zero_lem_10 (w j) (b j) ᵥ* P.Γ i) k from rfl, (bs j).2, single_one_vecMul,
      Pi.single_apply, apply_ite (P.d i), Derivation.map_one_eq_zero, map_zero, ite_self, zero_add] at this
  have t : ∀ u e j k, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (33 + 2 * u.length)) a (ε ((P.mvpoly_poly_ideal_eq_zero_lem_10 u e ᵥ* P.c j) k)) := fun u e => by
    induction u with
    | nil =>
      intro j k
      have := coreArithmeticDef_584 r1 (fun u : (IsPolynomialRingsEqPred490 n ℂ × IsPolynomialRingsEqPred490 n ℂ) × IsPolynomialRingsEqPred490 n ℂ × IsPolynomialRingsEqPred490 n ℂ => ∑ i, (u.1.1 i * u.1.2 i - u.2.1 i * u.2.2 i))
        (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_1738 fun i => hj [] i k (by simp)) (polynomial_rings_eq_lem_1738 fun i => hj [i] e j (by simp)))
          (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_1738 fun i => hj [] i j (by simp)) (polynomial_rings_eq_lem_1738 fun i => hj [i] e k (by simp))))
      rw [show P.mvpoly_poly_ideal_eq_zero_lem_10 [] e = P.l e from rfl, linear_recurrence_eq_lem_500]
      simp only [map_sum, map_sub, map_mul]
      exact this
    | cons i u ih =>
      intro j k
      have := coreArithmeticDef_584 r1 (k := 33 + 2 * u.length + 1) (fun u : ℂ × (IsPolynomialRingsEqPred490 N ℂ × IsPolynomialRingsEqPred490 N ℂ) × IsPolynomialRingsEqPred490 N ℂ × IsPolynomialRingsEqPred490 N ℂ =>
        u.1 + (∑ p, u.2.1.1 p * u.2.1.2 p + ∑ p, u.2.2.1 p * u.2.2.2 p)) (polynomial_rings_eq_lem_4326 (hd _ i _ (ih j k))
          (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_1738 fun p => polynomial_rings_eq_lem_1490 (ih j p)) (polynomial_rings_eq_lem_1738 fun p => polynomial_rings_eq_lem_1490 (g i p k)))
            (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_1738 fun p => polynomial_rings_eq_lem_1490 (g i p j)) (polynomial_rings_eq_lem_1738 fun p => polynomial_rings_eq_lem_1490 (ih p k)))))
      rw [show P.mvpoly_poly_ideal_eq_zero_lem_10 (i :: u) e = P.d i ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 u e + P.mvpoly_poly_ideal_eq_zero_lem_10 u e ᵥ* P.Γ i from rfl, matrix_linear_eq_lem_192 _ _ _ _ j k (ok.deriv_sum_eq_of_coeff_lem i j)]
      simp only [map_add, map_sum, map_mul]
      exact this
  refine ⟨g, fun j i k => ?_⟩
  have := t (w i) (b i) j k
  have l := (bs i).1
  rw [(bs i).2, single_one_vecMul] at this
  exact polynomial_rings_eq_lem_1490 this
end PureShimuraBounds.C.PolynomialRingsNs1708
