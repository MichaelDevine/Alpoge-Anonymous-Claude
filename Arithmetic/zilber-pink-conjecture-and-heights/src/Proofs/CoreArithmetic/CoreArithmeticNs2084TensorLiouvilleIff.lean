import Proofs.CoreArithmetic.CoreArithmeticNs2084CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs1984PolynomialRingsNs2168

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K CoreArithmeticNs1734.X SchemesCurvesNs592 IsLocalRing
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MatrixLinearNs1452 (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U V : SchemesCurvesNs794 p W m} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l}
theorem tensor_liouville_iff_of_ideal_lem (w : SchemesCurvesNs410 p W) (sum_eq_lem_1098 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (el : IsIdealExistsPred70) {π} (a : MatrixLinearNs2814 U V π) (artin_galois_mem_lem_526 : π.Finite) {𝒪 : Set (V.S →+* W)} {y} (s : y ∈ U.CoreArithmeticStepNs2)
    (h : ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z (π f)) → (p : W) ∣ y f) : ∃ z ∈ V.CoreArithmeticStepNs2, z.comp π = y ∧ ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z f) → (p : W) ∣ z f := by
  algebraize [π]
  have := w.2.2.1.isPrime
  obtain ⟨Q, q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((polynomial_rings_eq_lem_4420 p W).comap y) (⨅ z ∈ 𝒪, (polynomial_rings_eq_lem_4420 p W).comap z) fun f k =>
    mem_span_singleton.2 (h f fun z o => mem_span_singleton.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 k z) o))
  obtain ⟨𝔪, IsMatrixLinearLePred76, le⟩ := Q.exists_le_maximal hq.ne_top
  obtain ⟨z, sz, rfl⟩ := (sum_eq_lem_1098 p W m V w).2.2.1 𝔪 IsMatrixLinearLePred76
  obtain ⟨z', ⟨u, v⟩, -⟩ := el p _ _ W π w.1 V.pad ((matrix_linear_eq_lem_9940 p W m U w).1 V π a) _ w.2.1.2 (mem_span_singleton_self _) y ((mk _).comp z)
    (RingHom.ext fun f => Ideal.Quotient.eq.2 (by
      have : z (π _) ∈ polynomial_rings_eq_lem_4420 p W := le (e.ge (show y (f - U.j (y f)) ∈ polynomial_rings_eq_lem_4420 p W by
        rw [map_sub, show y (U.j _) = _ from DFunLike.congr_fun s _]; exact (sub_self (y f)).symm ▸ zero_mem _))
      rwa [map_sub, map_sub, show z (π (U.j _)) = _ from DFunLike.congr_fun ((a.combinatoricsGraphDef_306 z).trans sz) _] at this))
  exact ⟨z', (a.combinatoricsGraphDef_306 z').symm.trans (v ▸ s), v, fun f k => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun u f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (q (Ideal.mem_iInf.2 fun z => Ideal.mem_iInf.2 fun o =>
      mem_span_singleton.2 (k z o)))))))⟩
theorem cen (δ : MatrixLinearNs1452.MatrixLinearNs2.CoreArithmeticNs654 H A) {π g : CoreArithmeticNs1920 n A} (h : ∀ y, Commute π (ad H.L A y)) (m : g ∈ G H ⊤ ⊤) : Commute π g := by
  refine MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := Commute π) (fun u _ => Matrix.ext fun a b => ?_) (fun i _ _ a _ => ((Commute.one_right π).add_right
    ((h _).smul_right a)).add_right (((h _).pow_right 2).smul_right _)) (fun _ _ => Commute.mul_right) m
  rw [MatrixLinearNs1452.MatrixLinearNs2.artin_galois_eq_lem_1714, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a = H.wt b
  · rw [c]
  obtain ⟨k, c⟩ := Function.ne_iff.1 c
  obtain ⟨y, e⟩ := δ.tot_deg_ne_zero_lem_2 (MatrixLinearNs1452.core_arithmetic_eq_zero_lem_442 (Pi.single k 1))
  have := congrFun₂ (e ▸ h y).eq a b
  simp only [MatrixLinearNs1452.matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, dotProduct_single, mul_one] at this
  rw [(δ.sep a b k (sub_ne_zero.2 c)).mul_right_eq_zero.1 (show _ * π a b = 0 by push_cast; linear_combination -this), mul_zero, mul_zero]
end

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' M : ℕ} {a : CoreArithmeticNs3552 e L} {c : CoreArithmeticNs3552 e L'} {θ : CoreArithmeticNs1920 D.n ℚ}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {E : ArtinGaloisNs1316 e}
theorem core_arithmetic_eq_lem_10286 {S} (h : CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 S θ) : CoreArithmeticNs170 D p θ := let ⟨j, h⟩ := h.1
  ⟨_, (((combinatorics_graph_prop_lem_2 (p := p)).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.tac_step_26.2.2.1)).symm).pow_left j, h⟩
theorem sum_exists_lem_12 (eps : SumStruct6) (ha : a ∈ e.𝒜 L) : ∃ (n : ℕ) (u v : Fin n → a.R), (∀ x : a.R →+* e.w.V, IsUnit (∑ l, x (u l) * x (v l))) ∧
    ∀ x x' y E E', a.ArtinGaloisNs2186 x y E → a.ArtinGaloisNs2186 x' y E' → IsUnit (∑ l, x (u l) * x' (v l)) → x = x' := by
  obtain ⟨i, f, co, -⟩ := e.val_fld_2590.fn L a ha
  obtain ⟨h, m, measurableDef_2⟩ := e.val_fld_2590.eta L a ha i f co
  obtain ⟨n, u, v, s, t⟩ := eps _ _ _ measurableDef_2
  choose u' hu using fun l => Ideal.Quotient.mk_surjective (u l)
  choose v' core_arithmetic_eq_lem_15176 using fun l => Ideal.Quotient.mk_surjective (v l)
  let r : (a.R →+* e.w.V) → a.R ⧸ polynomial_rings_eq_lem_4420 p a.R →+* ResidueField e.w.V := fun x =>
    Ideal.quotientMap _ x (ideal_le_lem_20 x (map_natCast x p ▸ ideal_mem_lem_164 e.toLoc))
  have k : ∀ x x' : a.R →+* e.w.V, residue _ (∑ l, x (u' l) * x' (v' l)) = ∑ l, r x (u l) * r x' (v l) := fun x x' => by
    simp only [map_sum, map_mul, ← hu, ← core_arithmetic_eq_lem_15176]; rfl
  refine ⟨n, u', v', fun x => (residue_ne_zero_iff_isUnit _).1 (by
    rw [k]; simp only [← map_mul (r x), ← map_sum (r x)]; rw [s, map_one]; exact one_ne_zero), fun x x' y E E' o o' z => statement_type_bridge o' o (fun g => ?_) |>.symm⟩
  have b : Set.EqOn (r x) (r x') (Set.range fun j => mk _ (f j)) := Set.forall_mem_range.2 fun j =>
    congrArg (residue _) (Subtype.ext (((co _ _ _ o).2 j).trans ((co _ _ _ o').2 j).symm))
  exact Ideal.Quotient.eq.1 (sub_eq_zero.1 ((k x x' ▸ z.map (residue _)).mul_right_eq_zero.1 (t _ (r x) (r x') (RingHom.ext fun g =>
    RingHom.eqOn_set_closure (Set.insert_subset (congrArg (fun u : _ˣ => u⁻¹.1) (Units.ext (RingHom.eqOn_set_closure b m) :
      Units.map (r x).toMonoidHom h = Units.map (r x').toMonoidHom h)) b) g.2) (mk _ g))))
variable (a) in
def CoreArithmeticNs842 (ξ : a.R →+* e.w.V) (θ : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ ω Γ, IsUnit (ξ ω) ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ Γ ∧ ∀ x y E, a.ArtinGaloisNs2186 x y E → mvpoly_poly_eq_lem_4 θ y = y → IsUnit (x ω) →
  E * coeff_deg_sum_mem_lem θ = (Γ.map x).map e.w.V.subtype * E
theorem core_arithmetic_eq_lem_20802 (g : GL (Fin e.s.N) c.R) {x : c.R →+* e.w.V} {Γ : CoreArithmeticNs1920 e.s.N c.R} (h : (g.1.map x).map e.w.V.subtype * E * coeff_deg_sum_mem_lem θ =
    (Γ.map x).map e.w.V.subtype * E) : E * coeff_deg_sum_mem_lem θ = ((g⁻¹.1 * Γ).map x).map e.w.V.subtype * E := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, matrix_linear_eq_lem_2140, matrix_prime_eq_lem_4,
    Matrix.one_mul]
namespace CoreArithmeticNs1236
variable (κ : CoreArithmeticNs1236 e)
include κ
theorem deep (eps : SumStruct6) (i : CoreArithmeticNs3762.IsArtinGaloisExistsPred334 e.w 𝒞 y) {s : Set (CoreArithmeticNs1920 D.n ℚ)} (f : s.Finite) : (∀ θ ∈ s, CoreArithmeticNs170 D p θ ∧ mvpoly_poly_eq_lem_4 θ y = y) →
    ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ ξ E, a.ArtinGaloisNs2186 ξ y E ∧ ∀ θ ∈ s, CoreArithmeticNs842 a ξ θ := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact fun _ => let ⟨a, m, ξ, E, o⟩ := e.val_fld_2590.cover 1 y (Nat.coprime_one_left p) i
      ⟨1, Nat.coprime_one_left p, a, m, ξ, E, o, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert]
    rintro ⟨h, h'⟩
    obtain ⟨M, matrixDef_390, a, ha, ξ, E, o, q⟩ := ih h'
    obtain ⟨M', c', c, hc, η, g, η', g', ζ, E', o₁, o₂, rfl, e₂, core_arithmetic_eq_lem_3926⟩ := κ.submodule_abs_le_of_matrix_lem matrixDef_390 ha o h.1 h.2
    have gi := inv_eq_right_inv g.mul_inv ▸ linear_recurrence_eq_lem_872 (matrix_linear_eq_lem_2590 o₁)
    refine ⟨M', c', c, hc, ζ, E', core_arithmetic_eq_lem_3926, Set.forall_mem_insert.2 ⟨?_, fun θ m => ?_⟩⟩
    · obtain ⟨n, u, v, s, t⟩ := sum_exists_lem_12 eps ha
      have k : ∀ x : c.R →+* e.w.V, x (∑ l, η (u l) * η' (v l)) = ∑ l, x.comp η (u l) * x.comp η' (v l) := by simp
      refine ⟨∑ l, η (u l) * η' (v l), _, by rw [k, e₂]; exact s _, linear_recurrence_eq_lem_954 gi (matrix_linear_eq_lem_2590 o₂), fun x y E o f z => core_arithmetic_eq_lem_20802 g ?_⟩
      obtain ⟨E₂, w, w'⟩ := matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o₂ o
      have r := matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o₁ o
      rw [f] at w
      rw [t _ _ _ _ _ r w (k x ▸ z)] at r
      rw [← w', matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 w r]
    obtain ⟨ω, Γ, u, b, t⟩ := q θ m
    exact ⟨η ω, _, u, linear_recurrence_eq_lem_954 gi (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 b η) (matrix_linear_eq_lem_2590 o₁)), fun x y E o f z => core_arithmetic_eq_lem_20802 g (by
      rw [t _ _ _ (matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 o₁ o) f z, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]; rfl)⟩
theorem polynomial_rings_dvd_of_mvpoly_poly_lem {w : e.W} (h : IsUnit (e.ι w)) : ¬ (p : e.W) ∣ w := fun d => ideal_mem_lem_164 e.toLoc (isUnit_of_dvd_unit (schemes_curves_dvd_lem_12 e.ι d) h)
end CoreArithmeticNs1236

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
