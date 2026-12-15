import Proofs.ArtinGalois.ArtinGaloisNs2258PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2258
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {K : Type} [Field K]

def sum_ne_zero_of_abs_lem (A : Subring K) : Filter (ValuationSubring K) where
  sets := {S | ∃ σ ∈ A, σ ≠ 0 ∧ ∀ W : ValuationSubring K, A ≤ W.toSubring → (∀ q : ℚ, (q : K) ∈ W) → σ⁻¹ ∈ W → W ∈ S}
  univ_sets := ⟨1, one_mem _, one_ne_zero, fun _ _ _ _ => trivial⟩
  sets_of_superset := fun ⟨σ, h, h0, H⟩ e => ⟨σ, h, h0, fun W a b c => e (H W a b c)⟩
  inter_sets := fun ⟨σ, h, h0, H⟩ ⟨σ', h', h_deriv_hyp_28, H'⟩ => ⟨σ * σ', mul_mem h h', mul_ne_zero h0 h_deriv_hyp_28, fun W a b c =>
    ⟨H W a b (by convert mul_mem (show σ' ∈ W from a h') c using 1; field_simp),
      H' W a b (by convert mul_mem (show σ ∈ W from a h) c using 1; field_simp)⟩⟩

structure Full (𝓕 : Filter (ValuationSubring K)) : Prop where
  mem : ∀ a, ∀ᶠ W in 𝓕, a ∈ W
  rat : ∀ᶠ W in 𝓕, ∀ q : ℚ, (q : K) ∈ W

theorem artin_galois_eq_lem_650 (A : Subring K) [Algebra.IsAlgebraic A K] : Full (sum_ne_zero_of_abs_lem A) := by
  refine ⟨fun a => ?_, 1, one_mem _, one_ne_zero, fun _ _ h _ => h⟩
  obtain ⟨p, h0, h⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) a
  have i : Function.Injective (algebraMap A K) := Subtype.val_injective
  refine ⟨p.leadingCoeff, Subtype.property _, by simpa using h0, fun W hA _ hσ => ?_⟩
  refine linear_recurrence_mem_of_coeff_val_lem W ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [eval_map_algebraMap, h])
  · rw [coeff_map]; exact hA (Subtype.property _)
  · rwa [leadingCoeff_map_of_injective i]

variable {𝓕 : Filter (ValuationSubring K)} (F : Full 𝓕)
include F

theorem Full.coeff (p : K[X]) : ∀ᶠ W in 𝓕, ∀ i, p.coeff i ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.mem (p.coeff i)] with W h i
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e)

theorem Full.poly_supp_coeff_eventually_lem (p : K[X][Y]) : ∀ᶠ W in 𝓕, ∀ i j, (p.coeff i).coeff j ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.coeff (p.coeff i)] with W h i j
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e) j

theorem Full.mvpoly_poly_finrank_eq_zero_lem {n : ℕ} (ρ : Fin n → K) (j : Fin n) : ∀ᶠ W in 𝓕, mvpoly_poly_finrank_eq_zero_lem ρ j ≤ W.toSubring := by
  filter_upwards [F.rat, eventually_all.2 fun i => F.mem (ρ i / ρ j)] with W h h'
  refine Subring.closure_le.2 ?_
  rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
  exacts [h q, h' i]

variable {L : Type} [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct248) {f x : L}
include h

theorem Full.comp (hf : Transcendental K f) (z : L) : ∀ᶠ W in 𝓕, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, z ∈ V.V := by
  obtain ⟨H, h0, r⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 hf z
  have i : Function.Injective (aeval f : K[X] →ₐ[K] L).toRingHom := transcendental_iff_injective.1 hf
  have convexMeasureDef_642 : H.leadingCoeff ≠ 0 := by simpa using h0
  filter_upwards [F.rat, F.poly_supp_coeff_eventually_lem H, F.mem H.leadingCoeff.leadingCoeff⁻¹] with W hq hc hl V hV
  obtain ⟨-, v, -, g⟩ := (h.basic K L W hq).2.2.1 V
  have g := (g f hV).2
  refine linear_recurrence_mem_of_coeff_val_lem V.V ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [← artin_galois_eq_lem_5316, r])
  · rw [coeff_map]; exact (g _).2 (hc n)
  rw [leadingCoeff_map_of_injective i]
  change (aeval f H.leadingCoeff)⁻¹ ∈ V.V
  obtain ⟨a, e⟩ := v (aeval f H.leadingCoeff)
  have : aeval f (C a⁻¹ * H.leadingCoeff) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, map_mul, e, aeval_C, map_inv₀, map_inv₀]
    exact inv_mul_le_one_of_le₀ le_rfl zero_le
  have := mul_mem ((g _).1 this H.leadingCoeff.natDegree) hl
  rw [coeff_C_mul, coeff_natDegree, mul_inv_cancel_right₀ (by simpa using convexMeasureDef_642), ← V.above a⁻¹,
    ← V.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← e, ← map_inv₀, V.V.valuation_le_one_iff] at this
  exact this

theorem Full.artin_galois_eventually_lem_78 (hf : Transcendental K f) (hx : Transcendental K x) : ∀ᶠ W in 𝓕, tot_deg_sum_prod_exists_lem W f ⊆ tot_deg_sum_prod_exists_lem W x := by
  have := separable_exists_lem_6 hf
  obtain ⟨d, hd⟩ := polynomial_rings_eq_lem_6832 hf
  have d0 : d ≠ 0 := fun e => by simp [e] at hd
  filter_upwards [F.rat, F.comp h hf x, F.comp h hf (d x)⁻¹] with W hq h1 h2 V hV
  obtain ⟨c, -, b, -⟩ := h.basic K L W hq
  obtain ⟨_, -, b, -⟩ := b V
  obtain ⟨-, -, δ, -, e⟩ := h.derive K L W hq d d0 V f hV
  obtain ⟨m, e⟩ := e x (h1 V hV)
  rw [hd, div_one] at m e
  refine (b x).2 (artin_galois_iff_lem_116.2 fun ⟨a, ha⟩ => ?_)
  have := V.zmod_le_lem_74 m (h2 V hV)
  rw [mul_inv_cancel₀ (schemes_curves_ne_zero_lem_158 d0 hx), V.ideal_iff_lem_106, e, ← ha, δ.map_algebraMap, zero_mul] at this
  exact one_ne_zero this

theorem Full.core_arithmetic_eq_lem_236 (hf : Transcendental K f) (Q : CoreArithmeticNs226 K L) (hx : Q.1 x ≤ 1) : ∀ᶠ W in 𝓕, x ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) := by
  obtain ⟨φ, m, tr, hφ⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), Transcendental K φ ∧ Q.1 φ ≤ 1 := by
    rcases le_total (Q.1 f) 1 with e | e
    · exact ⟨f, by simp, hf, e⟩
    · exact ⟨f⁻¹, by simp, artin_galois_exists_lem_722 hf, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ e⟩
  obtain ⟨w, hw, H⟩ := core_arithmetic_ne_zero_lem_692 tr Q hφ hx
  filter_upwards [F.rat, F.comp h tr w, F.comp h tr (w * x), F.mem (Q.ev φ), F.mem (Q.ev w), F.mem (Q.ev w⁻¹)]
    with W hq h1 h2 h3 h4 h5
  obtain ⟨-, -, -, c1, c2, -⟩ := h.closure K L W hq φ tr
  have s := fun z => (((h.basic K L W hq).2.2.2.2 Q).2 z).2.1
  refine Subring.subset_closure ⟨φ, m, (s φ).2 ⟨hφ, h3⟩, w, (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).1, h1⟩, ?_,
    (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).2, h2⟩⟩
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun e => by simp [e] at hw
  have a := ((SchemesCurvesStruct118 W Q).valuation_le_one_iff _).2 ((s w⁻¹).2 ⟨by simp [hw], h5⟩)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 polynomial_rings_lt_lem_158)] at a
  exact (((SchemesCurvesStruct118 W Q).valuation_le_one_iff _).2 ((s w).2 ⟨hw.le, h4⟩)).antisymm a

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2258
