import Proofs.ArtinGalois.ArtinGaloisNs858ArtinGaloisNe
import Proofs.ArtinGalois.ArtinGaloisNs858MatrixLinearNs816

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} [H : CoreArithmeticNs104 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}
  {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

theorem val_abs_exists_lem (hz : z ∈ tendsto_eq_lem_112 W.toSubring f) : gen W.toSubring {f, z} ≤ tendsto_eq_lem_112 W.toSubring f :=
  ideal_eventually_lem.2 ⟨fun _ => core_arithmetic_mem_lem_386, by rintro _ (rfl | rfl); exacts [core_arithmetic_mem_lem_604, hz]⟩

include ν in
theorem SchemesCurvesNs6.mvpolyPolyDerivDef {a : W} (c : SchemesCurvesNs6 f z b a) : ∃ r ∈ gen W.toSubring {f, z}, b.ring.valuation r = 1 ∧
    ∀ x ∈ tendsto_eq_lem_112 W.toSubring f, r * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2⟩ := H.h.finite K L W H.rat f ν.tr
  set A := gen W.toSubring {f, z}
  have AB : A ≤ tendsto_eq_lem_112 W.toSubring f := val_abs_exists_lem c.mem
  have OptimalSubvarieties : A ≤ b.ring.toSubring := fun x hx => log_height_finrank_log_le_lem ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem (AB hx))
  have sp (x) : x ∈ Submodule.span A (s : Set L) ↔ x ∈ tendsto_eq_lem_112 W.toSubring f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h using Submodule.span_induction with
      | mem x h => exact h1 h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact mul_mem (AB a.2) h
    · have := h2 x h
      clear h
      induction this using Submodule.span_induction with
      | mem x h => exact Submodule.subset_span h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact Submodule.smul_mem _ (⟨a, matrix_linear_eq_lem_1564 le_rfl (by simp) a.2⟩ : A) h
  let I : Ideal A := (maximalIdeal b.ring).comap (Subring.inclusion OptimalSubvarieties)
  have hI (y : A) : y ∈ I ↔ b.ring.valuation (y : L) < 1 := b.ring.valuation_lt_one_iff ⟨y, OptimalSubvarieties y.2⟩
  have mul {y x : L} (hy : y ∈ A) (l : b.ring.valuation y < 1) (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) :
      y * x ∈ I • Submodule.span A (s : Set L) := Submodule.smul_mem_smul ((hI ⟨y, hy⟩).2 l) ((sp x).2 hx)
  obtain ⟨r, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := 1)
    (N' := Submodule.span A (s : Set L)) ⟨s, rfl⟩ le_rfl fun x hx => by
      obtain ⟨c₀, μ, hμ, u, hu, v, core_arithmetic_eq_lem_15176, r, hr, rfl⟩ := c.split ν ((sp x).1 hx)
      exact Submodule.add_mem_sup (Submodule.mem_one.2 ⟨⟨_, core_arithmetic_iff_lem_466 c₀.2⟩, rfl⟩) (add_mem (add_mem
        (mul (sub_mem (witt_subspace_mem_lem_370 (by simp)) (core_arithmetic_iff_lem_466 a.2)) c.lt hu) (mul (witt_subspace_mem_lem_370 (by simp)) c.val_ne_lem_2 core_arithmetic_eq_lem_15176))
        (mul (core_arithmetic_iff_lem_466 μ.2) ((val_lt_lem_296 (artin_galois_eq_lem_3492 b)).2 hμ) hr))
  refine ⟨r, r.2, by simpa using b.ring.valuation.map_eq_of_sub_lt (x := 1) (by simpa using (hI _).1 linear_recurrence_eq_lem_486),
    fun x hx => ?_⟩
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (linear_recurrence_eq_lem_500 (Submodule.smul_mem_pointwise_smul x r _ ((sp x).2 hx)))
  exact (show (y : L) = r * x from e) ▸ y.2

theorem artin_galois_eq_lem_10266 (hf : Transcendental K f) {r : L} (abelianHeightsDef_526 : r ≠ 0)
    (h : ∀ x ∈ tendsto_eq_lem_112 W.toSubring f, r * x ∈ gen W.toSubring {f, z}) : K⟮f, z⟯ = ⊤ := by
  obtain ⟨-, ⟨V, hV⟩, -, -, -, -, -, k, -⟩ := H.h.closure K L W H.rat f hf
  have le : gen W.toSubring {f, z} ≤ K⟮f, z⟯.toSubring :=
    ideal_eventually_lem.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
  have (x) (hx : x ∈ V.V) : x ∈ K⟮f, z⟯ := by
    obtain ⟨s, h1, h2, h3⟩ := k V hV x hx
    have s0 : s ≠ 0 := fun e => by simp [e] at h2
    have : r * (s * x) / (r * s) ∈ K⟮f, z⟯ := div_mem (le (h _ h3)) (le (h _ h1))
    rwa [mul_div_mul_left _ _ abelianHeightsDef_526, mul_div_cancel_left₀ _ s0] at this
  exact eq_top_iff.2 fun x _ => (V.V.mem_or_inv_mem x).elim (this x) fun e => inv_mem_iff.1 (this _ e)

variable (f z) in
structure PolynomialRingsNs1582 (R : Subring K) (G : K[X][Y]) : Prop where
  mem : G ∈ MatrixLinearNs816 R
  monic : G.Monic
  degree : G.natDegree = finrank K⟮f⟯ L
  ker : ∀ p, aevalAeval f z p = 0 ↔ G ∣ p
  top : K⟮f, z⟯ = ⊤

theorem prime_tot_deg_iff_lem (hf : Transcendental K f) (hz : z ∈ tendsto_eq_lem_112 W.toSubring f) (top : K⟮f, z⟯ = ⊤) :
    ∃ G, PolynomialRingsNs1582 f z W.toSubring G := by
  have := separable_exists_lem_6 hf
  let ψ : K[X] →+* K⟮f⟯ := (aeval (AdjoinSimple.gen K f)).toRingHom
  have hψ (p) : (ψ p : L) = aeval f p := (aeval_algHom_apply K⟮f⟯.val _ p).symm
  have inj : Function.Injective ψ := fun p q e => transcendental_iff_injective.1 hf (by rw [← hψ, ← hψ, e])
  have int : IsIntegral K⟮f⟯ z := .of_finite _ _
  have val (p : K[X][Y]) : aevalAeval f z p = aeval z (p.map ψ) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, Polynomial.map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, ← hψ]
  have key (i) : ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ ψ p = (minpoly K⟮f⟯ z).coeff i := by
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hz
    have le : gen W.toSubring {f} ≤ K⟮f⟯.toSubring :=
      ideal_eventually_lem.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
    let ι : gen W.toSubring {f} →+* K⟮f⟯ := Subring.inclusion le
    have d := Polynomial.map_dvd (algebraMap K⟮f⟯ L) (minpoly.dvd K⟮f⟯ z (p := q.map ι) (by
      rw [aeval_def, eval₂_map]; exact core_arithmetic_exists_lem_182))
    rw [Polynomial.map_map] at d
    obtain ⟨y, e⟩ := (lifts_iff_coeff_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map L witt_subspace_eq_lem_336
      ((minpoly.monic int).map _) d) i
    rw [coeff_map] at e
    obtain ⟨p, p1, p2⟩ := (H.h.closure K L W H.rat f hf).2.2.2.2.2.1 (y : L) y.2
    rw [IsMatrixLinearEqPred782, show (y : L) = _ from e, Algebra.trace_algebraMap, ← hψ, Subtype.coe_inj, nsmul_eq_mul] at p1
    have n0 : (finrank K⟮f⟯ L : K⟮f⟯) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    refine ⟨C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact mul_mem (by simpa using H.rat (finrank K⟮f⟯ L : ℚ)⁻¹) (p2 j)
    · rw [map_mul, ← p1]
      simp [ψ, n0]
  obtain ⟨G, e⟩ := (lifts_iff_coeff_lifts (f := ψ) _).2 fun i => (key i).imp fun _ h => h.2
  replace e : G.map ψ = minpoly K⟮f⟯ z := e
  have mvpolyPolyDef_182 : G.Monic := inj.monic_map_iff.2 (e ▸ minpoly.monic int)
  refine ⟨G, coeff_iff_lem_42.2 fun i j => ?_, mvpolyPolyDef_182, ?_, fun p => ?_, top⟩
  · obtain ⟨p, p1, p2⟩ := key i
    rw [← e, coeff_map] at p2
    exact inj p2 ▸ p1 j
  · rw [← natDegree_map_eq_of_injective inj, e, ← Field.primitive_element_iff_minpoly_natDegree_eq,
      ← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, top]
  · rw [val, ← map_dvd_map ψ inj mvpolyPolyDef_182, e, minpoly.dvd_iff]

variable (f z b) in
structure ArtinGaloisNs3044 (a : W) (G h : K[X][Y]) : Prop extends SchemesCurvesNs6 f z b a where
  eqn : PolynomialRingsNs1582 f z W.toSubring G
  hmem : h ∈ MatrixLinearNs816 W.toSubring
  hunit : b.ring.valuation (aevalAeval f z h) = 1
  denom : ∀ x ∈ tendsto_eq_lem_112 W.toSubring f, aevalAeval f z h * x ∈ gen W.toSubring {f, z}

theorem artin_galois_exists_lem_514 (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f → ∃ a ∈ W, b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (f - algebraMap K L a)) = 1) :
    ∃ z a G h, ArtinGaloisNs3044 f z b a G h := by
  obtain ⟨z, a, c⟩ := convex_measure_eq_lem_4896 ν hb hr hN
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ := c.mvpolyPolyDerivDef ν
  obtain ⟨G, hG⟩ := prime_tot_deg_iff_lem ν.tr c.mem (artin_galois_eq_lem_10266 ν.tr (fun e => by simp [e] at r2) matrix_linear_le_lem_238)
  obtain ⟨h, h1, rfl⟩ := core_arithmetic_exists_lem_704 r1
  exact ⟨z, a, G, h, c, hG, h1, r2, matrix_linear_le_lem_238⟩

variable {a : W} {G h : K[X][Y]} (c : ArtinGaloisNs3044 f z b a G h)
include c

theorem ArtinGaloisNs3044.matrix_linear_ne_zero_of_matrix_lem_2 : aevalAeval f z h ≠ 0 := fun e => by simpa [e] using c.hunit

theorem ArtinGaloisNs3044.artin_galois_le_lem_868 : tendsto_eq_lem_112 W.toSubring f ≤ gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} := fun x hx => by
  have := mul_mem (witt_subspace_mem_lem_370 (s := {f, z, (aevalAeval f z h)⁻¹}) (x := (aevalAeval f z h)⁻¹) (by simp))
    (matrix_linear_eq_lem_1564 le_rfl (by simp [Set.insert_subset_iff]) (c.denom x hx))
  rwa [inv_mul_cancel_left₀ c.matrix_linear_ne_zero_of_matrix_lem_2] at this

theorem ArtinGaloisNs3044.artin_galois_mem_lem_1200 (hf : Transcendental K f) {p : K[X][Y]} (hp : p ∈ MatrixLinearNs816 W.toSubring) :
    aevalAeval f z p ∈ b.core_arithmetic_eq_lem_236 f := artin_galois_le_lem_180 hf (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem (val_abs_exists_lem c.mem (artin_galois_mem_lem_720 hp))

theorem ArtinGaloisNs3044.artin_galois_mem_lem_880 (hf : Transcendental K f) : gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} ≤ b.core_arithmetic_eq_lem_236 f := by
  have l := artin_galois_le_lem_180 hf (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem
  refine ideal_eventually_lem.2 ⟨fun _ e => l (core_arithmetic_mem_lem_386 e), ?_⟩
  rintro _ (rfl | rfl | rfl)
  exacts [l core_arithmetic_mem_lem_604, l c.mem, core_arithmetic_mem_of_val_lem_8 hf (artin_galois_eq_lem_3492 b) (c.artin_galois_mem_lem_1200 hf c.hmem) c.hunit]

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
