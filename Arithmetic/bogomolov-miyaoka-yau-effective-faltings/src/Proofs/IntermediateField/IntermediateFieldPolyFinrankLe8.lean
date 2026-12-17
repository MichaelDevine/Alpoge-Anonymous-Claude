import Proofs.IntermediateField.IntermediateFieldPolyLocalRingNeZero
import Proofs.IntermediateField.IntermediateFieldDerivationPoly14

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2047
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} [H : aux_sym_190 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}
  {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

theorem aux_le_lem_657 (hz : z ∈ aux_sym_2147 W.toSubring f) : gen W.toSubring {f, z} ≤ aux_sym_2147 W.toSubring f :=
  aux_lem_7105.2 ⟨fun _ => alg_hom_mem_lem_15, by rintro _ (rfl | rfl); exacts [aux_sym_5117, hz]⟩

include ν in
theorem AuxStruct9.aux_decl_84 {a : W} (c : AuxStruct9 f z b a) : ∃ r ∈ gen W.toSubring {f, z}, b.ring.valuation r = 1 ∧
    ∀ x ∈ aux_sym_2147 W.toSubring f, r * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2⟩ := H.h.finite K L W H.rat f ν.tr
  set A := gen W.toSubring {f, z}
  have AB : A ≤ aux_sym_2147 W.toSubring f := aux_le_lem_657 c.mem
  have aux_sym_2832 : A ≤ b.ring.toSubring := fun x hx => aux_lem_1651 ν.tr (aux_lem_11360 b) (aux_le_lem_583 ν.tr (aux_lem_11360 b) c.aux_sym_53 (AB hx))
  have sp (x) : x ∈ Submodule.span A (s : Set L) ↔ x ∈ aux_sym_2147 W.toSubring f := by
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
      | smul a _ _ h => exact Submodule.smul_mem _ (⟨a, aux_lem_3770 le_rfl (by simp) a.2⟩ : A) h
  let I : Ideal A := (maximalIdeal b.ring).comap (Subring.inclusion aux_sym_2832)
  have hI (y : A) : y ∈ I ↔ b.ring.valuation (y : L) < 1 := b.ring.valuation_lt_one_iff ⟨y, aux_sym_2832 y.2⟩
  have mul {y x : L} (hy : y ∈ A) (l : b.ring.valuation y < 1) (hx : x ∈ aux_sym_2147 W.toSubring f) :
      y * x ∈ I • Submodule.span A (s : Set L) := Submodule.smul_mem_smul ((hI ⟨y, hy⟩).2 l) ((sp x).2 hx)
  obtain ⟨r, aux_sym_5336, aux_sym_5555⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := 1)
    (N' := Submodule.span A (s : Set L)) ⟨s, rfl⟩ le_rfl fun x hx => by
      obtain ⟨c₀, μ, hμ, u, hu, v, aux_sym_6589, r, hr, rfl⟩ := c.split ν ((sp x).1 hx)
      exact Submodule.add_mem_sup (Submodule.mem_one.2 ⟨⟨_, alg_hom_mem_of_subring_lem c₀.2⟩, rfl⟩) (add_mem (add_mem
        (mul (sub_mem (aux_sym_6336 (by simp)) (alg_hom_mem_of_subring_lem a.2)) c.lt hu) (mul (aux_sym_6336 (by simp)) c.aux_lt_lem_628 aux_sym_6589))
        (mul (alg_hom_mem_of_subring_lem μ.2) ((alg_hom_lem_212 (aux_lem_11360 b)).2 hμ) hr))
  refine ⟨r, r.2, by simpa using b.ring.valuation.map_eq_of_sub_lt (x := 1) (by simpa using (hI _).1 aux_sym_5336),
    fun x hx => ?_⟩
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (aux_sym_5555 (Submodule.smul_mem_pointwise_smul x r _ ((sp x).2 hx)))
  exact (show (y : L) = r * x from e) ▸ y.2

theorem aux_eq_lem_16154 (hf : Transcendental K f) {r : L} (aux_sym_6612 : r ≠ 0)
    (h : ∀ x ∈ aux_sym_2147 W.toSubring f, r * x ∈ gen W.toSubring {f, z}) : K⟮f, z⟯ = ⊤ := by
  obtain ⟨-, ⟨V, hV⟩, -, -, -, -, -, k, -⟩ := H.h.closure K L W H.rat f hf
  have le : gen W.toSubring {f, z} ≤ K⟮f, z⟯.toSubring :=
    aux_lem_7105.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
  have (x) (hx : x ∈ V.V) : x ∈ K⟮f, z⟯ := by
    obtain ⟨s, h1, h2, h3⟩ := k V hV x hx
    have s0 : s ≠ 0 := fun e => by simp [e] at h2
    have : r * (s * x) / (r * s) ∈ K⟮f, z⟯ := div_mem (le (h _ h3)) (le (h _ h1))
    rwa [mul_div_mul_left _ _ aux_sym_6612, mul_div_cancel_left₀ _ s0] at this
  exact eq_top_iff.2 fun x _ => (V.V.mem_or_inv_mem x).elim (this x) fun e => inv_mem_iff.1 (this _ e)

variable (f z) in
structure AuxNs4661 (R : Subring K) (G : K[X][Y]) : Prop where
  mem : G ∈ aux_sym_2937 R
  monic : G.Monic
  degree : G.natDegree = finrank K⟮f⟯ L
  ker : ∀ p, aevalAeval f z p = 0 ↔ G ∣ p
  top : K⟮f, z⟯ = ⊤

theorem aux_lem_10249 (hf : Transcendental K f) (hz : z ∈ aux_sym_2147 W.toSubring f) (top : K⟮f, z⟯ = ⊤) :
    ∃ G, AuxNs4661 f z W.toSubring G := by
  have := aux_lem_9664 hf
  let ψ : K[X] →+* K⟮f⟯ := (aeval (AdjoinSimple.gen K f)).toRingHom
  have hψ (p) : (ψ p : L) = aeval f p := (aeval_algHom_apply K⟮f⟯.val _ p).symm
  have inj : Function.Injective ψ := fun p q e => transcendental_iff_injective.1 hf (by rw [← hψ, ← hψ, e])
  have int : IsIntegral K⟮f⟯ z := .of_finite _ _
  have val (p : K[X][Y]) : aevalAeval f z p = aeval z (p.map ψ) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, Polynomial.map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, ← hψ]
  have key (i) : ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ ψ p = (minpoly K⟮f⟯ z).coeff i := by
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := hz
    have le : gen W.toSubring {f} ≤ K⟮f⟯.toSubring :=
      aux_lem_7105.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
    let ι : gen W.toSubring {f} →+* K⟮f⟯ := Subring.inclusion le
    have d := Polynomial.map_dvd (algebraMap K⟮f⟯ L) (minpoly.dvd K⟮f⟯ z (p := q.map ι) (by
      rw [aeval_def, eval₂_map]; exact aux_sym_1492))
    rw [Polynomial.map_map] at d
    obtain ⟨y, e⟩ := (lifts_iff_coeff_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map L aux_sym_1323
      ((minpoly.monic int).map _) d) i
    rw [coeff_map] at e
    obtain ⟨p, p1, p2⟩ := (H.h.closure K L W H.rat f hf).2.2.2.2.2.1 (y : L) y.2
    rw [polyTraceAevalDef, show (y : L) = _ from e, Algebra.trace_algebraMap, ← hψ, Subtype.coe_inj, nsmul_eq_mul] at p1
    have n0 : (finrank K⟮f⟯ L : K⟮f⟯) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    refine ⟨C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact mul_mem (by simpa using H.rat (finrank K⟮f⟯ L : ℚ)⁻¹) (p2 j)
    · rw [map_mul, ← p1]
      simp [ψ, n0]
  obtain ⟨G, e⟩ := (lifts_iff_coeff_lifts (f := ψ) _).2 fun i => (key i).imp fun _ h => h.2
  replace e : G.map ψ = minpoly K⟮f⟯ z := e
  have aux_sym_1403 : G.Monic := inj.monic_map_iff.2 (e ▸ minpoly.monic int)
  refine ⟨G, coeff_iff_lem_5.2 fun i j => ?_, aux_sym_1403, ?_, fun p => ?_, top⟩
  · obtain ⟨p, p1, p2⟩ := key i
    rw [← e, coeff_map] at p2
    exact inj p2 ▸ p1 j
  · rw [← natDegree_map_eq_of_injective inj, e, ← Field.primitive_element_iff_minpoly_natDegree_eq,
      ← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, top]
  · rw [val, ← map_dvd_map ψ inj aux_sym_1403, e, minpoly.dvd_iff]

variable (f z b) in
structure AuxNs6620 (a : W) (G h : K[X][Y]) : Prop extends AuxStruct9 f z b a where
  eqn : AuxNs4661 f z W.toSubring G
  hmem : h ∈ aux_sym_2937 W.toSubring
  hunit : b.ring.valuation (aevalAeval f z h) = 1
  denom : ∀ x ∈ aux_sym_2147 W.toSubring f, aevalAeval f z h * x ∈ gen W.toSubring {f, z}

theorem exists_of_alg_hom_lem_8 (hb : b.1 ∈ aux_decl_481 W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.aux_decl_367 f = b.aux_decl_367 f → ∃ a ∈ W, b'.2.aux_sym_61 (b'.1.aux_sym_27 (f - algebraMap K L a)) = 1) :
    ∃ z a G h, AuxNs6620 f z b a G h := by
  obtain ⟨z, a, c⟩ := aux_sym_7249 ν hb hr hN
  obtain ⟨r, r1, r2, aux_sym_1252⟩ := c.aux_decl_84 ν
  obtain ⟨G, hG⟩ := aux_lem_10249 ν.tr c.mem (aux_eq_lem_16154 ν.tr (fun e => by simp [e] at r2) aux_sym_1252)
  obtain ⟨h, h1, rfl⟩ := aux_lem_16876 r1
  exact ⟨z, a, G, h, c, hG, h1, r2, aux_sym_1252⟩

variable {a : W} {G h : K[X][Y]} (c : AuxNs6620 f z b a G h)
include c

theorem AuxNs6620.aux_sym_82 : aevalAeval f z h ≠ 0 := fun e => by simpa [e] using c.hunit

theorem AuxNs6620.aux_le_lem_2592 : aux_sym_2147 W.toSubring f ≤ gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} := fun x hx => by
  have := mul_mem (aux_sym_6336 (s := {f, z, (aevalAeval f z h)⁻¹}) (x := (aevalAeval f z h)⁻¹) (by simp))
    (aux_lem_3770 le_rfl (by simp [Set.insert_subset_iff]) (c.denom x hx))
  rwa [inv_mul_cancel_left₀ c.aux_sym_82] at this

theorem AuxNs6620.mem_of_poly_lem_24 (hf : Transcendental K f) {p : K[X][Y]} (hp : p ∈ aux_sym_2937 W.toSubring) :
    aevalAeval f z p ∈ b.aux_decl_367 f := aux_le_lem_583 hf (aux_lem_11360 b) c.aux_sym_53 (aux_le_lem_657 c.mem (aux_mem_lem_1421 hp))

theorem AuxNs6620.aux_lem_21301 (hf : Transcendental K f) : gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} ≤ b.aux_decl_367 f := by
  have l := aux_le_lem_583 hf (aux_lem_11360 b) c.aux_sym_53
  refine aux_lem_7105.2 ⟨fun _ e => l (alg_hom_mem_lem_15 e), ?_⟩
  rintro _ (rfl | rfl | rfl)
  exacts [l aux_sym_5117, l c.mem, aux_mem_lem_2436 hf (aux_lem_11360 b) (c.mem_of_poly_lem_24 hf c.hmem) c.hunit]

end aux_sym_5167.AuxNs99.AuxNs2047
