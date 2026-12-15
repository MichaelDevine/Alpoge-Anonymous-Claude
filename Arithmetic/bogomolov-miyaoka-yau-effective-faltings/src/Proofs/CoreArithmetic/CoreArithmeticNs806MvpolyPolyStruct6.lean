import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs806
open ArtinGaloisNs1868.V IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem MvpolyPolyStruct6 {ι : Type} (S : Submonoid L) (T : Finset ι) (O : ι → Subring L) (y : ι → L)
    (hS : ∀ i ∈ T, ∀ s ∈ S, s ∈ O i) (h : ∀ i ∈ T, ∃ s ∈ S, s * y i ∈ O i) : ∃ s ∈ S, ∀ i ∈ T, s * y i ∈ O i := by
  classical
  choose! t coeffSumDef_6 ht using h
  refine ⟨∏ i ∈ T, t i, S.prod_mem coeffSumDef_6, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul T t hi, mul_assoc]
  exact mul_mem (hS i hi _ (S.prod_mem fun j hj => coeffSumDef_6 j (Finset.mem_of_mem_erase hj))) (ht i hi)

theorem core_arithmetic_exists_lem_860 (S : Submonoid L) {C D : Subring L} (hS : ∀ s ∈ S, s ∈ C) (h : ∀ d ∈ D, ∃ s ∈ S, s * d ∈ C)
    (hx : IsIntegral D x) : ∃ s ∈ S, IsIntegral C (s * x) := by
  obtain ⟨p, pm, polynomialRingsDef_452⟩ := hx
  set q := p.map (algebraMap D L) with hq
  have injDef_100 : q.Monic := pm.map _
  obtain ⟨s, coreArithmeticDef_2286, hs⟩ := MvpolyPolyStruct6 S (Finset.range q.natDegree) (fun _ => C) q.coeff (fun _ _ => hS)
    fun i _ => h _ (by rw [hq, coeff_map]; exact (p.coeff i).2)
  have hc : (↑(q.scaleRoots s).coeffs : Set L) ⊆ C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots]
    rcases (le_natDegree_of_mem_supp n (support_scaleRoots_le q s hn)).lt_or_eq with l | e
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt l)
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem (hS s coreArithmeticDef_2286) _) (hs n (Finset.mem_range.2 l))
    · rw [e, injDef_100.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]; exact C.one_mem
  refine ⟨s, coreArithmeticDef_2286, (q.scaleRoots s).toSubring C hc, (monic_toSubring _ _ _).2 ((monic_scaleRoots_iff s).2 injDef_100), ?_⟩
  rw [← eval_map, show algebraMap C L = C.subtype from rfl, map_toSubring, scaleRoots_eval_mul, hq, eval_map, polynomialRingsDef_452,
    mul_zero]

theorem artin_galois_prop_lem_24 {C D : Subring L} (h : D ≤ C) (hx : IsIntegral D x) : IsIntegral C x :=
  hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl

theorem artin_galois_le_lem_1586 {R : Subring K} : gen R {φ} ≤ tendsto_eq_lem_112 R φ := fun y h =>
  core_arithmetic_iff_lem_894.2 (isIntegral_algebraMap (x := (⟨y, h⟩ : gen R {φ})))

theorem core_arithmetic_mem_lem_604 {R : Subring K} : φ ∈ tendsto_eq_lem_112 R φ := artin_galois_le_lem_1586 (witt_subspace_mem_lem_370 rfl)

theorem core_arithmetic_mem_lem_386 {R : Subring K} {a : K} (h : a ∈ R) : algebraMap K L a ∈ tendsto_eq_lem_112 R φ :=
  artin_galois_le_lem_1586 (core_arithmetic_iff_lem_466 h)

theorem core_arithmetic_mem_lem_1102 {R : Subring K} (h : IsIntegral (tendsto_eq_lem_112 R φ) x) : x ∈ tendsto_eq_lem_112 R φ :=
  core_arithmetic_iff_lem_894.2 (isIntegral_trans (A := integralClosure (gen R {φ}) L) x h)

theorem core_arithmetic_le_lem_4146 (h : IsIntegral U.toSubring x) : x ∈ U :=
  LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring h

theorem artin_galois_le_lem_1992 (hU : WittSubspaceWeightNs2 W U) (h : φ ∈ U) : tendsto_eq_lem_112 W.toSubring φ ≤ U.toSubring := fun _ hy =>
  core_arithmetic_le_lem_4146 (artin_galois_prop_lem_24 (ideal_eventually_lem.2 ⟨fun a ha => (hU a).2 ha, Set.singleton_subset_iff.2 h⟩) (core_arithmetic_iff_lem_894.1 hy))

variable (W φ U) in
def den : Submonoid L where
  carrier := {s | s ∈ tendsto_eq_lem_112 W.toSubring φ ∧ U.valuation s = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, mul_one]⟩

def mvpoly_poly_exists_lem_126 (S : Submonoid L) (C : Subring L) (h : ∀ s ∈ S, s ∈ C) : Subring L where
  carrier := {x | ∃ s ∈ S, s * x ∈ C}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by rw [mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
    rw [show s * t * (x + y) = t * (s * x) + s * (t * y) by ring]
    exact add_mem (mul_mem (h t c) b) (mul_mem (h s a) d)⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by rw [mul_neg]; exact neg_mem b⟩

theorem tensor_liouville_eq_zero_lem_2 (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using h0)] at h'
  exact le_antisymm h h'

theorem swap (h : φ ∈ U) (h' : φ⁻¹ ∈ U) (hx : x ∈ tendsto_eq_lem_112 W.toSubring φ⁻¹) :
    ∃ s ∈ den W U φ, s * x ∈ tendsto_eq_lem_112 W.toSubring φ := by
  rcases eq_or_ne φ 0 with rfl | h0
  · exact ⟨1, one_mem _, by simpa using hx⟩
  have : gen W.toSubring {φ⁻¹} ≤ mvpoly_poly_exists_lem_126 (den W U φ) _ fun _ a => a.1 :=
    ideal_eventually_lem.2 ⟨fun a ha => ⟨1, one_mem _, by simpa using core_arithmetic_mem_lem_386 ha⟩, Set.singleton_subset_iff.2
      ⟨φ, ⟨core_arithmetic_mem_lem_604, tensor_liouville_eq_zero_lem_2 h0 h h'⟩, by simp [h0]⟩⟩
  exact (core_arithmetic_exists_lem_860 (den W U φ) (fun _ a => a.1) (fun d hd => this hd) (core_arithmetic_iff_lem_894.1 hx)).imp
    fun s a => ⟨a.1, core_arithmetic_mem_lem_1102 a.2⟩

theorem core_arithmetic_iff_lem_874 : core_arithmetic_eq_lem_236 W f⁻¹ U = core_arithmetic_eq_lem_236 W f U := by rw [core_arithmetic_eq_lem_236, core_arithmetic_eq_lem_236, inv_inv, Set.pair_comm]

theorem val_iff_lem_444 (h : φ ∈ U) : x ∈ core_arithmetic_eq_lem_236 W φ U ↔ ∃ s ∈ den W U φ, s * x ∈ tendsto_eq_lem_112 W.toSubring φ := by
  refine ⟨fun hx => (Subring.closure_le (t := mvpoly_poly_exists_lem_126 (den W U φ) _ fun _ a => a.1)).2 ?_ hx,
    fun ⟨s, a, b⟩ => Subring.subset_closure ⟨φ, .inl rfl, h, s, a.1, a.2, b⟩⟩
  rintro y ⟨ψ, rfl | rfl, h', s, a, b, c⟩
  · exact ⟨s, ⟨a, b⟩, c⟩
  obtain ⟨t, coeffSumDef_6, ht⟩ := swap h h' a
  obtain ⟨r, IsCoreArithmeticEqPred2478, hr⟩ := swap h h' c
  refine ⟨r * (t * s), mul_mem IsCoreArithmeticEqPred2478 ⟨ht, by rw [map_mul, coeffSumDef_6.2, b, mul_one]⟩, ?_⟩
  rw [show r * (t * s) * y = t * (r * (s * y)) by ring]
  exact mul_mem coeffSumDef_6.1 hr

theorem core_arithmetic_exists_lem_360 (h : φ ∈ U) : tendsto_eq_lem_112 W.toSubring φ ≤ core_arithmetic_eq_lem_236 W φ U := fun _ hx =>
  (val_iff_lem_444 h).2 ⟨1, one_mem _, by simpa using hx⟩

variable (W f U) in
theorem IsCoreArithmeticExistsPred22 : ∃ φ ∈ U, φ ∈ ({f, f⁻¹} : Set L) ∧ ∀ T, core_arithmetic_eq_lem_236 W f T = core_arithmetic_eq_lem_236 W φ T :=
  (U.mem_or_inv_mem f).elim (fun h => ⟨f, h, .inl rfl, fun _ => rfl⟩) fun h =>
    ⟨f⁻¹, h, .inr rfl, fun _ => core_arithmetic_iff_lem_874.symm⟩

theorem matrix_linear_mem_lem_1210 {a : K} (h : a ∈ W) : algebraMap K L a ∈ core_arithmetic_eq_lem_236 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := IsCoreArithmeticExistsPred22 W U f
  exact e U ▸ core_arithmetic_exists_lem_360 hφ (core_arithmetic_mem_lem_386 h)

theorem log_height_finrank_log_le_lem (hU : WittSubspaceWeightNs2 W U) : core_arithmetic_eq_lem_236 W f U ≤ U.toSubring := fun x hx => by
  obtain ⟨φ, hφ, -, e⟩ := IsCoreArithmeticExistsPred22 W U f
  obtain ⟨s, a, b⟩ := (val_iff_lem_444 hφ).1 (e U ▸ hx)
  have := (U.valuation_le_one_iff _).2 (artin_galois_le_lem_1992 hU hφ b)
  rwa [map_mul, a.2, one_mul, U.valuation_le_one_iff] at this

theorem core_arithmetic_mem_of_val_lem_8 (hx : x ∈ core_arithmetic_eq_lem_236 W f U) (h : U.valuation x = 1) : x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := IsCoreArithmeticExistsPred22 W U f
  obtain ⟨s, a, b⟩ := (val_iff_lem_444 hφ).1 (e U ▸ hx)
  have x0 : x ≠ 0 := fun z => by simp [z] at h
  exact e U ▸ (val_iff_lem_444 hφ).2 ⟨s * x, ⟨b, by rw [map_mul, a.2, h, mul_one]⟩, by simpa [x0] using a.1⟩

theorem core_arithmetic_mem_lem_608 (hx : IsIntegral (core_arithmetic_eq_lem_236 W f U) x) : x ∈ core_arithmetic_eq_lem_236 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := IsCoreArithmeticExistsPred22 W U f
  rw [e U] at hx ⊢
  exact (val_iff_lem_444 hφ).2 ((core_arithmetic_exists_lem_860 (den W U φ) (fun _ a => a.1) (fun d hd => (val_iff_lem_444 hφ).1 hd) hx).imp
    fun s a => ⟨a.1, core_arithmetic_mem_lem_1102 a.2⟩)

theorem val_lt_lem_4 (hU : WittSubspaceWeightNs2 W U) (h : ∀ y ∈ core_arithmetic_eq_lem_236 W f U, y ∈ U') (hx : x ∈ core_arithmetic_eq_lem_236 W f U) (h' : U'.valuation x < 1) :
    U.valuation x < 1 := lt_of_le_of_ne ((U.valuation_le_one_iff _).2 (log_height_finrank_log_le_lem hU hx)) fun e =>
  h'.ne (tensor_liouville_eq_zero_lem_2 (fun z => by simp [z] at e) (h _ hx) (h _ (core_arithmetic_mem_of_val_lem_8 hx e)))

theorem val_iff_lem_410 (hU : WittSubspaceWeightNs2 W U) (hU' : WittSubspaceWeightNs2 W U') : core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U' ↔
    ∀ x ∈ core_arithmetic_eq_lem_236 W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1) := by
  refine ⟨fun e x hx => ⟨log_height_finrank_log_le_lem hU' (e.le hx), val_lt_lem_4 hU' (fun y hy => log_height_finrank_log_le_lem hU (e.ge hy)) (e.le hx)⟩,
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, e⟩ := IsCoreArithmeticExistsPred22 W U f
  rw [e] at h
  have hφ' := (h φ (core_arithmetic_exists_lem_360 hφ core_arithmetic_mem_lem_604)).1
  have : den W U φ = den W U' φ := Submonoid.ext fun s => and_congr_right fun hs => by
    rw [← ((U.valuation_le_one_iff _).2 (artin_galois_le_lem_1992 hU hφ hs)).not_lt_iff_eq,
      ← ((U'.valuation_le_one_iff _).2 (artin_galois_le_lem_1992 hU' hφ' hs)).not_lt_iff_eq]
    exact not_congr ⟨(h s (core_arithmetic_exists_lem_360 hφ hs)).2, val_lt_lem_4 hU (fun y hy => (h y hy).1) (core_arithmetic_exists_lem_360 hφ hs)⟩
  ext y
  rw [e, e, val_iff_lem_444 hφ, val_iff_lem_444 hφ', this]

theorem core_arithmetic_le_lem_4384 (hU : WittSubspaceWeightNs2 W U) (h : φ ∈ core_arithmetic_eq_lem_236 W f U) : core_arithmetic_eq_lem_236 W φ U ≤ core_arithmetic_eq_lem_236 W f U := fun y hy => by
  have : tendsto_eq_lem_112 W.toSubring φ ≤ core_arithmetic_eq_lem_236 W f U := fun z hz => core_arithmetic_mem_lem_608 (artin_galois_prop_lem_24
    (ideal_eventually_lem.2 ⟨fun _ => matrix_linear_mem_lem_1210, Set.singleton_subset_iff.2 h⟩) (core_arithmetic_iff_lem_894.1 hz))
  obtain ⟨s, a, b⟩ := (val_iff_lem_444 (log_height_finrank_log_le_lem hU h)).1 hy
  have s0 : s ≠ 0 := fun z => by simpa [z] using a.2
  simpa [s0] using mul_mem (core_arithmetic_mem_of_val_lem_8 (this a.1) a.2) (this b)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (hU : WittSubspaceWeightNs2 W U) (hx : x ∈ U) (h : ¬ ConvexMeasureNs1152 K U x) :
    ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun c => h ⟨hx, c⟩
  refine ⟨a, (hU a).1 ?_, not_le.1 ha⟩
  simpa using U.sub_mem hx ((U.valuation_le_one_iff _).1 (not_le.1 ha).le)

theorem matrix_linear_exists_lem_1142 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F] {t : F}
    (h : Transcendental k t) : ∃ P : CoreArithmeticNs226 k F, ¬ P.1 t ≤ 1 := by
  obtain ⟨P, hP⟩ := prime_spectrum_ideal_prop_lem (k := k) (t := t⁻¹) (fun c => h (by simpa using c.inv)) 0
  have t0 : t ≠ 0 := fun e => h (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using t0)] at hP
  exact ⟨P, hP.not_ge⟩

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs806
