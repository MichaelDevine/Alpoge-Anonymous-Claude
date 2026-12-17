import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99.PolyLocalRingNs
open aux_sym_6463.V IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem aux_decl_428 {ι : Type} (S : Submonoid L) (T : Finset ι) (O : ι → Subring L) (y : ι → L)
    (hS : ∀ i ∈ T, ∀ s ∈ S, s ∈ O i) (h : ∀ i ∈ T, ∃ s ∈ S, s * y i ∈ O i) : ∃ s ∈ S, ∀ i ∈ T, s * y i ∈ O i := by
  classical
  choose! t aux_sym_569 ht using h
  refine ⟨∏ i ∈ T, t i, S.prod_mem aux_sym_569, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul T t hi, mul_assoc]
  exact mul_mem (hS i hi _ (S.prod_mem fun j hj => aux_sym_569 j (Finset.mem_of_mem_erase hj))) (ht i hi)

theorem mem_of_subring_submonoid_lem (S : Submonoid L) {C D : Subring L} (hS : ∀ s ∈ S, s ∈ C) (h : ∀ d ∈ D, ∃ s ∈ S, s * d ∈ C)
    (hx : IsIntegral D x) : ∃ s ∈ S, IsIntegral C (s * x) := by
  obtain ⟨p, pm, aux_sym_3843⟩ := hx
  set q := p.map (algebraMap D L) with hq
  have aux_sym_7848 : q.Monic := pm.map _
  obtain ⟨s, aux_sym_8567, hs⟩ := aux_decl_428 S (Finset.range q.natDegree) (fun _ => C) q.coeff (fun _ _ => hS)
    fun i _ => h _ (by rw [hq, coeff_map]; exact (p.coeff i).2)
  have hc : (↑(q.scaleRoots s).coeffs : Set L) ⊆ C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots]
    rcases (le_natDegree_of_mem_supp n (support_scaleRoots_le q s hn)).lt_or_eq with l | e
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt l)
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem (hS s aux_sym_8567) _) (hs n (Finset.mem_range.2 l))
    · rw [e, aux_sym_7848.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]; exact C.one_mem
  refine ⟨s, aux_sym_8567, (q.scaleRoots s).toSubring C hc, (monic_toSubring _ _ _).2 ((monic_scaleRoots_iff s).2 aux_sym_7848), ?_⟩
  rw [← eval_map, show algebraMap C L = C.subtype from rfl, map_toSubring, scaleRoots_eval_mul, hq, eval_map, aux_sym_3843,
    mul_zero]

theorem aux_lem_391 {C D : Subring L} (h : D ≤ C) (hx : IsIntegral D x) : IsIntegral C x :=
  hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl

theorem of_subring_lem_8 {R : Subring K} : gen R {φ} ≤ aux_sym_2147 R φ := fun y h =>
  iff_of_subring_lem_4.2 (isIntegral_algebraMap (x := (⟨y, h⟩ : gen R {φ})))

theorem aux_sym_5117 {R : Subring K} : φ ∈ aux_sym_2147 R φ := of_subring_lem_8 (aux_sym_6336 rfl)

theorem alg_hom_mem_lem_15 {R : Subring K} {a : K} (h : a ∈ R) : algebraMap K L a ∈ aux_sym_2147 R φ :=
  of_subring_lem_8 (alg_hom_mem_of_subring_lem h)

theorem mem_of_subring_lem_26 {R : Subring K} (h : IsIntegral (aux_sym_2147 R φ) x) : x ∈ aux_sym_2147 R φ :=
  iff_of_subring_lem_4.2 (isIntegral_trans (A := integralClosure (gen R {φ}) L) x h)

theorem aux_mem_lem_1663 (h : IsIntegral U.toSubring x) : x ∈ U :=
  LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring h

theorem aux_lem_18066 (hU : AuxNs4698 W U) (h : φ ∈ U) : aux_sym_2147 W.toSubring φ ≤ U.toSubring := fun _ hy =>
  aux_mem_lem_1663 (aux_lem_391 (aux_lem_7105.2 ⟨fun a ha => (hU a).2 ha, Set.singleton_subset_iff.2 h⟩) (iff_of_subring_lem_4.1 hy))

variable (W φ U) in
def den : Submonoid L where
  carrier := {s | s ∈ aux_sym_2147 W.toSubring φ ∧ U.valuation s = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, mul_one]⟩

def aux_sym_4111 (S : Submonoid L) (C : Subring L) (h : ∀ s ∈ S, s ∈ C) : Subring L where
  carrier := {x | ∃ s ∈ S, s * x ∈ C}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by rw [mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
    rw [show s * t * (x + y) = t * (s * x) + s * (t * y) by ring]
    exact add_mem (mul_mem (h t c) b) (mul_mem (h s a) d)⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by rw [mul_neg]; exact neg_mem b⟩

theorem aux_lem_319 (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using h0)] at h'
  exact le_antisymm h h'

theorem swap (h : φ ∈ U) (h' : φ⁻¹ ∈ U) (hx : x ∈ aux_sym_2147 W.toSubring φ⁻¹) :
    ∃ s ∈ den W U φ, s * x ∈ aux_sym_2147 W.toSubring φ := by
  rcases eq_or_ne φ 0 with rfl | h0
  · exact ⟨1, one_mem _, by simpa using hx⟩
  have : gen W.toSubring {φ⁻¹} ≤ aux_sym_4111 (den W U φ) _ fun _ a => a.1 :=
    aux_lem_7105.2 ⟨fun a ha => ⟨1, one_mem _, by simpa using alg_hom_mem_lem_15 ha⟩, Set.singleton_subset_iff.2
      ⟨φ, ⟨aux_sym_5117, aux_lem_319 h0 h h'⟩, by simp [h0]⟩⟩
  exact (mem_of_subring_submonoid_lem (den W U φ) (fun _ a => a.1) (fun d hd => this hd) (iff_of_subring_lem_4.1 hx)).imp
    fun s a => ⟨a.1, mem_of_subring_lem_26 a.2⟩

theorem aux_lem_27802 : aux_decl_367 W f⁻¹ U = aux_decl_367 W f U := by rw [aux_decl_367, aux_decl_367, inv_inv, Set.pair_comm]

theorem aux_lem_30767 (h : φ ∈ U) : x ∈ aux_decl_367 W φ U ↔ ∃ s ∈ den W U φ, s * x ∈ aux_sym_2147 W.toSubring φ := by
  refine ⟨fun hx => (Subring.closure_le (t := aux_sym_4111 (den W U φ) _ fun _ a => a.1)).2 ?_ hx,
    fun ⟨s, a, b⟩ => Subring.subset_closure ⟨φ, .inl rfl, h, s, a.1, a.2, b⟩⟩
  rintro y ⟨ψ, rfl | rfl, h', s, a, b, c⟩
  · exact ⟨s, ⟨a, b⟩, c⟩
  obtain ⟨t, aux_sym_569, ht⟩ := swap h h' a
  obtain ⟨r, aux_sym_9080, hr⟩ := swap h h' c
  refine ⟨r * (t * s), mul_mem aux_sym_9080 ⟨ht, by rw [map_mul, aux_sym_569.2, b, mul_one]⟩, ?_⟩
  rw [show r * (t * s) * y = t * (r * (s * y)) by ring]
  exact mul_mem aux_sym_569.1 hr

theorem aux_le_lem_2616 (h : φ ∈ U) : aux_sym_2147 W.toSubring φ ≤ aux_decl_367 W φ U := fun _ hx =>
  (aux_lem_30767 h).2 ⟨1, one_mem _, by simpa using hx⟩

variable (W f U) in
theorem aux_sym_357 : ∃ φ ∈ U, φ ∈ ({f, f⁻¹} : Set L) ∧ ∀ T, aux_decl_367 W f T = aux_decl_367 W φ T :=
  (U.mem_or_inv_mem f).elim (fun h => ⟨f, h, .inl rfl, fun _ => rfl⟩) fun h =>
    ⟨f⁻¹, h, .inr rfl, fun _ => aux_lem_27802.symm⟩

theorem alg_hom_mem_lem_27 {a : K} (h : a ∈ W) : algebraMap K L a ∈ aux_decl_367 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := aux_sym_357 W U f
  exact e U ▸ aux_le_lem_2616 hφ (alg_hom_mem_lem_15 h)

theorem aux_lem_1651 (hU : AuxNs4698 W U) : aux_decl_367 W f U ≤ U.toSubring := fun x hx => by
  obtain ⟨φ, hφ, -, e⟩ := aux_sym_357 W U f
  obtain ⟨s, a, b⟩ := (aux_lem_30767 hφ).1 (e U ▸ hx)
  have := (U.valuation_le_one_iff _).2 (aux_lem_18066 hU hφ b)
  rwa [map_mul, a.2, one_mul, U.valuation_le_one_iff] at this

theorem aux_mem_lem_2436 (hx : x ∈ aux_decl_367 W f U) (h : U.valuation x = 1) : x⁻¹ ∈ aux_decl_367 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := aux_sym_357 W U f
  obtain ⟨s, a, b⟩ := (aux_lem_30767 hφ).1 (e U ▸ hx)
  have x0 : x ≠ 0 := fun z => by simp [z] at h
  exact e U ▸ (aux_lem_30767 hφ).2 ⟨s * x, ⟨b, by rw [map_mul, a.2, h, mul_one]⟩, by simpa [x0] using a.1⟩

theorem aux_lem_14958 (hx : IsIntegral (aux_decl_367 W f U) x) : x ∈ aux_decl_367 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := aux_sym_357 W U f
  rw [e U] at hx ⊢
  exact (aux_lem_30767 hφ).2 ((mem_of_subring_submonoid_lem (den W U φ) (fun _ a => a.1) (fun d hd => (aux_lem_30767 hφ).1 hd) hx).imp
    fun s a => ⟨a.1, mem_of_subring_lem_26 a.2⟩)

theorem aux_lt_lem_17 (hU : AuxNs4698 W U) (h : ∀ y ∈ aux_decl_367 W f U, y ∈ U') (hx : x ∈ aux_decl_367 W f U) (h' : U'.valuation x < 1) :
    U.valuation x < 1 := lt_of_le_of_ne ((U.valuation_le_one_iff _).2 (aux_lem_1651 hU hx)) fun e =>
  h'.ne (aux_lem_319 (fun z => by simp [z] at e) (h _ hx) (h _ (aux_mem_lem_2436 hx e)))

theorem aux_iff_lem_1757 (hU : AuxNs4698 W U) (hU' : AuxNs4698 W U') : aux_decl_367 W f U = aux_decl_367 W f U' ↔
    ∀ x ∈ aux_decl_367 W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1) := by
  refine ⟨fun e x hx => ⟨aux_lem_1651 hU' (e.le hx), aux_lt_lem_17 hU' (fun y hy => aux_lem_1651 hU (e.ge hy)) (e.le hx)⟩,
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, e⟩ := aux_sym_357 W U f
  rw [e] at h
  have hφ' := (h φ (aux_le_lem_2616 hφ aux_sym_5117)).1
  have : den W U φ = den W U' φ := Submonoid.ext fun s => and_congr_right fun hs => by
    rw [← ((U.valuation_le_one_iff _).2 (aux_lem_18066 hU hφ hs)).not_lt_iff_eq,
      ← ((U'.valuation_le_one_iff _).2 (aux_lem_18066 hU' hφ' hs)).not_lt_iff_eq]
    exact not_congr ⟨(h s (aux_le_lem_2616 hφ hs)).2, aux_lt_lem_17 hU (fun y hy => (h y hy).1) (aux_le_lem_2616 hφ hs)⟩
  ext y
  rw [e, e, aux_lem_30767 hφ, aux_lem_30767 hφ', this]

theorem aux_le_lem_6777 (hU : AuxNs4698 W U) (h : φ ∈ aux_decl_367 W f U) : aux_decl_367 W φ U ≤ aux_decl_367 W f U := fun y hy => by
  have : aux_sym_2147 W.toSubring φ ≤ aux_decl_367 W f U := fun z hz => aux_lem_14958 (aux_lem_391
    (aux_lem_7105.2 ⟨fun _ => alg_hom_mem_lem_27, Set.singleton_subset_iff.2 h⟩) (iff_of_subring_lem_4.1 hz))
  obtain ⟨s, a, b⟩ := (aux_lem_30767 (aux_lem_1651 hU h)).1 hy
  have s0 : s ≠ 0 := fun z => by simpa [z] using a.2
  simpa [s0] using mul_mem (aux_mem_lem_2436 (this a.1) a.2) (this b)

theorem aux_lem_14106 (hU : AuxNs4698 W U) (hx : x ∈ U) (h : ¬ AuxNs3684 K U x) :
    ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun c => h ⟨hx, c⟩
  refine ⟨a, (hU a).1 ?_, not_le.1 ha⟩
  simpa using U.sub_mem hx ((U.valuation_le_one_iff _).1 (not_le.1 ha).le)

theorem aux_lem_24872 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F] {t : F}
    (h : Transcendental k t) : ∃ P : aux_sym_360 k F, ¬ P.1 t ≤ 1 := by
  obtain ⟨P, hP⟩ := aux_lem_5192 (k := k) (t := t⁻¹) (fun c => h (by simpa using c.inv)) 0
  have t0 : t ≠ 0 := fun e => h (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using t0)] at hP
  exact ⟨P, hP.not_ge⟩

end aux_sym_5167.AuxNs99.PolyLocalRingNs
