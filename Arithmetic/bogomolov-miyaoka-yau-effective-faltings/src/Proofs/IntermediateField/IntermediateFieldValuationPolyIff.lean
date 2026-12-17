import Proofs.General.AuxDefs32
import Proofs.Valuation.ValuationMvpolyPolyLt

set_option linter.unusedSectionVars false

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4087
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module

section gen
variable {E : Type} [Field E] (A : ValuationSubring E)

theorem aux_iff_lem_60 {x : E} (hx : x ≠ 0) : A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

theorem aux_iff_lem_597 {x y : E} (hy : y ≠ 0) : A.valuation x ≤ A.valuation y ↔ x / y ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]

theorem aux_iff_lem_1960 {x : E} (hx : x ≠ 0) : A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  constructor
  · intro h
    exact ⟨(A.valuation_le_one_iff _).1 h.le, (A.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm ((A.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => ((aux_iff_lem_60 A hx).1 h) h2)

theorem aux_mem_lem_1910 {x u : E} (hu : A.valuation u = 1) (h : x * u ∈ A) : x ∈ A := by
  have u0 : u ≠ 0 := fun z => by rw [z, map_zero] at hu; exact zero_ne_one hu
  have := A.mul_mem _ _ h ((aux_iff_lem_1960 A u0).1 hu).2
  rwa [mul_assoc, mul_inv_cancel₀ u0, mul_one] at this

end gen

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem aux_sym_5914 (V : AuxNs5 L W) (a : K) : algebraMap K L a ∈ V.V ↔ a ∈ W := V.above a

theorem aux_sym_3768 (V : AuxNs5 L W) (a : K) : V.V.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [aux_iff_lem_60 _ ((_root_.map_ne_zero _).2 ha), aux_iff_lem_60 _ ha, ← map_inv₀, aux_sym_5914]

theorem aux_decl_231 {q : K[X]} (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (∀ n, (C c * q).coeff n ∈ W) ∧ ∃ n, W.valuation ((C c * q).coeff n) = 1 := by
  obtain ⟨n0, aux_sym_1930, hmax⟩ := q.support.exists_max_image (fun n => W.valuation (q.coeff n))
    (nonempty_support_iff.2 hq)
  have q0 : q.coeff n0 ≠ 0 := mem_support_iff.1 aux_sym_1930
  refine ⟨(q.coeff n0)⁻¹, inv_ne_zero q0, fun n => ?_, n0, ?_⟩
  · by_cases hn : q.coeff n = 0
    · simp [hn]
    rw [coeff_C_mul, inv_mul_eq_div]; exact (aux_iff_lem_597 W q0).1 (hmax n (mem_support_iff.2 hn))
  · rw [coeff_C_mul, inv_mul_cancel₀ q0, map_one]

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct152) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem aux_sym_5600 (V : AuxNs5 L W) (x : L) : ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) :=
  ((h.basic K L W hW).2.2.1 V).2.1 x

theorem aux_sym_10512 {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) (p : K[X]) : aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W :=
  (((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p

theorem aux_sym_4011 {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) : f ∈ V.V := by
  have := (aux_sym_10512 h hW hV X).2 fun n => by rw [coeff_X]; split_ifs <;> simp
  simpa using this

theorem coeff_aeval_iff_of_poly_lem_2 (hf : Transcendental K f) {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ W) : V.V.valuation (aeval f p) < 1 ↔ ∀ n, W.valuation (p.coeff n) < 1 := by
  constructor
  · intro hlt n
    by_cases p0 : p = 0
    · simp [p0]
    have ne : aeval f p ≠ 0 := fun e => hf ⟨p, p0, e⟩
    obtain ⟨t, ht⟩ := aux_sym_5600 h hW V (aeval f p)
    have t0 : t ≠ 0 := by
      rintro rfl; simp only [map_zero, Valuation.zero_iff] at ht; exact ne ht
    have aux_sym_4070 : W.valuation t < 1 := (aux_sym_3768 V t).1 (ht ▸ hlt)
    have hq := (aux_sym_10512 h hW hV (C t⁻¹ * p)).1 (by
      rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, Valuation.map_mul, ht, ← Valuation.map_mul, ← map_mul,
        inv_mul_cancel₀ t0, map_one, Valuation.map_one])
    have := hq n
    rw [coeff_C_mul] at this
    calc W.valuation (p.coeff n) = W.valuation t * W.valuation (t⁻¹ * p.coeff n) := by
          rw [← Valuation.map_mul, ← mul_assoc, mul_inv_cancel₀ t0, one_mul]
      _ ≤ W.valuation t := mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 this)
      _ < 1 := aux_sym_4070
  · intro hs
    rw [aeval_eq_sum_range]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def]
    exact aux_lt_lem_1337 V.V ((aux_sym_3768 V _).2 (hs i)) (V.V.pow_mem (aux_sym_4011 h hW hV) i)

theorem aeval_eq_of_poly_coeff_lem (hf : Transcendental K f) {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) {u : K[X]}
    (hu : ∀ n, u.coeff n ∈ W) (h1 : ∃ n, W.valuation (u.coeff n) = 1) : V.V.valuation (aeval f u) = 1 := by
  obtain ⟨n, hn⟩ := h1
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 ((aux_sym_10512 h hW hV u).2 hu)) (not_lt.1 fun hlt => ?_)
  have := (coeff_aeval_iff_of_poly_lem_2 h hW hf hV hu).1 hlt n
  rw [hn] at this; exact lt_irrefl _ this

theorem aux_sym_4111 (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) : ∃ p u : K[X], (∀ n, u.coeff n ∈ W) ∧
    (∃ n, W.valuation (u.coeff n) = 1) ∧ x * aeval f u = aeval f p := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K x).1 hx
  by_cases s0 : s = 0
  · exact ⟨0, 1, fun n => by rw [coeff_one]; split_ifs <;> simp, ⟨0, by simp⟩, by simp [s0]⟩
  obtain ⟨c, c0, hc, hc1⟩ := aux_decl_231 s0
  refine ⟨C c * r, C c * s, hc, hc1, ?_⟩
  have : aeval f s ≠ 0 := fun e => hf ⟨s, s0, e⟩
  rw [map_mul, map_mul, aeval_C]; field_simp

theorem aux_mem_lem_2016 (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) {V V' : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f)
    (hV' : V' ∈ aux_decl_481 W f) (h1 : x ∈ V.V) : x ∈ V'.V := by
  obtain ⟨p, u, hu, hu1, e⟩ := aux_sym_4111 h hW hf hx
  have hp := (aux_sym_10512 h hW hV p).1
    (e ▸ V.V.mul_mem _ _ h1 ((V.V.valuation_le_one_iff _).1 (aeval_eq_of_poly_coeff_lem h hW hf hV hu hu1).le))
  have := (aux_sym_10512 h hW hV' p).2 hp
  rw [← e] at this
  exact aux_mem_lem_1910 _ (aeval_eq_of_poly_coeff_lem h hW hf hV' hu hu1) this

theorem aux_lt_lem_1322 (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) {V V' : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f)
    (hV' : V' ∈ aux_decl_481 W f) (h1 : V.V.valuation x < 1) : V'.V.valuation x < 1 := by
  obtain ⟨p, u, hu, hu1, e⟩ := aux_sym_4111 h hW hf hx
  have h_step_20920 := aeval_eq_of_poly_coeff_lem h hW hf hV hu hu1
  have h_step_6388 := aeval_eq_of_poly_coeff_lem h hW hf hV' hu hu1
  have hp := (aux_sym_10512 h hW hV p).1 (e ▸ V.V.mul_mem _ _ (aux_mem_lem_1946 _ h1) ((V.V.valuation_le_one_iff _).1 h_step_20920.le))
  have hs := (coeff_aeval_iff_of_poly_lem_2 h hW hf hV hp).1 (by rw [← e, Valuation.map_mul, h_step_20920, mul_one]; exact h1)
  have := (coeff_aeval_iff_of_poly_lem_2 h hW hf hV' hp).2 hs
  rwa [← e, Valuation.map_mul, h_step_6388, mul_one] at this

theorem aux_sym_226 {x : L} (hc : (aux_decl_481 W f).Finite) (aux_sym_8036 : (aux_decl_481 W f).Nonempty) (hx : x ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ V ∈ aux_decl_481 W f, x / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ aux_decl_481 W f, V.V.valuation (x / algebraMap K L t) = 1 := by
  choose a ha using aux_sym_5600 (L := L) h hW
  obtain ⟨aux_sym_1489, hV0, hmax⟩ := Set.exists_max_image (aux_decl_481 W f) (fun V => W.valuation (a V x)) hc aux_sym_8036
  have a0 : ∀ V, a V x ≠ 0 := fun V z => by
    have := ha V x; simp only [z, map_zero, Valuation.zero_iff] at this; exact hx this
  refine ⟨a aux_sym_1489 x, a0 aux_sym_1489, fun V hV => ?_, aux_sym_1489, hV0, ?_⟩
  · rw [← V.V.valuation_le_one_iff, map_div₀, ha V x, ← map_div₀, ← map_div₀, V.V.valuation_le_one_iff,
      aux_sym_5914, ← aux_iff_lem_597 W (a0 aux_sym_1489)]
    exact hmax V hV
  · rw [map_div₀, ha aux_sym_1489 x, div_self ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (a0 aux_sym_1489)))]

theorem trace_eq_lem_7 (p : K[X]) (x : L) :
    (Algebra.trace K⟮f⟯ L (aeval f p * x) : L) = aeval f p * (Algebra.trace K⟮f⟯ L x : L) := by
  have e : aeval f p * x = (aeval (AdjoinSimple.gen K f) p) • x := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, AdjoinSimple.coe_aeval_gen_apply]
  rw [e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, AdjoinSimple.coe_aeval_gen_apply]

theorem aux_lem_22558 (hf : Transcendental K f) {x : L} (hx : ∀ V ∈ aux_decl_481 W f, x ∈ V.V) {V : AuxNs5 L W}
    (hV : V ∈ aux_decl_481 W f) : (Algebra.trace K⟮f⟯ L x : L) ∈ V.V := by
  obtain ⟨p, hp1, hpx⟩ := (h.closure K L W hW f hf).2.2.2.2.2.2.1 x hx
  obtain ⟨q, hq, hqW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hpx
  have e : (Algebra.trace K⟮f⟯ L x : L) * aeval f p = aeval f q := by
    rw [mul_comm, ← trace_eq_lem_7 h hW, ← hq]
  exact aux_mem_lem_1910 _ (hp1 V hV) (e ▸ (aux_sym_10512 h hW hV q).2 hqW)

theorem trace_lt_lem_3 (hf : Transcendental K f) {x : L} (hx : ∀ V ∈ aux_decl_481 W f, V.V.valuation x < 1)
    {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) : V.V.valuation (Algebra.trace K⟮f⟯ L x : L) < 1 := by
  by_cases x0 : x = 0
  · simp [x0]
  have cl := h.closure K L W hW f hf
  obtain ⟨t, t0, ht, aux_sym_1489, hV0, h1⟩ := aux_sym_226 h hW cl.1 cl.2.1 x0
  have aux_sym_4070 : W.valuation t < 1 := by
    rw [← aux_sym_3768 aux_sym_1489]
    have := hx aux_sym_1489 hV0
    rwa [← mul_div_cancel₀ x ((_root_.map_ne_zero (algebraMap K L)).2 t0), Valuation.map_mul, h1, mul_one] at this
  have e : x = t • (x / algebraMap K L t) := by
    rw [Algebra.smul_def, mul_div_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)]
  rw [e, LinearMap.map_smul_of_tower, IntermediateField.coe_smul, Algebra.smul_def]
  exact aux_lt_lem_1337 V.V ((aux_sym_3768 V t).2 aux_sym_4070) (aux_lem_22558 h hW hf ht hV)

end aux_sym_5167.AuxNs99.AuxNs4087
