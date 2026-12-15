import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452
import Proofs.PolynomialRings.ArtinGaloisNs1846Lt310

set_option linter.unusedSectionVars false

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module

section gen
variable {E : Type} [Field E] (A : ValuationSubring E)

theorem val_iff_lem_18 {x : E} (hx : x ≠ 0) : A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

theorem val_norm_iff_lem_6 {x y : E} (hy : y ≠ 0) : A.valuation x ≤ A.valuation y ↔ x / y ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]

theorem val_iff_lem_448 {x : E} (hx : x ≠ 0) : A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  constructor
  · intro h
    exact ⟨(A.valuation_le_one_iff _).1 h.le, (A.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm ((A.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => ((val_iff_lem_18 A hx).1 h) h2)

theorem artin_galois_ne_zero_of_val_lem_2 {x u : E} (hu : A.valuation u = 1) (h : x * u ∈ A) : x ∈ A := by
  have u0 : u ≠ 0 := fun z => by rw [z, map_zero] at hu; exact zero_ne_one hu
  have := A.mul_mem _ _ h ((val_iff_lem_448 A u0).1 hu).2
  rwa [mul_assoc, mul_inv_cancel₀ u0, mul_one] at this

end gen

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem artin_galois_mem_lem_718 (V : Comp2 L W) (a : K) : algebraMap K L a ∈ V.V ↔ a ∈ W := V.above a

theorem coeff_val_iff_lem (V : Comp2 L W) (a : K) : V.V.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [val_iff_lem_18 _ ((_root_.map_ne_zero _).2 ha), val_iff_lem_18 _ ha, ← map_inv₀, artin_galois_mem_lem_718]

theorem sqrtNormDef {q : K[X]} (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (∀ n, (C c * q).coeff n ∈ W) ∧ ∃ n, W.valuation ((C c * q).coeff n) = 1 := by
  obtain ⟨n0, core_arithmetic_le_lem_1142, hmax⟩ := q.support.exists_max_image (fun n => W.valuation (q.coeff n))
    (nonempty_support_iff.2 hq)
  have q0 : q.coeff n0 ≠ 0 := mem_support_iff.1 core_arithmetic_le_lem_1142
  refine ⟨(q.coeff n0)⁻¹, inv_ne_zero q0, fun n => ?_, n0, ?_⟩
  · by_cases hn : q.coeff n = 0
    · simp [hn]
    rw [coeff_C_mul, inv_mul_eq_div]; exact (val_norm_iff_lem_6 W q0).1 (hmax n (mem_support_iff.2 hn))
  · rw [coeff_C_mul, inv_mul_cancel₀ q0, map_one]

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct204) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem val_prod_le_lem (V : Comp2 L W) (x : L) : ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) :=
  ((h.basic K L W hW).2.2.1 V).2.1 x

theorem matrix_linear_mem_of_mvpoly_poly_lem_218 {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) (p : K[X]) : aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W :=
  (((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p

theorem artin_galois_mem_lem_482 {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) : f ∈ V.V := by
  have := (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV X).2 fun n => by rw [coeff_X]; split_ifs <;> simp
  simpa using this

theorem coeff_val_iff_lem_2 (hf : Transcendental K f) {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ W) : V.V.valuation (aeval f p) < 1 ↔ ∀ n, W.valuation (p.coeff n) < 1 := by
  constructor
  · intro hlt n
    by_cases p0 : p = 0
    · simp [p0]
    have ne : aeval f p ≠ 0 := fun e => hf ⟨p, p0, e⟩
    obtain ⟨t, ht⟩ := val_prod_le_lem h hW V (aeval f p)
    have t0 : t ≠ 0 := by
      rintro rfl; simp only [map_zero, Valuation.zero_iff] at ht; exact ne ht
    have IsMatrixLinearExistsPred212 : W.valuation t < 1 := (coeff_val_iff_lem V t).1 (ht ▸ hlt)
    have hq := (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV (C t⁻¹ * p)).1 (by
      rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, Valuation.map_mul, ht, ← Valuation.map_mul, ← map_mul,
        inv_mul_cancel₀ t0, map_one, Valuation.map_one])
    have := hq n
    rw [coeff_C_mul] at this
    calc W.valuation (p.coeff n) = W.valuation t * W.valuation (t⁻¹ * p.coeff n) := by
          rw [← Valuation.map_mul, ← mul_assoc, mul_inv_cancel₀ t0, one_mul]
      _ ≤ W.valuation t := mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 this)
      _ < 1 := IsMatrixLinearExistsPred212
  · intro hs
    rw [aeval_eq_sum_range]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def]
    exact val_lt_lem_310 V.V ((coeff_val_iff_lem V _).2 (hs i)) (V.V.pow_mem (artin_galois_mem_lem_482 h hW hV) i)

theorem val_eq_of_coeff_lem_2 (hf : Transcendental K f) {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) {u : K[X]}
    (hu : ∀ n, u.coeff n ∈ W) (h1 : ∃ n, W.valuation (u.coeff n) = 1) : V.V.valuation (aeval f u) = 1 := by
  obtain ⟨n, hn⟩ := h1
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 ((matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV u).2 hu)) (not_lt.1 fun hlt => ?_)
  have := (coeff_val_iff_lem_2 h hW hf hV hu).1 hlt n
  rw [hn] at this; exact lt_irrefl _ this

theorem mvpoly_poly_exists_lem_126 (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) : ∃ p u : K[X], (∀ n, u.coeff n ∈ W) ∧
    (∃ n, W.valuation (u.coeff n) = 1) ∧ x * aeval f u = aeval f p := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K x).1 hx
  by_cases s0 : s = 0
  · exact ⟨0, 1, fun n => by rw [coeff_one]; split_ifs <;> simp, ⟨0, by simp⟩, by simp [s0]⟩
  obtain ⟨c, c0, hc, hc1⟩ := sqrtNormDef s0
  refine ⟨C c * r, C c * s, hc, hc1, ?_⟩
  have : aeval f s ≠ 0 := fun e => hf ⟨s, s0, e⟩
  rw [map_mul, map_mul, aeval_C]; field_simp

theorem artin_galois_mem_lem_1000 (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) {V V' : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f)
    (hV' : V' ∈ tot_deg_sum_prod_exists_lem W f) (h1 : x ∈ V.V) : x ∈ V'.V := by
  obtain ⟨p, u, hu, hu1, e⟩ := mvpoly_poly_exists_lem_126 h hW hf hx
  have hp := (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV p).1
    (e ▸ V.V.mul_mem _ _ h1 ((V.V.valuation_le_one_iff _).1 (val_eq_of_coeff_lem_2 h hW hf hV hu hu1).le))
  have := (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV' p).2 hp
  rw [← e] at this
  exact artin_galois_ne_zero_of_val_lem_2 _ (val_eq_of_coeff_lem_2 h hW hf hV' hu hu1) this

theorem val_lt_lem_306 (hf : Transcendental K f) {x : L} (hx : x ∈ K⟮f⟯) {V V' : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f)
    (hV' : V' ∈ tot_deg_sum_prod_exists_lem W f) (h1 : V.V.valuation x < 1) : V'.V.valuation x < 1 := by
  obtain ⟨p, u, hu, hu1, e⟩ := mvpoly_poly_exists_lem_126 h hW hf hx
  have h_step_hyp_23610 := val_eq_of_coeff_lem_2 h hW hf hV hu hu1
  have h_eq_hyp_1106 := val_eq_of_coeff_lem_2 h hW hf hV' hu hu1
  have hp := (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV p).1 (e ▸ V.V.mul_mem _ _ (val_lt_lem_204 _ h1) ((V.V.valuation_le_one_iff _).1 h_step_hyp_23610.le))
  have hs := (coeff_val_iff_lem_2 h hW hf hV hp).1 (by rw [← e, Valuation.map_mul, h_step_hyp_23610, mul_one]; exact h1)
  have := (coeff_val_iff_lem_2 h hW hf hV' hp).2 hs
  rwa [← e, Valuation.map_mul, h_eq_hyp_1106, mul_one] at this

theorem tensorLiouvilleDef_6 {x : L} (hc : (tot_deg_sum_prod_exists_lem W f).Finite) (coeff_ne_zero_of_val_lem : (tot_deg_sum_prod_exists_lem W f).Nonempty) (hx : x ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation (x / algebraMap K L t) = 1 := by
  choose a ha using val_prod_le_lem (L := L) h hW
  obtain ⟨matrix_linear_eq_zero_lem_172, hV0, hmax⟩ := Set.exists_max_image (tot_deg_sum_prod_exists_lem W f) (fun V => W.valuation (a V x)) hc coeff_ne_zero_of_val_lem
  have a0 : ∀ V, a V x ≠ 0 := fun V z => by
    have := ha V x; simp only [z, map_zero, Valuation.zero_iff] at this; exact hx this
  refine ⟨a matrix_linear_eq_zero_lem_172 x, a0 matrix_linear_eq_zero_lem_172, fun V hV => ?_, matrix_linear_eq_zero_lem_172, hV0, ?_⟩
  · rw [← V.V.valuation_le_one_iff, map_div₀, ha V x, ← map_div₀, ← map_div₀, V.V.valuation_le_one_iff,
      artin_galois_mem_lem_718, ← val_norm_iff_lem_6 W (a0 matrix_linear_eq_zero_lem_172)]
    exact hmax V hV
  · rw [map_div₀, ha matrix_linear_eq_zero_lem_172 x, div_self ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (a0 matrix_linear_eq_zero_lem_172)))]

theorem artin_galois_eq_lem_1246 (p : K[X]) (x : L) :
    (Algebra.trace K⟮f⟯ L (aeval f p * x) : L) = aeval f p * (Algebra.trace K⟮f⟯ L x : L) := by
  have e : aeval f p * x = (aeval (AdjoinSimple.gen K f) p) • x := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, AdjoinSimple.coe_aeval_gen_apply]
  rw [e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, AdjoinSimple.coe_aeval_gen_apply]

theorem sum_prop_of_witt_card_lem (hf : Transcendental K f) {x : L} (hx : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) {V : Comp2 L W}
    (hV : V ∈ tot_deg_sum_prod_exists_lem W f) : (Algebra.trace K⟮f⟯ L x : L) ∈ V.V := by
  obtain ⟨p, hp1, hpx⟩ := (h.closure K L W hW f hf).2.2.2.2.2.2.1 x hx
  obtain ⟨q, hq, hqW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hpx
  have e : (Algebra.trace K⟮f⟯ L x : L) * aeval f p = aeval f q := by
    rw [mul_comm, ← artin_galois_eq_lem_1246 h hW, ← hq]
  exact artin_galois_ne_zero_of_val_lem_2 _ (hp1 V hV) (e ▸ (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV q).2 hqW)

theorem val_lt_lem_32 (hf : Transcendental K f) {x : L} (hx : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation x < 1)
    {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) : V.V.valuation (Algebra.trace K⟮f⟯ L x : L) < 1 := by
  by_cases x0 : x = 0
  · simp [x0]
  have cl := h.closure K L W hW f hf
  obtain ⟨t, t0, ht, matrix_linear_eq_zero_lem_172, hV0, h1⟩ := tensorLiouvilleDef_6 h hW cl.1 cl.2.1 x0
  have IsMatrixLinearExistsPred212 : W.valuation t < 1 := by
    rw [← coeff_val_iff_lem matrix_linear_eq_zero_lem_172]
    have := hx matrix_linear_eq_zero_lem_172 hV0
    rwa [← mul_div_cancel₀ x ((_root_.map_ne_zero (algebraMap K L)).2 t0), Valuation.map_mul, h1, mul_one] at this
  have e : x = t • (x / algebraMap K L t) := by
    rw [Algebra.smul_def, mul_div_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)]
  rw [e, LinearMap.map_smul_of_tower, IntermediateField.coe_smul, Algebra.smul_def]
  exact val_lt_lem_310 V.V ((coeff_val_iff_lem V t).2 IsMatrixLinearExistsPred212) (sum_prop_of_witt_card_lem h hW hf ht hV)

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
