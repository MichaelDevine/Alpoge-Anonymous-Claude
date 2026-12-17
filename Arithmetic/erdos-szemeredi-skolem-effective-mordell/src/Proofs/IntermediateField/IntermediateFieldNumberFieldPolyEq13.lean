module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationNeZero3
public import Proofs.Polynomial.PolyRingHomSubringLt
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq12
public import Proofs.Polynomial.PolyEqZero

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {A B : s.σ.Γ}
  {f : auxDef_13761 s.σ.g → X.K} {b : AuxNs1848 s X.F} {P : AuxNs484 X.F}

theorem AuxNs3973.aux_eq_lem_11981 (h : C.AuxNs3973 A B P) : P.polyCoeffDef_32 = C.aux_sym_8730 A B := by
  rw [AuxNs484.polyCoeffDef_32, h.eqn, h.lcInv]

theorem AuxNs3973.aux_sym_4513 (h : C.AuxNs3973 A B P) (hb : C.AuxNs1843 f b)
    (hm : AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669) (C.aux_sym_8730 A B)) : P.AuxNs5487 b A B s.auxDef_6500 := by
  obtain ⟨hgA, h_step_13420, hδ⟩ := (C.aux_sym_4741 A).aux_sym_356
  obtain ⟨hgB, -, -⟩ := (C.aux_sym_4741 B).aux_sym_356
  have aux_sym_5513 : aux_sym_1376 X.F X.x (C.aux_sym_10431 A) ≠ 0 := hδ
  have h_step_31127 : AuxNs2547 (C.aux_sym_10431 A) (C.aux_sym_2797 A) (C.G A) := (C.aux_sym_4741 A).aux_lem_11925
  obtain ⟨t, -, ht⟩ := hb.aux_sym_7565
  have key : ∀ c' j, aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (b.aux_sym_1845 A (s.σ.s c' j)) =
      t • auxDef_11738 e (la c') j * C.aux_sym_382 A ^ (4 * s.σ.auxDef_1669) / aux_sym_1376 X.F X.x (C.aux_sym_10431 A) ^ 4 :=
    fun c' j => by rw [eq_div_iff (pow_ne_zero _ hδ)]; exact ht A c' j
  have aux_sym_8921 : (C.aux_sym_288 (.inl A)).aux_sym_327 = s.σ.auxDef_1669 := by
    rw [C.aux_eq_lem_11154]; simp [AuxNs1294.auxDef_922]
  have hn : 1 ≤ s.σ.auxDef_1669 := by have := s.σ.two_le; simp only [AuxNs38.auxDef_1669]; omega
  refine ⟨?fraction, h.nonzero, ?polar, ?wronskian, ?fld_2830, ?poly_coeff_fld, ?eqn, ?aux_sym_9797, h.aux_sym_1393⟩
  case fraction =>
    rw [hb.aux_sym_4716 A, ← h_step_31127.aux_iff_lem_739]
    simp only [map_sub, map_mul, h.den.eq, h.num.eq, key, auxDef_13943, Algebra.smul_def]
    field_simp
    ring
  case polar =>
    rw [hb.aux_sym_4716 A, ← h_step_31127.aux_iff_lem_739]
    simp only [map_sub, map_mul, map_pow, h.polar.eq, aevalAeval_C]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ h_step_13420), sub_self]
  case wronskian =>
    rw [hb.aux_sym_4716 A, ← h_step_31127.aux_iff_lem_739]
    simp only [map_sub, map_mul, aevalAeval_C]
    rw [h.wronskian.eq, mul_div_cancel₀ _ (C.aux_ne_zero_lem_985 A B h.num h.den), map_mul, sub_self]
  case fld_2830 =>
    rw [h.eqn]
    refine ⟨?_, (Frame.poly_eq_lem_191 _).trans_le aux_sym_8921.le⟩
    have := (Frame.poly_lem_139 (η := C.aux_sym_288 (.inl A)) (C.aux_sym_2205 A B)).coeff_natDegree
    rwa [Frame.poly_eq_lem_191, aux_sym_8921] at this
  case poly_coeff_fld =>
    intro j
    have := (C.aux_lem_31316 A B).poly_coeff_le_lem_28 j
    rw [aux_sym_8921] at this
    rw [h.eqn]
    exact this
  case aux_sym_9797 =>
    rw [h.aux_eq_lem_11981]; exact hm
  case eqn =>
    set n := s.σ.auxDef_1669 with h_step_51294
    set r := C.aux_sym_2205 A B with h_step_7004
    set z := aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (b.aux_sym_1845 A (s.σ.s A 0)) with h_step_16160
    have hsum : ∑ j ∈ Finset.range (n + 1), aeval (C.aux_sym_10431 A) ((C.polyDef_171 A B).coeff j) * r ^ j = 0 := by
      have h0 := (C.aux_lem_31316 A B).1.aux_eq_zero_lem_331
      rw [as_sum_range_C_mul_X_pow ((C.aux_sym_288 (.inl A)).polyFinsetCoeffDef (C.aux_sym_2205 A B)), Frame.poly_eq_lem_191,
        aux_sym_8921] at h0
      simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] at h0
      exact h0
    have aux_sym_10215 : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (s.σ.polyDef_147 b.aux_sym_4716 (b.aux_sym_1845 A) B) =
        aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (b.aux_sym_1845 A (s.σ.s B 0)) ^ (n - 1) * C.aux_sym_382 B := by
      rw [AuxNs38.polyDef_147, AuxNs38.eq_of_poly_lem_171 (u := C.aux_sym_10431 B) (v := C.aux_sym_2797 B) ?_ ?_
        (AuxNs38.aux_lem_20963 b.core B).aux_lem_224]
      · have hBe := hb.aux_sym_4716 B
        simp only [AuxNs1848.aux_sym_4716] at hBe
        rw [hBe, ← h_step_51294]
      · rw [key, key]; simp only [aux_sym_10431, auxDef_2065, Algebra.smul_def]; field_simp
      · rw [key, key]; simp only [aux_sym_2797, auxDef_13601, Algebra.smul_def]; field_simp
    have hap : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (b.aux_sym_1845 A (s.σ.s B 0)) *
        aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (s.σ.polyDef_147 b.aux_sym_4716 (b.aux_sym_1845 A) B) = r * z ^ n := by
      rw [aux_sym_10215, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, h_step_7004, h_step_16160, aux_sym_2205, auxDef_13943, key,
        key, ← h_step_51294]
      simp only [Algebra.smul_def, div_pow, mul_pow]
      field_simp
    rw [hb.aux_sym_4716 A, ← h_step_31127.aux_iff_lem_739, h.eqn, map_sum]
    calc _ = ∑ j ∈ Finset.range (n + 1), aeval (C.aux_sym_10431 A) ((C.polyDef_171 A B).coeff j) * r ^ j * z ^ (n * n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h_step_45611 : z ^ (n * n) = z ^ (n * j) * z ^ (n * (n - j)) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          rw [map_mul, map_mul, map_pow, aevalAeval_C, map_pow, ← h_step_16160, map_mul, hap, h_step_45611, mul_pow, ← pow_mul]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

end AuxNs3311

end aux_sym_5167.aux_sym_3096
