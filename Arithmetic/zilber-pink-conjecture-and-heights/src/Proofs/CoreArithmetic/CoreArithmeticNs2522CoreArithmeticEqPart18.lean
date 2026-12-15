import Proofs.CoreArithmetic.CoreArithmeticNs2522DetMatrix
import Proofs.MatrixLinear.KArtinGaloisEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem CoreArithmeticNs22.core_arithmetic_eq_lem_114 (n : ℕ) (a : V ν) : CoreArithmeticNs22 n a a :=
  ⟨0, by rw [core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_854, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem CoreArithmeticNs22.trans {n : ℕ} {a b c : V ν} (h : CoreArithmeticNs22 n a b) (h' : CoreArithmeticNs22 n b c) :
    CoreArithmeticNs22 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_lt_lem_124, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem CoreArithmeticNs22.core_arithmetic_prop_lem_3772 {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : CoreArithmeticNs22 2 a b) :
    CoreArithmeticNs22 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have linear_recurrence_eq_lem_476 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem CombinatoricsGraphNs704.core_arithmetic_exists_lem_1278 (γ : CombinatoricsGraphNs704 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (core_arithmetic_eq_lem_118 M l) = core_arithmetic_eq_lem_118 M l' := by
  obtain ⟨l', hl⟩ := ((γ.prop_fld_1958 M (core_arithmetic_eq_lem_118 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.core_arithmetic_prop_lem_3772 hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem CombinatoricsGraphNs704.core_arithmetic_eq_lem_7642 : ∃ γ : CombinatoricsGraphNs704 ν, ∀ Ω, γ.CoreArithmeticNs3616 Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, CoreArithmeticNs22.core_arithmetic_eq_lem_114 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem CombinatoricsGraphNs704.core_arithmetic_prop_lem_3570 (γ δ : CombinatoricsGraphNs704 ν) :
    ∃ ε : CombinatoricsGraphNs704 ν, ∀ Ω W Z, γ.CoreArithmeticNs3616 Ω W → δ.CoreArithmeticNs3616 W Z → ε.CoreArithmeticNs3616 Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.prop_fld_1958 n _ _).trans (γ.prop_fld_1958 n a a'),
    ((δ.prop_fld_1958 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.matrix_norm_ne_zero_lem, δ.matrix_norm_ne_zero_lem, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.core_arithmetic_exists_lem_1278 hM h0 l
      rw [mul_pow, hl, γ.combinatorics_graph_eq_lem_258 M l hM, δ.combinatorics_graph_eq_lem_258 M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end CoreArithmeticNs2522
