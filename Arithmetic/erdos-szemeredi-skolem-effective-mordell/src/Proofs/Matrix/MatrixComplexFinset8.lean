import Proofs.Matrix.MatrixDetTrace13
import Proofs.Matrix.MatrixSubmoduleLinearMapEq9

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs56.aux_sym_169 (n : ℕ) (a : V ν) : AuxNs56 n a a :=
  ⟨0, by rw [aux_decl_185, aux_sym_6445.aux_eq_zero_lem_1117, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs56.trans {n : ℕ} {a b c : V ν} (h : AuxNs56 n a b) (h' : AuxNs56 n b c) :
    AuxNs56 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', aux_decl_185, aux_decl_185, aux_decl_185, aux_sym_6445.aux_lem_8507, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs56.aux_lem_32055 {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : AuxNs56 2 a b) :
    AuxNs56 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have aux_sym_5270 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, aux_decl_185, aux_decl_185, aux_sym_6445.aux_eq_lem_10001, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs4456.aux_eq_lem_15292 (γ : AuxNs4456 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (aux_decl_185 M l) = aux_decl_185 M l' := by
  obtain ⟨l', hl⟩ := ((γ.fld_2461 M (aux_decl_185 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.aux_lem_32055 hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem AuxNs4456.aux_lem_9833 : ∃ γ : AuxNs4456 ν, ∀ Ω, γ.aux_sym_9908 Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, AuxNs56.aux_sym_169 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem AuxNs4456.aux_exists_lem_533 (γ δ : AuxNs4456 ν) :
    ∃ ε : AuxNs4456 ν, ∀ Ω W Z, γ.aux_sym_9908 Ω W → δ.aux_sym_9908 W Z → ε.aux_sym_9908 Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.fld_2461 n _ _).trans (γ.fld_2461 n a a'),
    ((δ.fld_2461 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.aux_sym_9126, δ.aux_sym_9126, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.aux_eq_lem_15292 hM h0 l
      rw [mul_pow, hl, γ.aux_sym_757 M l hM, δ.aux_sym_757 M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end AuxNs4304
