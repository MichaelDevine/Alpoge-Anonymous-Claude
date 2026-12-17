module

public import Proofs.NumberField.NumberFieldPlaceMvpoly32

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 NumberField Height Real Module

theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem aux_lem_10389 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} {U : P.AuxNs5284 f} {d : ℕ} {ε : ℝ}
    {err err' : ℝ → ℝ} (h : P.numberFieldFinrankAlgHomDef_32 m k U d ε err) (hle : ∀ L, 0 ≤ L → err L ≤ err' L) :
    P.numberFieldFinrankAlgHomDef_32 m k U d ε err' := by
  intro F _ _ hd φ
  linarith [h F hd φ, hle _ (log_le_lem_384 F)]

def subalgebraFinsetDef (P : Pair) (N : ℕ) : P.AuxNs5284 (0 : Fin N → P.K) where
  A := Algebra.adjoin ℚ (Set.range P.x)
  fg := by classical exact ⟨Finset.univ.image P.x, by simp⟩
  aux_sym_6316 i := Algebra.subset_adjoin ⟨i, rfl⟩
  aux_sym_4011 _ := Subalgebra.zero_mem _

theorem aux_lem_12332 (count : numberFieldFinrankAevalDef_3) (P : Pair) (m k N d : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {err : ℝ → ℝ} (h_step_1806 : ∀ L, 0 ≤ L → 0 ≤ err L) : P.numberFieldFinrankAlgHomDef_32 m k (subalgebraFinsetDef P N) d ε err := by
  intro F _ _ hd φ
  have hf : (fun i : Fin N => φ ⟨(0 : Fin N → P.K) i, (subalgebraFinsetDef P N).aux_sym_4011 i⟩) = 0 := by
    funext i
    exact (congrArg φ (Subtype.ext rfl)).trans (map_zero φ)
  rw [hf, logHeight_zero, zero_div]
  have h1 := (count P F fun i => φ ⟨P.x i, (subalgebraFinsetDef P N).aux_sym_6316 i⟩).2.1
  have h2 : 0 ≤ logHeight (fun i => φ ⟨P.x i, (subalgebraFinsetDef P N).aux_sym_6316 i⟩) :=
    Real.log_nonneg (one_le_mulHeight _)
  have h3 := h_step_1806 _ (log_le_lem_384 F)
  have h4 := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) h1
  have h5 := mul_nonneg (add_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hε)
    (div_nonneg h2 (Nat.cast_nonneg d : (0 : ℝ) ≤ d))
  linarith

theorem aux_le_lem_7602 (m d : ℕ) (C C' L : ℝ) (hL : 0 ≤ L) :
    (m : ℝ) * (C * (1 + L) / d) + C' ≤ (m * |C| + |C'|) * (1 + L) := by
  have h1 : 0 ≤ 1 + L := by linarith
  have h2 : C * (1 + L) / d ≤ |C| * (1 + L) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, div_zero]
      exact mul_nonneg (abs_nonneg C) h1
    · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_le_iff₀ (by linarith)]
      calc C * (1 + L) ≤ |C| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self C) h1
        _ ≤ |C| * (1 + L) * d := le_mul_of_one_le_right (mul_nonneg (abs_nonneg C) h1) hd'
  have h3 : C' ≤ |C'| * (1 + L) :=
    (le_abs_self C').trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  calc (m : ℝ) * (C * (1 + L) / d) + C' ≤ m * (|C| * (1 + L)) + |C'| * (1 + L) := add_le_add h4 h3
    _ = (m * |C| + |C'|) * (1 + L) := by ring

theorem aux_lem_15295 : auxDef_13034 := by
  intro count aux_sym_4531
  refine ⟨fun 𝒟 frames P m k N f hf ε hε => ?_, fun frames P m k N f hf d ε hε => ?_⟩
  · by_cases aux_sym_706 : f = 0
    · subst aux_sym_706
      exact ⟨subalgebraFinsetDef P N, fun d _ => ⟨0, aux_lem_12332 count P m k N d hε.le fun L _ => by simp⟩⟩
    · obtain ⟨U, hU⟩ := aux_sym_4531 𝒟 _ frames P m k N f hf aux_sym_706 ε hε
      refine ⟨U, fun d hd => ?_⟩
      obtain ⟨C, C', h⟩ := hU d hd
      exact ⟨m * |C| + |C'|, aux_lem_10389 h fun L hL => aux_le_lem_7602 m d C C' L hL⟩
  · by_cases aux_sym_706 : f = 0
    · subst aux_sym_706
      refine ⟨subalgebraFinsetDef P N, 0, aux_lem_12332 count P m k N d hε.le fun L hL => ?_⟩
      show 0 ≤ (m : ℝ) * (L / d) + 0
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) (div_nonneg hL (Nat.cast_nonneg d))) le_rfl
    · obtain ⟨U, hU⟩ := aux_sym_4531 {d} _ (frames d) P m k N f hf aux_sym_706 ε hε
      obtain ⟨C, C', h⟩ := hU d (Set.mem_singleton d)
      refine ⟨U, m * (C / d) + C', aux_lem_10389 h fun L _ => le_of_eq ?_⟩
      show (m : ℝ) * ((L + C) / d) + C' = m * (L / d) + (m * (C / d) + C')
      ring

end aux_sym_5167.V.AuxNs6103
