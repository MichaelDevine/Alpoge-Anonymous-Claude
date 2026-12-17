module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasureIntegralZmodEq8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

theorem AuxNs1686.of_nnreal_lem_367 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    aux_sym_6129 (w.aux_sym_345.aux_decl_194 P n a E) (w.aux_sym_345.aux_decl_194 P n b E) = Cone.aux_decl_156 P n a b :=
  w.aux_sym_345.of_nnreal_lem_367 P h7 ha hb hE

theorem AuxNs1686.AuxNs3805.zmod_exists_of_nnreal_lem_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)
    {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n (sc.τ / 10) E (w.algHomDef_175 β X) := by
  have hPs : P ∈ w.aux_sym_5458 := J.aux_sym_1790 hP
  obtain ⟨E, hE⟩ := aux_lem_4050 w hPs (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_5406 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hb := J.hat
  have h_step_49554 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
    nlinarith [mul_le_mul_of_nonneg_right hd (hP0.trans aux_sym_5406)]
  push_cast
  rw [div_le_iff₀ hq]
  nlinarith

theorem AuxNs1686.AuxNs4512.of_zmod_lem_13 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V V' : aux_sym_1797 → 𝓞 L}
    (h : w.AuxNs4512 P n τ E V) (h' : aux_sym_297 (fun o => V o ≠ V' o) ≤ τ') : w.AuxNs4512 P n (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {o | E o ≠ w.aux_sym_3555 P n (V' o)} ⊆ {o | E o ≠ w.aux_sym_3555 P n (V o)} ∪ {o | V o ≠ V' o} := by
    intro o hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1, hc.2])
  have h2 : aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (V' o)) ≤
      aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (V o)) + aux_sym_297 (fun o => V o ≠ V' o) := by
    unfold aux_sym_297
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem AuxStruct286.aux_le_lem_9606 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) (sc : AuxStruct286)
    (hc : w.aux_sym_9065 ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.aux_sym_9065 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.aux_sym_1729
  have hG : 100 ≤ sc.G := sc.aux_sym_5686.trans sc.aux_sym_10381
  have h_step_41509 : 0 < sc.G := by linarith
  have h_step_24673 := sc.ω.fld_258
  have he1 := sc.aux_le_lem_4608
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have aux_sym_4071 : w.aux_sym_9065 ≤ sc.G := hc.trans sc.aux_sym_10381
  have h_step_21523 : (Fintype.card w.D : ℝ) ≤ sc.G := w.card_le_lem_138.trans aux_sym_4071
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith [w.card_le_lem_138]
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_step_44704 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    nlinarith
  have h_step_7535 : (1920 : ℝ) ≤ (sc.G / sc.e) ^ 15 :=
    calc (1920 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ sc.G / sc.e := hr
      _ ≤ (sc.G / sc.e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
  have aux_sym_7803 : sc.G ^ 2 ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ h_step_41509.le h_step_44704 2
  have heq : (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  have h_step_2030 : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 1920 * sc.G ^ 5 = 1920 * sc.G ^ 2 * sc.G ^ 3 := by ring
      _ ≤ (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := heq
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.fld_1990
  rw [div_le_iff₀ (by positivity)]
  have h_step_36220 : sc.G + sc.G + w.aux_sym_9065 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) =
      (2 * sc.G * sc.e + 18 * w.aux_sym_9065 * sc.G ^ 2) / sc.e := by
    field_simp
    ring
  have aux_sym_7472 : 2 * sc.G * sc.e + 18 * w.aux_sym_9065 * sc.G ^ 2 ≤ 2 * sc.G + 18 * sc.G ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_4071 (sq_nonneg sc.G)]
  have hN : (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.aux_sym_9065 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) ≤
      20 * sc.G ^ 4 / sc.e := by
    rw [h_step_36220, mul_div_assoc', div_le_div_iff_of_pos_right he]
    have hpos : 0 ≤ 2 * sc.G * sc.e + 18 * w.aux_sym_9065 * sc.G ^ 2 := by positivity
    calc (Fintype.card w.D : ℝ) * (2 * sc.G * sc.e + 18 * w.aux_sym_9065 * sc.G ^ 2)
        ≤ sc.G * (2 * sc.G + 18 * sc.G ^ 3) := mul_le_mul h_step_21523 aux_sym_7472 hpos h_step_41509.le
      _ ≤ 20 * sc.G ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 2 ≤ 4 by norm_num)]
  have h2 : 20 * sc.G ^ 4 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have h_step_44847 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [h_step_44847, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem AuxNs1686.dist_le_lem_295 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) (sc : AuxStruct286)
    {x x' : w.W.M.F} (hx : w.aux_sym_49 x sc.G sc.G sc.e) (hx' : w.aux_sym_49 x' sc.G sc.G sc.e) (hω : w.AuxStruct101 sc.ω)
    (hc : w.aux_sym_9065 ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.AuxNs6603 ε fun P => dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.aux_sym_1729
  have he1 := sc.aux_le_lem_4608
  have hG : 100 ≤ sc.G := sc.aux_sym_5686.trans sc.aux_sym_10381
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.dist_sqrt_le_lem_4 hx hx' he hS hS hK0 sc.ω hω h
    (by linarith [AuxStruct286.aux_le_lem_9606 w sc hc])
  have h_step_21241 : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_step_21241] at key
  linarith

end aux_sym_9833.Field.AuxNs305
