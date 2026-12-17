module

public import Proofs.Measure.MeasureZmodPrimeLe73
public import Proofs.Measure.MeasureZmodPrimeEq46
public import Proofs.Measure.MeasureZmodPrimeDefs13
public import Proofs.Measure.MeasureZmodPrimeDefs15
import Proofs.Measure.MeasureZmodPrimeLe74

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112
theorem nnreal_mem_lem_5 (O : AuxNs12 K (AuxNs6406 p)) (X : AuxNs112 O.a) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (X' : AuxNs112 O'.a) (𝒟 : Set (AuxNs112 O'.a)),
      d.aux_sym_9908 X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, AuxNs415 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        AuxNs3724 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, AuxNs6722 Y P := by
  obtain ⟨τ, hτ⟩ := AuxNs2648.aux_eq_lem_10138
  obtain ⟨Ω, d, Y, hX, hY, h_step_6416⟩ := AuxNs2648.aux_exists_lem_346 O X τ
  have aux_sym_960 : ∀ t m, ∃ n ≥ m, AuxNs2648.AuxNs2319 Y n t := fun t m => by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, h_step_6416 n⟩
  refine ⟨Ω, d, Y 0, Set.range Y, hX, Set.mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := aux_sym_960 (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), Set.mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := aux_sym_960 (.adj i) i
    exact ⟨Y (n + 1), Set.mem_range_self _, h hn⟩
private theorem nnreal_lem_46 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (hM : M.aux_sym_127 = 1) {X Y P P' : AuxNs112 a}
include hM
private theorem aux_lem_31296 (h : AuxNs6722 X P) (e : Eqv X Y) : AuxNs6722 Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.aux_sym_4357, by rw [← e.S hM, h.eq, aux_sym_10411, aux_sym_10411, e.aux_sym_9018]⟩
private theorem of_nnreal_lem_217 {l l' c c' : ℝ≥0} (h : AuxNs6722 (l • X) P) (h' : AuxNs6722 (l' • X) P')
    (hc : AuxNs415 P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [AuxNs112.eq_of_nnreal_lem_3, AuxNs112.eq_of_nnreal_lem_3, mul_assoc c, e, ← AuxNs112.eq_of_nnreal_lem_3] at up
  exact up.trans down (hc.smul c c')
private theorem nnreal_lem_53 {l l' : ℝ≥0} (h : AuxNs6722 (l • X) P) (h' : AuxNs6722 (l' • X) P')
    (hc : AuxNs415 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : AuxNs112 a, AuxNs3724 ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      AuxNs6722 Y Q ∧ AuxNs415 P Q ∧ AuxNs415 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' : l' ≠ 0 := (h0.trans h₁).ne'
  have aux_sym_7039 : p * l ≠ 0 := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : AuxNs112 a}, AuxNs415 P Q → AuxNs415 ((p : ℝ≥0) • P) Q := fun hQ => by
    simpa only [AuxNs112.nnreal_eq_lem] using hQ.smul p 1
  refine ⟨of_nnreal_lem_281 hM h'.aux_sym_4357 h.aux_sym_4357 hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [AuxNs112.nnreal_eq_lem] using of_nnreal_lem_217 hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ aux_sym_7039])
  refine of_nnreal_lem_281 hM ((nnreal_iff_lem_2 hM).2 h.aux_sym_4357) h'.aux_sym_4357 (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [AuxNs112.eq_of_nnreal_lem_3]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact of_nnreal_lem_217 hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_of_nnreal_lem_5 {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (hM : M.aux_sym_127 = 1) {X : AuxNs112 a}
    {𝒟 : Set (AuxNs112 a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, AuxNs415 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      AuxNs3724 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, AuxNs6722 Y P) : Nonempty (AuxNs1858 X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → AuxNs6722 (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, h_step_49761, h_step_18222⟩ := hP W hW
      have e := of_nnreal_lem_29 X q 0; rw [add_zero] at e
      refine ⟨P, h_step_49761, fun _ _ => aux_lem_31296 hM h_step_18222 ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq => (hl ⟨q, hq⟩).elim⟩
  choose P h_step_49761 h_step_43411 using pick
  have aux_sym_8809 : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), AuxNs6722 (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact h_step_43411 _ q rfl
  refine ⟨⟨_, nnreal_lem_46, P, aux_sym_8809, fun l _ => hc X hX _ (h_step_49761 l),
    fun l _ l' _ => hc _ (h_step_49761 l) _ (h_step_49761 l'),
    fun l hl l' hl' => nnreal_lem_53 hM (aux_sym_8809 l hl) (aux_sym_8809 l' hl') (hc _ (h_step_49761 l) _ (h_step_49761 l'))
      fun s t => ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (h_step_49761 l) _ (h_step_49761 l') s t
  obtain ⟨Q, hQ, h_step_25255⟩ := hP W hW
  exact ⟨W, Q, hsum, h_step_25255, hc _ (h_step_49761 l) _ hQ, hc _ (h_step_49761 l') _ hQ⟩
theorem aux_exists_lem_30 (O : AuxNs12 K (AuxNs6406 p)) (X : AuxNs112 O.a) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (X' : AuxNs112 O'.a),
      d.aux_sym_9908 X X' ∧ Nonempty (AuxNs6157 X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := nnreal_mem_lem_5 O X
  exact ⟨O', d, X', hd, (nonempty_of_nnreal_lem_5 O'.one hX hc hs hP).elim fun P => P.aux_sym_8417 O'.one⟩
end aux_sym_4249.aux_sym_1256
