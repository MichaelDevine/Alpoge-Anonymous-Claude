module

public import Proofs.Measure.MeasureZmodPrimeLe25
public import Proofs.Measure.MeasureZmodPrimeEq13
public import Proofs.Measure.MeasureZmodPrimeDefs
public import Proofs.Measure.MeasureZmodPrimeDefs3
import Proofs.Measure.MeasureZmodPrimeLe27

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112
theorem nnreal_mem_lem_5 (O : AuxNs12 K (AuxNs6406 p)) (X : AuxNs112 O.a) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (X' : AuxNs112 O'.a) (𝒟 : Set (AuxNs112 O'.a)), d.aux_sym_9908 X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, AuxNs415 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, AuxNs3724 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, AuxNs6722 Y P := by
  obtain ⟨τ, hτ⟩ := AuxNs2648.aux_eq_lem_10138
  obtain ⟨Ω, d, Y, aux_sym_1814, compat, done⟩ := AuxNs2648.aux_exists_lem_346 O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, aux_sym_1814, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : AuxNs2648.AuxNs2319 Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : AuxNs2648.AuxNs2319 Y n (.adj i)) hn⟩
private theorem nnreal_lem_46 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (hM : M.aux_sym_127 = 1) {X Y P P' : AuxNs112 a}
include hM
private theorem aux_lem_31296 (h : AuxNs6722 X P) (e : Eqv X Y) : AuxNs6722 Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.aux_sym_4357, by rw [← e.S hM, h.eq, aux_sym_10411, aux_sym_10411, e.aux_sym_9018]⟩
private theorem of_nnreal_lem_217 {l l' c c' : ℝ≥0} (h : AuxNs6722 (l • X) P) (h' : AuxNs6722 (l' • X) P') (hc : AuxNs415 P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [AuxNs112.eq_of_nnreal_lem_3, AuxNs112.eq_of_nnreal_lem_3, mul_assoc, e] at h₁
  rw [AuxNs112.eq_of_nnreal_lem_3] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem nnreal_lem_53 {l l' : ℝ≥0} (h : AuxNs6722 (l • X) P) (h' : AuxNs6722 (l' • X) P') (hc : AuxNs415 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : AuxNs112 a, AuxNs3724 ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ AuxNs6722 Y Q ∧
      AuxNs415 P Q ∧ AuxNs415 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_step_51736 : 0 < l' := h0.trans h₁
  have right : ∀ {W}, AuxNs415 P W → AuxNs415 ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [AuxNs112.nnreal_eq_lem] using hW.smul p 1
  constructor
  · refine of_nnreal_lem_281 hM h'.aux_sym_4357 h.aux_sym_4357 hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [AuxNs112.nnreal_eq_lem] using of_nnreal_lem_217 hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine of_nnreal_lem_281 hM ((nnreal_iff_lem_2 hM).2 h.aux_sym_4357) h'.aux_sym_4357 (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [AuxNs112.eq_of_nnreal_lem_3]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div h_step_51736]
    · exact of_nnreal_lem_217 hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_of_nnreal_lem_5 {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} {𝒟 : Set (AuxNs112 a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, AuxNs415 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, AuxNs3724 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, AuxNs6722 Y P) : Nonempty (AuxNs1858 X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → AuxNs6722 (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, aux_sym_8809⟩ := hP W hW
      have e := of_nnreal_lem_29 X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => aux_lem_31296 hM aux_sym_8809 ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem aux_sym_8809 using ex
  refine ⟨⟨Set.range NNRat.cast, nnreal_lem_46, P, aux_sym_8809, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine nnreal_lem_53 hM (aux_sym_8809 l hl) (aux_sym_8809 l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, h_step_31852⟩ := hP W hW
  exact ⟨W, Q, sum, h_step_31852, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem aux_exists_lem_30 (O : AuxNs12 K (AuxNs6406 p)) (X : AuxNs112 O.a) :
    ∃ (O' : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O'.a) (X' : AuxNs112 O'.a), d.aux_sym_9908 X X' ∧ Nonempty (AuxNs6157 X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := nnreal_mem_lem_5 O X
  obtain ⟨P⟩ := nonempty_of_nnreal_lem_5 O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.aux_sym_8417 O'.one⟩

end aux_sym_4249.aux_sym_1256
