module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureMatrixDetEqZero5
public import Proofs.Measure.MeasureZmodLogLe5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono fun o ho => h o ho

theorem aux_le_lem_9602 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_union_le (μ := aux_sym_7730) {o | A o} {o | B o}

theorem aux_sym_10511 {M N : ℕ} [NeZero M] [NeZero N] {E₁ : aux_sym_1797 → ZMod M} {E₂ : aux_sym_1797 → ZMod N}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) : AuxNs2909 E₂ :=
  aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hE

theorem aux_lem_12961 {M : ℕ} [NeZero M] {E₁ E₂ : aux_sym_1797 → ZMod M} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {c₁ : ZMod M} (c₂ : ZMod M)
    (hc : IsUnit c₁) : AuxNs2909 fun o => c₁ * E₁ o + c₂ * E₂ o := by
  let f : ZMod M × ZMod M →+ ZMod M :=
    { toFun := fun p => c₁ * p.1 + c₂ * p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu⟩ := hc
    refine ⟨(↑u⁻¹ * y, 0), ?_⟩
    show c₁ * (↑u⁻¹ * y) + c₂ * 0 = y
    rw [mul_zero, add_zero, ← hu, Units.mul_inv_cancel_left]
  exact hE.comp (aux_lem_30302 f hf)

theorem zmod_le_lem_28 {M : ℕ} [NeZero M] {E₁ E₂ : aux_sym_1797 → ZMod M} {V₁ V₂ W : aux_sym_1797 → ℤ} (c₁ c₂ : ℤ) :
    aux_sym_297 (fun o => (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ aux_sym_4713 M W o) ≤
      aux_sym_297 (fun o => E₁ o ≠ aux_sym_4713 M V₁ o) + aux_sym_297 (fun o => E₂ o ≠ aux_sym_4713 M V₂ o) +
        aux_sym_297 (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) := by
  have h1 : ∀ o, (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ aux_sym_4713 M W o →
      (E₁ o ≠ aux_sym_4713 M V₁ o ∨ E₂ o ≠ aux_sym_4713 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o := by
    intro o h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply h
    rw [h₁, h₂]
    simp only [aux_sym_4713, h₃]
    push_cast
    ring
  calc _ ≤ aux_sym_297 (fun o => (E₁ o ≠ aux_sym_4713 M V₁ o ∨ E₂ o ≠ aux_sym_4713 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        aux_le_lem_857 h1
    _ ≤ aux_sym_297 (fun o => E₁ o ≠ aux_sym_4713 M V₁ o ∨ E₂ o ≠ aux_sym_4713 M V₂ o) + aux_sym_297 (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        aux_le_lem_9602 _ _
    _ ≤ _ := by linarith [aux_le_lem_9602 (fun o => E₁ o ≠ aux_sym_4713 M V₁ o) (fun o => E₂ o ≠ aux_sym_4713 M V₂ o)]

theorem log_lem_3 (ω : AuxNs26) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (h_step_6656 : 1 ≤ Hn)
    (h_step_11153 : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) {a : ℕ} (aux_sym_4153 : 1 ≤ a) (aux_sym_2090 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hoff : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) :
    ω.AuxNs6603 (((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / ω.Λ) fun P =>
      (Function.Injective fun v => ((ν v : ℤ) : aux_sym_7243 P)) ∧ ((a : ℕ) : aux_sym_7243 P) ≠ 0 ∧
        ∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : aux_sym_7243 P) ≠ 0 := by
  classical
  set N : Finset ℤ := Finset.univ.image fun v => (a : ℤ) * ν v with hN
  have ha0 : (0 : ℤ) < a := by exact_mod_cast aux_sym_4153
  have hinj : Function.Injective fun v => (a : ℤ) * ν v := fun v v' h => hν (mul_left_cancel₀ ha0.ne' h)
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h_step_19706 : (a : ℝ) ≤ 2 := by exact_mod_cast aux_sym_2090
  have h_step_13249 : (1 : ℝ) ≤ a := by exact_mod_cast aux_sym_4153
  have h_step_20567 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_step_16038 : ∀ x ∈ N, |(x : ℝ)| ≤ 3 * Hn := by
    intro x hx
    rw [hN, Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (h_step_11153 v).1
    have h2 := (h_step_11153 v).2
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsN : (a : ℤ) * wi + 1 ∉ N := by
    intro hs
    rw [hN, Finset.mem_image] at hs
    obtain ⟨v, -, aux_sym_6589⟩ := hs
    apply hoff v
    linear_combination -aux_sym_6589
  have aux_sym_8090 : |(((a : ℤ) * wi + 1 : ℤ) : ℝ)| ≤ 3 * Hn := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hM := zmod_log_lem ω (N := N) (s := (a : ℤ) * wi + 1) (Hn := 3 * Hn) (by linarith) h_step_16038 hsN aux_sym_8090
  rw [hcard] at hM
  refine AuxNs26.AuxNs6603.mono ω hM (by rw [show (2 : ℝ) * (3 * Hn) = 6 * Hn by ring]) ?_
  intro P hP hI
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 := ω.aux_sym_9979 P hP
  have hc : ∀ x y : ℤ, ((x : aux_sym_7243 P) = (y : aux_sym_7243 P)) ↔ ((x : ZMod (P : ℕ)) = (y : ZMod (P : ℕ))) := by
    intro x y
    rw [← map_intCast (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)) x,
      ← map_intCast (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)) y]
    exact (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective.eq_iff
  have hmem : ∀ v, (a : ℤ) * ν v ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    intro v
    rw [Finset.coe_insert]
    exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)))
  have h_step_48857 : (a : ℤ) * wi + 1 ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert _ _
  refine ⟨fun v v' h => ?_, fun h0 => ?_, fun v h0 => ?_⟩
  · have h1 := (hc _ _).1 h
    apply hinj
    apply hI (hmem v) (hmem v')
    show (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v' : ℤ) : ZMod (P : ℕ))
    push_cast
    rw [h1]
  · have h1 : ((a : ℕ) : ZMod (P : ℕ)) = 0 := by
      apply (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective
      rw [map_natCast, h0, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (ZMod (P : ℕ)) (P : ℕ) a).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  · have h1 := (hc _ 0).1 (by rw [h0]; simp)
    apply hsN
    have h2 := hI h_step_48857 (hmem v) (by
      show (((a : ℤ) * wi + 1 : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ))
      push_cast at h1 ⊢
      linear_combination h1)
    rw [h2]
    exact Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)

end aux_sym_10207.aux_sym_5838.AuxNs4733
