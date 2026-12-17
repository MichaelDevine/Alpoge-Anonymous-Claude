module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Galois.GaloisNumberFieldPlace10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)} {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)}
  {s : κ → aux_sym_360 L → ℝ}

theorem finrank_card_le_of_finset_lem_6 (Ps : Finset (aux_sym_360 L)) (P : Nat.Primes) (hP : aux_sym_8606 L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* aux_sym_7243 P) = Module.finrank ℚ L :=
    finrank_ring_hom_eq_lem_6 (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* aux_sym_7243 P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* aux_sym_7243 P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* aux_sym_7243 Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨aux_sym_918, h_step_47526⟩, g1⟩, m1⟩ ⟨⟨⟨aux_sym_3199, ι2⟩, g2⟩, aux_sym_1112⟩ he
    have h1 : aux_sym_918 = P := (Finset.mem_filter.1 m1).2
    have h2 : aux_sym_3199 = P := (Finset.mem_filter.1 aux_sym_1112).2
    subst h1
    subst h2
    have hι : h_step_47526 = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* aux_sym_7243 P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

theorem finrank_card_le_of_finset_lem_2 (Ps : Finset (aux_sym_360 L)) (T : ℝ) (aux_sym_4786 : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have h_step_23817 : ∀ P ∈ Ps.image (fun p : aux_sym_360 L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact finrank_card_le_of_finset_lem_6 Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : aux_sym_360 L => p.1.P) Ps (Module.finrank ℚ L) h_step_23817
  have h2 : (Ps.image fun p : aux_sym_360 L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : aux_sym_360 L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : aux_sym_360 L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : aux_sym_360 L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le aux_sym_4786)
  calc (Ps.card : ℝ) ≤ ((Module.finrank ℚ L * (Ps.image fun p : aux_sym_360 L => p.1.P).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Module.finrank ℚ L * ((Ps.image fun p : aux_sym_360 L => p.1.P).card : ℝ) := by push_cast; ring
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem AuxNs4173.aux_sym_8688 (h : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, aux_sym_5406, -⟩ := h.aux_sym_5528 p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans aux_sym_5406

theorem AuxNs4173.finrank_card_le_lem_5 (h : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
  exact finrank_card_le_of_finset_lem_2 Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.aux_sym_8688

theorem card_eq_of_finset_lem_20 (κ : Type) [Fintype κ] (Ps : Finset (aux_sym_360 L)) (n : ℕ) :
    Fintype.card (finsetDef_376 κ Ps n) = Fintype.card κ + Ps.card * (Fintype.card κ * (2 * n + 1)) := by
  simp only [finsetDef_376, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem AuxNs4173.card_le_of_finrank_lem (h : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := zero_le_one.trans aux_sym_9572
  have aux_sym_6653 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_step_35692 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
    have h_step_42554 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ aux_sym_6653 hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have h_step_36220 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_step_256 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h_step_36220 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_step_256 aux_sym_6653
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  rw [card_eq_of_finset_lem_20]
  push_cast
  have hk := h.card
  have aux_sym_6142 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm' : (Ps.card : ℝ) ≤ sc.T / 100 * sc.T := h.finrank_card_le_lem_5.trans (mul_le_mul_of_nonneg_right h_step_35692 aux_sym_4786)
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hA : (Fintype.card κ : ℝ) * (2 * sc.n + 1) ≤ sc.T * (2 * sc.T + 1) :=
    mul_le_mul hk (by linarith) (by positivity) aux_sym_4786
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤
      (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) :=
    mul_le_mul hm' hA (by positivity) (by positivity)
  have aux_sym_10464 : (10 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have aux_sym_9278 : 10 * sc.T ^ 3 ≤ sc.T ^ 4 := by
    have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right aux_sym_10464 (by positivity)
  have aux_sym_2708 : 10 * sc.T ≤ sc.T ^ 4 := by
    have h_step_54981 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith
  nlinarith

theorem AuxNs4173.finrank_card_le_lem_4 (h : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Module.finrank ℚ L : ℝ) * Fintype.card (finsetDef_376 κ Ps sc.n) ≤ sc.T ^ 5 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := zero_le_one.trans aux_sym_9572
  have aux_sym_6653 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_step_35692 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
    have h_step_42554 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ aux_sym_6653 hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have h_step_36220 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_step_256 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h_step_36220 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_step_256 aux_sym_6653
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  have hN := h.card_le_of_finrank_lem hT hd hn
  have aux_sym_6804 : (0 : ℝ) ≤ Fintype.card (finsetDef_376 κ Ps sc.n) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
  calc (Module.finrank ℚ L : ℝ) * Fintype.card (finsetDef_376 κ Ps sc.n) ≤ (sc.T / 100) * (sc.T ^ 4 / 2) :=
        mul_le_mul h_step_35692 hN aux_sym_6804 (by positivity)
    _ = sc.T ^ 5 / 200 := by ring
    _ ≤ sc.T ^ 5 := by linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869
