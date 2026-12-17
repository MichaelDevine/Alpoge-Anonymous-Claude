module

public import Proofs.General.AuxModule148
public import Proofs.Measure.MeasureGaloisNumberFieldLe
public import Proofs.Measure.MeasureGaloisNumberFieldMem10
public import Proofs.Measure.MeasureGaloisNumberField199
public import Proofs.Measure.MeasureGaloisIntermediateFieldLe
public import Proofs.Measure.MeasureGaloisIntermediateFieldLe2
public import Proofs.Measure.MeasureGaloisNumberField139
public import Proofs.Measure.MeasureGaloisNumberField167
public import Proofs.Measure.MeasureGaloisNumberField207
public import Proofs.Measure.MeasureGaloisNumberField127
public import Proofs.Measure.MeasureGaloisIntermediateFieldEq
public import Proofs.Measure.MeasureGaloisNumberField176
public import Proofs.Measure.MeasurePrimeExpLe
public import Proofs.Galois.GaloisNumberFieldFinrankLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_74 (n : ℕ) : ℕ := 50 * n

def aux_sym_2818 (N n M : ℕ) : ℝ≥0 := Real.toNNReal (((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))

def auxDef_8583 (q g : ℕ) (S : ℝ) : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * g)

def auxDef_9846 (q g : ℕ) (S m : ℝ) : ℕ := auxDef_8583 q g S * ⌈m⌉₊ * ⌈m⌉₊

def auxDef_741 (d n : ℕ) : ℕ := d * (aux_sym_74 n * (aux_sym_74 n + 1) / 2 + (aux_sym_74 n + 1) * n)

def logDef_116 (d n : ℕ) (c₀ aux_sym_8132 S h ν aux_sym_2428 : ℝ) (eL : ℝ) : ℝ :=
  auxDef_741 d n * (c₀ * aux_sym_8132) + S ^ 30 + S ^ 31 +
    aux_sym_2428 * (h / c₀ * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40

def auxDef_3092 (d n : ℕ) (h_step_37924 S : ℝ) : ℝ := auxDef_741 d n * (h_step_37924 + 1 / S) + 1 / S + 1 / S + 1 / S + 1 / S

def aux_sym_1499 (g : ℕ) (Θ c₀ aux_sym_4553 S : ℝ) : ℝ := (2 : ℝ) ^ g / Θ * (aux_sym_4553 + g * S ^ 46) / c₀

def auxDef_10341 (g : ℕ) (Θ c₀ eL S ρ : ℝ) : ℝ := 3 * ((2 : ℝ) ^ g / Θ * (eL + 3 * g / S) + 1 / S) / c₀ + ρ + 1

open Classical in
def intermediateFieldAlgHomDef_23 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) then
    Classical.choose (aux_sym_5632 w₀ hϖ.1 hϖ.2.1 hϖ.2.2)
  else 0

open Classical in
def intermediateFieldAlgHomDef_12 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ then
    Classical.choose (nnreal_card_le_lem_3 w₀ hϖ.1 hϖ.2)
  else 0

abbrev auxDef_8292 (n g : ℕ) : Type := {x : Fin (aux_sym_74 n + 1) × Fin (2 ^ g) // x ∈ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)}

abbrev auxDef_7616 (n g : ℕ) : Type := {x : Fin (aux_sym_74 n + 1) × Fin (2 ^ g) // x ∉ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)}

def cardDef_143 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × auxDef_8292 n g)

def cardDef_31 (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × auxDef_7616 n g)

def auxDef_8807 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) : Fin (cardDef_143 N n M g) → ℤ → ℕ := fun t k =>
  f ((Fintype.equivFin _).symm t).1.1 k - ((Fintype.equivFin _).symm t).1.2.1

def auxDef_10756 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x : ℝ) : Fin (cardDef_31 N n M g) → Bool → ℤ → ℕ :=
  fun t b =>
    expNnrealFinsetDef_2 (slice (2 ^ g) (64 * n) (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 ((Fintype.equivFin _).symm t).1
        (if b then ((Fintype.equivFin _).symm t).2.1.1 else Fin.rev ((Fintype.equivFin _).symm t).2.1.1))
      ((Fintype.equivFin _).symm t).2.1.2) 1 η ⌈x⌉₊

structure AuxNs1374 (w : AuxNs1686 L) (sc : AuxStruct286) (h : ℝ) (n N M : ℕ) (f : Fin N → ℤ → ℕ) (β₀ η : ℝ) (q g : ℕ)
    (S G : ℝ) (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) (m : ℝ) : Prop where
  host : w.toAuxStruct6 = w₀.toAuxStruct6
  reg : w.AuxNs6363 sc.ω S G
  ST : S ≤ sc.T
  aux_sym_6435 : sc.e ≤ S⁻¹ ^ 14
  fld_2803 : sc.τ ≤ aux_sym_358 S
  fld_2789 : w.aux_sym_9065 ≤ sc.T
  aux_sym_3054 : AuxNs6111 sc.ω sc.n n f β₀ h η
  hS : S ^ 12 ≤ h
  hG : h / (aux_sym_2818 N n M : ℝ) ≤ G
  card : ((N * n * M * (aux_sym_74 n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S
  aux_sym_3946 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)
  aux_sym_8560 : 10 ≤ g
  fld_2904 : η ≤ 1 / (2 : ℝ) ^ g
  aux_sym_7269 : aux_sym_6058 sc.ω S sc.n q
  log_card_fld : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * Real.log (auxDef_9846 q g S m) ≤ S
  fld_1329 : ∀ P ∈ sc.ω.S, max (intermediateFieldAlgHomDef_23 w₀ ϖ) (intermediateFieldAlgHomDef_12 w₀ ϖ) ≤ (P : ℝ) ∧ aux_sym_74 n < (P : ℕ)
  fld_1270 : intermediateFieldAlgHomDef_12 w₀ ϖ ^ aux_sym_74 n * S ^ 30 ≤ m ∧ (4 : ℝ) ^ aux_sym_74 n * S ^ 30 ≤ m
  gen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤
  conj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ
  node : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)

def auxDef_9820 (N n M g : ℕ) :
    ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × Fin (2 ^ g) ≃ Fin (cardDef_143 N n M g) ⊕ Fin (cardDef_31 N n M g) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.sumCompl (· ∈ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n))).symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Fintype.equivFin ((Fin N × Fin n × Fin M) × auxDef_8292 n g))
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × auxDef_7616 n g)))))

theorem aux_lem_20078 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∈ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)) :
    auxDef_9820 N n M g y =
      Sum.inl (Fintype.equivFin ((Fin N × Fin n × Fin M) × auxDef_8292 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [auxDef_9820, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem aux_lem_11160 {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∉ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)) :
    auxDef_9820 N n M g y =
      Sum.inr (Fintype.equivFin ((Fin N × Fin n × Fin M) × auxDef_7616 n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [auxDef_9820, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

set_option maxHeartbeats 800000 in
open Classical in
theorem aux_sym_4681 (w : AuxNs1686 L) (sc : AuxStruct286) (h : ℝ) {n N M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (q g : ℕ)
    [NeZero q] {S G : ℝ} (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) {m : ℝ}
    [NeZero (auxDef_9846 q g S m)] (hr : AuxNs1374 w sc h n N M f β₀ η q g S G w₀ ϖ m) (τ : L ≃ₐ[ℚ] L)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {aux_sym_3376 aux_sym_8132 h_step_37924 ν : ℝ} (aux_sym_6679 : aux_sym_3376 ≤ S ^ 7) (aux_sym_1213 : 0 ≤ h_step_37924) (h_step_38604 : h_step_37924 ≤ 1) (h_step_36950 : 0 ≤ aux_sym_8132) (h_step_39842 : aux_sym_8132 ≤ G)
    (hν : 0 ≤ ν)
    (he : (2 : ℝ) ^ g * (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S + 3 * g / S) ≤ 1)
    (h_step_27561 : logDef_116 (Fintype.card (L ≃ₐ[ℚ] L)) n (aux_sym_2818 N n M) aux_sym_8132 S h ν (intermediateFieldAlgHomDef_23 w₀ ϖ)
        (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S) + g * S ^ 46 ≤ G)
    (h_step_7473 : (2 : ℝ) ^ g / (64 * n) * (logDef_116 (Fintype.card (L ≃ₐ[ℚ] L)) n (aux_sym_2818 N n M) aux_sym_8132 S h ν (intermediateFieldAlgHomDef_23 w₀ ϖ)
        (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S) + g * S ^ 46) ≤ G)
    (h_step_37846 : ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
      (E : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)),
      AuxNs2909 (fun o i => E i o) →
        aux_sym_2804 (algHomZmodNnrealDef w P sc.n (fun β i => aux_sym_2818 N n M • aux_sym_3673 (n := n) f h η (aux_sym_74 n) β i) (fun _ => s) E) ≤ ν)
    (sc' : AuxStruct286) (h_step_22505 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (aux_sym_7719 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ aux_sym_358 S)
    (h_step_48060 : ∀ J : ∀ α : Fin N × Fin n × Fin M, w.aux_sym_345.AuxNs3805 sc' (auxDef_9846 q g S m)
        (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) h η),
      w.aux_sym_345.AuxNs5885 J aux_sym_3376 aux_sym_8132 h_step_37924)
    (aux_sym_8036 : Nonempty (∀ α : Fin N × Fin n × Fin M, w.aux_sym_345.AuxNs3805 sc' (auxDef_9846 q g S m)
        (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) h η)))
    (x : ℝ) (hnx : sc.n = ⌈x⌉₊)
    (J : ∀ ν : Fin (cardDef_143 N n M g) ⊕ Fin (cardDef_31 N n M g),
      w.AuxNs3532 sc q fun τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (aux_sym_10207.algHomDef_45 L (auxDef_8807 f g) (auxDef_10756 f g η x) τ ν τ')) h η) :
    AuxNs1108 w J (S ^ 3 / aux_sym_2818 N n M)
      (aux_sym_1499 g (64 * n) (aux_sym_2818 N n M)
        (logDef_116 (Fintype.card (L ≃ₐ[ℚ] L)) n (aux_sym_2818 N n M) aux_sym_8132 S h ν (intermediateFieldAlgHomDef_23 w₀ ϖ) (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S))
        S)
      (auxDef_10341 g (64 * n) (aux_sym_2818 N n M) (auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S) S
          (Real.sqrt (N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (cardDef_143 N n M g + cardDef_31 N n M g)) := by
  classical
  obtain ⟨aux_sym_8602, h_step_25833, h_step_25600, h_step_17459, h_step_8269, hβ₀, h_step_23650, h_step_45111⟩ := hr.aux_sym_3054
  have h_step_4953 : (100 : ℝ) ≤ S := hr.reg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_46688 : (0 : ℝ) ≤ 1 / S := div_nonneg zero_le_one hS0.le
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.aux_sym_7409]; norm_num)
  have h_step_16601 : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis w.b]
  have aux_sym_1538 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_43568 : intermediateFieldAlgHomDef_23 w₀ ϖ = Classical.choose (aux_sym_5632 w₀ hr.gen hr.conj hr.node) := by
    rw [intermediateFieldAlgHomDef_23, dif_pos ⟨hr.gen, hr.conj, hr.node⟩]
  have aux_sym_10160 : intermediateFieldAlgHomDef_12 w₀ ϖ = Classical.choose (nnreal_card_le_lem_3 w₀ hr.gen hr.conj) := by
    rw [intermediateFieldAlgHomDef_12, dif_pos ⟨hr.gen, hr.conj⟩]
  have h_step_45135 : 0 ≤ intermediateFieldAlgHomDef_23 w₀ ϖ := by rw [h_step_43568]; exact (Classical.choose_spec (aux_sym_5632 w₀ hr.gen hr.conj hr.node)).1.le
  have h3 : auxDef_9846 q g S m ≠ 0 := NeZero.ne _
  have h1 : auxDef_8583 q g S ≠ 0 := fun h0 => h3 (by simp [auxDef_9846, h0])
  have hm0 : ⌈m⌉₊ ≠ 0 := fun h0 => h3 (by simp [auxDef_9846, h0])
  haveI : NeZero (auxDef_8583 q g S) := ⟨h1⟩
  haveI : NeZero ⌈m⌉₊ := ⟨hm0⟩
  haveI : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g)) := ⟨h1⟩
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => h1 (by simp [auxDef_8583, h0, zero_pow (show 2 * g ≠ 0 by have := hr.aux_sym_8560; omega)])))
  have hm1 : (1 : ℝ) ≤ (⌈m⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have h_step_10834 : ((auxDef_8583 q g S : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) := by simp [auxDef_8583]
  have h_step_31602 : ((auxDef_9846 q g S m : ℕ) : ℝ) = (auxDef_8583 q g S : ℝ) * ⌈m⌉₊ * ⌈m⌉₊ := by simp [auxDef_9846]
  have h_step_14347 : (q : ℝ) ≤ auxDef_8583 q g S := by rw [h_step_10834]; nlinarith
  have h_step_13262 : (auxDef_8583 q g S : ℝ) ≤ auxDef_9846 q g S m := by
    rw [h_step_31602]; have : (0 : ℝ) ≤ auxDef_8583 q g S := Nat.cast_nonneg _; nlinarith [mul_le_mul hm1 hm1 zero_le_one (by linarith)]
  have h_step_47675 := hr.log_card_fld P₀ hP₀
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by rw [h_step_16601]; exact_mod_cast aux_sym_1538
  have h_step_4631 : Real.log (auxDef_9846 q g S m) ≤ S := by
    have : 0 ≤ Real.log (auxDef_9846 q g S m) := Real.log_nonneg (by linarith)
    nlinarith
  have h_step_48964 : (Fintype.card w.D : ℝ) * Real.log (auxDef_8583 q g S) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_step_13262) (by linarith)) h_step_47675
  have h_step_48765 : 4 * S ^ 20 ≤ S ^ 80 := by
    have : (4 : ℝ) ≤ S ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_4953 60)
    have h_step_41701 : 0 ≤ S ^ 20 := by positivity
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := mul_le_mul_of_nonneg_right this h_step_41701
      _ = S ^ 80 := by ring
  have h_step_52015 : aux_sym_6058 sc.ω S sc.n (auxDef_8583 q g S) := fun P hP => le_trans (hr.aux_sym_7269 P hP) h_step_14347
  have h_step_5997 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ auxDef_9846 q g S m := by
    intro P hP
    have h_step_43576 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have := hr.aux_sym_7269 P hP
    calc 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 = ((P : ℕ) : ℝ) ^ sc.n * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * S ^ 80 := mul_le_mul_of_nonneg_left h_step_48765 h_step_43576
      _ ≤ q := this
      _ ≤ auxDef_8583 q g S := h_step_14347
      _ ≤ auxDef_9846 q g S m := h_step_13262
  have h_step_33210 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have h_step_24583 : ((aux_sym_2818 N n M : ℝ≥0) : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_step_14106 : 0 < aux_sym_2818 N n M := by
    have : (0 : ℝ) < (aux_sym_2818 N n M : ℝ) := by rw [h_step_24583]; exact Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast this
  have h_step_19955 : aux_sym_2818 N n M ≤ 1 := by
    have : (aux_sym_2818 N n M : ℝ) ≤ 1 := by
      rw [h_step_24583]; exact Real.rpow_le_one_of_one_le_of_nonpos h_step_33210 (by norm_num)
    exact_mod_cast this
  have h_step_53915 : (aux_sym_2818 N n M : ℝ)⁻¹ ≤ ((N * n * M : ℕ) : ℝ) := by
    rw [h_step_24583, ← Real.rpow_neg (by linarith), neg_neg]
    calc ((N * n * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h_step_33210 (by norm_num)
      _ = _ := Real.rpow_one _
  have hX : ((N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * (2 ^ g * 2 ^ (g + 1)) ≤ S := by
    have e : ((N * n * M * (aux_sym_74 n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) =
        ((N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g := by push_cast; ring
    have := hr.card
    rw [e] at this
    calc _ = ((N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g * 2 ^ (g + 1) := by ring
      _ ≤ S := this
  have hgg : (26 : ℝ) ≤ 2 ^ g * 2 ^ (g + 1) := by
    have a : (2 : ℝ) ^ 10 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr.aux_sym_8560
    have b : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
    calc (26 : ℝ) ≤ 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ g * 2 ^ (g + 1) := mul_le_mul a b (by norm_num) (by positivity)
  have h_step_54353 : (0 : ℝ) ≤ ((N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_8311 : ((N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 26 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hgg h_step_54353) hX
  have h_step_20085 : ((N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right h_step_54353 (by norm_num)) h_step_8311
  have h_step_1506 : ((N * n * M : ℕ) : ℝ) ≤ ((N * n * M * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  have h_step_208 : ((Fintype.card w.D * (aux_sym_74 n * (aux_sym_74 n + 1) / 2 + (aux_sym_74 n + 1) * n) : ℕ) : ℝ) =
      (auxDef_741 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) := by rw [h_step_16601]; rfl
  have h_step_18923 : (0 : ℝ) ≤ auxDef_741 (Fintype.card (L ≃ₐ[ℚ] L)) n := Nat.cast_nonneg _
  have h_step_33776 : (0 : ℝ) < (aux_sym_2818 N n M : ℝ) := h_step_14106
  have h2g : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h_step_33304 : (0 : ℝ) ≤ 3 * g / S := by positivity
  have h_step_18230 := mul_nonneg h_step_18923 (add_nonneg aux_sym_1213 h_step_46688)
  have h_step_1559 : 0 ≤ auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S := by unfold auxDef_3092; linarith
  have h_step_26331 : auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.2 h2g) (add_nonneg h_step_1559 h_step_33304)]
  have h_step_31351 : 0 ≤ Real.log (2 * h * S ^ 5 / (aux_sym_2818 N n M : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_step_33776]
    have aux_sym_4548 : (1 : ℝ) ≤ S ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul h_step_23650 aux_sym_4548 zero_le_one (by linarith)
    have h_step_2753 : (aux_sym_2818 N n M : ℝ) ≤ 1 := by exact_mod_cast h_step_19955
    linarith
  have hsq : (ν + 3 * ((auxDef_741 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_step_37924 + 1 / S) + 1 / S + 1 / S) + 2) ^ 2 ≤
      (ν + 3 * auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S + 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold auxDef_3092; linarith) 2
  have h_step_30903 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq
    (div_nonneg aux_sym_8602.le h_step_33776.le)) (le_refl (S ^ 5 * Real.log (2 * h * S ^ 5 / (aux_sym_2818 N n M : ℝ))))) h_step_45135
  have h_step_45159 : 0 ≤ intermediateFieldAlgHomDef_23 w₀ ϖ * (h / (aux_sym_2818 N n M : ℝ) * (ν + 3 * auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S + 2) ^ 2 +
      S ^ 5 * Real.log (2 * h * S ^ 5 / (aux_sym_2818 N n M : ℝ))) :=
    mul_nonneg h_step_45135 (add_nonneg (mul_nonneg (div_nonneg aux_sym_8602.le h_step_33776.le) (sq_nonneg _))
      (mul_nonneg (by positivity) h_step_31351))
  have h_step_24868 : 0 ≤ S ^ 31 := by positivity
  have h_step_14537 : 0 ≤ S ^ 40 := by positivity
  have h_step_6537 : 0 ≤ (g : ℝ) * S ^ 46 := by positivity
  have h_step_30802 := h_step_27561
  unfold logDef_116 at h_step_30802
  have hfe : (auxDef_741 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_step_37924 + 1 / S) + 1 / S + 3 / S ≤ 1 := by
    have := h_step_26331; unfold auxDef_3092 at this
    have h3 : (3 : ℝ) / S = 1 / S + 1 / S + 1 / S := by ring
    linarith
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 (by rw [h_step_16601]; exact aux_sym_1538)
  have hQ := AuxNs3052.card_of_log_nnreal_lem_3 (w := w.aux_sym_345) (k := n) (r := aux_sym_74 n) (D := w.D) (q := auxDef_9846 q g S m)
    hr.reg.1 hr.ST hr.aux_sym_6435 hr.fld_2803 hN hM hn rfl f hr.aux_sym_3054 (by rw [h_step_16601]; exact h_step_8311) h_step_4631 h_step_5997 h_step_24583
    sc' h_step_22505 hn' hT' aux_sym_7719 hτ' aux_sym_6679 aux_sym_1213 h_step_38604 h_step_36950 h_step_39842 (by rw [h_step_208]; linarith)
    (by rw [h_step_208]; unfold auxDef_3092 at h_step_26331; linarith) h_step_48060 aux_sym_8036
  have hF := AuxNs3052.aux_sym_288 w₀ hr.gen hr.conj hr.node w hr.host hr.reg (k := n) (r := aux_sym_74 n) f h η h_step_14106 h_step_19955
    (fun P hP => by rw [← h_step_43568, ← aux_sym_10160]; exact hr.fld_1329 P hP)
    (by have := h_step_20085; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast at this ⊢; linarith)
    hr.aux_sym_3054 hr.hS hr.hG (q₁ := auxDef_8583 q g S) (m := ⌈m⌉₊)
    (by rw [← aux_sym_10160]; exact hr.fld_1270.1.trans (Nat.le_ceil m)) (hr.fld_1270.2.trans (Nat.le_ceil m)) h_step_52015
    (by have := h_step_47675; rw [h_step_31602] at this; exact_mod_cast this)
    (by rw [h_step_208]; linarith [mul_nonneg h_step_18923 (mul_nonneg h_step_33776.le h_step_36950), pow_nonneg hS0.le 30]) (by rw [h_step_208]; linarith) hν
    (by rw [h_step_208]; exact hfe) (by rw [h_step_208, ← h_step_43568]; exact le_trans (add_le_add (add_le_add le_rfl h_step_30903) le_rfl) (le_trans (le_add_of_nonneg_right h_step_6537) h_step_30802)) h_step_37846 hQ τ
  rw [h_step_208, ← h_step_43568, show (auxDef_741 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_step_37924 + 1 / S) + 1 / S + 3 / S =
      auxDef_3092 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_37924 S by unfold auxDef_3092; ring] at hF
  have hcard0 : (0 : ℝ) < (cardDef_143 N n M g : ℝ) + cardDef_31 N n M g := by
    have h0 : 0 < cardDef_143 N n M g + cardDef_31 N n M g := by
      have := Fintype.card_pos_iff.2 ⟨(auxDef_9820 N n M g) ((⟨⟨0, hN⟩, ⟨0, hn⟩, ⟨0, hM⟩⟩, 0), ⟨0, by positivity⟩)⟩
      simpa [Fintype.card_sum] using this
    exact_mod_cast h0
  unfold AuxNs1108
  intro X hX
  have hfin : ((Fintype.card (Fin (cardDef_143 N n M g) ⊕ Fin (cardDef_31 N n M g)) : ℕ) : ℝ) =
      cardDef_143 N n M g + cardDef_31 N n M g := by simp [Fintype.card_sum]
  rw [hfin, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hcard0)]
  refine aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono (h := AuxNs3052.aux_sym_249 (k := n) (r := aux_sym_74 n) hr.reg hr.fld_2789 hr.ST hr.aux_sym_6435 hr.fld_2803 hN hM hn rfl hr.aux_sym_3946 hr.card f hr.aux_sym_3054
    h_step_14106 h_step_19955 (h_step_53915.trans (h_step_1506.trans h_step_20085)) hr.aux_sym_7269
    (by have := h_step_48964; rw [h_step_10834] at this; exact_mod_cast this) h_step_1559 he (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (by unfold logDef_116; linarith) (by positivity)) h_step_7473) τ hF (auxDef_9820 N n M g) J
    (Real.sqrt_nonneg _) (fun P hP => ?_) X hX) (hR := le_rfl) (hB := ?_) (he := le_rfl)
  · rw [Real.sq_sqrt (by positivity), ← Equiv.sum_comp ((auxDef_9820 N n M g).prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact AuxNs3052.card_sum_le_of_prime_lem (k := n) (r := aux_sym_74 n) f h_step_8269 hβ₀ aux_sym_8602 h_step_25833 rfl hn (by positivity)
      (by exact_mod_cast hr.fld_2904) (P : ℕ) sc.n h_step_17459 τ
      (fun y τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (aux_sym_10207.algHomDef_45 L (auxDef_8807 f g) (auxDef_10756 f g η x) τ ((auxDef_9820 N n M g) y) τ')) h η)
      (fun y hy => by simp only [aux_lem_20078 y hy, aux_sym_10207.algHomDef_45, ↓reduceIte]; unfold auxDef_8807 aux_sym_9270; simp)
      (fun y τ' hy aux_sym_8036 => by simp [aux_lem_20078 y hy, aux_sym_10207.algHomDef_45, aux_sym_8036])
      (fun y τ' hy => by rw [aux_lem_10397 (η := η) f aux_sym_8602, hnx]; simp [aux_lem_11160 y hy, aux_sym_10207.algHomDef_45, auxDef_10756])
  · unfold aux_sym_1499
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold logDef_116; linarith) (by positivity))
      h_step_33776.le

end aux_sym_10207.AuxNs214
