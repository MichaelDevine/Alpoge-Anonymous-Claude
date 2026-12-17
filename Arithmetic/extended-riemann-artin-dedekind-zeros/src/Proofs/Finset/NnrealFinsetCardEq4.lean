module
public import Proofs.Finset.NnrealFinsetCard17
public import Proofs.General.Nnreal36
public import Proofs.Finset.ExpNnrealFinsetIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs200.AuxNs386

open Classical

theorem aux_eq_lem_8054 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (l : ℕ) : aux_sym_8100 h η β r l = aux_sym_8100 1 η β r l :=
  aux_eq_lem_4959 hh η β r l

theorem aux_le_lem_4099 (η β : ℝ) (r h₀ : ℕ) (x : Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀)) (k : ℤ) :
    nnrealFinsetCardDef_2 η β r h₀ x k ≤ r := by
  unfold nnrealFinsetCardDef_2
  exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le

theorem aux_le_lem_5636 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : auxDef_13603 Φ β r h₀) (k : ℤ) :
    auxDef_9186 η β r h₀ α k ≤ r :=
  aux_le_lem_4099 η β r h₀ α.2.1 k

theorem aux_lem_23518 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (φ : Φ)
    (i : Fin (r + 1))
    (x : auxDef_12306 β r h₀) :
    nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      auxDef_4878 r (auxDef_9186 η β r h₀) (auxDef_7467 φ i x) :=
  aux_lem_11502 hh (by linarith) φ i x

theorem aux_lem_31004 {η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) :
    AuxNs6111 η (auxDef_9186 η β r h₀ (Φ := Φ)) := by
  intro ℓ k aux_sym_8036
  obtain ⟨h1, h2⟩ := exp_le_lem_240 hβ' (aux_lem_19871 aux_sym_8036)
  exact ⟨le_of_exp_lem_6 hη (by norm_num at h1; linarith), by norm_num at h2 ⊢; linarith⟩

theorem aux_lem_13090 {η : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 10 ^ 4) (hr : 1 ≤ r) :
    expDef_78 (1 / 500) r η (auxDef_9186 η (1 / 20) r h₀ (Φ := Φ)) := by
  refine ⟨fun ℓ k aux_sym_6640 aux_sym_969 => ?_, fun ℓ k aux_sym_8036 => exp_le_lem_240 (by norm_num) (aux_lem_19871 aux_sym_8036)⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : ((ℓ.2.1.1 : ℕ) : ℝ) ≤ 3 * r := by
    have := ℓ.2.2.1
    have hR : ((aux_sym_637 (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [aux_eq_lem_8249]; push_cast; ring
    linarith
  have hlv : ((ℓ.2.1.2 : ℕ) : ℝ) + 1 ≤ 2 ^ h₀ / 1400 := by
    have := ℓ.2.2.2
    linarith
  have hsub : Finset.range ⌈(r : ℝ) / 500⌉₊ ⊆ (Finset.range r).filter fun ν =>
      ((ℓ.2.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η (1 / 20) r (ℓ.2.1.1 : ℕ) ν k := by
    intro ν hν
    have h_step_52667 : (ν : ℝ) < r / 500 := Nat.lt_ceil.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : (ν : ℝ) < r := by linarith
               exact_mod_cast this, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hP := le_of_exp_lem_8 hη hr hl h_step_52667 aux_sym_6640 aux_sym_969
    have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
    nlinarith
  show (1 / 500) * (r : ℝ) ≤ (nnrealFinsetCardDef_2 η (1 / 20) r h₀ ℓ.2.1 k : ℝ)
  unfold nnrealFinsetCardDef_2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  have := Nat.le_ceil ((r : ℝ) / 500)
  linarith

theorem aux_lem_3597 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : aux_sym_4585 Φ β r) :
    (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η x).AuxNs149 r k₀ (logDef_79 η) := by
  have hl : (x.2 : ℕ) ≤ aux_sym_637 β r := Nat.lt_succ_iff.mp x.2.isLt
  have h_step_54048 : β ≤ 4 := by linarith
  unfold aux_sym_2427.AuxNs149 auxDef_13411
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · exact aux_lem_12385 hh η β r hl k (by omega)
  · exact aux_le_lem_10090 hh η h_step_54048 r hl _ k
  · exact aux_eq_zero_lem_1000 hh η h_step_54048 r _ (by omega) k
  · obtain ⟨h1, h2⟩ := exp_le_lem_240 hβ' ((aux_iff_lem_406 hh η β k).1 (aux_lem_24925 aux_sym_8036))
    exact ⟨hk₀.trans (le_of_exp_lem_6 hη (by norm_num at h1; linarith)),
      lt_of_exp_lem_2 hη (by norm_num at h2 ⊢; linarith)⟩

theorem aux_lem_17260 {η : ℝ} {r h₀ : ℕ} {Φ : Type} {k₀ : ℤ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 10 ^ 4)
    (hk₀ : k₀ ≤ 0) (α : auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1)) :
    (auxDef_4878 r (auxDef_9186 η (1 / 20) r h₀) α).AuxNs149 r k₀ (logDef_79 η) := by
  obtain ⟨ℓ, s⟩ := α
  have hf := fun k => aux_le_lem_5636 η (1 / 20) r h₀ ℓ k
  have hs := s.isLt
  unfold aux_sym_2427.AuxNs149 auxDef_4878 aux_sym_2427.aux_decl_583 auxDef_13315
  dsimp only
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · split_ifs <;> simp
  · have := hf k
    split_ifs with h'
    · exfalso; omega
    · rfl
  · split_ifs at aux_sym_8036 with hj
    · have hne' : auxDef_9186 η (1 / 20) r h₀ ℓ k ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := aux_lem_31004 hη (by norm_num) (by    norm_num) ℓ k hne'
      exact ⟨hk₀.trans h1, lt_of_exp_lem_2 hη (by norm_num       at h2 ⊢; linarith)⟩
    · exact absurd rfl aux_sym_8036

theorem card_le_lem_116 (Φ : Type) [Fintype Φ] (β : ℝ) (r h₀ : ℕ) :
    Fintype.card (auxDef_13603 Φ β r h₀) ≤ Fintype.card Φ * ((aux_sym_637 β r + 1) * 2 ^ h₀) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  have := Fintype.card_le_of_injective (fun x : auxDef_12306 β r h₀ => x.1) (fun a b h => Subtype.ext h)
  simpa [Fintype.card_prod, Fintype.card_fin] using this


theorem card_le_lem_207 {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    ((aux_sym_637 (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ ≤ 640000 * Fintype.card (auxDef_12306 (1 / 20) r h₀) := by
  have hR := aux_eq_lem_8249 r
  have h_step_14299 : ((2 ^ h₀ / 1400 : ℕ) : ℝ) * 1400 ≤ (2 : ℝ) ^ h₀ := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ h₀) 1400
  let f : Fin (3 * r + 1) × Fin (2 ^ h₀ / 1400) → auxDef_12306 (1 / 20) r h₀ := fun y =>
    ⟨(⟨y.1, by have := y.1.isLt; rw [hR]; omega⟩,
      ⟨y.2, lt_of_lt_of_le y.2.isLt (Nat.div_le_self _ _)⟩), by
      constructor
      · show ((y.1 : ℕ) : ℝ) ≤ 1 / 20 * ((aux_sym_637 (1 / 20) r : ℕ) : ℝ) / 20
        rw [hR]; push_cast
        have : ((y.1 : ℕ) : ℝ) ≤ 3 * r := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
        linarith
      · show ((y.2 : ℕ) : ℝ) + 1 ≤ 1 / 20 * 2 ^ h₀ / 70
        have : ((y.2 : ℕ) : ℝ) + 1 ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast y.2.isLt
        linarith⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun z : auxDef_12306 (1 / 20) r h₀ => (z.1.1 : ℕ)) hab
    have h2 := congrArg (fun z : auxDef_12306 (1 / 20) r h₀ => (z.1.2 : ℕ)) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((3 * r + 1 : ℕ) : ℝ) * ((2 ^ h₀ / 1400 : ℕ) : ℝ) ≤ Fintype.card (auxDef_12306 (1 / 20) r h₀) := by
    exact_mod_cast hc
  have aux_sym_3024 : 2 ^ h₀ ≤ 1400 * (2 ^ h₀ / 1400) + 1399 := by
    have := Nat.div_add_mod (2 ^ h₀) 1400
    have := Nat.mod_lt (2 ^ h₀) (show 0 < 1400 by norm_num)
    omega
  have h_step_31052 : (2 : ℝ) ^ h₀ ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 := by exact_mod_cast aux_sym_3024
  rw [hR]
  push_cast at hc' ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 - 2 ^ h₀)]

theorem aux_nonempty_lem_7 {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) : Nonempty (auxDef_12306 (1 / 20) r h₀) := by
  have h := card_le_lem_207 (r := r) hh
  have h0 : (0 : ℝ) < ((aux_sym_637 (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ := by positivity
  have : (0 : ℝ) < Fintype.card (auxDef_12306 (1 / 20) r h₀) := by linarith
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

end aux_sym_10207.AuxNs200.AuxNs5531
