module
public import Proofs.Measure.MeasureGaloisNumberField332

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

namespace MeasureGaloisNs11

def auxDef_13042 (h : AuxStruct6 L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem aux_eq_lem_8219 (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    aux_sym_4249.aux_sym_47 h.W.M.W (toF (𝔽 := L) (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ q : (𝓞 L)[X]) (r - q) r)) x = auxDef_13042 h q x := by
  funext j
  rw [aux_sym_4249.aux_sym_9294]
  simp only [toF, Matrix.map_apply, aux_sym_10033.polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
  unfold auxDef_13042
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem aux_eq_lem_9750 {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    aux_sym_4249.aux_sym_47 h.W.M.W (toF (𝔽 := L) (aux_sym_10033.aux_sym_271 (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [aux_sym_4249.aux_sym_9294]
  simp only [toF, Matrix.map_apply, aux_sym_10033.aux_sym_271]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem aux_iff_lem_1488 {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (auxDef_1284 h q G).1 ↔ auxDef_13042 h q x ∈ G.1 := by
  unfold auxDef_1284
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_8219]

theorem aux_iff_lem_1943 {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (aux_decl_958 h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold aux_decl_958
  rw [AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [aux_iff_lem_1488] at hx
    refine ⟨auxDef_13042 h i x, hx, fun j hj => ?_, ?_⟩
    · simp [auxDef_13042, not_le.mpr hj]
    · rw [aux_eq_lem_9750 (by omega)]
      simp [auxDef_13042]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [aux_iff_lem_1488]
      convert hg using 1
      funext j
      unfold auxDef_13042
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [aux_eq_lem_9750 (by omega)]
      funext u
      simpa using hc

theorem aux_eq_lem_9130 {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    aux_sym_4249.aux_sym_47 h.W.M.W (aux_sym_2775 L σ) x = x ∘ σ.symm := by
  funext k'
  rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single (σ.symm k')]
  · simp [aux_sym_2775]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [aux_sym_2775, this]
  · simp

theorem aux_iff_lem_1709 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (aux_sym_2775 L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [aux_eq_lem_9130]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [aux_eq_lem_9130]
    funext k'
    simp

theorem aux_eq_lem_13923 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    aux_sym_4249.aux_sym_47 h.W.M.W ((aux_sym_8832 κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [aux_sym_4249.aux_sym_9294]
  rcases j with i | k'
  · simp [aux_sym_8832]
  · simp [aux_sym_8832]

theorem aux_eq_lem_11123 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    aux_sym_4249.aux_sym_47 h.W.M.W ((aux_sym_2340 κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [aux_sym_4249.aux_sym_9294, Fintype.sum_sum_type]
  simp [aux_sym_2340]

theorem aux_iff_lem_1693 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.aux_sym_254 ((aux_sym_8832 κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_13923]

theorem aux_iff_lem_293 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((aux_sym_2340 κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [aux_eq_lem_11123, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [aux_eq_lem_11123]; rfl⟩

def auxDef_228 (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem aux_eq_lem_15315 {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    auxDef_228 a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [auxDef_228]

theorem aux_eq_lem_858 {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    auxDef_228 a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [auxDef_228]

theorem aux_eq_lem_4313 {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (auxDef_228 a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, aux_eq_lem_15315]

theorem aux_lem_30979 {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (aux_sym_2775 L (auxDef_228 a r ha).symm)).aux_sym_254 ((aux_sym_8832 (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      auxDef_1284 h a G := by
  refine AuxStruct26.Sub.ext fun x => ?_
  rw [aux_iff_lem_1693, aux_iff_lem_1709, aux_iff_lem_1488]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (auxDef_228 a r ha).symm) = auxDef_13042 h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (auxDef_228 a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [aux_eq_lem_15315, auxDef_13042]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [aux_eq_lem_858, auxDef_13042]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem aux_eq_lem_15350 {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    aux_decl_958 h i ((G.map (aux_sym_2775 L (auxDef_228 a r ha).symm)).map ((aux_sym_2340 (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = aux_decl_958 h i G := by
  refine AuxStruct26.Sub.ext fun c => ?_
  rw [aux_iff_lem_1943 hi, aux_iff_lem_1943 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [aux_iff_lem_293] at hg
    obtain ⟨z, hz⟩ := hg
    rw [aux_iff_lem_1709] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, aux_eq_lem_4313 ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, aux_eq_lem_4313 ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ auxDef_228 a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [aux_iff_lem_293]
      refine ⟨g ∘ auxDef_228 a r ha ∘ Sum.inr, ?_⟩
      rw [aux_iff_lem_1709]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (auxDef_228 a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, aux_eq_lem_15315]
      exact h0 _ hj
    · simp only [Function.comp_apply, aux_eq_lem_15315]
      exact hc

theorem aux_eq_lem_5188 {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    aux_decl_958 h j (auxDef_1284 h a G) = aux_decl_958 h (a + j) G := by
  refine AuxStruct26.Sub.ext fun c => ?_
  rw [aux_iff_lem_1943 hj, aux_iff_lem_1943 (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [aux_iff_lem_1488] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold auxDef_13042
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold auxDef_13042
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [aux_iff_lem_1488]
      convert hg using 1
      funext t
      unfold auxDef_13042
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem aux_eq_lem_15741 (G : h.W.M.Sub (Fin 1)) : aux_decl_958 h 0 G = G.map (aux_sym_2775 L finOneEquiv) := by
  refine AuxStruct26.Sub.ext fun c => ?_
  rw [aux_iff_lem_1943 (by norm_num), aux_iff_lem_1709]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem log_card_le_lem_73 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.AuxNs457 S) :
    h.auxDef_6549 S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.auxDef_6549 (S.aux_sym_254 ((aux_sym_8832 κ κ').map (Int.castRingHom L))) +
        h.auxDef_6549 (S.map ((aux_sym_2340 κ κ').map (Int.castRingHom L))) := by
  have hc := h.log_card_le_lem_98 S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.auxDef_6549 S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.auxDef_6549 S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem log_finset_le_lem_45 {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.AuxNs457 G) :
    h.auxDef_6549 G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.auxDef_6549 (aux_decl_958 h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.aux_le_lem_6387 G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [aux_eq_lem_15741, h.aux_eq_lem_12706 _ _            hG]
  · set a := (r + 1) / 2 with ha
    have aux_sym_9696 : a ≤ r := by omega
    have aux_sym_4153 : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.AuxNs457 (G.map (aux_sym_2775 L (auxDef_228 a r aux_sym_9696).symm)) := AuxStruct26.AuxNs457.map _ hG
    have aux_sym_8921 : h.auxDef_6549 (G.map (aux_sym_2775 L (auxDef_228 a r aux_sym_9696).symm)) = h.auxDef_6549 G := h.aux_eq_lem_12706 _ _ hG
    have h_step_26491 := log_card_le_lem_73 _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' aux_sym_9696]
    rw [aux_lem_30979, aux_sym_8921, hcard] at h_step_26491
    have h1 := ih a aux_sym_4153 (G := (G.map (aux_sym_2775 L (auxDef_228 a r aux_sym_9696).symm)).map
      ((aux_sym_2340 (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (AuxStruct26.AuxNs457.map _ hG')
    have h2 := ih (r - a) hb1 (G := auxDef_1284 h a G) (AuxStruct26.AuxNs457.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.auxDef_6549 (aux_decl_958 h i ((G.map (aux_sym_2775 L (auxDef_228 a r aux_sym_9696).symm)).map
        ((aux_sym_2340 (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.auxDef_6549 (aux_decl_958 h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [aux_eq_lem_15350 aux_sym_9696 (Finset.mem_range.1 hi)]
    have aux_sym_4074 : ∑ j ∈ Finset.range (r - a), h.auxDef_6549 (aux_decl_958 h j (auxDef_1284 h a G)) =
        ∑ j ∈ Finset.range (r - a), h.auxDef_6549 (aux_decl_958 h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [aux_eq_lem_5188 aux_sym_9696 (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.auxDef_6549 (aux_decl_958 h i G)) a (r - a)
    rw [Nat.add_sub_cancel' aux_sym_9696] at hsplit
    rw [hs1] at h1
    rw [aux_sym_4074] at h2
    rw [hsplit]
    have h_step_754 : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have h_step_24760 : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_step_41016 : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub aux_sym_9696]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast h_step_24760
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have aux_sym_4200 : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [h_step_754]
      push_cast
      rw [h_step_41016]
      ring
    linarith

end MeasureGaloisNs11

open MeasureGaloisNs11 in
theorem log_finset_le_lem_49 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.AuxNs457 G →
    h.auxDef_6549 G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.auxDef_6549 (aux_decl_958 h i G) + h.auxDef_6549 (auxDef_1284 h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  have hG' : h.W.AuxNs457 (G.map (aux_sym_2775 L (auxDef_228 q r hq).symm)) := AuxStruct26.AuxNs457.map _ hG
  have aux_sym_8921 : h.auxDef_6549 (G.map (aux_sym_2775 L (auxDef_228 q r hq).symm)) = h.auxDef_6549 G := h.aux_eq_lem_12706 _ _ hG
  have h_step_26491 := log_card_le_lem_73 _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [aux_lem_30979, aux_sym_8921, hcard] at h_step_26491
  have h1 := log_finset_le_lem_45 (AuxStruct26.AuxNs457.map ((aux_sym_2340 (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.auxDef_6549 (aux_decl_958 h i ((G.map (aux_sym_2775 L (auxDef_228 q r hq).symm)).map
      ((aux_sym_2340 (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.auxDef_6549 (aux_decl_958 h i G) :=
    Finset.sum_congr rfl fun i hi => by rw [aux_eq_lem_15350 hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_754 : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have h_step_51736 : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr h_step_754 h_step_51736 (Nat.cast_nonneg _)) hL.le
  have aux_sym_4200 : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end AuxNs4158
end aux_sym_9833.Field
