module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq7
public import Proofs.Measure.MeasureMatrixEventuallyMem2

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

open Polynomial in
def auxDef_1284 {A : aux_sym_279} (q : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub (Fin (r - q)) :=
  AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ q : ℤ[X]) (r - q) r)) G

def aux_decl_958 {A : aux_sym_279} (i : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub Unit :=
  aux_sym_279.aux_sym_4418 (aux_sym_10033.aux_sym_271 ℤ (r - i) 0) (auxDef_1284 i G)

variable {A : aux_sym_279}

def auxDef_13042 (q : ℕ) {r : ℕ} (x : Fin (r - q) → A.M.W) : Fin r → A.M.W :=
  fun j => if h : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

theorem aux_eq_lem_8219 (q r : ℕ) (x : Fin (r - q) → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_10033.polyMatrixCoeffDef_3 (Polynomial.X ^ q : Polynomial ℤ) (r - q) r)) x = auxDef_13042 q x := by
  funext j
  rw [aux_sym_4249.aux_sym_9294]
  simp only [aux_sym_9362, Matrix.map_apply, aux_sym_10033.polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
  unfold auxDef_13042
  split_ifs with h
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

theorem aux_eq_lem_9750 {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    aux_sym_4249.aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_10033.aux_sym_271 ℤ e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [aux_sym_4249.aux_sym_9294]
  simp only [aux_sym_9362, Matrix.map_apply, aux_sym_10033.aux_sym_271]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem aux_iff_lem_1488 {q r : ℕ} {G : A.M.Sub (Fin r)} {x : Fin (r - q) → A.M.W} :
    x ∈ (auxDef_1284 q G).1 ↔ auxDef_13042 q x ∈ G.1 := by
  unfold auxDef_1284
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_8219]

theorem aux_iff_lem_1943 {i r : ℕ} (hi : i < r) {G : A.M.Sub (Fin r)} {c : Unit → A.M.W} :
    c ∈ (aux_decl_958 i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold aux_decl_958 aux_sym_279.aux_sym_4418
  rw [AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [aux_iff_lem_1488] at hx
    refine ⟨auxDef_13042 i x, hx, fun j hj => ?_, ?_⟩
    · simp [auxDef_13042, not_le.mpr hj]
    · rw [aux_eq_lem_9750 (by omega)]
      simp [auxDef_13042]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [aux_iff_lem_1488]
      convert hg using 1
      funext j
      unfold auxDef_13042
      split_ifs with h
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [aux_eq_lem_9750 (by omega)]
      funext u
      simpa using hc

def auxDef_228 (a r : ℕ) (h : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem aux_eq_lem_15315 {a r : ℕ} (h : a ≤ r) (i : Fin a) :
    auxDef_228 a r h (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [auxDef_228]

theorem aux_eq_lem_858 {a r : ℕ} (h : a ≤ r) (k : Fin (r - a)) :
    auxDef_228 a r h (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [auxDef_228]

theorem aux_eq_lem_4313 {a r : ℕ} (h : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (auxDef_228 a r h).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, aux_eq_lem_15315]

theorem aux_lem_30979 {a r : ℕ} (h : a ≤ r) (G : A.M.Sub (Fin r)) :
    aux_sym_279.flat (aux_sym_279.aux_decl_290 (auxDef_228 a r h).symm G) = auxDef_1284 a G := by
  refine aux_sym_279.aux_sym_10005.aux_eq_lem_3783 fun x => ?_
  rw [aux_sym_279.aux_sym_10005.aux_iff_lem_1693, aux_sym_279.aux_sym_10005.aux_iff_lem_1709, aux_iff_lem_1488]
  suffices e : (Sum.elim (0 : Fin a → A.M.W) x ∘ (auxDef_228 a r h).symm) = auxDef_13042 a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (auxDef_228 a r h).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [aux_eq_lem_15315, auxDef_13042]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [aux_eq_lem_858, auxDef_13042]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem aux_eq_lem_15350 {a r i : ℕ} (h : a ≤ r) (hi : i < a) (G : A.M.Sub (Fin r)) :
    aux_decl_958 i (aux_sym_279.aux_sym_8652 (aux_sym_279.aux_decl_290 (auxDef_228 a r h).symm G)) = aux_decl_958 i G := by
  refine aux_sym_279.aux_sym_10005.aux_eq_lem_3783 fun c => ?_
  rw [aux_iff_lem_1943 hi, aux_iff_lem_1943 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [aux_sym_279.aux_sym_10005.aux_iff_lem_293] at hg
    obtain ⟨z, hz⟩ := hg
    rw [aux_sym_279.aux_sym_10005.aux_iff_lem_1709] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, aux_eq_lem_4313 h j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, aux_eq_lem_4313 h ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ auxDef_228 a r h ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [aux_sym_279.aux_sym_10005.aux_iff_lem_293]
      refine ⟨g ∘ auxDef_228 a r h ∘ Sum.inr, ?_⟩
      rw [aux_sym_279.aux_sym_10005.aux_iff_lem_1709]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (auxDef_228 a r h).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, aux_eq_lem_15315]
      exact h0 _ hj
    · simp only [Function.comp_apply, aux_eq_lem_15315]
      exact hc

theorem aux_eq_lem_5188 {a r j : ℕ} (h : a ≤ r) (hj : j < r - a) (G : A.M.Sub (Fin r)) :
    aux_decl_958 j (auxDef_1284 a G) = aux_decl_958 (a + j) G := by
  refine aux_sym_279.aux_sym_10005.aux_eq_lem_3783 fun c => ?_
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

theorem aux_eq_lem_15741 (G : A.M.Sub (Fin 1)) : aux_decl_958 0 G = aux_sym_279.aux_decl_290 finOneEquiv G := by
  refine aux_sym_279.aux_sym_10005.aux_eq_lem_3783 fun c => ?_
  rw [aux_iff_lem_1943 (by norm_num), aux_sym_279.aux_sym_10005.aux_iff_lem_1709]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem le_of_matrix_lem_149 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.aux_sym_358 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem log_finset_le_lem_31 {A : aux_sym_279} (d : AuxNs273 A) {r : ℕ} {G : A.M.Sub (Fin r)} (hG : A.AuxNs457 G) :
    d.deg G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, d.deg (aux_decl_958 i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using d.nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [aux_eq_lem_15741, d.reindex _ _ hG]
  · set a := (r + 1) / 2 with ha
    have aux_sym_9696 : a ≤ r := by omega
    have aux_sym_4153 : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : A.AuxNs457 (aux_sym_279.aux_decl_290 (auxDef_228 a r aux_sym_9696).symm G) := aux_sym_279.of_matrix_lem_316 _ hG
    have aux_sym_8921 : d.deg (aux_sym_279.aux_decl_290 (auxDef_228 a r aux_sym_9696).symm G) = d.deg G := d.reindex _ _ hG
    have h_step_26491 := d.cut _ hG'
    have h_step_13495 := le_of_matrix_lem_149 (A := A) (aux_sym_2340 (Fin a) (Fin (r - a))) (aux_sym_279.aux_decl_290 (auxDef_228 a r aux_sym_9696).symm G)
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' aux_sym_9696]
    rw [aux_lem_30979, aux_sym_8921, hcard] at h_step_26491
    have h1 := ih a aux_sym_4153 (G := aux_sym_279.aux_sym_8652 (aux_sym_279.aux_decl_290 (auxDef_228 a r aux_sym_9696).symm G))
      (aux_sym_279.of_matrix_lem_316 (aux_sym_9362 ℚ (aux_sym_2340 (Fin a) (Fin (r - a)))) hG')
    have h2 := ih (r - a) hb1 (G := auxDef_1284 a G) (aux_sym_279.of_matrix_lem_107 _ hG)
    have hs1 : ∑ i ∈ Finset.range a, d.deg (aux_decl_958 i (aux_sym_279.aux_sym_8652 (aux_sym_279.aux_decl_290 (auxDef_228 a r aux_sym_9696).symm G))) =
        ∑ i ∈ Finset.range a, d.deg (aux_decl_958 i G) :=
      Finset.sum_congr rfl fun i hi => by rw [aux_eq_lem_15350 aux_sym_9696 (Finset.mem_range.1 hi)]
    have aux_sym_4074 : ∑ j ∈ Finset.range (r - a), d.deg (aux_decl_958 j (auxDef_1284 a G)) =
        ∑ j ∈ Finset.range (r - a), d.deg (aux_decl_958 (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [aux_eq_lem_5188 aux_sym_9696 (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => d.deg (aux_decl_958 i G)) a (r - a)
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

theorem log_finset_le_lem_15 {A : aux_sym_279} (d : AuxNs273 A) {r q : ℕ} (hq : q ≤ r) {G : A.M.Sub (Fin r)}
    (hG : A.AuxNs457 G) :
    d.deg G - r * (1 + Nat.clog 2 r) * Real.log 2 ≤
      ∑ i ∈ Finset.range q, d.deg (aux_decl_958 i G) + d.deg (auxDef_1284 q G) := by
  have hG' : A.AuxNs457 (aux_sym_279.aux_decl_290 (auxDef_228 q r hq).symm G) := aux_sym_279.of_matrix_lem_316 _ hG
  have aux_sym_8921 : d.deg (aux_sym_279.aux_decl_290 (auxDef_228 q r hq).symm G) = d.deg G := d.reindex _ _ hG
  have h_step_26491 := d.cut _ hG'
  have h_step_13495 := le_of_matrix_lem_149 (A := A) (aux_sym_2340 (Fin q) (Fin (r - q))) (aux_sym_279.aux_decl_290 (auxDef_228 q r hq).symm G)
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [aux_lem_30979, aux_sym_8921, hcard] at h_step_26491
  have h1 := log_finset_le_lem_31 d (aux_sym_279.of_matrix_lem_316 (aux_sym_9362 ℚ (aux_sym_2340 (Fin q) (Fin (r - q)))) hG')
  have hs1 : ∑ i ∈ Finset.range q, d.deg (aux_decl_958 i (aux_sym_279.aux_sym_8652 (aux_sym_279.aux_decl_290 (auxDef_228 q r hq).symm G))) =
      ∑ i ∈ Finset.range q, d.deg (aux_decl_958 i G) :=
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

end aux_sym_9833
