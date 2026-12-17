module

public import Proofs.General.AuxLeLemmas52

@[expose] public section

open Set

namespace aux_sym_4249

namespace AuxNs4312
variable {P : Type} {F : AuxStruct18 P} {G : AuxNs4435 P} {L : ℝ} {A B C D : P}

def auxDef_3616 (G : AuxNs4435 P) (A B C D : P) (x y : ℝ) : P := G.aux_sym_3431 (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) y

theorem aux_le_lem_5979 (aux_sym_10091 : G.d B C ≤ L) (aux_sym_572 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) ≤ L := by
  have h := G.aux_le_lem_5548 A B D C hx
  rw [G.aux_sym_336 A D] at h
  nlinarith [hx.1, hx.2]

theorem aux_le_lem_7383 (aux_sym_1303 : G.d A B ≤ L) (aux_sym_10091 : G.d B C ≤ L) (cd : G.d C D ≤ L) (aux_sym_572 : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (auxDef_3616 G A B C D x y) (auxDef_3616 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.aux_le_lem_7654 _ (auxDef_3616 G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.aux_le_lem_5548 (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) (G.aux_sym_3431 A B x') (G.aux_sym_3431 D C x') hy
    rw [G.aux_eq_lem_8821 A B hx hx', G.aux_eq_lem_8821 D C hx hx', G.aux_sym_336 D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_1303 (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold auxDef_3616
    linarith
  · rw [auxDef_3616, auxDef_3616, G.aux_eq_lem_8821 _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (aux_le_lem_5979 aux_sym_10091 aux_sym_572 hx') (abs_nonneg _)

theorem aux_le_lem_6054 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (aux_sym_6589 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.aux_sym_3431 u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have aux_sym_7077 := G.aux_decl_458 hr (G.d_interpolate_eq u v r hr).1 (G.d_interpolate_eq u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left aux_sym_6589 hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure aux_sym_7087 (F : AuxStruct18 P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace AuxNs22

theorem aux_eq_lem_15293 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) = L := by
  have aux_sym_7769 : G.d D C = L := G.aux_sym_336 C D ▸ h.cd
  refine le_antisymm (aux_le_lem_5979 h.aux_sym_10091.le h.aux_sym_572.le hx) (h.aux_le_lem_187 hx.2 ?_ ?_ ?_ ?_)
  exacts [h.aux_sym_1303 ▸ (G.d_interpolate_eq A B x hx).1, h.aux_sym_1303 ▸ (G.d_interpolate_eq A B x hx).2, aux_sym_7769 ▸ (G.d_interpolate_eq D C x hx).1,
    aux_sym_7769 ▸ (G.d_interpolate_eq D C x hx).2]

theorem aux_le_lem_9702 (h : AuxNs22 G.toAuxStruct18 L A B C D) {p : P} {ξ η x y : ℝ} (hp : aux_sym_7087 G.toAuxStruct18 L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (auxDef_3616 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := aux_le_lem_6054 h.aux_sym_189 h.aux_sym_1303.ge hx hp.a hp.b
  have h₂ := aux_le_lem_6054 h.aux_sym_189 (G.aux_sym_336 C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact aux_le_lem_6054 h.aux_sym_189 (h.aux_eq_lem_15293 hx).ge hy h₁ h₂

theorem aux_lem_27107 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D A 0 0 :=
  ⟨by simp [F.aux_sym_5506], by simp [F.aux_sym_336 B A, h.aux_sym_1303], by rw [F.aux_sym_336, h.ac]; linarith, by simp [h.aux_sym_572]⟩

theorem aux_lem_19445 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D B 1 0 :=
  ⟨by simp [h.aux_sym_1303], by simp [F.aux_sym_5506], by simp [F.aux_sym_336 C B, h.aux_sym_10091], by rw [F.aux_sym_336, h.aux_sym_2926]; linarith⟩

theorem aux_lem_17583 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.aux_sym_10091], by simp [F.aux_sym_5506], by simp [F.aux_sym_336 D C, h.cd]⟩

theorem aux_lem_23107 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D D 0 1 :=
  ⟨by simp [F.aux_sym_336 A D, h.aux_sym_572], by rw [h.aux_sym_2926]; linarith, by simp [h.cd], by simp [F.aux_sym_5506]⟩

theorem aux_lem_23806 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    aux_sym_7087 G.toAuxStruct18 L A B C D (auxDef_3616 G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.aux_sym_336]
  · exact (h.aux_le_lem_9702 h.aux_lem_27107 hx hy).trans_eq (by ring)
  · exact (h.aux_le_lem_9702 h.aux_lem_19445 hx hy).trans_eq (by ring)
  · exact (h.aux_le_lem_9702 h.aux_lem_17583 hx hy).trans_eq (by ring)
  · exact (h.aux_le_lem_9702 h.aux_lem_23107 hx hy).trans_eq (by ring)

theorem aux_le_lem_3323 (h : AuxNs22 G.toAuxStruct18 L A B C D) :
    L ≤ G.d (auxDef_3616 G A B C D 0 (1 / 2)) (auxDef_3616 G A B C D 1 (1 / 2)) := by
  have hL := h.aux_sym_189
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.aux_lem_23806 (left_mem_Icc.2 zero_le_one) hm
  have hr := h.aux_lem_23806 (right_mem_Icc.2 zero_le_one) hm
  have aux_sym_8482 : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu aux_sym_6589 => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq aux_sym_6589 (by positivity)
    have h₃ := G.aux_le_lem_7654 u m v
    rw [G.aux_sym_336 v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := aux_sym_8482 h.aux_sym_572 (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := aux_sym_8482 (G.aux_sym_336 B C ▸ h.aux_sym_10091) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.aux_decl_301.aux_decl_301.aux_decl_301.aux_le_lem_187 (by norm_num) l₁ l₂ r₁ r₂

theorem aux_le_lem_666 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (auxDef_3616 G A B C D x (1 / 2)) (auxDef_3616 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.aux_sym_336, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := aux_le_lem_7383 h.aux_sym_1303.le h.aux_sym_10091.le h.cd.le h.aux_sym_572.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := aux_le_lem_7383 h.aux_sym_1303.le h.aux_sym_10091.le h.cd.le h.aux_sym_572.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.aux_le_lem_7654 (auxDef_3616 G A B C D 0 (1 / 2)) (auxDef_3616 G A B C D x (1 / 2)) (auxDef_3616 G A B C D 1 (1 / 2))
  have t₂ := G.aux_le_lem_7654 (auxDef_3616 G A B C D x (1 / 2)) (auxDef_3616 G A B C D x' (1 / 2)) (auxDef_3616 G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.aux_sym_189 (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (auxDef_3616 G A B C D x (1 / 2)) (auxDef_3616 G A B C D x' (1 / 2)) by linarith [h.aux_le_lem_3323]) 2
  linarith

theorem aux_le_lem_4302 (h : AuxNs22 G.toAuxStruct18 L A B C D) {p : P} {ξ η x y : ℝ} (hp : aux_sym_7087 G.toAuxStruct18 L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (auxDef_3616 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (auxDef_3616 G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (auxDef_3616 G A B C D x s) (auxDef_3616 G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [auxDef_3616, auxDef_3616, G.aux_eq_lem_8821 _ _ hs ht, h.aux_eq_lem_15293 hx]
  rcases h.aux_sym_189.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, aux_sym_8526⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := aux_le_lem_4245 G.toAuxStruct18 (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have aux_sym_4918 : (s + 1 / 2) * G.d (auxDef_3616 G A B C D x (1 / 2)) p ^ 2 ≤ G.d (auxDef_3616 G A B C D x y) p ^ 2 / 2 +
      s * G.d (auxDef_3616 G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.aux_le_lem_9702 hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) aux_sym_8526
  beta_reduce at h₆
  linarith

theorem aux_le_lem_9427 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (auxDef_3616 G A B C D x y) (auxDef_3616 G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.aux_le_lem_4302 (h.aux_lem_23806 hx' hy') hx hy ?_
  have := h.aux_le_lem_4302 (h.aux_lem_23806 hx hm) hx' hy' (by simpa using h.aux_le_lem_666 hx' hx)
  rw [G.aux_sym_336]
  linarith

theorem aux_eq_lem_13199 (h : AuxNs22 G.toAuxStruct18 L A B C D) {p : P} {ξ η x y : ℝ} (hp : aux_sym_7087 G.toAuxStruct18 L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (auxDef_3616 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.aux_le_lem_9702 hp hx hy) ((h.aux_le_lem_9427 hx hy hξ hη).trans (pow_le_pow_left₀ (G.aux_sym_1976 _ _) ?_ 2))
  have h0 : G.d (auxDef_3616 G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.aux_le_lem_9702 hp hξ hη) (sq_nonneg _))
  have := G.aux_le_lem_7654 (auxDef_3616 G A B C D x y) p (auxDef_3616 G A B C D ξ η)
  rwa [G.aux_sym_336 p, h0, add_zero] at this

end AuxNs22

end AuxNs4312

end aux_sym_4249
