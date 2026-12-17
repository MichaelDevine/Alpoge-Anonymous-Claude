module

public import Proofs.General.AuxLeLemmas195

@[expose] public section

open Set

namespace aux_sym_4249

namespace AuxNs4312
variable {P : Type} {F : AuxStruct18 P} {G : AuxNs4435 P} {L : ℝ} {A B C D : P}

def auxDef_3616 (G : AuxNs4435 P) (A B C D : P) (x y : ℝ) : P := G.aux_sym_3431 (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) y

private theorem aux_lem_11376 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem aux_le_lem_5979 (aux_sym_10091 : G.d B C ≤ L) (aux_sym_572 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) ≤ L := by
  have := G.aux_le_lem_5548 A B D C hx
  rw [G.aux_sym_336 A D] at this
  nlinarith [hx.1, hx.2]

theorem aux_le_lem_7383 (aux_sym_1303 : G.d A B ≤ L) (aux_sym_10091 : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (aux_sym_572 : G.d D A ≤ L) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (auxDef_3616 G A B C D x y) (auxDef_3616 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.aux_le_lem_5548 (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) (G.aux_sym_3431 A B x') (G.aux_sym_3431 D C x') hy
  rw [G.aux_eq_lem_8821 A B hx hx', G.aux_eq_lem_8821 D C hx hx', G.aux_sym_336 D C] at h1
  have := G.aux_le_lem_7654 (auxDef_3616 G A B C D x y) (auxDef_3616 G A B C D x' y) (auxDef_3616 G A B C D x' y')
  simp only [auxDef_3616] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_1303 a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (aux_le_lem_5979 aux_sym_10091 aux_sym_572 hx') (abs_nonneg (y - y')),
    G.aux_eq_lem_8821 (G.aux_sym_3431 A B x') (G.aux_sym_3431 D C x') hy hy']

theorem aux_le_lem_6054 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (aux_sym_6589 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.aux_sym_3431 u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hc := G.aux_decl_458 hr (G.d_interpolate_eq u v r hr).1 (G.d_interpolate_eq u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left aux_sym_6589 hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure aux_sym_7087 (F : AuxStruct18 P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

private theorem aux_sym_7892 {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := aux_le_lem_4245 F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace AuxNs22

theorem aux_eq_lem_15293 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 A B x) (G.aux_sym_3431 D C x) = L := by
  have h1 := G.d_interpolate_eq A B x hx
  have h2 := G.d_interpolate_eq D C x hx
  rw [h.aux_sym_1303] at h1
  rw [G.aux_sym_336 D C, h.cd] at h2
  exact le_antisymm (aux_le_lem_5979 h.aux_sym_10091.le h.aux_sym_572.le hx) (h.aux_le_lem_187 hx.2 h1.1 h1.2 h2.1 h2.2)

theorem aux_le_lem_9702 (h : AuxNs22 G.toAuxStruct18 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : aux_sym_7087 G.toAuxStruct18 L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (auxDef_3616 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.aux_sym_189
  have e1 := aux_le_lem_6054 hL h.aux_sym_1303.ge hx hp.a hp.b
  have e2 := aux_le_lem_6054 hL (by rw [G.aux_sym_336]; exact h.cd.ge) hx hp.d hp.c
  have aux_sym_7858 := aux_le_lem_6054 (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.aux_eq_lem_15293 hx).ge hy
    (by linarith) (by linarith)
  unfold auxDef_3616
  linarith

theorem aux_lem_27107 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D A 0 0 := by
  constructor <;> simp [F.aux_sym_5506, F.aux_sym_336 B A, F.aux_sym_336 C A, h.aux_sym_1303, h.ac, h.aux_sym_572] <;> linarith

theorem aux_lem_19445 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D B 1 0 := by
  constructor <;> simp [F.aux_sym_5506, F.aux_sym_336 C B, F.aux_sym_336 D B, h.aux_sym_1303, h.aux_sym_10091, h.aux_sym_2926] <;> linarith

theorem aux_lem_17583 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D C 1 1 := by
  constructor <;> simp [F.aux_sym_5506, F.aux_sym_336 D C, h.ac, h.aux_sym_10091, h.cd] <;> linarith

theorem aux_lem_23107 (h : AuxNs22 F L A B C D) : aux_sym_7087 F L A B C D D 0 1 := by
  constructor <;> simp [F.aux_sym_5506, F.aux_sym_336 A D, h.aux_sym_572, h.aux_sym_2926, h.cd] <;> linarith

theorem aux_lem_23806 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : aux_sym_7087 G.toAuxStruct18 L A B C D (auxDef_3616 G A B C D x y) x y :=
  ⟨by rw [G.aux_sym_336]; linarith [h.aux_le_lem_9702 h.aux_lem_27107 hx hy],
    by rw [G.aux_sym_336]; linarith [h.aux_le_lem_9702 h.aux_lem_19445 hx hy],
    by rw [G.aux_sym_336]; linarith [h.aux_le_lem_9702 h.aux_lem_17583 hx hy],
    by rw [G.aux_sym_336]; linarith [h.aux_le_lem_9702 h.aux_lem_23107 hx hy]⟩

private theorem aux_sym_1709 {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL : 0 ≤ L := hpq ▸ F.aux_sym_1976 p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.aux_sym_1976 p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.aux_sym_1976 q m]
  have := F.aux_le_lem_7654 p m q
  rw [F.aux_sym_336 m q] at this ⊢
  constructor <;> linarith

theorem aux_le_lem_3323 (h : AuxNs22 G.toAuxStruct18 L A B C D) :
    L ≤ G.d (auxDef_3616 G A B C D 0 (1 / 2)) (auxDef_3616 G A B C D 1 (1 / 2)) := by
  have h0 := h.aux_lem_23806 (x := 0) ⟨le_rfl, zero_le_one⟩ aux_lem_11376
  have h1 := h.aux_lem_23806 (x := 1) ⟨zero_le_one, le_rfl⟩ aux_lem_11376
  obtain ⟨z₁, z₂⟩ := aux_sym_1709 (m := auxDef_3616 G A B C D 0 (1 / 2)) h.aux_sym_572 (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, aux_sym_2424⟩ := aux_sym_1709 (m := auxDef_3616 G A B C D 1 (1 / 2)) ((G.aux_sym_336 C B).trans h.aux_sym_10091)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.aux_decl_301.aux_decl_301.aux_decl_301.aux_le_lem_187 (by norm_num) z₁ z₂ u₁ aux_sym_2424

theorem aux_le_lem_666 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (auxDef_3616 G A B C D x (1 / 2)) (auxDef_3616 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.aux_sym_336]
    linarith
  have l1 := aux_le_lem_7383 h.aux_sym_1303.le h.aux_sym_10091.le h.cd.le h.aux_sym_572.le ⟨le_rfl, zero_le_one⟩ aux_lem_11376 hx
    aux_lem_11376
  have aux_sym_1247 := aux_le_lem_7383 h.aux_sym_1303.le h.aux_sym_10091.le h.cd.le h.aux_sym_572.le hx' aux_lem_11376 ⟨zero_le_one, le_rfl⟩
    aux_lem_11376
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at aux_sym_1247
  set S := auxDef_3616 G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.aux_le_lem_3323, G.aux_le_lem_7654 (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.aux_le_lem_7654 (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.aux_sym_189) key 2]

theorem aux_le_lem_4302 (h : AuxNs22 G.toAuxStruct18 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : aux_sym_7087 G.toAuxStruct18 L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (auxDef_3616 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (auxDef_3616 G A B C D x y) p ^ 2 := by
  rcases h.aux_sym_189.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (auxDef_3616 G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (auxDef_3616 G A B C D x t) (auxDef_3616 G A B C D x t') = |t - t'| * L := fun ht ht' => by
    simp only [auxDef_3616, G.aux_eq_lem_8821 _ _ ht ht', h.aux_eq_lem_15293 hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total y (1 / 2) with h' | h'
  · exact aux_sym_7892 (s := 1 / 2 - y) hL (by linarith)
      ((hd hy aux_lem_11376).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd aux_lem_11376 h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.aux_le_lem_9702 hp hx h1)
      (by ring)
  · exact aux_sym_7892 (s := y - 1 / 2) hL (by linarith)
      ((hd hy aux_lem_11376).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd aux_lem_11376 h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.aux_le_lem_9702 hp hx h0)
      (by ring)

theorem aux_le_lem_9427 (h : AuxNs22 G.toAuxStruct18 L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (auxDef_3616 G A B C D x y) (auxDef_3616 G A B C D x' y') ^ 2 := by
  have h1 := h.aux_le_lem_4302 (h.aux_lem_23806 hx aux_lem_11376) hx' hy'
    (by linarith [h.aux_le_lem_666 hx' hx])
  exact h.aux_le_lem_4302 (h.aux_lem_23806 hx' hy') hx hy (by rw [G.aux_sym_336]; linarith)

theorem aux_eq_lem_13199 (h : AuxNs22 G.toAuxStruct18 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : aux_sym_7087 G.toAuxStruct18 L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (auxDef_3616 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.aux_le_lem_9702 hp hx hy) ?_
  have hb : G.d (auxDef_3616 G A B C D ξ η) p = 0 := by
    nlinarith [G.aux_sym_1976 (auxDef_3616 G A B C D ξ η) p, h.aux_le_lem_9702 hp hξ hη]
  have t := G.aux_le_lem_7654 (auxDef_3616 G A B C D x y) p (auxDef_3616 G A B C D ξ η)
  rw [G.aux_sym_336 p, hb] at t
  linarith [pow_le_pow_left₀ (G.aux_sym_1976 _ _) t 2, h.aux_le_lem_9427 hx hy hξ hη]

end AuxNs22

end AuxNs4312

end aux_sym_4249
