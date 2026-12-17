module
public import Proofs.NumberField.NumberFieldPoly5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial
open scoped Polynomial.Bivariate

namespace AuxNs4991

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K} {n : ℕ}
  {w w' : K}

theorem aux_sym_256 : AuxNs4991 F J x y n 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem aux_sym_62 : AuxNs4991 F J x y n 1 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem eval {P : F[X][Y]} (hP : (auxDef_6454 F J).aux_sym_3472.size P ≤ n) :
    AuxNs4991 F J x y n (aevalAeval x y P) :=
  ⟨P, 1, hP, by simp, by simp, by simp⟩

theorem const {c : F} (hc : (auxDef_6454 F J).size c ≤ n) : AuxNs4991 F J x y n (algebraMap F K c) := by
  refine ⟨C (C c), 1, ?_, by simp, by simp, by simp⟩
  exact ((auxDef_6454 F J).aux_decl_80.aux_le_lem_7162 (C c)).trans (((auxDef_6454 F J).aux_le_lem_7162 c).trans hc)

theorem natCast {N : ℕ} (hN : N ≤ n) : AuxNs4991 F J x y n (N : K) := by
  have := const (x := x) (y := y) (K := K) (J := J) (((auxDef_6454 F J).aux_le_lem_1983 N).trans hN)
  rwa [map_natCast] at this

theorem aux_sym_191 (h : AuxNs4991 F J x y n w) : AuxNs4991 F J x y n (-w) := by
  obtain ⟨P, Q, hP, hQ, h_step_17208, hw⟩ := h
  refine ⟨-P, Q, by rwa [AuxStruct2.aux_sym_8390], hQ, h_step_17208, ?_⟩
  rw [map_neg, ← hw, neg_mul]

theorem aux_decl_130 (h : AuxNs4991 F J x y n w) : AuxNs4991 F J x y n w⁻¹ := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]
    exact aux_sym_256
  · obtain ⟨P, Q, hP, hQ, h_step_17208, hw⟩ := h
    have hP0 : aevalAeval x y P ≠ 0 := hw ▸ mul_ne_zero hw0 h_step_17208
    exact ⟨Q, P, hQ, hP, hP0, by rw [← hw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]⟩

private theorem aux_lem_6613 {m m' : ℕ} (h : AuxNs4991 F J x y m w) (h' : AuxNs4991 F J x y m' w') :
    AuxNs4991 F J x y (m + m' + 1) (w + w') := by
  obtain ⟨P, Q, hP, hQ, h_step_17208, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_step_4788, hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · have h0 : (auxDef_6454 F J).aux_sym_3472.size (P * Q' + P' * Q) ≤
        max ((auxDef_6454 F J).aux_sym_3472.size (P * Q')) ((auxDef_6454 F J).aux_sym_3472.size (P' * Q)) + 1 :=
      (auxDef_6454 F J).aux_decl_80.le_of_poly_lem_41 _ _
    have h1 := (auxDef_6454 F J).aux_sym_3472.aux_sym_9371 P Q'
    have h2 := (auxDef_6454 F J).aux_sym_3472.aux_sym_9371 P' Q
    omega
  · have := (auxDef_6454 F J).aux_sym_3472.aux_sym_9371 Q Q'
    omega
  · rw [map_mul]
    exact mul_ne_zero h_step_17208 h_step_4788
  · rw [map_add, map_mul, map_mul, map_mul, ← hw, ← hw']
    ring

private theorem aux_lem_7846 {m m' : ℕ} (h : AuxNs4991 F J x y m w) (h' : AuxNs4991 F J x y m' w') :
    AuxNs4991 F J x y (m + m') (w * w') := by
  obtain ⟨P, Q, hP, hQ, h_step_17208, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_step_4788, hw'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_⟩
  · exact ((auxDef_6454 F J).aux_sym_3472.aux_sym_9371 P P').trans (by omega)
  · exact ((auxDef_6454 F J).aux_sym_3472.aux_sym_9371 Q Q').trans (by omega)
  · rw [map_mul]
    exact mul_ne_zero h_step_17208 h_step_4788
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring

private theorem aux_lem_23060 {m : ℕ} (h : AuxNs4991 F J x y m w) (k : ℕ) :
    AuxNs4991 F J x y (k * m) (w ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact aux_sym_62
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact aux_lem_7846 ih h

private theorem sum_lem_224 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, AuxNs4991 F J x y m (u a)) → AuxNs4991 F J x y (s.card * (m + 1)) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.sum_empty]
    exact aux_sym_256
  | @insert a s ha ih =>
    intro hu
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (aux_lem_6613 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

private theorem aux_lem_22677 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, AuxNs4991 F J x y m (u a)) → AuxNs4991 F J x y (s.card * m) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact aux_sym_62
  | @insert a s ha ih =>
    intro hu
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (aux_lem_7846 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {α : Type*}
include hG

private theorem aux_le_lem_2730 {m : ℕ} (hm : m ≤ (G^[i] b + 2) ^ 2) : m ≤ G^[i + 1] b :=
  hm.trans (hG.aux_le_lem_7996 (x := G^[i] b + 2) (y := 2) le_rfl (by omega))

theorem up {j : ℕ} (h : AuxNs4991 F J x y (G^[i] b) w) (hij : i ≤ j) :
    AuxNs4991 F J x y (G^[j] b) w :=
  h.mono (hG.aux_sym_3857 hij le_rfl)

theorem left : AuxNs4991 F J x y (G^[i + 1] b) x := by
  refine ⟨C X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_X]⟩
  exact ((auxDef_6454 F J).aux_decl_80.aux_le_lem_7162 X).trans ((auxDef_6454 F J).poly_le_lem_93.trans hG.aux_sym_95)

theorem right : AuxNs4991 F J x y (G^[i + 1] b) y := by
  refine ⟨X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_Y]⟩
  exact (auxDef_6454 F J).aux_decl_80.poly_le_lem_93.trans hG.aux_sym_95

theorem add (h : AuxNs4991 F J x y (G^[i] b) w) (h' : AuxNs4991 F J x y (G^[i] b) w') :
    AuxNs4991 F J x y (G^[i + 1] b) (w + w') :=
  (aux_lem_6613 h h').mono (aux_le_lem_2730 hG (by nlinarith))

theorem aux_sym_60 (h : AuxNs4991 F J x y (G^[i] b) w) (h' : AuxNs4991 F J x y (G^[i] b) w') :
    AuxNs4991 F J x y (G^[i + 1] b) (w - w') := by
  rw [sub_eq_add_neg]
  exact add hG h h'.aux_sym_191

theorem mul (h : AuxNs4991 F J x y (G^[i] b) w) (h' : AuxNs4991 F J x y (G^[i] b) w') :
    AuxNs4991 F J x y (G^[i + 1] b) (w * w') :=
  (aux_lem_7846 h h').mono (hG.aux_sym_266 le_rfl le_rfl)

theorem aux_decl_448 (h : AuxNs4991 F J x y (G^[i] b) w) (h' : AuxNs4991 F J x y (G^[i] b) w') :
    AuxNs4991 F J x y (G^[i + 1] b) (w / w') := by
  rw [div_eq_mul_inv]
  exact mul hG h h'.aux_decl_130

theorem smul {c : F} (h : AuxNs4991 F J x y (G^[i] b) w) (hc : (auxDef_6454 F J).size c ≤ G^[i] b) :
    AuxNs4991 F J x y (G^[i + 1] b) (c • w) := by
  rw [Algebra.smul_def]
  exact mul hG (const hc) h

theorem pow {k : ℕ} (h : AuxNs4991 F J x y (G^[i] b) w) (hk : k ≤ G^[i] b) :
    AuxNs4991 F J x y (G^[i + 1] b) (w ^ k) :=
  (aux_lem_23060 h k).mono (hG.aux_sym_351 hk le_rfl)

theorem aux_sym_39 {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, AuxNs4991 F J x y (G^[i] b) (u a)) :
    AuxNs4991 F J x y (G^[i + 1] b) (∑ a ∈ s, u a) :=
  (sum_lem_224 s hu).mono (aux_le_lem_2730 hG (by nlinarith [Nat.mul_le_mul_right (G^[i] b + 1) hs]))

theorem aux_decl_100 {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, AuxNs4991 F J x y (G^[i] b) (u a)) :
    AuxNs4991 F J x y (G^[i + 1] b) (∏ a ∈ s, u a) :=
  (aux_lem_22677 s hu).mono (hG.aux_sym_351 hs le_rfl)

theorem sum_lem_5 [Fintype α] {c : α → F} {u : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hc : ∀ a, (auxDef_6454 F J).size (c a) ≤ G^[i] b) (hu : ∀ a, AuxNs4991 F J x y (G^[i] b) (u a)) :
    AuxNs4991 F J x y (G^[i + 2] b) (∑ a, c a • u a) :=
  aux_sym_39 hG (i := i + 1) (hG.up (hG.finset_card_le_lem_81 hα) (by omega)) fun a _ => smul hG (hu a) (hc a)

end AuxNs4991

end aux_sym_5167.aux_sym_3096
