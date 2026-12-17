import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs3694

open aux_sym_5167.V.aux_sym_956

section AuxNs5165

variable {F : Type} [Field F]

theorem det_eq_of_matrix_sum_lem {q : ℕ} (M N : Matrix (Fin (q + 1)) (Fin (q + 1)) F) (s : F)
    (t : Fin q → F) (h0 : ∀ r, N r 0 = s * M r 0 + ∑ k : Fin q, t k * M r k.succ)
    (hs : ∀ r (k : Fin q), N r k.succ = M r k.succ) : N.det = s * M.det := by
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) F := Matrix.of fun j l =>
    Fin.cases ((Fin.cons s t : Fin (q + 1) → F) j) (fun k : Fin q => if j = k.succ then 1 else 0) l
  have hN : N = M * B := by
    ext r l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [B, mul_comm]
    · rw [hs, Matrix.mul_apply]
      simp [B]
  have hB : B.det = s := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1 : B.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [B, Matrix.one_apply]
    have h2 : ∀ x : Fin q, B 0 x.succ = 0 := fun x => by
      simp [B, Ne.symm (Fin.succ_ne_zero x)]
    have h3 : B 0 0 = s := by simp [B]
    have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
    simp only [e, h1, h2, h3, Matrix.det_one, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, pow_zero, one_mul, mul_one, Fin.val_zero]
  rw [hN, Matrix.det_mul, hB, mul_comm]

variable {L : Type} [Field L] [Algebra L F]

theorem sum_prod_eq_of_derivation_lem_5 (δ : Derivation L F F) {q : ℕ} (v : Fin q → F) (aux_sym_6589 : ∀ k, v k ≠ 0) :
    δ (∏ k, v k) = (∏ k, v k) * ∑ k, δ (v k) / v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, ih _ (fun k => aux_sym_6589 _)]
    simp only [smul_eq_mul]
    field_simp [aux_sym_6589 0]
    ring

theorem prod_eq_of_derivation_lem_4 {q : ℕ} (D : Fin (q + 1) → Derivation L F F) (g : F) (v : Fin q → F)
    (aux_sym_6589 : ∀ k, v k ≠ 0) :
    aux_sym_14 D (Fin.cons (g / ∏ k, v k) v) = aux_sym_14 D (Fin.cons g v) / ∏ k, v k := by
  have hP : ∏ k, v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => aux_sym_6589 k
  unfold aux_sym_14
  refine Eq.trans (det_eq_of_matrix_sum_lem _ _ (∏ k, v k)⁻¹ (fun k => -(g / ∏ k, v k) / v k) ?_ ?_)
    (inv_mul_eq_div _ _)
  · intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Derivation.leibniz_div, sum_prod_eq_of_derivation_lem_5 _ v aux_sym_6589]
    have hs : ∑ k, -(g / ∏ k, v k) / v k * D r (v k) =
        -(g / ∏ k, v k) * ∑ k, D r (v k) / v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro r k
    simp

theorem eq_of_derivation_lem_117 {q : ℕ} (E : Fin (q + 1) → Derivation L F F) (π : F) (u : Fin q → F)
    (h0 : E 0 π = 1) (hs : ∀ r : Fin q, E r.succ π = 0) :
    aux_sym_14 E (Fin.cons π u) = aux_sym_14 (fun r : Fin q => E r.succ) u := by
  unfold aux_sym_14
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, h0, hs, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.val_zero]
  have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
  rw [e]
  rfl

theorem of_derivation_lem_20 {q : ℕ} (E : Fin (q + 2) → Derivation L F F) (g π : F)
    (u : Fin q → F) (i : Fin (q + 2)) (hπ : ∀ a, E a π = if a = i then 1 else 0) :
    aux_sym_14 E (Fin.cons g (Fin.cons π u)) =
      (-1) ^ ((i : ℕ) + 1) * aux_sym_14 (fun a : Fin (q + 1) => E (i.succAbove a)) (Fin.cons g u) := by
  unfold aux_sym_14
  rw [Matrix.det_succ_column _ (0 : Fin (q + 1)).succ]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hπ, ite_true, mul_one,
      Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    congr 1
    ext a k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp
  · intro b _ hb
    simp [hπ, hb]
  · simp

end AuxNs5165


section aux_sym_9184

variable {K κ : Type} [Field K] [Field κ] (O : ValuationSubring K) (φ : O →+* κ)

open Classical in
def ev (x : K) : κ := if h : x ∈ O then φ ⟨x, h⟩ else 0

theorem aux_lem_15961 (x : K) (h : x ∈ O) : ev O φ x = φ ⟨x, h⟩ := by
  simp [ev, h]

theorem aux_eq_lem_4410 (w : O) : ev O φ w = φ w := aux_lem_15961 O φ _ w.2

theorem aux_sym_3901 : ev O φ 1 = 1 := by
  rw [aux_lem_15961 O φ 1 O.one_mem]
  exact map_one φ

theorem aux_sym_3258 {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x + y) = ev O φ x + ev O φ y := by
  rw [aux_lem_15961 O φ _ hx, aux_lem_15961 O φ _ hy, aux_lem_15961 O φ _ (add_mem hx hy), ← map_add]
  rfl

theorem aux_sym_3137 {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x * y) = ev O φ x * ev O φ y := by
  rw [aux_lem_15961 O φ _ hx, aux_lem_15961 O φ _ hy, aux_lem_15961 O φ _ (mul_mem hx hy), ← map_mul]
  rfl

theorem aux_eq_lem_5472 {x : K} (hx : x ∈ O) : ev O φ (-x) = -ev O φ x := by
  rw [aux_lem_15961 O φ _ hx, aux_lem_15961 O φ _ (neg_mem hx), ← map_neg]
  rfl

theorem aux_lem_26996 {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∑ a, f a ∈ O ∧ ev O φ (∑ a, f a) = ∑ a, ev O φ (f a) := by
  have e : (∑ a, f a) = Subtype.val (∑ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∑ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, aux_eq_lem_4410, map_sum]
  exact Finset.sum_congr rfl fun a _ => (aux_lem_15961 O φ _ (h a)).symm

theorem prod_eq_lem_50 {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∏ a, f a ∈ O ∧ ev O φ (∏ a, f a) = ∏ a, ev O φ (f a) := by
  have e : (∏ a, f a) = Subtype.val (∏ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∏ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, aux_eq_lem_4410, map_prod]
  exact Finset.prod_congr rfl fun a _ => (aux_lem_15961 O φ _ (h a)).symm

theorem matrix_det_eq_lem_9 {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ r j, M r j ∈ O) :
    M.det ∈ O ∧ ev O φ M.det = (Matrix.of fun r j => ev O φ (M r j)).det := by
  let aux_sym_1238 : Matrix (Fin n) (Fin n) O := Matrix.of fun r j => ⟨M r j, h r j⟩
  have e : M.det = Subtype.val aux_sym_1238.det := by
    rw [show Subtype.val aux_sym_1238.det = O.toSubring.subtype aux_sym_1238.det from rfl, RingHom.map_det]
    rfl
  refine ⟨by rw [e]; exact aux_sym_1238.det.2, ?_⟩
  rw [e, aux_eq_lem_4410, RingHom.map_det]
  congr 1
  ext r j
  simp [aux_sym_1238, aux_lem_15961 O φ _ (h r j)]

variable {O φ}

theorem aux_lem_4192 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x u : K} (hx : x ∈ O)
    (hu : O.valuation u = 1) :
    u ∈ O ∧ ev O φ u ≠ 0 ∧ x / u ∈ O ∧ ev O φ (x / u) = ev O φ x / ev O φ u := by
  have h_step_11422 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have aux_sym_8036 : ev O φ u ≠ 0 := by
    rw [aux_lem_15961 O φ _ h_step_11422]
    intro h0
    have := (hφ _).1 h0
    simp [hu] at this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hxu : x / u ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff x).2 hx)
  refine ⟨h_step_11422, aux_sym_8036, hxu, eq_div_of_mul_eq aux_sym_8036 ?_⟩
  rw [← aux_sym_3137 O φ hxu h_step_11422, div_mul_cancel₀ x hu0]

theorem aux_iff_lem_914 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x : K} (hx : x ∈ O) :
    ev O φ x = 0 ↔ O.valuation x < 1 := by
  rw [aux_lem_15961 O φ _ hx]
  exact hφ _

variable (O φ)

def comp (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ) :
    ValuationSubring K where
  carrier := {x | x ∈ O ∧ ev O φ x ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [aux_sym_3137 O φ ha hb]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨O.one_mem, by rw [aux_sym_3901]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [aux_sym_3258 O φ ha hb]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨O.zero_mem, by rw [aux_lem_15961 O φ 0 O.zero_mem]; exact (map_zero φ) ▸ V.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [aux_eq_lem_5472 O φ ha]; exact neg_mem ha'⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ O
    · by_cases h0 : ev O φ x = 0
      · left
        exact ⟨hx, h0 ▸ V.zero_mem⟩
      · have aux_sym_6589 : O.valuation x = 1 := by
          have h1 := (O.valuation_le_one_iff x).2 hx
          have h2 : ¬ O.valuation x < 1 := fun h => h0 ((aux_iff_lem_914 hφ hx).2 h)
          exact le_antisymm h1 (not_lt.1 h2)
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at aux_sym_6589
        have hinv : O.valuation x⁻¹ = 1 := by rw [map_inv₀, aux_sym_6589, inv_one]
        have h_step_48036 : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hinv.le
        have he : ev O φ x⁻¹ = (ev O φ x)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← aux_sym_3137 O φ h_step_48036 hx, inv_mul_cancel₀ hx0, aux_sym_3901]
        rcases V.mem_or_inv_mem (ev O φ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨h_step_48036, he ▸ h⟩
    · right
      have h_step_48036 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨h_step_48036, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        by_contra hc
        have h1 := (O.valuation_le_one_iff _).2 h_step_48036
        have h2 : O.valuation x⁻¹ = 1 := le_antisymm h1 (not_lt.1 hc)
        apply hx
        rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h2, inv_one]
      rw [(aux_iff_lem_914 hφ h_step_48036).2 hlt]
      exact V.zero_mem

theorem aux_iff_lem_1306 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ)
    (x : K) : x ∈ comp O φ hφ V ↔ x ∈ O ∧ ev O φ x ∈ V := Iff.rfl

end aux_sym_9184

section Append

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_eq_lem_12729 {p s s' : ℕ} (c : Fin s → K) (y : Fin s → Fin p → K) (c' : Fin s' → K)
    (y' : Fin s' → Fin p → K) :
    aux_sym_198 L (Fin.append c c') (Fin.append y y') = aux_sym_198 L c y + aux_sym_198 L c' y' := by
  simp [aux_sym_198, Fin.sum_univ_add]

theorem of_derivation_lem_118 {p s s' : ℕ} (Δ : Fin p → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    ∑ a, Fin.append c c' a * aux_sym_14 Δ (Fin.append y y' a) =
      ∑ a, c a * aux_sym_14 Δ (y a) + ∑ a, c' a * aux_sym_14 Δ (y' a) := by
  simp [Fin.sum_univ_add]

theorem eq_of_derivation_lem_650 {p s s' : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    aux_decl_205 D (Fin.append c c') (Fin.append y y') = aux_decl_205 D c y + aux_decl_205 D c' y' := by
  simp [aux_decl_205, Fin.sum_univ_add]

end Append

section AuxNs2430

variable {K κ : Type} [Field K] [Field κ] {p : ℕ}

theorem aux_lem_22324 {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ∈ O :=
  (O.valuation_le_one_iff u).1 h.le

theorem aux_ne_zero_lem_737 {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ≠ 0 := by
  rintro rfl
  simp at h

theorem prod_eq_lem_13 {O : ValuationSubring K} {s : ℕ} (u : Fin s → K)
    (h : ∀ k, O.valuation (u k) = 1) : O.valuation (∏ k, u k) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => h k

theorem aux_mem_lem_1516 {O : ValuationSubring K} {q : ℕ} {g : K} {u : Fin q → K} (hg : g ∈ O)
    (hu : ∀ k, u k ∈ O) : ∀ k, (Fin.cons g u : Fin (q + 1) → K) k ∈ O := fun k => by
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg, hu]

variable [Algebra ℂ K] [Algebra ℂ κ]

structure AuxStruct10 (O : ValuationSubring K) (φ : O →+* κ) (D : Fin (p + 2) → Derivation ℂ K K)
    (D' : Fin (p + 1) → Derivation ℂ κ κ) (π : K) (i : Fin (p + 2)) : Prop where
  hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1
  hπ : ∀ a, D a π = if a = i then 1 else 0
  aux_sym_5293 : π ≠ 0
  aux_sym_10996 : π ∈ O
  aux_sym_681 : O.valuation π < 1
  aux_sym_9857 : ∀ a, ∀ w ∈ O, D a w ∈ O
  hD' : ∀ a w, w ∈ O → D' a (ev O φ w) = ev O φ (D (i.succAbove a) w)

variable {O : ValuationSubring K} {φ : O →+* κ} {D : Fin (p + 2) → Derivation ℂ K K}
  {D' : Fin (p + 1) → Derivation ℂ κ κ} {π : K} {i : Fin (p + 2)}

theorem mem_of_derivation_complex_lem {q : ℕ} (E : Fin q → Derivation ℂ K K) (hE : ∀ a, ∀ w ∈ O, E a w ∈ O)
    (u : Fin q → K) (hu : ∀ k, u k ∈ O) : aux_sym_14 E u ∈ O := by
  let aux_sym_1238 : Matrix (Fin q) (Fin q) O := Matrix.of fun r k => ⟨E r (u k), hE _ _ (hu k)⟩
  have e : aux_sym_14 E u = Subtype.val aux_sym_1238.det := by
    unfold aux_sym_14
    rw [show Subtype.val aux_sym_1238.det = O.toSubring.subtype aux_sym_1238.det from rfl, RingHom.map_det]
    rfl
  rw [e]
  exact aux_sym_1238.det.2

theorem aux_lem_19438 (S : AuxStruct10 O φ D D' π i) {q : ℕ} (E : Fin q → Fin (p + 1)) (u : Fin q → K)
    (hu : ∀ k, u k ∈ O) :
    ev O φ (aux_sym_14 (fun r => D (i.succAbove (E r))) u) =
      aux_sym_14 (fun r => D' (E r)) (fun k => ev O φ (u k)) := by
  have h2 := (matrix_det_eq_lem_9 O φ (Matrix.of fun r k => D (i.succAbove (E r)) (u k))
    fun r k => S.aux_sym_9857 _ _ (hu k)).2
  unfold aux_sym_14
  rw [h2]
  congr 1
  ext r k
  simp [S.hD' _ _ (hu k)]

theorem sum_prod_of_complex_lem_6 (S : AuxStruct10 O φ D D' π i) (h_step_34158 : derivationSumDef_9) {t s s' : ℕ} (c : Fin t → K)
    (y : Fin t → Fin (p + 1) → K) (g : Fin s → K) (u : Fin s → Fin p → K) (g' : Fin s' → K)
    (u' : Fin s' → Fin (p + 1) → K) (hg : ∀ a, g a ∈ O ∧ ∀ k, O.valuation (u a k) = 1)
    (hg' : ∀ a, g' a ∈ O ∧ ∀ k, O.valuation (u' a k) = 1)
    (hω : aux_sym_198 ℂ c y = aux_sym_198 ℂ (fun a => g a / (π * ∏ k, u a k)) (fun a => Fin.cons π (u a)) +
      aux_sym_198 ℂ (fun a => g' a / ∏ k, u' a k) u') (J : Fin p → Fin (p + 1)) :
    ev O φ (π * ∑ a, c a * aux_sym_14 (fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r)) (y a)) =
      ∑ a, ev O φ (g a) / (∏ k, ev O φ (u a k)) * aux_sym_14 (fun r => D' (J r))
        (fun k => ev O φ (u a k)) := by
  set Δ : Fin (p + 1) → Derivation ℂ K K := fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r) with hΔ
  have happ := hω.trans (aux_eq_lem_12729 _ _ _ _).symm
  have aux_sym_1515 := ((h_step_34158 ℂ K (p + 1)).2 _ _ c y _ _).1 happ Δ
  rw [aux_sym_1515, of_derivation_lem_118, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hα : ∀ a, π * (g a / (π * ∏ k, u a k) * aux_sym_14 Δ (Fin.cons π (u a))) =
      g a / (∏ k, u a k) * aux_sym_14 (fun r => D (i.succAbove (J r))) (u a) := by
    intro a
    rw [eq_of_derivation_lem_117 Δ π (u a) (by simp [hΔ, S.hπ])
      (fun r => by simp [hΔ, S.hπ, Fin.succAbove_ne])]
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ S.aux_sym_5293]
    rfl
  simp only [hα]
  have h_step_11422 : ∀ a k, u a k ∈ O := fun a k => aux_lem_22324 ((hg a).2 k)
  have h_step_48593 : ∀ a k, u' a k ∈ O := fun a k => aux_lem_22324 ((hg' a).2 k)
  have hA : ∀ a, g a / (∏ k, u a k) ∈ O ∧ ev O φ (g a / (∏ k, u a k)) =
      ev O φ (g a) / ∏ k, ev O φ (u a k) := by
    intro a
    obtain ⟨-, -, h1, h2⟩ := aux_lem_4192 S.hφ (hg a).1 (prod_eq_lem_13 _ (hg a).2)
    exact ⟨h1, by rw [h2, (prod_eq_lem_50 O φ _ (h_step_11422 a)).2]⟩
  have h_step_8534 : ∀ a, aux_sym_14 (fun r => D (i.succAbove (J r))) (u a) ∈ O := fun a =>
    mem_of_derivation_complex_lem _ (fun r => S.aux_sym_9857 _) _ (h_step_11422 a)
  have hB : ∀ b, g' b / ∏ k, u' b k ∈ O := fun b =>
    (aux_lem_4192 S.hφ (hg' b).1 (prod_eq_lem_13 _ (hg' b).2)).2.2.1
  have h_step_14885 : ∀ b, aux_sym_14 Δ (u' b) ∈ O := fun b => mem_of_derivation_complex_lem _ (fun r => S.aux_sym_9857 _) _ (h_step_48593 b)
  have hβ : ∀ b, π * ((g' b / ∏ k, u' b k) * aux_sym_14 Δ (u' b)) ∈ O ∧
      ev O φ (π * ((g' b / ∏ k, u' b k) * aux_sym_14 Δ (u' b))) = 0 := by
    intro b
    have h1 := mul_mem (hB b) (h_step_14885 b)
    refine ⟨mul_mem S.aux_sym_10996 h1, ?_⟩
    rw [aux_sym_3137 O φ S.aux_sym_10996 h1, (aux_iff_lem_914 S.hφ S.aux_sym_10996).2 S.aux_sym_681, zero_mul]
  have h_step_38509 : ∀ a, g a / (∏ k, u a k) * aux_sym_14 (fun r => D (i.succAbove (J r))) (u a) ∈ O :=
    fun a => mul_mem (hA a).1 (h_step_8534 a)
  rw [aux_sym_3258 O φ (aux_lem_26996 O φ _ h_step_38509).1 (aux_lem_26996 O φ _ fun b => (hβ b).1).1, (aux_lem_26996 O φ _ h_step_38509).2,
    (aux_lem_26996 O φ _ fun b => (hβ b).1).2]
  simp only [fun b => (hβ b).2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aux_sym_3137 O φ (hA a).1 (h_step_8534 a), (hA a).2, aux_lem_19438 S J (u a) (h_step_11422 a)]

end AuxNs2430

end AuxNs3694

theorem AuxNs3694 : auxDef_4096 := by
  intro h_step_47409 h_step_34158 h_step_11857 h_step_50312 h_step_1523 h_step_47733 K _ _ X p t O D z c y i h_step_18518 aux_sym_6778 h_step_49761 hD h_step_27609 aux_sym_9857
    hu aux_sym_5417
  obtain ⟨aux_sym_8237, h_step_47251, aux_sym_5293⟩ := h_step_47409 ℂ K X O h_step_49761
  have aux_sym_681 : O.valuation (z i) < 1 := (hu.2 (z i)).2 le_rfl
  have hdisc : auxDef_131 O (z i) := by
    refine ⟨hu, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := aux_sym_5293.2 a ha
    have h1 : O.valuation h_step_47251 < 1 := (aux_sym_5293.1.2 h_step_47251).2 le_rfl
    have e : O.valuation h_step_47251 = O.valuation (z i) :=
      le_antisymm ((hu.2 h_step_47251).1 h1) ((aux_sym_5293.1.2 (z i)).1 aux_sym_681)
    exact ⟨j, by rw [hj, e]⟩
  obtain ⟨κ, _, _, φ, D', -, hφ, h_step_41970, h_step_47929, h_step_12619, h_step_18838, hD'⟩ :=
    h_step_47733 ℂ K X (p + 1) O D (fun l => ⟨z l, h_step_27609 l⟩) i aux_sym_9857 aux_sym_6778 h_step_49761 hD hu
  have S : AuxNs3694.AuxStruct10 O φ D D' (z i) i :=
    { hφ := hφ
      hπ := fun a => hD.1 a i
      aux_sym_5293 := hu.1
      aux_sym_10996 := h_step_27609 i
      aux_sym_681 := aux_sym_681
      aux_sym_9857 := aux_sym_9857
      hD' := fun a w hw => by
        rw [AuxNs3694.aux_lem_15961 O φ _ hw, AuxNs3694.aux_lem_15961 O φ _ (aux_sym_9857 _ _ hw)]
        exact hD' a ⟨w, hw⟩ }
  obtain ⟨s1, s1', g1, u1, aux_sym_5354, h_step_10051, hg1, h_step_14340, h_step_39489⟩ :=
    h_step_1523 ℂ K p O O (z i) (aux_sym_198 ℂ c y) hdisc (aux_sym_5417 O aux_sym_8237)
  have h_step_11422 : ∀ a k, u1 a k ∈ O := fun a k => AuxNs3694.aux_lem_22324 ((hg1 a).2 k)
  have h_step_41709 : AuxNs4408 (aux_sym_198 ℂ (fun a => AuxNs3694.ev O φ (g1 a) /
      ∏ k, AuxNs3694.ev O φ (u1 a k)) (fun a k => AuxNs3694.ev O φ (u1 a k))) := by
    intro V hV
    have aux_sym_8794 : ∀ a : ℂ, algebraMap ℂ K a ∈ AuxNs3694.comp O φ hφ V := fun a =>
      ⟨aux_sym_8237 a, by rw [AuxNs3694.aux_lem_15961 O φ _ (aux_sym_8237 a), h_step_41970]; exact hV a⟩
    obtain ⟨s2, s2', g2, aux_sym_8753, h_step_54695, h_step_19389, hg2, h_step_49924, h_step_17356⟩ :=
      h_step_1523 ℂ K p O (AuxNs3694.comp O φ hφ V) (z i) (aux_sym_198 ℂ c y) hdisc
        (aux_sym_5417 _ aux_sym_8794)
    have h_step_10276 : ∀ a, g2 a ∈ O ∧ ∀ k, O.valuation (aux_sym_8753 a k) = 1 := fun a =>
      ⟨((AuxNs3694.aux_iff_lem_1306 O φ hφ V _).1 (hg2 a).1).1, (hg2 a).2⟩
    have h_step_55803 : ∀ a, h_step_54695 a ∈ O ∧ ∀ k, O.valuation (h_step_19389 a k) = 1 := fun a =>
      ⟨((AuxNs3694.aux_iff_lem_1306 O φ hφ V _).1 (h_step_49924 a).1).1, (h_step_49924 a).2⟩
    have heq : aux_sym_198 ℂ (fun a => AuxNs3694.ev O φ (g1 a) /
        ∏ k, AuxNs3694.ev O φ (u1 a k)) (fun a k => AuxNs3694.ev O φ (u1 a k)) =
        aux_sym_198 ℂ (fun a => AuxNs3694.ev O φ (g2 a) / ∏ k, AuxNs3694.ev O φ (aux_sym_8753 a k))
          (fun a k => AuxNs3694.ev O φ (aux_sym_8753 a k)) := by
      refine ((h_step_34158 ℂ κ p).2 s1 s2 _ _ _ _).2 (p + 1) D'
        (fun a => φ ⟨z (i.succAbove a), h_step_27609 _⟩) h_step_18838 (fun J _ => ?_)
      exact (AuxNs3694.sum_prod_of_complex_lem_6 S h_step_34158 c y g1 u1 aux_sym_5354 h_step_10051 hg1 h_step_14340 h_step_39489 J).symm.trans
        (AuxNs3694.sum_prod_of_complex_lem_6 S h_step_34158 c y g2 aux_sym_8753 h_step_54695 h_step_19389 h_step_10276 h_step_55803 h_step_17356 J)
    rw [heq]
    exact ⟨s2, fun a => AuxNs3694.ev O φ (g2 a), fun a k => AuxNs3694.ev O φ (aux_sym_8753 a k),
      fun a => ((AuxNs3694.aux_iff_lem_1306 O φ hφ V _).1 (hg2 a).1).2, rfl⟩
  have h_step_30014 := h_step_18518 κ s1 _ _ D' (fun a => φ ⟨z (i.succAbove a), h_step_27609 _⟩) h_step_47929 h_step_12619 h_step_41709
    h_step_18838
  have happ := h_step_39489.trans (AuxNs3694.aux_eq_lem_12729 _ _ _ _).symm
  have hsrc : aux_decl_205 D c y = aux_decl_205 D (Fin.append (fun a => g1 a / (z i * ∏ k, u1 a k))
      (fun a => aux_sym_5354 a / ∏ k, h_step_10051 a k)) (Fin.append (fun a => Fin.cons (z i) (u1 a)) h_step_10051) := by
    rw [← h_step_50312 ℂ K (p + 1) t D z c y hD, ← h_step_50312 ℂ K (p + 1) _ D z _ _ hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(h_step_11857 ℂ K (p + 1) t D c y (z l)).1 _ _ _ happ]
  rw [hsrc, AuxNs3694.eq_of_derivation_lem_650]
  refine add_mem ?_ ?_
  · show ∑ a, aux_sym_14 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) ∈ O
    have h_step_12338 : ∀ a, aux_sym_14 D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) =
        (-1) ^ ((i : ℕ) + 1) * (aux_sym_14 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k) / z i) := by
      intro a
      have aux_sym_6589 : ∀ k, (Fin.cons (z i) (u1 a) : Fin (p + 1) → K) k ≠ 0 := fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hu.1
        · simpa using AuxNs3694.aux_ne_zero_lem_737 ((hg1 a).2 k)
      have h := AuxNs3694.prod_eq_of_derivation_lem_4 D (g1 a) _ aux_sym_6589
      rw [Fin.prod_cons] at h
      rw [h, AuxNs3694.of_derivation_lem_20 D (g1 a) (z i) (u1 a) i (fun b => hD.1 b i)]
      ring
    simp only [h_step_12338]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_mem (pow_mem (neg_mem O.one_mem) _) ?_
    have hcons : ∀ a k, (Fin.cons (g1 a) (u1 a) : Fin (p + 1) → K) k ∈ O :=
      fun a => AuxNs3694.aux_mem_lem_1516 (hg1 a).1 (h_step_11422 a)
    have h_step_12186 : ∀ a, aux_sym_14 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
        (∏ k, u1 a k) ∈ O ∧
        AuxNs3694.ev O φ (aux_sym_14 (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k)) =
        aux_sym_14 D' (Fin.cons (AuxNs3694.ev O φ (g1 a)) fun k => AuxNs3694.ev O φ (u1 a k)) /
          ∏ k, AuxNs3694.ev O φ (u1 a k) := by
      intro a
      obtain ⟨-, -, h1, h2⟩ := AuxNs3694.aux_lem_4192 hφ
        (AuxNs3694.mem_of_derivation_complex_lem _ (fun r => aux_sym_9857 _) _ (hcons a))
        (AuxNs3694.prod_eq_lem_13 _ (hg1 a).2)
      refine ⟨h1, ?_⟩
      have h3 := AuxNs3694.aux_lem_19438 S (fun r => r) _ (hcons a)
      beta_reduce at h3
      rw [h2, h3, (AuxNs3694.prod_eq_lem_50 O φ _ (h_step_11422 a)).2]
      congr 2
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have hsum := AuxNs3694.aux_lem_26996 O φ _ fun a => (h_step_12186 a).1
    have aux_sym_6647 : AuxNs3694.ev O φ (∑ a, aux_sym_14 (fun r => D (i.succAbove r))
        (Fin.cons (g1 a) (u1 a)) / (∏ k, u1 a k)) = 0 := by
      rw [hsum.2, ← h_step_30014]
      unfold aux_decl_205
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(h_step_12186 a).2]
      have aux_sym_8036 : ∀ k, AuxNs3694.ev O φ (u1 a k) ≠ 0 := fun k =>
        (AuxNs3694.aux_lem_4192 hφ O.one_mem ((hg1 a).2 k)).2.1
      exact (AuxNs3694.prod_eq_of_derivation_lem_4 D' _ _ aux_sym_8036).symm
    have hlt := (AuxNs3694.aux_iff_lem_914 hφ hsum.1).1 aux_sym_6647
    have hle := (hu.2 _).1 hlt
    rw [← O.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).2 hu.1)).2 hle
  · show ∑ b, aux_sym_14 D (Fin.cons (aux_sym_5354 b / ∏ k, h_step_10051 b k) (h_step_10051 b)) ∈ O
    refine sum_mem fun b _ => ?_
    have aux_sym_6589 : ∀ k, h_step_10051 b k ≠ 0 := fun k => AuxNs3694.aux_ne_zero_lem_737 ((h_step_14340 b).2 k)
    rw [AuxNs3694.prod_eq_of_derivation_lem_4 D (aux_sym_5354 b) (h_step_10051 b) aux_sym_6589]
    exact (AuxNs3694.aux_lem_4192 hφ (AuxNs3694.mem_of_derivation_complex_lem D aux_sym_9857 _
      (AuxNs3694.aux_mem_lem_1516 (h_step_14340 b).1 fun k => AuxNs3694.aux_lem_22324 ((h_step_14340 b).2 k)))
      (AuxNs3694.prod_eq_lem_13 _ (h_step_14340 b).2)).2.2.1


end aux_sym_5167.AuxNs4944
