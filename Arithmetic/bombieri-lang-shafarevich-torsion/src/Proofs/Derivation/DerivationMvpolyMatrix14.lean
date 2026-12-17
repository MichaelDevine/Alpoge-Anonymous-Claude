import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_10678.AuxNs6472

namespace AuxNs4140

private lemma aux_lem_30828 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : aux_sym_270 X b P) : aux_sym_270 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

private lemma aux_lem_20275 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.AuxNs1374 a X L k) (hL : L ≤ L') (hle : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X L' k' := by
  obtain ⟨hs, h_step_4123, hX, hH⟩ := h
  refine ⟨hs, h_step_4123.trans hL, hX, fun H h_step_8519 aux_sym_4595 => hH H h_step_8519 (aux_lem_30828 (by omega) ?_ aux_sym_4595)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)

private lemma aux_eq_lem_7956 (a : ℕ) : aux_sym_4185 a 4 = aux_sym_4185 a 2 * aux_sym_4185 a 2 := by
  unfold aux_sym_4185; ring

private lemma aux_le_lem_1493 (a : ℕ) : a + 2 ≤ aux_sym_4185 a 2 := by
  unfold aux_sym_4185
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

private lemma of_derivation_list_lem {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : derivationMvpolyLogDef)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.AuxNs1374 a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (aux_sym_6589 : ∀ l i, 𝒢.aux_sym_8954 X (L + 2 * aux_sym_4185 a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.aux_sym_8954 X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.aux_sym_8954 X (L + (Λ.length + 2) * aux_sym_4185 a 2) (listDef_78 v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := aux_le_lem_1493 a
    set c := aux_sym_4185 a 2 with h_step_47321
    have hk : Λ.length + 3 ≤ c := by omega
    have h_step_14730 : 𝒢.AuxNs1374 a X (L + (Λ.length + 2) * c) 2 := by
      refine aux_lem_20275 hr (by omega) ?_
      rw [aux_eq_lem_7956, ← h_step_47321]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have h_step_756 : ∀ i, 𝒢.aux_sym_8954 X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (aux_sym_6589 l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) h_step_14730
      (ih (by omega)) h_step_756
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this

private lemma aux_lem_32756 {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : derivationMvpolyLogDef)
    (h_step_8352 : sumDef_148) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.AuxNs1374 a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.aux_sym_8954 X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.aux_sym_8954 X (L + 2 * aux_sym_4185 a 2) (aux_decl_625 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := aux_le_lem_1493 a
  have aux_sym_4352 : 𝒢.AuxNs1374 a X L 2 := aux_lem_20275 hr le_rfl (by
    rw [aux_eq_lem_7956]; nlinarith)
  have h_step_11167 : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 2) 2 := aux_lem_20275 hr (by omega) (by
    rw [aux_eq_lem_7956]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have h_step_1308 : ∀ b k, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) aux_sym_4352 (ht (I k)) fun i => hD b i
  have hinv := ((h_step_8352 F 𝒢 a X (L + aux_sym_4185 a 2) h_step_11167).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) h_step_1308).2.1 l i
  have aux_sym_1515 : aux_decl_625 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [aux_decl_625, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [aux_sym_1515, show L + 2 * aux_sym_4185 a 2 = L + aux_sym_4185 a 2 + aux_sym_4185 a 2 by ring]
  exact hinv

private lemma aux_le_lem_100 (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith

end AuxNs4140

open AuxNs4140 in
theorem aux_sym_8138 : AuxNs4140 := by
  intro hR h_step_8352 F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => listDef_78 (aux_decl_625 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : listDef_81 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (aux_le_lem_100 a)
  · have hc := aux_le_lem_1493 a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := of_derivation_list_lem hR hX hr _ (aux_lem_32756 hR h_step_8352 hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [aux_eq_lem_7956]
      have : (Λ.length + 2) * aux_sym_4185 a 2 ≤ aux_sym_4185 a 2 * aux_sym_4185 a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end aux_sym_5167.V.AuxNs1303
