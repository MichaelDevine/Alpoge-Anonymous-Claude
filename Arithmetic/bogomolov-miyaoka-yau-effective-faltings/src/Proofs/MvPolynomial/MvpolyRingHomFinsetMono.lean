import Proofs.General.AuxLemmas744
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968

private theorem aux_mono_lem_73 : Monotone ex := fun a b h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem aux_le_lem_6577 (a : ℕ) : a ≤ ex a :=
  (Nat.le_add_right a 2).trans (Nat.le_self_pow (by omega) _)

private theorem aux_le_lem_6661 (k a : ℕ) : a ≤ ex^[k] a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_le_lem_6577 _)

private theorem aux_le_lem_6444 {k k' a a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : ex^[k] a ≤ ex^[k'] a' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact (aux_mono_lem_73.iterate k ha).trans (aux_mono_lem_73.iterate k (aux_le_lem_6661 d a'))

private theorem aux_le_lem_518 (g n : ℕ) :
    aux_decl_751 g * (4 * g + 1) ^ (n * n) ≤ auxDef_1597 g n ∧ aux_decl_751 g + n * n * 2 ≤ auxDef_1597 g n := by
  set m := aux_decl_751 (g + n) with hm
  have hg : aux_decl_751 g ≤ m := aux_le_lem_6444 (aux_mono_lem_73.iterate 9 (Nat.le_add_right g n)) (Nat.le_add_right g n)
  have hn : g + n ≤ m := aux_le_lem_6661 _ _
  set Z := ex m with aux_sym_5944
  have hsq : (m + 2) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * m + 1 ≤ Z := by nlinarith
  have hmm : m * m ≤ Z := by nlinarith
  have h_step_38147 : m ≤ Z := by nlinarith
  have aux_sym_1266 : 1 ≤ Z := by omega
  have h_step_26097 : (Z + 2) ^ 2 ≤ ex Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_33737 : auxDef_1597 g n = ex (ex Z) := rfl
  have h_step_50128 : ex Z ≤ ex (ex Z) := aux_le_lem_6577 _
  refine ⟨?_, ?_⟩
  · rw [h_step_33737]
    refine le_trans ?_ h_step_50128
    calc aux_decl_751 g * (4 * g + 1) ^ (n * n) ≤ Z * Z ^ Z := by
          apply Nat.mul_le_mul (hg.trans h_step_38147)
          calc (4 * g + 1) ^ (n * n) ≤ Z ^ (n * n) := Nat.pow_le_pow_left (by omega) _
            _ ≤ Z ^ Z := Nat.pow_le_pow_right aux_sym_1266 (by nlinarith)
      _ = Z ^ (Z + 1) := by ring
      _ ≤ (Z + 2) ^ (Z + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [h_step_33737]
    refine le_trans ?_ h_step_50128
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    nlinarith


section Bounds
variable {σ : Type}

private theorem aux_sym_6714 {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : aux_sym_388 a P) : aux_sym_388 b P :=
  (aux_lem_31905 σ σ a b P P).1 h hP

private theorem mvpoly_lem_83 (a : ℕ) : aux_sym_388 a (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ a a 0 0).2.1

private theorem mvpoly_lem_244 (i i' : σ) : aux_sym_388 2 (X i - X i' : MvPolynomial σ ℤ) := by
  have h := aux_lem_31905 σ σ 1 1 (X i) (-X i')
  rw [sub_eq_add_neg]
  exact h.2.2.2.2.2.1 (h.2.2.1 i) ((aux_lem_31905 σ σ 1 1 (X i') 0).2.2.2.2.1 (h.2.2.1 i'))

private theorem aux_sym_10023 {τ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (f : σ → τ) :
    aux_sym_388 a (rename f P) :=
  (aux_lem_31905 σ τ a a P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem aux_lem_8754 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  (aux_lem_31905 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem prod_of_mvpoly_lem_2 {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, aux_sym_388 a (f i)) : aux_sym_388 (s.card * a) (∏ i ∈ s, f i) :=
  ((aux_lem_31905 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

end Bounds

private theorem finset_prod_iff_lem_2 {L : Type} [Field L] {n k : ℕ} (x : Fin n → ℕ → L) :
    (∃ c : Fin n → Fin n → Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
      (x q.1 ((c q.1 q.2).1 + 1) - x q.2 ((c q.1 q.2).1 + 1)) ≠ 0) ↔
      ∀ i i', i < i' → ∃ j : Fin (k + 1), x i (j.1 + 1) ≠ x i' (j.1 + 1) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i i' h
    exact ⟨c i i', sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 hc (i, i') (by simp [h]))⟩
  · intro h
    refine ⟨fun i i' => if hi : i < i' then (h i i' hi).choose else 0, Finset.prod_ne_zero_iff.2 fun q hq => ?_⟩
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [hq', ↓reduceDIte]
    exact sub_ne_zero.2 (h _ _ hq').choose_spec

private theorem iff_of_ring_hom_lem_22 (aux_sym_5141 : AuxStruct306) (aux_sym_2087 : aux_decl_999) {R L : Type} [CommRing R] [Field L]
    {g n : ℕ} (D : aux_sym_126 R g n) (hD : D.AuxNs91) (ρ : R →+* L) :
    Function.Injective (D.map ρ).val ↔
      ∀ i i', i < i' → ∃ j : Fin (4 * g + 1), ρ (D.val i (j.1 + 1)) ≠ ρ (D.val i' (j.1 + 1)) := by
  constructor
  · intro hinj i i' hii'
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have hC : (D.toAuxStruct209.map ρ).AuxNs91 :=
      ((aux_sym_5141.cells.aux_sym_10313.aux_sym_9134 R g D.toAuxStruct209 hD.1).2.2.2.2.2.1 L ρ).1
    have hp : ∀ i, aux_decl_954 (D.toAuxStruct209.map ρ) (ρ ∘ D.val i) := fun i =>
      (((aux_sym_2087 R g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ).1
    have heq := ((aux_sym_2087 L g _ hC).2 _ (hp i)).2.2.1 (ρ ∘ D.val i') (hp i') fun j hj => by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hj
      have := aux_sym_3246 ⟨j - 1, by omega⟩
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    exact hii'.ne (hinj heq.symm)
  · intro h i i' heq
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
    · obtain ⟨j, hj⟩ := h i i' hlt
      exact hj (congrFun heq (j.1 + 1))
    · obtain ⟨j, hj⟩ := h i' i hlt
      exact hj (congrFun heq (j.1 + 1)).symm

private theorem aux_iff_lem_1883 {α β γ : Type} [Zero γ] (e : α ↪ β) (f : α → γ) (φ : γ → Prop) (h0 : ¬ φ 0) :
    (∃ b, φ (Function.extend e f 0 b)) ↔ ∃ a, φ (f a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by rwa [e.injective.extend_apply] at hb⟩
    · rw [Function.extend_apply' _ _ _ h] at hb
      exact absurd hb h0
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rwa [e.injective.extend_apply]⟩


theorem aux_lem_4735 : auxDef_6036 := by
  intro aux_sym_5141 aux_sym_2087 g n N S co hg hS aux_sym_8282 hrange
  classical
  set B := AuxNs3968.aux_sym_8337 g
  let h_step_44343 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k : ℕ × ℤ)
  have h_step_54250 : Function.Injective h_step_44343 := Subtype.val_injective.comp B.equivFin.symm.injective
  have h_step_52216 : Set.range h_step_44343 = B := by
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (B.equivFin.symm k).2, fun hp => ⟨B.equivFin ⟨p, hp⟩, by simp [h_step_44343]⟩⟩
  obtain ⟨δ₀, hδ₀, h_step_10044⟩ := aux_sym_5141.discr g B.card S h_step_44343 hg hS h_step_54250 h_step_52216
  have hmem : ∀ p ∈ aux_sym_8337 g n, ∃ k, co k = p := fun p hp => by
    rw [← Finset.mem_coe, ← hrange] at hp
    exact hp
  have h_step_51130 : ∀ k, (Sum.inl (h_step_44343 k) : AuxNs73 n) ∈ aux_sym_8337 g n := fun k =>
    Finset.inl_mem_disjSum.2 (B.equivFin.symm k).2
  let h_step_41782 : Fin B.card → Fin N := fun k => (hmem _ (h_step_51130 k)).choose
  have h_step_30761 : ∀ k, co (h_step_41782 k) = Sum.inl (h_step_44343 k) := fun k => (hmem _ (h_step_51130 k)).choose_spec
  have aux_sym_903 : ∀ (i : Fin n) (j : Fin (4 * g + 1)), (Sum.inr (i, j.1 + 1) : AuxNs73 n) ∈ aux_sym_8337 g n := fun i j => by
    simp only [aux_sym_8337, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  let idx₁ : Fin n → Fin (4 * g + 1) → Fin N := fun i j => (hmem _ (aux_sym_903 i j)).choose
  have h_step_46216 : ∀ i j, co (idx₁ i j) = Sum.inr (i, j.1 + 1) := fun i j => (hmem _ (aux_sym_903 i j)).choose_spec
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  let aux_sym_3391 : Fin (aux_decl_751 g) × (Fin n → Fin n → Fin (4 * g + 1)) → MvPolynomial (Fin N) ℤ := fun t =>
    rename h_step_41782 (δ₀ t.1) * ∏ q ∈ P, (X (idx₁ q.1 (t.2 q.1 q.2)) - X (idx₁ q.2 (t.2 q.1 q.2)))
  obtain ⟨h_step_40890, hsize⟩ := aux_le_lem_518 g n
  have hcard : Fintype.card (Fin (aux_decl_751 g) × (Fin n → Fin n → Fin (4 * g + 1))) ≤ auxDef_1597 g n := by
    simpa [Fintype.card_prod, Fintype.card_fun, ← pow_mul] using h_step_40890
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e aux_sym_3391 0, fun l => ?_, ?_⟩
  · by_cases h : ∃ t, e t = l
    · obtain ⟨t, rfl⟩ := h
      rw [e.injective.extend_apply]
      have hP : P.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
      exact aux_sym_6714 (by omega) (aux_lem_8754 (aux_sym_10023 (hδ₀ t.1) h_step_41782)
        (prod_of_mvpoly_lem_2 P _ fun q _ => mvpoly_lem_244 _ _))
    · rw [Function.extend_apply' _ _ _ h]
      exact mvpoly_lem_83 _
  · intro R _ D hunit hvalid hnormal h_step_26686 L _ _ ρ
    have h_step_25907 : (∃ l, ρ (aeval (D.aux_sym_313 h_step_44343) (δ₀ l)) ≠ 0) ↔ IsIntegrallyClosed (D.toAuxStruct209.map ρ).ring :=
      h_step_10044 R D.toAuxStruct209 hunit hvalid.1 hnormal h_step_26686 L ρ
    have heval : ∀ t, ρ (aeval (D.aux_sym_201 ∘ co) (aux_sym_3391 t)) = ρ (aeval (D.aux_sym_313 h_step_44343) (δ₀ t.1)) *
        ∏ q ∈ P, (ρ (D.val q.1 ((t.2 q.1 q.2).1 + 1)) - ρ (D.val q.2 ((t.2 q.1 q.2).1 + 1))) := fun t => by
      have h₀ : (D.aux_sym_201 ∘ co) ∘ h_step_41782 = D.aux_sym_313 h_step_44343 := funext fun k => by
        simp [h_step_30761, aux_sym_126.aux_sym_201, AuxStruct209.aux_sym_313]
      simp only [aux_sym_3391, map_mul, map_prod, map_sub, aeval_rename, aeval_X, h₀, Function.comp_apply, h_step_46216]
      rfl
    show (∃ l, ρ (aeval (D.aux_sym_201 ∘ co) (Function.extend e aux_sym_3391 0 l)) ≠ 0) ↔
      IsIntegrallyClosed (D.toAuxStruct209.map ρ).ring ∧ Function.Injective (D.map ρ).val
    refine (aux_iff_lem_1883 e aux_sym_3391 (fun P => ρ (aeval (D.aux_sym_201 ∘ co) P) ≠ 0) (by simp)).trans ?_
    rw [iff_of_ring_hom_lem_22 aux_sym_5141 aux_sym_2087 D hvalid ρ]
    refine Iff.trans ?_ (and_congr h_step_25907 (finset_prod_iff_lem_2 (k := 4 * g) fun i j => ρ (D.val i j)))
    simp only [heval, Prod.exists, mul_ne_zero_iff]
    exact ⟨fun ⟨l, c, h₁, h₂⟩ => ⟨⟨l, h₁⟩, c, h₂⟩, fun ⟨⟨l, h₁⟩, c, h₂⟩ => ⟨l, c, h₁, h₂⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
