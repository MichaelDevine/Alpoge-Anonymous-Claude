import Mathlib
import Proofs.Matrix.MatrixDetFinrank24
import Proofs.General.Subgroup4
import Proofs.Padic.PadicMatrixIdeal2
import Proofs.Polynomial.PolyMatrixDetLe22
import Proofs.Polynomial.PolyMatrixDetLe23
import Proofs.Matrix.MatrixSubmoduleLinearMapIff15

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)

section h_step_31076
variable {Γ : Type} [Group Γ]

theorem card_ne_zero_of_subgroup_finset_lem (H H₀ L : Subgroup Γ) (s : Finset Γ)
    (hcov : ∀ g ∈ L, ∃ a ∈ s, a⁻¹ * g ∈ H₀) (hH : ∀ g ∈ L, ∀ g' ∈ L, g⁻¹ * g' ∈ H₀ → g⁻¹ * g' ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ s.card := by
  classical
  let f : L ⧸ H.subgroupOf L → s := fun q =>
    ⟨(hcov _ (Quotient.out q).2).choose, (hcov _ (Quotient.out q).2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have e : (hcov _ (Quotient.out q₁).2).choose = (hcov _ (Quotient.out q₂).2).choose := congrArg Subtype.val h
    have h1 := (hcov _ (Quotient.out q₁).2).choose_spec.2
    have h2 := (hcov _ (Quotient.out q₂).2).choose_spec.2
    rw [e] at h1
    have h3 : ((Quotient.out q₁ : L) : Γ)⁻¹ * (Quotient.out q₂ : L) ∈ H₀ := by
      have := H₀.mul_mem (H₀.inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 := hH _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 h3
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h4)
  haveI : Finite (L ⧸ H.subgroupOf L) := Finite.of_injective f hf
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.relIndex, Subgroup.index] using this

theorem card_le_of_finset_lem_25 {X ι : Type} (A : Set X) (s : Finset ι) (F : ι → X) (h : ∀ y ∈ A, ∃ a ∈ s, F a = y) :
    A.Finite ∧ A.ncard ≤ s.card := by
  classical
  have sub : A ⊆ F '' (s : Set ι) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := h y hy
    exact ⟨a, ha, rfl⟩
  have fin : (F '' (s : Set ι)).Finite := s.finite_toSet.image F
  refine ⟨fin.subset sub, ?_⟩
  calc A.ncard ≤ (F '' (s : Set ι)).ncard := Set.ncard_le_ncard sub fin
    _ ≤ (s : Set ι).ncard := Set.ncard_image_le s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

def subgroupDef_38 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) : Set X := {y | ∃ q ∈ Q, q • x = y}

theorem eq_of_subgroup_lem_7 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) :
    (subgroupDef_38 Q x).ncard = (MulAction.stabilizer Γ x).relIndex Q := by
  have e1 : MulAction.stabilizer Q x = (MulAction.stabilizer Γ x).subgroupOf Q := by
    ext q
    simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have e2 : MulAction.orbit Q x = subgroupDef_38 Q x := by
    ext y
    simp only [MulAction.mem_orbit_iff, subgroupDef_38, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← e2, ← MulAction.index_stabilizer, e1]
  rfl

theorem finset_card_le_lem_47 {X α : Type} (P : Set α) (Y : Finset X) (φ : α → X) (hφ : ∀ k ∈ P, φ k ∈ Y)
    (R : α → α → Prop) (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, φ k = φ k' → R k k') (N : ℕ)
    (hN : ∀ k' ∈ P, ∃ T : Finset X, T.card ≤ N ∧ ∀ k ∈ P, R k k' → φ k ∈ T)
    (hY : ∀ y ∈ Y, ∃ k ∈ P, φ k = y) :
    ∃ S : Finset α, (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k') ∧ Y.card ≤ N * S.card := by
  classical
  let Ind : Finset α → Prop := fun S => (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k')
  have bound : ∀ S, Ind S → S.card ≤ Y.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn φ (fun k hk => hφ k (hS.1 k hk)) ?_
    intro k hk k' hk' h
    exact hS.2 k hk k' hk' (hsep k (hS.1 k hk) k' (hS.1 k' hk') h)
  let p : ℕ → Prop := fun m => ∃ S, Ind S ∧ S.card = m
  have p0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hc⟩ : ∃ S, Ind S ∧ S.card = Nat.findGreatest p Y.card :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) p0
  refine ⟨S, hS.1, hS.2, ?_⟩
  have cover : ∀ k ∈ P, ∃ k' ∈ S, R k k' := by
    intro k hk
    by_contra hno
    push_neg at hno
    have h_step_16911 : k ∉ S := fun h => hno k h (hrefl k hk)
    have hI : Ind (insert k S) := by
      refine ⟨?_, ?_⟩
      · intro k₁ h₁
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact hk
        · exact hS.1 k₁ h₁
      · intro k₁ h₁ k₂ h₂ hr
        rcases Finset.mem_insert.1 h₁ with e₁ | m₁ <;> rcases Finset.mem_insert.1 h₂ with e₂ | m₂
        · rw [e₁, e₂]
        · subst e₁; exact absurd hr (hno k₂ m₂)
        · subst e₂; exact absurd (hsymm k₁ (hS.1 k₁ m₁) k₂ hk hr) (hno k₁ m₁)
        · exact hS.2 k₁ m₁ k₂ m₂ hr
    have h1 : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem h_step_16911
    have h2 : S.card + 1 ≤ Nat.findGreatest p Y.card := by
      apply Nat.le_findGreatest
      · rw [← h1]; exact bound _ hI
      · exact ⟨_, hI, h1⟩
    rw [← hc] at h2
    omega
  let T : α → Finset X := fun k' => if h : k' ∈ P then (hN k' h).choose else ∅
  have hT : ∀ k' ∈ S, (T k').card ≤ N := by
    intro k' hk'
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.1
  have sub : Y ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hY y hy
    obtain ⟨k', hk', hr⟩ := cover k hk
    refine Finset.mem_biUnion.2 ⟨k', hk', ?_⟩
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.2 k hk hr
  calc Y.card ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ k' ∈ S, (T k').card := Finset.card_biUnion_le
    _ ≤ ∑ h_step_42205 ∈ S, N := Finset.sum_le_sum hT
    _ = N * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem card_sum_eq_of_finset_lem_7 {X : Type} [DecidableEq X] (W : Finset X) (O : X → Finset X) (hO : ∀ y ∈ W, y ∈ O y ∧ O y ⊆ W)
    (hdis : ∀ y ∈ W, ∀ y' ∈ W, O y = O y' ∨ Disjoint (O y) (O y')) :
    ∑ o ∈ W.image O, o.card = W.card := by
  have e : (W.image O).biUnion id = W := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨o, ⟨y', hy', rfl⟩, hy⟩
      exact (hO y' hy').2 hy
    · intro hy
      exact ⟨O y, ⟨y, hy, rfl⟩, (hO y hy).1⟩
  rw [← Finset.card_biUnion]
  · exact congrArg Finset.card e
  · intro o₁ h₁ o₂ h₂ aux_sym_8036
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hdis y₁ hy₁ y₂ hy₂ with h | h
    · exact absurd h aux_sym_8036
    · exact h

end h_step_31076

section h_step_34341
open Matrix

theorem norm_le_of_prime_lem_36 {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_2961)).trans h2

theorem lt_of_prime_lem_2 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] {c β : ℕ} (h : AuxNs149 L (aux_sym_10744 l) c ((l : ℝ) ^ β)) :
    l = 3 → 0 < β := by
  intro hl
  subst hl
  rcases Nat.eq_zero_or_pos β with h0 | h0
  · exfalso
    subst h0
    obtain ⟨hc, h1⟩ := h
    have h_step_29016 : (aux_sym_9261 L ℚ_[3]).det =
        Int.castRingHom ℚ_[3] ((Matrix.of fun i j => (L.c i * L.c j).trace : Matrix (Fin n) (Fin n) ℤ).det) := by
      rw [RingHom.map_det]
      congr 1
    have hd : ‖(aux_sym_9261 L ℚ_[3]).det‖ ≤ 1 := by
      rw [h_step_29016]
      exact Padic.norm_int_le_one _
    have h_step_37899 : ((3 : ℕ) : ℤ) ^ 1 ∣ (((2 * c).factorial : ℕ) : ℤ) := by
      rw [pow_one]
      exact_mod_cast Nat.dvd_factorial (by norm_num) (by omega : 3 ≤ 2 * c)
    have hf := (Padic.norm_int_le_pow_iff_dvd (p := 3) (((2 * c).factorial : ℕ) : ℤ) 1).2 h_step_37899
    have hf' : ‖(((2 * c).factorial : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa using hf
    have aux_sym_6589 : (aux_sym_10744 3).ν (((2 * c).factorial : ℚ_[3]) * (aux_sym_9261 L ℚ_[3]).det) ≤ (3 : ℝ)⁻¹ := by
      show ‖(((2 * c).factorial : ℚ_[3]) * (aux_sym_9261 L ℚ_[3]).det)‖ ≤ (3 : ℝ)⁻¹
      rw [norm_mul]
      calc _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul hf' hd (norm_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have : (1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
      have h_step_48525 : (1 : ℝ) ≤ (aux_sym_10744 3).ν (((2 * c).factorial : ℚ_[3]) * (aux_sym_9261 L ℚ_[3]).det) := by
        simpa using h1
      exact h_step_48525.trans aux_sym_6589
    norm_num at this
  · exact h0

theorem of_matrix_lem_198 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : aux_sym_8736 v r A) (hr : r ≤ r') : aux_sym_8736 v r' A := fun i j => (h i j).trans hr

theorem aux_lem_6349 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {x : aux_sym_3583 n K}
    (h : AuxNs34 v r x) (hr : r ≤ r') : AuxNs34 v r' x := fun i => (h i).trans hr

theorem aux_lem_9312 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x : aux_sym_3583 n K}
    (h : AuxNs34 v r x) : AuxNs34 v r (-x) := fun i => by rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i

theorem aux_lem_2176 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x y : aux_sym_3583 n K}
    (h : AuxNs34 v r x) (h' : AuxNs34 v r y) : AuxNs34 v r (x - y) := by
  rw [sub_eq_add_neg]; exact h.add (aux_lem_9312 h')

theorem of_matrix_lem_361 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {A B : Matrix (Fin n) (Fin n) K}
    (h : aux_sym_8736 v r A) (h' : aux_sym_8736 v r B) : aux_sym_8736 v r (A - B) := fun i => aux_lem_2176 (h i) (h' i)

theorem aux_lem_19656 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} (hr : 0 ≤ r) : AuxNs34 v r (0 : aux_sym_3583 n K) :=
  fun i => by rw [Pi.zero_apply, map_zero]; exact hr

theorem le_of_prime_lem_57 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    aux_sym_10459 L (aux_sym_10744 l) r ≤ aux_sym_10459 L (aux_sym_10744 l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨aux_sym_8407, aux_sym_6691⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, of_matrix_lem_198 a2 h⟩, ⟨aux_sym_8407, of_matrix_lem_198 aux_sym_6691 h⟩⟩⟩

theorem le_of_prime_lem_35 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] (h' : aux_sym_3583 n ℚ_[l]) {r r' : ℝ} (h : |r| ≤ |r'|) :
    aux_sym_7328 L (aux_sym_10744 l) h' r ≤ aux_sym_7328 L (aux_sym_10744 l) h' r' := by
  intro g hg
  obtain ⟨⟨a1, a2⟩, ⟨aux_sym_8407, aux_sym_6691⟩⟩ := (Submonoid.mem_units_iff _ _).1 hg
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x m s p q => ?_⟩, ⟨aux_sym_8407, fun i x m s p q => ?_⟩⟩
  · obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := a2 i x m s p q
    exact ⟨y, aux_sym_2778, y2, aux_lem_6349 h_step_28263 (mul_le_mul_of_nonneg_right h p)⟩
  · obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_sym_6691 i x m s p q
    exact ⟨y, aux_sym_2778, y2, aux_lem_6349 h_step_28263 (mul_le_mul_of_nonneg_right h p)⟩

theorem aux_mem_lem_213 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] {g : aux_sym_5046 n K} {h : aux_sym_3583 n K}
    (hc : g * ad L K h = ad L K h * g) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hw : ∀ j, ∀ y ∈ wt L h j, g *ᵥ y ∈ wt L h j := by
    intro j y hy
    rw [wt, Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  intro x hx
  have : lo L h i ≤ (lo L h i).comap g.mulVecLin := by
    refine iSup₂_le fun j hj => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) (hw j y hy)
  exact this hx

theorem aux_mem_lem_1628 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] {g : aux_sym_5046 n K} (hg : aux_sym_10576 L g) {h : aux_sym_3583 n K}
    (hh : g *ᵥ h = h) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hc : g * ad L K h = ad L K h * g := by
    have := hg h
    rwa [hh] at this
  exact aux_mem_lem_213 L hc i

theorem mem_of_prime_lem_12 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] (h : aux_sym_3583 n ℚ_[l]) (r : ℝ)
    (g : aux_sym_9710 n l) (hG : g ∈ G L ℚ_[l]) (hf : g ∈ aux_decl_371 h) (aux_sym_7635 : aux_sym_8736 (aux_sym_10744 l) 1 g.1) (aux_sym_4725 : aux_sym_8736 (aux_sym_10744 l) 1 (g⁻¹).1) :
    g ∈ aux_sym_7328 L (aux_sym_10744 l) h r := by
  obtain ⟨hH, _⟩ := Subgroup.mem_inf.1 hG
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hH
  obtain ⟨f1, f2⟩ := (Submonoid.mem_units_iff _ _).1 hf
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨aux_sym_7635, fun i x m s p q => ?_⟩, ⟨aux_sym_4725, fun i x m s p q => ?_⟩⟩
  · refine ⟨g.1 *ᵥ x, aux_mem_lem_1628 L h1 f1 i x m, ?_, ?_⟩
    · simpa using aux_sym_7635.aux_sym_317 q zero_le_one p
    · rw [sub_self]; exact aux_lem_19656 (by positivity)
  · refine ⟨(g⁻¹).1 *ᵥ x, aux_mem_lem_1628 L h2 f2 i x m, ?_, ?_⟩
    · simpa using aux_sym_4725.aux_sym_317 q zero_le_one p
    · rw [sub_self]; exact aux_lem_19656 (by positivity)

theorem aux_mem_lem_1233 {n : ℕ} {K : Type} [Field K] {S T : Set (aux_sym_5046 n K)} (hST : T ⊆ S) {g : GL (Fin n) K}
    (hg : g ∈ aux_decl_411 S) : g ∈ aux_decl_411 T := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hg
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST a, Submonoid.centralizer_le hST b⟩

theorem aux_mem_lem_1608 {n : ℕ} {K : Type} [Field K] {p q : aux_sym_5046 n K} {g : GL (Fin n) K}
    (hp : g ∈ aux_decl_411 {p}) (hq : g ∈ aux_decl_411 {q}) : g ∈ aux_decl_411 {p, q} := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hp
  obtain ⟨c, d⟩ := (Submonoid.mem_units_iff _ _).1 hq
  rw [Submonoid.mem_centralizer_iff] at a b c d
  refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩ <;> rw [Submonoid.mem_centralizer_iff] <;> intro z hz <;>
    rcases hz with rfl | rfl
  · exact a _ rfl
  · exact c _ rfl
  · exact b _ rfl
  · exact d _ rfl

theorem mem_of_prime_lem_21 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] {g : aux_sym_9710 n l} (hg : g ∈ aux_sym_5953 L l) :
    g ∈ G L ℚ_[l] ∧ aux_sym_8736 (aux_sym_10744 l) 1 g.1 ∧ aux_sym_8736 (aux_sym_10744 l) 1 (g⁻¹).1 := by
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, _⟩, ⟨aux_sym_8407, _⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact ⟨hG, a1, aux_sym_8407⟩

theorem mem_of_prime_lem_52 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] {r : ℝ} {g : aux_sym_9710 n l} (hg : g ∈ aux_sym_10459 L (aux_sym_10744 l) r) :
    g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hg).1

variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}

theorem aux_le_lem_6159 (d : aux_sym_5268 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) : d.P C ≤ d.K' := by
  have hβ := lt_of_prime_lem_2 L d.ok.1
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  intro g hg
  obtain ⟨h1, h_step_15123⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
  obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
  obtain ⟨hKr, _⟩ := Subgroup.mem_inf.1 h3
  refine Subgroup.mem_inf.2 ⟨le_of_prime_lem_57 L ?_ hKr, le_of_prime_lem_35 L _ ?_ h_step_15123⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact norm_le_of_prime_lem_36 _ fun h => Nat.mul_pos (by omega) (hβ h)
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_2961 (by omega))

theorem aux_le_lem_4365 (d : aux_sym_5268 L l c a β B δ w t) (m : ℕ) (hm : a ≤ m) :
    aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ m)⁻¹ ≤ d.K' := by
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have ha := d.ok.2
  have aux_sym_5026 : |((l : ℝ) ^ m)⁻¹| ≤ |((l : ℝ) ^ a)⁻¹| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_2961 hm)
  intro g hg
  refine Subgroup.mem_inf.2 ⟨le_of_prime_lem_57 L ?_ hg, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact norm_le_of_prime_lem_36 _ fun _ => by omega
  · obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨⟨a1, a2⟩, ⟨aux_sym_8407, aux_sym_6691⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
    refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x aux_sym_4537 s p q => ⟨x, aux_sym_4537, q, ?_⟩⟩, ⟨aux_sym_8407, fun i x aux_sym_4537 s p q => ⟨x, aux_sym_4537, q, ?_⟩⟩⟩
    · have := a2.aux_sym_317 q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact aux_lem_6349 this (mul_le_mul_of_nonneg_right aux_sym_5026 p)
    · have := aux_sym_6691.aux_sym_317 q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact aux_lem_6349 this (mul_le_mul_of_nonneg_right aux_sym_5026 p)

theorem aux_mem_lem_2078 (d : aux_sym_5268 L l c a β B δ w t) (hB : B) (C : ℕ) (k : aux_sym_9710 n l) (aux_sym_9068 : k ∈ aux_sym_5953 L l)
    (h_step_48542 : k ∈ aux_decl_411 {δ.1, w.1}) (h_step_20869 : k ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹) : k ∈ d.P C := by
  obtain ⟨h_step_515, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L aux_sym_9068
  have hd : k ∈ aux_decl_411 {δ.1} := aux_mem_lem_1233 (by simp) h_step_48542
  have hw : k ∈ aux_decl_411 {w.1} := aux_mem_lem_1233 (by simp) h_step_48542
  obtain ⟨_, aux_sym_5848, h_step_26305⟩ := d.ww.2.2 k h_step_515
  obtain ⟨aux_sym_10434, h_step_38343⟩ := Subgroup.mem_inf.1 (aux_sym_5848 hd)
  have he : k ∈ aux_decl_411 {d.e} := h_step_26305 hB (Subgroup.mem_inf.2 ⟨hw, aux_sym_10434⟩)
  have hx : d.x - d.e *ᵥ d.x = 0 := by rw [(d.ty.1.two hB).1, sub_self]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2
    ⟨h_step_20869, aux_mem_lem_1608 he hw⟩, ?_⟩, mem_of_prime_lem_12 L _ _ k h_step_515 aux_sym_10434 aux_sym_7635 aux_sym_4725⟩, mem_of_prime_lem_12 L _ _ k h_step_515 h_step_38343 aux_sym_7635 aux_sym_4725⟩
  rw [hx]
  exact (Submonoid.mem_units_iff _ _).2 ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩

end h_step_34341

section h_step_54450
open Matrix

theorem aux_eq_lem_13332 {n : ℕ} {K : Type} [Field K] {A B : aux_sym_5046 n K} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using h u)

theorem aux_eq_lem_16553 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] (x y : aux_sym_3583 n K) :
    ad L K (x - y) = ad L K x - ad L K y := by
  simp only [ad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem aux_eq_zero_lem_1949 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] : ad L K (0 : aux_sym_3583 n K) = 0 := by
  simp [ad]

theorem aux_eq_lem_14226 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] {z : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) (y : aux_sym_3583 n K) :
    ad L K (z *ᵥ y) = z * ad L K y := by
  apply aux_eq_lem_13332
  intro u
  calc ad L K (z *ᵥ y) *ᵥ u = -(ad L K u *ᵥ (z *ᵥ y)) := aux_sym_6671.L.aux_eq_lem_10312 (L := L) _ _
    _ = -((ad L K u * z) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = -((z * ad L K u) *ᵥ y) := by rw [hz u]
    _ = -(z *ᵥ (ad L K u *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
    _ = -(z *ᵥ (-(ad L K y *ᵥ u))) := by rw [aux_sym_6671.L.aux_eq_lem_10312 (L := L) u y]
    _ = (z * ad L K y) *ᵥ u := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem of_prime_lem_11 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] (h : aux_sym_3583 n ℚ_[l]) {i : ℤ} (hi : i < 0) :
    Disjoint (wt L h 0) (lo L h i) := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L ℚ_[l] h).mulVecLin
  have d0 := ind.disjoint_biSup (x := (0 : ℚ_[l])) (y := {μ | μ ≠ 0}) (by simp)
  have e0 : wt L h 0 = Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin (0 : ℚ_[l]) := by
    simp [wt]
  rw [e0]
  refine d0.mono_right (iSup₂_le fun j hj => ?_)
  have hj0 : ((j : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℚ_[l] | μ ≠ 0}) => Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin μ) _ hj0

theorem aux_eq_lem_14628 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K)
    {z : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) : g.1 * z = z * g.1 ∧ (g⁻¹).1 * z = z * (g⁻¹).1 := by
  obtain ⟨_, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hc
  rw [Submonoid.mem_centralizer_iff] at a b
  exact ⟨(a z hz).symm, (b z hz).symm⟩

variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}

theorem aux_eq_zero_lem_867 (d : aux_sym_5268 L l c a β B δ w t) :
    ad L ℚ_[l] d.x * (1 - d.e₁) = 0 ∧ ad L ℚ_[l] d.h' * d.e₁ = 0 ∧ d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := by
  obtain ⟨ce, aux_sym_2758, _, ex, aux_sym_8600⟩ := d.cut
  have c1 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
    conv_lhs => rw [← ex]
    exact aux_eq_lem_14226 L ce _
  have c2 : d.e₁ * ad L ℚ_[l] d.h' = 0 := by
    rw [← aux_eq_lem_14226 L ce, aux_sym_8600, aux_eq_zero_lem_1949]
  refine ⟨?_, ?_, ce _⟩
  · rw [c1, ce, mul_assoc, mul_sub, mul_one, aux_sym_2758, sub_self, mul_zero]
  · rw [← ce, c2]

theorem aux_eq_lem_6093 (d : aux_sym_5268 L l c a β B δ w t) (hB : B) :
    t.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (t⁻¹).1 * (1 - d.e₁) = 1 - d.e₁ := by
  have h1 : t.1 * (1 - d.e₁) = 1 - d.e₁ := by
    apply aux_eq_lem_13332
    intro u
    rw [← Matrix.mulVec_mulVec, show (t : aux_sym_5046 n ℚ_[l]) = d.t₀.1 from congrArg Units.val (d.tt.2.1 hB)]
    have hw : (1 - d.e₁) *ᵥ u ∈ wt L d.x 0 := by
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, (aux_eq_zero_lem_867 d).1, Matrix.zero_mulVec]
    rw [d.tt.2.2 0 _ hw]
    simp
  refine ⟨h1, ?_⟩
  calc (t⁻¹).1 * (1 - d.e₁) = (t⁻¹).1 * (t.1 * (1 - d.e₁)) := by rw [h1]
    _ = 1 - d.e₁ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem aux_le_lem_8889 (d : aux_sym_5268 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) (q p : aux_sym_5046 n ℚ_[l])
    (hpe : p * d.e₁ = d.e₁ * p) (hpq : p * (1 - d.e₁) = q * (1 - d.e₁)) (hp1 : aux_sym_8736 (aux_sym_10744 l) 1 p)
    (hq : ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → AuxNs34 (aux_sym_10744 l) s x →
      ∃ y ∈ lo L d.h' i, AuxNs34 (aux_sym_10744 l) s y ∧ AuxNs34 (aux_sym_10744 l) (|((l : ℝ) ^ (a + C * β))⁻¹| * s) (q *ᵥ x - y)) :
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → AuxNs34 (aux_sym_10744 l) s x →
      ∃ y ∈ lo L d.h' i, AuxNs34 (aux_sym_10744 l) s y ∧ AuxNs34 (aux_sym_10744 l) (|((l : ℝ) ^ a)⁻¹| * s) (p *ᵥ x - y) := by
  intro i x hx s hs hxs
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  obtain ⟨_, h_step_7973, ce⟩ := aux_eq_zero_lem_867 d
  have aux_sym_10280 : aux_sym_8736 (aux_sym_10744 l) ((l : ℝ) ^ β) (1 - d.e₁) := of_matrix_lem_361 (of_matrix_lem_198 aux_lem_25994 (one_le_pow₀ aux_sym_2961)) d.aux_sym_2926.2.2.1
  have c1 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hx₁ : (1 - d.e₁) *ᵥ x ∈ lo L d.h' i := aux_mem_lem_213 L c1 i x hx
  have h_step_55670 : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β * s) ((1 - d.e₁) *ᵥ x) := aux_sym_10280.aux_sym_317 hxs (by positivity) hs
  obtain ⟨y₁, hy₁, _, h_step_7939⟩ := hq i _ hx₁ _ (by positivity) h_step_55670
  have key : |((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s) ≤ ((l : ℝ) ^ a)⁻¹ * s := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [pow_add, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ aux_sym_2961 (by nlinarith)
  have hq₁ : q *ᵥ ((1 - d.e₁) *ᵥ x) = p *ᵥ x - d.e₁ *ᵥ (p *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hpq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpe]
  refine ⟨p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁), ?_, ?_, ?_⟩
  · have e : p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁) = d.e₁ *ᵥ (p *ᵥ x) + y₁ := by
      rw [hq₁]; abel
    rw [e]
    refine add_mem ?_ hy₁
    have aux_sym_6643 : ∀ z, d.e₁ *ᵥ z ∈ wt L d.h' 0 := by
      intro z
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, h_step_7973, Matrix.zero_mulVec]
    by_cases hi : 0 ≤ i
    · exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L d.h' j) 0 hi) (aux_sym_6643 _)
    · have m1 : d.e₁ *ᵥ x ∈ lo L d.h' i := aux_mem_lem_213 L ce i x hx
      have h0 : d.e₁ *ᵥ x = 0 :=
        (Submodule.disjoint_def.1 (of_prime_lem_11 L d.h' (by omega : i < 0))) _ (aux_sym_6643 x) m1
      have : d.e₁ *ᵥ (p *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hpe, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [this]
      exact zero_mem _
  · refine aux_lem_2176 (by simpa using hp1.aux_sym_317 hxs zero_le_one hs) (aux_lem_6349 h_step_7939 (key.trans ?_))
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_2961))
  · rw [sub_sub_cancel]
    refine aux_lem_6349 h_step_7939 (key.trans ?_)
    rw [abs_of_nonneg (by positivity)]

theorem aux_mem_lem_269 (d : aux_sym_5268 L l c a β B δ w t) (hB : B) (C : ℕ) (hC : 1 ≤ C) (q : aux_sym_9710 n l) (hq : q ∈ d.P C)
    (h3 : t⁻¹ * q * t ∈ aux_sym_5953 L l) : t⁻¹ * q * t ∈ d.K' := by
  obtain ⟨h_step_7780, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L h3
  have h_step_25335 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 d.tt.1).1
  obtain ⟨h1, h_step_19372⟩ := Subgroup.mem_inf.1 hq
  have h_step_4172 : q ∈ G L ℚ_[l] := by
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h_step_54981, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨h4, _⟩ := Subgroup.mem_inf.1 h_step_54981
    exact mem_of_prime_lem_52 L h4
  obtain ⟨⟨_, aux_sym_1492⟩, ⟨_, aux_sym_4257⟩⟩ := (Submonoid.mem_units_iff _ _).1 h_step_19372
  obtain ⟨h_step_22985, h_step_15940⟩ := aux_eq_lem_6093 d hB
  obtain ⟨h_step_22277, h_step_43261⟩ := aux_eq_lem_14628 L h_step_4172 d.cut.1
  obtain ⟨h_step_14747, aux_sym_2289⟩ := aux_eq_lem_14628 L h_step_7780 d.cut.1
  have aux_sym_1126 : ∀ M : aux_sym_5046 n ℚ_[l], M * d.e₁ = d.e₁ * M → M * (1 - d.e₁) = (1 - d.e₁) * M := by
    intro M hM
    rw [mul_sub, sub_mul, mul_one, one_mul, hM]
  refine Subgroup.mem_inf.2 ⟨h3, (Submonoid.mem_units_iff _ _).2 ⟨⟨aux_sym_7635, ?_⟩, ⟨aux_sym_4725, ?_⟩⟩⟩
  · refine aux_le_lem_8889 d C hC q.1 _ h_step_14747 ?_ aux_sym_7635 aux_sym_1492
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_step_22985, mul_assoc, aux_sym_1126 _ h_step_22277, ← mul_assoc, h_step_15940]
  · have e : (t⁻¹ * q * t)⁻¹ = t⁻¹ * q⁻¹ * t := by group
    rw [e] at aux_sym_4725 aux_sym_2289 ⊢
    refine aux_le_lem_8889 d C hC (q⁻¹).1 _ aux_sym_2289 ?_ aux_sym_4725 aux_sym_4257
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_step_22985, mul_assoc, aux_sym_1126 _ h_step_43261, ← mul_assoc, h_step_15940]

end h_step_54450

section h_step_8493
open Matrix

theorem of_prime_norm_lem_2 {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime] (x : aux_sym_3583 n ℚ_[l]) (hx : aux_sym_9732 L 2 x)
    (M : aux_sym_5046 n ℚ_[l]) (lam : ℤ → ℚ_[l]) (hM : ∀ i, ∀ y ∈ wt L x i, M *ᵥ y = lam i • y)
    (π : ℤ → aux_sym_5046 n ℚ_[l])
    (hπ : ∀ i j, ∀ y ∈ wt L x j, (j ∈ ({i} : Set ℤ) → π i *ᵥ y = y) ∧ (j ∉ ({i} : Set ℤ) → π i *ᵥ y = 0))
    (R B₀ : ℝ) (hR : ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ‖lam i‖ ≤ R) (hB : ∀ i, aux_sym_8736 (aux_sym_10744 l) B₀ (π i))
    (h_step_12408 : 0 ≤ R) (hB0 : 0 ≤ B₀) : aux_sym_8736 (aux_sym_10744 l) (R * B₀) M := by
  have hx' : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x i) = ⊤ := hx
  let T : aux_sym_5046 n ℚ_[l] := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i
  have hT : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∀ y ∈ wt L x j, T *ᵥ y = lam j • y := by
    intro j hj y hy
    simp only [T, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_eq_single j]
    · rw [(hπ j j y hy).1 rfl]
    · intro i _ hij
      rw [(hπ i j y hy).2 (by simpa using fun h => hij h.symm), smul_zero]
    · intro hj'
      exfalso
      apply hj'
      simp only [Set.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      push_cast at hj
      omega
  have key : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x j ≤ LinearMap.ker (M.mulVecLin - T.mulVecLin) := by
    intro j hj y hy
    simp [LinearMap.mem_ker, hM j y hy, hT j hj y hy]
  have hle := iSup₂_le key
  rw [hx'] at hle
  have aux_sym_3246 : M = T := aux_eq_lem_13332 fun y => by
    have := hle (Submodule.mem_top (x := y))
    simpa [LinearMap.mem_ker, sub_eq_zero] using this
  rw [aux_sym_3246]
  intro p q
  show (aux_sym_10744 l).ν ((∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i) p q) ≤ R * B₀
  rw [Matrix.sum_apply]
  refine aux_le_lem_93 _ (mul_nonneg h_step_12408 hB0) fun i hi => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact mul_le_mul (hR i h1 h2) (hB i p q) (AbsoluteValue.nonneg _ _) h_step_12408

theorem aux_eq_lem_5600 {n : ℕ} {K : Type} [Field K] {M : GL (Fin n) K} {y : aux_sym_3583 n K} {lam : K} (aux_sym_6910 : lam ≠ 0)
    (h : M.1 *ᵥ y = lam • y) : (M⁻¹).1 *ᵥ y = lam⁻¹ • y := by
  have e : (M⁻¹).1 *ᵥ (M.1 *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc (M⁻¹).1 *ᵥ y = lam⁻¹ • (lam • ((M⁻¹).1 *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ aux_sym_6910, one_smul]
    _ = lam⁻¹ • y := by rw [e]

theorem prime_exists_lem (h_step_25191 : auxDef_9884) (c : ℕ) : ∃ aux_sym_7491 : ℕ, ∀ (n : ℕ) (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : aux_sym_9710 n l) (d : aux_sym_5268 L l c a β B δ w t), B → aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ (2 * a + aux_sym_7491 * β)) t := by
  obtain ⟨aux_sym_7491, hG⟩ := h_step_25191 c
  refine ⟨aux_sym_7491, fun n L l _ a β B δ w t d hB => ?_⟩
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have aux_sym_514 : 2 ≤ c := by have := d.ok.1.1; omega
  have h_step_26577 := hG n L ℚ_[l] (aux_sym_10744 l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : aux_sym_9732 L 2 d.x := d.ty.1.aux_sym_1289.2.1
  have hxc : aux_sym_9732 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) d.x := d.aux_sym_2926.1 d.x (by simp)
  choose π _ h_step_24217 hπ using fun i : ℤ => h_step_26577 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ aux_sym_7491 := by positivity
  have h_step_12408 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + aux_sym_7491 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ aux_sym_7491 := by
    rw [← pow_mul, ← pow_add, mul_comm β aux_sym_7491]
  rw [d.tt.2.1 hB, e2]
  refine ⟨of_prime_norm_lem_2 L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_step_24217 h_step_12408 hB0,
    of_prime_norm_lem_2 L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_step_24217 h_step_12408 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ aux_sym_2961 (by push_cast; nlinarith)
  · intro i y hy
    exact aux_eq_lem_5600 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ aux_sym_2961 (by push_cast; nlinarith)

end h_step_8493

section h_step_8260
open Matrix

theorem mem_of_submodule_lem_38 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K) {c : ℕ}
    {V : Submodule K (aux_sym_3583 n K)} {h : aux_sym_3583 n K} {r : ℝ} {u : GL (Fin n) K} (hu : aux_sym_3254 L v c V h r u) : u ∈ aux_sym_9965 L K := by
  obtain ⟨s, _, rfl, hs⟩ := hu
  refine (aux_sym_9965 L K).list_prod_mem fun g hg => Subgroup.subset_closure ?_
  obtain ⟨y, _, _, hy⟩ := hs g hg
  exact ⟨y, hy⟩

theorem aux_mem_lem_1170 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K]
    (hE : ∀ y g (k : GL (Fin n) K), aux_sym_2678 L y g → aux_sym_10576 L k.1 → aux_sym_2678 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (m : GL (Fin n) K) (hm : aux_sym_10576 L m.1) : ∀ g ∈ aux_sym_9965 L K, m * g * m⁻¹ ∈ aux_sym_9965 L K := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hx
    exact Subgroup.subset_closure ⟨_, hE y x m hy hm⟩
  | one => simp only [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem aux_lem_15267 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) : aux_sym_10576 L g.1 :=
  ((Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hg).1).1

end h_step_8260

section h_step_17698
variable {Γ : Type} [Group Γ]

theorem eq_of_subgroup_lem_22 (A AuxStruct50 L : Subgroup Γ) (hL : L ≤ A) : (A ⊓ AuxStruct50).relIndex L = AuxStruct50.relIndex L := by
  rw [← Subgroup.relIndex_inf_mul_relIndex A AuxStruct50 L, Subgroup.relIndex_eq_one.2 (inf_le_right.trans hL), one_mul]

theorem iff_of_subgroup_lem {X : Type} [MulAction Γ X] (Q : Subgroup Γ) {y z : X} (h : z ∈ subgroupDef_38 Q y) :
    ∀ w, w ∈ subgroupDef_38 Q z ↔ w ∈ subgroupDef_38 Q y := by
  obtain ⟨q, hq, rfl⟩ := h
  intro w
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q, Q.mul_mem hq' hq, by rw [mul_smul]⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by rw [mul_smul, inv_smul_smul]⟩

theorem mem_of_subgroup_lem_15 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (y : X) : y ∈ subgroupDef_38 Q y :=
  ⟨1, Q.one_mem, one_smul _ _⟩

theorem finset_card_le_of_subgroup_lem_2 (H aux_sym_5953 aux_sym_4529 h_step_38464 P h_step_47209 : Subgroup Γ) (t : Γ) (aux_sym_8606 : Γ → Prop) (R : Γ → Γ → Prop)
    (A aux_sym_7322 aux_sym_4453 aux_sym_7669 aux_sym_10678 : ℕ) (hA : 0 < A)
    (hHK : H ≤ aux_sym_5953) (h_step_31056 : P ≤ H) (h_step_22590 : t ∈ aux_sym_4529) (h_step_51392 : h_step_38464 ≤ aux_sym_5953) (h_step_22306 : h_step_38464 ≤ aux_sym_4529)
    (h_step_4572 : ∀ g ∈ aux_sym_5953, g ∈ aux_sym_4529 → g ∈ h_step_38464)
    (h_step_31253 : ∀ k ∈ P, ∃ m ∈ h_step_38464, ∃ u, aux_sym_8606 u ∧ (m * u * t)⁻¹ * (k * t) ∈ H)
    (hgu : ∀ u, aux_sym_8606 u → u ∈ h_step_47209) (hconj : ∀ m ∈ h_step_38464, ∀ g ∈ h_step_47209, m * g * m⁻¹ ∈ h_step_47209)
    (h_step_35695 : ∀ u, aux_sym_8606 u →
      A ≤ aux_sym_7322 * aux_sym_5953.relIndex (aux_sym_4529 ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ∧
      (h_step_38464.map (MulAut.conj t).toMonoidHom).relIndex (aux_sym_4529 ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ≤ aux_sym_4453)
    (h_step_49443 : ∀ S : Subgroup Γ, S ≤ aux_sym_4529 → h_step_38464.relIndex S ≠ 0 → S.relIndex h_step_38464 ≠ 0 →
      S.relIndex (h_step_38464.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_step_38464.map (MulAut.conj t).toMonoidHom) * h_step_38464.relIndex S =
        S.relIndex h_step_38464 * (h_step_38464.map (MulAut.conj t).toMonoidHom).relIndex S)
    (Y : Finset (Γ ⧸ H)) (hY : ∀ y, y ∈ Y ↔ ∃ k ∈ P, ((k * t : Γ) : Γ ⧸ H) = y)
    (aux_sym_9858 : Finset Γ) (h_step_16827 : aux_sym_9858.card ≤ aux_sym_7669) (h_step_6837 : ∀ a ∈ aux_sym_9858, a ∈ h_step_38464) (h_step_12716 : ∀ m ∈ h_step_38464, ∃ a ∈ aux_sym_9858, a⁻¹ * m ∈ P)
    (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, ((k * t : Γ) : Γ ⧸ H) = ((k' * t : Γ) : Γ ⧸ H) → R k k')
    (hN1 : ∀ k' ∈ P, ∃ T : Finset (Γ ⧸ H), T.card ≤ aux_sym_10678 ∧ ∀ k ∈ P, R k k' → ((k * t : Γ) : Γ ⧸ H) ∈ T)
    (aux_sym_2720 : ∀ k ∈ P, ∃ g ∈ h_step_47209, t⁻¹ * g * k * t ∈ H) :
    ∃ V : Finset (Γ ⧸ H), ∃ S : Finset Γ, (∀ k ∈ h_step_38464, ∀ o ∈ V, k • o ∈ V) ∧
      (∀ k ∈ P, ∃ z ∈ aux_sym_4529, ((z⁻¹ * k * t : Γ) : Γ ⧸ H) ∈ V ∧ ∃ g ∈ h_step_47209, z⁻¹ * g * k * t ∈ aux_sym_5953) ∧
      (∀ k ∈ S, k ∈ P ∧ (∃ g ∈ h_step_47209, t⁻¹ * g * k * t ∈ H) ∧ ∀ k' ∈ S, R k k' → k = k') ∧
      V.card * A ≤ aux_sym_7322 * aux_sym_4453 * aux_sym_7669 * aux_sym_10678 * S.card := by
  classical
  obtain ⟨S, hSP, h_step_18136, h_step_2905⟩ := finset_card_le_lem_47 (P : Set Γ) Y (fun k => ((k * t : Γ) : Γ ⧸ H))
    (fun k hk => (hY _).2 ⟨k, hk, rfl⟩) R hrefl hsymm hsep aux_sym_10678 hN1 (fun y hy => (hY y).1 hy)
  let W : Finset (Γ ⧸ H) := (aux_sym_9858 ×ˢ Y).image (fun p => p.1 • p.2)
  have h_step_16388 : W.card ≤ aux_sym_7669 * Y.card := by
    calc W.card ≤ (aux_sym_9858 ×ˢ Y).card := Finset.card_image_le
      _ = aux_sym_9858.card * Y.card := Finset.card_product _ _
      _ ≤ aux_sym_7669 * Y.card := Nat.mul_le_mul_right _ h_step_16827
  have h_step_54225 : ∀ m ∈ h_step_38464, ∀ y ∈ W, m • y ∈ W := by
    intro m hm y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, rfl⟩ := (hY y₀).1 hy₀
    obtain ⟨a', ha', hp'⟩ := h_step_12716 (m * a) (h_step_38464.mul_mem hm (h_step_6837 a ha))
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * (m * a) * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * (m * a) * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  have hYW : ∀ y ∈ Y, y ∈ W := by
    intro y hy
    obtain ⟨a', ha', hp'⟩ := h_step_12716 1 h_step_38464.one_mem
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * 1 * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * 1 * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  let aux_sym_3631 : Γ ⧸ H → Finset (Γ ⧸ H) := fun y => W.filter (· ∈ subgroupDef_38 h_step_38464 y)
  have h_step_54647 : ∀ y ∈ W, (aux_sym_3631 y : Set (Γ ⧸ H)) = subgroupDef_38 h_step_38464 y := by
    intro y hy
    ext z
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨q, hq, rfl⟩ := h
      exact h_step_54225 q hq y hy
  have h_step_50075 : ∀ y ∈ W, (aux_sym_3631 y).card = (MulAction.stabilizer Γ y).relIndex h_step_38464 := by
    intro y hy
    rw [← eq_of_subgroup_lem_7, ← h_step_54647 y hy, Set.ncard_coe_finset]
  have h_step_44871 : ∀ y ∈ W, y ∈ aux_sym_3631 y ∧ aux_sym_3631 y ⊆ W := fun y hy =>
    ⟨Finset.mem_filter.2 ⟨hy, mem_of_subgroup_lem_15 h_step_38464 y⟩, Finset.filter_subset _ _⟩
  have h_step_3442 : ∀ y z, z ∈ subgroupDef_38 h_step_38464 y → aux_sym_3631 z = aux_sym_3631 y := by
    intro y z h
    ext w
    simp only [aux_sym_3631, Finset.mem_filter, iff_of_subgroup_lem h_step_38464 h w]
  have h_step_44578 : ∀ y ∈ W, ∀ y' ∈ W, aux_sym_3631 y = aux_sym_3631 y' ∨ Disjoint (aux_sym_3631 y) (aux_sym_3631 y') := by
    intro y _ y' _
    by_cases h : ∃ z, z ∈ aux_sym_3631 y ∧ z ∈ aux_sym_3631 y'
    · obtain ⟨z, h1, h2⟩ := h
      left
      rw [← h_step_3442 y z (Finset.mem_filter.1 h1).2, ← h_step_3442 y' z (Finset.mem_filter.1 h2).2]
    · right
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact h ⟨z, h1, h2⟩
  have hsum := card_sum_eq_of_finset_lem_7 W aux_sym_3631 h_step_44871 h_step_44578
  have hY' : ∀ y ∈ Y, ∃ m ∈ h_step_38464, ∃ u, aux_sym_8606 u ∧ ((m * u * t : Γ) : Γ ⧸ H) = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    obtain ⟨m, hm, u, hu, h_step_53620⟩ := h_step_31253 k hk
    exact ⟨m, hm, u, hu, QuotientGroup.eq.2 h_step_53620⟩
  choose! Mf hMf aux_sym_10328 hUf hMU using hY'
  let rep : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => if h : ∃ y ∈ Y, y ∈ o then h.choose else ((1 : Γ) : Γ ⧸ H)
  have hrep : ∀ y ∈ W, (∃ y₀ ∈ Y, y₀ ∈ aux_sym_3631 y) → rep (aux_sym_3631 y) ∈ Y ∧ rep (aux_sym_3631 y) ∈ aux_sym_3631 y := by
    intro y _ h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have h_step_28184 : ∀ y ∈ W, ∃ y₀ ∈ Y, y₀ ∈ aux_sym_3631 y := by
    intro y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    refine ⟨y₀, hy₀, Finset.mem_filter.2 ⟨hYW y₀ hy₀, a⁻¹, h_step_38464.inv_mem (h_step_6837 a ha), ?_⟩⟩
    simp only [smul_smul, inv_mul_cancel, one_smul]
  let pt : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => ((t⁻¹ * aux_sym_10328 (rep o) * t : Γ) : Γ ⧸ H)
  let Op : Finset (Γ ⧸ H) → Finset (Γ ⧸ H) := fun o =>
    if h : (subgroupDef_38 h_step_38464 (pt o)).Finite then h.toFinset else ∅
  set K₂ := h_step_38464.map (MulAut.conj t).toMonoidHom with h_step_28477
  have h_step_52946 : K₂ ≤ aux_sym_4529 := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact aux_sym_4529.mul_mem (aux_sym_4529.mul_mem h_step_22590 (h_step_22306 hy)) (aux_sym_4529.inv_mem h_step_22590)
  have h_step_9405 : ∀ y ∈ W, (Op (aux_sym_3631 y)).card * A ≤ aux_sym_7322 * aux_sym_4453 * (aux_sym_3631 y).card ∧
      pt (aux_sym_3631 y) ∈ subgroupDef_38 h_step_38464 (pt (aux_sym_3631 y)) ∧ (Op (aux_sym_3631 y) : Set (Γ ⧸ H)) = subgroupDef_38 h_step_38464 (pt (aux_sym_3631 y)) := by
    intro y hy
    obtain ⟨h_step_13430, h_step_16397⟩ := hrep y hy (h_step_28184 y hy)
    set y₀ := rep (aux_sym_3631 y) with hy₀
    set u := aux_sym_10328 y₀
    have h_step_52168 : aux_sym_8606 u := hUf y₀ h_step_13430
    set y' : Γ ⧸ H := ((u * t : Γ) : Γ ⧸ H)
    have h_step_30476 : y₀ = Mf y₀ • y' := by
      calc y₀ = ((Mf y₀ * u * t : Γ) : Γ ⧸ H) := (hMU y₀ h_step_13430).symm
        _ = Mf y₀ • y' := by simp only [y', MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have h_step_16234 : y' ∈ subgroupDef_38 h_step_38464 y := by
      have h1 : y' ∈ subgroupDef_38 h_step_38464 y₀ :=
        ⟨(Mf y₀)⁻¹, h_step_38464.inv_mem (hMf y₀ h_step_13430), (congrArg (fun z => (Mf y₀)⁻¹ • z) h_step_30476).trans (inv_smul_smul _ _)⟩
      exact (iff_of_subgroup_lem h_step_38464 (Finset.mem_filter.1 h_step_16397).2 y').1 h1
    have h_step_50158 : (aux_sym_3631 y).card = (MulAction.stabilizer Γ y').relIndex h_step_38464 := by
      rw [h_step_50075 y hy, ← eq_of_subgroup_lem_7, ← eq_of_subgroup_lem_7]
      congr 1
      ext w
      exact (iff_of_subgroup_lem h_step_38464 h_step_16234 w).symm
    set S : Subgroup Γ := aux_sym_4529 ⊓ MulAction.stabilizer Γ y' with h_step_38171
    have h_step_18485 : S ≤ aux_sym_4529 := inf_le_left
    obtain ⟨h_step_28653, h_step_12117⟩ := h_step_35695 u h_step_52168
    have aux_sym_7858 : aux_sym_5953.relIndex S = h_step_38464.relIndex S := by
      have e1 : aux_sym_5953 ⊓ S = h_step_38464 ⊓ S := by
        ext g
        simp only [Subgroup.mem_inf]
        exact ⟨fun h => ⟨h_step_4572 g h.1 (h_step_18485 h.2), h.2⟩, fun h => ⟨h_step_51392 h.1, h.2⟩⟩
      rw [← Subgroup.inf_relIndex_right aux_sym_5953 S, ← Subgroup.inf_relIndex_right h_step_38464 S, e1]
    have hSK : h_step_38464.relIndex S ≠ 0 := by
      intro h0
      rw [aux_sym_7858, h0, mul_zero] at h_step_28653
      omega
    have h_step_46499 : S.relIndex h_step_38464 ≠ 0 := by
      rw [eq_of_subgroup_lem_22 aux_sym_4529 _ h_step_38464 h_step_22306, ← h_step_50158]
      exact Finset.card_ne_zero.2 ⟨y, (h_step_44871 y hy).1⟩
    obtain ⟨hm1, aux_sym_3668⟩ := h_step_49443 S h_step_18485 hSK h_step_46499
    have aux_sym_2202 : pt (aux_sym_3631 y) = t⁻¹ • y' := by
      show ((t⁻¹ * u * t : Γ) : Γ ⧸ H) = t⁻¹ • ((u * t : Γ) : Γ ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hstab : (MulAction.stabilizer Γ (pt (aux_sym_3631 y))).relIndex h_step_38464 = S.relIndex K₂ := by
      have aux_sym_8526 : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t⁻¹).toMonoidHom = MonoidHom.id Γ := by
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      rw [aux_sym_2202, MulAction.stabilizer_smul_eq_stabilizer_map_conj, h_step_38171, eq_of_subgroup_lem_22 aux_sym_4529 _ K₂ h_step_52946,
        ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj t).toMonoidHom) _ h_step_38464 (MulAut.conj t).injective, Subgroup.map_map, aux_sym_8526,
        Subgroup.map_id]
    have hfin : (subgroupDef_38 h_step_38464 (pt (aux_sym_3631 y))).Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [eq_of_subgroup_lem_7, hstab]
      exact hm1
    have h_step_7839 : (Op (aux_sym_3631 y) : Set (Γ ⧸ H)) = subgroupDef_38 h_step_38464 (pt (aux_sym_3631 y)) := by
      simp only [Op, dif_pos hfin, Set.Finite.coe_toFinset]
    have h_step_30807 : (Op (aux_sym_3631 y)).card = S.relIndex K₂ := by
      rw [← hstab, ← eq_of_subgroup_lem_7, ← h_step_7839, Set.ncard_coe_finset]
    refine ⟨?_, mem_of_subgroup_lem_15 h_step_38464 _, h_step_7839⟩
    rw [h_step_30807, h_step_50158, ← eq_of_subgroup_lem_22 aux_sym_4529 _ h_step_38464 h_step_22306]
    have aux_sym_4104 : K₂.relIndex S ≤ aux_sym_4453 := h_step_12117
    calc S.relIndex K₂ * A ≤ S.relIndex K₂ * (aux_sym_7322 * h_step_38464.relIndex S) := by
          rw [← aux_sym_7858]; exact Nat.mul_le_mul_left _ h_step_28653
      _ = aux_sym_7322 * (S.relIndex K₂ * h_step_38464.relIndex S) := by ring
      _ = aux_sym_7322 * (S.relIndex h_step_38464 * K₂.relIndex S) := by rw [aux_sym_3668]
      _ ≤ aux_sym_7322 * (S.relIndex h_step_38464 * aux_sym_4453) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ aux_sym_4104)
      _ = aux_sym_7322 * aux_sym_4453 * S.relIndex h_step_38464 := by ring
  let V : Finset (Γ ⧸ H) := (W.image aux_sym_3631).biUnion Op
  refine ⟨V, S, ?_, ?_, ?_, ?_⟩
  · intro k hk o ho
    obtain ⟨o', ho', h_step_49727⟩ := Finset.mem_biUnion.1 ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    refine Finset.mem_biUnion.2 ⟨aux_sym_3631 y, ho', ?_⟩
    have hO := (h_step_9405 y hy).2.2
    have h1 : o ∈ subgroupDef_38 h_step_38464 (pt (aux_sym_3631 y)) := by rw [← hO]; exact h_step_49727
    have h2 : k • o ∈ subgroupDef_38 h_step_38464 (pt (aux_sym_3631 y)) := by
      obtain ⟨q, hq, rfl⟩ := h1
      exact ⟨k * q, h_step_38464.mul_mem hk hq, mul_smul _ _ _⟩
    rw [← Finset.mem_coe, hO]
    exact h2
  · intro k hk
    have h_step_17675 : ((k * t : Γ) : Γ ⧸ H) ∈ Y := (hY _).2 ⟨k, hk, rfl⟩
    set y : Γ ⧸ H := ((k * t : Γ) : Γ ⧸ H)
    have hy : y ∈ W := hYW y h_step_17675
    obtain ⟨h_step_13430, h_step_16397⟩ := hrep y hy (h_step_28184 y hy)
    set y₀ := rep (aux_sym_3631 y) with hy₀
    obtain ⟨a, ha, hay⟩ := (Finset.mem_filter.1 h_step_16397).2
    have hM := hMf y₀ h_step_13430
    have hU := hUf y₀ h_step_13430
    have h_step_43551 := hMU y₀ h_step_13430
    set m := a⁻¹ * Mf y₀
    have hm : m ∈ h_step_38464 := h_step_38464.mul_mem (h_step_38464.inv_mem ha) hM
    have aux_sym_7550 : ((k * t : Γ) : Γ ⧸ H) = ((m * aux_sym_10328 y₀ * t : Γ) : Γ ⧸ H) := by
      have : y = a⁻¹ • y₀ := by rw [← hay, inv_smul_smul]
      calc ((k * t : Γ) : Γ ⧸ H) = a⁻¹ • y₀ := this
        _ = a⁻¹ • ((Mf y₀ * aux_sym_10328 y₀ * t : Γ) : Γ ⧸ H) := by rw [h_step_43551]
        _ = ((m * aux_sym_10328 y₀ * t : Γ) : Γ ⧸ H) := by simp only [m, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hH : (m * aux_sym_10328 y₀ * t)⁻¹ * (k * t) ∈ H := QuotientGroup.eq.1 aux_sym_7550.symm
    refine ⟨m * t, aux_sym_4529.mul_mem (h_step_22306 hm) h_step_22590, ?_, m * (aux_sym_10328 y₀)⁻¹ * m⁻¹, hconj m hm _ (h_step_47209.inv_mem (hgu _ hU)), ?_⟩
    · refine Finset.mem_biUnion.2 ⟨aux_sym_3631 y, Finset.mem_image.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.mem_coe, (h_step_9405 y hy).2.2]
      have e : (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = pt (aux_sym_3631 y) := by
        show (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = ((t⁻¹ * aux_sym_10328 y₀ * t : Γ) : Γ ⧸ H)
        apply QuotientGroup.eq.2
        have : ((m * t)⁻¹ * k * t)⁻¹ * (t⁻¹ * aux_sym_10328 y₀ * t) = ((m * aux_sym_10328 y₀ * t)⁻¹ * (k * t))⁻¹ := by group
        rw [this]
        exact H.inv_mem hH
      rw [e]
      exact (h_step_9405 y hy).2.1
    · have : (m * t)⁻¹ * (m * (aux_sym_10328 y₀)⁻¹ * m⁻¹) * k * t = (m * aux_sym_10328 y₀ * t)⁻¹ * (k * t) := by group
      rw [this]
      exact hHK hH
  · intro k hk
    exact ⟨hSP k hk, aux_sym_2720 k (hSP k hk), fun k' hk' hr => h_step_18136 k hk k' hk' hr⟩
  · calc V.card * A ≤ (∑ o ∈ W.image aux_sym_3631, (Op o).card) * A :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ o ∈ W.image aux_sym_3631, (Op o).card * A := Finset.sum_mul _ _ _
      _ ≤ ∑ o ∈ W.image aux_sym_3631, aux_sym_7322 * aux_sym_4453 * o.card := by
          refine Finset.sum_le_sum fun o ho => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact (h_step_9405 y hy).1
      _ = aux_sym_7322 * aux_sym_4453 * W.card := by rw [← Finset.mul_sum, hsum]
      _ ≤ aux_sym_7322 * aux_sym_4453 * (aux_sym_7669 * Y.card) := Nat.mul_le_mul_left _ h_step_16388
      _ ≤ aux_sym_7322 * aux_sym_4453 * (aux_sym_7669 * (aux_sym_10678 * S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_step_2905)
      _ = aux_sym_7322 * aux_sym_4453 * aux_sym_7669 * aux_sym_10678 * S.card := by ring

end h_step_17698

section h_step_5856
variable {Γ : Type} [Group Γ]

theorem of_subgroup_lem_15 (aux_sym_4529 h_step_38464 : Subgroup Γ) (h_step_51392 : h_step_38464 ≤ aux_sym_4529) (z : aux_sym_4529) :
    (h_step_38464.subgroupOf aux_sym_4529).map (MulAut.conj z).toMonoidHom =
      (h_step_38464.map (MulAut.conj (z : Γ)).toMonoidHom).subgroupOf aux_sym_4529 := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨⟨y, h_step_51392 hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyx

theorem le_of_subgroup_lem_5 (aux_sym_4529 h_step_38464 : Subgroup Γ) (h_step_51392 : h_step_38464 ≤ aux_sym_4529) {z : Γ} (hz : z ∈ aux_sym_4529) :
    h_step_38464.map (MulAut.conj z).toMonoidHom ≤ aux_sym_4529 := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact aux_sym_4529.mul_mem (aux_sym_4529.mul_mem hz (h_step_51392 hy)) (aux_sym_4529.inv_mem hz)

theorem ne_zero_of_subgroup_lem_4 (hM : subgroupDef_28) (aux_sym_4529 h_step_38464 S : Subgroup Γ) (t s : Γ) (h_step_22590 : t ∈ aux_sym_4529) (h_step_48637 : s ∈ aux_sym_4529)
    (hst : s * t * s⁻¹ = t⁻¹) (h_step_51392 : h_step_38464 ≤ aux_sym_4529) (h_step_18485 : S ≤ aux_sym_4529)
    (hcomm : ∀ z ∈ aux_sym_4529, h_step_38464.relIndex (h_step_38464.map (MulAut.conj z).toMonoidHom) ≠ 0)
    (h1 : h_step_38464.relIndex S ≠ 0) (h2 : S.relIndex h_step_38464 ≠ 0) :
    S.relIndex (h_step_38464.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_step_38464.map (MulAut.conj t).toMonoidHom) * h_step_38464.relIndex S =
        S.relIndex h_step_38464 * (h_step_38464.map (MulAut.conj t).toMonoidHom).relIndex S := by
  have tr := of_subgroup_lem_15 aux_sym_4529 h_step_38464 h_step_51392
  have hw : (⟨s, h_step_48637⟩ : aux_sym_4529) * ⟨t, h_step_22590⟩ * (⟨s, h_step_48637⟩ : aux_sym_4529)⁻¹ = (⟨t, h_step_22590⟩ : aux_sym_4529)⁻¹ :=
    Subtype.ext (by simpa using hst)
  have hc : ∀ z : aux_sym_4529, (h_step_38464.subgroupOf aux_sym_4529).relIndex ((h_step_38464.subgroupOf aux_sym_4529).map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z
    rw [tr z, Subgroup.relIndex_subgroupOf (le_of_subgroup_lem_5 aux_sym_4529 h_step_38464 h_step_51392 z.2)]
    exact hcomm z z.2
  have h_step_48525 : (h_step_38464.subgroupOf aux_sym_4529).relIndex (S.subgroupOf aux_sym_4529) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf h_step_18485]; exact h1
  have h2' : (S.subgroupOf aux_sym_4529).relIndex (h_step_38464.subgroupOf aux_sym_4529) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf h_step_51392]; exact h2
  obtain ⟨a1, a2⟩ := hM aux_sym_4529 (h_step_38464.subgroupOf aux_sym_4529) (S.subgroupOf aux_sym_4529) ⟨t, h_step_22590⟩ ⟨s, h_step_48637⟩ hw hc h_step_48525 h2'
  have hle : h_step_38464.map (MulAut.conj t).toMonoidHom ≤ aux_sym_4529 := le_of_subgroup_lem_5 aux_sym_4529 h_step_38464 h_step_51392 h_step_22590
  rw [tr ⟨t, h_step_22590⟩] at a1 a2
  rw [Subgroup.relIndex_subgroupOf hle] at a1
  rw [Subgroup.relIndex_subgroupOf hle, Subgroup.relIndex_subgroupOf h_step_18485, Subgroup.relIndex_subgroupOf h_step_51392,
    Subgroup.relIndex_subgroupOf h_step_18485] at a2
  exact ⟨a1, a2⟩

end h_step_5856

section h_step_48087
open Matrix

variable {n : ℕ} {l : ℕ} [Fact l.Prime]

theorem finset_card_le_lem_88 (hC : auxDef_8984) (L : MatrixSumStruct n) (i j : ℕ) (hj : l = 3 → 0 < j) :
    ∃ s : Finset (aux_sym_9710 n l), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
      ∀ g ∈ G L ℚ_[l], aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ aux_sym_5953 L l := by
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨s, hs, h⟩ := hC n L l i j
  refine ⟨s, hs, fun g hg hb => ?_⟩
  obtain ⟨a, ha, h'⟩ := h g hg hb
  refine ⟨a, ha, le_of_prime_lem_57 L ?_ h'⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  exact norm_le_of_prime_lem_36 j hj

theorem aux_exists_lem_166 (z : aux_sym_9710 n l) : ∃ N : ℕ, aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ N) z := by
  let R : ℝ := ∑ i, ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)
  have aux_sym_2961 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R aux_sym_2961
  have hle : ∀ i j, ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖ ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  refine ⟨N, fun i j => ?_, fun i j => ?_⟩
  · show ‖z.1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg ((z⁻¹).1 i j)]
  · show ‖(z⁻¹).1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg (z.1 i j)]

theorem aux_lem_10321 {b : ℝ} {z : aux_sym_9710 n l} (h : aux_sym_5701 (aux_sym_10744 l) b z) : aux_sym_5701 (aux_sym_10744 l) b z⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem aux_lem_30471 {N : ℕ} {z k : aux_sym_9710 n l} (hz : aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ N) z) (aux_sym_6640 : aux_sym_8736 (aux_sym_10744 l) 1 k.1)
    (aux_sym_969 : aux_sym_8736 (aux_sym_10744 l) 1 (k⁻¹).1) : aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ (2 * N)) (z * k * z⁻¹) := by
  have e : ((l : ℝ) ^ (2 * N)) = (l : ℝ) ^ N * 1 * (l : ℝ) ^ N := by ring
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hz.1.mul aux_sym_6640 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)
  · rw [show (z * k * z⁻¹)⁻¹ = z * k⁻¹ * z⁻¹ by group, Units.val_mul, Units.val_mul]
    exact (hz.1.mul aux_sym_969 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)

theorem aux_lem_16160 {b b' : ℝ} {z : aux_sym_9710 n l} (h : aux_sym_5701 (aux_sym_10744 l) b z) (hb : b ≤ b') : aux_sym_5701 (aux_sym_10744 l) b' z :=
  ⟨of_matrix_lem_198 h.1 hb, of_matrix_lem_198 h.2 hb⟩

end h_step_48087

section h_step_52759
open Matrix

theorem aux_lem_16138 (h_step_51559 : auxDef_650) (h_step_28437 : auxDef_10127) (h_step_34507 : auxDef_12242) (aux_sym_6489 : auxDef_4493) (h_step_2689 : subgroupDef_28) (h_step_44900 : auxDef_8984)
    (h_step_15576 : auxDef_9297) (h_step_25191 : auxDef_9884) : auxDef_9279 := by
  intro c
  obtain ⟨aux_sym_4261, hD⟩ := h_step_51559 c
  obtain ⟨aux_sym_9258, hT⟩ := h_step_28437 c
  obtain ⟨aux_sym_3590, hM⟩ := h_step_34507 c
  obtain ⟨aux_sym_2308, hS⟩ := aux_sym_6489 c
  obtain ⟨aux_sym_1549, hE⟩ := h_step_15576 c
  obtain ⟨aux_sym_7491, hG⟩ := prime_exists_lem h_step_25191 c
  refine ⟨max (max aux_sym_4261 aux_sym_9258) (max (max aux_sym_3590 aux_sym_2308) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, h_step_20556⟩, ⟨h_step_35176, hCS⟩, aux_sym_9197⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨h_step_37903, hT'⟩ := hT C h_step_20556
  obtain ⟨h_step_53009, hM'⟩ := hM C h_step_35176
  obtain ⟨h_step_56077, hS'⟩ := hS C hCS
  refine ⟨aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have aux_sym_2101 : l.Prime := Fact.out
  have h_step_21294 : 0 < l := aux_sym_2101.pos
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast aux_sym_2101.one_lt.le
  have hβ := lt_of_prime_lem_2 L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_step_38464 := aux_sym_5953 L l ⊓ aux_decl_411 {δ.1, w.1} with h_step_47115
  set aux_sym_4529 := G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1} with h_step_27944
  have h_step_22590 : t ∈ aux_sym_4529 := d.tt.1
  have h_step_25335 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_step_22590).1
  obtain ⟨h_step_43441, s, h_step_48637, hst⟩ := hT' n L l a β B δ w t d hB
  have aux_sym_2947 := (hE n L ℚ_[l] (aux_sym_10744 l) ((l : ℝ) ^ β) d.ok.1).2.1
  have aux_sym_8993 := hG n L l a β B δ w t d hB
  have h_step_22306 : h_step_38464 ≤ aux_sym_4529 := fun g hg =>
    Subgroup.mem_inf.2 ⟨(mem_of_prime_lem_21 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_step_48769 : h_step_38464 ≤ aux_sym_5953 L l := inf_le_left
  have h_step_4572 : ∀ g ∈ aux_sym_5953 L l, g ∈ aux_sym_4529 → g ∈ h_step_38464 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have h_step_13774 := aux_le_lem_6159 d C aux_sym_9197
  have h_step_16982 : d.P C ≤ aux_sym_5953 L l := h_step_13774.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (mem_of_prime_lem_21 L (h_step_16982 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ aux_decl_411 {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact aux_mem_lem_1233 (by simp) h5
  have h_step_51835 : ∀ x y z : aux_sym_9710 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ aux_sym_4529, h_step_38464.relIndex (h_step_38464.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := aux_exists_lem_166 z
    obtain ⟨s', _, hs'⟩ := finset_card_le_lem_88 h_step_44900 L (2 * N) β hβ
    refine (card_ne_zero_of_subgroup_finset_lem h_step_38464 (aux_sym_5953 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_step_515, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L (h_step_48769 hk)
      have h_step_21571 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_step_51835 _ _ _ h_step_21571 h_step_515 ((G L ℚ_[l]).inv_mem h_step_21571)) (aux_lem_30471 hN aux_sym_7635 aux_sym_4725)
    · intro g hg g' hg' h3
      have hle := le_of_subgroup_lem_5 aux_sym_4529 h_step_38464 h_step_22306 hz
      exact h_step_4572 _ h3 (aux_sym_4529.mul_mem (aux_sym_4529.inv_mem (hle hg)) (hle hg'))
  have h_step_2030 := aux_mem_lem_269 d hB C aux_sym_9197
  obtain ⟨sY, _, hsY⟩ := finset_card_le_lem_88 h_step_44900 L (2 * (2 * a + aux_sym_7491 * β)) β hβ
  have h_step_19621 : {y : aux_sym_9710 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') = y}.Finite := by
    refine (card_le_of_finset_lem_25 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ aux_sym_5953 L l then
      ((h.choose * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') else ((1 : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_step_515, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L (h_step_16982 hk)
    have hb : aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ (2 * (2 * a + aux_sym_7491 * β))) (t⁻¹ * k * t) := by
      have := aux_lem_30471 (aux_lem_10321 aux_sym_8993) aux_sym_7635 aux_sym_4725
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_25335) h_step_515 h_step_25335) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ aux_sym_5953 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨aux_sym_6142, h_step_38790⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_step_2030 _ ((d.P C).mul_mem ((d.P C).inv_mem aux_sym_6142) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (aux_sym_5953 L l).mul_mem ((aux_sym_5953 L l).inv_mem h_step_38790) h3
  obtain ⟨s0, h_step_9359, hs0⟩ := h_step_44900 n L l 0 (C * β)
  let aux_sym_9157 : aux_sym_9710 n l → aux_sym_9710 n l := fun a' =>
    if h : ∃ m ∈ h_step_38464, a'⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let aux_sym_9858 := (s0.filter (fun a' => ∃ m ∈ h_step_38464, a'⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹)).image aux_sym_9157
  have h_step_16827 : aux_sym_9858.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans h_step_9359
  have h_step_6837 : ∀ a' ∈ aux_sym_9858, a' ∈ h_step_38464 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [aux_sym_9157, dif_pos hb']
    exact hb'.choose_spec.1
  have h_step_12716 : ∀ m ∈ h_step_38464, ∃ a' ∈ aux_sym_9858, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨h_step_43070, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L (h_step_48769 hm)
    obtain ⟨b, hb, aux_sym_4348⟩ := hs0 m h_step_43070 ⟨by simpa using aux_sym_7635, by simpa using aux_sym_4725⟩
    have hex : ∃ m ∈ h_step_38464, b⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, aux_sym_4348⟩
    refine ⟨aux_sym_9157 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [aux_sym_9157, dif_pos hex]
    obtain ⟨hm0, h_step_14529⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_step_38464 := h_step_38464.mul_mem (h_step_38464.inv_mem hm0) hm
    have h_step_20869 : hex.choose⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (aux_sym_10459 L (aux_sym_10744 l) _).mul_mem ((aux_sym_10459 L (aux_sym_10744 l) _).inv_mem h_step_14529) aux_sym_4348
    exact aux_mem_lem_2078 d hB C _ (h_step_48769 hmem) (Subgroup.mem_inf.1 hmem).2 h_step_20869
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (aux_sym_9710 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l) →
        ((k * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, h_step_44845, hs1⟩ := finset_card_le_lem_88 h_step_44900 L (h_step_53009 * β) β hβ
    let F : aux_sym_9710 n l → aux_sym_9710 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ aux_sym_5953 L l then
        ((h.choose * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') else ((1 : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans h_step_44845, ?_⟩
    rintro k hk ⟨g, hg, aux_sym_1561, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have h_step_30239 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_30239) hg h_step_30239
    have h_step_40500 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : aux_sym_9710 n l) : aux_sym_5046 n ℚ_[l]), aux_sym_1561,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_step_54981 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ aux_sym_5953 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have aux_sym_7917 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' h_step_40500 h_step_54981
    have h_step_7780 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_25335) (hPG _ hq) h_step_25335
    obtain ⟨a', ha', h4⟩ := hs1 _ h_step_7780 aux_sym_7917
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ aux_sym_5953 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨aux_sym_6142, h_step_31637⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_step_2030 _ ((d.P C).mul_mem ((d.P C).inv_mem aux_sym_6142) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (aux_sym_5953 L l).mul_mem ((aux_sym_5953 L l).inv_mem h_step_31637) h4
  have h_step_35695 : ∀ u, aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (h_step_56077 * β) * (aux_sym_5953 L l).relIndex (aux_sym_4529 ⊓ MulAction.stabilizer (aux_sym_9710 n l) ((u * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) ∧
      (h_step_38464.map (MulAut.conj t).toMonoidHom).relIndex
        (aux_sym_4529 ⊓ MulAction.stabilizer (aux_sym_9710 n l) ((u * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) ≤ l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨aux_sym_1292, aux_sym_8772⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨aux_sym_1292, ?_⟩
    obtain ⟨s2, h_step_42824, aux_sym_4074⟩ := finset_card_le_lem_88 h_step_44900 L (h_step_56077 * β) β hβ
    refine ((card_ne_zero_of_subgroup_finset_lem (h_step_38464.map (MulAut.conj t).toMonoidHom) ((aux_sym_5953 L l).map (MulAut.conj t).toMonoidHom)
      (aux_sym_4529 ⊓ MulAction.stabilizer (aux_sym_9710 n l) ((u * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans h_step_42824)
    · intro g hg
      have h_step_25692 : g ∈ aux_sym_4529 := (Subgroup.mem_inf.1 hg).1
      have h_step_47354 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_step_25692).1
      obtain ⟨a', ha', h4⟩ := aux_sym_4074 _ (h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_25335) h_step_47354 h_step_25335) (aux_sym_8772 g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_step_5822⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_step_5822
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_step_5822]; group
      have h_step_42868 : k ∈ aux_sym_4529 := by
        rw [hk']
        exact aux_sym_4529.mul_mem (aux_sym_4529.mul_mem (aux_sym_4529.inv_mem h_step_22590)
          (aux_sym_4529.mul_mem (aux_sym_4529.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) h_step_22590
      refine Subgroup.mem_map.2 ⟨k, h_step_4572 k hk h_step_42868, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_step_5822
  have aux_sym_2720 : ∀ k ∈ d.P C, ∃ g ∈ aux_sym_9965 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (aux_sym_9965 L ℚ_[l]).mul_mem h_step_43441
      (aux_mem_lem_1170 L aux_sym_2947 k (aux_lem_15267 L (hPG k hk)) _ ((aux_sym_9965 L ℚ_[l]).inv_mem h_step_43441)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact h_step_13774 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ aux_sym_5953 L l := by
    rintro k _ k' _ ⟨g, hg, aux_sym_1561, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [aux_sym_1561]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (aux_sym_5953 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') = ((k' * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, aux_sym_10652, h_step_45713⟩ := finset_card_le_of_subgroup_lem_2 d.K' (aux_sym_5953 L l) aux_sym_4529 h_step_38464 (d.P C) (aux_sym_9965 L ℚ_[l]) t
    (fun u => aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l)
    (l ^ a) (l ^ (h_step_56077 * β)) (l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2))
    (pow_pos h_step_21294 a) inf_le_left h_step_13774 h_step_22590 h_step_48769 h_step_22306 h_step_4572
    (hD' n L l a β B δ w t d)
    (fun u hu => mem_of_submodule_lem_38 L (aux_sym_10744 l) hu)
    (fun m hm g hg => aux_mem_lem_1170 L aux_sym_2947 m (aux_lem_15267 L (mem_of_prime_lem_21 L (h_step_48769 hm)).1) g hg)
    h_step_35695
    (fun S' h_step_20248 h1 h2 => ne_zero_of_subgroup_lem_4 h_step_2689 aux_sym_4529 h_step_38464 S' t s h_step_22590 h_step_48637 hst h_step_22306 h_step_20248 hcomm h1 h2)
    h_step_19621.toFinset (fun y => h_step_19621.mem_toFinset)
    aux_sym_9858 h_step_16827 h_step_6837 h_step_12716
    hrefl hsymm hsep hN1 aux_sym_2720
  have h_step_48981 : aux_sym_7491 ≤ aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, h_step_16982, aux_le_lem_4365 d _ (by omega), h_step_25335,
    aux_lem_16160 aux_sym_8993 (pow_le_pow_right₀ aux_sym_2961 (Nat.add_le_add_left (Nat.mul_le_mul h_step_48981 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(aux_sym_10652 k hk).1, (aux_sym_10652 k hk).2.1,
      fun k' hk' g hg aux_sym_1561 h3 => (aux_sym_10652 k hk).2.2 k' hk' ⟨g, hg, aux_sym_1561, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (h_step_56077 * β) + β) * n ^ 2 ≤ (2 * h_step_56077 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_56077 * β) + β) * n ^ 2 = ((2 * h_step_56077 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_56077 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_56077 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_step_53009 * β) + β) * n ^ 2 ≤ (2 * h_step_53009 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_53009 * β) + β) * n ^ 2 = ((2 * h_step_53009 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_53009 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_53009 + 1) * c ^ 2 * β := by ring
  have aux_sym_4200 : h_step_56077 * β + (2 * (h_step_56077 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_step_53009 * β) + β) * n ^ 2 ≤
      (aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2) * β := by
    have e : (aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2) * β =
        aux_sym_7491 * β + (h_step_56077 * β + (2 * h_step_56077 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_step_53009 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have aux_sym_5406 : l ^ (h_step_56077 * β) * l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2) ≤
      l ^ ((aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_step_21294 aux_sym_4200
  calc V.card * l ^ a ≤ l ^ (h_step_56077 * β) * l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2) * S.card := h_step_45713
    _ ≤ _ := Nat.mul_le_mul_right _ aux_sym_5406

end h_step_52759

theorem aux_lem_13235 (h_step_51559 : auxDef_650) (h_step_34507 : auxDef_12242) (aux_sym_6489 : auxDef_4493) : auxDef_9279 :=
  aux_lem_16138 h_step_51559 (aux_lem_15427 aux_lem_1069) h_step_34507 aux_sym_6489 aux_lem_26206 aux_lem_32469 aux_lem_1069 aux_lem_7604

end aux_sym_6671.aux_sym_6929
