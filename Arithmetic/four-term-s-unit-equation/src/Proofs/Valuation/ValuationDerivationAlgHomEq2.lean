import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace AuxNs3025

theorem aux_eq_lem_3879 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') (ho : aux_sym_9748 γ = aux_sym_9748 γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem aux_le_lem_7431 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') (hle : γ ≤ γ') :
    aux_sym_9748 γ' ≤ aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2

theorem flat {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (g : F) (hg : g ≠ 0) (hle : ∀ d, S.w d g ≤ S.aux_sym_6643 g) :
    ∀ d, S.w d g = S.aux_sym_6643 g := by
  have h0 : ∀ d, 0 ≤ aux_sym_9748 (S.w d g) := fun d => by
    have := aux_le_lem_7431 ((S.w d).ne_zero_iff.mpr hg) (S.aux_sym_6643.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.aux_sym_4058] at this
    exact this
  have hz : ∀ d, aux_sym_9748 (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra aux_sym_8036
    have hmem : d ∈ hfin.toFinset := by simpa using aux_sym_8036
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact aux_sym_8036 this
  intro d
  exact aux_eq_lem_3879 ((S.w d).ne_zero_iff.mpr hg) (S.aux_sym_6643.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.aux_sym_4058])

theorem aux_lt_lem_177 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') (hlt : γ < γ') :
    aux_sym_9748 γ' < aux_sym_9748 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2

theorem lt_of_derivation_alg_hom_lem_6 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (g : F) (hg1 : S.aux_sym_6643 g ≤ 1)
    (hc : ∀ c : K, ¬ S.aux_sym_6643 (g - algebraMap K F c) < 1) :
    (∃ d, aux_sym_9748 (S.w d g) < 0) ∧ ∃ d, 0 < aux_sym_9748 (S.w d g) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have h_step_52772 : ∃ d, aux_sym_9748 (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg : ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := aux_lt_lem_177 (S.aux_sym_6643.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.aux_sym_4058] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨h_step_52772, ?_⟩
  obtain ⟨d0, aux_sym_6653⟩ := h_step_52772
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem : d0 ∈ hfin.toFinset := by simpa using aux_sym_6653.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact aux_sym_6653.ne this

theorem lt_of_valuation_lem_54 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w a < w b) : w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h

theorem alg_hom_lt_of_valuation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (h : w (a + b) < w a) : w (b / a - algebraMap K F (-1)) < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e : b / a - algebraMap K F (-1) = (a + b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact lt_of_valuation_lem_54 w ha h

theorem alg_hom_lt_of_valuation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (ha : a ≠ 0) (h : w b < w a) : w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact lt_of_valuation_lem_54 w ha h

theorem alg_hom_lt_of_valuation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a : F} (ha : a ≠ 0) : w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one

theorem lt_of_valuation_lem_157 {F : Type} [Field F] (w : Valuation F Γ) {a b A B : F} (ha : w a ≤ 1)
    (hb : w b = 1) (hA : w (a - A) < 1) (hB : w (b - B) < 1) : w (a / b - A / B) < 1 := by
  have hB1 : w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1 : w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have aux_sym_989 : b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0 : B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e : a / b - A / B = (B * (a - A) - A * (b - B)) / (b * B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB

theorem alg_hom_iff_of_derivation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    S.aux_sym_6643 (u 1 / u 3) = 1 ∧ (∀ c : K, ¬ S.aux_sym_6643 ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have aux_sym_3145 : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u := hN.2.2.2.2.2.1.2.1
  have h23 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact aux_sym_3145
  have h_step_42554 : S.aux_sym_6643 (u 1 + u 0) < aux_sym_4 S.aux_sym_6643 u := by rw [add_comm]; exact aux_sym_3145
  have h32 : S.aux_sym_6643 (u 3 + u 2) < aux_sym_4 S.aux_sym_6643 u := by rw [add_comm]; exact h23
  have pair : ∀ a b : F, S.aux_sym_6643 (a + b) < aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 a = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 b = aux_sym_4 S.aux_sym_6643 u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.aux_sym_6643 (x := a + b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13 : S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 3) := by
    by_contra h_step_15201
    have H : (S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 1) < aux_sym_4 S.aux_sym_6643 u) ∨
        (S.aux_sym_6643 (u 2) < aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 3) < aux_sym_4 S.aux_sym_6643 u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ aux_sym_3145 h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) h_step_15201
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c : K, S.aux_sym_6643 (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, alg_hom_lt_of_valuation_lem_3 S.aux_sym_6643 (hu.ne _)⟩
        | exact ⟨-1, alg_hom_lt_of_valuation_lem_13 S.aux_sym_6643 (lt_of_lt_of_eq aux_sym_3145 hi.symm)⟩
        | exact ⟨-1, alg_hom_lt_of_valuation_lem_13 S.aux_sym_6643 (lt_of_lt_of_eq h_step_42554 hi.symm)⟩
        | exact ⟨-1, alg_hom_lt_of_valuation_lem_13 S.aux_sym_6643 (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, alg_hom_lt_of_valuation_lem_13 S.aux_sym_6643 (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, alg_hom_lt_of_valuation_lem_5 S.aux_sym_6643 (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, alg_hom_lt_of_valuation_lem_5 S.aux_sym_6643 (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos : ∀ i, S.aux_sym_6643 (u i) ≠ 0 := fun i => (S.aux_sym_6643.ne_zero_iff).mpr (hu.ne i)
  have h1 : S.aux_sym_6643 (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have h_step_5069 : S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have h_step_48525 : S.aux_sym_6643 (u 1) < aux_sym_4 S.aux_sym_6643 u := h13 ▸ h3
      have h0 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ aux_sym_3145 h0) h_step_48525.ne
      have h2 : S.aux_sym_6643 (u 2) < aux_sym_4 S.aux_sym_6643 u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.aux_sym_6643 (u i))
      have hk' : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt h_step_48525)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have h_step_7190 : 0 < aux_sym_4 S.aux_sym_6643 u := by
    rw [← h_step_5069]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0 : S.aux_sym_6643 (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e : u 0 / u 3 - algebraMap K F (-c) =
          (u 0 + u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.aux_sym_6643
        (lt_of_valuation_lem_54 S.aux_sym_6643 (hu.ne 3) (lt_of_lt_of_eq aux_sym_3145 h_step_5069.symm)) hc
    have e2 : S.aux_sym_6643 (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      alg_hom_lt_of_valuation_lem_13 S.aux_sym_6643 (lt_of_lt_of_eq h32 h_step_5069.symm)
    have aux_sym_7858 : S.aux_sym_6643 (u 3 / u 3 - algebraMap K F 1) < 1 := alg_hom_lt_of_valuation_lem_3 S.aux_sym_6643 (hu.ne 3)
    have hk : ∀ k, ∃ e : K, S.aux_sym_6643 (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, aux_sym_7858⟩]
    obtain ⟨aux_sym_1143, aux_sym_5070⟩ := hk i
    obtain ⟨aux_sym_7117, h_step_54970⟩ := hk j
    have ha : S.aux_sym_6643 (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), h_step_5069]
      exact hle j
    have hb : S.aux_sym_6643 (u i / u 3) = 1 := by
      rw [map_div₀, hi, h_step_5069, div_self h_step_7190.ne']
    have hq := lt_of_valuation_lem_157 S.aux_sym_6643 ha hb h_step_54970 aux_sym_5070
    apply hj (aux_sym_7117 / aux_sym_1143)
    have e : u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp : 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem aux_lt_lem_172 {γ γ' : Γ} (h : γ ≠ 0) (h0 : aux_sym_9748 γ = 0) (hl : aux_sym_6360 γ' = aux_sym_6360 γ)
    (hlt : γ < 1) : γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2

theorem eq_of_valuation_lem_241 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w ((a + b) / b) < 1) : w a = w b := by
  have hb' : (0 : Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e : a = (a + b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem eq_of_valuation_lem_250 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_3145 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : aux_sym_9590 w u = u := by
  simp [aux_sym_9590, aux_sym_3145, h23]

theorem eq_of_valuation_lem_273 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_3145 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : aux_sym_4 w u = max (w (u 1)) (w (u 3)) := by
  simp only [aux_sym_4]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, aux_sym_3145, h23]

theorem aux_eq_lem_2941 (a b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    a * a * Y ^ 4 / (b * m) ^ 2 * (a / b) ^ 2 * m ^ 2 = (a / b * Y) ^ 4 := by
  field_simp

theorem aux_eq_lem_5776 (b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    b * b * Y ^ 4 / (b * m) ^ 2 * m ^ 2 = Y ^ 4 := by
  field_simp

theorem eq_of_valuation_derivation_lem_172 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h3 : u 3 ≠ 0)
    (aux_sym_3145 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) :
    aux_sym_7712 D w δ u * w (u 1 / u 3) ^ 2 * max 1 (w (u 1 / u 3)) ^ 2 =
        w (-(u 1 / u 3 * aux_sym_3429 D δ u 0)) ^ 4 ∧
      aux_sym_7712 D w δ (aux_sym_648 u) * max 1 (w (u 1 / u 3)) ^ 2 = w (aux_sym_3429 D δ (aux_sym_648 u) 0) ^ 4 := by
  have hb : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0 : Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn : aux_sym_4 w u = w (u 3) * max 1 (w (u 1 / u 3)) := by
    rw [eq_of_valuation_lem_273 w u aux_sym_3145 h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna : aux_sym_4 w (aux_sym_648 u) = aux_sym_4 w u := by
    rw [eq_of_valuation_lem_273 w u aux_sym_3145 h23,
      eq_of_valuation_lem_273 w (aux_sym_648 u) (by simpa [aux_sym_648] using h23) (by simpa [aux_sym_648] using aux_sym_3145)]
    simp [aux_sym_648, max_comm]
  have hs' : aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 u :=
    eq_of_valuation_lem_250 w (aux_sym_648 u) (by simpa [aux_sym_648] using h23) (by simpa [aux_sym_648] using aux_sym_3145)
  have hc : ¬ w (aux_sym_648 u 0) < w (aux_sym_648 u 1) := by simp [aux_sym_648, h23]
  have ha0 : aux_sym_648 u 0 = u 2 := rfl
  have aux_sym_4153 : aux_sym_648 u 1 = u 3 := rfl
  generalize h_step_23904 : max 1 (w (u 1 / u 3)) = m at hn
  have hm : m ≠ 0 := by
    rw [← h_step_23904]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [aux_sym_7712, aux_sym_9215, eq_of_valuation_lem_250 w u aux_sym_3145 h23, aux_sym_3145, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, aux_sym_3145]
    exact aux_eq_lem_2941 _ _ _ _ hb hm
  · simp only [aux_sym_7712, aux_sym_9215, hs', hc, ite_false, hna, hn]
    rw [ha0, aux_sym_4153]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact aux_eq_lem_5776 _ _ _ hb hm

theorem eq_of_derivation_lem_538 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    aux_sym_7712 D S.aux_sym_6643 S.δ0 u = S.aux_sym_6643 (-(u 1 / u 3 * aux_sym_3429 D S.δ0 u 0)) ^ 4 ∧ aux_sym_7712 D S.aux_sym_6643 S.δ0 (aux_sym_648 u) = S.aux_sym_6643
      (aux_sym_3429 D S.δ0 (aux_sym_648 u) 0) ^ 4 ∧
    ∀ d, aux_sym_7712 D (S.w d) (S.δ d) u * S.w d (u 1 / u 3) ^ 2 * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (-(u
      1 / u 3 * aux_sym_3429 D (S.δ d) u 0)) ^ 4 ∧
      aux_sym_7712 D (S.w d) (S.δ d) (aux_sym_648 u) * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (aux_sym_3429 D (S.δ d) (aux_sym_648
        u) 0) ^ 4 := by
  have hA := (alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM).1
  have aux_sym_8036 := hu.ne
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have h_step_51975 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u := hN.2.2.2.2.2.1.2.1
  have h13 : S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.aux_sym_6643.ne_zero_iff.mpr (aux_sym_8036 3))] at hA
    exact hA
  have hc0 : S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have aux_sym_2961 : S.aux_sym_6643 (u 1) < aux_sym_4 S.aux_sym_6643 u := lt_of_le_of_lt hc hlt
    have aux_sym_6713 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.aux_sym_6643 _ _) (max_lt hlt aux_sym_2961)
    have g2 : S.aux_sym_6643 (u 2) < aux_sym_4 S.aux_sym_6643 u := by
      have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.aux_sym_6643 _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ aux_sym_2961))
    have aux_sym_8244 : S.aux_sym_6643 (u 3) < aux_sym_4 S.aux_sym_6643 u := h13 ▸ aux_sym_2961
    have aux_sym_3246 : ∀ i, S.aux_sym_6643 (u i) < aux_sym_4 S.aux_sym_6643 u := by
      intro i
      fin_cases i
      · exact aux_sym_6713
      · exact aux_sym_2961
      · exact g2
      · exact aux_sym_8244
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => aux_sym_3246 i)
  have h_step_39290 : S.aux_sym_6643 ((u 0 + u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr (aux_sym_8036 1)))]
    exact hc0
  have h_step_41168 : S.aux_sym_6643 ((u 2 + u 3) / u 3) < 1 := by
    rw [h_step_51975, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr (aux_sym_8036 3))), ← h13]
    exact hc0
  have hd : ∀ d, S.w d ((u 0 + u 1) / u 1) < 1 ∧ S.w d ((u 2 + u 3) / u 3) < 1 := fun d =>
    ⟨aux_lt_lem_172 (S.aux_sym_6643.ne_zero_iff.mpr (div_ne_zero hoff (aux_sym_8036 1))) (S.aux_sym_4058 _)
        (S.size d _) h_step_39290,
      aux_lt_lem_172 (S.aux_sym_6643.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (aux_sym_8036 3)))
        (S.aux_sym_4058 _) (S.size d _) h_step_41168⟩
  have e0 := eq_of_valuation_derivation_lem_172 (D := D) S.aux_sym_6643 S.δ0 u (aux_sym_8036 3) (eq_of_valuation_lem_241 S.aux_sym_6643 (aux_sym_8036 1) h_step_39290)
    (eq_of_valuation_lem_241 S.aux_sym_6643 (aux_sym_8036 3) h_step_41168)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => eq_of_valuation_derivation_lem_172 (D := D) (S.w d) (S.δ d) u (aux_sym_8036 3)
    (eq_of_valuation_lem_241 _ (aux_sym_8036 1) (hd d).1) (eq_of_valuation_lem_241 _ (aux_sym_8036 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2

theorem lt_of_valuation_lem_92 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y + z) ^ 2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption

theorem lt_of_valuation_lem_64 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y - z) ^ 2 < Θ := by
  rw [sub_eq_add_neg]
  exact lt_of_valuation_lem_92 w hy (by rwa [Valuation.map_neg])

theorem lt_of_valuation_lem_190 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ≤ 1) : w (y * z) ^ 2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy

theorem lt_of_valuation_lem_160 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y : F}
    (hy : w y ^ 2 < Θ) (hΘ : Θ < 1) : w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)

theorem aux_lt_lem_86 {x Θ t : Γ} (h_step_23845 : Θ ≠ 0) (h_step_36657 : Θ < 1) (ht : t < 1)
    (hx : x ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) : x ^ 2 < Θ := by
  have hpos : 0 < Θ := zero_lt_iff.mpr h_step_23845
  by_contra hc
  push Not at hc
  have h1 : Θ ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7) ^ 2 := by
    calc Θ ^ 7 ≤ (x ^ 2) ^ 7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h <;> rw [h] at h1
  · have h_step_48225 : t ^ 14 * Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h_step_36657.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e : (t ^ 7 * Θ ^ 4) ^ 2 = (t ^ 14 * Θ) * Θ ^ 7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) h_step_48225))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos h_step_36657 (by norm_num)))

theorem eq_of_valuation_lem_430 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {a c : F}
    (hc : w c ≤ N) (hs : w (a + c) < N) : w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt : w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs

theorem eq_of_derivation_lem_430 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x : F) (hx : x ≠ 0) (h_step_14152 : D x ≠ 0) (hbx : b - x ≠ 0) :
    D b / (D x / x) = b + D ((b - x) / x) / ((b - x) / x) / (D x / x) * (b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem of_derivation_lem_200 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x t : F) (hx : x ≠ 0) (h_step_14152 : D x ≠ 0) (hβ : D b / (D x / x) = b + t * (b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x) + D t / (D x / x) * (b - x) + t * (D b / (D x / x) - x) := by
  have e : D (D b / (D x / x)) = D (b + t * (b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem lt_of_derivation_lem_30 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    S.aux_sym_6643 ((u 0 + u 1) / u 3) ^ 2 < Θ ∧ S.aux_sym_6643 (aux_sym_6470 D u) ^ 2 < Θ ∧ S.aux_sym_6643 (D ((u 0 + u 1) / u 3) / lam D
      u) ^ 2 < Θ ∧
    S.aux_sym_6643 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ^ 2 < Θ := by
  obtain ⟨hx1, -, -⟩ := alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM
  unfold auxDef_8484 at hN
  obtain ⟨h_step_14704, -, h_step_23845, -, h_step_8675, h_step_17529, -⟩ := hN
  unfold aux_sym_6426.One at h_step_17529
  obtain ⟨hL, hlt, hH, -⟩ := h_step_17529
  have aux_sym_8036 := hu.ne
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_36657 : Θ < 1 := h_step_8675
  have hpos : 0 < Θ := zero_lt_iff.mpr h_step_23845
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have h23 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have h_step_28134 : S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.aux_sym_6643.ne_zero_iff).mpr (aux_sym_8036 3))).mp hx1
  have aux_sym_5336 : S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (u i))
    have hk' : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := hk.symm
    fin_cases k
    · exact eq_of_valuation_lem_430 S.aux_sym_6643 (hle 1) hlt hk'
    · exact hk'
    · exact h_step_28134.trans (eq_of_valuation_lem_430 S.aux_sym_6643 (hle 3) h23 hk')
    · exact h_step_28134.trans hk'
  have aux_sym_5270 : S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u :=
    eq_of_valuation_lem_430 S.aux_sym_6643 (hle 0) (by rwa [add_comm]) aux_sym_5336
  have aux_sym_3657 : S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u := h_step_28134.symm.trans aux_sym_5336
  have aux_sym_5555 : S.aux_sym_6643 (u 2) = aux_sym_4 S.aux_sym_6643 u :=
    eq_of_valuation_lem_430 S.aux_sym_6643 (hle 2) (by rwa [add_comm]) aux_sym_3657
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := aux_sym_5336 ▸ (S.aux_sym_6643.ne_zero_iff).mpr (aux_sym_8036 1)
  have h_step_3689 : aux_sym_9590 S.aux_sym_6643 u = u := by
    unfold aux_sym_9590
    simp [aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657]
  rw [h_step_3689] at hL hH
  unfold AuxNs6656 at hH
  obtain ⟨-, h_step_34718, h_step_22575, -, -⟩ := hH aux_sym_3657
  have hb : S.aux_sym_6643 ((u 0 + u 1) / u 3) ^ 2 < Θ := aux_lt_lem_86 h_step_23845 h_step_36657 h2 h_step_34718
  have h_step_39727 : S.aux_sym_6643 (u 0 / u 1) = 1 := by rw [map_div₀, aux_sym_5270, aux_sym_5336, div_self aux_sym_6804]
  have htA : S.aux_sym_6643 (aux_sym_6470 D u) ^ 2 < Θ := by
    rw [map_mul, h_step_39727, one_mul, map_pow, hx1, one_pow, div_one] at h_step_22575
    exact aux_lt_lem_86 h_step_23845 h_step_36657 h2 h_step_22575
  have aux_sym_6910 : lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have h_step_54353 : u 1 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_41741 : lam D u ≠ 0 := fun h => h_step_14704 (by rw [← hL, h, map_zero])
  have hDX : D (u 1 / u 3) ≠ 0 := by
    intro h
    apply h_step_41741
    rw [aux_sym_6910, h, zero_div]
  have hb1 : S.aux_sym_6643 ((u 0 + u 1) / u 3) < 1 := lt_of_valuation_lem_160 S.aux_sym_6643 hb h_step_36657
  have h_step_46097 : S.aux_sym_6643 (aux_sym_6470 D u) < 1 := lt_of_valuation_lem_160 S.aux_sym_6643 htA h_step_36657
  have hbx : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have h_step_20582 : S.aux_sym_6643 ((u 0 + u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.aux_sym_6643.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [aux_sym_8036 1, aux_sym_8036 3]
    ring
  have h_step_6481 : aux_sym_6470 D u = D (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold aux_sym_6470 aux_sym_165 lam aux_sym_165
    rw [hq]
  have h_step_18296 : D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0 + u 1) / u 3 + aux_sym_6470 D u * ((u 0 + u 1) / u 3 - u 1 / u 3) := by
    rw [h_step_6481]
    exact eq_of_derivation_lem_430 D _ _ h_step_54353 hDX hbx
  have hβ : S.aux_sym_6643 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_step_18296]
    exact lt_of_valuation_lem_92 S.aux_sym_6643 hb (lt_of_valuation_lem_190 S.aux_sym_6643 htA h_step_20582)
  have h_step_10953 : S.aux_sym_6643 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.aux_sym_6643.map_sub _ _).trans (max_le (lt_of_valuation_lem_160 S.aux_sym_6643 hβ h_step_36657).le hx1.le)
  have aux_sym_1439 : S.aux_sym_6643 (aux_sym_364 D u 1) ^ 2 < Θ := by
    have hz := aux_sym_5944.1
    unfold aux_sym_5578 at hz
    rw [if_pos (aux_sym_5555.trans aux_sym_3657.symm), h_step_3689] at hz
    unfold aux_sym_6603 at hz
    rw [if_neg (by rw [aux_sym_5270, aux_sym_5336]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 aux_sym_6804), mul_one] at hz
    have hsq : (S.aux_sym_6643 (aux_sym_364 D u 1) ^ 2) ^ 2 ≤ (S.aux_sym_6643 2 ^ 2 * Θ) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have h_step_23727 : D (aux_sym_6470 D u) / (D (u 1 / u 3) / (u 1 / u 3)) = aux_sym_364 D u 1 - aux_sym_6470 D u - aux_sym_6470 D u ^ 2 := by
    unfold aux_sym_364
    rw [aux_sym_6910]
    ring
  have h_step_30121 : S.aux_sym_6643 (D (aux_sym_6470 D u) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_step_23727, pow_two (aux_sym_6470 D u)]
    exact lt_of_valuation_lem_64 S.aux_sym_6643 (lt_of_valuation_lem_64 S.aux_sym_6643 aux_sym_1439 htA) (lt_of_valuation_lem_190 S.aux_sym_6643 htA h_step_46097.le)
  rw [aux_sym_6910]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [of_derivation_lem_200 D _ _ _ h_step_54353 hDX h_step_18296]
  exact lt_of_valuation_lem_92 S.aux_sym_6643 (lt_of_valuation_lem_92 S.aux_sym_6643 hβ (lt_of_valuation_lem_190 S.aux_sym_6643 h_step_30121 h_step_20582))
    (lt_of_valuation_lem_190 S.aux_sym_6643 htA h_step_10953)

theorem aux_lt_lem_717 {aux_sym_2416 t m Θ Y : Γ} (aux_sym_5848 : aux_sym_2416 ≠ 0) (ht : t ≤ aux_sym_2416 * m) (hm : m ^ 2 < Θ)
    (hY : aux_sym_2416 ^ 4 * Θ ^ 2 ≤ Y) : t ^ 4 < Y := by
  calc t ^ 4 ≤ (aux_sym_2416 * m) ^ 4 := pow_le_pow_left₀ zero_le ht 4
    _ = aux_sym_2416 ^ 4 * (m ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ < aux_sym_2416 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr aux_sym_5848) 4)
    _ ≤ Y := hY

theorem aux_lt_lem_383 {a c Θ : Γ} (ha : a ^ 2 < Θ) (hc : c ^ 2 < Θ) : max a c ^ 2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha

theorem aux_lt_lem_1120 {a Θ : Γ} (ha : a ^ 2 < Θ) (hΘ : Θ < 1) : a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)

theorem eq_of_derivation_lem_489 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β : F) (hx : x ≠ 0) (hbx : b - x ≠ 0) (hl : l ≠ 0) (h_step_14152 : D x = l * x)
    (h_step_46571 : D b = l * β) : aux_sym_165 D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul, map_sub, h_step_14152, h_step_46571]
  field_simp
  ring

theorem eq_of_derivation_lem_785 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β y : F) (hbx : b - x ≠ 0) (hl : l ≠ 0) (h_step_14152 : D x = l * x) (h_step_46571 : D b = l * β)
    (h_step_28697 : D β = l * y) :
    D ((β - b) / (b - x)) / l = ((y - β) * (b - x) - (β - b) * (β - x)) / (b - x) ^ 2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, h_step_14152, h_step_46571, h_step_28697]
  field_simp

theorem lt_of_derivation_lem_18 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    ∀ d, S.aux_sym_6643 ((-(u 1 / u 3 * aux_sym_3429 D (S.δ d) u 0)) - (-(u 1 / u 3 * aux_sym_3429 D S.δ0 u 0))) ^ 4 < aux_sym_6666 D S.aux_sym_6643
      S.δ0 u ∧
    S.aux_sym_6643 ((2 * (u 1 * aux_sym_8883 D (S.δ d) u / lam D u)) - (2 * (u 1 * aux_sym_8883 D S.δ0 u / lam D u))) ^ 4 < aux_sym_6666 D
      S.aux_sym_6643 S.δ0 u := by
  intro d
  have aux_sym_8036 := hu.ne
  have h1 : u 1 ≠ 0 := aux_sym_8036 1
  have h3 : u 3 ≠ 0 := aux_sym_8036 3
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_15702 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := lt_of_derivation_lem_30 hu S hN aux_sym_5944 hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    have := hφ g
    simpa using this
  have aux_sym_5848 : S.aux_sym_6643 (2 : F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact h_step_15702
  have aux_sym_4595 : S.aux_sym_6643 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h_step_36657 : Θ < 1 := hN.2.2.2.2.1
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_14152 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [lam, aux_sym_165, div_mul_cancel₀ _ hx0]
  have aux_sym_3668 : max (max (S.aux_sym_6643 ((u 0 + u 1) / u 3)) (S.aux_sym_6643 (aux_sym_6470 D u)))
      (max (S.aux_sym_6643 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.aux_sym_6643 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) ^ 2 < Θ :=
    aux_lt_lem_383 (aux_lt_lem_383 hb htA) (aux_lt_lem_383 hβ hy)
  set m := max (max (S.aux_sym_6643 ((u 0 + u 1) / u 3)) (S.aux_sym_6643 (aux_sym_6470 D u)))
      (max (S.aux_sym_6643 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.aux_sym_6643 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) with hm
  have aux_sym_4348 : S.aux_sym_6643 ((u 0 + u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm : S.aux_sym_6643 (aux_sym_6470 D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have h_step_6429 : S.aux_sym_6643 (D ((u 0 + u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have h_step_50446 : S.aux_sym_6643 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := aux_lt_lem_1120 hb h_step_36657
  have h_step_10953 := aux_lt_lem_1120 hβ h_step_36657
  have hTm : S.aux_sym_6643 (D (aux_sym_6470 D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx : S.aux_sym_6643 ((u 0 + u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have h_step_46423 : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have h_step_46571 : D ((u 0 + u 1) / u 3) = lam D u * (D ((u 0 + u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have h_step_28697 : D (D ((u 0 + u 1) / u 3) / lam D u) =
        lam D u * (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have h_step_19624 : aux_sym_6470 D u = (D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3) /
        ((u 0 + u 1) / u 3 - u 1 / u 3) := by
      rw [aux_sym_6470, hq]
      exact eq_of_derivation_lem_489 D _ _ _ _ hx0 h_step_46423 hl h_step_14152 h_step_46571
    rw [h_step_19624, eq_of_derivation_lem_785 D _ _ _ _ _ h_step_46423 hl h_step_14152 h_step_46571 h_step_28697, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ h_step_50446 h_step_6429
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ h_step_6429 aux_sym_4348)
        (Valuation.map_sub_le _ h_step_10953.le hx1.le)
  have hK : φ * D (aux_sym_6470 D u) = φ * D (u 1 / u 3) / (u 1 / u 3) * (D (aux_sym_6470 D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [aux_sym_6470, hl]
    · rw [h_step_14152]
      field_simp
  refine ⟨aux_lt_lem_717 aux_sym_5848 ?_ aux_sym_3668 hT.1, aux_lt_lem_717 aux_sym_5848 ?_ aux_sym_3668 hT.1⟩
  · have aux_sym_8526 : (-(u 1 / u 3 * aux_sym_3429 D (S.δ d) u 0)) - (-(u 1 / u 3 * aux_sym_3429 D S.δ0 u 0)) =
        -(u 1 / u 3) * ((S.δ d (aux_sym_6470 D u) - S.δ0 (aux_sym_6470 D u) - φ * D (aux_sym_6470 D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
            (D (aux_sym_6470 D u) / lam D u)) := by
      simp only [aux_sym_3429, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3)) * hK
    rw [aux_sym_8526, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have aux_sym_8526 : (2 * (u 1 * aux_sym_8883 D (S.δ d) u / lam D u)) - (2 * (u 1 * aux_sym_8883 D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0 + u 1) / u 3) / lam D u) -
        (S.δ d ((u 0 + u 1) / u 3) - S.δ0 ((u 0 + u 1) / u 3) - φ * D ((u 0 + u 1) / u 3)) := by
      simp only [aux_sym_8883, aux_sym_4775, symbol]
      rw [h_step_14152]
      field_simp
      ring
    rw [aux_sym_8526]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) h_step_6429
    · exact (he _).trans (mul_le_mul' le_rfl aux_sym_4348)

theorem aux_lt_lem_83 {a b : Γ} (h : a ^ 2 < b) : a ^ 4 < b ^ 2 := by
  have h' : (a ^ 2) ^ 2 < b ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'

theorem eq_of_derivation_lem_228 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (aux_sym_648 u) = -lam D u := by
  have he : (aux_sym_648 u) 1 / (aux_sym_648 u) 3 = (u 1 / u 3)⁻¹ := by
    simp [aux_sym_648, inv_div]
  simp only [lam, aux_sym_165, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_379 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (hb : 1 + (u 0 + u 1) / u 3 ≠ 0) :
    aux_sym_6470 D (aux_sym_648 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : (aux_sym_648 u) 0 / (aux_sym_648 u) 1 = -(1 + (u 0 + u 1) / u 3) := by
    simp only [aux_sym_648]
    simp
    field_simp
    linear_combination hs
  rw [aux_sym_6470, h23, eq_of_derivation_lem_228 (hu.ne 1) h3]
  have hb' : -(1 + (u 0 + u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [aux_sym_165, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl : lam D u = 0
  · simp [hl]
  · field_simp

theorem lt_of_derivation_lem_142 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    ∀ d, S.aux_sym_6643 ((aux_sym_3429 D (S.δ d) (aux_sym_648 u) 0) - (aux_sym_3429 D S.δ0 (aux_sym_648 u) 0)) ^ 4 < aux_sym_6666 D S.aux_sym_6643 S.δ0 u := by
  intro d
  obtain ⟨h_step_4088, -, h_step_35486, h_step_36472⟩ := lt_of_derivation_lem_30 hu S hN aux_sym_5944 hT hM
  obtain ⟨-, -, h_step_23845, -, h_step_8675, -⟩ := hN
  have h_step_17688 := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    simpa using hφ g
  have h_step_31538 : S.aux_sym_6643 2 ≤ 1 := by
    have := S.aux_sym_6643.map_add 1 1
    rwa [one_add_one_eq_two, S.aux_sym_6643.map_one, max_self] at this
  have h_step_41701 : S.aux_sym_6643 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_step_36657 : Θ ≤ 1 := h_step_8675.le
  have h_step_13577 : ∀ a : Γ, a ^ 2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le h_step_36657) (not_lt.mpr (one_le_pow₀ hc))
  have hb1 : S.aux_sym_6643 (1 + (u 0 + u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (h_step_13577 _ h_step_4088)
  have aux_sym_989 : 1 + (u 0 + u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have h_step_20935 := eq_of_derivation_lem_379 (K := K) (D := D) hu aux_sym_989
  have aux_sym_6910 := eq_of_derivation_lem_228 (K := K) (D := D) h1 h3
  set aux_sym_1749 := (u 0 + u 1) / u 3 with h_step_51704
  set β := D aux_sym_1749 / lam D u with hβ
  set γ := D β / lam D u with hγ
  set aux_sym_1948 := aux_sym_6470 D (aux_sym_648 u) with h_step_11955
  set x' := (aux_sym_648 u) 1 / (aux_sym_648 u) 3 with hx'
  have h_step_13186 : x' ≠ 0 := by simp [x', aux_sym_648, h1, h3]
  set h_step_23911 := lam D (aux_sym_648 u) with h_step_4635
  set E := D aux_sym_1948 / h_step_23911 with hE
  have h_step_34158 : E = γ / (1 + aux_sym_1749) - β ^ 2 / (1 + aux_sym_1749) ^ 2 := by
    rw [hE, h_step_20935, aux_sym_6910]
    by_cases hl : lam D u = 0
    · simp [hβ, hγ, hl]
    · have h_step_46571 : D aux_sym_1749 = β * lam D u := by rw [hβ]; field_simp
      have h_step_28697 : D β = γ * lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, h_step_46571, h_step_28697]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key : D aux_sym_1948 = h_step_23911 * E := by
    by_cases hl : h_step_23911 = 0
    · have : aux_sym_1948 = 0 := by
        simp only [aux_sym_1948, aux_sym_6470]
        rw [show lam D (aux_sym_648 u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc : aux_sym_3429 D (S.δ d) (aux_sym_648 u) 0 - aux_sym_3429 D S.δ0 (aux_sym_648 u) 0 =
      (S.δ d aux_sym_1948 - S.δ0 aux_sym_1948 - φ * D aux_sym_1948) - (S.δ d x' - S.δ0 x' - φ * D x') / x' * E +
        φ * (D aux_sym_1948 - D x' / x' * E) := by
    show (S.δ d aux_sym_1948 - S.δ d x' / x' * D aux_sym_1948 / h_step_23911 + 0 * aux_sym_1948 * 2 * aux_sym_8124 D (S.δ d) (aux_sym_648 u)) -
      (S.δ0 aux_sym_1948 - S.δ0 x' / x' * D aux_sym_1948 / h_step_23911 + 0 * aux_sym_1948 * 2 * aux_sym_8124 D S.δ0 (aux_sym_648 u)) = _
    rw [hE]
    ring
  have hz : D aux_sym_1948 - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.aux_sym_6643 β) (max (S.aux_sym_6643 γ) (S.aux_sym_6643 β ^ 2)) with h_step_20107
  have h_step_28498 : S.aux_sym_6643 aux_sym_1948 = S.aux_sym_6643 β := by
    rw [h_step_20935, map_div₀, Valuation.map_neg, hb1, div_one]
  have h_step_5862 : S.aux_sym_6643 E ≤ max (S.aux_sym_6643 γ) (S.aux_sym_6643 β ^ 2) := by
    rw [h_step_34158]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have aux_sym_5187 : S.aux_sym_6643 ((S.δ d x' - S.δ0 x' - φ * D x') / x') ≤ S.aux_sym_6643 2 := by
    have hx0 : S.aux_sym_6643 x' ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_13186
    rw [map_div₀]
    calc S.aux_sym_6643 (S.δ d x' - S.δ0 x' - φ * D x') / S.aux_sym_6643 x' ≤ S.aux_sym_6643 2 * S.aux_sym_6643 x' / S.aux_sym_6643 x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.aux_sym_6643 2 := by field_simp
  have hdiff : S.aux_sym_6643 ((S.δ d aux_sym_1948 - S.δ0 aux_sym_1948 - φ * D aux_sym_1948) -
      (S.δ d x' - S.δ0 x' - φ * D x') / x' * E) ≤ S.aux_sym_6643 2 * M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' aux_sym_1948).trans ?_
      rw [h_step_28498]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.aux_sym_6643 2 * S.aux_sym_6643 E := by gcongr
        _ ≤ S.aux_sym_6643 2 * M := by
          gcongr
          exact h_step_5862.trans (le_max_right     _ _)
  have hM2 : M ^ 2 < Θ := by
    have h_step_10953 : S.aux_sym_6643 β ^ 2 ≤ 1 := (h_step_35486.trans_le h_step_36657).le
    have h_step_54048 : (S.aux_sym_6643 β ^ 2) ^ 2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le h_step_10953 two_ne_zero) h_step_35486
    rcases max_choice (S.aux_sym_6643 β) (max (S.aux_sym_6643 γ) (S.aux_sym_6643 β ^ 2)) with h | h <;> rw [h_step_20107, h]
    · exact h_step_35486
    · rcases max_choice (S.aux_sym_6643 γ) (S.aux_sym_6643 β ^ 2) with h' | h' <;> rw [h']
      · exact h_step_36472
      · exact h_step_54048
  calc _ ≤ (S.aux_sym_6643 2 * M) ^ 4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.aux_sym_6643 2 ^ 4 * M ^ 4 := mul_pow _ _ _
    _ < S.aux_sym_6643 2 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (aux_lt_lem_83 hM2) (pow_pos (zero_lt_iff.mpr h_step_41701) 4)
    _ ≤ _ := h_step_17688

theorem aux_lt_lem_1290 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))

theorem aux_lt_lem_1056 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = aux_sym_9748 γ')
    (hlt : γ < γ') : aux_sym_6360 γ < aux_sym_6360 γ' := by
  rcases lt_trichotomy (aux_sym_6360 γ) (aux_sym_6360 γ') with hl | hl | hl
  · exact hl
  · exact absurd (aux_eq_lem_3879 h h' hl ho) hlt.ne
  · exact absurd (aux_lt_lem_1290 h' h hl) (not_lt.mpr hlt.le)

theorem eq_of_valuation_sum_lem {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (aux_sym_3145 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) ≤ w (u 3)) :
    aux_sym_9590 w u = u ∧ w (u 3) = aux_sym_4 w u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have h_step_45294 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have h_step_42554 : ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at aux_sym_3145
    exact absurd (aux_sym_3145.trans h) (lt_irrefl _)
  have h32 : ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at h_step_45294
    rw [h_step_45294] at h
    exact absurd ((h.trans aux_sym_3145).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at h_step_45294
    rw [← h_step_45294] at aux_sym_3145
    exact absurd (aux_sym_3145.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [aux_sym_9590, h_step_42554, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp h_step_42554).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl

theorem lt_of_valuation_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h13 : w (u 1) = w (u 3)) (hlt : w (u 0 + u 1) < aux_sym_4 w u) :
    w (u 0 + u 1) < w (u 1) := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have h_step_45294 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hle : w (u 1) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change aux_sym_4 w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← h_step_45294, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt

theorem le_of_derivation_lem_89 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    S.aux_sym_6643 (2 * (u 1 * aux_sym_8883 D S.δ0 u / lam D u)) ^ 4 ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2 * (u 1 * aux_sym_8883 D (S.δ d) u / lam D u)) ^ 2 = S.aux_sym_6643 (2 * (u 1 * aux_sym_8883 D S.δ0 u / lam D u)) ^
      2 * S.w d (u 1 / u 3) := by
  have h_step_21213 : S.aux_sym_6643 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1 : S.aux_sym_6643 (u 1 / u 3) = 1 := (alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM).1
  have h_step_35379 : S.aux_sym_6643 (u 3) ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr (hu.ne 3)
  have h13 : S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_step_35379).mp hx1
  obtain ⟨-, h_step_14694, h_step_8519, -⟩ := hN.2.2.2.2.2.1
  have aux_sym_3145 : S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (u 1) := lt_of_valuation_sum_lem_2 S.aux_sym_6643 hu.eq h13 h_step_14694
  obtain ⟨h_step_50524, aux_sym_1930⟩ := eq_of_valuation_sum_lem S.aux_sym_6643 hu.eq aux_sym_3145 h13.le
  rw [h_step_50524] at h_step_8519
  have h_step_35628 := (h_step_8519 aux_sym_1930).2.2.2.2
  simp only [aux_sym_3145, ↓reduceIte, hx1, mul_one] at h_step_35628
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.aux_sym_6643 (u 1 * aux_sym_8883 D S.δ0 u / lam D u) ^ 4 =
      (S.aux_sym_6643 (u 1 * aux_sym_8883 D S.δ0 u / lam D u) ^ 2) ^ 2 by rw [← pow_mul], h_step_35628]
    exact hT.1
  · intro d hd
    have h_step_42702 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg : aux_sym_6360 (S.aux_sym_6643 (u 0 + u 1)) < aux_sym_6360 (S.aux_sym_6643 (u 1)) :=
      aux_lt_lem_1056 ((S.aux_sym_6643.ne_zero_iff).mpr h_step_42702) ((S.aux_sym_6643.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.aux_sym_4058, S.aux_sym_4058]) aux_sym_3145
    have h_step_36591 : S.w d (u 0 + u 1) < S.w d (u 1) := by
      apply aux_lt_lem_1290 ((S.w d).ne_zero_iff.mpr h_step_42702) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have h_step_20856 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have h_step_52695 : S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr h_step_20856)).mp hd
      exact this.le
    obtain ⟨-, -, h_step_46829, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨h_step_15954, hnd⟩ := eq_of_valuation_sum_lem (S.w d) hu.eq h_step_36591 h_step_52695
    rw [h_step_15954] at h_step_46829
    have h_step_27322 := (h_step_46829 hnd).2.2.2.2
    simp only [h_step_36591, ↓reduceIte] at h_step_27322
    have h_step_38452 : S.w d 2 = S.aux_sym_6643 2 := by
      have h_step_4705 : S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine aux_eq_lem_3879 h_step_4705 h_step_21213 (S.size d 2) ?_
      rw [S.aux_sym_4058, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, h_step_27322, h_step_35628, h_step_38452]
    exact (mul_assoc _ _ _).symm

theorem eq_of_derivation_lem_448 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (g h : F) (hle : ∀ d, aux_sym_9748 (S.w d h) ≤ 2 * aux_sym_9748 (S.w d g)) :
    ∀ d, aux_sym_9748 (S.w d h) = 2 * aux_sym_9748 (S.w d g) := by
  intro d
  classical
  set T : Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg : ∑ᶠ e, aux_sym_9748 (S.w e g) = ∑ e ∈ T, aux_sym_9748 (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh : ∑ᶠ e, aux_sym_9748 (S.w e h) = ∑ e ∈ T, aux_sym_9748 (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs : ∑ e ∈ T, (2 * aux_sym_9748 (S.w e g) - aux_sym_9748 (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn : ∀ e, 0 ≤ 2 * aux_sym_9748 (S.w e g) - aux_sym_9748 (S.w e h) := fun e => by linarith [hle e]
  by_contra aux_sym_8036
  have hmem : d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply aux_sym_8036
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega

theorem lt_of_valuation_lem_17 {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a + b) ^ 2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha

theorem lt_of_valuation_lem_13 {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a - b) ^ 2 < C := by
  rw [sub_eq_add_neg]
  exact lt_of_valuation_lem_17 w ha (by rwa [Valuation.map_neg])

theorem lt_of_valuation_lem_191 {F : Type} [Field F] (w : Valuation F Γ) {e : F} {c m Θ : Γ} (hc : c ≠ 0)
    (he : w e ≤ c * m) (hm : m ^ 2 < Θ) : w e ^ 2 < c ^ 2 * Θ := by
  calc w e ^ 2 ≤ (c * m) ^ 2 := pow_le_pow_left₀ zero_le he 2
    _ = c ^ 2 * m ^ 2 := mul_pow _ _ _
    _ < c ^ 2 * Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)

theorem aux_lt_lem_1228 {a b Θ : Γ} (ha : a ^ 2 < Θ) (hb : b ^ 2 < Θ) : max a b ^ 2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem eq_zero_of_valuation_lem_41 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2

theorem le_of_valuation_lem_130 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w 2 * w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, eq_zero_of_valuation_lem_41 h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2 : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]

theorem of_derivation_lem_281 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g + h) - δ x * D (g + h) / D x) - (δ g - δ x * D g / D x) - (δ h - δ x * D h / D x) =
      δ (g + h) - δ g - δ h := by
  rw [map_add]; ring

theorem eq_of_derivation_lem_292 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g : F) :
    (δ (-g) - δ x * D (-g) / D x) + (δ g - δ x * D g / D x) = δ (-g) + δ g := by
  rw [map_neg]; ring

theorem eq_of_derivation_lem_723 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g * h) - δ x * D (g * h) / D x) - g * (δ h - δ x * D h / D x) -
      h * (δ g - δ x * D g / D x) = δ (g * h) - g * δ h - h * δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem lt_of_derivation_lem_57 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    S.aux_sym_6643 ((-(u 1 / u 3 * aux_sym_3429 D S.δ0 u 0)) - (u 1 / u 3) * ((S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3) * D (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0 + u 1) /
      u 3) - S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0 + u
      1) / u 3))) ^ 4 < aux_sym_6666 D S.aux_sym_6643 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM
  obtain ⟨hb, htA, hβ, -⟩ := lt_of_derivation_lem_30 hu S hN aux_sym_5944 hT hM
  have hTop := hT.1
  obtain ⟨-, -, h_step_23845, -, h_step_8675, h_step_17529, -⟩ := hN
  obtain ⟨-, hlt, h_step_9969, -⟩ := h_step_17529
  have aux_sym_8036 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have h_step_26305 : S.aux_sym_6643 (u 3) ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr (aux_sym_8036 3)
  have h_step_35383 : S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq h_step_26305] at h
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have hM1 : S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3 : S.aux_sym_6643 (u 3) < aux_sym_4 S.aux_sym_6643 u := by rw [← h_step_35383]; exact h
    have h23 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u := by
      have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0 : S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]; exact S.aux_sym_6643.map_sub_lt hlt h
    have h2 : S.aux_sym_6643 (u 2) < aux_sym_4 S.aux_sym_6643 u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact S.aux_sym_6643.map_sub_lt h23 h3
    have key : ∀ j, S.aux_sym_6643 (u j) < aux_sym_4 S.aux_sym_6643 u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (u i))
    exact (key i).ne hi.symm
  have h_step_36656 : S.aux_sym_6643 (u 3) = aux_sym_4 S.aux_sym_6643 u := h_step_35383.symm.trans hM1
  have h_step_13577 : S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (u 1) := hlt.trans_eq hM1.symm
  have h_step_3689 : aux_sym_9590 S.aux_sym_6643 u = u := by
    have n1 : ¬ S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have aux_sym_6544 : ¬ S.aux_sym_6643 (u 3) < S.aux_sym_6643 (u 2) := not_lt.mpr ((hle 2).trans h_step_36656.ge)
    unfold aux_sym_9590; simp only [n1, aux_sym_6544, ↓reduceIte]; rfl
  rw [h_step_3689] at h_step_9969
  have aux_sym_5952 := (h_step_9969 h_step_36656).2.2.2.2
  simp only [h_step_13577, ↓reduceIte] at aux_sym_5952
  rw [hx1, mul_one] at aux_sym_5952
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have aux_sym_989 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_10306 := aux_sym_8036 0
  have hne1 := aux_sym_8036 1
  have h_step_19760 := aux_sym_8036 3
  have h_step_14152 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl : lam D u = 0 := by simp only [lam, aux_sym_165, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at aux_sym_5952
    exact h_step_23845 aux_sym_5952.symm
  have h_step_15702 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have aux_sym_514 : S.aux_sym_6643 2 ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr h_step_15702
  have h_step_39564 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_16038 : u 1 * aux_sym_8883 D S.δ0 u / lam D u = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [aux_sym_8883, aux_sym_4775, symbol, lam, aux_sym_165]
    field_simp
    ring
  have h_step_12593 : S.aux_sym_6643 (S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) ^ 2 = S.aux_sym_6643 2 ^ 2 * Θ := by
    rw [h_step_16038, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 aux_sym_514)] at aux_sym_5952
    rw [aux_sym_5952, mul_comm]
  have h_step_37657 : aux_sym_6470 D u * ((u 0 + u 1) / u 3 - u 1 / u 3) =
      D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3 := by
    have hy : u 0 / u 1 * (u 1 / u 3) = (u 0 + u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have h_step_12033 := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at h_step_12033
    have hY : D (u 0 / u 1) = (D ((u 0 + u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1 * D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination h_step_12033
    simp only [aux_sym_6470, lam, aux_sym_165]
    rw [hY]
    field_simp
    ring
  have hyc : aux_sym_3429 D S.δ0 u 0 = S.δ0 (aux_sym_6470 D u) - S.δ0 (u 1 / u 3) * D (aux_sym_6470 D u) / D (u 1 / u 3) := by
    simp only [aux_sym_3429, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have h_step_36657 : Θ < 1 := h_step_8675
  have h_step_50534 : ∀ γ : Γ, γ ^ 2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans h_step_36657)
  set x := u 1 / u 3 with hxd
  set b := (u 0 + u 1) / u 3 with aux_sym_7917
  set t := aux_sym_6470 D u with htd
  set β := D b / lam D u with h_step_38061
  obtain ⟨N, hN⟩ : ∃ N : F → F, N = fun h => S.δ0 h - S.δ0 x * D h / D x := ⟨_, rfl⟩
  have aux_sym_2971 : ∀ h, S.δ0 h - S.δ0 x * D h / D x = N h := fun h => by rw [hN]
  rw [aux_sym_2971 t, aux_sym_2971 β, aux_sym_2971 b]
  rw [aux_sym_2971 b] at h_step_12593
  have hb1 : S.aux_sym_6643 b < 1 := h_step_50534 _ hb
  have h_step_11088 : S.aux_sym_6643 (x - b) = 1 := by rw [S.aux_sym_6643.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have h_step_34151 : S.aux_sym_6643 (b - x) = 1 := by rw [S.aux_sym_6643.map_sub_swap, h_step_11088]
  have h_step_49652 : x - b ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mp (by rw [h_step_11088]; exact one_ne_zero)
  have h_step_10829 : S.aux_sym_6643 (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have h_step_21100 : N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self h_step_14152, mul_one, sub_self]
  have aux_sym_1264 : ∀ g h, S.aux_sym_6643 (S.δ0 (g + h) - S.δ0 g - S.δ0 h) ≤ S.aux_sym_6643 2 * max (S.aux_sym_6643 g) (S.aux_sym_6643 h) :=
    fun g h => by have := S.aux_sym_1668.add g h; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ g h, S.aux_sym_6643 (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) ≤
      S.aux_sym_6643 2 * (S.aux_sym_6643 g * S.aux_sym_6643 h) :=
    fun g h => by have := S.aux_sym_1668.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := le_of_valuation_lem_130 S.aux_sym_1668
  have aux_sym_10280 : S.aux_sym_6643 (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have e : N (t * (b - x)) - t * N (b - x) - (b - x) * N t =
        S.δ0 (t * (b - x)) - t * S.δ0 (b - x) - (b - x) * S.δ0 t := by
      rw [hN]; exact eq_of_derivation_lem_723 D S.δ0 x t (b - x)
    rw [e]
    refine lt_of_valuation_lem_191 S.aux_sym_6643 aux_sym_514 ?_ htA
    have := hmul t (b - x); rwa [h_step_34151, mul_one] at this
  have E2 : S.aux_sym_6643 (N (β + -b) - N β - N (-b)) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have e : N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact of_derivation_lem_281 D S.δ0 x β (-b)
    rw [e]
    refine lt_of_valuation_lem_191 S.aux_sym_6643 aux_sym_514 (aux_sym_1264 β (-b)) (aux_lt_lem_1228 hβ ?_)
    rwa [Valuation.map_neg]
  have aux_sym_2639 : S.aux_sym_6643 (N (-b) + N b) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have e : N (-b) + N b = S.δ0 (-b) + S.δ0 b := by
      rw [hN]; exact eq_of_derivation_lem_292 D S.δ0 x b
    rw [e]
    exact lt_of_valuation_lem_191 S.aux_sym_6643 aux_sym_514 (hneg b) hb
  have aux_sym_6929 : S.aux_sym_6643 (t * (N (b + -x) - N b - N (-x))) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have e : N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact of_derivation_lem_281 D S.δ0 x b (-x)
    rw [e]
    refine lt_of_valuation_lem_191 S.aux_sym_6643 aux_sym_514 ?_ htA
    have h1 := aux_sym_1264 b (-x)
    rw [h_step_10829, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.aux_sym_6643 2)]
    exact mul_le_mul' le_rfl h1
  have aux_sym_3065 : S.aux_sym_6643 (t * (N (-x) + N x)) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have e : N (-x) + N x = S.δ0 (-x) + S.δ0 x := by
      rw [hN]; exact eq_of_derivation_lem_292 D S.δ0 x x
    rw [e]
    refine lt_of_valuation_lem_191 S.aux_sym_6643 aux_sym_514 ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.aux_sym_6643 2)]
    exact mul_le_mul' le_rfl h1
  have E6 : S.aux_sym_6643 (t * N b) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    rw [map_mul, mul_pow, h_step_12593]
    refine mul_lt_of_lt_one_left ?_ (htA.trans h_step_36657)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 aux_sym_514) h_step_23845)
  have h1 : N (t * (b - x)) = N (β + -b) := by rw [h_step_37657, sub_eq_add_neg]
  have h2 : N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have h_step_47545 : (b - x) * N t - (N β - N b) =
      (N (β + -b) - N β - N (-b)) + (N (-b) + N b) - t * N b - t * (N (-x) + N x) -
        t * (N (b + -x) - N b - N (-x)) - (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) := by
    linear_combination h1 - t * h2 + t * h_step_21100
  have hR : S.aux_sym_6643 ((b - x) * N t - (N β - N b)) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    rw [h_step_47545]
    exact lt_of_valuation_lem_13 _ (lt_of_valuation_lem_13 _ (lt_of_valuation_lem_13 _ (lt_of_valuation_lem_13 _
      (lt_of_valuation_lem_17 _ E2 aux_sym_2639) E6) aux_sym_3065) aux_sym_6929) aux_sym_10280
  have hgoal : -(x * N t) - x * (N β - N b) / (x - b) =
      x / (x - b) * ((b - x) * N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, h_step_11088, div_one, one_mul]
  calc S.aux_sym_6643 ((b - x) * N t - (N β - N b)) ^ 4
        = (S.aux_sym_6643 ((b - x) * N t - (N β - N b)) ^ 2) ^ 2 := by rw [← pow_mul]
    _ < (S.aux_sym_6643 2 ^ 2 * Θ) ^ 2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.aux_sym_6643 2 ^ 4 * Θ ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u := hTop

theorem lt_of_valuation_lem_161 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} {T : Γ}
    (ha : w a ^ 2 < T) (hc : w c ^ 2 < T) : w (a + c) ^ 2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption

theorem lt_of_valuation_lem_69 {F : Type} [Field F] (w : Valuation F Γ) {a : F} {e s Θ : Γ}
    (he : e ≠ 0) (ha : w a ≤ e * s) (hs : s ^ 2 < Θ) : w a ^ 2 < e ^ 2 * Θ := by
  calc w a ^ 2 ≤ (e * s) ^ 2 := pow_le_pow_left₀ zero_le ha 2
    _ = e ^ 2 * s ^ 2 := mul_pow e s 2
    _ < e ^ 2 * Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))

theorem le_of_valuation_lem_342 {F : Type} [Field F] (w : Valuation F Γ) {A B C : F} {e : Γ}
    (h : w (A - B - C) ≤ e) (hA : w A ≤ e) (hB : w B ≤ e) : w C ≤ e := by
  have : C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h

theorem eq_zero_of_valuation_lem_35 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

theorem le_of_valuation_lem_305 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h

theorem le_of_valuation_derivation_lem_359 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a * c) - a * N c - c * N a) ≤ w 2 * (w a * w c) := by
  have e : N (a * c) - a * N c - c * N a = δ (a * c) - a * δ c - c * δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c

theorem le_of_valuation_derivation_lem_373 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a + c) - N a - N c) ≤ w 2 * max (w a) (w c) := by
  have e : N (a + c) - N a - N c = δ (a + c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c

theorem eq_of_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (h_step_14152 : D x ≠ 0) (hb : 1 + b ≠ 0) :
    aux_sym_165 D (-(1 + b)) / aux_sym_165 D x⁻¹ = -(D b / aux_sym_165 D x) / (1 + b) := by
  have hb' : -(1 + b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [aux_sym_165, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp

theorem of_derivation_lem_65 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x t j : F) (hx : x ≠ 0) (h_step_14152 : D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹ * D t / aux_sym_165 D x⁻¹ + 0 * t * 2 * j =
      (δ t - δ x * D t / D x) + (δ x / x + x * δ x⁻¹) * (D t / aux_sym_165 D x) := by
  simp only [aux_sym_165, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring

theorem eq_of_derivation_lem_266 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (β h l : F) (hh : h ≠ 0) (hl : l ≠ 0) (hD : D h = β * l) :
    D (-β / h) / l = -(D β / l) / h + β ^ 2 / h ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem lt_of_valuation_lem_187 {F : Type} [Field F] (w : Valuation F Γ) {T : Γ}
    (aux_sym_4826 nb aux_sym_6823 aux_sym_10014 n1 h_step_5930 aux_sym_1948 h E dt : F) (hh : h ≠ 0) (hw : w h = 1)
    (h1 : w (aux_sym_6823 - aux_sym_1948 * aux_sym_10014 - h * aux_sym_4826) ^ 2 < T) (h2 : w (nb + aux_sym_6823) ^ 2 < T)
    (h3 : w (aux_sym_1948 * (aux_sym_10014 - n1 - h_step_5930)) ^ 2 < T) (h4 : w (aux_sym_1948 * n1) ^ 2 < T)
    (h5 : w (aux_sym_1948 * h_step_5930) ^ 2 < T) (aux_sym_10106 : w (E * dt) ^ 2 < T) :
    w (aux_sym_4826 + E * dt + nb / h) ^ 2 < T := by
  have e : aux_sym_4826 + E * dt + nb / h = -(aux_sym_6823 - aux_sym_1948 * aux_sym_10014 - h * aux_sym_4826) / h + (nb + aux_sym_6823) / h +
      -(aux_sym_1948 * (aux_sym_10014 - n1 - h_step_5930)) / h + -(aux_sym_1948 * n1) / h + -(aux_sym_1948 * h_step_5930) / h + E * dt := by
    field_simp
    ring
  have hd : ∀ a : F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a : F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine lt_of_valuation_lem_161 w (lt_of_valuation_lem_161 w (lt_of_valuation_lem_161 w
    (lt_of_valuation_lem_161 w (lt_of_valuation_lem_161 w ?_ ?_) ?_) ?_) ?_) aux_sym_10106
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]

theorem lt_of_derivation_lem_55 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    S.aux_sym_6643 ((aux_sym_3429 D S.δ0 (aux_sym_648 u) 0) + (S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3) * D
      (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1 + ((u 0 + u 1) / u 3))) ^ 4 < aux_sym_6666 D
      S.aux_sym_6643 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM
  obtain ⟨hb2, -, h_step_6493, h_step_20397⟩ := lt_of_derivation_lem_30 hu S hN aux_sym_5944 hT hM
  have h_step_17688 := hT.1
  obtain ⟨h_step_14704, -, h_step_23845, -, h_step_8675, h_step_17529, -⟩ := hN
  have ap := S.aux_sym_1668
  have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_51817 : S.aux_sym_6643 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_step_36657 : Θ ≤ 1 := h_step_8675.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h_step_26305 : S.aux_sym_6643 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1 : S.aux_sym_6643 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1 : S.aux_sym_6643 ((u 0 + u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 h_step_36657) (not_lt.mpr (one_le_pow₀ hc))
  have h_step_28637 : S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq h_step_26305] at e
    exact e
  have h_step_21282 : S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1 * S.aux_sym_6643 (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr h_step_26305)
      _ = _ := one_mul _
  have hw0 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_step_28637]; exact h_step_21282),
      Valuation.map_neg]
  have aux_sym_5848 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_step_21282), Valuation.map_neg]
  have hnA : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans h_step_28637).le
      · exact h_step_28637.le
      · exact aux_sym_5848.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ 3)
  have h_step_3689 : aux_sym_9590 S.aux_sym_6643 u = u := by
    have c1 : ¬ S.aux_sym_6643 (u 1) < S.aux_sym_6643 (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2 : ¬ S.aux_sym_6643 (u 3) < S.aux_sym_6643 (u 2) := by rw [aux_sym_5848]; exact lt_irrefl _
    simp only [aux_sym_9590, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, h_step_9969, -⟩ := h_step_17529
  rw [h_step_3689] at hL h_step_9969
  have aux_sym_6910 : lam D u ≠ 0 := fun h => h_step_14704 (by rw [← hL, h, map_zero])
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have h_step_14152 : D (u 1 / u 3) ≠ 0 := fun h => aux_sym_6910 (by simp only [lam, aux_sym_165, h, zero_div])
  have h4 := (h_step_9969 (by rw [hnA])).2.2.2.1
  have h_step_41293 : S.aux_sym_6643 (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_step_41293, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le aux_sym_4595.le)] at h4
  have h_step_14430 : S.aux_sym_6643 (aux_sym_8124 D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N : F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3) * D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have h_step_41701 : (2 : F) ≠ 0 := fun h => h_step_51817 (by rw [h, map_zero])
  have hg0 : u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have h_step_43032 : N (u 0 / u 1) = 2 * (u 0 / u 1) * aux_sym_8124 D S.δ0 u := by
    rw [hN]
    simp only [aux_sym_8124, aux_sym_4775, symbol, lam, aux_sym_165]
    field_simp
  have h_step_17250 : S.aux_sym_6643 (N (u 0 / u 1)) ≤ S.aux_sym_6643 2 := by
    rw [h_step_43032, Valuation.map_mul, Valuation.map_mul, h_step_41293, mul_one]
    exact mul_le_of_le_one_right' h_step_14430
  have hN1 : N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have h_step_10166 : S.aux_sym_6643 (N 1) ≤ S.aux_sym_6643 2 := hN1 ▸ le_of_valuation_lem_305 ap
  have aux_sym_6804 : N 0 = 0 := by rw [hN, eq_zero_of_valuation_lem_35 ap, map_zero]; simp
  have h_step_21100 : N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self h_step_14152, mul_one, sub_self]
  have hX : u 1 / u 3 * (u 3 / u 1) = 1 := by field_simp
  have h_step_9326 : S.aux_sym_6643 (u 3 / u 1) = 1 := by rw [Valuation.map_div, h_step_28637, div_self h_step_26305]
  have h_step_7149 : S.aux_sym_6643 (N (u 3 / u 1)) ≤ S.aux_sym_6643 2 := by
    have hm := le_of_valuation_derivation_lem_359 D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, h_step_21100, mul_zero, sub_zero, hx1, h_step_9326, mul_one, mul_one] at hm
    have e : u 1 / u 3 * N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3 * N (u 3 / u 1)) := by ring
    have := S.aux_sym_6643.map_sub_le h_step_10166 hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0 : u 0 / u 1 + 1 = (u 0 + u 1) / u 3 * (u 3 / u 1) := by field_simp
  have h_step_1094 : S.aux_sym_6643 (N ((u 0 + u 1) / u 3 * (u 3 / u 1))) ≤ S.aux_sym_6643 2 := by
    have ha := le_of_valuation_derivation_lem_373 D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [h_step_41293, map_one, max_self, mul_one, hI0] at ha
    have e : N ((u 0 + u 1) / u 3 * (u 3 / u 1)) = (N ((u 0 + u 1) / u 3 * (u 3 / u 1)) -
        N (u 0 / u 1) - N 1) + N (u 0 / u 1) + N 1 := by ring
    rw [e]
    exact S.aux_sym_6643.map_add_le (S.aux_sym_6643.map_add_le ha h_step_17250) h_step_10166
  have h_step_37105 : S.aux_sym_6643 (N ((u 0 + u 1) / u 3)) ≤ S.aux_sym_6643 2 := by
    have hm := le_of_valuation_derivation_lem_359 D ap (u 1 / u 3) N hN ((u 0 + u 1) / u 3) (u 3 / u 1)
    rw [h_step_9326, mul_one] at hm
    have hB : S.aux_sym_6643 ((u 0 + u 1) / u 3 * N (u 3 / u 1)) ≤ S.aux_sym_6643 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans h_step_7149
    have := le_of_valuation_lem_342 S.aux_sym_6643 (hm.trans (mul_le_of_le_one_right' hb1.le)) h_step_1094 hB
    rwa [Valuation.map_mul, h_step_9326, one_mul] at this
  have h_step_13152 : u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have h_step_16362 : S.aux_sym_6643 (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have aux_sym_989 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_16362
    exact zero_ne_one h_step_16362
  have h_step_16743 : u 2 / u 3 = -(1 + (u 0 + u 1) / u 3) := by
    rw [show u 2 = -(u 0 + u 1 + u 3) by linear_combination hsum]
    field_simp
    ring
  have h_step_20935 : aux_sym_6470 D (aux_sym_648 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
    have := eq_of_derivation_lem_10 D (u 1 / u 3) ((u 0 + u 1) / u 3) hx0 h_step_14152 aux_sym_989
    rw [← h_step_16743, ← h_step_13152] at this
    exact this
  have hg : aux_sym_3429 D S.δ0 (aux_sym_648 u) 0 = N (aux_sym_6470 D (aux_sym_648 u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
        (D (aux_sym_6470 D (aux_sym_648 u)) / lam D u) := by
    have := of_derivation_lem_65 D S.δ0 (u 1 / u 3) (aux_sym_6470 D (aux_sym_648 u)) (aux_sym_8124 D S.δ0 (aux_sym_648 u)) hx0 h_step_14152
    rw [← h_step_13152, ← hN] at this
    exact this
  have hE : S.aux_sym_6643 (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) ≤ S.aux_sym_6643 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, h_step_9326, mul_one, mul_one] at hm
    have e : S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3 * S.δ0 (u 3 / u 1) - u 3 / u 1 * S.δ0 (u 1 / u 3)) := by
      rw [h_step_13152]
      field_simp
      ring
    rw [e]
    exact S.aux_sym_6643.map_sub_le (le_of_valuation_lem_305 ap) (by simpa using hm)
  rw [← hN, hg, h_step_20935]
  set b := (u 0 + u 1) / u 3 with aux_sym_7917
  set β := D b / lam D u with h_step_38061
  set h := 1 + b with h_step_3438
  have h_step_49006 : S.aux_sym_6643 (-β / h) = S.aux_sym_6643 β := by rw [Valuation.map_div, Valuation.map_neg, h_step_16362, div_one]
  have h_step_22690 : -β / h * h = -β := div_mul_cancel₀ _ aux_sym_989
  have hdt := eq_of_derivation_lem_266 D β h (lam D u) aux_sym_989 aux_sym_6910
    (by rw [h_step_3438, map_add, Derivation.map_one_eq_zero, zero_add, h_step_38061, div_mul_cancel₀ _ aux_sym_6910])
  have h_step_10953 : S.aux_sym_6643 β ^ 2 ≤ 1 := h_step_6493.le.trans h_step_36657
  have h_step_25407 : S.aux_sym_6643 (D (-β / h) / lam D u) ^ 2 < Θ := by
    rw [hdt]
    refine lt_of_valuation_lem_161 S.aux_sym_6643 ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, h_step_16362, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, h_step_16362, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.aux_sym_6643 β ^ 2)]; exact mul_le_of_le_one_right' h_step_10953) h_step_6493
  have aux_sym_5336 : S.aux_sym_6643 (N (-β) - -β / h * N h - h * N (-β / h)) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have hm := le_of_valuation_derivation_lem_359 D ap (u 1 / u 3) N hN (-β / h) h
    rw [h_step_22690, h_step_49006, h_step_16362, mul_one] at hm
    exact lt_of_valuation_lem_69 S.aux_sym_6643 h_step_51817 hm h_step_6493
  have aux_sym_5555 : S.aux_sym_6643 (N β + N (-β)) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have ha := le_of_valuation_derivation_lem_373 D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, aux_sym_6804, Valuation.map_neg, max_self] at ha
    have e : N β + N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact lt_of_valuation_lem_69 S.aux_sym_6643 h_step_51817 ha h_step_6493
  have aux_sym_3657 : S.aux_sym_6643 (-β / h * (N h - N 1 - N b)) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    have ha := le_of_valuation_derivation_lem_373 D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine lt_of_valuation_lem_69 S.aux_sym_6643 h_step_51817 ?_ h_step_6493
    rw [Valuation.map_mul, h_step_49006, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have aux_sym_9236 : S.aux_sym_6643 (-β / h * N 1) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    refine lt_of_valuation_lem_69 S.aux_sym_6643 h_step_51817 ?_ h_step_6493
    rw [Valuation.map_mul, h_step_49006, mul_comm]
    exact mul_le_mul_of_nonneg_right h_step_10166 zero_le
  have aux_sym_4183 : S.aux_sym_6643 (-β / h * N b) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    refine lt_of_valuation_lem_69 S.aux_sym_6643 h_step_51817 ?_ h_step_6493
    rw [Valuation.map_mul, h_step_49006, mul_comm]
    exact mul_le_mul_of_nonneg_right h_step_37105 zero_le
  have aux_sym_7150 : S.aux_sym_6643 ((S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u)) ^ 2 < S.aux_sym_6643 2 ^ 2 * Θ := by
    refine lt_of_valuation_lem_69 S.aux_sym_6643 h_step_51817 ?_ h_step_25407
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := lt_of_valuation_lem_187 S.aux_sym_6643 (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    aux_sym_989 h_step_16362 aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150
  refine lt_of_lt_of_le ?_ h_step_17688
  have aux_sym_755 : ∀ a : Γ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by rw [← pow_mul]
  rw [aux_sym_755, aux_sym_755, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero

theorem aux_eq_lem_6127 {F : Type} [Field F] (u0 u1 aux_sym_10939 h_step_28366 h_step_21164 aux_sym_2727 aux_sym_4528 : F) (h1 : u1 ≠ 0)
    (h3 : aux_sym_10939 ≠ 0) (hs : u0 + u1 ≠ 0) (hD : aux_sym_2727 ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (u1 * ((u0 + u1) * ((h_step_28366 * aux_sym_4528 - h_step_21164 * aux_sym_2727) / (u1 / aux_sym_10939 * ((u0 + u1) / aux_sym_10939)) / 2) / (u1 * aux_sym_10939))
      / (aux_sym_2727 / (u1 / aux_sym_10939))) = -(h_step_21164 - h_step_28366 * aux_sym_4528 / aux_sym_2727) := by
  field_simp
  ring

theorem le_of_valuation_lem_391 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 ≤ Y) (hc : w c ^ 4 ≤ Y) : w (a + c) ^ 4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha

theorem lt_of_valuation_lem_185 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 < Y) (hc : w c ^ 4 < Y) : w (a + c) ^ 4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha

theorem lt_of_valuation_lem_132 {F : Type} [Field F] (w : Valuation F Γ) (x b aux_sym_2733 h_step_34744 f g J : F) (Y : Γ)
    (hY : Y ≠ 0) (hx : w x = 1) (hb : w b < 1) (aux_sym_5952 : J = -aux_sym_2733) (hf : w f ^ 4 ≤ Y)
    (hJY : w J ^ 4 ≤ Y) (hG : w (f - x * (h_step_34744 - aux_sym_2733) / (x - b)) ^ 4 < Y)
    (hH : w (g + h_step_34744 / (1 + b)) ^ 4 < Y) : w (f + g - J) ^ 4 < Y := by
  have hxb : w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b : w (1 + b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have h_step_49652 : x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have h_step_35433 : 1 + b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE : w (h_step_34744 - aux_sym_2733) = w (x * (h_step_34744 - aux_sym_2733) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have aux_sym_4384 : w (h_step_34744 - aux_sym_2733) ^ 4 ≤ Y := by
    rw [hE]
    have : x * (h_step_34744 - aux_sym_2733) / (x - b) = f + -(f - x * (h_step_34744 - aux_sym_2733) / (x - b)) := by ring
    rw [this]
    exact le_of_valuation_lem_391 w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have h_step_16038 : w aux_sym_2733 ^ 4 ≤ Y := by
    rw [aux_sym_5952, w.map_neg] at hJY
    exact hJY
  have h_step_11470 : w h_step_34744 ^ 4 ≤ Y := by
    have : h_step_34744 = (h_step_34744 - aux_sym_2733) + aux_sym_2733 := by ring
    rw [this]
    exact le_of_valuation_lem_391 w _ _ Y aux_sym_4384 h_step_16038
  have h_step_34045 : w b ^ 4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have h_step_48149 : 0 < Y := zero_lt_iff.mpr hY
  have h_step_41736 : ∀ m : F, w m ^ 4 ≤ Y → (w b * w m) ^ 4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b ^ 4 * w m ^ 4 ≤ w b ^ 4 * Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left h_step_48149 h_step_34045
  have hR : w (b * (h_step_34744 - aux_sym_2733) / (x - b) + h_step_34744 * b / (1 + b)) ^ 4 < Y := by
    apply lt_of_valuation_lem_185
    · rw [map_div₀, map_mul, hxb, div_one]
      exact h_step_41736 _ aux_sym_4384
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact h_step_41736 _ h_step_11470
  have key : f + g - J = (f - x * (h_step_34744 - aux_sym_2733) / (x - b)) + (g + h_step_34744 / (1 + b)) +
      (b * (h_step_34744 - aux_sym_2733) / (x - b) + h_step_34744 * b / (1 + b)) := by
    rw [aux_sym_5952]
    field_simp
    ring
  rw [key]
  exact lt_of_valuation_lem_185 w _ _ Y (lt_of_valuation_lem_185 w _ _ Y hG hH) hR

theorem lt_of_derivation_lem_113 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hT : auxDef_10785 u S Θ) (hM : AuxNs3684 u S) :
    S.aux_sym_6643 ((-(u 1 / u 3 * aux_sym_3429 D S.δ0 u 0)) + (aux_sym_3429 D S.δ0 (aux_sym_648 u) 0) - (2 * (u 1 * aux_sym_8883 D S.δ0 u / lam
      D u))) ^ 4 < aux_sym_6666 D S.aux_sym_6643 S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM
  have hC := (lt_of_derivation_lem_30 hu S hN aux_sym_5944 hT hM).1
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hb1 : S.aux_sym_6643 ((u 0 + u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have h_step_26305 : S.aux_sym_6643 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13 : S.aux_sym_6643 (u 1) = S.aux_sym_6643 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_step_26305).mp hx1
  have hlt : S.aux_sym_6643 (u 0 + u 1) < S.aux_sym_6643 (u 3) := by
    have : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_26305) hb1
  have aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) := by
    have : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [this, S.aux_sym_6643.map_add_eq_of_lt_left (by rw [S.aux_sym_6643.map_neg, h13]; exact hlt), S.aux_sym_6643.map_neg]
  have h23 : S.aux_sym_6643 (u 2) = S.aux_sym_6643 (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination he
    rw [this, S.aux_sym_6643.map_add_eq_of_lt_left (by rw [S.aux_sym_6643.map_neg, S.aux_sym_6643.map_neg]; exact hlt),
      S.aux_sym_6643.map_neg]
  have h_step_3689 : aux_sym_9590 S.aux_sym_6643 u = u := by simp [aux_sym_9590, aux_sym_3145, h23]
  have h_step_14152 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [h_step_3689, show lam D u = 0 by simp [lam, aux_sym_165, h0], map_zero] at hL
    exact hN.1 hL.symm
  have aux_sym_5952 : 2 * (u 1 * aux_sym_8883 D S.δ0 u / lam D u) = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) := by
    have h_step_15702 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [aux_sym_8883, aux_sym_4775, symbol, lam, aux_sym_165]
    exact aux_eq_lem_6127 _ _ _ _ _ _ _ hu1 hu3 hs h_step_14152 h_step_15702
  have hB := (eq_of_derivation_lem_538 hu S hN aux_sym_5944 hT hM).1
  have hF := (le_of_derivation_lem_89 hu S hN aux_sym_5944 hT hM).1
  have hf : S.aux_sym_6643 (-(u 1 / u 3 * aux_sym_3429 D S.δ0 u 0)) ^ 4 ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u := by
    rw [← hB]
    unfold aux_sym_6666
    exact le_max_left _ _
  have h_step_17688 : aux_sym_6666 D S.aux_sym_6643 S.δ0 u ≠ 0 := by
    have h2 : S.aux_sym_6643 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.aux_sym_6643 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact lt_of_valuation_lem_132 S.aux_sym_6643 (u 1 / u 3) ((u 0 + u 1) / u 3) _ _ _ _ _ _ h_step_17688 hx1 hb1 aux_sym_5952 hf hF
    (lt_of_derivation_lem_57 hu S hN aux_sym_5944 hT hM) (lt_of_derivation_lem_55 hu S hN aux_sym_5944 hT hM)

theorem aux_eq_lem_1268 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' ∧ aux_sym_9748 (γ * γ') = aux_sym_9748 γ + aux_sym_9748 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp

theorem aux_eq_zero_lem_878 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [aux_sym_6360, aux_sym_9748] <;> rfl

theorem aux_eq_lem_3965 {γ : Γ} (h : γ ≠ 0) (n : ℕ) :
    aux_sym_6360 (γ ^ n) = n * aux_sym_6360 γ ∧ aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  induction n with
  | zero => simpa using aux_eq_zero_lem_878
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := aux_eq_lem_1268 (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_iff_lem_1716 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ (aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' < aux_sym_9748 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

theorem lt_of_derivation_lem_23 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hg : g ≠ 0) (hlt : S.aux_sym_6643 h < S.aux_sym_6643 g)
    (d : S.Dir) : S.w d h < S.w d g := by
  by_cases hh : h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [aux_iff_lem_1716 (S.aux_sym_6643.ne_zero_iff.mpr hh) (S.aux_sym_6643.ne_zero_iff.mpr hg), S.aux_sym_4058, S.aux_sym_4058] at hlt
  rw [aux_iff_lem_1716 ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)

theorem lt_of_derivation_alg_hom_lem_13 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (x aux_sym_1305 aux_sym_6713 aux_sym_9461 : F) (fd aux_sym_1573 : S.Dir → F) (a b : S.Dir → Γ) (a0 aux_sym_3389 : Γ)
    (hx1 : S.aux_sym_6643 x = 1) (hxc : ∀ c : K, ¬ S.aux_sym_6643 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.aux_sym_6643 aux_sym_1305 ^ 4) (aux_sym_989 : aux_sym_3389 = S.aux_sym_6643 aux_sym_6713 ^ 4) (hM : max a0 aux_sym_3389 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (aux_sym_1573 d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 aux_sym_3389)
    (h_step_18966 : ∀ d, S.aux_sym_6643 (fd d - aux_sym_1305) ^ 4 < max a0 aux_sym_3389 ∧ S.aux_sym_6643 (aux_sym_1573 d - aux_sym_6713) ^ 4 < max a0 aux_sym_3389)
    (hR : S.aux_sym_6643 (aux_sym_1305 + aux_sym_6713 - aux_sym_9461) ^ 4 < max a0 aux_sym_3389)
    (aux_sym_5952 : S.aux_sym_6643 aux_sym_9461 ^ 4 < max a0 aux_sym_3389) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 aux_sym_3389) ∨ (1 < S.w d x ∧ b d = max a0 aux_sym_3389) := by
  set M := max a0 aux_sym_3389 with h_step_20107
  have h_step_24319 : ∀ γ γ' : Γ, γ ^ 4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum : S.aux_sym_6643 (aux_sym_1305 + aux_sym_6713) ^ 4 < M := by
    have hle : S.aux_sym_6643 (aux_sym_1305 + aux_sym_6713) ≤ max (S.aux_sym_6643 (aux_sym_1305 + aux_sym_6713 - aux_sym_9461)) (S.aux_sym_6643 aux_sym_9461) := by
      have := S.aux_sym_6643.map_add (aux_sym_1305 + aux_sym_6713 - aux_sym_9461) aux_sym_9461
      rwa [sub_add_cancel] at this
    rcases le_total (S.aux_sym_6643 (aux_sym_1305 + aux_sym_6713 - aux_sym_9461)) (S.aux_sym_6643 aux_sym_9461) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) aux_sym_5952
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg : S.aux_sym_6643 aux_sym_1305 = S.aux_sym_6643 aux_sym_6713 := by
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e : M = S.aux_sym_6643 aux_sym_6713 ^ 4 := by
        rw [h_step_20107, ha0, aux_sym_989]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e : M = S.aux_sym_6643 aux_sym_1305 ^ 4 := by
        rw [h_step_20107, ha0, aux_sym_989]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf : M = S.aux_sym_6643 aux_sym_1305 ^ 4 := by rw [h_step_20107, ha0, aux_sym_989, hfg, max_self]
  have hMg : M = S.aux_sym_6643 aux_sym_6713 ^ 4 := by rw [hMf, hfg]
  have aux_sym_706 : aux_sym_1305 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0 : aux_sym_6713 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have h_step_16173 : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have h_step_40240 : ∀ d, aux_sym_6360 (S.w d x) = 0 := fun d => by rw [S.size, hx1, aux_eq_zero_lem_878.1]
  have hfd : ∀ d, S.w d (fd d) = S.w d aux_sym_1305 := fun d => by
    have h0 : S.aux_sym_6643 (fd d - aux_sym_1305) < S.aux_sym_6643 aux_sym_1305 := (h_step_24319 _ _).mp (by rw [← hMf]; exact (h_step_18966 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (lt_of_derivation_lem_23 S aux_sym_706 h0 d)
    rwa [sub_add_cancel] at this
  have hgf : ∀ d, S.w d aux_sym_6713 = S.w d aux_sym_1305 := fun d => by
    have h0 : S.aux_sym_6643 (aux_sym_1305 + aux_sym_6713) < S.aux_sym_6643 aux_sym_1305 := (h_step_24319 _ _).mp (by rw [← hMf]; exact hsum)
    have h1 : S.w d (aux_sym_1305 + aux_sym_6713) < S.w d (-aux_sym_1305) := by
      rw [Valuation.map_neg]
      exact lt_of_derivation_lem_23 S aux_sym_706 h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e : aux_sym_1305 + aux_sym_6713 + -aux_sym_1305 = aux_sym_6713 := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd : ∀ d, S.w d (aux_sym_1573 d) = S.w d aux_sym_1305 := fun d => by
    have h0 : S.aux_sym_6643 (aux_sym_1573 d - aux_sym_6713) < S.aux_sym_6643 aux_sym_6713 := (h_step_24319 _ _).mp (by rw [← hMg]; exact (h_step_18966 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (lt_of_derivation_lem_23 S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF : ∀ d, S.w d aux_sym_1305 ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr aux_sym_706
  have h_step_24998 : aux_sym_6360 M = 4 * aux_sym_6360 (S.aux_sym_6643 aux_sym_1305) ∧ aux_sym_9748 M = 0 := by
    have e := aux_eq_lem_3965 (S.aux_sym_6643.ne_zero_iff.mpr aux_sym_706) 4
    rw [hMf, e.1, e.2, S.aux_sym_4058]
    norm_num
  have key : ∀ d, a d ≠ 0 ∧ aux_sym_6360 (a d) = aux_sym_6360 M ∧
      (S.w d x ≤ 1 → aux_sym_9748 (a d) + 2 * aux_sym_9748 (S.w d x) = 4 * aux_sym_9748 (S.w d aux_sym_1305)) ∧
      aux_sym_9748 (S.w d x) ≤ 2 * aux_sym_9748 (S.w d aux_sym_1305) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr h_step_16173
    have h_step_54988 : max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have aux_sym_5150 : a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have aux_sym_7917 : b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := aux_eq_lem_1268 (mul_ne_zero aux_sym_5150 (pow_ne_zero 2 hX)) (pow_ne_zero 2 h_step_54988)
    have e2 := aux_eq_lem_1268 aux_sym_5150 (pow_ne_zero 2 hX)
    have aux_sym_7858 := aux_eq_lem_3965 hX 2
    have aux_sym_755 := aux_eq_lem_3965 h_step_54988 2
    have aux_sym_6595 := aux_eq_lem_3965 (hF d) 4
    have aux_sym_8197 := aux_eq_lem_1268 aux_sym_7917 (pow_ne_zero 2 h_step_54988)
    have la := congrArg aux_sym_6360 ha
    have aux_sym_10762 := congrArg aux_sym_9748 ha
    have lb := congrArg aux_sym_6360 hb
    have aux_sym_6407 := congrArg aux_sym_9748 hb
    rw [e1.1, e2.1, aux_sym_7858.1, aux_sym_755.1, aux_sym_6595.1] at la
    rw [e1.2, e2.2, aux_sym_7858.2, aux_sym_755.2, aux_sym_6595.2] at aux_sym_10762
    rw [aux_sym_8197.1, aux_sym_755.1, aux_sym_6595.1] at lb
    rw [aux_sym_8197.2, aux_sym_755.2, aux_sym_6595.2] at aux_sym_6407
    have hlm : aux_sym_6360 (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, h_step_40240]
      · rw [max_eq_left h, aux_eq_zero_lem_878.1]
    rw [hlm, h_step_40240, S.size] at la
    rw [hlm, S.size] at lb
    have hla : aux_sym_6360 (a d) = aux_sym_6360 M := by
      rw [h_step_24998.1]
      push_cast at la
      linarith
    have hlb : aux_sym_6360 (b d) = aux_sym_6360 M := by
      rw [h_step_24998.1]
      push_cast at lb
      linarith
    have h_step_25904 : 0 ≤ aux_sym_9748 (a d) := by
      have := aux_le_lem_7431 aux_sym_5150 hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [h_step_24998.2] at this
    have h_step_55938 : 0 ≤ aux_sym_9748 (b d) := by
      have := aux_le_lem_7431 aux_sym_7917 hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [h_step_24998.2] at this
    push_cast at aux_sym_10762 aux_sym_6407
    refine ⟨aux_sym_5150, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, aux_eq_zero_lem_878.2] at aux_sym_10762
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, aux_eq_zero_lem_878.2] at aux_sym_10762
        linarith
      · rw [max_eq_right h] at aux_sym_6407
        linarith
  have heq := eq_of_derivation_lem_448 S aux_sym_1305 x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (lt_of_derivation_alg_hom_lem_6 S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr h_step_16173
  have hlt : S.w d x < 1 := by
    rw [aux_iff_lem_1716 hX one_ne_zero, h_step_40240, aux_eq_zero_lem_878.1, aux_eq_zero_lem_878.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have aux_sym_1338 : aux_sym_9748 (a d) = 0 := by linarith
  exact aux_eq_lem_3879 (key d).1 hM (key d).2.1 (by rw [aux_sym_1338, h_step_24998.2])

theorem aux_sym_727 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    aux_sym_6360 γ ≤ aux_sym_6360 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le

theorem aux_lt_lem_419 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (aux_sym_727 h' h (not_lt.mp hc)) (not_le.mpr hl)

theorem lt_of_derivation_lem_115 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hlt : S.aux_sym_6643 g < S.aux_sym_6643 h)
    (d : S.Dir) : S.w d g < S.w d h := by
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh : h ≠ 0 := S.aux_sym_6643.ne_zero_iff.mp aux_sym_8602
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0 : S.aux_sym_6643 g ≠ 0 := S.aux_sym_6643.ne_zero_iff.mpr hg
  have hl : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
    rcases lt_or_eq_of_le (aux_sym_727 hg0 aux_sym_8602 hlt.le) with h1 | h1
    · exact h1
    · exact absurd (aux_eq_lem_3879 hg0 aux_sym_8602 h1 (by rw [S.aux_sym_4058, S.aux_sym_4058])) hlt.ne
  apply aux_lt_lem_419 ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl

theorem aux_lt_lem_56 {γ γ' : Γ} (h : γ ^ 4 < γ' ^ 4) : γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h

theorem aux_eq_lem_11762 (γ : Γ) : γ ^ 4 = (γ ^ 2) ^ 2 := by
  rw [← pow_mul]

theorem lt_of_valuation_lem_156 {F : Type} [Field F] (v : Valuation F Γ) {a b : F} {M : Γ}
    (ha : v a ^ 4 < M) (hb : v b ^ 4 < M) : v (a + b) ^ 4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha

theorem lt_of_derivation_alg_hom_lem_7 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (x aux_sym_1305 aux_sym_6713 aux_sym_9461 : F) (fd aux_sym_1573 : S.Dir → F) (a b : S.Dir → Γ) (a0 aux_sym_3389 : Γ)
    (hx1 : S.aux_sym_6643 x = 1) (hxc : ∀ c : K, ¬ S.aux_sym_6643 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.aux_sym_6643 aux_sym_1305 ^ 4) (aux_sym_989 : aux_sym_3389 = S.aux_sym_6643 aux_sym_6713 ^ 4) (hM : max a0 aux_sym_3389 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (aux_sym_1573 d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 aux_sym_3389)
    (h_step_18966 : ∀ d, S.aux_sym_6643 (fd d - aux_sym_1305) ^ 4 < max a0 aux_sym_3389 ∧ S.aux_sym_6643 (aux_sym_1573 d - aux_sym_6713) ^ 4 < max a0 aux_sym_3389)
    (hR : S.aux_sym_6643 (aux_sym_1305 + aux_sym_6713 - aux_sym_9461) ^ 4 < max a0 aux_sym_3389)
    (aux_sym_5860 : S.Dir → F) (aux_sym_5952 : S.aux_sym_6643 aux_sym_9461 ^ 4 = max a0 aux_sym_3389)
    (h_step_27322 : ∀ d, S.w d x < 1 → S.w d (aux_sym_5860 d) ^ 2 = S.aux_sym_6643 aux_sym_9461 ^ 2 * S.w d x)
    (h_step_49769 : ∀ d, S.aux_sym_6643 (aux_sym_5860 d - aux_sym_9461) ^ 4 < max a0 aux_sym_3389) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 aux_sym_3389) ∨ (1 < S.w d x ∧ b d = max a0 aux_sym_3389) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have h_step_14272 : ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have h_step_12853 : ∀ d, S.aux_sym_6643 (aux_sym_5860 d) = S.aux_sym_6643 aux_sym_9461 := by
    intro d
    have h1 : S.aux_sym_6643 (aux_sym_5860 d - aux_sym_9461) < S.aux_sym_6643 aux_sym_9461 := aux_lt_lem_56 (by rw [aux_sym_5952]; exact h_step_49769 d)
    have h2 := S.aux_sym_6643.map_add_eq_of_lt_left h1
    rwa [show aux_sym_9461 + (aux_sym_5860 d - aux_sym_9461) = aux_sym_5860 d by ring] at h2
  have hJx : ∀ d, S.w d x < 1 → S.w d (aux_sym_5860 d) ^ 4 = max a0 aux_sym_3389 * S.w d x ^ 2 := by
    intro d hd
    rw [aux_eq_lem_11762, h_step_27322 d hd, mul_pow, ← aux_eq_lem_11762, aux_sym_5952]
  have h_step_41736 : ∀ d e, S.aux_sym_6643 e ^ 4 < max a0 aux_sym_3389 → S.w d e < S.w d (aux_sym_5860 d) := by
    intro d e he
    apply lt_of_derivation_lem_115 S _ d
    rw [h_step_12853 d]
    exact aux_lt_lem_56 (by rw [aux_sym_5952]; exact he)
  obtain ⟨⟨dp, aux_sym_4142⟩, ⟨aux_sym_9322, h_step_24935⟩⟩ := lt_of_derivation_alg_hom_lem_6 S x hx1.le hxc
  have hxz : S.w aux_sym_9322 x < 1 := by
    by_contra hc
    have h1 := aux_le_lem_7431 (S.aux_sym_6643.ne_zero_iff.mpr hx0) (h_step_14272 aux_sym_9322) (S.size aux_sym_9322 x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.aux_sym_4058] at h1
    omega
  have hxp : 1 < S.w dp x := by
    by_contra hc
    have h1 := aux_le_lem_7431 (h_step_14272 dp) (S.aux_sym_6643.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.aux_sym_4058] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 aux_sym_3389) with h_step_43635 | h_step_43635
  ·
    have h_step_56129 : S.aux_sym_6643 aux_sym_6713 ^ 4 = max a0 aux_sym_3389 := by rw [← aux_sym_989]; exact h_step_43635
    have hg0 : S.aux_sym_6643 aux_sym_6713 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at h_step_56129
      exact hM h_step_56129.symm
    have h_step_12876 : aux_sym_6713 ≠ 0 := S.aux_sym_6643.ne_zero_iff.mp hg0
    have hgd : ∀ d, S.w d (aux_sym_1573 d) = S.w d aux_sym_6713 := by
      intro d
      have h1 : S.aux_sym_6643 (aux_sym_1573 d - aux_sym_6713) < S.aux_sym_6643 aux_sym_6713 := aux_lt_lem_56 (by rw [h_step_56129]; exact (h_step_18966 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (lt_of_derivation_lem_115 S h1 d)
      rwa [show aux_sym_6713 + (aux_sym_1573 d - aux_sym_6713) = aux_sym_1573 d by ring] at h2
    have hP : ∀ d, S.w d aux_sym_6713 ^ 4 ≤ max a0 aux_sym_3389 * S.w d x ^ 2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd : S.w d (fd d) ≤ S.w d (aux_sym_5860 d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE : S.aux_sym_6643 (fd d + aux_sym_1573 d - aux_sym_5860 d) ^ 4 < max a0 aux_sym_3389 := by
          have e : fd d + aux_sym_1573 d - aux_sym_5860 d =
              (fd d - aux_sym_1305) + ((aux_sym_1573 d - aux_sym_6713) + ((aux_sym_1305 + aux_sym_6713 - aux_sym_9461) + -(aux_sym_5860 d - aux_sym_9461))) := by ring
          rw [e]
          exact lt_of_valuation_lem_156 _ (h_step_18966 d).1 (lt_of_valuation_lem_156 _ (h_step_18966 d).2
            (lt_of_valuation_lem_156 _ hR (by rw [Valuation.map_neg]; exact h_step_49769 d)))
        have h_step_2978 : S.w d (aux_sym_1573 d) ≤ S.w d (aux_sym_5860 d) := by
          have e : aux_sym_1573 d = (aux_sym_5860 d - fd d) + (fd d + aux_sym_1573 d - aux_sym_5860 d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (h_step_41736 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le h_step_2978 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have aux_sym_7917 : b dp ≠ max a0 aux_sym_3389 := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 aux_sym_3389 := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) aux_sym_7917
    have hstrict : S.w dp aux_sym_6713 ^ 4 < max a0 aux_sym_3389 * S.w dp x ^ 2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (h_step_14272 dp)))
    have hy : aux_sym_6713 ^ 2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 h_step_12876) hx0
    have hconv : ∀ d, S.w d (aux_sym_6713 ^ 2 / x) ≤ S.aux_sym_6643 (aux_sym_6713 ^ 2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (h_step_14272 d))]
      apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) zero_le
      rw [← aux_eq_lem_11762, mul_pow, ← aux_eq_lem_11762, h_step_56129]
      exact hP d
    have aux_sym_10493 := flat S _ hy hconv
    have hlt : S.w dp (aux_sym_6713 ^ 2 / x) < S.aux_sym_6643 (aux_sym_6713 ^ 2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (h_step_14272 dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← aux_eq_lem_11762, mul_pow, ← aux_eq_lem_11762, h_step_56129]
      exact hstrict
    exact absurd (aux_sym_10493 dp) hlt.ne
  ·
    refine ⟨aux_sym_9322, Or.inl ⟨hxz, ?_⟩⟩
    have hg : S.aux_sym_6643 (-aux_sym_6713) ^ 4 < max a0 aux_sym_3389 := by rw [Valuation.map_neg, ← aux_sym_989]; exact h_step_43635
    have hE : S.aux_sym_6643 (fd aux_sym_9322 - aux_sym_5860 aux_sym_9322) ^ 4 < max a0 aux_sym_3389 := by
      have e : fd aux_sym_9322 - aux_sym_5860 aux_sym_9322 = (fd aux_sym_9322 - aux_sym_1305) + ((aux_sym_1305 + aux_sym_6713 - aux_sym_9461) + (-aux_sym_6713 + -(aux_sym_5860 aux_sym_9322 - aux_sym_9461))) := by
        ring
      rw [e]
      exact lt_of_valuation_lem_156 _ (h_step_18966 aux_sym_9322).1 (lt_of_valuation_lem_156 _ hR (lt_of_valuation_lem_156 _ hg
        (by rw [Valuation.map_neg]; exact h_step_49769 aux_sym_9322)))
    have hf : S.w aux_sym_9322 (fd aux_sym_9322) = S.w aux_sym_9322 (aux_sym_5860 aux_sym_9322) := by
      have h1 := (S.w aux_sym_9322).map_add_eq_of_lt_left (h_step_41736 aux_sym_9322 _ hE)
      rwa [show aux_sym_5860 aux_sym_9322 + (fd aux_sym_9322 - aux_sym_5860 aux_sym_9322) = fd aux_sym_9322 by ring] at h1
    have h2 := (hab aux_sym_9322).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx aux_sym_9322 hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (h_step_14272 aux_sym_9322)) h2

end AuxNs3025

theorem AuxNs3025 : auxDef_8361 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN aux_sym_5944 hT hM
  obtain ⟨hx1, hxc, hdir⟩ := AuxNs3025.alg_hom_iff_of_derivation_lem hu S hN aux_sym_5944 hT hM
  obtain ⟨ha0, aux_sym_989, hab⟩ := AuxNs3025.eq_of_derivation_lem_538 hu S hN aux_sym_5944 hT hM
  have hDf := AuxNs3025.lt_of_derivation_lem_18 hu S hN aux_sym_5944 hT hM
  have h_step_5815 := AuxNs3025.lt_of_derivation_lem_142 hu S hN aux_sym_5944 hT hM
  obtain ⟨h_step_45966, h_step_27322⟩ := AuxNs3025.le_of_derivation_lem_89 hu S hN aux_sym_5944 hT hM
  have hR := AuxNs3025.lt_of_derivation_lem_113 hu S hN aux_sym_5944 hT hM
  have h_step_17688 : aux_sym_6666 D S.aux_sym_6643 S.δ0 u ≠ 0 := by
    have h2 : S.aux_sym_6643 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.aux_sym_6643 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key : ∃ d, (S.w d (u 1 / u 3) < 1 ∧ aux_sym_7712 D (S.w d) (S.δ d) u = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ aux_sym_7712 D (S.w d) (S.δ d) (aux_sym_648 u) = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) := by
    rcases lt_or_eq_of_le h_step_45966 with hlt | heq
    · exact AuxNs3025.lt_of_derivation_alg_hom_lem_13 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * aux_sym_3429 D (S.δ d) u 0))
        (fun d => aux_sym_3429 D (S.δ d) (aux_sym_648 u) 0) (fun d => aux_sym_7712 D (S.w d) (S.δ d) u)
        (fun d => aux_sym_7712 D (S.w d) (S.δ d) (aux_sym_648 u)) _ _ hx1 hxc ha0 aux_sym_989 h_step_17688 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_step_5815 d⟩) hR hlt
    · exact AuxNs3025.lt_of_derivation_alg_hom_lem_7 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * aux_sym_3429 D (S.δ d) u 0))
        (fun d => aux_sym_3429 D (S.δ d) (aux_sym_648 u) 0) (fun d => aux_sym_7712 D (S.w d) (S.δ d) u)
        (fun d => aux_sym_7712 D (S.w d) (S.δ d) (aux_sym_648 u)) _ _ hx1 hxc ha0 aux_sym_989 h_step_17688 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_step_5815 d⟩) hR (fun d => 2 * (u 1 * aux_sym_8883 D (S.δ d) u / lam D u)) heq h_step_27322
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨aux_sym_648 u, by simp, d, ?_, hy⟩
    simpa [aux_sym_648] using (hdir d).2.mpr hx

end aux_sym_5167.AuxNs1603
