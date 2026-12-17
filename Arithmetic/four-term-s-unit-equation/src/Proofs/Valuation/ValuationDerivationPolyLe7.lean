import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs2705

theorem aux_le_lem_589 {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1) : aux_sym_6360 γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have : Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem aux_le_lem_3676 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ ≤ 0) (ho : aux_sym_9748 γ = 0) : γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)

theorem lt_of_derivation_alg_hom_lem_16 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) {g : F} (hg : S.aux_sym_6643 g ≤ 1)
    (hc : ∀ c : K, ¬ S.aux_sym_6643 (g - algebraMap K F c) < 1) : ∃ d, 0 < aux_sym_9748 (S.w d g) := by
  by_contra aux_sym_8036
  simp only [not_exists, not_lt] at aux_sym_8036
  have aux_sym_6713 : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin : (Function.support fun d => aux_sym_9748 (S.w d g)).Finite := S.fin g
  have aux_sym_3246 : ∀ d, aux_sym_9748 (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => aux_sym_8036 d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle : ∀ d, S.w d g ≤ 1 := fun d =>
    aux_le_lem_3676 ((S.w d).ne_zero_iff.mpr aux_sym_6713)
      (by rw [S.size]; exact aux_le_lem_589 ((S.aux_sym_6643).ne_zero_iff.mpr aux_sym_6713) hg) (aux_sym_3246 d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'

theorem lt_of_derivation_lem_98 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (hm : AuxNs3684 u S) :
    ∃ i j d, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u ∧ 0 < aux_sym_9748 (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have aux_sym_6996 : u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle : S.aux_sym_6643 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.aux_sym_6643).ne_zero_iff.mpr aux_sym_6996)), hi]
    exact Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := lt_of_derivation_alg_hom_lem_16 S hle hc
  exact ⟨i, j, d, hi, hd⟩

def auxDef_9531 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem aux_sym_7268 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) :
    aux_sym_4 w (v ∘ ρ) = aux_sym_4 w v := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this

theorem eq_of_valuation_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : aux_sym_6 D w (v ∘ auxDef_9531) = aux_sym_6 D w v := by
  unfold aux_sym_6 pp
  rw [aux_sym_7268]
  simp [auxDef_9531, swap_apply_of_ne_of_ne, max_comm]

theorem aux_lem_475 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (I : Set (Fin 4)) (hI : I.Nonempty) (i : Fin 3)
    (hz : aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u)
    (aux_sym_3145 : swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23 : swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ : Perm (Fin 4), aux_sym_6 D w (u ∘ σ) < aux_sym_2 D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_step_412 : aux_sym_6 D w (u ∘ τ) < aux_sym_2 D w u := hz
  have aux_sym_3246 : ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ := hI
  by_cases a : τ 0 ∈ I
  · refine ⟨τ, h_step_412, ?_⟩
    by_cases b : τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := aux_sym_3246 k
      fin_cases m <;> simp [a, b, aux_sym_3145.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := aux_sym_3246 k
      have aux_sym_5404 : τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, aux_sym_5404, aux_sym_3145.mp a, τ.injective.eq_iff]
  · have a1 : τ 1 ∉ I := fun h => a (aux_sym_3145.mpr h)
    have b : τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := aux_sym_3246 aux_sym_5270
      fin_cases m
      · exact absurd aux_sym_6142 a
      · exact absurd aux_sym_6142 a1
      · exact aux_sym_6142
      · exact h23.mpr aux_sym_6142
    refine ⟨τ * auxDef_9531, ?_, Or.inr ?_⟩
    · have : u ∘ ⇑(τ * auxDef_9531) = (u ∘ τ) ∘ auxDef_9531 := rfl
      rw [this, eq_of_valuation_derivation_lem_41]
      exact h_step_412
    · ext k
      obtain ⟨m, rfl⟩ := aux_sym_3246 k
      have e0 : (τ * auxDef_9531) 0 = τ 2 := by
        show τ (auxDef_9531 0) = τ 2
        rw [show auxDef_9531 0 = 2 by decide]
      have e1 : (τ * auxDef_9531) 1 = τ 3 := by
        show τ (auxDef_9531 1) = τ 3
        rw [show auxDef_9531 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]

def auxDef_2262 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → auxDef_11957 u S q I →
  AuxNs3684 u S → (∀ d, aux_sym_2 D (S.w d) u ≤ aux_sym_2 D S.aux_sym_6643 u) → auxDef_5698 D S.aux_sym_6643 u

def auxDef_3282 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S _ q => ∀ I, auxDef_11957 u S q I → AuxNs3684 u S →
  (∀ d, aux_sym_2 D (S.w d) u ≤ aux_sym_2 D S.aux_sym_6643 u) → ∀ i : Fin 3, aux_sym_6 D S.aux_sym_6643 (aux_sym_7863 i u) < aux_sym_2 D S.aux_sym_6643 u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)

theorem aux_lem_24034 (h1 : auxDef_2262) (h2 : auxDef_3282) : auxDef_13242 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb aux_sym_706 hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb aux_sym_706 hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb aux_sym_706 hf I hT hM hE i hi
  exact aux_lem_475 D S.aux_sym_6643 u I hI i hi a b

def AuxNs1802 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : aux_sym_348 2 K F D) (q0 : F → F) (q : S.Dir → F → F) (I : Set (Fin 4)) :
    Prop :=
  Loc ∧ aux_sym_9970 D u ∧ (∃ t, AuxNs1828 S t) ∧ AuxStruct248 S.aux_sym_6643 S.δ0 q0 ∧ (∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) ∧
    auxDef_11957 u S q I ∧ AuxNs3684 u S ∧ ∀ d, aux_sym_2 D (S.w d) u ≤ aux_sym_2 D S.aux_sym_6643 u

theorem eq_of_valuation_derivation_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [aux_sym_7268]
  rfl

theorem eq_of_valuation_derivation_lem_301 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) : aux_sym_2 D w (v ∘ ρ) = aux_sym_2 D w v := by
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_78]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_78] using this

theorem aux_eq_lem_16065 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {g : F}
    (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  unfold aux_sym_165
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_valuation_derivation_lem_147 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) : pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h : aux_sym_165 D (v j / v i) = -aux_sym_165 D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact aux_eq_lem_16065 D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]

theorem eq_of_valuation_derivation_lem_272 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : aux_sym_6 D w (v ∘ swap 0 1) = aux_sym_6 D w v := by
  unfold aux_sym_6
  rw [eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, show (swap 0 1 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 : Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1 : Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1 : Perm (Fin 4)) 3 = 3 by decide, eq_of_valuation_derivation_lem_147 D w v 1 0]

theorem aux_eq_lem_7599 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b ∧ aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩

theorem aux_eq_zero_lem_936 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩

theorem aux_eq_lem_13632 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    aux_sym_6360 (a ^ n) = n * aux_sym_6360 a ∧ aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simpa using aux_eq_zero_lem_936
  | succ n ih =>
    rw [pow_succ, (aux_eq_lem_7599 (pow_ne_zero n ha) ha).1,
      (aux_eq_lem_7599 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_lt_lem_320 {a b : Γ} (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aux_lt_lem_1017 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : aux_sym_9748 γ = 0) : aux_sym_6360 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have : (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega

theorem of_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_9970 D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hs.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem of_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} (h : AuxNs3684 u S)
    (σ : Perm (Fin 4)) : AuxNs3684 (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [aux_sym_7268]
    simpa using hi
  · simpa using hc

theorem prod_eq_of_valuation_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (X : F) :
    aux_sym_344 w v X = w ((∏ i, v i) ^ 2 / v 0) ^ 7 * w X ^ 49 := by
  unfold aux_sym_344
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]

theorem le_of_valuation_lem_54 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {X Y : F} (h : w X ≤ w Y) : aux_sym_344 w v X ≤ aux_sym_344 w v Y := by
  rw [prod_eq_of_valuation_lem_4, prod_eq_of_valuation_lem_4]
  gcongr

theorem eq_of_valuation_lem_313 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (a b : Perm (Fin 4)) (h : a 0 = b 0) (X : F) : aux_sym_344 w (u ∘ a) X = aux_sym_344 w (u ∘ b) X := by
  unfold aux_sym_344
  simp only [Function.comp_apply, Equiv.prod_comp, h]

theorem le_of_valuation_derivation_lem_53 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (h_step_2653 : auxDef_180) (h_step_3933 : auxDef_8159)
    (hs : aux_sym_9970 D u) {w : Valuation F Γ} {δ q : F → F} (hw : w 2 < 1) (ha : aux_sym_49 2 w δ)
    (hf : AuxStruct248 w δ q) (σ : Perm (Fin 4)) (k : Fin 4) :
    aux_sym_8261 D w δ q (u ∘ σ) k ≤ max (aux_sym_8261 D w δ q u (σ k)) (w 2 ^ 49 * aux_sym_5734 D w δ u) ∧
      (w 2 ^ 49 * aux_sym_5734 D w δ u < aux_sym_8261 D w δ q u (σ k) →
        aux_sym_8261 D w δ q (u ∘ σ) k = aux_sym_8261 D w δ q u (σ k)) := by
  obtain ⟨h_step_55372, -⟩ := h_step_3933 K F D (u ∘ σ) (of_derivation_lem_7 hs σ) w δ q hw ha hf
  obtain ⟨h_step_30231, -⟩ := h_step_3933 K F D u hs w δ q hw ha hf
  have h1 : ∃ c : Perm (Fin 4) × F, c.1 0 = k ∧ auxDef_4460 D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h_step_55372 k
    exact ⟨(τ, E), h0, hE⟩
  have h2 : ∃ c : Perm (Fin 4) × F, c.1 0 = σ k ∧ auxDef_4460 D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h_step_30231 (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold aux_sym_8261
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, aux_sym_6544⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 aux_sym_6544 ⊢
  obtain ⟨-, hN2⟩ := h_step_3933 K F D (u ∘ b.1) (of_derivation_lem_7 hs b.1) w δ q hw ha hf
  have hρ : (b.1⁻¹ * (σ * a.1) : Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp : (u ∘ b.1) ∘ ⇑(b.1⁻¹ * (σ * a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 aux_sym_6544).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(h_step_2653 K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp : aux_sym_344 w ((u ∘ σ) ∘ a.1) a.2 = aux_sym_344 w (u ∘ b.1) a.2 :=
    eq_of_valuation_lem_313 w u (σ * a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key : w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have : w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((le_of_valuation_lem_54 w _ this).trans hd)
    · have : w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (le_of_valuation_lem_54 w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (le_of_valuation_lem_54 w _ hc))
    have hab : w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [prod_eq_of_valuation_lem_4, prod_eq_of_valuation_lem_4, hab]

theorem of_derivation_lem_117 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (σ : Perm (Fin 4)) :
    AuxNs1802 (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, aux_sym_706, hf, ⟨h_step_53365, hT⟩, hM, hE⟩ := hS
  have h_step_2653 : auxDef_180 := hL.2.1
  have h_step_46992 : auxDef_34 := hL.2.2.1
  have h_step_3933 : auxDef_8159 := hL.2.2.2.1
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hw0 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_18960 : aux_sym_6360 (S.aux_sym_6643 2) < 0 :=
    aux_lt_lem_1017 ((S.aux_sym_6643).ne_zero_iff.mpr h2) hw0 (S.aux_sym_4058 2)
  have h_step_3712 : ∀ d, aux_sym_6360 (S.w d 2) < 0 := fun d => by rw [S.size]; exact h_step_18960
  have h_step_40688 : ∀ d, S.w d 2 < 1 := fun d =>
    aux_lt_lem_320 one_ne_zero (by rw [aux_eq_zero_lem_936.1]; exact h_step_3712 d)
  have aux_sym_1338 : ∀ d, aux_sym_9748 (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have aux_sym_6727 := h_step_2653 K F D u hs S.aux_sym_6643 S.δ0 q0 hw0 S.aux_sym_1668 aux_sym_706
  have aux_sym_8523 : ∀ d, _ := fun d => h_step_2653 K F D u hs (S.w d) (S.δ d) (q d) (h_step_40688 d) (S.ap d) (hf d)
  refine ⟨hL, of_derivation_lem_7 hs σ, hb, aux_sym_706, hf, ⟨?_, ?_⟩, of_derivation_lem_16 hM σ, ?_⟩
  · intro d
    show aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(aux_sym_8523 d).2.1 σ]
    exact h_step_53365 d
  · intro k d
    rw [aux_sym_6727.2.1 σ]
    have hR : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := aux_sym_6727.1
    have h_step_29834 : aux_sym_5734 D (S.w d) (S.δ d) u ≠ 0 := (aux_sym_8523 d).1
    have h_step_38452 : S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := aux_eq_lem_7599 (pow_ne_zero 49 h_step_38452) h_step_29834
    have hp := aux_eq_lem_13632 h_step_38452 49
    have hla : aux_sym_6360 (S.w d 2 ^ 49 * aux_sym_5734 D (S.w d) (S.δ d) u) < aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
      rw [hm.1, hp.1, h_step_46992 K F D u hs S q0 q hb aux_sym_706 hf d]
      have := h_step_3712 d
      push_cast
      linarith
    have h_step_19706 := aux_lt_lem_320 hR hla
    have h_step_25904 : aux_sym_9748 (S.w d 2 ^ 49 * aux_sym_5734 D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, aux_sym_1338 d]
      have : aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) u) = 0 := h_step_53365 d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := le_of_valuation_derivation_lem_53 h_step_2653 h_step_3933 hs (h_step_40688 d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact h_step_19706), hI hk]
    · intro hk
      obtain ⟨Y, h_step_33655, h_step_36684, h_step_10406⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max h_step_36684 le_rfl), max_lt h_step_10406 h_step_19706⟩
      rcases max_choice Y (S.w d 2 ^ 49 * aux_sym_5734 D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact h_step_33655
      · exact h_step_25904
  · intro d
    rw [eq_of_valuation_derivation_lem_301, eq_of_valuation_derivation_lem_301]
    exact hE d

theorem aux_eq_zero_lem_507 : aux_sym_9748 (0 : Γ) = 0 := by
  simp [aux_sym_9748]

theorem aux_eq_zero_lem_862 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_eq_zero_lem_1331 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [aux_sym_9748]
  rcases eq_or_ne b 0 with rfl | aux_sym_989
  · simp [aux_sym_9748]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp aux_sym_989
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith

theorem aux_eq_zero_lem_1832 {a : Γ} (ha : aux_sym_9748 a = 0) : aux_sym_9748 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [aux_sym_9748]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith

theorem aux_eq_zero_lem_376 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact aux_eq_zero_lem_1331 ha (aux_eq_zero_lem_1832 hb)

theorem aux_eq_zero_lem_720 {a : Γ} (ha : aux_sym_9748 a = 0) (n : ℕ) : aux_sym_9748 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact aux_eq_zero_lem_862
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_1331 ih ha

theorem aux_eq_zero_lem_1714 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem aux_eq_zero_lem_2043 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem eq_zero_of_finset_lem_54 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, aux_sym_9748 (f i) = 0) :
    aux_sym_9748 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact aux_eq_zero_lem_507
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a

theorem eq_zero_of_valuation_lem_24 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, aux_sym_9748 (w g) = 0)
    (v : Fin 4 → F) : aux_sym_9748 (aux_sym_4 w v) = 0 :=
  eq_zero_of_finset_lem_54 _ _ fun i => h0 (v i)

theorem eq_zero_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, aux_sym_9748 (w g) = 0) (v : Fin 4 → F) (i j : Fin 4) :
    aux_sym_9748 (pp D w v i j) = 0 := by
  unfold pp
  exact aux_eq_zero_lem_376 (h0 _) (aux_eq_zero_lem_720 (eq_zero_of_valuation_lem_24 h0 v) 2)

theorem eq_zero_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, aux_sym_9748 (w g) = 0) (v : Fin 4 → F) : aux_sym_9748 (aux_sym_2 D w v) = 0 := by
  unfold aux_sym_2
  exact eq_zero_of_finset_lem_54 _ _ fun c => eq_zero_of_valuation_derivation_lem_2 D h0 v c.1 c.2

theorem eq_zero_of_valuation_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, aux_sym_9748 (w g) = 0) (v : Fin 4 → F) : aux_sym_9748 (aux_sym_6 D w v) = 0 := by
  unfold aux_sym_6
  exact aux_eq_zero_lem_1714 (eq_zero_of_valuation_derivation_lem_2 D h0 v 0 1) (eq_zero_of_valuation_derivation_lem_2 D h0 v 2 3)

theorem eq_zero_of_valuation_lem_15 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, aux_sym_9748 (w g) = 0)
    (v : Fin 4 → F) : aux_sym_9748 (aux_sym_43 w v) = 0 := by
  unfold aux_sym_43
  exact aux_eq_zero_lem_376 (aux_eq_zero_lem_2043 (aux_eq_zero_lem_1714 (h0 _) (h0 _))
    (aux_eq_zero_lem_1714 (h0 _) (h0 _))) (eq_zero_of_valuation_lem_24 h0 v)

theorem eq_zero_of_valuation_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, aux_sym_9748 (w g) = 0) (v : Fin 4 → F) :
    aux_sym_9748 (aux_sym_7353 D w δ v) = 0 := by
  unfold aux_sym_7353
  exact aux_eq_zero_lem_376 (h0 _) (aux_eq_zero_lem_720 (eq_zero_of_valuation_lem_24 h0 v) 4)

theorem eq_zero_of_valuation_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, aux_sym_9748 (w g) = 0) (v : Fin 4 → F) :
    aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ v) = 0 := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
  split_ifs
  · exact aux_eq_zero_lem_1331 (h0 _) (aux_eq_zero_lem_720 (eq_zero_of_valuation_lem_24 h0 v) 3)
  · exact eq_zero_of_valuation_derivation_lem_28 D δ h0 v
  · exact eq_zero_of_valuation_derivation_lem_28 D δ h0 _

theorem eq_zero_of_valuation_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, aux_sym_9748 (w g) = 0)
    (v : Fin 4 → F) : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ v) = 0 := by
  have e := eq_zero_of_valuation_derivation_lem_6 D h0 v
  have n := eq_zero_of_valuation_derivation_lem_19 D h0 v
  have s := eq_zero_of_valuation_lem_15 h0 v
  have j := eq_zero_of_valuation_derivation_lem_10 D δ h0 v
  have a := eq_zero_of_valuation_lem_24 h0 v
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  refine aux_eq_zero_lem_1714 (aux_eq_zero_lem_1714 ?_ ?_) (aux_eq_zero_lem_1714 ?_ ?_)
  · exact aux_eq_zero_lem_720 (aux_eq_zero_lem_1331 e n) 7
  · exact aux_eq_zero_lem_720 (aux_eq_zero_lem_376 (aux_eq_zero_lem_1331
      (aux_eq_zero_lem_720 (aux_eq_zero_lem_376 (h0 _) a) 7) (aux_eq_zero_lem_720 e 2))
      (aux_eq_zero_lem_720 s 5)) 7
  · exact aux_eq_zero_lem_1331 (aux_eq_zero_lem_720 (aux_eq_zero_lem_1331 s e) 6)
      (aux_eq_zero_lem_720 j 8)
  · exact aux_eq_zero_lem_720 j 14

theorem eq_zero_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, aux_sym_9748 (w g) = 0)
    (v : Fin 4 → F) : aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ v) = 0 := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
  split_ifs
  · exact eq_zero_of_valuation_derivation_lem_20 D δ h0 _
  · exact aux_eq_zero_lem_720 (aux_eq_zero_lem_1714 (eq_zero_of_valuation_derivation_lem_6 D h0 v)
      (eq_zero_of_finset_lem_54 _ _ fun k => eq_zero_of_valuation_derivation_lem_28 D δ h0 _)) 14

theorem aux_sym_751 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem aux_lt_lem_1055 {a b : Γ} (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)

theorem aux_eq_lem_3531 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b)
    (ho : aux_sym_9748 a = aux_sym_9748 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy : x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]

theorem lt_of_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0 : S.aux_sym_6643 2 ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr h2
  have hs : S.aux_sym_6643 2 < 1 := S.small
  have aux_sym_5071 : (1 : Γ) ≠ 0 := one_ne_zero
  have hl : aux_sym_6360 (S.aux_sym_6643 2) < aux_sym_6360 1 := by
    rcases (aux_sym_751 h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (aux_eq_lem_3531 h0 aux_sym_5071 h (by rw [S.aux_sym_4058, aux_eq_zero_lem_862])) hs.ne
  apply aux_lt_lem_1055 aux_sym_5071
  rw [S.size]
  exact hl

theorem le_of_valuation_lem_344 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) {X X' : F}
    (h : w X ≤ w X') : aux_sym_344 w v X ≤ aux_sym_344 w v X' := by
  have key : ∀ E : F, aux_sym_344 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro E
    rw [aux_sym_344, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7


theorem lt_of_derivation_lem_122 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (σ : Perm (Fin 4)) (E : F)
    (hE : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E = aux_sym_5734 D S.aux_sym_6643 S.δ0 u) ∧
      (σ 0 ∉ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E < aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
  have h_step_39072 := of_derivation_lem_117 hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, h_step_34248, -, h_step_37770, h_step_17670, -⟩ := hL
  have h_step_31842 : aux_sym_9970 D (u ∘ σ) := h_step_39072.2.1
  obtain ⟨-, -, d, -, -⟩ := lt_of_derivation_lem_98 S u hM
  have hnl := h_step_37770 K F D u hs (S.w d) (S.δ d) (q d) (lt_of_derivation_lem_31 S d) (S.ap d) (hF d)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      auxDef_4460 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have h_step_48919 : aux_sym_8261 D (S.w d) (S.δ d) (q d) u (σ 0) =
      aux_sym_344 (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold aux_sym_8261
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, h_step_42058⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with h_step_37010
  have h_step_22640 : (σ⁻¹ * c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c) = u ∘ c := by
    funext x
    simp
  have h_step_46096 := h_step_17670 K F D (u ∘ σ) h_step_31842 S q0 q hB hF0 hF d (σ⁻¹ * c) E E' h_step_22640 hE
    (by rw [hcomp]; exact h_step_42058)
  have hsy := h_step_34248 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hF0
  rw [hsy.2.1 σ] at h_step_46096
  have h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := hsy.1
  have h_step_13101 : aux_sym_9748 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) = 0 := eq_zero_of_valuation_derivation_lem D S.δ0 S.aux_sym_4058 u
  have h_step_41736 : S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u < aux_sym_5734 D S.aux_sym_6643 S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_12408) (pow_lt_one₀ zero_le S.small (by norm_num))
  have h_step_50999 := lt_of_le_of_lt h_step_46096 h_step_41736
  set y := (∏ i, (u ∘ σ) i) ^ 2 * E' ^ 7 / (u ∘ σ) 0 with hy
  have e1 : (∏ i, (u ∘ c) i) ^ 2 * E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have h_step_33282 : aux_sym_8261 D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y ^ 7) := by
    rw [h_step_48919, aux_sym_344, e1, map_pow]
  have hy0 : aux_sym_344 S.aux_sym_6643 (u ∘ σ) E' = S.aux_sym_6643 (y ^ 7) := by
    rw [aux_sym_344, map_pow]
  have aux_sym_2965 : aux_sym_6360 (S.aux_sym_6643 (y ^ 7)) = aux_sym_6360 (S.w d (y ^ 7)) := (S.size d _).symm
  have aux_sym_1338 : aux_sym_9748 (S.aux_sym_6643 (y ^ 7)) = 0 := S.aux_sym_4058 _
  have hmax : aux_sym_344 S.aux_sym_6643 (u ∘ σ) E ≤ max (aux_sym_344 S.aux_sym_6643 (u ∘ σ) E') (aux_sym_344 S.aux_sym_6643 (u ∘ σ) (E - E')) := by
    have h : S.aux_sym_6643 E ≤ max (S.aux_sym_6643 E') (S.aux_sym_6643 (E - E')) := by
      calc S.aux_sym_6643 E = S.aux_sym_6643 (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.aux_sym_6643.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (le_of_valuation_lem_344 _ _ h)
    · exact le_max_of_le_right (le_of_valuation_lem_344 _ _ h)
  constructor
  · intro hk
    have aux_sym_6589 : S.w d (y ^ 7) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
      rw [← h_step_33282]
      exact (hT (σ 0) d).1 hk
    have aux_sym_8036 : S.aux_sym_6643 (y ^ 7) ≠ 0 := by
      have h1 : S.w d (y ^ 7) ≠ 0 := by rw [aux_sym_6589]; exact h_step_12408
      exact (S.aux_sym_6643).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq : aux_sym_344 S.aux_sym_6643 (u ∘ σ) E' = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
      rw [hy0]
      exact aux_eq_lem_3531 aux_sym_8036 h_step_12408 (by rw [aux_sym_2965, aux_sym_6589]) (by rw [aux_sym_1338, h_step_13101])
    have h_step_46664 : S.aux_sym_6643 (E - E') < S.aux_sym_6643 E' := by
      by_contra aux_sym_1561
      have h2 := le_of_valuation_lem_344 S.aux_sym_6643 (u ∘ σ) (not_lt.mp aux_sym_1561)
      rw [heq] at h2
      exact absurd h_step_50999 (not_lt.mpr h2)
    have h_step_5862 : S.aux_sym_6643 E = S.aux_sym_6643 E' := S.aux_sym_6643.map_eq_of_sub_lt h_step_46664
    rw [← heq]
    exact le_antisymm (le_of_valuation_lem_344 _ _ h_step_5862.le) (le_of_valuation_lem_344 _ _ h_step_5862.ge)
  · intro hk
    obtain ⟨Y, h_step_33655, h_step_27127, h_step_16686⟩ := (hT (σ 0) d).2 hk
    rw [h_step_33282] at h_step_27127
    have h1 : aux_sym_344 S.aux_sym_6643 (u ∘ σ) E' < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
      rw [hy0]
      by_cases hz : S.w d (y ^ 7) = 0
      · have h7 : y ^ 7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr h_step_12408
      · have h_step_32150 : Y ≠ 0 := fun h => hz (le_antisymm (h ▸ h_step_27127) zero_le)
        have h_step_5984 : aux_sym_6360 Y < aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) := by
          rcases (aux_sym_751 h_step_32150 h_step_16686.le).lt_or_eq with h | h
          · exact h
          · exact absurd (aux_eq_lem_3531 h_step_32150 h_step_12408 h (by rw [h_step_33655, h_step_13101])) h_step_16686.ne
        apply aux_lt_lem_1055 h_step_12408
        rw [aux_sym_2965]
        exact lt_of_le_of_lt (aux_sym_751 hz h_step_27127) h_step_5984
    exact lt_of_le_of_lt hmax (max_lt h1 h_step_50999)


theorem lt_of_derivation_lem_7 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) :
    ∀ i j, i ≠ j → S.aux_sym_6643 (u i) < aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra aux_sym_989
  have hb : S.aux_sym_6643 (u b) < aux_sym_4 S.aux_sym_6643 u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ b)) aux_sym_989
  have aux_sym_6996 : u i ≠ 0 := hs.ne i
  have hpos : 0 < S.aux_sym_6643 (u i) := zero_lt_iff.mpr ((S.aux_sym_6643).ne_zero_iff.mpr aux_sym_6996)
  have small : ∀ x : F, S.aux_sym_6643 x < aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia : i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib : i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji : j = i
  · apply hc 1
    rw [hji, div_self aux_sym_6996, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases h_step_6138 : j = a
  · apply hc 0
    rw [map_zero, sub_zero, h_step_6138]
    exact small _ ha
  by_cases h_step_13812 : j = b
  · apply hc 0
    rw [map_zero, sub_zero, h_step_13812]
    exact small _ hb
  have hu : ∀ a b i j : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ : Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji h_step_6138 h_step_13812, Finset.sum_insert (by simp [hji, h_step_6138, h_step_13812]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e : u j / u i - algebraMap K F (-1) = -(u a + u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff aux_sym_6996, add_mul, div_mul_cancel₀ _ aux_sym_6996]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.aux_sym_6643).map_add_lt ha hb

theorem aux_le_lem_4928 {N a b c x y : Γ} (hN : 0 < N) (hb : b ≤ N) (hc : c ≤ N)
    (h : N * x ≤ b * y) : a * c * x ^ 7 ≤ a * b * y ^ 7 := by
  have hxy : x ≤ y := by
    have h2 : N * x ≤ N * y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a * c * x ^ 7 = a * (c * x) * x ^ 6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a * (N * x) * y ^ 6 := by gcongr
    _ ≤ a * (b * y) * y ^ 6 := by gcongr
    _ = a * b * y ^ 7 := by rw [pow_succ' y 6]; ac_rfl

theorem le_of_valuation_lem_365 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ}
    {a a' c c' x x' y y' : F} (hN : 0 < N) (ha : w a ≤ N) (ha' : w a' ≤ N) (hc : w c ≤ N)
    (hc' : w c' ≤ N) (h0 : a + a' + c + c' = 0) (h1 : a * x + a' * x' + c * y + c' * y' = 0)
    (hs : w (a + a') = N) :
    w (a * c * (x - y) ^ 7) ≤ max (w (a * a' * (x - x') ^ 7)) (w (c * c' * (y - y') ^ 7)) := by
  have e : (a + a') * (x - y) = a' * (x - x') + c' * (y - y') := by
    linear_combination h1 - y * h0
  have h2 : N * w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (aux_le_lem_4928 hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (aux_le_lem_4928 hN hc' ha h)

theorem eq_of_valuation_derivation_lem_158 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : aux_sym_9970 D u) (i j : Fin 4) :
    pp D w u i j = w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / aux_sym_4 w u ^ 2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e : aux_sym_165 D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold aux_sym_165
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]

theorem le_of_valuation_derivation_lem_194 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : aux_sym_9970 D u) (h : w (u 0 + u 1) = aux_sym_4 w u) :
    aux_sym_2 D w u ≤ aux_sym_6 D w u := by
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN : 0 < aux_sym_4 w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1 : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have aux_sym_10858 : ∀ a a' c c' : Fin 4, u a + u a' + u c + u c' = 0 →
      D (u a) + D (u a') + D (u c) + D (u c') = 0 → w (u a + u a') = aux_sym_4 w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := le_of_valuation_lem_365 w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [eq_of_valuation_derivation_lem_158 D u w hs, eq_of_valuation_derivation_lem_158 D u w hs, eq_of_valuation_derivation_lem_158 D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1 + u 0) = aux_sym_4 w u := by rwa [add_comm]
  have aux_sym_3078 : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
  have h_step_53994 : pp D w u 2 3 ≤ aux_sym_6 D w u := le_max_right _ _
  have h_step_6081 : pp D w u 1 0 ≤ aux_sym_6 D w u := eq_of_valuation_derivation_lem_147 D w u 0 1 ▸ aux_sym_3078
  have h_step_55312 : pp D w u 3 2 ≤ aux_sym_6 D w u := eq_of_valuation_derivation_lem_147 D w u 2 3 ▸ h_step_53994
  have h_step_17267 : pp D w u 0 2 ≤ aux_sym_6 D w u := (aux_sym_10858 0 1 2 3 h0 h1 h).trans (max_le aux_sym_3078 h_step_53994)
  have aux_sym_1061 : pp D w u 0 3 ≤ aux_sym_6 D w u :=
    (aux_sym_10858 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le aux_sym_3078 h_step_55312)
  have aux_sym_10698 : pp D w u 1 2 ≤ aux_sym_6 D w u :=
    (aux_sym_10858 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_step_6081 h_step_53994)
  have h_step_11777 : pp D w u 1 3 ≤ aux_sym_6 D w u :=
    (aux_sym_10858 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_step_6081 h_step_55312)
  have h_step_50992 : pp D w u 2 0 ≤ aux_sym_6 D w u := eq_of_valuation_derivation_lem_147 D w u 0 2 ▸ h_step_17267
  have h_step_6998 : pp D w u 3 0 ≤ aux_sym_6 D w u := eq_of_valuation_derivation_lem_147 D w u 0 3 ▸ aux_sym_1061
  have h_step_50536 : pp D w u 2 1 ≤ aux_sym_6 D w u := eq_of_valuation_derivation_lem_147 D w u 1 2 ▸ aux_sym_10698
  have h_step_5394 : pp D w u 3 1 ≤ aux_sym_6 D w u := eq_of_valuation_derivation_lem_147 D w u 1 3 ▸ h_step_11777
  have pd : ∀ i, pp D w u i i ≤ aux_sym_6 D w u := fun i => by
    rw [eq_of_valuation_derivation_lem_158 D u w hs]
    simp
  unfold aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, aux_sym_3078, h_step_17267, aux_sym_1061, h_step_6081, pd 1, aux_sym_10698, h_step_11777, h_step_50992, h_step_50536, pd 2, h_step_53994, h_step_6998, h_step_5394, h_step_55312, pd 3]

theorem eq_of_valuation_derivation_lem_220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : aux_sym_9970 D u) (hz : aux_sym_6 D w u < aux_sym_2 D w u)
    (h1 : ∀ i j, i ≠ j → w (u i) < aux_sym_4 w u → w (u j) = aux_sym_4 w u) : ∀ i, w (u i) = aux_sym_4 w u := by
  intro i
  by_contra aux_sym_8999
  have hi : w (u i) < aux_sym_4 w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) aux_sym_8999
  refine hz.not_ge (le_of_valuation_derivation_lem_194 D u w hs ?_)
  have h0 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key : ∀ a b : Fin 4, a ≠ b → w (u a) < aux_sym_4 w u → w (u a + u b) = aux_sym_4 w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi

theorem eq_of_derivation_lem_515 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_165 D (g / h) = aux_sym_165 D g - aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem of_valuation_derivation_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : aux_sym_9970 D u) (hz : aux_sym_6 D w u < aux_sym_2 D w u)
    (hu : ∀ i, w (u i) = aux_sym_4 w u) : aux_sym_7087 D w u := by
  have hN : 0 < aux_sym_4 w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp : ∀ i j, pp D w u i j = w (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7 := fun i j => by
    unfold pp
    rw [eq_of_derivation_lem_515 D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h : w (u 0 + u 1) < aux_sym_4 w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra aux_sym_1561
  rw [not_lt] at aux_sym_1561
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL : ∀ i, u i * aux_sym_165 D (u i) = D (u i) := fun i => by
    unfold aux_sym_165
    exact mul_div_cancel₀ _ (hs.ne i)
  have key : (u 0 + u 1) * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) =
      -(u 0 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) + u 2 * (aux_sym_165 D (u 2) - aux_sym_165 D (u 3))) := by
    linear_combination hD - aux_sym_165 D (u 3) * hsum + hL 0 + hL 1 + hL 2 + hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (aux_sym_165 D (u 0) - aux_sym_165 D (u 1))) (w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3))) :=
    ⟨_, rfl⟩
  have aux_sym_3145 : w (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23 : w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13 : w (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) ≤ M := by
    have h1 : w ((u 0 + u 1) * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3))) ≤ aux_sym_4 w u * M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left aux_sym_3145 hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right aux_sym_1561 zero_le).trans h1) hN
  have h3 : ∀ i, w (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e : aux_sym_165 D (u 0) - aux_sym_165 D (u 3) =
          (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) + (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) := by ring
      show w (aux_sym_165 D (u 0) - aux_sym_165 D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le aux_sym_3145 h13
    · exact h13
    · exact h23
    · show w (aux_sym_165 D (u 3) - aux_sym_165 D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have aux_sym_3246 : ∀ i j, w (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ≤ M := fun i j => by
    have e : aux_sym_165 D (u i) - aux_sym_165 D (u j) =
        (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) - (aux_sym_165 D (u j) - aux_sym_165 D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have h_step_28705 : M ^ 7 ≤ aux_sym_6 D w u := by
    unfold aux_sym_6
    rw [hpp, hpp, hM]
    rcases le_total (w (aux_sym_165 D (u 0) - aux_sym_165 D (u 1))) (w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (aux_sym_3246 _ _) 7).trans h_step_28705

theorem aux_le_lem_4320 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b) (h : a ≤ b) :
    aux_sym_9748 b ≤ aux_sym_9748 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem aux_eq_lem_16623 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a / b) = aux_sym_9748 a - aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring

theorem sum_lt_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (hu : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) (hM : AuxNs3684 u S) :
    (Function.support fun d => aux_sym_9748 (aux_sym_4 (S.w d) u)).Finite ∧ ∑ᶠ d, aux_sym_9748 (aux_sym_4 (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, aux_sym_6653⟩ := lt_of_derivation_lem_98 S u hM
  have aux_sym_6996 : u i ≠ 0 := by
    intro h
    simp [h, aux_sym_9748] at aux_sym_6653
  have u0 : ∀ k, u k ≠ 0 := fun k =>
    (S.aux_sym_6643).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.aux_sym_6643).ne_zero_iff.mpr aux_sym_6996)
  have aux_sym_6643 : ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex : ∀ d, ∃ k, aux_sym_4 (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle : ∀ d k, aux_sym_9748 (aux_sym_4 (S.w d) u) ≤ aux_sym_9748 (S.w d (u k)) := fun d k => by
    have h1 : S.w d (u k) ≤ aux_sym_4 (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine aux_le_lem_4320 (aux_sym_6643 d k) (aux_sym_6643 d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU : (⋃ k, {d | aux_sym_9748 (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub : (Function.support fun d => aux_sym_9748 (aux_sym_4 (S.w d) u)) ⊆
      ⋃ k, {d | aux_sym_9748 (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt : aux_sym_9748 (aux_sym_4 (S.w d0) u) < aux_sym_9748 (S.w d0 (u j)) := by
    rw [map_div₀, aux_eq_lem_16623 (aux_sym_6643 d0 j) (aux_sym_6643 d0 i)] at aux_sym_6653
    have := hle d0 i
    omega
  have hT : (insert d0 (⋃ k, {d | aux_sym_9748 (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1 : (Function.support fun d => aux_sym_9748 (aux_sym_4 (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2 : (Function.support fun d => aux_sym_9748 (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩

theorem aux_sym_1425 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) :
    S.aux_sym_6643 (aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h) ≤ max (S.aux_sym_6643 (aux_sym_165 D g)) (S.aux_sym_6643 (aux_sym_165 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key : ∀ x : F, x ≠ 0 → S.aux_sym_6643 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have hx2 : S.aux_sym_6643 (2 * x) ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e : aux_sym_4775 D (S.δ d) g h - aux_sym_4775 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * aux_sym_165 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * aux_sym_165 D g := by
    unfold aux_sym_4775 symbol aux_sym_165
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)

theorem le_of_valuation_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g h k : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    w (aux_sym_4775 D δ (g * h) k - aux_sym_4775 D δ g k - aux_sym_4775 D δ h k) ≤ w (aux_sym_165 D k) := by
  have hm := hA.mul g h
  have e : aux_sym_4775 D δ (g * h) k - aux_sym_4775 D δ g k - aux_sym_4775 D δ h k =
      (δ (g * h) - g * δ h - h * δ g) * aux_sym_165 D k / (2 * (g * h)) := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp : 0 < w (2 * (g * h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (aux_sym_165 D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _

theorem aux_eq_lem_3852 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem aux_eq_lem_9821 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [aux_sym_9748]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_3852 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem aux_lt_lem_1135 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : aux_sym_9748 a = aux_sym_9748 b) (h : a < b) :
    aux_sym_6360 a < aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne

theorem aux_lt_lem_195 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)

theorem lt_of_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine aux_lt_lem_195 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact aux_lt_lem_1135 ((S.aux_sym_6643).ne_zero_iff.mpr hx) ((S.aux_sym_6643).ne_zero_iff.mpr hy)
    (by rw [S.aux_sym_4058, S.aux_sym_4058]) h

theorem eq_of_derivation_lem_307 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {x y : F} (h : S.aux_sym_6643 (x - y) < S.aux_sym_6643 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have h' := lt_of_derivation_lem_79 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'

theorem eq_of_valuation_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, w (u i) = aux_sym_4 w u)
    (aux_sym_6804 : aux_sym_4 w u ≠ 0) (i j : Fin 4) : pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 aux_sym_6804)]

theorem of_derivation_lem_163 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {u : Fin 4 → F} (aux_sym_8036 : ∀ i, u i ≠ 0)
    (hN : aux_sym_7087 D S.aux_sym_6643 u) (d : S.Dir) : aux_sym_7087 D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, lt_of_derivation_lem_79 S h1 d, lt_of_derivation_lem_79 S h3 d⟩
  have hpos : ∀ w : Valuation F Γ, 0 < aux_sym_4 w u ^ 2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (aux_sym_8036 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.aux_sym_6643 u c.1 c.2)
  have hep : aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u c.1 c.2 := hc
  have step : ∀ i j, pp D S.aux_sym_6643 u i j ≤ aux_sym_6 D S.aux_sym_6643 u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0 : pp D S.aux_sym_6643 u i j < pp D S.aux_sym_6643 u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact lt_of_derivation_lem_79 S h0 d
  have hd : pp D (S.w d) u c.1 c.2 ≤ aux_sym_2 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd

theorem lt_of_derivation_lem_111 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hz : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (hu : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u)
    (hN : aux_sym_7087 D S.aux_sym_6643 u) : aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 14 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  obtain ⟨L, hs, hb, aux_sym_706, hf, hT, hM, -⟩ := hS
  obtain ⟨-, h_step_2653, h_step_46992, -, -, -⟩ := L
  have aux_sym_8036 := hs.ne
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := hs.off 0 1 (by decide)
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
    rw [← hu 0]
    exact (S.aux_sym_6643).ne_zero_iff.mpr (aux_sym_8036 0)
  have h_step_41701 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_38452 : ∀ d, S.w d 2 < 1 := fun d => by
    have := lt_of_derivation_lem_79 S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨aux_sym_7579, -, h_step_10338⟩ := h_step_2653 K F D u hs S.aux_sym_6643 S.δ0 q0 h_step_41701 S.aux_sym_1668 aux_sym_706
  have h_step_10213 := h_step_10338 hz
  have h_step_15536 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 14 ≤ aux_sym_5278 D S.aux_sym_6643 S.δ0 u := by
    unfold aux_sym_5278
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 14 := not_lt.mp hlt
  have h_step_31368 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 14 = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := le_antisymm (h_step_15536.trans_eq h_step_10213.symm) hle
  have h_step_35628 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u ≠ 0 := by
    have h_step_24143 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 14 ≠ 0 := h_step_31368 ▸ aux_sym_7579
    exact fun h => h_step_24143 (by rw [h]; norm_num)
  have aux_sym_9897 : aux_sym_43 S.aux_sym_6643 u = 1 := by
    unfold aux_sym_43
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self aux_sym_6804]
  have h_step_45233 : aux_sym_2 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u ≤ aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 2 := by
    have aux_sym_10234 : (aux_sym_2 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u) ^ 7 ≤ aux_sym_5278 D S.aux_sym_6643 S.δ0 u := by
      unfold aux_sym_5278
      exact le_max_of_le_left (le_max_left _ _)
    have h : (aux_sym_2 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u) ^ 7 ≤ (aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact aux_sym_10234.trans (h_step_10213.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_step_31046 : (S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u ^ 2 ≤ aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 2 := by
    have hz2 : ((S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u ^ 2 / aux_sym_43 S.aux_sym_6643 u ^ 5) ^ 7 ≤
        aux_sym_5278 D S.aux_sym_6643 S.δ0 u := by
      unfold aux_sym_5278
      exact le_max_of_le_left (le_max_right _ _)
    rw [aux_sym_9897, one_pow, div_one] at hz2
    have h : ((S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u ^ 2) ^ 7 ≤
        (aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz2.trans (h_step_10213.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_step_4308 : aux_sym_2 D S.aux_sym_6643 u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1 : S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr aux_sym_6804), ← hu 1]
    exact hN.2.1
  have hB0 : S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u ≠ 0 := div_ne_zero ((S.aux_sym_6643).ne_zero_iff.mpr aux_sym_3145) aux_sym_6804
  have hc1 : (S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u < aux_sym_6248 D S.aux_sym_6643 S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp : 0 < (S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ h_step_4308))
    calc ((S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u) ^ 2
        = (S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 *
          ((S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u ^ 2) := by
          rw [mul_pow, pow_two ((S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7), mul_assoc]
      _ < (S.aux_sym_6643 (u 0 + u 1) / aux_sym_4 S.aux_sym_6643 u) ^ 7 * aux_sym_2 D S.aux_sym_6643 u ^ 2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 2 := h_step_31046
  have aux_sym_514 : aux_sym_6 D S.aux_sym_6643 u < aux_sym_6248 D S.aux_sym_6643 S.δ0 u := by
    rcases eq_or_ne (aux_sym_6 D S.aux_sym_6643 u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr h_step_35628
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc aux_sym_6 D S.aux_sym_6643 u ^ 2 = aux_sym_6 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u := pow_two _
        _ < aux_sym_2 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 2 := h_step_45233
  have hP : S.aux_sym_6643 (∏ i, u i) = aux_sym_4 S.aux_sym_6643 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have h_step_34109 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u = S.aux_sym_6643 ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7) * aux_sym_4 S.aux_sym_6643 u ^ 3 := by
    unfold aux_sym_6248
    rw [if_pos hN]
  have aux_sym_5952 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u = S.aux_sym_6643 (u 3 * aux_sym_8883 D S.δ0 u) ^ 7 := by
    rw [h_step_34109, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have h_step_27641 : ∀ i j, pp D S.aux_sym_6643 u i j ≤ aux_sym_2 D S.aux_sym_6643 u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2) (Finset.mem_univ (i, j))
  have aux_sym_9572 : S.aux_sym_6643 ((u 0 + u 1) / u 1) * S.aux_sym_6643 (aux_sym_165 D (u 1 / u 3)) <
      S.aux_sym_6643 (u 3 * aux_sym_8883 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← aux_sym_5952, mul_pow, map_div₀, hu 1, ← eq_of_valuation_derivation_lem_48 D S.aux_sym_6643 u hu aux_sym_6804 1 3]
    exact (mul_le_mul_right (h_step_27641 1 3) _).trans_lt hc1
  have aux_sym_8526 : (u 0 + u 1) / u 1 * aux_sym_165 D ((u 0 + u 1) / u 3) = -(u 2 / u 1) * aux_sym_165 D (u 2 / u 3) := by
    have h1 := aux_sym_8036 1
    have h2 := aux_sym_8036 2
    have h3 := aux_sym_8036 3
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have h_step_34884 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
      have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold aux_sym_165
    rw [h_step_34884]
    field_simp
  have aux_sym_10464 : S.aux_sym_6643 ((u 0 + u 1) / u 1) * S.aux_sym_6643 (aux_sym_165 D ((u 0 + u 1) / u 3)) <
      S.aux_sym_6643 (u 3 * aux_sym_8883 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← aux_sym_5952, ← map_mul, aux_sym_8526, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self aux_sym_6804,
      one_mul, ← eq_of_valuation_derivation_lem_48 D S.aux_sym_6643 u hu aux_sym_6804 2 3]
    exact (le_max_right _ _ : pp D S.aux_sym_6643 u 2 3 ≤ aux_sym_6 D S.aux_sym_6643 u).trans_lt aux_sym_514
  have aux_sym_7858 : ∀ δ : F → F, u 3 * aux_sym_8883 D δ u =
      (u 0 + u 1) / u 1 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
    intro δ
    have h1 := aux_sym_8036 1
    have h3 := aux_sym_8036 3
    unfold aux_sym_8883
    field_simp
  rw [aux_sym_7858] at aux_sym_9572 aux_sym_10464
  have h_step_2030 : ∀ d, S.w d (aux_sym_8883 D (S.δ d) u) = S.w d (aux_sym_8883 D S.δ0 u) := by
    intro d
    have hd := eq_of_derivation_lem_307 S (x := u 3 * aux_sym_8883 D (S.δ d) u) (y := u 3 * aux_sym_8883 D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (aux_sym_8036 3)) hd
    · rw [aux_sym_7858, aux_sym_7858, ← mul_sub, map_mul]
      rcases le_max_iff.mp (aux_sym_1425 S d (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)) (div_ne_zero aux_sym_3145 (aux_sym_8036 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt aux_sym_9572
      · exact (mul_le_mul_right h _).trans_lt aux_sym_10464
  have hg : (∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7 ≠ 0 := by
    intro h
    apply h_step_35628
    rw [h_step_34109, h, map_zero, zero_mul]
  have aux_sym_3246 : ∀ d, 0 ≤ aux_sym_9748 (S.w d ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7)) + 3 * aux_sym_9748 (aux_sym_4 (S.w d) u) := by
    intro d
    have h_step_3918 := of_derivation_lem_163 S aux_sym_8036 hN d
    obtain ⟨h_step_37161, -, h_step_21693⟩ := h_step_2653 K F D u hs (S.w d) (S.δ d) (q d) (h_step_38452 d) (S.ap d) (hf d)
    have h_step_29834 := h_step_21693 h_step_3918.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA : aux_sym_4 (S.w d) u = S.w d (u k) := hk
    have h_step_50798 : aux_sym_6248 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7) * aux_sym_4 (S.w d) u ^ 3 := by
      unfold aux_sym_6248
      rw [if_pos h_step_3918]
      simp only [map_mul, map_pow, h_step_2030 d]
    have hG : (∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7 * u k ^ 3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (aux_sym_8036 k))
    have h_step_48937 : aux_sym_6248 D (S.w d) (S.δ d) u = S.w d ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_step_50798, hnA, map_mul (S.w d) _ (u k ^ 3), map_pow]
    have h_step_33590 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u = S.aux_sym_6643 ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_step_34109, map_mul S.aux_sym_6643 _ (u k ^ 3), map_pow, hu k]
    have hlg : aux_sym_6360 (aux_sym_6248 D (S.w d) (S.δ d) u ^ 14) = aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) := by
      rw [h_step_46992 K F D u hs S q0 q hb aux_sym_706 hf d, h_step_48937, ← map_pow, S.size, map_pow, ← h_step_33590, h_step_31368]
    have h_step_19870 : aux_sym_6248 D (S.w d) (S.δ d) u ^ 14 ≤ aux_sym_5734 D (S.w d) (S.δ d) u := by
      rw [h_step_29834]
      unfold aux_sym_5278
      exact le_max_of_le_right (le_max_right _ _)
    have h_step_45127 : aux_sym_6248 D (S.w d) (S.δ d) u ≠ 0 := by
      rw [h_step_48937]
      exact (S.w d).ne_zero_iff.mpr hG
    have aux_sym_1338 := aux_le_lem_4320 (pow_ne_zero 14 h_step_45127) h_step_37161 hlg h_step_19870
    have hfl : aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd : S.w d ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd : aux_sym_4 (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (aux_sym_8036 k)
    rw [hfl, aux_eq_lem_9821 h_step_45127, h_step_50798, aux_eq_lem_3852 hgd (pow_ne_zero 3 hnd),
      aux_eq_lem_9821 hnd] at aux_sym_1338
    push_cast at aux_sym_1338
    omega
  obtain ⟨h_step_30808, h_step_54013⟩ := sum_lt_of_derivation_lem_2 S u hu hM
  have h3 : (Function.support fun d => 3 * aux_sym_9748 (aux_sym_4 (S.w d) u)).Finite := by
    refine h_step_30808.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have h_step_25190 : ∑ᶠ d, (aux_sym_9748 (S.w d ((∏ i, u i) * aux_sym_8883 D S.δ0 u ^ 7)) + 3 * aux_sym_9748 (aux_sym_4 (S.w d) u)) =
      3 * ∑ᶠ d, aux_sym_9748 (aux_sym_4 (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg aux_sym_3246
  rw [h_step_25190] at hnn
  omega

theorem eq_of_derivation_lem_163 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_165 D (g * h) = aux_sym_165 D g + aux_sym_165 D h := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_669 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem aux_lt_lem_1265 {R x y : Γ} (hx : (x ^ 2) ^ 49 < R) (hy : (y ^ 2) ^ 49 < R) :
    (max x y ^ 2) ^ 49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx

theorem le_of_valuation_lem_57 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1

theorem eq_of_valuation_lem_240 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvw : ∀ i, w (v i) = w (v 3)) : aux_sym_4 w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))

theorem eq_of_valuation_lem_281 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (aux_sym_6589 : ∀ i, v i ≠ 0) (hvw : ∀ i, w (v i) = w (v 3)) (E : F) :
    aux_sym_344 w v E = w (v 3 * E) ^ 49 := by
  have hN : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (aux_sym_6589 3)
  have hC : w (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e : (∏ i, v i) ^ 2 * E ^ 7 / v 0 =
      (v 3 * E) ^ 7 * (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) := by
    rw [Fin.prod_univ_four]
    have := aux_sym_6589 0
    have := aux_sym_6589 1
    have := aux_sym_6589 2
    have := aux_sym_6589 3
    field_simp
  unfold aux_sym_344
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]

theorem eq_of_valuation_derivation_lem_174 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (hvw : ∀ i, w (v i) = w (v 3)) (hN : aux_sym_7087 D w v) :
    aux_sym_6248 D w δ v = w ((v 0 + v 1) / v 3 * aux_sym_4775 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
  have aux_sym_4271 : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (aux_sym_6589 3)
  have hC : w (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self aux_sym_4271, one_pow, mul_one]
  have e : (∏ i, v i) * ((v 0 + v 1) * aux_sym_4775 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3)) ^ 7 *
      v 3 ^ 3 = ((v 0 + v 1) / v 3 * aux_sym_4775 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 *
      (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) := by
    rw [Fin.prod_univ_four]
    have := aux_sym_6589 0
    have := aux_sym_6589 1
    have := aux_sym_6589 2
    have := aux_sym_6589 3
    field_simp
  unfold aux_sym_6248 aux_sym_8883
  rw [if_pos hN, eq_of_valuation_lem_240 w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]

theorem le_of_valuation_derivation_lem_416 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ)
    (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) : w (b * aux_sym_4775 D δ (-1) b) ≤ w (D b) := by
  have e : b * aux_sym_4775 D δ (-1) b = -(δ (-1) / 2) * D b := by
    unfold aux_sym_4775 symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have h_step_14473 : 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ h_step_14473]
  exact le_of_valuation_lem_57 w δ hA

theorem of_derivation_lem_248 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) {U V b : F} (hU : U ≠ 0) (hV : V ≠ 0) :
    (b ^ 2 * aux_sym_198 D δ q (U * V) b + b * aux_sym_165 D (U * V) * (aux_sym_165 D b - aux_sym_165 D (U * V))) -
      (b ^ 2 * aux_sym_198 D δ q U b + b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U)) =
    b ^ 2 * (aux_sym_198 D δ q (U * V) b - aux_sym_198 D δ q U b - aux_sym_198 D δ q V b) + b ^ 2 * aux_sym_198 D δ q V b +
      aux_sym_165 D V * (b * aux_sym_165 D b - 2 * b * aux_sym_165 D U - b * aux_sym_165 D V) := by
  rw [eq_of_derivation_lem_163 D hU hV]
  ring

theorem aux_le_lem_3659 {a p q r M : Γ} (hp : a * p ≤ M) (hq : a * q ≤ M)
    (hr : a * r ≤ M) : a * max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp

theorem lt_of_valuation_derivation_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (R : Γ)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hu : ∀ i, w (u i) = w (u 3)) (hoff : u 0 + u 1 ≠ 0)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (aux_sym_5848 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hF : AuxStruct248 w δ q)
    (h2 : (2 : F) ≠ 0)
    (h_step_25479 : ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (aux_sym_198 D δ q (g * g') h - aux_sym_198 D δ q g h -
      aux_sym_198 D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (hb : w (u 0 + u 1) < w (u 3)) (hR : R ≠ 0)
    (hm : (max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) ^ 2) ^ 49 < R)
    (hJ1 : (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (h_step_35628 : (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hX : w (u 3 * (aux_sym_1012 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 ≤ R) :
    w (u 3 * (aux_sym_1012 D δ q u / u 0 + aux_sym_1012 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 < R := by
  obtain ⟨b, h_step_48490⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, h_step_6651⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, h_step_49860⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, h_step_5469⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have h_step_10306 := aux_sym_8036 0
  have hne1 := aux_sym_8036 1
  have hne2 := aux_sym_8036 2
  have h_step_19760 := aux_sym_8036 3
  have aux_sym_989 : b ≠ 0 := by rw [h_step_48490]; exact div_ne_zero hoff h_step_19760
  have h_step_23455 : U ≠ 0 := by rw [h_step_6651]; exact div_ne_zero (neg_ne_zero.mpr hne1) h_step_19760
  have hV0 : V ≠ 0 := by rw [h_step_49860]; exact div_ne_zero h_step_10306 hne1
  have hx0 : x ≠ 0 := by rw [h_step_5469]; exact div_ne_zero hne1 h_step_19760
  have hN : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h_step_19760
  have unit : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb : w b < 1 := by
    rw [h_step_48490, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have h_step_7114 : w b ≤ 1 := hwb.le
  have h_step_28833 : w 2 ≤ 1 := aux_sym_5848.le
  have hbu : u 0 = b * u 3 - u 1 := by rw [h_step_48490]; field_simp; ring
  have h1b : 1 + b = -(u 2 / u 3) := by
    rw [h_step_48490]
    field_simp
    linear_combination hsum
  have h_step_15767 : w (1 + b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have h_step_35433 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_15767
    exact zero_ne_one h_step_15767
  obtain ⟨aux_sym_7238, h_step_36681⟩ : ∃ X, X = b ^ 2 * aux_sym_198 D δ q U b + b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U) :=
    ⟨_, rfl⟩
  obtain ⟨h_step_20275, h_step_5023⟩ : ∃ X, X = b ^ 2 * aux_sym_198 D δ q (U * V) b +
      b * aux_sym_165 D (U * V) * (aux_sym_165 D b - aux_sym_165 D (U * V)) := ⟨_, rfl⟩
  have h_step_48485 : aux_sym_1012 D δ q u = aux_sym_7238 / (1 + b) ^ 2 := by
    rw [h_step_36681, h_step_48490, h_step_6651]
    rfl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have aux_sym_7858 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have h_step_33990 : aux_sym_1012 D δ q (u ∘ swap 0 1) = h_step_20275 / (1 + b) ^ 2 := by
    have hUV : U * V = -u 0 / u 3 := by rw [h_step_6651, h_step_49860]; field_simp
    rw [h_step_5023, hUV, h_step_48490]
    simp only [aux_sym_1012, e0, e1, aux_sym_7858, add_comm (u 1) (u 0)]
  have hsplit : u 3 * (aux_sym_1012 D δ q u / u 0 + aux_sym_1012 D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0 * (u 3 / u 1) * (u 1 / u 3 * (aux_sym_7238 - h_step_20275) + b * h_step_20275) / (1 + b) ^ 2 := by
    rw [h_step_48485, h_step_33990]
    field_simp
    rw [hbu]
    ring
  have h_step_13688 : w h_step_20275 ^ 49 ≤ R := by
    have e : u 3 * (aux_sym_1012 D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1 * h_step_20275 / (1 + b) ^ 2 := by
      rw [h_step_33990]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, h_step_15767, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, h_step_20199⟩ : ∃ m, m = max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← h_step_20199] at hm
  have hwa : w (aux_sym_165 D V) ≤ m := by rw [h_step_20199, h_step_49860]; exact le_max_left _ _
  have h_step_46571 : D b = -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23 : u 2 / u 3 ≠ 0 := div_ne_zero hne2 h_step_19760
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold aux_sym_165
    field_simp
  have h_step_19562 : w (D b) ≤ m := by
    rw [h_step_46571, Valuation.map_mul, Valuation.map_neg, unit, one_mul, h_step_20199]
    exact le_max_right _ _
  have h_step_31722 : b * aux_sym_165 D b = D b := by
    unfold aux_sym_165
    field_simp
  have hUx : U = -x := by rw [h_step_6651, h_step_5469, neg_div]
  have h_step_2030 : b * aux_sym_165 D x = -(u 0 / u 3 * aux_sym_165 D (u 0 / u 1) + u 2 / u 3 * aux_sym_165 D (u 2 / u 3)) := by
    have hu2 : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    have hD : D (u 2) = -(D (u 0) + D (u 1) + D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0 + u 1 + u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [h_step_48490, h_step_5469]
    unfold aux_sym_165
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe : w b * w (aux_sym_165 D U) ≤ m := by
    rw [hUx, eq_of_derivation_lem_669, ← Valuation.map_mul, h_step_2030, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, h_step_20199]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, h_step_20199]
      exact le_max_right _ _
  rw [← h_step_48490, ← h_step_5469] at hJ1
  rw [← h_step_48490] at h_step_35628
  obtain ⟨M, h_step_20107⟩ : ∃ M, M = max (max (w (b * aux_sym_4775 D δ x b)) (w (b * aux_sym_4775 D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM : (M ^ 2) ^ 49 < R := by
    rw [h_step_20107]
    exact aux_lt_lem_1265 (aux_lt_lem_1265 hJ1 h_step_35628) hm
  have hmM : m ≤ M := by rw [h_step_20107]; exact le_max_right _ _
  have h_step_33374 : w (b * aux_sym_4775 D δ x b) ≤ M := by
    rw [h_step_20107]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_27699 : w (b * aux_sym_4775 D δ (u 0 / u 3) b) ≤ M := by
    rw [h_step_20107]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_49512 : w (D b) ≤ M := le_trans h_step_19562 hmM
  have h_step_1806 : ∀ g, w (b * g) ≤ w b * w (aux_sym_165 D b) → w (b * g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, h_step_31722]
    exact h_step_49512
  have h_step_18426 : w (b * aux_sym_4775 D δ U b) ≤ M := by
    have em := le_of_valuation_derivation_lem_14 D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 aux_sym_989
    have aux_sym_1384 : b * aux_sym_4775 D δ U b = b * aux_sym_4775 D δ (-1) b + b * aux_sym_4775 D δ x b +
        b * (aux_sym_4775 D δ (-1 * x) b - aux_sym_4775 D δ (-1) b - aux_sym_4775 D δ x b) := by
      rw [hUx, show -x = -1 * x by ring]
      ring
    rw [aux_sym_1384]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ h_step_33374) ?_
    · exact le_trans (le_of_valuation_derivation_lem_416 D w δ hA h2 aux_sym_989) h_step_49512
    · refine h_step_1806 _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have h_step_43549 : w (b * aux_sym_4775 D δ V b) ≤ M := by
    have em := le_of_valuation_derivation_lem_14 D w δ hA h2 hV0 hx0 aux_sym_989
    have hVx : u 0 / u 3 = V * x := by rw [h_step_49860, h_step_5469]; field_simp
    have aux_sym_10544 : b * aux_sym_4775 D δ V b = b * aux_sym_4775 D δ (u 0 / u 3) b - b * aux_sym_4775 D δ x b -
        b * (aux_sym_4775 D δ (V * x) b - aux_sym_4775 D δ V b - aux_sym_4775 D δ x b) := by
      rw [hVx]
      ring
    rw [aux_sym_10544]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_step_27699 h_step_33374) ?_
    refine h_step_1806 _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have h_step_33636 : w b * w (aux_sym_165 D b) ≤ M := by rw [← Valuation.map_mul, h_step_31722]; exact h_step_49512
  have aux_sym_9572 : w (b ^ 2 * (aux_sym_198 D δ q (U * V) b - aux_sym_198 D δ q U b - aux_sym_198 D δ q V b)) ≤ M ^ 2 := by
    have hl := h_step_25479 U b V h_step_23455 aux_sym_989 hV0
    have hsU : w b * size D w δ U b ≤ M := by
      unfold size
      refine aux_le_lem_3659 ?_ ?_ h_step_33636
      · rw [← Valuation.map_mul]; exact h_step_18426
      · exact le_trans hbe hmM
    have h_step_7101 : w b * size D w δ V b ≤ M := by
      unfold size
      refine aux_le_lem_3659 ?_ ?_ h_step_33636
      · rw [← Valuation.map_mul]; exact h_step_43549
      · exact le_trans (mul_le_of_le_one_left' h_step_7114) (le_trans hwa hmM)
    have hmax : w b * max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact h_step_7101
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b ^ 2 * w (aux_sym_198 D δ q (U * V) b - aux_sym_198 D δ q U b - aux_sym_198 D δ q V b)
        ≤ w b ^ 2 * (w 2 * max (size D w δ U b) (size D w δ V b) ^ 2) := mul_le_mul' le_rfl hl
      _ ≤ w b ^ 2 * max (size D w δ U b) (size D w δ V b) ^ 2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' h_step_28833)
      _ = (w b * max (size D w δ U b) (size D w δ V b)) ^ 2 := by rw [mul_pow]
      _ ≤ M ^ 2 := pow_le_pow_left' hmax 2
  have aux_sym_10464 : w (b ^ 2 * aux_sym_198 D δ q V b) ≤ M ^ 2 := by
    have aux_sym_2110 : b ^ 2 * aux_sym_198 D δ q V b = (b * aux_sym_4775 D δ V b) ^ 2 + q V / V ^ 2 * (b * aux_sym_165 D b) ^ 2 +
        q b * aux_sym_165 D V ^ 2 + b * aux_sym_165 D V * (b * aux_sym_165 D b) := by
      unfold aux_sym_198
      field_simp
    have hqV : w (q V / V ^ 2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb : w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' h_step_7114 2)
    rw [aux_sym_2110, h_step_31722]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' h_step_43549 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' h_step_49512 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' h_step_7114) (le_trans hwa hmM)) h_step_49512
  have aux_sym_9278 : w (aux_sym_165 D V * (b * aux_sym_165 D b - 2 * b * aux_sym_165 D U - b * aux_sym_165 D V)) ≤ M ^ 2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [h_step_31722]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_step_49512 ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' h_step_28833) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' h_step_7114) (le_trans hwa hmM)
  have hdiff : w (h_step_20275 - aux_sym_7238) ≤ M ^ 2 := by
    rw [h_step_5023, h_step_36681, of_derivation_lem_248 D δ q h_step_23455 hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w aux_sym_9572 aux_sym_10464) aux_sym_9278
  have hbound : w (u 3 * (aux_sym_1012 D δ q u / u 0 + aux_sym_1012 D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M ^ 2) (w b * w h_step_20275) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, h_step_15767, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M ^ 2) (w b * w h_step_20275) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b ^ 49 * w h_step_20275 ^ 49 ≤ w b ^ 49 * R := mul_le_mul' le_rfl h_step_13688
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM


theorem of_derivation_lem_143 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hz : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (hu : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u)
    (hN : aux_sym_7087 D S.aux_sym_6643 u) (aux_sym_5952 : aux_sym_6248 D S.aux_sym_6643 S.δ0 u ^ 14 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u)
    (hJ' : aux_sym_6248 D S.aux_sym_6643 S.δ0 (u ∘ swap 0 1) ^ 14 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u) :
    aux_sym_344 S.aux_sym_6643 u (aux_sym_1012 D S.δ0 q0 u / u 0 + aux_sym_1012 D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hS' := of_derivation_lem_117 hS (swap 0 1)
  have hs' : aux_sym_9970 D (u ∘ swap 0 1) := hS'.2.1
  have hF : AuxStruct248 S.aux_sym_6643 S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hF
  have h_step_25479 := hS.1.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hF
  have h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := hsy.1
  have h_step_10338 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_5278 D S.aux_sym_6643 S.δ0 u := hsy.2.2 hz
  have h_step_14898 : aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ swap 0 1) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := hsy.2.1 (swap 0 1)
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : ∀ i, S.aux_sym_6643 (u i) = S.aux_sym_6643 (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : aux_sym_6 D S.aux_sym_6643 (u ∘ swap 0 1) < aux_sym_2 D S.aux_sym_6643 (u ∘ swap 0 1) := by
    rw [eq_of_valuation_derivation_lem_272, eq_of_valuation_derivation_lem_301]
    exact hz
  have hu' : ∀ i, S.aux_sym_6643 ((u ∘ swap 0 1) i) = aux_sym_4 S.aux_sym_6643 (u ∘ swap 0 1) := fun i => by
    rw [aux_sym_7268]
    exact hu _
  have hN' : aux_sym_7087 D S.aux_sym_6643 (u ∘ swap 0 1) := of_valuation_derivation_lem_58 D _ S.aux_sym_6643 hs' hz' hu'
  have h_step_38136 : ∀ i, S.aux_sym_6643 ((u ∘ swap 0 1) i) = S.aux_sym_6643 ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e : ∀ y : Γ, (y ^ 2) ^ 49 = (y ^ 7) ^ 14 := fun y => by rw [← pow_mul, ← pow_mul]
  have h_step_8231 : (aux_sym_2 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u) ^ 7 ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [h_step_10338]
    unfold aux_sym_5278
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : (max (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) ^ 2) ^ 49 <
      aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
      rw [← hu 0]
      exact S.aux_sym_6643.ne_zero_iff.mpr (hs.ne 0)
    have hpp : ∀ i j, pp D S.aux_sym_6643 u i j = S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ^ 7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 aux_sym_6804)]
    have hle : max (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) ^ 7 ≤ aux_sym_6 D S.aux_sym_6643 u := by
      unfold aux_sym_6
      rw [hpp, hpp]
      rcases le_total (S.aux_sym_6643 (aux_sym_165 D (u 0 / u 1))) (S.aux_sym_6643 (aux_sym_165 D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0 : aux_sym_6 D S.aux_sym_6643 u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr h_step_12408
    · have hlt : aux_sym_6 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2 : aux_sym_6 D S.aux_sym_6643 u ^ 14 = (aux_sym_6 D S.aux_sym_6643 u * aux_sym_6 D S.aux_sym_6643 u) ^ 7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) h_step_8231
  have hJ1 : (S.aux_sym_6643 ((u 0 + u 1) / u 3 * aux_sym_4775 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [eq_of_valuation_derivation_lem_174 D S.aux_sym_6643 S.δ0 u hs.ne hu3 hN] at aux_sym_5952
    rw [e]
    exact aux_sym_5952
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have aux_sym_7858 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have h_step_35628 : (S.aux_sym_6643 ((u 0 + u 1) / u 3 * aux_sym_4775 D S.δ0 (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [eq_of_valuation_derivation_lem_174 D S.aux_sym_6643 S.δ0 (u ∘ swap 0 1) hs'.ne h_step_38136 hN', e0, e1, aux_sym_7858,
      add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have aux_sym_4735 : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ swap 0 1) (aux_sym_1012 D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ aux_sym_4735).1
  rw [eq_of_valuation_lem_281 S.aux_sym_6643 _ hs'.ne h_step_38136, h_step_14898, aux_sym_7858] at hX
  rw [eq_of_valuation_lem_281 S.aux_sym_6643 u hs.ne hu3]
  exact lt_of_valuation_derivation_lem_50 D S.aux_sym_6643 S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.aux_sym_1668 hF h2 (fun g h g' hg hh hg' => (h_step_25479 g h g' hg hh hg').1) hN.2.2 h_step_12408 hm hJ1 h_step_35628 hX

theorem eq_of_valuation_lem_116 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_5432 aux_sym_10280 : F) (R : Γ)
    (aux_sym_3145 : w (u 0) = w (u 1)) (h0 : aux_sym_344 w u aux_sym_5432 = R) (hs : aux_sym_344 w u (aux_sym_5432 + aux_sym_10280) < R) :
    aux_sym_344 w (u ∘ swap 0 1) aux_sym_10280 = R := by
  have key : ∀ (v : Fin 4 → F) (E : F),
      aux_sym_344 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro v E
    rw [aux_sym_344, map_div₀, map_mul, map_pow, map_pow]
  have hlt : w (aux_sym_5432 + aux_sym_10280) < w aux_sym_5432 := by
    by_contra aux_sym_1561
    have hle : w aux_sym_5432 ≤ w (aux_sym_5432 + aux_sym_10280) := not_lt.mp aux_sym_1561
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE : w aux_sym_10280 = w aux_sym_5432 := by
    have h1 : w (aux_sym_10280 - -aux_sym_5432) < w (-aux_sym_5432) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp : ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have h_step_42554 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, h_step_42554, hE, aux_sym_3145]


theorem mem_of_derivation_lem_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hz : aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u) (h0 : 0 ∈ I) : 1 ∈ I := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hu := eq_of_valuation_derivation_lem_220 D u S.aux_sym_6643 hs hz (lt_of_derivation_lem_7 hS)
  have hN := of_valuation_derivation_lem_58 D u S.aux_sym_6643 hs hz hu
  have hS' := of_derivation_lem_117 hS (swap 0 1)
  have hz' : aux_sym_6 D S.aux_sym_6643 (u ∘ swap 0 1) < aux_sym_2 D S.aux_sym_6643 (u ∘ swap 0 1) := by
    rw [eq_of_valuation_derivation_lem_272, eq_of_valuation_derivation_lem_301]
    exact hz
  have hs' : aux_sym_9970 D (u ∘ swap 0 1) := hS'.2.1
  have hu' := eq_of_valuation_derivation_lem_220 D _ S.aux_sym_6643 hs' hz' (lt_of_derivation_lem_7 hS')
  have hN' := of_valuation_derivation_lem_58 D _ S.aux_sym_6643 hs' hz' hu'
  have aux_sym_5952 := lt_of_derivation_lem_111 hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 (u ∘ swap 0 1) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : aux_sym_6248 D S.aux_sym_6643 S.δ0 (u ∘ swap 0 1) ^ 14 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [← h_step_10213]
    exact lt_of_derivation_lem_111 hS' hz' hu' hN'
  have hP := of_derivation_lem_143 hS hz hu hN aux_sym_5952 hJ'
  have h_step_4308 : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ ⇑(1 : Perm (Fin 4))) (aux_sym_1012 D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0 : aux_sym_344 S.aux_sym_6643 u (aux_sym_1012 D S.δ0 q0 u / u 0) = aux_sym_5734 D S.aux_sym_6643 S.δ0 u :=
    (lt_of_derivation_lem_122 hS 1 _ h_step_4308).1 (by simpa using h0)
  have aux_sym_4735 : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ ⇑(swap (0 : Fin 4) 1))
      (aux_sym_1012 D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := eq_of_valuation_lem_116 S.aux_sym_6643 u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (lt_of_derivation_lem_122 hS (swap 0 1) _ aux_sym_4735).2 (by simpa using h1)
  exact (ne_of_lt this) n1


def aux_sym_1578 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)

theorem aux_eq_lem_5217 {γ γ' : Γ} (h0 : γ ≠ 0) (h_step_51736 : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ')
    (ho : aux_sym_9748 γ = aux_sym_9748 γ') : γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_step_51736
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem aux_lt_lem_1063 {γ γ' : Γ} (h_step_51736 : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') : γ < γ' := by
  by_cases h0 : γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr h_step_51736
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_step_51736
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)

theorem aux_lt_lem_473 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ < γ') (ho : aux_sym_9748 γ = aux_sym_9748 γ') :
    aux_sym_6360 γ < aux_sym_6360 γ' := by
  have h_step_51736 : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_step_51736
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)

theorem aux_eq_lem_12709 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h

theorem aux_lt_lem_929 {A N a b t : Γ} (hA : A ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (ht : t < 1) (h : (A * a ^ 7 / N) ^ 7 ≤ t ^ 49 * (A * b ^ 7 / N) ^ 7) : a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX : (A * b ^ 7 / N) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1 : (A * b ^ 7 / N) ^ 7 ≤ (A * a ^ 7 / N) ^ 7 := by
    gcongr
    exact zero_le
  have h2 : t ^ 49 * (A * b ^ 7 / N) ^ 7 < (A * b ^ 7 / N) ^ 7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))

theorem alg_hom_prod_eq_zero_of_derivation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (σ : Perm (Fin 4)) (E : F) (hE : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E) (hk : σ 0 ∈ I) :
    (∀ d, aux_sym_9748 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) := by
  have hA := of_derivation_lem_117 hS σ
  have hB := (lt_of_derivation_lem_122 hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, aux_sym_706, hf, hT, -, -⟩ := hS
  have h_step_31842 : aux_sym_9970 D (u ∘ σ) := hA.2.1
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_19722 := hL.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 h2 S.aux_sym_1668 aux_sym_706
  have h_step_12408 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := h_step_19722.1
  have aux_sym_8200 : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) with h_step_3303
  have hBf : S.aux_sym_6643 f ^ 7 = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [← hB]
    unfold aux_sym_344
    rw [aux_sym_8200]
    rfl
  have h_step_14599 : S.aux_sym_6643 f ≠ 0 := fun h => h_step_12408 (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu : ∀ i, u i ≠ 0 := hs.ne
  have h_step_39519 : E ≠ 0 := by
    rintro rfl
    exact h_step_14599 (by simp [f])
  have key : ∀ d, S.w d f = S.aux_sym_6643 f := by
    intro d
    have aux_sym_6589 := (hT.2 (σ 0) d).1 hk
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        auxDef_4460 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra aux_sym_8036
      unfold aux_sym_8261 at aux_sym_6589
      rw [dif_neg aux_sym_8036] at aux_sym_6589
      exact h_step_12408 aux_sym_6589.symm
    unfold aux_sym_8261 at aux_sym_6589
    rw [dif_pos hex] at aux_sym_6589
    obtain ⟨hc0, h_step_34580⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with h_step_42058
    have hv' : S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) ^ 7 = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
      rw [← aux_sym_6589]
      unfold aux_sym_344
      rw [aux_sym_8200, Function.comp_apply, hc0]
    have hρ : (σ⁻¹ * π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * π) = u ∘ π := by
      ext i
      simp
    have h_step_46096 := hL.2.2.2.2.1 K F D (u ∘ σ) h_step_31842 S q0 q hb aux_sym_706 hf d (σ⁻¹ * π) E E' hρ hE
      (by rw [hcomp]; exact h_step_34580)
    rw [h_step_19722.2.1 σ, ← hBf] at h_step_46096
    unfold aux_sym_344 at h_step_46096
    rw [aux_sym_8200, Function.comp_apply] at h_step_46096
    have h_step_12015 : S.w d E' = S.w d E := by
      by_cases h_step_266 : E = E'
      · rw [h_step_266]
      have h_step_14694 : S.aux_sym_6643 (E - E') < S.aux_sym_6643 E := by
        refine aux_lt_lem_929 (A := S.aux_sym_6643 ((∏ i, u i) ^ 2)) (N := S.aux_sym_6643 (u (σ 0)))
          (t := S.aux_sym_6643 2) ?_ ?_ ?_ h2 ?_
        · exact (S.aux_sym_6643.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.aux_sym_6643.ne_zero_iff).mpr (hu _)
        · exact (S.aux_sym_6643.ne_zero_iff).mpr h_step_39519
        · simpa only [f, map_div₀, map_mul, map_pow] using h_step_46096
      have hl : aux_sym_6360 (S.w d (E - E')) < aux_sym_6360 (S.w d E) := by
        rw [S.size, S.size]
        exact aux_lt_lem_473 ((S.aux_sym_6643.ne_zero_iff).mpr (sub_ne_zero.mpr h_step_266)) h_step_14694
          (by rw [S.aux_sym_4058, S.aux_sym_4058])
      have hlt := aux_lt_lem_1063 ((S.w d).ne_zero_iff.mpr h_step_39519) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1 : S.w d f = S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, h_step_12015]
    rw [h1]
    exact aux_eq_lem_12709 (hv'.trans hBf.symm)
  have aux_sym_1338 : ∀ d, aux_sym_9748 (S.w d f) = 0 := fun d => by rw [key d, S.aux_sym_4058]
  refine ⟨aux_sym_1338, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have h_step_22640 : algebraMap K F ρ ≠ 0 := fun h => h_step_14599 (by rw [hρ, h, map_zero])
  have hg : ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd : S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine aux_eq_lem_5217 ((S.w d).ne_zero_iff.mpr h_step_22640) h_step_14599 ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.aux_sym_4058]
    rw [map_div₀, hd, div_self (by rw [key d]; exact h_step_14599)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ * c, ?_⟩
  have he : f - algebraMap K F (ρ * c) =
      algebraMap K F ρ * (f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr h_step_14599)
  simpa using this

theorem aux_le_lem_1581 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') (hl : aux_sym_6360 γ = aux_sym_6360 γ') :
    aux_sym_9748 γ' ≤ aux_sym_9748 γ := by
  have h_step_51736 : γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_step_51736
  have hx : x ≤ y := WithZero.coe_le_coe.mp h
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem eq_of_derivation_lem_419 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir) :
    ∃ a, aux_sym_4 (S.w d) u = S.w d (u a) ∧ aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ a))⟩
  have hk : u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1 : S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := aux_le_lem_589 ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := aux_le_lem_3676 (S.aux_sym_6643.ne_zero_iff.mpr hk) h2 (S.aux_sym_4058 _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr (hu a)))] at h3

theorem le_of_derivation_lem_96 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (i j : Fin 4) (h : pp D S.aux_sym_6643 u i j = aux_sym_2 D S.aux_sym_6643 u) (d : S.Dir) :
    0 ≤ aux_sym_9748 (pp D (S.w d) u i j) := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hE : aux_sym_2 D (S.w d) u ≤ aux_sym_2 D S.aux_sym_6643 u := hS.2.2.2.2.2.2.2 d
  have hle : pp D (S.w d) u i j ≤ pp D S.aux_sym_6643 u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := eq_of_derivation_lem_419 S u hs.ne d
  have e1 : pp D (S.w d) u i j = S.w d (u i * u j * aux_sym_165 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0 : pp D S.aux_sym_6643 u i j = S.aux_sym_6643 (u i * u j * aux_sym_165 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha0, map_div₀, map_pow S.aux_sym_6643 (u a)]
  by_cases hz : pp D (S.w d) u i j = 0
  · rw [hz]
    simp [aux_sym_9748]
  · have := aux_le_lem_1581 hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.aux_sym_4058] at this

theorem aux_le_lem_8802 {N a t M R x : Γ} (hN : N ≠ 0) (hx : x ≤ t * (N * M) ^ 2)
    (hM : a * M ^ 7 / N ≤ R) :
    ((N * N * a * N) ^ 2 * (x / (N * N ^ 2)) ^ 7 / N) ^ 7 ≤ t ^ 49 * R ^ 14 := by
  have e : ((N * N * a * N) ^ 2 * (t * (N * M) ^ 2 / (N * N ^ 2)) ^ 7 / N) ^ 7 =
      t ^ 49 * (a * M ^ 7 / N) ^ 14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7

theorem aux_le_lem_1940 {N a R x y : Γ} (hx : a * x ^ 7 / N ≤ R) (hy : a * y ^ 7 / N ≤ R) :
    a * max x y ^ 7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem aux_exists_lem_97 (f : Fin 4 → Fin 4 → Γ) (hf : ∀ i j, f i j = f j i) (τ : Perm (Fin 4)) :
    ∃ j : Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ j : Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs : ∀ a b c d : Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn : [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0 : Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩

theorem of_valuation_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (h : auxDef_5698 D w (u ∘ σ)) :
    auxDef_5698 D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := aux_exists_lem_97 (pp D w u) (eq_of_valuation_derivation_lem_147 D w u) (σ * swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1 : aux_sym_7863 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
  have e2 : aux_sym_7863 j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, eq_of_valuation_derivation_lem_301, aux_sym_6, eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, hj] at hi
  rw [e2, aux_sym_6, eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78]
  exact hi

theorem prod_le_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = aux_sym_4 w v) (h1 : w (v 1) = aux_sym_4 w v) (h3 : w (v 3) = aux_sym_4 w v)
    (hk : w (v 1 ^ 2 * aux_sym_260 D δ q v + v 0 ^ 2 * aux_sym_260 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * aux_sym_165 D (v 2 / v 3))) ^ 2) :
    w ((∏ i, v i) ^ 2 * (aux_sym_260 D δ q v / v 0 + v 0 * aux_sym_260 D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v / v 1) ^ 7 / v 0) ^ 7 ≤
      w 2 ^ 49 * max (aux_sym_2 D w v) (aux_sym_1578 D w δ v) ^ 14 := by
  have hN : aux_sym_4 w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (aux_sym_6589 0)
  have ha : w (v 2) ≤ aux_sym_4 w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP : w (∏ i, v i) = aux_sym_4 w v * aux_sym_4 w v * w (v 2) * aux_sym_4 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp : ∀ i j, pp D w v i j ≤ max (aux_sym_2 D w v) (aux_sym_1578 D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk : ∀ k, aux_sym_7353 D w δ (v ∘ swap 0 k) ≤ max (aux_sym_2 D w v) (aux_sym_1578 D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k : Fin 4 => aux_sym_7353 D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom : ∀ i, w (v 2) ≤ w (v i) →
      w (v 2) * w (aux_sym_165 D (v i / v 3)) ^ 7 / aux_sym_4 w v ≤ max (aux_sym_2 D w v) (aux_sym_1578 D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e : pp D w v i 3 = w (v i) * w (aux_sym_165 D (v i / v 3)) ^ 7 / aux_sym_4 w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (aux_sym_4 w v), div_eq_mul_inv _ (aux_sym_4 w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have h_step_34372 : ∀ (k : Fin 4) (g : F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2) * w (aux_sym_4775 D δ (g / v 3) (v 2 / v 3)) ^ 7 / aux_sym_4 w v ≤
        max (aux_sym_2 D w v) (aux_sym_1578 D w δ v) := by
    intro k g e1 e2 aux_sym_7858
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp : ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [aux_sym_7353, aux_sym_7268, hp, e1, e2, aux_sym_7858, map_mul, map_pow, hP]
    field_simp
  have aux_sym_543 := hom 0 (h0 ▸ ha)
  have aux_sym_9003 := hom 1 (h1 ▸ ha)
  have aux_sym_6212 := hom 2 le_rfl
  have aux_sym_7167 := h_step_34372 0 (v 1) rfl rfl rfl
  have aux_sym_3336 := h_step_34372 1 (v 0) rfl rfl rfl
  have hM := aux_le_lem_1940 (aux_le_lem_1940 (aux_le_lem_1940 aux_sym_7167 (aux_le_lem_1940 aux_sym_9003 aux_sym_6212))
    (aux_le_lem_1940 aux_sym_3336 (aux_le_lem_1940 aux_sym_543 aux_sym_6212))) aux_sym_6212
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e : aux_sym_260 D δ q v / v 0 + v 0 * aux_sym_260 D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v / v 1 =
      (v 1 ^ 2 * aux_sym_260 D δ q v + v 0 ^ 2 * aux_sym_260 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v) / (v 0 * v 1 ^ 2) := by
    have := aux_sym_6589 0
    have := aux_sym_6589 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact aux_le_lem_8802 hN hk hM

theorem prod_le_of_derivation_lem_6 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hz : ¬ auxDef_5698 D S.aux_sym_6643 u) (σ : Perm (Fin 4))
    (h0 : S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u) (h1 : S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u)
    (h3 : S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u) :
    S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hs' : aux_sym_9970 D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.aux_sym_8187
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (aux_sym_7268 S.aux_sym_6643 u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  have h_step_2030 : AuxNs411 := hS.1.1.2.2.1
  have hk := (h_step_2030 K F D (u ∘ σ) hs' S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1 (h3.trans hN)).2
  have hb := prod_le_of_valuation_derivation_lem D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR : aux_sym_5734 D S.aux_sym_6643 S.δ0 u =
      max (aux_sym_2 D S.aux_sym_6643 (u ∘ σ)) (aux_sym_1578 D S.aux_sym_6643 S.δ0 (u ∘ σ)) ^ 14 := by
    rw [← hsy.2.1 σ, aux_sym_5734, dite_eq_right fun h => hz (of_valuation_derivation_lem_9 D S.aux_sym_6643 u σ h)]
    rfl
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb

def derivationAlgHomProdDef {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : aux_sym_348 2 K F D) (q0 : F → F) (I : Set (Fin 4)) : Prop :=
  ¬ auxDef_5698 D S.aux_sym_6643 u ∧
  (∀ (σ : Perm (Fin 4)) E, auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E = aux_sym_5734 D S.aux_sym_6643 S.δ0 u) ∧
      (σ 0 ∉ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E < aux_sym_5734 D S.aux_sym_6643 S.δ0 u)) ∧
  (∀ (σ : Perm (Fin 4)) E, auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, aux_sym_9748 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) ∧
  (∀ i j, pp D S.aux_sym_6643 u i j = aux_sym_2 D S.aux_sym_6643 u → ∀ d, 0 ≤ aux_sym_9748 (pp D (S.w d) u i j)) ∧
  (∀ σ : Perm (Fin 4), S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u →
    S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u →
    S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u) ∧
  aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u

structure Choice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : aux_sym_348 2 K F D) (q0 : F → F) (I : Set (Fin 4)) where
  σ : Fin 4 → Perm (Fin 4)
  E : Fin 4 → F
  c : Fin 4 → K
  fix : ∀ k, σ k 0 = k
  fld_2525 : ∀ k, auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ k) (E k)
  aux_sym_2745 : ∀ k ∈ I, S.aux_sym_6643 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F (c k)) <
    S.aux_sym_6643 ((∏ i, u i) ^ 2 * E k ^ 7 / u k)

def aux_decl_721 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : Γ :=
  aux_sym_2 D w u ^ 4 * aux_sym_4 w u ^ 16
theorem nonempty_of_derivation_lem_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hM : derivationAlgHomProdDef u S q0 I) : Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1).1
  choose σ E hfix h_step_13830 using hN
  have hc : ∀ k, ∃ c : K, k ∈ I →
      S.aux_sym_6643 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F c) <
        S.aux_sym_6643 ((∏ i, u i) ^ 2 * E k ^ 7 / u k) := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (h_step_13830 k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, h_step_13830, hc⟩⟩

def valuationDef_15 {F : Type} [Field F] (W : Valuation F Γ) (c T : Γ) (x : F) : Prop :=
  W x ^ 7 * c ≤ T

theorem of_valuation_lem_20 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : valuationDef_15 W c T x) (hy : valuationDef_15 W c T y) :
    valuationDef_15 W c T (x + y) := by
  unfold valuationDef_15 at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem of_valuation_lem_5 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x : F}
    (hx : valuationDef_15 W c T x) : valuationDef_15 W c T (-x) := by
  unfold valuationDef_15 at *
  rwa [Valuation.map_neg]

theorem of_valuation_lem_35 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : valuationDef_15 W c T x) (hy : valuationDef_15 W c T y) :
    valuationDef_15 W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact of_valuation_lem_20 hx (of_valuation_lem_5 hy)

theorem lt_of_valuation_lem_119 {F : Type} [Field F] {W : Valuation F Γ} {c t T : Γ} {x : F}
    (ht : t < 1) (hT : T ≠ 0) (h : valuationDef_15 W c (t ^ 7 * T) x) : W x ^ 7 * c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))

theorem lt_of_valuation_lem_97 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x + y) ^ 7 * c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem lt_of_valuation_lem_180 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x - y) ^ 7 * c < T := by
  rw [sub_eq_add_neg]
  exact lt_of_valuation_lem_97 hx (by rwa [Valuation.map_neg])

theorem of_valuation_lem_14 {F : Type} [Field F] (W : Valuation F Γ) {P Z h_step_15322 ul : F} {N t e : Γ}
    (hN : N ≠ 0) (h_step_27189 : W h_step_15322 = N) (hul : W ul ≤ N)
    (h : W (P ^ 2 * Z ^ 7 / h_step_15322) ^ 7 ≤ t ^ 49 * e ^ 14) :
    valuationDef_15 W (W P ^ 2) (t ^ 7 * (e ^ 2 * N ^ 8)) (ul * Z) := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ t ^ 7 * e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have h_step_33036 : (t ^ 7 * e ^ 2) ^ 7 = t ^ 49 * e ^ 14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [h_step_33036]
    rwa [map_div₀, map_mul, map_pow, map_pow, h_step_27189] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ t ^ 7 * e ^ 2 * N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold valuationDef_15
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ N ^ 7 * (t ^ 7 * e ^ 2 * N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by rw [pow_succ N 7]; ac_rfl

theorem lt_of_valuation_lem_102 {F : Type} [Field F] (W : Valuation F Γ) {P Z h_step_15322 ul : F} {N e : Γ}
    (hN : N ≠ 0) (he : e ≠ 0) (h_step_27189 : W h_step_15322 = N) (hul : W ul < N)
    (h : W (P ^ 2 * Z ^ 7 / h_step_15322) ^ 7 ≤ e ^ 14) :
    W (ul * Z) ^ 7 * W P ^ 2 < e ^ 2 * N ^ 8 := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, h_step_27189] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ e ^ 2 * N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ W ul ^ 7 * (e ^ 2 * N) := mul_le_mul' le_rfl h2
    _ < N ^ 7 * (e ^ 2 * N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e ^ 2 * N ^ 8 := by rw [pow_succ N 7]; ac_rfl

theorem aux_le_lem_10151 {t e N aux_sym_4191 a b aux_sym_692 ub : Γ} (ha : aux_sym_692 * a ^ 7 ≤ e * N)
    (hb : ub * b ^ 7 ≤ e * N) (hPa : aux_sym_4191 ≤ N ^ 3 * aux_sym_692) (hPb : aux_sym_4191 ≤ N ^ 3 * ub) :
    (t * a * b) ^ 7 * aux_sym_4191 ^ 2 ≤ t ^ 7 * (e ^ 2 * N ^ 8) := by
  calc (t * a * b) ^ 7 * aux_sym_4191 ^ 2 = t ^ 7 * (a ^ 7 * b ^ 7 * (aux_sym_4191 * aux_sym_4191)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t ^ 7 * (a ^ 7 * b ^ 7 * (N ^ 3 * aux_sym_692 * (N ^ 3 * ub))) := by gcongr
    _ = t ^ 7 * (N ^ 3 * N ^ 3 * ((aux_sym_692 * a ^ 7) * (ub * b ^ 7))) := by ac_rfl
    _ ≤ t ^ 7 * (N ^ 3 * N ^ 3 * ((e * N) * (e * N))) := by gcongr
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by
        rw [pow_two, show N ^ 8 = N ^ 3 * N ^ 3 * N * N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl

theorem eq_of_derivation_lem_387 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem le_of_valuation_derivation_lem_353 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (W : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a : Fin 4)
    (ha : W (u a) = aux_sym_4 W u) :
    ∃ A : Fin 4 → F, (∀ i j, aux_sym_165 D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i) * W (A i) ^ 7 ≤ aux_sym_2 D W u * aux_sym_4 W u := by
  refine ⟨fun i => aux_sym_165 D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [eq_of_derivation_lem_387 D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ aux_sym_2 D W u at h
    have hN : aux_sym_4 W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [aux_sym_5167.aux_sym_6426.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i) * W (aux_sym_165 D (u i / u a)) ^ 7) * aux_sym_4 W u ≤
        (aux_sym_2 D W u * aux_sym_4 W u) * aux_sym_4 W u := by
      calc _ = W (u i) * aux_sym_4 W u * W (aux_sym_165 D (u i / u a)) ^ 7 := by ac_rfl
        _ ≤ aux_sym_2 D W u * aux_sym_4 W u ^ 2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)

theorem prod_le_of_valuation_lem_2 {F : Type} [Field F] (W : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    W (∏ k, u k) ≤ aux_sym_4 W u ^ 3 * W (u i) := by
  have hle : ∀ k, W (u k) ≤ aux_sym_4 W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ aux_sym_4 W u ^ (Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

theorem eq_of_derivation_lem_420 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F} {I : Set (Fin 4)}
    (hM : derivationAlgHomProdDef u S q0 I) : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_2 D S.aux_sym_6643 u ^ 14 := by
  rw [aux_sym_5167.aux_sym_6426.aux_sym_5734, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)

theorem of_valuation_derivation_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ auxDef_5698 D w u)
    (σ : Perm (Fin 4)) (i : Fin 3) : ¬ aux_sym_7087 D w (aux_sym_7863 i (u ∘ σ)) := by
  intro hN
  apply hz
  apply of_valuation_derivation_lem_9 D w u (σ * swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e : aux_sym_7863 0 (u ∘ ⇑(σ * swap 1 i.succ)) = aux_sym_7863 i (u ∘ σ) := by
    funext j
    simp [aux_sym_7863]
  rw [e, eq_of_valuation_derivation_lem_301]
  have h := hN.1
  rwa [show aux_sym_7863 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) from rfl, eq_of_valuation_derivation_lem_301] at h

theorem prod_le_of_derivation_lem_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hz : ¬ auxDef_5698 D S.aux_sym_6643 u) (C : Choice u S q0 I) (σ : Perm (Fin 4)) (k : Fin 4)
    (hk : σ 0 = k) (hb : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u) :
    S.aux_sym_6643 ((∏ i, u i) ^ 2 * (C.E k - aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) ^ 7 ≤
      S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have hs : aux_sym_9970 D u := hS.2.1
  have aux_sym_4750 : aux_sym_9970 D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.aux_sym_8187
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668
    hS.2.2.2.1).2 (C.E k) (C.fld_2525 k)
  have hρ : ((C.σ k)⁻¹ * σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have aux_sym_6589 : (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have hE : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ))
      (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [aux_sym_6589]
    refine Or.inr ⟨of_valuation_derivation_lem_88 hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [aux_sym_7268]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold aux_sym_5167.aux_sym_6426.aux_sym_344 at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h

theorem prod_le_of_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {I : Set (Fin 4)} (hM : derivationAlgHomProdDef u S q0 I) (C : Choice u S q0 I) (k : Fin 4) :
    S.aux_sym_6643 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 ≤ aux_sym_2 D S.aux_sym_6643 u ^ 14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.fld_2525 k)
  have h' : aux_sym_344 S.aux_sym_6643 (u ∘ C.σ k) (C.E k) ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    by_cases hk : C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [eq_of_derivation_lem_420 hM] at h'
  unfold aux_sym_5167.aux_sym_6426.aux_sym_344 at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'

theorem prod_of_derivation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hM : derivationAlgHomProdDef u S q0 I) (C : Choice u S q0 I) {A : Fin 4 → F}
    (hA : ∀ i j, aux_sym_165 D (u i / u j) = A i - A j) (σ : Perm (Fin 4)) (k l m j : Fin 4)
    (h0 : σ 0 = k) (h1 : σ 1 = l) (h2 : σ 2 = m) (h3 : σ 3 = j)
    (aux_sym_6869 : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u) (aux_sym_3452 : S.aux_sym_6643 (u l) = aux_sym_4 S.aux_sym_6643 u)
    (aux_sym_8152 : S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u) :
    valuationDef_15 S.aux_sym_6643 (S.aux_sym_6643 (∏ i, u i) ^ 2)
      (S.aux_sym_6643 2 ^ 7 * (aux_sym_2 D S.aux_sym_6643 u ^ 2 * aux_sym_4 S.aux_sym_6643 u ^ 8))
      (u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j)) := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hN : aux_sym_4 S.aux_sym_6643 u ≠ 0 := aux_sym_6869 ▸ S.aux_sym_6643.ne_zero_iff.mpr (hs.ne k)
  have hR := eq_of_derivation_lem_420 hM
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact aux_sym_6869) (by rw [h1]; exact aux_sym_3452)
    (by rw [h3]; exact aux_sym_8152)
  have d1 := prod_le_of_derivation_lem_3 hS hM.1 C σ k h0 aux_sym_6869
  have d2 := prod_le_of_derivation_lem_3 hS hM.1 C (σ * swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) aux_sym_3452
  have hc : aux_sym_260 D S.δ0 q0 (u ∘ ⇑(σ * swap 0 1 : Perm (Fin 4))) =
      aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg : aux_sym_9676 D (u ∘ σ) = A k - A l + (A m - A j) := by
    simp only [aux_sym_9676, Function.comp_apply, h0, h1, h2, h3, hA]
  have e : u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j) =
      u l * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k + u k * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
        aux_sym_165 D (u m / u j) * aux_sym_9676 D (u ∘ σ) / u l) +
      u l * (C.E k - aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k) +
      u k * (C.E l - aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact of_valuation_lem_20 (of_valuation_lem_20
    (of_valuation_lem_14 S.aux_sym_6643 hN aux_sym_6869 (hle l) hY) (of_valuation_lem_14 S.aux_sym_6643 hN aux_sym_6869 (hle l) d1))
    (of_valuation_lem_14 S.aux_sym_6643 hN aux_sym_3452 (hle k) d2)

theorem prod_lt_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (W : Valuation F Γ) (u : Fin 4 → F) {x : F}
    (h : W x ^ 7 * W (∏ i, u i) ^ 2 < aux_sym_2 D W u ^ 2 * aux_sym_4 W u ^ 8) :
    W x ^ 14 * W (∏ i, u i) ^ 4 < aux_decl_721 D W u := by
  have e1 : W x ^ 14 * W (∏ i, u i) ^ 4 = (W x ^ 7 * W (∏ i, u i) ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : aux_decl_721 D W u = (aux_sym_2 D W u ^ 2 * aux_sym_4 W u ^ 8) ^ 2 := by
    rw [aux_decl_721, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem finset_sum_lt_of_derivation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hM : derivationAlgHomProdDef u S q0 I) (C : Choice u S q0 I) :
    S.aux_sym_6643 (aux_sym_9676 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u),
      u k * C.E k) ^ 14 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u := by
  have hs : aux_sym_9970 D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.aux_sym_6643 (u k))
  have ha' : S.aux_sym_6643 (u a) = aux_sym_4 S.aux_sym_6643 u := ha.symm
  obtain ⟨A, hA, h_step_51502⟩ := le_of_valuation_derivation_lem_353 D S.aux_sym_6643 u hs.ne a ha'
  have hN : aux_sym_4 S.aux_sym_6643 u ≠ 0 := ha' ▸ S.aux_sym_6643.ne_zero_iff.mpr (hs.ne a)
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have he : aux_sym_2 D S.aux_sym_6643 u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.aux_sym_8187
    have hom : aux_sym_165 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp : pp D S.aux_sym_6643 u i j ≠ 0 := by
      rw [aux_sym_5167.aux_sym_6426.pp]
      exact div_ne_zero (S.aux_sym_6643.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.aux_sym_6643 u i j ≤ aux_sym_2 D S.aux_sym_6643 u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT : aux_sym_2 D S.aux_sym_6643 u ^ 2 * aux_sym_4 S.aux_sym_6643 u ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hQ : ∀ i j, valuationDef_15 S.aux_sym_6643 (S.aux_sym_6643 (∏ i, u i) ^ 2)
      (S.aux_sym_6643 2 ^ 7 * (aux_sym_2 D S.aux_sym_6643 u ^ 2 * aux_sym_4 S.aux_sym_6643 u ^ 8)) (2 * A i * A j) := fun i j => by
    unfold valuationDef_15
    rw [map_mul, map_mul]
    exact aux_le_lem_10151 (h_step_51502 i) (h_step_51502 j) (prod_le_of_valuation_lem_2 _ _ i) (prod_le_of_valuation_lem_2 _ _ j)
  have aux_sym_2022 : aux_sym_9676 D u = A 0 - A 1 + (A 2 - A 3) := by
    simp only [aux_sym_9676, hA]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply prod_lt_of_valuation_derivation_lem_2
  rw [aux_sym_2022]
  by_cases h4 : ∀ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := prod_of_derivation_lem hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := prod_of_derivation_lem hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have aux_sym_838 := prod_of_derivation_lem hS hM C hA (swap 1 3 * swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have aux_sym_2364 := prod_of_derivation_lem hS hM C hA (swap 0 1 * swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have aux_sym_7726 := prod_of_derivation_lem hS hM C hA (swap 0 1 * swap 1 3 * swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have aux_sym_8279 := prod_of_derivation_lem hS hM C hA (swap 0 2 * swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u 0 * C.E 0 + u 1 * C.E 1 + u 2 * C.E 2 + u 3 * C.E 3) =
        (-(2 * A 0 * A 0) - 2 * A 0 * A 1 - 2 * A 0 * A 1 + 2 * A 0 * A 2 + 2 * A 0 * A 2
         + 2 * A 0 * A 3 + 2 * A 0 * A 3 - 2 * A 1 * A 1 + 2 * A 1 * A 2 + 2 * A 1 * A 2
         + 2 * A 1 * A 3 + 2 * A 1 * A 3 - 2 * A 2 * A 2 - 2 * A 2 * A 3 - 2 * A 2 * A 3
         - 2 * A 3 * A 3) - (
        (u 1 * C.E 0 + u 0 * C.E 1
          - (A 2 - A 3) * (A 0 - A 1 + A 2 - A 3)) +
        (u 2 * C.E 0 + u 0 * C.E 2
          - (A 1 - A 3) * (A 0 - A 2 + A 1 - A 3)) +
        (u 3 * C.E 0 + u 0 * C.E 3
          - (A 1 - A 2) * (A 0 - A 3 + A 1 - A 2)) +
        (u 2 * C.E 1 + u 1 * C.E 2
          - (A 0 - A 3) * (A 1 - A 2 + A 0 - A 3)) +
        (u 3 * C.E 1 + u 1 * C.E 3
          - (A 0 - A 2) * (A 1 - A 3 + A 0 - A 2)) +
        (u 3 * C.E 2 + u 2 * C.E 3
          - (A 0 - A 1) * (A 2 - A 3 + A 0 - A 1))) := by
      linear_combination (C.E 0 + C.E 1 + C.E 2 + C.E 3) * hsum
    rw [key]
    refine lt_of_valuation_lem_119 ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply of_valuation_lem_20
      | apply of_valuation_lem_35
      | apply of_valuation_lem_5))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.aux_sym_6643 (u m) < aux_sym_4 S.aux_sym_6643 u := lt_of_le_of_ne (hle m) hm
    set ρ : Perm (Fin 4) := swap 3 m with h_step_44124
    have h_step_33815 : ρ 3 = m := swap_apply_left 3 m
    have aux_sym_7269 : ∀ i, i ≠ 3 → S.aux_sym_6643 (u (ρ i)) = aux_sym_4 S.aux_sym_6643 u := fun i hi =>
      lt_of_derivation_lem_7 hS m (ρ i) (fun h => hi (ρ.injective (h ▸ h_step_33815).symm)) hm'
    have aux_sym_3389 := aux_sym_7269 0 (by decide)
    have aux_sym_8407 := aux_sym_7269 1 (by decide)
    have aux_sym_6691 := aux_sym_7269 2 (by decide)
    have aux_sym_1236 : S.aux_sym_6643 (u (ρ 3)) < aux_sym_4 S.aux_sym_6643 u := h_step_33815 ▸ hm'
    have hf : ∑ k ∈ Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u), u k * C.E k =
        u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [aux_sym_3389, aux_sym_8407, aux_sym_6691, ite_true, aux_sym_1236.ne, ite_false, add_zero]
    rw [hf]
    have hsr : u (ρ 0) + u (ρ 1) + u (ρ 2) + u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2 =
        A (ρ 0) ^ 2 + A (ρ 1) ^ 2 + A (ρ 2) ^ 2 + A (ρ 3) ^ 2 := by
      have := Equiv.sum_comp ρ (fun i => A i ^ 2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := prod_of_derivation_lem hS hM C hA (ρ * swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 3 = 2))
      aux_sym_3389 aux_sym_8407 aux_sym_6691
    have p2 := prod_of_derivation_lem hS hM C hA (ρ * (swap 1 2 * swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1))
      aux_sym_3389 aux_sym_6691 aux_sym_8407
    have aux_sym_838 := prod_of_derivation_lem hS hM C hA (ρ * (swap 0 1 * swap 1 2 * swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 0))
      aux_sym_8407 aux_sym_6691 aux_sym_3389
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2)) =
        ((-(2 * A 0 * A 1) + 2 * A 0 * A 2 - 2 * A 0 * A 3 - 2 * A 1 * A 2 + 2 * A 1 * A 3
          - 2 * A 2 * A 3) +
        (2 * A (ρ 0) * A (ρ 1) - 2 * A (ρ 1) * A (ρ 2) + 2 * A (ρ 1) * A (ρ 3)
          + 2 * A (ρ 2) * A (ρ 3)
         + 2 * A (ρ 2) * A (ρ 3) - 2 * A (ρ 3) * A (ρ 3)) - (
        (u (ρ 1) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2)) * (A (ρ 0) - A (ρ 1) + A (ρ 3) - A (ρ 2))) +
        (u (ρ 2) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1)) * (A (ρ 0) - A (ρ 2) + A (ρ 3) - A (ρ 1))) +
        (u (ρ 2) * C.E (ρ 1) + u (ρ 1) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0)) * (A (ρ 1) - A (ρ 2) + A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3) * C.E (ρ 0) + u (ρ 3) * C.E (ρ 1) + u (ρ 3) * C.E (ρ 2)) := by
      linear_combination hG + (C.E (ρ 0) + C.E (ρ 1) + C.E (ρ 2)) * hsr
    rw [key]
    refine lt_of_valuation_lem_180 (lt_of_valuation_lem_119 ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply of_valuation_lem_20
        | apply of_valuation_lem_35
        | apply of_valuation_lem_5))
    · exact lt_of_valuation_lem_97 (lt_of_valuation_lem_97
        (lt_of_valuation_lem_102 S.aux_sym_6643 hN he aux_sym_3389 aux_sym_1236 (prod_le_of_derivation_lem_7 hM C _))
        (lt_of_valuation_lem_102 S.aux_sym_6643 hN he aux_sym_8407 aux_sym_1236 (prod_le_of_derivation_lem_7 hM C _)))
        (lt_of_valuation_lem_102 S.aux_sym_6643 hN he aux_sym_6691 aux_sym_1236 (prod_le_of_derivation_lem_7 hM C _))

theorem aux_eq_lem_13390 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem aux_eq_lem_11864 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem aux_eq_lem_12737 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero =>
    simp [aux_sym_6360]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_13390 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_16377 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero =>
    simp [aux_sym_9748]
    rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_11864 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_15777 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  have h := aux_eq_lem_13390 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem aux_le_lem_5598 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem aux_lt_lem_734 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : aux_sym_9748 a = aux_sym_9748 b) (h : a < b) :
    aux_sym_6360 a < aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem aux_lt_lem_917 {a b : Γ} (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (aux_le_lem_5598 hb h') (not_le.mpr h)

theorem eq_of_derivation_lem_470 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {x y : F} (h : S.aux_sym_6643 (x - y) < S.aux_sym_6643 x)
    (d : S.Dir) : S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := aux_lt_lem_734 ((S.aux_sym_6643).ne_zero_iff.mpr hxy) ((S.aux_sym_6643).ne_zero_iff.mpr hx)
    (by rw [S.aux_sym_4058, S.aux_sym_4058]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt : S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (aux_le_lem_5598 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]

theorem aux_eq_zero_lem_773 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem aux_ne_lem_238 (k l m : Fin 4) : ∃ n : Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h : (({k, l, m} : Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩

theorem aux_eq_lem_10848 (k l m : Fin 4) (aux_sym_8910 : k ≠ l) (aux_sym_9143 : k ≠ m) (hlm : l ≠ m) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := aux_ne_lem_238 k l m
  have hf : Function.Injective (![k, l, n, m] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

theorem eq_of_valuation_derivation_lem_224 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ∃ i : Fin 3, aux_sym_6 D w (u ∘ τ) = aux_sym_6 D w (aux_sym_7863 i u) := by
  have t0 : aux_sym_7863 0 u = u := by
    funext x
    simp [aux_sym_7863]
  have t1 : ∀ j, aux_sym_7863 1 u j = u ((swap (1 : Fin 4) 2) j) := fun j => rfl
  have t2 : ∀ j, aux_sym_7863 2 u j = u ((swap (1 : Fin 4) 3) j) := fun j => rfl
  have e : ∀ v : Fin 4 → F, aux_sym_6 D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := aux_eq_zero_lem_773 (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1 : (swap (1 : Fin 4) 2) 0 = 0 ∧ (swap (1 : Fin 4) 2) 1 = 2 ∧ (swap (1 : Fin 4) 2) 2 = 1 ∧
      (swap (1 : Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2 : (swap (1 : Fin 4) 3) 0 = 0 ∧ (swap (1 : Fin 4) 3) 1 = 3 ∧ (swap (1 : Fin 4) 3) 2 = 2 ∧
      (swap (1 : Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have aux_sym_9551 : ∀ v : Fin 4 → F, ∀ a b c d : Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact eq_of_valuation_derivation_lem_147 D w v _ _
  have n1 : aux_sym_6 D w (aux_sym_7863 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show aux_sym_7863 1 u = u ∘ swap (1 : Fin 4) 2 from rfl, eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have aux_sym_6544 : aux_sym_6 D w (aux_sym_7863 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show aux_sym_7863 2 u = u ∘ swap (1 : Fin 4) 3 from rfl, eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0 : aux_sym_6 D w (aux_sym_7863 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have aux_sym_4826 : aux_sym_6 D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, eq_of_valuation_derivation_lem_78, eq_of_valuation_derivation_lem_78]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [aux_sym_4826, n0, aux_sym_9551 u _ _ _ _ h1, aux_sym_9551 u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [aux_sym_4826, n0, aux_sym_9551 u _ _ _ _ h1, aux_sym_9551 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [aux_sym_4826, n1, aux_sym_9551 u _ _ _ _ h1, aux_sym_9551 u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [aux_sym_4826, n1, aux_sym_9551 u _ _ _ _ h1, aux_sym_9551 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [aux_sym_4826, aux_sym_6544, aux_sym_9551 u _ _ _ _ h1, aux_sym_9551 u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [aux_sym_4826, aux_sym_6544, aux_sym_9551 u _ _ _ _ h1, aux_sym_9551 u _ _ _ _ h2, max_comm]⟩

theorem of_valuation_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ auxDef_5698 D w u)
    (τ : Perm (Fin 4)) : ¬ aux_sym_7087 D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := eq_of_valuation_derivation_lem_224 D w u τ
  rw [hi, eq_of_valuation_derivation_lem_301] at h
  exact hz ⟨i, h⟩

theorem of_valuation_derivation_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ auxDef_5698 D w u)
    (τ : Perm (Fin 4)) (i : Fin 3) : ¬ aux_sym_7087 D w (aux_sym_7863 i (u ∘ τ)) :=
  of_valuation_derivation_lem_79 D w u hz (τ * swap 1 i.succ)

theorem lt_of_derivation_lem_116 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {x y z t P o g e N : F}
    (hP : P = x * y * z * t) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.aux_sym_6643 (x * y * o ^ 7) ≤ S.aux_sym_6643 e * S.aux_sym_6643 N ^ 2)
    (hg : S.aux_sym_6643 g ^ 28 * S.aux_sym_6643 P ^ 4 < S.aux_sym_6643 e ^ 4 * S.aux_sym_6643 N ^ 16) (h_step_46842 : S.aux_sym_6643 z = S.aux_sym_6643 N) :
    S.aux_sym_6643 (P ^ 2 * (o * g / z) ^ 7 / t) < S.aux_sym_6643 (e ^ 2) := by
  have hpos : 0 < S.aux_sym_6643 (e ^ 2) := zero_lt_iff.mpr ((S.aux_sym_6643).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho : o = 0
  · simpa [ho] using hpos
  by_cases hg0 : g = 0
  · simpa [hg0] using hpos
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have aux_sym_4220 : S.aux_sym_6643 x ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hx
  have aux_sym_10634 : S.aux_sym_6643 y ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hy
  have wz : S.aux_sym_6643 z ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hz
  have wt : S.aux_sym_6643 t ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr ht
  have aux_sym_6602 : S.aux_sym_6643 e ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr he
  have h_step_28287 : S.aux_sym_6643 N ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hN
  have wo : S.aux_sym_6643 o ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr ho
  have aux_sym_9138 : S.aux_sym_6643 g ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hg0
  have aux_sym_8391 : S.aux_sym_6643 P ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hP0
  have h1 := aux_le_lem_5598 (by simp [aux_sym_4220, aux_sym_10634, wo]) hom
  have h2 := aux_lt_lem_734 (by simp [aux_sym_9138, aux_sym_8391]) (by simp [aux_sym_6602, h_step_28287])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.aux_sym_4058, S.aux_sym_4058]) hg
  have h3 : aux_sym_6360 (S.aux_sym_6643 P) = aux_sym_6360 (S.aux_sym_6643 x) + aux_sym_6360 (S.aux_sym_6643 y) + aux_sym_6360 (S.aux_sym_6643 z) + aux_sym_6360 (S.aux_sym_6643 t) := by
    rw [hP, map_mul, map_mul, map_mul, aux_eq_lem_13390 (by simp [aux_sym_4220, aux_sym_10634, wz]) wt,
      aux_eq_lem_13390 (by simp [aux_sym_4220, aux_sym_10634]) wz, aux_eq_lem_13390 aux_sym_4220 aux_sym_10634]
  apply aux_lt_lem_917 (by simp [aux_sym_6602])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [h_step_46842] at h3 ⊢
  simp (disch := simp [*]) only [aux_eq_lem_13390, aux_eq_lem_12737, aux_eq_lem_15777]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

theorem ne_zero_of_derivation_lem_9 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {u : Fin 4 → F} (hs : aux_sym_9970 D u) :
    ∃ e : F, e ≠ 0 ∧ aux_sym_2 D S.aux_sym_6643 u = S.aux_sym_6643 e ∧ ∃ a, aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.aux_sym_6643 (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
  have hna : aux_sym_4 S.aux_sym_6643 u = S.aux_sym_6643 (u a) := ha
  have hep : aux_sym_2 D S.aux_sym_6643 u = S.aux_sym_6643 (u c.1 * u c.2 * aux_sym_165 D (u c.1 / u c.2) ^ 7 / u a ^ 2) := by
    have e1 : aux_sym_2 D S.aux_sym_6643 u = pp D S.aux_sym_6643 u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.aux_sym_8187
  have hle : pp D S.aux_sym_6643 u i j ≤ aux_sym_2 D S.aux_sym_6643 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.aux_sym_6643).zero_iff] at h
    simp [aux_sym_165, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.aux_sym_6643).zero_iff] at h
    exact hs.ne a h

theorem le_of_valuation_derivation_lem_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) :
    w (u a * u b * aux_sym_165 D (u a / u b) ^ 7) ≤ aux_sym_2 D w u * aux_sym_4 w u ^ 2 := by
  have hle : pp D w u a b ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN : 0 < aux_sym_4 w u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle

theorem eq_of_derivation_lem_504 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_618 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    aux_sym_9676 D (u ∘ σ) = aux_sym_9676 D u + 2 * aux_sym_165 D (u (σ 0) / u 0) + 2 * aux_sym_165 D (u (σ 2) / u 2) := by
  have hsum : ∑ i, aux_sym_165 D (u (σ i)) = ∑ i, aux_sym_165 D (u i) := Equiv.sum_comp σ (fun i => aux_sym_165 D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [aux_sym_9676, Function.comp_apply]
  rw [eq_of_derivation_lem_504 D (hu _) (hu _), eq_of_derivation_lem_504 D (hu _) (hu _),
    eq_of_derivation_lem_504 D (hu _) (hu _), eq_of_derivation_lem_504 D (hu _) (hu _),
    eq_of_derivation_lem_504 D (hu _) (hu _), eq_of_derivation_lem_504 D (hu _) (hu _)]
  linear_combination (-1 : F) * hsum

theorem lt_of_derivation_lem_80 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {a b c d o e N P : F}
    (hP : P = a * b * c * d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.aux_sym_6643 (a * b * o ^ 7) ≤ S.aux_sym_6643 e * S.aux_sym_6643 N ^ 2) (h_step_7475 : S.aux_sym_6643 c ≤ S.aux_sym_6643 N)
    (h_step_27621 : S.aux_sym_6643 d ≤ S.aux_sym_6643 N) (h2 : S.aux_sym_6643 2 < 1) :
    S.aux_sym_6643 (2 * o) ^ 28 * S.aux_sym_6643 P ^ 4 < S.aux_sym_6643 (e ^ 4 * N ^ 16) := by
  have hpos : 0 < S.aux_sym_6643 (e ^ 4 * N ^ 16) :=
    zero_lt_iff.mpr ((S.aux_sym_6643).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho : 2 * o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have h_step_41701 : (2 : F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have aux_sym_4203 : S.aux_sym_6643 a ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr ha
  have aux_sym_9191 : S.aux_sym_6643 b ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hb
  have aux_sym_1733 : S.aux_sym_6643 c ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hc
  have wd : S.aux_sym_6643 d ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hd
  have aux_sym_6602 : S.aux_sym_6643 e ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr he
  have h_step_28287 : S.aux_sym_6643 N ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hN
  have wo : S.aux_sym_6643 o ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr ho'
  have aux_sym_2416 : S.aux_sym_6643 2 ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr h_step_41701
  have aux_sym_8391 : S.aux_sym_6643 P ≠ 0 := (S.aux_sym_6643).ne_zero_iff.mpr hP0
  have h1 := aux_le_lem_5598 (by simp [aux_sym_4203, aux_sym_9191, wo]) hom
  have hc1 := aux_le_lem_5598 aux_sym_1733 h_step_7475
  have aux_sym_1538 := aux_le_lem_5598 wd h_step_27621
  have h21 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have := aux_lt_lem_734 aux_sym_2416 one_ne_zero (by rw [S.aux_sym_4058, ← map_one S.aux_sym_6643, S.aux_sym_4058]) h2
    have l1 : aux_sym_6360 (1 : Γ) = 0 := by
      simp [aux_sym_6360]
      rfl
    rwa [l1] at this
  have h3 : aux_sym_6360 (S.aux_sym_6643 P) = aux_sym_6360 (S.aux_sym_6643 a) + aux_sym_6360 (S.aux_sym_6643 b) + aux_sym_6360 (S.aux_sym_6643 c) + aux_sym_6360 (S.aux_sym_6643 d) := by
    rw [hP, map_mul, map_mul, map_mul, aux_eq_lem_13390 (by simp [aux_sym_4203, aux_sym_9191, aux_sym_1733]) wd,
      aux_eq_lem_13390 (by simp [aux_sym_4203, aux_sym_9191]) aux_sym_1733, aux_eq_lem_13390 aux_sym_4203 aux_sym_9191]
  apply aux_lt_lem_917 (by simp [aux_sym_6602, h_step_28287])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [aux_eq_lem_13390, aux_eq_lem_12737] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem lt_of_valuation_lem_112 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c s : Γ}
    (hx : w x ^ 28 * c < s) (hy : w y ^ 28 * c < s) : w (x + y) ^ 28 * c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy

theorem le_of_valuation_derivation_lem_315 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hz : ¬ auxDef_5698 D w u) :
    aux_sym_2 D w u ^ 14 ≤ aux_sym_5734 D w δ u := by
  unfold aux_sym_5734
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14

theorem prod_lt_of_derivation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hg : S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u ∨ aux_sym_9676 D u = 0)
    (σ : Perm (Fin 4)) : S.aux_sym_6643 (aux_sym_9676 D (u ∘ σ)) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := ne_zero_of_derivation_lem_9 S hs
  have h_step_143 : aux_decl_721 D S.aux_sym_6643 u = S.aux_sym_6643 (e ^ 4 * u a ^ 16) := by
    rw [aux_decl_721, hep, hna, map_mul, map_pow, map_pow]
  have hpos : 0 < S.aux_sym_6643 (e ^ 4 * u a ^ 16) :=
    zero_lt_iff.mpr ((S.aux_sym_6643).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have le : ∀ k, S.aux_sym_6643 (u k) ≤ S.aux_sym_6643 (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ k)
  have two : ∀ b c : Fin 4,
      S.aux_sym_6643 (2 * aux_sym_165 D (u b / u c)) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u := by
    intro b c
    rw [h_step_143]
    by_cases hbc : b = c
    · subst hbc
      rw [div_self (hu b)]
      have : aux_sym_165 D (1 : F) = 0 := by simp [aux_sym_165]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, aux_sym_2239, -⟩ := aux_ne_lem_238 b c b
    obtain ⟨τ, h0, h1, -⟩ := aux_eq_lem_10848 b c m hbc (Ne.symm hmb) (Ne.symm aux_sym_2239)
    have hP : ∏ i, u i = u b * u c * u (τ 2) * u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := le_of_valuation_derivation_lem_109 D S.aux_sym_6643 u hu b c
    rw [hep, hna] at hom
    exact lt_of_derivation_lem_80 S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [eq_of_derivation_lem_618 D u hu σ]
  refine lt_of_valuation_lem_112 S.aux_sym_6643 (lt_of_valuation_lem_112 S.aux_sym_6643 ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, h_step_143]
    exact hpos

theorem eq_zero_of_derivation_prod_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I)
    (aux_sym_4595 : ∀ σ : Perm (Fin 4),
      S.aux_sym_6643 (aux_sym_9676 D (u ∘ σ)) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u)
    {k l : Fin 4} (hk : k ∈ I) (h_step_47642 : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u) (h_step_8977 : S.aux_sym_6643 (u l) = aux_sym_4 S.aux_sym_6643 u)
    (aux_sym_8910 : k ≠ l) : l ∈ I ∧ ∀ d, aux_sym_9748 (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := ne_zero_of_derivation_lem_9 S hs
  have le : ∀ j, S.aux_sym_6643 (u j) ≤ aux_sym_4 S.aux_sym_6643 u := fun j =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ j)
  obtain ⟨m, aux_sym_1068, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.aux_sym_6643 (u m) = aux_sym_4 S.aux_sym_6643 u := by
    obtain ⟨a, hak, aux_sym_8854, -⟩ := aux_ne_lem_238 k l k
    obtain ⟨b, h_step_2843, hbl, hba⟩ := aux_ne_lem_238 k l a
    by_cases ha : S.aux_sym_6643 (u a) = aux_sym_4 S.aux_sym_6643 u
    · exact ⟨a, hak, aux_sym_8854, ha⟩
    · exact ⟨b, h_step_2843, hbl, lt_of_derivation_lem_7 hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := aux_eq_lem_10848 k l m aux_sym_8910 (Ne.symm aux_sym_1068) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ * swap 0 1 with hσ'
  have aux_sym_10632 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have h_step_51736 : σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with h_step_45036
  have h_step_20619 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set aux_sym_9203 := aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k with h_step_34492
  set aux_sym_6424 := aux_sym_260 D S.δ0 q0 (u ∘ ⇑σ') / u l with h_step_53365
  have h_step_47864 : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) aux_sym_9203 := Or.inr ⟨of_valuation_derivation_lem_70 D S.aux_sym_6643 u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, aux_sym_7268, h_step_47642], by rw [h_step_34492, Function.comp_apply, h0]⟩⟩
  have aux_sym_5324 : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ ⇑σ') aux_sym_6424 :=
    Or.inr ⟨of_valuation_derivation_lem_70 D S.aux_sym_6643 u hz _,
      Or.inl ⟨by rw [Function.comp_apply, h_step_51736, aux_sym_7268, h_step_8977],
        by rw [h_step_53365, Function.comp_apply, h_step_51736]⟩⟩
  set c := S.aux_sym_6643 (P ^ 2 / u k) with hc
  have hΦ : ∀ x : F, S.aux_sym_6643 (P ^ 2 * x ^ 7 / u k) = S.aux_sym_6643 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have h_step_25209 : (S.aux_sym_6643 aux_sym_9203 ^ 7 * c) ^ 7 = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    have := (hB σ aux_sym_9203 h_step_47864).1 (by rw [h0]; exact hk)
    rw [aux_sym_344, h_step_20619, Function.comp_apply, h0, hΦ] at this
    exact this
  have h_step_10213 := le_of_valuation_derivation_lem_315 D S.aux_sym_6643 S.δ0 u hz
  have h_step_47087 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.aux_sym_6643).zero_iff] at h_step_10213
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_step_10213)
  have h_step_7383 := hK σ (by rw [h0, h_step_47642]) (by rw [h1, h_step_8977]) (by rw [h3, hmN])
  rw [h0, h1, h3] at h_step_7383
  set Y := aux_sym_165 D (u (σ 2) / u m) * aux_sym_9676 D (u ∘ σ) / u l with hY
  set X := aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k + u k * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 - Y
    with hX
  have h_step_42629 : (S.aux_sym_6643 X ^ 7 * c) ^ 7 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt h_step_7383 ?_
    have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_47087)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_step_5484 : (S.aux_sym_6643 Y ^ 7 * c) ^ 7 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 2) * u m * u l * u k := by
      rw [← h_step_20619 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := le_of_valuation_derivation_lem_109 D S.aux_sym_6643 u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := aux_sym_4595 σ
    rw [aux_decl_721, hep, hna] at hg
    have hb := lt_of_derivation_lem_116 S (o := aux_sym_165 D (u (σ 2) / u m)) (g := aux_sym_9676 D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h_step_8977, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_step_10213
  have aux_sym_5944 : aux_sym_9203 + u k / u l * aux_sym_6424 = X + Y := by
    rw [hX, h_step_34492, h_step_53365, aux_sym_10632]
    field_simp
    ring
  have hmono : ∀ x y : F, S.aux_sym_6643 x ≤ S.aux_sym_6643 y → (S.aux_sym_6643 x ^ 7 * c) ^ 7 ≤ (S.aux_sym_6643 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have h_step_2853 : (S.aux_sym_6643 (aux_sym_9203 + u k / u l * aux_sym_6424) ^ 7 * c) ^ 7 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [aux_sym_5944]
    rcases le_max_iff.mp ((S.aux_sym_6643).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_step_42629
    · exact lt_of_le_of_lt (hmono _ _ h) h_step_5484
  have hlt : S.aux_sym_6643 (aux_sym_9203 + u k / u l * aux_sym_6424) < S.aux_sym_6643 aux_sym_9203 := by
    by_contra aux_sym_1561
    rw [not_lt] at aux_sym_1561
    exact absurd (lt_of_le_of_lt (hmono _ _ aux_sym_1561) h_step_2853) (by rw [h_step_25209]; exact lt_irrefl _)
  have h_step_2293 : aux_sym_9203 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at h_step_25209
    exact h_step_47087 h_step_25209.symm
  have hr1 : S.aux_sym_6643 (u k / u l) = 1 := by
    rw [map_div₀, h_step_47642, h_step_8977, div_self]
    rw [← h_step_47642]
    exact (S.aux_sym_6643).ne_zero_iff.mpr (hu k)
  have h_step_44515 : S.aux_sym_6643 (u k / u l * aux_sym_6424) = S.aux_sym_6643 aux_sym_9203 := by
    have e1 : u k / u l * aux_sym_6424 = (aux_sym_9203 + u k / u l * aux_sym_6424) - aux_sym_9203 := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have h_step_55867 : S.aux_sym_6643 aux_sym_6424 = S.aux_sym_6643 aux_sym_9203 := by
    rw [← h_step_44515, map_mul, hr1, one_mul]
  have h_step_25211 : l ∈ I := by
    by_contra hl
    have := (hB _ aux_sym_6424 aux_sym_5324).2 (by rw [h_step_51736]; exact hl)
    rw [aux_sym_344, h_step_20619, Function.comp_apply, h_step_51736] at this
    have e2 : S.aux_sym_6643 (P ^ 2 * aux_sym_6424 ^ 7 / u l) = S.aux_sym_6643 aux_sym_6424 ^ 7 * c := by
      rw [← hΦ, map_div₀, map_div₀, h_step_8977, h_step_47642]
    rw [e2, h_step_55867, h_step_25209] at this
    exact lt_irrefl _ this
  refine ⟨h_step_25211, fun d => ?_⟩
  have h_step_46121 := ((hR σ aux_sym_9203 h_step_47864 (by rw [h0]; exact hk)).1 d)
  have aux_sym_4911 := ((hR _ aux_sym_6424 aux_sym_5324 (by rw [h_step_51736]; exact h_step_25211)).1 d)
  rw [h0] at h_step_46121
  rw [h_step_51736] at aux_sym_4911
  have aux_sym_6778 : S.w d aux_sym_9203 = S.w d (-(u k / u l * aux_sym_6424)) := by
    refine eq_of_derivation_lem_470 S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have h_step_40768 : aux_sym_6424 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_55867
    exact h_step_2293 ((S.aux_sym_6643).zero_iff.mp h_step_55867.symm)
  have hr0 : u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have aux_sym_7858 : S.w d (P ^ 2 * aux_sym_9203 ^ 7 / u k) =
      S.w d (u k / u l) ^ 6 * S.w d (P ^ 2 * aux_sym_6424 ^ 7 / u l) := by
    have aux_sym_755 : S.w d (P ^ 2 * aux_sym_9203 ^ 7 / u k) = S.w d (P ^ 2 * (-(u k / u l * aux_sym_6424)) ^ 7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) aux_sym_9203, aux_sym_6778, ← map_pow, ← map_mul, ← map_div₀]
    have aux_sym_6595 : P ^ 2 * (-(u k / u l * aux_sym_6424)) ^ 7 / u k =
        -((u k / u l) ^ 6 * (P ^ 2 * aux_sym_6424 ^ 7 / u l)) := by
      field_simp
    rw [aux_sym_755, aux_sym_6595, Valuation.map_neg, map_mul, map_pow]
  have hQ : S.w d (P ^ 2 * aux_sym_6424 ^ 7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ h_step_40768))
      (hu l))
  have hrd : S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [aux_sym_7858, aux_eq_lem_11864 (pow_ne_zero _ hrd) hQ, aux_eq_lem_16377 hrd, aux_sym_4911] at h_step_46121
  push_cast at h_step_46121
  linarith

theorem of_derivation_prod_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I)
    (C : Choice u S q0 I)
    (aux_sym_4595 : ∀ σ : Perm (Fin 4),
      S.aux_sym_6643 (aux_sym_9676 D (u ∘ σ)) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u)
    {m : Fin 4} (hm : m ∈ I) (hmN : S.aux_sym_6643 (u m) < aux_sym_4 S.aux_sym_6643 u) : False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := ne_zero_of_derivation_lem_9 S hs
  set σ := C.σ m with hσ
  have h0 : σ 0 = m := C.fix m
  have hE : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) (C.E m) := C.fld_2525 m
  have h_step_13830 := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with h_step_45036
  have h_step_20619 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_step_10213 := le_of_valuation_derivation_lem_315 D S.aux_sym_6643 S.δ0 u hz
  have h_step_47087 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.aux_sym_6643).zero_iff] at h_step_10213
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_step_10213)
  rcases hE with ⟨h_step_42453, -⟩ | ⟨-, ⟨h_step_34892, -⟩ | ⟨-, h2, h3, h_step_12015⟩⟩
  · exact of_valuation_derivation_lem_79 D S.aux_sym_6643 u hz σ h_step_42453
  · rw [Function.comp_apply, h0, aux_sym_7268] at h_step_34892
    exact absurd h_step_34892 (ne_of_lt hmN)
  simp only [Function.comp_apply, aux_sym_7268, h0] at h2 h3 h_step_12015
  have h_step_471 : σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1 : S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u := lt_of_derivation_lem_7 hS m (σ 1) (Ne.symm h_step_471) hmN
  set σ' : Perm (Fin 4) := σ * swap 0 2 with hσ'
  have aux_sym_10632 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have h_step_51736 : σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := aux_sym_260 D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with h_step_42058
  have is' : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨of_valuation_derivation_lem_70 D S.aux_sym_6643 u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, h_step_51736, aux_sym_7268, h2], by rw [h_step_42058, Function.comp_apply, h_step_51736]⟩⟩
  have h_step_27217 : aux_sym_344 S.aux_sym_6643 (u ∘ ⇑σ') E' ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [aux_sym_344, h_step_20619, Function.comp_apply, h_step_51736] at h_step_27217
  rw [aux_sym_344, h_step_20619, Function.comp_apply, h0] at h_step_13830
  set c := S.aux_sym_6643 (P ^ 2 / u m) with hc
  have hΦ : ∀ x : F, S.aux_sym_6643 (P ^ 2 * x ^ 7 / u m) = S.aux_sym_6643 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono : ∀ x y : F, S.aux_sym_6643 x ≤ S.aux_sym_6643 y → (S.aux_sym_6643 x ^ 7 * c) ^ 7 ≤ (S.aux_sym_6643 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2 : u (σ 2) ≠ 0 := hu _
  have hum : u m ≠ 0 := hu m
  set T1 := u m / u (σ 2) * E' with aux_sym_9572
  set aux_sym_1183 := aux_sym_165 D (u (σ 1) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 2) with aux_sym_10464
  have h_step_25955 : C.E m = T1 + aux_sym_1183 := by
    have h_step_2968 : (u ∘ ⇑σ) ∘ ⇑(swap (0 : Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [h_step_12015, aux_sym_9572, aux_sym_10464, h_step_42058, h_step_2968]
    field_simp
  have hr : S.aux_sym_6643 (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.aux_sym_6643).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have h_step_36829 : (S.aux_sym_6643 T1 ^ 7 * c) ^ 7 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [← hΦ]
    have e1 : P ^ 2 * T1 ^ 7 / u m = (u m / u (σ 2)) ^ 6 * (P ^ 2 * E' ^ 7 / u (σ 2)) := by
      rw [aux_sym_9572]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl h_step_27217) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_47087) (pow_lt_one₀ zero_le hr (by norm_num))
  have h_step_45977 : (S.aux_sym_6643 aux_sym_1183 ^ 7 * c) ^ 7 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 1) * u (σ 3) * u (σ 2) * u m := by
      rw [← h_step_20619 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := le_of_valuation_derivation_lem_109 D S.aux_sym_6643 u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := aux_sym_4595 σ
    rw [aux_decl_721, hep, hna] at hg
    have hb := lt_of_derivation_lem_116 S (o := aux_sym_165 D (u (σ 1) / u (σ 3))) (g := aux_sym_9676 D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_step_10213
  have h_step_8288 : (S.aux_sym_6643 (C.E m) ^ 7 * c) ^ 7 < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    rw [h_step_25955]
    rcases le_max_iff.mp ((S.aux_sym_6643).map_add T1 aux_sym_1183) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_step_36829
    · exact lt_of_le_of_lt (hmono _ _ h) h_step_45977
  rw [hΦ] at h_step_13830
  rw [h_step_13830] at h_step_8288
  exact lt_irrefl _ h_step_8288

theorem of_derivation_prod_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hI : I.Nonempty) (hM : derivationAlgHomProdDef u S q0 I) (C : Choice u S q0 I)
    (hg : S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u ∨ aux_sym_9676 D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have aux_sym_4595 := prod_lt_of_derivation_lem hS hg
  have le : ∀ j, S.aux_sym_6643 (u j) ≤ aux_sym_4 S.aux_sym_6643 u := fun j =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ j)
  by_cases hA : ∃ k ∈ I, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u
  · obtain ⟨aux_sym_5270, aux_sym_6142, h_step_56061⟩ := hA
    have allI : ∀ l, S.aux_sym_6643 (u l) = aux_sym_4 S.aux_sym_6643 u → l ∈ I := fun l hl => by
      by_cases h : aux_sym_5270 = l
      · exact h ▸ aux_sym_6142
      · exact (eq_zero_of_derivation_prod_lem hS hM aux_sym_4595 aux_sym_6142 h_step_56061 hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos : 0 < S.aux_sym_6643 (u i) := zero_lt_iff.mpr ((S.aux_sym_6643).ne_zero_iff.mpr (hu i))
    by_cases hji : j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj : S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u
    · have hr := (eq_zero_of_derivation_prod_lem hS hM aux_sym_4595 (allI j hj) hj hi hji).2
      have h1 : S.aux_sym_6643 (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have aux_sym_8036 : u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl : ∀ d, aux_sym_6360 (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [aux_sym_6360]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        aux_le_lem_3676 ((S.w d).ne_zero_iff.mpr aux_sym_8036) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact of_derivation_prod_lem_2 hS hM C aux_sym_4595 hm (lt_of_le_of_ne (le m) (hA m hm))

theorem aux_le_lem_3767 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem aux_le_lem_5818 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) (hl : aux_sym_6360 b ≤ aux_sym_6360 a) : aux_sym_9748 b ≤ aux_sym_9748 a := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h

theorem aux_eq_lem_12041 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem eq_of_sum_lem_20 {ι : Type} (f g : ι → ℤ) (m : ℤ) (hf : {d | f d ≠ 0}.Finite)
    (hg : {d | g d ≠ 0}.Finite) (sf : ∑ᶠ d, f d = 0) (sg : ∑ᶠ d, g d = 0)
    (h : ∀ d, f d ≤ m * g d) (d : ι) : f d = m * g d := by
  set s : Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have : f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have : g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz : ∑ e ∈ s, (f e - m * g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this

theorem le_of_derivation_lem_65 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {i : Fin 4}
    (hi : S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) (d : S.Dir) : aux_sym_9748 (aux_sym_4 (S.w d) u) ≤ aux_sym_9748 (S.w d (u i)) := by
  refine aux_le_lem_5818 ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : aux_sym_4 (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact aux_le_lem_3767 (S.aux_sym_6643.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ k))

theorem lt_of_derivation_lem_50 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    {x : F} (_hx : x ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ d, (m : ℤ) * aux_sym_9748 (aux_sym_4 (S.w d) u) < aux_sym_9748 (S.w d x) := by
  have hu : ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos : 0 < S.aux_sym_6643 (u i) := zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr (hu i))
  have hji : S.aux_sym_6643 (u j) ≤ aux_sym_4 S.aux_sym_6643 u :=
    Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ j)
  have hle : S.aux_sym_6643 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj : S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := lt_of_derivation_alg_hom_lem_16 S hle hc
  by_contra aux_sym_8036
  simp only [not_exists, not_lt] at aux_sym_8036
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ k, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u → aux_sym_9748 (S.w d x) = m * aux_sym_9748 (S.w d (u k)) := fun k hk =>
    eq_of_sum_lem_20 (fun e => aux_sym_9748 (S.w e x)) (fun e => aux_sym_9748 (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (aux_sym_8036 e).trans (mul_le_mul_of_nonneg_left (le_of_derivation_lem_65 S u hu hk e) hm'.le)) d
  have hij : aux_sym_9748 (S.w d (u i)) = aux_sym_9748 (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := aux_eq_lem_12041 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega

theorem aux_lt_lem_1039 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aux_lt_lem_1319 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b)
    (h : aux_sym_9748 b < aux_sym_9748 a) : a < b :=
  lt_of_not_ge fun hba => (aux_le_lem_4320 hb ha hl.symm hba).not_gt h

theorem aux_lt_lem_637 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : aux_sym_9748 a = aux_sym_9748 b)
    (h : a < b) : aux_sym_6360 a < aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem lt_of_derivation_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine aux_lt_lem_1039 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact aux_lt_lem_637 (S.aux_sym_6643.ne_zero_iff.mpr hx) (S.aux_sym_6643.ne_zero_iff.mpr hy)
    (by rw [S.aux_sym_4058, S.aux_sym_4058]) h

theorem aux_eq_lem_2349 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero =>
    have h := aux_eq_lem_12041 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_12041 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_5935 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)

theorem aux_eq_lem_13975 {x y e : Γ} (hx : x ≤ e) (hy : y ≤ e) (h : x * y = e ^ 2) :
    x = e := by
  by_contra aux_sym_8036
  have hlt : x < e := lt_of_le_of_ne hx aux_sym_8036
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he : e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx aux_sym_8036
    exact aux_sym_8036 (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1

theorem prod_le_of_valuation_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {i j : Fin 4} (hij : i ≠ j) : w (∏ k, u k) ≤ w (u i) * w (u j) * aux_sym_4 w u ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)

theorem aux_ne_lem_111 : ∀ k l : Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide

theorem aux_eq_lem_1486 {k l a b : Fin 4} (h1 : k ≠ l) (h2 : k ≠ a) (h3 : k ≠ b)
    (h4 : l ≠ a) (h5 : l ≠ b) (aux_sym_10106 : a ≠ b) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj : Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

theorem of_valuation_derivation_lem_53 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ auxDef_5698 D w u)
    (ρ : Perm (Fin 4)) : ¬ aux_sym_7087 D w (u ∘ ρ) := by
  intro h
  refine hz (of_valuation_derivation_lem_9 D w u ρ ⟨0, ?_⟩)
  have e : aux_sym_7863 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [aux_sym_7863]
  rw [e]
  exact h.1

theorem ne_zero_of_valuation_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) {u : Fin 4 → F} (hs : aux_sym_9970 D u) :
    aux_sym_2 D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.aux_sym_8187
  have hN : aux_sym_4 w u ≠ 0 := by
    intro h
    have hle : w (u i) ≤ aux_sym_4 w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho : aux_sym_165 D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp : pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle : pp D w u i j ≤ aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)

theorem eq_of_derivation_finset_lem_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hM : derivationAlgHomProdDef u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u)
    (hsq : S.aux_sym_6643 (aux_sym_9676 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u),
      u k * C.E k) ^ 14 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u)
    (d : S.Dir) (hd : 4 * aux_sym_9748 (aux_sym_4 (S.w d) u) < aux_sym_9748 (S.w d ((∏ i, u i) * aux_sym_9676 D u ^ 7))) :
    ∀ k ∈ I, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u → aux_sym_9748 (S.w d (u k)) = aux_sym_9748 (aux_sym_4 (S.w d) u) := by
  intro k hk h_step_47642
  by_contra aux_sym_8036
  have hs : aux_sym_9970 D u := hS.2.1
  have hu : ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, aux_sym_5952⟩ := hM
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by rw [← h_step_47642]; exact S.aux_sym_6643.ne_zero_iff.mpr (hu k)
  have h_step_16365 : 0 < aux_sym_4 S.aux_sym_6643 u := zero_lt_iff.mpr aux_sym_6804
  have he0 : aux_sym_2 D S.aux_sym_6643 u ≠ 0 := ne_zero_of_valuation_derivation_lem_20 S.aux_sym_6643 hs
  have hP0 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_step_39173 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    simpa using this
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_2 D S.aux_sym_6643 u ^ 14 := by
    rw [aux_sym_5734, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left aux_sym_5952)
  have h_step_29846 : aux_sym_9676 D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, aux_decl_721]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ aux_sym_6804))
  have h_step_28395 : aux_sym_2 D S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u ^ 4 ≤ S.aux_sym_6643 ((∏ i, u i) * aux_sym_9676 D u ^ 7) := by
    have h := not_lt.mp hg
    rw [aux_decl_721] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.aux_sym_6643 (∏ i, u i) ^ 4)]
    exact h
  have h_step_16401 : S.aux_sym_6643 ((∏ i, u i) * aux_sym_9676 D u ^ 7) ≤ aux_sym_2 D S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u ^ 4 := by
    by_contra hgt
    rw [not_le] at hgt
    have h_step_12338 : ∀ k' ∈ Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u),
        S.aux_sym_6643 (u k' * C.E k') < S.aux_sym_6643 (aux_sym_9676 D u ^ 2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have h_step_13830 : aux_sym_344 S.aux_sym_6643 (u ∘ C.σ k') (C.E k') ≤ aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
        by_cases h : C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.fld_2525 k')).1 h).le
        · exact ((hB _ _ (C.fld_2525 k')).2 h).le
      simp only [aux_sym_344, Function.comp_apply, C.fix, Equiv.prod_comp] at h_step_13830
      rw [h_step_10213] at h_step_13830
      have aux_sym_5944 : S.aux_sym_6643 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') ≤ aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact h_step_13830
      have e1 : (u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2 =
          u k' ^ 8 * ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2 : ((∏ i, u i) * aux_sym_9676 D u ^ 7) ^ 2 = (aux_sym_9676 D u ^ 2) ^ 7 * (∏ i, u i) ^ 2 := by ring
      have h1 : S.aux_sym_6643 ((u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2) <
          S.aux_sym_6643 ((aux_sym_9676 D u ^ 2) ^ 7 * (∏ i, u i) ^ 2) := by
        rw [e1, ← e2, map_mul, map_pow S.aux_sym_6643 (u k') 8, map_pow S.aux_sym_6643 _ 2, hk'.2]
        calc aux_sym_4 S.aux_sym_6643 u ^ 8 * S.aux_sym_6643 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k')
            ≤ aux_sym_4 S.aux_sym_6643 u ^ 8 * aux_sym_2 D S.aux_sym_6643 u ^ 2 := mul_le_mul_right aux_sym_5944 _
          _ = (aux_sym_2 D S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u ^ 4) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.aux_sym_6643 (u k' * C.E k') 7, map_pow S.aux_sym_6643 (aux_sym_9676 D u ^ 2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.aux_sym_6643.map_sum_lt (S.aux_sym_6643.ne_zero_iff.mpr (pow_ne_zero 2 h_step_29846)) h_step_12338
    have aux_sym_1264 := S.aux_sym_6643.map_add_eq_of_lt_left hsum
    rw [aux_sym_1264, map_pow S.aux_sym_6643 (aux_sym_9676 D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom : ∀ i j, S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ≤ S.aux_sym_6643 (aux_sym_9676 D u) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hu i)]
      simp [aux_sym_165]
    by_contra hlt
    rw [not_le] at hlt
    have hpp : pp D S.aux_sym_6643 u i j ≤ aux_sym_2 D S.aux_sym_6643 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 aux_sym_6804))] at hpp
    have h_step_39703 := prod_le_of_valuation_lem_4 S.aux_sym_6643 u hij
    have hc : S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) * aux_sym_4 S.aux_sym_6643 u ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.aux_sym_6643.ne_zero_iff.mpr (hu i)) (S.aux_sym_6643.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 aux_sym_6804)
    have key : S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) * aux_sym_4 S.aux_sym_6643 u ^ 2 * S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ^ 7 <
        S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) * aux_sym_4 S.aux_sym_6643 u ^ 2 * S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ^ 7 := by
      calc _ = S.aux_sym_6643 (u i * u j * aux_sym_165 D (u i / u j) ^ 7) * aux_sym_4 S.aux_sym_6643 u ^ 2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ aux_sym_2 D S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u ^ 2 * aux_sym_4 S.aux_sym_6643 u ^ 2 := mul_le_mul_left hpp _
        _ = aux_sym_2 D S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u ^ 4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.aux_sym_6643 ((∏ i, u i) * aux_sym_9676 D u ^ 7) := h_step_28395
        _ = S.aux_sym_6643 (∏ i, u i) * S.aux_sym_6643 (aux_sym_9676 D u) ^ 7 := by rw [map_mul, map_pow]
        _ ≤ S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) * aux_sym_4 S.aux_sym_6643 u ^ 2 * S.aux_sym_6643 (aux_sym_9676 D u) ^ 7 :=
              mul_le_mul_left h_step_39703 _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, h_step_42921, h_step_17229⟩ := eq_of_derivation_lem_419 S u hu d
  have hlt : aux_sym_9748 (S.w d (u l)) < aux_sym_9748 (S.w d (u k)) := by
    rw [← h_step_42921]
    exact lt_of_le_of_ne (le_of_derivation_lem_65 S u hu h_step_47642 d) (Ne.symm aux_sym_8036)
  have aux_sym_8910 : k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, aux_sym_8713, hla, hlb, hab, h_step_20824⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.aux_sym_6643 (u b) = aux_sym_4 S.aux_sym_6643 u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := aux_ne_lem_111 k l aux_sym_8910
    by_cases h : S.aux_sym_6643 (u a') = aux_sym_4 S.aux_sym_6643 u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, lt_of_derivation_lem_7 hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := aux_eq_lem_1486 aux_sym_8910 hka aux_sym_8713 hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = σ * swap (0 : Fin 4) 1 := ⟨_, rfl⟩
  have h_step_39727 : τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => of_valuation_derivation_lem_53 hz (σ * swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, aux_sym_7268]
      exact h_step_47642
    · rw [Function.comp_apply, h0]
  have hB' : auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ ⇑τ)
      (aux_sym_260 D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => of_valuation_derivation_lem_53 hz (τ * swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h_step_39727, aux_sym_7268]
      exact h_step_17229.symm
    · rw [Function.comp_apply, h_step_39727]
  have h_step_4786 := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [aux_sym_344, Function.comp_apply, h0, Equiv.prod_comp] at h_step_4786
  rw [h_step_10213] at h_step_4786
  have aux_sym_1266 : S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) =
      aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
    refine aux_eq_lem_5935 ?_
    rw [h_step_4786, ← pow_mul]
  have h_step_49101 : aux_sym_9748 (S.w d ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have h_step_46373 : aux_sym_344 S.aux_sym_6643 (u ∘ ⇑τ) (aux_sym_260 D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    by_cases h : τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [aux_sym_344, Function.comp_apply, h_step_39727, Equiv.prod_comp] at h_step_46373
  rw [h_step_10213] at h_step_46373
  have hZ2 : S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) ≤
      aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact h_step_46373
  have h_step_5287 : S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) =
      aux_sym_2 D S.aux_sym_6643 u ^ 2 → l ∈ I := by
    intro heq
    by_contra h_step_25211
    have := (hB _ _ hB').2 (by rw [h_step_39727]; exact h_step_25211)
    simp only [aux_sym_344, Function.comp_apply, h_step_39727, Equiv.prod_comp] at this
    rw [heq, h_step_10213, ← pow_mul] at this
    exact lt_irrefl _ this
  have h_step_50533 : l ∈ I →
      aux_sym_9748 (S.w d ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l)) = 0 := by
    intro h_step_25211
    have := (hR _ _ hB' (by rw [h_step_39727]; exact h_step_25211)).1 d
    simpa only [h_step_39727] using this
  have h_step_7383 := hK σ (by rw [h0]; exact h_step_47642) (by rw [h1]; exact h_step_17229.symm) (by rw [h3]; exact h_step_20824)
  have eB : aux_sym_260 D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0 : Fin 4) 1)) =
      aux_sym_260 D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, h_step_10213, eB] at h_step_7383
  have h_step_27189 := hu k
  have hul := hu l
  have hua := hu a
  have aux_sym_1520 := hu b
  set P := ∏ i, u i with h_step_45036
  set f1 := aux_sym_260 D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := aux_sym_260 D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := aux_sym_9676 D u with h_step_12806
  set h_step_7962 := aux_sym_9676 D (u ∘ σ) with h_step_33039
  set O := aux_sym_165 D (u a / u b) with h_step_47297
  have h_step_53387 : S.aux_sym_6643 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_7962 / u l) ^ 7 / u k) ≤
      S.aux_sym_6643 2 ^ 7 * aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact h_step_7383
  have h_step_1819 : S.aux_sym_6643 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_7962 / u l) ^ 7 / u k) <
      S.aux_sym_6643 (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rw [aux_sym_1266]
    exact h_step_53387.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le h_step_39173 (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at h_step_1819
  rw [map_mul, map_mul] at h_step_1819
  have hX := lt_of_mul_lt_mul_left' h_step_1819
  rw [map_pow S.aux_sym_6643 _ 7, map_pow S.aux_sym_6643 _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have h_step_33655 : S.aux_sym_6643 (u l * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_7962 / u l)) <
      S.aux_sym_6643 (u l * (f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr hul))
  have h_step_53363 := lt_of_derivation_lem_40 S d h_step_33655
  have eT : u l * (f1 / u k) = u l * (f1 / u k + u k * f2 / u l ^ 2 - O * h_step_7962 / u l) +
      -(u k * (f2 / u l)) + O * h_step_7962 := by
    field_simp
    ring
  have h_step_9408 : aux_sym_165 D (u k) + aux_sym_165 D (u l) + aux_sym_165 D (u a) + aux_sym_165 D (u b) =
      aux_sym_165 D (u 0) + aux_sym_165 D (u 1) + aux_sym_165 D (u 2) + aux_sym_165 D (u 3) := by
    have := Equiv.sum_comp σ (fun i => aux_sym_165 D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs : h_step_7962 - γ = 2 * (aux_sym_165 D (u k / u 0) + aux_sym_165 D (u a / u 2)) := by
    rw [h_step_33039, h_step_12806]
    simp only [aux_sym_9676, Function.comp_apply, h0, h1, h2, h3]
    rw [eq_of_derivation_lem_515 D h_step_27189 hul, eq_of_derivation_lem_515 D hua aux_sym_1520,
      eq_of_derivation_lem_515 D (hu 0) (hu 1), eq_of_derivation_lem_515 D (hu 2) (hu 3),
      eq_of_derivation_lem_515 D h_step_27189 (hu 0), eq_of_derivation_lem_515 D hua (hu 2)]
    linear_combination (-1 : F) * h_step_9408
  have h_step_38020 : S.w d h_step_7962 = S.w d γ := by
    have h_step_51736 : S.aux_sym_6643 (h_step_7962 - γ) < S.aux_sym_6643 γ := by
      rw [hγs, map_mul]
      calc S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_165 D (u k / u 0) + aux_sym_165 D (u a / u 2)) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 γ :=
            mul_le_mul_right (S.aux_sym_6643.map_add_le (hom k 0) (hom a 2)) _
        _ < S.aux_sym_6643 γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr h_step_29846)) h_step_39173
    exact (S.w d).map_eq_of_sub_lt (lt_of_derivation_lem_40 S d h_step_51736)
  have h_step_12107 : P = u k * u l * u a * u b := by
    rw [h_step_45036, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have h_step_56050 : (u l * (f1 / u k)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      P ^ 2 * (f1 / u k) ^ 7 / u k := by
    field_simp
  have h_step_5476 : (u k * (f2 / u l)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    field_simp
  have h_step_49801 : (O * γ) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) := by
    rw [h_step_12107]
    field_simp
  have hZne : P ^ 2 * (f1 / u k) ^ 7 / u k ≠ 0 := by
    intro h_step_51736
    rw [h_step_51736, map_zero] at aux_sym_1266
    exact pow_ne_zero 2 he0 aux_sym_1266.symm
  have aux_sym_4641 : S.aux_sym_6643 (P * γ ^ 7 / u l ^ 4) ≤ aux_sym_2 D S.aux_sym_6643 u := by
    rw [map_div₀, map_pow, ← h_step_17229, div_le_iff₀ (pow_pos h_step_16365 4)]
    exact h_step_16401
  have h_step_16226 : S.aux_sym_6643 (u a * u b * O ^ 7 / u l ^ 2) = pp D S.aux_sym_6643 u a b := by
    rw [pp, h_step_17229, map_div₀, map_pow S.aux_sym_6643 (u l) 2]
  have h_step_51336 : S.w d (u a * u b * O ^ 7 / u l ^ 2) = pp D (S.w d) u a b := by
    rw [pp, h_step_42921, map_div₀, map_pow (S.w d) (u l) 2]
  have h_step_21028 : pp D S.aux_sym_6643 u a b ≤ aux_sym_2 D S.aux_sym_6643 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2) (Finset.mem_univ (a, b))
  have h_step_17208 : S.aux_sym_6643 (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) ≤ aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
    rw [map_mul, h_step_16226, sq]
    exact mul_le_mul' h_step_21028 aux_sym_4641
  have hQ : S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) <
      S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rcases lt_or_eq_of_le h_step_17208 with hlt' | heq
    · rw [← aux_sym_1266] at hlt'
      exact lt_of_derivation_lem_40 S d hlt'
    · have h_step_42869 : u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) ≠ 0 := by
        intro h_step_51736
        rw [h_step_51736, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨h_step_49934, h_step_49373⟩ := mul_ne_zero_iff.mp h_step_42869
      have h_step_29815 : pp D S.aux_sym_6643 u a b = aux_sym_2 D S.aux_sym_6643 u := by
        rw [map_mul, h_step_16226] at heq
        exact aux_eq_lem_13975 h_step_21028 aux_sym_4641 heq
      have hpd := hP a b h_step_29815 d
      have h_step_38128 : P * γ ^ 7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 h_step_29846)
      have h_step_43444 : aux_sym_9748 (S.w d (P * γ ^ 7 / u l ^ 4)) =
          aux_sym_9748 (S.w d (P * γ ^ 7)) - 4 * aux_sym_9748 (S.w d (u l)) := by
        rw [map_div₀, aux_eq_lem_16623 ((S.w d).ne_zero_iff.mpr h_step_38128)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          aux_eq_lem_2349 ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have h_step_1797 : 0 < aux_sym_9748 (S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4))) := by
        rw [map_mul, aux_eq_lem_12041 ((S.w d).ne_zero_iff.mpr h_step_49934)
          ((S.w d).ne_zero_iff.mpr h_step_49373), h_step_51336, h_step_43444]
        rw [h_step_42921] at hd
        omega
      refine aux_lt_lem_1319 ((S.w d).ne_zero_iff.mpr h_step_42869)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [h_step_49101]; exact h_step_1797)
      rw [S.size, S.size, heq, aux_sym_1266]
  have aux_sym_9278 : S.w d (O * h_step_7962) < S.w d (u l * (f1 / u k)) := by
    have h7 : S.w d (O * h_step_7962) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) <
        S.w d (u l * (f1 / u k)) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) := by
      have aux_sym_7858 : S.w d (O * h_step_7962) = S.w d (O * γ) := by rw [map_mul, map_mul, h_step_38020]
      rw [aux_sym_7858, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h_step_49801, h_step_56050]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have aux_sym_10464 : S.w d (u l * (f1 / u k)) ≤ S.w d (u k * (f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt h_step_53363
      (by rw [Valuation.map_neg]; exact hc)) aux_sym_9278
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have h_step_2235 : S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) ≤
      S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) := by
    rw [← h_step_56050, ← h_step_5476, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le aux_sym_10464 7) _
  have h_step_30850 : S.aux_sym_6643 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) =
      S.aux_sym_6643 (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    rw [map_mul, map_pow S.aux_sym_6643 (u k / u l) 6, map_div₀ S.aux_sym_6643 (u k) (u l), h_step_47642, ← h_step_17229,
      div_self aux_sym_6804, one_pow, one_mul]
  have h_step_26557 : S.aux_sym_6643 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) ≤ aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
    rw [h_step_30850]
    exact hZ2
  rcases lt_or_eq_of_le h_step_26557 with hlt' | heq
  · rw [← aux_sym_1266] at hlt'
    exact absurd h_step_2235 (not_le.mpr (lt_of_derivation_lem_40 S d hlt'))
  · have h_step_21107 : S.aux_sym_6643 (P ^ 2 * (f2 / u l) ^ 7 / u l) = aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
      rw [← h_step_30850]
      exact heq
    have h_step_25211 := h_step_5287 h_step_21107
    have h_step_7793 : P ^ 2 * (f2 / u l) ^ 7 / u l ≠ 0 := by
      intro h_step_51736
      rw [h_step_51736, map_zero] at h_step_21107
      exact pow_ne_zero 2 he0 h_step_21107.symm
    have h_step_37625 : u k / u l ≠ 0 := div_ne_zero h_step_27189 hul
    have h_step_19053 : (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 h_step_37625) h_step_7793
    have h_step_35774 : 0 < aux_sym_9748 (S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l))) := by
      rw [map_mul, aux_eq_lem_12041 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 h_step_37625))
        ((S.w d).ne_zero_iff.mpr h_step_7793), h_step_50533 h_step_25211, map_pow,
        aux_eq_lem_2349 ((S.w d).ne_zero_iff.mpr h_step_37625), map_div₀,
        aux_eq_lem_16623 ((S.w d).ne_zero_iff.mpr h_step_27189) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd h_step_2235 (not_le.mpr (aux_lt_lem_1319 ((S.w d).ne_zero_iff.mpr h_step_19053)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, aux_sym_1266])
      (by rw [h_step_49101]; exact h_step_35774)))

theorem aux_sym_7036 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b < aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff

theorem aux_eq_lem_6614 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b)
    (ho : aux_sym_9748 a = aux_sym_9748 b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (aux_sym_7036 ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (aux_sym_7036 hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega

theorem aux_eq_lem_11731 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem aux_eq_zero_lem_1547 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩

theorem aux_eq_lem_11393 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  have h := aux_eq_lem_11731 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem aux_eq_lem_2754 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1547.1]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_11731 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_16347 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1547.2]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_12041 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

def auxDef_10211 (m : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_ne_zero_lem_547 (m : ℤ) :
    auxDef_10211 m ≠ 0 ∧ aux_sym_6360 (auxDef_10211 m) = 0 ∧ aux_sym_9748 (auxDef_10211 m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [auxDef_10211, aux_sym_6360, aux_sym_9748]

theorem aux_lt_lem_617 {m m' : ℤ} (h : m < m') : auxDef_10211 m' < auxDef_10211 m := by
  obtain ⟨a0, a1, a2⟩ := aux_ne_zero_lem_547 m
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_ne_zero_lem_547 m'
  exact (aux_sym_7036 aux_sym_3389 a0).mpr (Or.inr ⟨by rw [a1, aux_sym_8407], by rw [a2, aux_sym_6691]; exact h⟩)

theorem aux_eq_lem_13568 : auxDef_10211 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := aux_ne_zero_lem_547 0
  exact aux_eq_lem_6614 a0 one_ne_zero (by rw [a1, aux_eq_zero_lem_1547.1])
    (by rw [a2, aux_eq_zero_lem_1547.2])

theorem aux_eq_lem_490 (m : ℤ) (n : ℕ) :
    auxDef_10211 m ^ n = auxDef_10211 (n * m) := by
  obtain ⟨a0, a1, a2⟩ := aux_ne_zero_lem_547 m
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_ne_zero_lem_547 (n * m)
  exact aux_eq_lem_6614 (pow_ne_zero _ a0) aux_sym_3389
    (by rw [aux_eq_lem_2754 a0, a1, aux_sym_8407, mul_zero])
    (by rw [aux_eq_lem_16347 a0, a2, aux_sym_6691])

theorem aux_le_lem_1685 {a : Γ} (ha : a ≠ 0) (hl : aux_sym_6360 a = 0) {m : ℤ} (ho : m ≤ aux_sym_9748 a) :
    a ≤ auxDef_10211 m := by
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_ne_zero_lem_547 m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((aux_sym_7036 ha aux_sym_3389).mpr (Or.inr ⟨by rw [hl, aux_sym_8407], by rw [aux_sym_6691]; exact h⟩))
  · exact le_of_eq (aux_eq_lem_6614 ha aux_sym_3389 (by rw [hl, aux_sym_8407]) (by rw [aux_sym_6691, h]))

def AuxNs592 (a : Γ) : Prop := a = 0 ∨ aux_sym_6360 a < 0

theorem AuxNs592.aux_lt_lem_774 {a : Γ} (h : AuxNs592 a) (m : ℤ) :
    a < auxDef_10211 m := by
  obtain ⟨aux_sym_3389, aux_sym_8407, -⟩ := aux_ne_zero_lem_547 m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr aux_sym_3389
  · by_cases ha : a = 0
    · rw [ha]
      exact zero_lt_iff.mpr aux_sym_3389
    · exact (aux_sym_7036 ha aux_sym_3389).mpr (Or.inl (by rw [aux_sym_8407]; exact h))

theorem AuxNs592.aux_lem_21279 {a b : Γ} (h : AuxNs592 b) (hab : a ≤ b) :
    AuxNs592 a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (aux_le_lem_3767 ha hab) h

theorem AuxNs592.aux_lem_9107 {a b : Γ} (ha : AuxNs592 a)
    (hb : AuxNs592 b) :
    AuxNs592 (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem AuxNs592.aux_lt_lem_1044 {a : Γ} (h : AuxNs592 a) : a < 1 := by
  have := h.aux_lt_lem_774 0
  rwa [aux_eq_lem_13568] at this

theorem AuxNs592.aux_lem_1480 {a b : Γ} (ha : AuxNs592 a) (hb : b ≤ 1) :
    AuxNs592 (a * b) :=
  ha.aux_lem_21279 (mul_le_of_le_one_right' hb)

theorem AuxNs592.aux_lem_16012 {a : Γ} (ha : AuxNs592 a) {n : ℕ}
    (hn : n ≠ 0) :
    AuxNs592 (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.aux_lem_1480 (pow_le_one' ha.aux_lt_lem_1044.le k)).aux_lem_21279
    (le_of_eq (mul_comm _ _))

theorem of_derivation_lem_63 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) {x y : F} (hy : y ≠ 0)
    (h : S.aux_sym_6643 x < S.aux_sym_6643 y) : AuxNs592 (S.w d (x / y)) := by
  by_cases hx : x = 0
  · left
    simp [hx]
  right
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1 : S.aux_sym_6643 (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr hy))]
    exact h
  rcases (aux_sym_7036 (S.aux_sym_6643.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [aux_eq_zero_lem_1547.1] at h
  · rw [S.aux_sym_4058, aux_eq_zero_lem_1547.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem alg_hom_of_derivation_lem_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) (c : K)
    (h : S.w d (algebraMap K F c) < 1) : AuxNs592 (S.w d (algebraMap K F c)) := by
  by_cases hc : S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (aux_sym_7036 hc one_ne_zero).mp h with h | h
  · rwa [aux_eq_zero_lem_1547.1] at h
  · rw [S.const, aux_eq_zero_lem_1547.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem aux_lt_lem_248 {a b c : Γ} (_hc : c ≠ 0) (h : a ^ 7 * c < b ^ 7 * c) : a < b := by
  have h1 : a ^ 7 < b ^ 7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1

theorem aux_le_lem_4971 {a b c : Γ} (hc : c ≠ 0) (h : a ^ 7 * c ≤ b ^ 7 * c) : a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))

theorem ne_zero_of_derivation_lem_27 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I) :
    aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_2 D S.aux_sym_6643 u ^ 14 ∧ aux_sym_2 D S.aux_sym_6643 u ≠ 0 := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  have e : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_2 D S.aux_sym_6643 u ^ 14 := by
    rw [aux_sym_5734, dif_neg hM.1]
    show max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_1578 D S.aux_sym_6643 S.δ0 u) ^ 14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]

theorem prod_lt_of_derivation_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I)
    (C : Choice u S q0 I) (k : Fin 4) :
    (k ∈ I → S.aux_sym_6643 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) = aux_sym_2 D S.aux_sym_6643 u ^ 2) ∧
      (k ∉ I → S.aux_sym_6643 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) < aux_sym_2 D S.aux_sym_6643 u ^ 2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.fld_2525 k)
  have hp : ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e : aux_sym_344 S.aux_sym_6643 (u ∘ C.σ k) (C.E k) = S.aux_sym_6643 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 := by
    rw [aux_sym_344, hp]
    simp [C.fix k]
  have e2 : aux_sym_2 D S.aux_sym_6643 u ^ 14 = (aux_sym_2 D S.aux_sym_6643 u ^ 2) ^ 7 := by rw [← pow_mul]
  rw [e, (ne_zero_of_derivation_lem_27 hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)

theorem finset_sum_lt_of_derivation_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I)
    (C : Choice u S q0 I)
    (hg : ¬ S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u)
    (hsq : S.aux_sym_6643 (aux_sym_9676 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u),
      u k * C.E k) ^ 14 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u) :
    ∃ aux_sym_5270 ∈ I, S.aux_sym_6643 (u aux_sym_5270) = aux_sym_4 S.aux_sym_6643 u ∧
      S.aux_sym_6643 (aux_sym_9676 D u ^ 2) = S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270) ∧
      S.aux_sym_6643 (aux_sym_9676 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u),
        u k * C.E k) < S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270) ∧
      (∀ k, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u → k ∉ I → S.aux_sym_6643 (u k * C.E k) < S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270)) ∧
      (∀ k ∈ I, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u k * C.E k) = S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270)) ∧
      S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270) ^ 7 * S.aux_sym_6643 (∏ i, u i) ^ 2 = aux_sym_4 S.aux_sym_6643 u ^ 8 * aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
  have hs : aux_sym_9970 D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := aux_sym_4 S.aux_sym_6643 u with hN
  set e := aux_sym_2 D S.aux_sym_6643 u with he
  set L := Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = N) with hL
  set err := aux_sym_9676 D u ^ 2 + ∑ k ∈ L, u k * C.E k with h_step_1806
  have hP0 : S.aux_sym_6643 P ≠ 0 := S.aux_sym_6643.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2 : S.aux_sym_6643 P ^ 2 ≠ 0 := pow_ne_zero _ hP0
  have aux_sym_6804 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ 0)))
  have h_step_21305 : ∀ k, S.aux_sym_6643 (u k) = N → S.aux_sym_6643 (u k * C.E k) ^ 7 * S.aux_sym_6643 P ^ 2 =
      N ^ 8 * S.aux_sym_6643 (P ^ 2 * C.E k ^ 7 / u k) := by
    intro k hk
    have e1 : (u k * C.E k) ^ 7 * P ^ 2 = u k ^ 8 * (P ^ 2 * C.E k ^ 7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := prod_lt_of_derivation_lem_2 hS hM C
  have aux_sym_9897 : aux_decl_721 D S.aux_sym_6643 u = (N ^ 8 * e ^ 2) ^ 2 := by
    show e ^ 4 * N ^ 16 = (N ^ 8 * e ^ 2) ^ 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have h_step_26848 : S.aux_sym_6643 err ^ 7 * S.aux_sym_6643 P ^ 2 < N ^ 8 * e ^ 2 := by
    have h := hsq
    rw [aux_sym_9897] at h
    have aux_sym_7858 : S.aux_sym_6643 err ^ 14 * S.aux_sym_6643 P ^ 4 = (S.aux_sym_6643 err ^ 7 * S.aux_sym_6643 P ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [aux_sym_7858] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have aux_sym_2022 : N ^ 8 * e ^ 2 ≤ S.aux_sym_6643 (aux_sym_9676 D u ^ 2) ^ 7 * S.aux_sym_6643 P ^ 2 := by
    by_contra h
    apply hg
    rw [aux_sym_9897]
    have aux_sym_7858 : S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 P ^ 4 = (S.aux_sym_6643 (aux_sym_9676 D u ^ 2) ^ 7 * S.aux_sym_6643 P ^ 2) ^ 2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [aux_sym_7858]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have h_step_13768 : ∀ k ∈ I, S.aux_sym_6643 (u k) = N → S.aux_sym_6643 (u k * C.E k) ^ 7 * S.aux_sym_6643 P ^ 2 = N ^ 8 * e ^ 2 :=
    fun k hk hk' => by rw [h_step_21305 k hk', (hX k).1 hk]
  have h_step_8419 : ∀ k, S.aux_sym_6643 (u k) = N → k ∉ I →
      S.aux_sym_6643 (u k * C.E k) ^ 7 * S.aux_sym_6643 P ^ 2 < N ^ 8 * e ^ 2 := fun k hk' hk => by
    rw [h_step_21305 k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804))
  have aux_sym_755 : aux_sym_9676 D u ^ 2 = err - ∑ k ∈ L, u k * C.E k := by rw [h_step_1806]; ring
  have hex : ∃ aux_sym_5270 ∈ I, S.aux_sym_6643 (u aux_sym_5270) = N := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ∈ L, S.aux_sym_6643 (u k * C.E k) < S.aux_sym_6643 (aux_sym_9676 D u ^ 2) := by
      intro k hk
      have hk' : S.aux_sym_6643 (u k) = N := (Finset.mem_filter.mp hk).2
      exact aux_lt_lem_248 hP2 (lt_of_lt_of_le (h_step_8419 k hk' fun h => hno k h hk') aux_sym_2022)
    have h_step_7756 : S.aux_sym_6643 err < S.aux_sym_6643 (aux_sym_9676 D u ^ 2) :=
      aux_lt_lem_248 hP2 (lt_of_lt_of_le h_step_26848 aux_sym_2022)
    have hsum : S.aux_sym_6643 (∑ k ∈ L, u k * C.E k) < S.aux_sym_6643 (aux_sym_9676 D u ^ 2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le h_step_7756)) hlt
    have h5 := S.aux_sym_6643.map_sub err (∑ k ∈ L, u k * C.E k)
    rw [← aux_sym_755] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt h_step_7756 hsum)) (lt_irrefl _)
  obtain ⟨aux_sym_5270, h_step_40702, aux_sym_6142⟩ := hex
  have hA := h_step_13768 aux_sym_5270 h_step_40702 aux_sym_6142
  have hAI : ∀ k ∈ I, S.aux_sym_6643 (u k) = N → S.aux_sym_6643 (u k * C.E k) = S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270) :=
    fun k hk hk' => le_antisymm (aux_le_lem_4971 hP2 (by rw [h_step_13768 k hk hk', hA]))
      (aux_le_lem_4971 hP2 (by rw [h_step_13768 k hk hk', hA]))
  have hAn : ∀ k, S.aux_sym_6643 (u k) = N → k ∉ I → S.aux_sym_6643 (u k * C.E k) < S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270) :=
    fun k hk' hk => aux_lt_lem_248 hP2 (by rw [hA]; exact h_step_8419 k hk' hk)
  have h_step_11670 : S.aux_sym_6643 err < S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270) :=
    aux_lt_lem_248 hP2 (by rw [hA]; exact h_step_26848)
  refine ⟨aux_sym_5270, h_step_40702, aux_sym_6142, le_antisymm ?_ (aux_le_lem_4971 hP2 (by rw [hA]; exact aux_sym_2022)),
    h_step_11670, hAn, hAI, hA⟩
  rw [aux_sym_755]
  refine S.aux_sym_6643.map_sub_le h_step_11670.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.aux_sym_6643 (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases h_step_38230 : k ∈ I
  · exact (hAI k h_step_38230 hk').le
  · exact (hAn k hk' h_step_38230).le

theorem of_valuation_derivation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ auxDef_5698 D w u) (ρ : Perm (Fin 4)) :
    ¬ aux_sym_7087 D w (u ∘ ρ) := by
  intro h
  apply hz
  apply of_valuation_derivation_lem_9 D w u ρ
  refine ⟨0, ?_⟩
  have e : aux_sym_7863 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [aux_sym_7863]
  rw [e]
  exact h.1

theorem iff_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hz : ¬ auxDef_5698 D w u) (ρ : Perm (Fin 4))
    (h0 : w (u (ρ 0)) = aux_sym_4 w u) (E : F) :
    auxDef_4460 D w δ q (u ∘ ρ) E ↔ E = aux_sym_260 D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN : ∀ i : Fin 3, ¬ aux_sym_7087 D w (aux_sym_7863 i (u ∘ ρ)) := fun i =>
    of_valuation_derivation_lem_27 D w u hz (ρ * swap 1 i.succ)
  have h_step_51736 : w ((u ∘ ρ) 0) = aux_sym_4 w (u ∘ ρ) := by rw [aux_sym_7268]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (of_valuation_derivation_lem_27 D w u hz ρ)
    · exact hE
    · exact absurd h_step_51736 (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨h_step_51736, hE⟩⟩

theorem of_derivation_lem_149 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.aux_sym_8187
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩

theorem prod_le_of_derivation_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ : ρ' 0 = ρ 0) (h0 : S.aux_sym_6643 (u (ρ 0)) = aux_sym_4 S.aux_sym_6643 u) :
    S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      aux_sym_260 D S.δ0 q0 (u ∘ ρ') / u (ρ 0)) ^ 7 / u (ρ 0)) ^ 7 ≤
      S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
  have hs : aux_sym_9970 D u := hS.2.1
  have aux_sym_4750 := of_derivation_lem_149 hs ρ
  have h_step_10567 := hS.1.2.2.2.1 K F D (u ∘ ρ) aux_sym_4750 S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  have hE := (iff_of_valuation_derivation_lem_6 D S.aux_sym_6643 S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have h_step_51736 : S.aux_sym_6643 (u (ρ' 0)) = aux_sym_4 S.aux_sym_6643 u := by rw [hρ]; exact h0
  have h_step_42058 := (iff_of_valuation_derivation_lem_6 D S.aux_sym_6643 S.δ0 q0 u hM.1 ρ' h_step_51736 _).mpr rfl
  have e : (u ∘ ρ) ∘ ⇑(ρ⁻¹ * ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ : (ρ⁻¹ * ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (h_step_10567.2 _ hE).2 (ρ⁻¹ * ρ') _ hτ (by rw [e]; exact h_step_42058)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [aux_sym_344, hp] at h2
  exact h2

theorem eq_of_derivation_lem_90 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) {k l : Fin 4} (aux_sym_8910 : k ≠ l) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u := by
  have key : ∀ k l : Fin 4, k ≠ l →
      (swap 0 k * swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k * swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l aux_sym_8910
  set σ := swap 0 k * swap 1 (swap 0 k l)
  by_cases h3 : S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
    have aux_sym_3389 : (σ * swap (2 : Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have aux_sym_8407 : (σ * swap (2 : Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ * swap 2 3, aux_sym_3389, aux_sym_8407, ?_⟩
    have hlt : S.aux_sym_6643 (u (σ 3)) < aux_sym_4 S.aux_sym_6643 u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ _)) h3
    have := lt_of_derivation_lem_7 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this

theorem eq_of_derivation_lem_175 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    aux_sym_9676 D (u ∘ σ) = aux_sym_9676 D u + 2 * (aux_sym_165 D (u (σ 0) / u 0) + aux_sym_165 D (u (σ 2) / u 2)) := by
  have hsum : ∑ m, aux_sym_165 D (u (σ m)) = ∑ m, aux_sym_165 D (u m) := Equiv.sum_comp σ (fun m => aux_sym_165 D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [aux_sym_9676, Function.comp_apply]
  rw [eq_of_derivation_lem_515 D (hu (σ 0)) (hu (σ 1)), eq_of_derivation_lem_515 D (hu (σ 2)) (hu (σ 3)),
    eq_of_derivation_lem_515 D (hu 0) (hu 1), eq_of_derivation_lem_515 D (hu 2) (hu 3),
    eq_of_derivation_lem_515 D (hu (σ 0)) (hu 0), eq_of_derivation_lem_515 D (hu (σ 2)) (hu 2)]
  linear_combination (-1 : F) * hsum

theorem le_of_derivation_lem_8 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u) (h1 : S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u) {a b : Fin 4}
    (hab : a ≠ b) : S.aux_sym_6643 (u (σ 2)) * S.aux_sym_6643 (u (σ 3)) ≤ S.aux_sym_6643 (u a) * S.aux_sym_6643 (u b) := by
  have hle : ∀ m, S.aux_sym_6643 (u m) ≤ aux_sym_4 S.aux_sym_6643 u := fun m =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ m)
  have key : ∀ a b : Fin 4, a ≠ b → S.aux_sym_6643 (u b) < aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 (u (σ 2)) * S.aux_sym_6643 (u (σ 3)) ≤ S.aux_sym_6643 (u a) * S.aux_sym_6643 (u b) := by
    intro a b hab hb
    have ha : S.aux_sym_6643 (u a) = aux_sym_4 S.aux_sym_6643 u := lt_of_derivation_lem_7 hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3 : S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u :=
        lt_of_derivation_lem_7 hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2 : S.aux_sym_6643 (u (σ 2)) = aux_sym_4 S.aux_sym_6643 u :=
        lt_of_derivation_lem_7 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb : S.aux_sym_6643 (u b) = aux_sym_4 S.aux_sym_6643 u
  · by_cases ha : S.aux_sym_6643 (u a) = aux_sym_4 S.aux_sym_6643 u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.aux_sym_6643 (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)

theorem eq_of_valuation_lem_218 {F : Type} [Field F] (w : Valuation F Γ) {P x y z : F} (hy : y ≠ 0)
    {N : Γ} (h_step_18367 : w y = N) (h_step_46842 : w z = N) :
    w (z * x) ^ 7 * w P ^ 2 = N ^ 8 * w (P ^ 2 * x ^ 7 / y) := by
  have e : (z * x) ^ 7 * P ^ 2 = z ^ 7 * y * (P ^ 2 * x ^ 7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, h_step_18367, h_step_46842, ← pow_succ]

theorem aux_le_lem_4893 {a t e : Γ} (h : a ^ 7 ≤ t ^ 49 * e ^ 14) : a ≤ t ^ 7 * e ^ 2 := by
  have h2 : t ^ 49 * e ^ 14 = (t ^ 7 * e ^ 2) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem le_of_valuation_lem_413 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c B : Γ}
    (hx : w x ^ 7 * c ≤ B) (hy : w y ^ 7 * c ≤ B) : w (x + y) ^ 7 * c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem prod_le_of_derivation_lem_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u) (h1 : S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u) (a b : Fin 4) :
    S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_165 D (u a / u b)) ^ 7 * S.aux_sym_6643 (∏ m, u m) ^ 2 ≤
      aux_sym_4 S.aux_sym_6643 u ^ 8 * aux_sym_2 D S.aux_sym_6643 u ^ 2 := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hu := hs.ne
  by_cases hab : a = b
  · subst hab
    rw [div_self (hu a)]
    simp [aux_sym_165]
  set N := aux_sym_4 S.aux_sym_6643 u
  set e := aux_sym_2 D S.aux_sym_6643 u
  have aux_sym_6804 : N ≠ 0 := by
    rw [← h0]
    exact S.aux_sym_6643.ne_zero_iff.mpr (hu _)
  have hpp : ∀ i j, S.aux_sym_6643 (u i) * S.aux_sym_6643 (u j) * S.aux_sym_6643 (aux_sym_165 D (u i / u j)) ^ 7 ≤ e * N ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.aux_sym_6643 u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804))] at h
    exact h
  have hP : S.aux_sym_6643 (∏ m, u m) = N * N * (S.aux_sym_6643 (u (σ 2)) * S.aux_sym_6643 (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := le_of_derivation_lem_8 hS σ h0 h1 hab
  set a1 := S.aux_sym_6643 (u (σ 2)) * S.aux_sym_6643 (u (σ 3))
  set a2 := S.aux_sym_6643 (u a) * S.aux_sym_6643 (u b)
  have hA1 : a1 * S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3))) ^ 7 ≤ e * N ^ 2 := hpp (σ 2) (σ 3)
  have hA2 : a2 * S.aux_sym_6643 (aux_sym_165 D (u a / u b)) ^ 7 ≤ e * N ^ 2 := hpp a b
  have e1 : S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_165 D (u a / u b)) ^ 7 * S.aux_sym_6643 (∏ m, u m) ^ 2 =
      (a1 * S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.aux_sym_6643 (aux_sym_165 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1 * S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.aux_sym_6643 (aux_sym_165 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) ≤ (a1 * S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3))) ^ 7) *
        (a2 * S.aux_sym_6643 (aux_sym_165 D (u a / u b)) ^ 7) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e * N ^ 2) * (e * N ^ 2) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N ^ 8 * e ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem prod_le_of_derivation_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I)
    (C : Choice u S q0 I) {k l : Fin 4} (aux_sym_8910 : k ≠ l) (hk : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u)
    (hl : S.aux_sym_6643 (u l) = aux_sym_4 S.aux_sym_6643 u) :
    ∃ i j : Fin 4, (∏ m, u m) = u k * u l * u i * u j ∧
      (pp D S.aux_sym_6643 u i j = aux_sym_2 D S.aux_sym_6643 u → ∀ d, 0 ≤ aux_sym_9748 (pp D (S.w d) u i j)) ∧
      S.aux_sym_6643 (u l * C.E k + u k * C.E l - aux_sym_165 D (u i / u j) * aux_sym_9676 D u) ^ 7 *
        S.aux_sym_6643 (∏ m, u m) ^ 2 ≤ S.aux_sym_6643 2 ^ 7 * (aux_sym_4 S.aux_sym_6643 u ^ 8 * aux_sym_2 D S.aux_sym_6643 u ^ 2) := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := eq_of_derivation_lem_90 hS aux_sym_8910
  have hR := (ne_zero_of_derivation_lem_27 hS hM).1
  have h_step_51736 : S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u := by rw [h0]; exact hk
  have h_step_48525 : S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := aux_sym_4 S.aux_sym_6643 u
  set e := aux_sym_2 D S.aux_sym_6643 u
  set P := ∏ m, u m
  have h_step_19626 : C.E k = aux_sym_260 D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (iff_of_valuation_derivation_lem_6 D S.aux_sym_6643 S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.fld_2525 k)
    rwa [C.fix k] at this
  have h_step_4305 : C.E l = aux_sym_260 D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (iff_of_valuation_derivation_lem_6 D S.aux_sym_6643 S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.fld_2525 l)
    rwa [C.fix l] at this
  have aux_sym_1197 := prod_le_of_derivation_lem_2 hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← h_step_19626, hR] at aux_sym_1197
  have al := prod_le_of_derivation_lem_2 hS hM (C.σ l) (σ * swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have aux_sym_2954 : aux_sym_260 D S.δ0 q0 (u ∘ ⇑(σ * swap (0 : Fin 4) 1)) = aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← h_step_4305, hR, aux_sym_2954] at al
  have hK : S.aux_sym_6643 (P ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k +
          u k * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u l) ^ 7 / u k) ^ 7 ≤
        S.aux_sym_6643 2 ^ 49 * e ^ 14 := by
    have := hM.2.2.2.2.1 σ h_step_51736 h_step_48525 h3
    rwa [h0, h1, hR] at this
  have fin : ∀ {x y z : F}, y ≠ 0 → S.aux_sym_6643 y = N → S.aux_sym_6643 z = N →
      S.aux_sym_6643 (P ^ 2 * x ^ 7 / y) ^ 7 ≤ S.aux_sym_6643 2 ^ 49 * e ^ 14 →
      S.aux_sym_6643 (z * x) ^ 7 * S.aux_sym_6643 P ^ 2 ≤ S.aux_sym_6643 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro x y z hy h_step_18367 h_step_46842 h
    rw [eq_of_valuation_lem_218 S.aux_sym_6643 hy h_step_18367 h_step_46842, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (aux_le_lem_4893 h) zero_le
  have aux_sym_8407 := fin (hu k) hk hl hK
  have aux_sym_6691 := fin (hu k) hk hl aux_sym_1197
  have aux_sym_5404 := fin (hu l) hl hk al
  have two : ∀ a b : Fin 4, S.aux_sym_6643 (2 * (aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_165 D (u a / u b))) ^ 7 *
      S.aux_sym_6643 P ^ 2 ≤ S.aux_sym_6643 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (prod_le_of_derivation_lem_4 hS σ h_step_51736 h_step_48525 a b) zero_le
  have aux_sym_9087 := le_of_valuation_lem_413 S.aux_sym_6643 (two (σ 0) 0) (two (σ 2) 2)
  have ident : u l * C.E k + u k * C.E l - aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D u =
      u l * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k +
          u k * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u l) +
        u l * (C.E k - aux_sym_260 D S.δ0 q0 (u ∘ σ) / u k) +
        u k * (C.E l - aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2 * (aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_165 D (u (σ 0) / u 0)) +
          2 * (aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_165 D (u (σ 2) / u 2))) := by
    rw [eq_of_derivation_lem_175 D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact le_of_valuation_lem_413 S.aux_sym_6643
    (le_of_valuation_lem_413 S.aux_sym_6643 (le_of_valuation_lem_413 S.aux_sym_6643 aux_sym_8407 aux_sym_6691) aux_sym_5404) aux_sym_9087

theorem le_of_valuation_lem_176 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x + y) ^ 7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem le_of_valuation_lem_340 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x - y) ^ 7 ≤ B := by
  rw [sub_eq_add_neg]
  exact le_of_valuation_lem_176 w hx (by rwa [Valuation.map_neg])

theorem sum_le_of_valuation_finset_lem_2 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι) (f : ι → F)
    {B : Γ} (h : ∀ i ∈ s, w (f i) ^ 7 ≤ B) : w (∑ i ∈ s, f i) ^ 7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_of_valuation_lem_176 w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_mem_of_valuation_finset_lem_2 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, AuxNs592 (w (f i))) :
    AuxNs592 (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AuxNs592]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).aux_lem_9107
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).aux_lem_21279 (w.map_add _ _)

theorem of_valuation_lem_36 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : AuxNs592 (w x)) (hy : AuxNs592 (w y)) :
    AuxNs592 (w (x + y)) := (hx.aux_lem_9107 hy).aux_lem_21279 (w.map_add _ _)

theorem of_valuation_lem_34 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : AuxNs592 (w x)) (hy : AuxNs592 (w y)) :
    AuxNs592 (w (x - y)) := (hx.aux_lem_9107 hy).aux_lem_21279 (w.map_sub _ _)

theorem le_of_valuation_lem_256 {F : Type} [Field F] (w : Valuation F Γ) (m : ℕ) : w (m : F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])

theorem alg_hom_le_of_derivation_lem_14 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) (h2 : AuxNs592 (S.w d 2))
    {a y h_step_52365 : F} {c : K} {n : ℤ} (hn : 0 < n) (ha : S.w d a = 1)
    (hc : S.w d (algebraMap K F c) = 1) (hδ : AuxNs592 (S.w d h_step_52365))
    (hy : y ^ 7 = a * (algebraMap K F c + h_step_52365))
    (hay : S.w d (a + y) ^ 7 ≤ auxDef_10211 n) :
    ∃ (κ : K) (η g r : F), a * y = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
      S.w d η ^ 14 ≤ auxDef_10211 n ∧ AuxNs592 (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have aux_sym_9176 : C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have h_step_25890 : auxDef_10211 n < 1 := by
    rw [← aux_eq_lem_13568]
    exact aux_lt_lem_617 hn
  have hv1 : v (C + h_step_52365) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.aux_lt_lem_1044), hc]
  have hy1 : v y = 1 := by
    have h7 : v y ^ 7 = 1 ^ 7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have aux_sym_8197 : y ^ 6 + C = (C * (a + y) + a * h_step_52365) / y := by
    field_simp
    linear_combination hy
  have aux_sym_10106 : v (y ^ 6 + C) ^ 7 ≤ auxDef_10211 n := by
    rw [aux_sym_8197, map_div₀, hy1, div_one]
    refine le_of_valuation_lem_176 v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.aux_lem_16012 (by norm_num)).aux_lt_lem_774 n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have h_step_21851 : v η < 1 := hc'
  have h_step_39000 : v cc = 1 := by
    have : v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact h_step_21851
    rw [v.map_eq_of_sub_lt this, hy1]
  have h_step_51961 : v cc ≤ 1 := le_of_eq h_step_39000
  have h_step_45079 : v η ≤ 1 := le_of_lt h_step_21851
  have hyc : y = cc + η := by rw [hη]; ring
  have hQ : ∀ (m : ℕ) (i j : ℕ), v ((m : F) * cc ^ i * η ^ j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (le_of_valuation_lem_256 v m) (pow_le_one' h_step_51961 i))
      (pow_le_one' h_step_45079 j)
  set T := cc ^ 4 * η ^ 2 + (cc ^ 2 * η ^ 4 + η ^ 6) with hT
  set Q := ((3 : ℕ) : F) * cc ^ 5 * η ^ 1 + ((7 : ℕ) : F) * cc ^ 4 * η ^ 2 +
    ((10 : ℕ) : F) * cc ^ 3 * η ^ 3 + ((7 : ℕ) : F) * cc ^ 2 * η ^ 4 +
    ((3 : ℕ) : F) * cc ^ 1 * η ^ 5 with h_step_49587
  have h_step_8187 : v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have h_step_40492 : y ^ 6 + C = (cc ^ 6 + C) + T + 2 * Q := by
    rw [hyc, hT, h_step_49587]
    push_cast
    ring
  have aux_sym_10464 : v T = v η ^ 2 := by
    by_cases h_step_25833 : η = 0
    · rw [hT, h_step_25833]
      simp
    have hpos : 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr h_step_25833)
    have hlt : v (cc ^ 2 * η ^ 4 + η ^ 6) < v (cc ^ 4 * η ^ 2) := by
      rw [map_mul, map_pow, map_pow, h_step_39000, one_pow, one_mul]
      have h_step_2857 : v (cc ^ 2 * η ^ 4 + η ^ 6) ≤ v η ^ 4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, h_step_39000, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' h_step_45079 (by norm_num))
      exact lt_of_le_of_lt h_step_2857 (pow_lt_pow_right_of_lt_one₀ hpos h_step_21851 (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, h_step_39000, one_pow, one_mul]
  have h_step_15018 : AuxNs592 (v (2 * Q)) := by
    rw [map_mul]
    exact h2.aux_lem_1480 h_step_8187
  have aux_sym_6640 : AuxNs592 (v (algebraMap K F (c' ^ 6 + c))) := by
    apply alg_hom_of_derivation_lem_5 S d
    have e1 : algebraMap K F (c' ^ 6 + c) = (y ^ 6 + C) - T - 2 * Q := by
      rw [h_step_40492, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) h_step_15018.aux_lt_lem_1044)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt aux_sym_10106 h_step_25890)
    · rw [aux_sym_10464]
      exact pow_lt_one₀ zero_le h_step_21851 (by norm_num)
  have h_step_1862 : v η ^ 14 ≤ auxDef_10211 n := by
    have e1 : T = (y ^ 6 + C) - algebraMap K F (c' ^ 6 + c) - 2 * Q := by
      rw [h_step_40492, map_add, map_pow]
      ring
    have : v T ^ 7 ≤ auxDef_10211 n := by
      rw [e1]
      exact le_of_valuation_lem_340 v (le_of_valuation_lem_340 v aux_sym_10106
        ((aux_sym_6640.aux_lem_16012 (by norm_num)).aux_lt_lem_774 n).le)
        ((h_step_15018.aux_lem_16012 (by norm_num)).aux_lt_lem_774 n).le
    rw [aux_sym_10464, ← pow_mul] at this
    exact this
  set AuxNs4602 := ((4 : ℕ) : F) * cc ^ 7 * η ^ 1 + ((14 : ℕ) : F) * cc ^ 6 * η ^ 2 +
    ((28 : ℕ) : F) * cc ^ 5 * η ^ 3 + ((35 : ℕ) : F) * cc ^ 4 * η ^ 4 +
    ((28 : ℕ) : F) * cc ^ 3 * η ^ 5 + ((14 : ℕ) : F) * cc ^ 2 * η ^ 6 +
    ((4 : ℕ) : F) * cc ^ 1 * η ^ 7 with h_step_29247
  have h_step_16427 : v AuxNs4602 ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2 * AuxNs4602 - a * h_step_52365 * y) / C, ?_, ?_, h_step_1862, ?_⟩
  · have aux_sym_8291 : y ^ 8 = cc ^ 8 + η ^ 8 + 2 * AuxNs4602 := by
      rw [hyc, h_step_29247]
      push_cast
      ring
    have h_step_2322 : a * y = (y ^ 8 - a * h_step_52365 * y) / C := by
      rw [eq_div_iff aux_sym_9176]
      linear_combination (-y) * hy
    rw [map_div₀, map_pow, h_step_2322, aux_sym_8291]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine of_valuation_lem_34 v (by rw [map_mul]; exact h2.aux_lem_1480 h_step_16427) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ

theorem eq_of_derivation_lem_15 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir)
    {k : Fin 4} (hk : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u) (ho : aux_sym_9748 (S.w d (u k)) = aux_sym_9748 (aux_sym_4 (S.w d) u)) :
    S.w d (u k) = aux_sym_4 (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := eq_of_derivation_lem_419 S u hu d
  rw [ha] at ho ⊢
  refine aux_eq_lem_6614 ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]

theorem alg_hom_eq_of_derivation_lem_22 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) (c : K)
    (h : S.aux_sym_6643 (algebraMap K F c) = 1) : S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine aux_eq_lem_6614 ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, aux_eq_zero_lem_1547.2]

theorem eq_of_derivation_lem_252 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) {G U X : F} {e N : Γ} {n : ℤ}
    (he : e ≠ 0) (hN : N ≠ 0) (hG : S.aux_sym_6643 G = e * N ^ 4) (hU : S.aux_sym_6643 U = N) (hX : S.aux_sym_6643 X = e ^ 2)
    (h_step_43943 : aux_sym_9748 (S.w d G) = 4 * aux_sym_9748 (S.w d U) + n) (h_step_37235 : aux_sym_9748 (S.w d X) = 0) :
    S.w d (G ^ 2 / (U ^ 8 * X)) = auxDef_10211 (2 * n) := by
  have h_step_41509 : G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have h_step_23455 : U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have h_step_54353 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have aux_sym_5944 : G ^ 2 / (U ^ 8 * X) ≠ 0 := div_ne_zero (pow_ne_zero _ h_step_41509)
    (mul_ne_zero (pow_ne_zero _ h_step_23455) h_step_54353)
  obtain ⟨t0, t1, t2⟩ := aux_ne_zero_lem_547 (2 * n)
  have h_step_36713 : S.aux_sym_6643 (G ^ 2 / (U ^ 8 * X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have aux_sym_6589 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine aux_eq_lem_6614 (aux_sym_6589 _ aux_sym_5944) t0 ?_ ?_
  · rw [S.size, h_step_36713, aux_eq_zero_lem_1547.1, t1]
  · rw [t2, map_div₀, aux_eq_lem_16623 (aux_sym_6589 _ (pow_ne_zero _ h_step_41509))
      (aux_sym_6589 _ (mul_ne_zero (pow_ne_zero _ h_step_23455) h_step_54353)), map_mul,
      aux_eq_lem_12041 (aux_sym_6589 _ (pow_ne_zero _ h_step_23455)) (aux_sym_6589 _ h_step_54353), map_pow, map_pow,
      aux_eq_lem_16347 (aux_sym_6589 _ h_step_41509), aux_eq_lem_16347 (aux_sym_6589 _ h_step_23455), h_step_43943, h_step_37235]
    push_cast
    ring

theorem le_of_derivation_lem_112 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) {Y H B X : F} {e : Γ} {n : ℤ}
    (he : e ≠ 0) (hY : S.aux_sym_6643 Y ≤ e) (h_step_53363 : S.aux_sym_6643 Y = e → 0 ≤ aux_sym_9748 (S.w d Y)) (hH : S.aux_sym_6643 H = e)
    (h_step_46829 : aux_sym_9748 (S.w d H) = n) (hB : S.aux_sym_6643 B = 1) (h_step_14542 : S.w d B = 1) (hX : S.aux_sym_6643 X = e ^ 2)
    (h_step_37235 : aux_sym_9748 (S.w d X) = 0) : S.w d (Y * H * B / X) ≤ auxDef_10211 n := by
  by_cases h_step_33655 : Y = 0
  · rw [h_step_33655, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have h_step_8519 : H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have h_step_54353 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have aux_sym_6589 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have aux_sym_5944 : Y * H * B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero h_step_33655 h_step_8519) hB0) h_step_54353
  have h_step_36713 : S.aux_sym_6643 (Y * H * B / X) = S.aux_sym_6643 Y * e / e ^ 2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle : S.aux_sym_6643 (Y * H * B / X) ≤ 1 := by
    rw [h_step_36713, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := of_derivation_lem_63 S d one_ne_zero (x := Y * H * B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.aux_lt_lem_774 n).le
  · have h_step_20093 : S.aux_sym_6643 Y = e := by
      rw [h_step_36713, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine aux_le_lem_1685 (aux_sym_6589 _ aux_sym_5944) (by rw [S.size, heq, aux_eq_zero_lem_1547.1]) ?_
    rw [map_div₀, aux_eq_lem_16623 (aux_sym_6589 _ (mul_ne_zero (mul_ne_zero h_step_33655 h_step_8519) hB0)) (aux_sym_6589 _ h_step_54353),
      map_mul, map_mul, aux_eq_lem_12041 (mul_ne_zero (aux_sym_6589 _ h_step_33655) (aux_sym_6589 _ h_step_8519)) (aux_sym_6589 _ hB0),
      aux_eq_lem_12041 (aux_sym_6589 _ h_step_33655) (aux_sym_6589 _ h_step_8519), h_step_14542, aux_eq_zero_lem_1547.2, h_step_46829, h_step_37235]
    have := h_step_53363 h_step_20093
    omega

theorem aux_eq_lem_4103 {F : Type} [Field F] (ul h_step_15322 aux_sym_10005 aux_sym_2532 P cl aux_sym_3549 : F) (h1 : ul ≠ 0)
    (h2 : h_step_15322 ≠ 0) (h4 : aux_sym_2532 ≠ 0) (h5 : P ≠ 0) (h7 : aux_sym_3549 ≠ 0) :
    (aux_sym_10005 / aux_sym_2532) ^ 7 = ul / h_step_15322 * (cl / aux_sym_3549 + ((P ^ 2 * aux_sym_10005 ^ 7 / ul - cl) * aux_sym_3549 -
      (P ^ 2 * aux_sym_2532 ^ 7 / h_step_15322 - aux_sym_3549) * cl) / ((P ^ 2 * aux_sym_2532 ^ 7 / h_step_15322) * aux_sym_3549)) := by
  field_simp
  ring

theorem alg_hom_le_of_derivation_prod_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I) (hM : derivationAlgHomProdDef u S q0 I)
    (C : Choice u S q0 I) (d : S.Dir) {aux_sym_5270 l : Fin 4} (h_step_40702 : aux_sym_5270 ∈ I)
    (aux_sym_6142 : S.aux_sym_6643 (u aux_sym_5270) = aux_sym_4 S.aux_sym_6643 u) (h_step_25211 : l ∈ I) (h_step_8977 : S.aux_sym_6643 (u l) = aux_sym_4 S.aux_sym_6643 u) (aux_sym_8910 : aux_sym_5270 ≠ l)
    (h_step_21305 : S.aux_sym_6643 (u aux_sym_5270 * C.E aux_sym_5270) ^ 7 * S.aux_sym_6643 (∏ i, u i) ^ 2 = aux_sym_4 S.aux_sym_6643 u ^ 8 * aux_sym_2 D S.aux_sym_6643 u ^ 2)
    (h_step_41509 : S.aux_sym_6643 ((∏ i, u i) * aux_sym_9676 D u ^ 7) = aux_sym_2 D S.aux_sym_6643 u * aux_sym_4 S.aux_sym_6643 u ^ 4)
    (aux_sym_6465 : S.w d (u aux_sym_5270) = aux_sym_4 (S.w d) u) {n : ℤ} (hn : 0 < n)
    (hnd : aux_sym_9748 (S.w d ((∏ i, u i) * aux_sym_9676 D u ^ 7)) = 4 * aux_sym_9748 (aux_sym_4 (S.w d) u) + n)
    (h_step_47167 : S.w d (u l) = aux_sym_4 (S.w d) u) :
    ∃ (κ : K) (η g r : F), u l * C.E l / (u aux_sym_5270 * C.E aux_sym_5270) = algebraMap K F κ + η ^ 8 * g + r ∧
      S.w d g ≤ 1 ∧ S.w d η ^ 14 ≤ auxDef_10211 n ∧ AuxNs592 (S.w d r) := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := ne_zero_of_derivation_lem_27 hS hM
  have hX := prod_lt_of_derivation_lem_2 hS hM C
  set P := ∏ i, u i with h_step_45036
  set N := aux_sym_4 S.aux_sym_6643 u with h_step_50861
  set e := aux_sym_2 D S.aux_sym_6643 u with h_step_43349
  set aux_sym_10849 := aux_sym_4 (S.w d) u with h_step_48537
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have aux_sym_6804 : N ≠ 0 := by rw [← aux_sym_6142]; exact S.aux_sym_6643.ne_zero_iff.mpr (hu aux_sym_5270)
  have h_step_5438 : aux_sym_10849 ≠ 0 := by rw [← aux_sym_6465]; exact (S.w d).ne_zero_iff.mpr (hu aux_sym_5270)
  have h_step_4308 : ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have h_step_6856 : ∀ k ∈ I, P ^ 2 * C.E k ^ 7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (h_step_4308 k hk))) (hu k)
  set A := u aux_sym_5270 * C.E aux_sym_5270 with h_step_53407
  have h_step_37854 : A ≠ 0 := mul_ne_zero (hu aux_sym_5270) (h_step_4308 aux_sym_5270 h_step_40702)
  have h_step_3140 : S.aux_sym_6643 A ≠ 0 := S.aux_sym_6643.ne_zero_iff.mpr h_step_37854
  have h_step_37235 : ∀ k ∈ I, aux_sym_9748 (S.w d (P ^ 2 * C.E k ^ 7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.fld_2525 k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have h_step_23478 : aux_sym_9676 D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at h_step_41509
    exact mul_ne_zero he0 (pow_ne_zero _ aux_sym_6804) h_step_41509.symm
  have h2s : S.aux_sym_6643 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h2 : AuxNs592 (S.w d 2) := by
    have := of_derivation_lem_63 S d one_ne_zero (x := (2 : F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, aux_sym_8200, hpp, hb⟩ := prod_le_of_derivation_lem hS hM C aux_sym_8910 aux_sym_6142 h_step_8977
  set B := u l * C.E aux_sym_5270 + u aux_sym_5270 * C.E l with h_step_18648
  have h_step_1963 : S.aux_sym_6643 (B - aux_sym_165 D (u i / u j) * aux_sym_9676 D u) < S.aux_sym_6643 A := by
    have h1 : S.aux_sym_6643 (B - aux_sym_165 D (u i / u j) * aux_sym_9676 D u) ^ 7 * S.aux_sym_6643 P ^ 2 ≤
        (S.aux_sym_6643 2 * S.aux_sym_6643 A) ^ 7 * S.aux_sym_6643 P ^ 2 := by
      rw [mul_pow, mul_assoc, h_step_21305]
      exact hb
    exact lt_of_le_of_lt (aux_le_lem_4971 (pow_ne_zero _ (S.aux_sym_6643.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_3140) h2s)
  have t1 := of_derivation_lem_63 S d h_step_37854 h_step_1963
  have hom : S.w d (aux_sym_165 D (u i / u j) * aux_sym_9676 D u / A) ^ 7 ≤ auxDef_10211 n := by
    have aux_sym_8653 : (aux_sym_165 D (u i / u j) * aux_sym_9676 D u / A) ^ 7 =
        (u i * u j * aux_sym_165 D (u i / u j) ^ 7 / u aux_sym_5270 ^ 2) * (P * aux_sym_9676 D u ^ 7 / u aux_sym_5270 ^ 4) *
          (u l / u aux_sym_5270) / (P ^ 2 * C.E aux_sym_5270 ^ 7 / u aux_sym_5270) := by
      rw [h_step_53407, h_step_45036, aux_sym_8200]
      have := hu i
      have := hu j
      have := hu l
      have := hu aux_sym_5270
      have := h_step_4308 aux_sym_5270 h_step_40702
      field_simp
    rw [← map_pow, aux_sym_8653]
    refine le_of_derivation_lem_112 S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX aux_sym_5270).1 h_step_40702) (h_step_37235 aux_sym_5270 h_step_40702)
    · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.aux_sym_6643 u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.aux_sym_6643 u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, aux_sym_6142]
      exact h
    · intro h
      have h' : pp D S.aux_sym_6643 u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, aux_sym_6142] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, aux_sym_6465]
      exact this
    · rw [map_div₀, map_pow, h_step_41509, aux_sym_6142, mul_div_cancel_right₀ _ (pow_ne_zero _ aux_sym_6804)]
    · rw [map_div₀, map_pow (S.w d) (u aux_sym_5270), aux_eq_lem_16623 ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ h_step_23478))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu aux_sym_5270))),
        aux_eq_lem_16347 ((S.w d).ne_zero_iff.mpr (hu aux_sym_5270)), hnd, aux_sym_6465]
      push_cast
      ring
    · rw [map_div₀, h_step_8977, aux_sym_6142, div_self aux_sym_6804]
    · rw [map_div₀, h_step_47167, aux_sym_6465, div_self h_step_5438]
  have hBA : S.w d (B / A) ^ 7 ≤ auxDef_10211 n := by
    have e1 : B / A = (B - aux_sym_165 D (u i / u j) * aux_sym_9676 D u) / A + aux_sym_165 D (u i / u j) * aux_sym_9676 D u / A := by
      ring
    rw [e1]
    exact le_of_valuation_lem_176 _ ((t1.aux_lem_16012 (by norm_num)).aux_lt_lem_774 n).le hom
  have h_step_19795 : ∀ k ∈ I, S.aux_sym_6643 (algebraMap K F (C.c k)) = e ^ 2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.aux_sym_6643.map_eq_of_sub_lt ?_
    rw [S.aux_sym_6643.map_sub_swap]
    exact C.aux_sym_2745 k hk
  have hc1 : S.aux_sym_6643 (algebraMap K F (C.c l / C.c aux_sym_5270)) = 1 := by
    rw [map_div₀, map_div₀, h_step_19795 l h_step_25211, h_step_19795 aux_sym_5270 h_step_40702, div_self (pow_ne_zero _ he0)]
  have hcd := alg_hom_eq_of_derivation_lem_22 S d _ hc1
  have hc0 : ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := h_step_19795 k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set aux_sym_1614 := P ^ 2 * C.E l ^ 7 / u l with h_step_43841
  set h_step_54834 := P ^ 2 * C.E aux_sym_5270 ^ 7 / u aux_sym_5270 with h_step_12295
  set cl := algebraMap K F (C.c l)
  set aux_sym_3549 := algebraMap K F (C.c aux_sym_5270)
  have hδ : AuxNs592 (S.w d (((aux_sym_1614 - cl) * aux_sym_3549 - (h_step_54834 - aux_sym_3549) * cl) / (h_step_54834 * aux_sym_3549))) := by
    refine of_derivation_lem_63 S d (mul_ne_zero (h_step_6856 aux_sym_5270 h_step_40702) (hc0 aux_sym_5270 h_step_40702)) ?_
    rw [map_mul, (hX aux_sym_5270).1 h_step_40702, h_step_19795 aux_sym_5270 h_step_40702]
    refine lt_of_le_of_lt (S.aux_sym_6643.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, h_step_19795 aux_sym_5270 h_step_40702]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 h_step_25211]
      exact C.aux_sym_2745 l h_step_25211
    · rw [map_mul, h_step_19795 l h_step_25211]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX aux_sym_5270).1 h_step_40702]
      exact C.aux_sym_2745 aux_sym_5270 h_step_40702
  have h_step_34135 := h_step_6856 l h_step_25211
  have h_step_49487 := h_step_6856 aux_sym_5270 h_step_40702
  have h_step_21166 := hc0 l h_step_25211
  have h_step_3989 := hc0 aux_sym_5270 h_step_40702
  have h_step_38068 := h_step_4308 l h_step_25211
  have h_step_28638 := h_step_4308 aux_sym_5270 h_step_40702
  have hul := hu l
  have h_step_27189 := hu aux_sym_5270
  obtain ⟨κ, η, g, r, hr, hg1, hη, aux_sym_6778⟩ := alg_hom_le_of_derivation_lem_14 S d h2 (a := u l / u aux_sym_5270)
    (y := C.E l / C.E aux_sym_5270) (h_step_52365 := ((aux_sym_1614 - cl) * aux_sym_3549 - (h_step_54834 - aux_sym_3549) * cl) / (h_step_54834 * aux_sym_3549))
    (c := C.c l / C.c aux_sym_5270) hn (by rw [map_div₀, h_step_47167, aux_sym_6465, div_self h_step_5438]) hcd hδ
    (by
      rw [map_div₀]
      exact aux_eq_lem_4103 _ _ _ _ _ _ _ hul h_step_27189 h_step_28638 hP0 h_step_3989)
    (by
      have e1 : u l / u aux_sym_5270 + C.E l / C.E aux_sym_5270 = B / A := by
        rw [h_step_18648, h_step_53407]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, aux_sym_6778⟩
  rw [← hr, h_step_53407]
  field_simp

theorem aux_eq_lem_4659 {F : Type} [Field F] (g U E P : F) (hU : U ≠ 0) (hE : E ≠ 0)
    (hP : P ≠ 0) : (g ^ 2 / (U * E)) ^ 7 = (P * g ^ 7) ^ 2 / (U ^ 8 * (P ^ 2 * E ^ 7 / U)) := by
  field_simp

theorem of_derivation_finset_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hM : derivationAlgHomProdDef u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u)
    (hsq : S.aux_sym_6643 (aux_sym_9676 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u),
      u k * C.E k) ^ 14 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u)
    (d : S.Dir) (hd : 4 * aux_sym_9748 (aux_sym_4 (S.w d) u) < aux_sym_9748 (S.w d ((∏ i, u i) * aux_sym_9676 D u ^ 7)))
    (hat : ∀ k ∈ I, S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u → aux_sym_9748 (S.w d (u k)) = aux_sym_9748 (aux_sym_4 (S.w d) u)) :
    False := by
  have hs : aux_sym_9970 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨aux_sym_5270, h_step_40702, aux_sym_6142, hgA, h_step_11670, hAn, -, h_step_21305⟩ := finset_sum_lt_of_derivation_lem_2 hS hM C hg hsq
  obtain ⟨-, he0⟩ := ne_zero_of_derivation_lem_27 hS hM
  have hX := prod_lt_of_derivation_lem_2 hS hM C
  set P := ∏ i, u i with h_step_45036
  set N := aux_sym_4 S.aux_sym_6643 u with h_step_50861
  set e := aux_sym_2 D S.aux_sym_6643 u with h_step_43349
  set aux_sym_10849 := aux_sym_4 (S.w d) u with h_step_48537
  set L := Finset.univ.filter (fun k => S.aux_sym_6643 (u k) = N) with h_step_47527
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have aux_sym_6804 : N ≠ 0 := by rw [← aux_sym_6142]; exact S.aux_sym_6643.ne_zero_iff.mpr (hu aux_sym_5270)
  have h_step_4308 : C.E aux_sym_5270 ≠ 0 := by
    intro h
    have := (hX aux_sym_5270).1 h_step_40702
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u aux_sym_5270 * C.E aux_sym_5270 with h_step_53407
  have h_step_37854 : A ≠ 0 := mul_ne_zero (hu aux_sym_5270) h_step_4308
  have h_step_41509 : S.aux_sym_6643 (P * aux_sym_9676 D u ^ 7) = e * N ^ 4 := by
    have h1 : S.aux_sym_6643 (aux_sym_9676 D u) ^ 14 * S.aux_sym_6643 P ^ 2 = N ^ 8 * e ^ 2 := by
      rw [← h_step_21305, ← hgA, map_pow, ← pow_mul]
    have h2 : S.aux_sym_6643 (P * aux_sym_9676 D u ^ 7) ^ 2 = (e * N ^ 4) ^ 2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7 : ℕ) * 2 = 14 from rfl, show (4 : ℕ) * 2 = 8 from rfl, mul_comm (S.aux_sym_6643 P ^ 2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have aux_sym_6465 : S.w d (u aux_sym_5270) = aux_sym_10849 := eq_of_derivation_lem_15 S u hu d aux_sym_6142 (hat aux_sym_5270 h_step_40702 aux_sym_6142)
  have hunit : ∀ l ∈ I, S.aux_sym_6643 (u l) = N → S.w d (u l) = aux_sym_10849 := fun l hl h_step_8977 =>
    eq_of_derivation_lem_15 S u hu d h_step_8977 (hat l hl h_step_8977)
  set n := aux_sym_9748 (S.w d (P * aux_sym_9676 D u ^ 7)) - 4 * aux_sym_9748 aux_sym_10849 with h_step_53776
  have hn : 0 < n := by omega
  have hnd : aux_sym_9748 (S.w d (P * aux_sym_9676 D u ^ 7)) = 4 * aux_sym_9748 aux_sym_10849 + n := by omega
  have h_step_19847 : aux_sym_9748 (S.w d (P ^ 2 * C.E aux_sym_5270 ^ 7 / u aux_sym_5270)) = 0 := by
    have := (hM.2.2.1 (C.σ aux_sym_5270) (C.E aux_sym_5270) (C.fld_2525 aux_sym_5270) (by rw [C.fix aux_sym_5270]; exact h_step_40702)).1 d
    rwa [C.fix aux_sym_5270] at this
  have h_step_28454 : S.w d (aux_sym_9676 D u ^ 2 / A) ^ 7 = auxDef_10211 (2 * n) := by
    rw [← map_pow, h_step_53407, aux_eq_lem_4659 _ _ _ _ (hu aux_sym_5270) h_step_4308 hP0]
    exact eq_of_derivation_lem_252 S d he0 aux_sym_6804 h_step_41509 aux_sym_6142 ((hX aux_sym_5270).1 h_step_40702) (by rw [aux_sym_6465]; exact hnd) h_step_19847
  have h_step_31253 : ∀ l, ∃ (κ : K) (η g r : F), l ∈ I → S.aux_sym_6643 (u l) = N →
      u l * C.E l / A = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
        S.w d η ^ 14 ≤ auxDef_10211 n ∧ AuxNs592 (S.w d r) := by
    intro l
    by_cases aux_sym_8910 : aux_sym_5270 = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← aux_sym_8910, div_self h_step_37854]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl : l ∈ I ∧ S.aux_sym_6643 (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := alg_hom_le_of_derivation_prod_lem hS hM C d h_step_40702 aux_sym_6142 hl.1 hl.2 aux_sym_8910 h_step_21305 h_step_41509
          aux_sym_6465 hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r h_step_31253 using h_step_31253
  set J := L.filter (fun k => k ∈ I) with h_step_5234
  set J' := L.filter (fun k => k ∉ I) with h_step_24586
  have hsplit : ∑ k ∈ L, u k * C.E k = ∑ k ∈ J, u k * C.E k + ∑ k ∈ J', u k * C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have aux_sym_5952 : ∀ k ∈ J, k ∈ I ∧ S.aux_sym_6643 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.aux_sym_6643 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := aux_sym_9676 D u ^ 2 + ∑ k ∈ L, u k * C.E k with h_step_51165
  have h_step_35906 : AuxNs592 (S.w d (err / A)) := of_derivation_lem_63 S d h_step_37854 h_step_11670
  have h_step_48795 : AuxNs592 (S.w d ((∑ k ∈ J', u k * C.E k) / A)) := by
    rw [Finset.sum_div]
    exact sum_mem_of_valuation_finset_lem_2 _ _ _ fun k hk =>
      of_derivation_lem_63 S d h_step_37854 (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have aux_sym_7674 : AuxNs592 (S.w d (∑ k ∈ J, r k)) :=
    sum_mem_of_valuation_finset_lem_2 _ _ _ fun k hk => (h_step_31253 k (aux_sym_5952 k hk).1 (aux_sym_5952 k hk).2).2.2.2
  set aux_sym_6930 := err / A - (∑ k ∈ J', u k * C.E k) / A - ∑ k ∈ J, r k with h_step_36903
  have h_step_47147 : AuxNs592 (S.w d aux_sym_6930) :=
    of_valuation_lem_34 _ (of_valuation_lem_34 _ h_step_35906 h_step_48795) aux_sym_7674
  set aux_sym_4240 := ∑ k ∈ J, η k ^ 8 * g k with h_step_18864
  have aux_sym_7858 : auxDef_10211 n ^ 4 = auxDef_10211 (4 * n) := by
    rw [aux_eq_lem_490]
    norm_num
  have hHs : S.w d aux_sym_4240 ^ 7 ≤ auxDef_10211 (4 * n) := by
    refine sum_le_of_valuation_finset_lem_2 _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := h_step_31253 k (aux_sym_5952 k hk).1 (aux_sym_5952 k hk).2
    have e1 : S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2 : S.w d (η k) ^ 56 = (S.w d (η k) ^ 14) ^ 4 := by rw [← pow_mul]
    calc S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := e1
      _ ≤ S.w d (η k) ^ 56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k) ^ 14) ^ 4 := e2
      _ ≤ auxDef_10211 n ^ 4 := pow_le_pow_left₀ zero_le hη 4
      _ = auxDef_10211 (4 * n) := aux_sym_7858
  have hsum : ∑ k ∈ J, u k * C.E k / A = algebraMap K F (∑ k ∈ J, κ k) + aux_sym_4240 + ∑ k ∈ J, r k := by
    rw [map_sum, h_step_18864, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (h_step_31253 k (aux_sym_5952 k hk).1 (aux_sym_5952 k hk).2).1
  have key : aux_sym_9676 D u ^ 2 / A = aux_sym_6930 - algebraMap K F (∑ k ∈ J, κ k) - aux_sym_4240 := by
    have h0 : aux_sym_9676 D u ^ 2 = err - (∑ k ∈ J, u k * C.E k) - ∑ k ∈ J', u k * C.E k := by
      rw [h_step_51165, hsplit]
      ring
    have h1 : aux_sym_9676 D u ^ 2 / A = err / A - (∑ k ∈ J', u k * C.E k) / A -
        ∑ k ∈ J, u k * C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, h_step_36903]
    ring
  have hκ : AuxNs592 (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply alg_hom_of_derivation_lem_5 S d
    have aux_sym_755 : algebraMap K F (∑ k ∈ J, κ k) = aux_sym_6930 - aux_sym_4240 - aux_sym_9676 D u ^ 2 / A := by
      rw [key]
      ring
    rw [aux_sym_755]
    have h5 : S.w d (aux_sym_9676 D u ^ 2 / A) < 1 := by
      have : S.w d (aux_sym_9676 D u ^ 2 / A) ^ 7 < 1 ^ 7 := by
        rw [h_step_28454, one_pow, ← aux_eq_lem_13568]
        exact aux_lt_lem_617 (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have aux_sym_10106 : S.w d aux_sym_4240 < 1 := by
      have : S.w d aux_sym_4240 ^ 7 < 1 ^ 7 := by
        rw [one_pow, ← aux_eq_lem_13568]
        exact lt_of_le_of_lt hHs (aux_lt_lem_617 (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt h_step_47147.aux_lt_lem_1044 aux_sym_10106)) h5)
  have hfin : S.w d (aux_sym_9676 D u ^ 2 / A) ^ 7 ≤ auxDef_10211 (4 * n) := by
    rw [key]
    exact le_of_valuation_lem_340 _ (le_of_valuation_lem_340 _
      ((h_step_47147.aux_lem_16012 (by norm_num)).aux_lt_lem_774 _).le
      ((hκ.aux_lem_16012 (by norm_num)).aux_lt_lem_774 _).le) hHs
  rw [h_step_28454] at hfin
  exact absurd hfin (not_le.mpr (aux_lt_lem_617 (by omega)))

theorem aux_le_lem_2452 {γ : Γ} (h0 : γ ≠ 0) (hl : 0 ≤ aux_sym_6360 γ) (ho : aux_sym_9748 γ = 0) : 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0 : ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)

theorem aux_lt_lem_80 {γ : Γ} (hl : aux_sym_6360 γ < 0) : γ < 1 := by
  by_contra h
  have h1 := aux_le_lem_3767 one_ne_zero (not_lt.mp h)
  have h2 : aux_sym_6360 (1 : Γ) = 0 := by simp [aux_sym_6360]; rfl
  linarith

theorem lt_of_derivation_lem_102 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {x z : F} (h : S.aux_sym_6643 z < S.aux_sym_6643 x) (d : S.Dir) :
    S.w d z < S.w d x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq : z / x ≠ 0 := div_ne_zero hz hx
  have h1 : S.aux_sym_6643 (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr hx))]
    exact h
  have hl : aux_sym_6360 (S.aux_sym_6643 (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (aux_le_lem_2452 (S.aux_sym_6643.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.aux_sym_4058 _)))
  rw [← S.size d] at hl
  have h2 := aux_lt_lem_80 hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2

theorem aux_eq_lem_905 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_sym_9748]; rfl
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_12041 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem le_of_valuation_lem_76 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w y = w x) : w (x ^ 7 + y ^ 7) ≤ w (x + y) * w x ^ 6 := by
  have e : x ^ 7 + y ^ 7 = (x + y) * (x ^ 6 * y ^ 0 - x ^ 5 * y ^ 1 + x ^ 4 * y ^ 2 -
      x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x ^ 1 * y ^ 5 + x ^ 0 * y ^ 6) := by ring
  have hk : ∀ k m : ℕ, k + m = 6 → w (x ^ k * y ^ m) ≤ w x ^ 6 := fun k m aux_sym_9143 => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, aux_sym_9143]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)

theorem le_of_valuation_derivation_lem_174 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ x, w (q x) ≤ w x ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (aux_sym_198 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have aux_sym_5952 : w (aux_sym_4775 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG : w (aux_sym_165 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH : w (aux_sym_165 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step_14307 : ∀ x, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold aux_sym_198
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' aux_sym_5952 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (h_step_14307 g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (h_step_14307 h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH

theorem le_of_valuation_derivation_lem_253 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom : ∀ x : F, aux_sym_165 D (-x) = aux_sym_165 D x := fun x => by
    unfold aux_sym_165
    rw [map_neg, neg_div_neg_eq]
  have d0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / (2 * x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e : δ (x + -x) - δ x - δ (-x) = -(δ (-x) + δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e : aux_sym_4775 D δ (-g) (-h) = aux_sym_4775 D δ g h + (δ (-h) + δ h) / (2 * h) * aux_sym_165 D g -
      (δ (-g) + δ g) / (2 * g) * aux_sym_165 D h := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

theorem aux_le_lem_10592 {t a b J : Γ} (ha : t * a ^ 7 ≤ J) (hb : t * b ^ 7 ≤ J) :
    t * max a b ^ 7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem aux_lt_lem_328 {t M J : Γ} (aux_sym_9449 : 0 < t) (aux_sym_799 : t < 1) (aux_sym_5952 : 0 < J)
    (hM : t * M ^ 7 ≤ J) : t * (t * M ^ 2) ^ 7 < J ^ 2 := by
  have e : t * (t * M ^ 2) ^ 7 = t ^ 6 * (t * M ^ 7) ^ 2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t * (t ^ 7 * M ^ (2 * 7)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t ^ 6 * (t ^ 2 * M ^ (7 * 2)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t ^ 6 * (t * M ^ 7) ^ 2 ≤ t ^ 6 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_5952.ne'))
      (pow_lt_one₀ aux_sym_9449.le aux_sym_799 (by norm_num))

theorem of_valuation_derivation_lem_44 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hA : aux_sym_49 2 w δ)
    (hq : ∀ x, w (q x) ≤ w x ^ 2) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0) (J : Γ)
    (h0 : w (v 0) < aux_sym_4 w v) (h1 : w (v 1) = aux_sym_4 w v) (h2 : w (v 2) = aux_sym_4 w v)
    (h3 : w (v 3) = aux_sym_4 w v) (hep : aux_sym_2 D w v < J) (hjk : aux_sym_7353 D w δ (v ∘ swap 0 2) ≤ J) :
    aux_sym_344 w v (v 0 * aux_sym_260 D δ q (v ∘ swap 0 2) / v 2 ^ 2 + aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) <
      J ^ 14 := by
  have hN : aux_sym_4 w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (aux_sym_6589 1)
  have hs0 : w (v 0) ≠ 0 := w.ne_zero_iff.mpr (aux_sym_6589 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / aux_sym_4 w v := ⟨_, rfl⟩
  have aux_sym_9449 : 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have aux_sym_799 : t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have h_step_35628 : 0 < J := lt_of_le_of_lt zero_le hep
  have hpe : ∀ i j, pp D w v i j ≤ aux_sym_2 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have h_step_28134 : pp D w v 1 3 = w (aux_sym_165 D (v 1 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have h_step_23490 : pp D w v 2 3 = w (aux_sym_165 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have h_step_54770 : pp D w v 0 3 = t * w (aux_sym_165 D (v 0 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have h_step_39727 : pp D w v 0 1 = t * w (aux_sym_165 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have aux_sym_7098 : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hP : w (∏ i, v i) = w (v 0) * aux_sym_4 w v * aux_sym_4 w v * aux_sym_4 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have h_step_9978 : aux_sym_7353 D w δ (v ∘ swap 0 2) = t * w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    have hp : ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [aux_sym_7353, aux_sym_7268, hp]
    simp only [Function.comp_apply, s1, s2, aux_sym_7098]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM : t * size D w δ (v 1 / v 3) (v 0 / v 3) ^ 7 ≤ J := by
    unfold size
    refine aux_le_lem_10592 (h_step_9978 ▸ hjk) (aux_le_lem_10592 ?_ (h_step_54770 ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' aux_sym_799.le) ?_
    exact h_step_28134 ▸ hpp 1 3
  have hga : t * w (aux_sym_9676 D v) ^ 7 ≤ aux_sym_2 D w v := by
    have hle : w (aux_sym_9676 D v) ≤ max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine aux_le_lem_10592 (h_step_39727 ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' aux_sym_799.le) (h_step_23490 ▸ hpe 2 3)
  have h_step_41157 : w (aux_sym_165 D (v 1 / v 3)) ^ 7 ≤ aux_sym_2 D w v := h_step_28134 ▸ hpe 1 3
  have aux_sym_6713 : v 1 / v 3 ≠ 0 := div_ne_zero (aux_sym_6589 1) (aux_sym_6589 3)
  have g1 : v 0 / v 3 ≠ 0 := div_ne_zero (aux_sym_6589 0) (aux_sym_6589 3)
  have hH : w (aux_sym_260 D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3) ^ 2 := by
    have e : aux_sym_260 D δ q (v ∘ swap 0 2) = aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [aux_sym_260, Function.comp_apply, s1, s2, aux_sym_7098, neg_div]
    rw [e]
    exact le_trans (le_of_valuation_derivation_lem_174 D w δ q hq (neg_ne_zero.mpr aux_sym_6713) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (le_of_valuation_derivation_lem_253 D w δ hA aux_sym_6713 g1) 2)
  have h_step_55487 : aux_sym_4 w v * w (v 0 * aux_sym_260 D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
      aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) ≤ max (t * w (aux_sym_260 D δ q (v ∘ swap 0 2)))
      (w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_9676 D v)) := by
    have hle : w (v 0 * aux_sym_260 D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
        aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) ≤ max (w (v 0 * aux_sym_260 D δ q (v ∘ swap 0 2) / v 2 ^ 2))
        (w (aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2)) := w.map_add _ _
    have aux_sym_10896 : aux_sym_4 w v * w (v 0 * aux_sym_260 D δ q (v ∘ swap 0 2) / v 2 ^ 2) =
        t * w (aux_sym_260 D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have aux_sym_8738 : aux_sym_4 w v * w (aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) =
        w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_9676 D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← aux_sym_10896, ← aux_sym_8738, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have aux_sym_9503 : ∀ E, aux_sym_344 w v E = (t * (aux_sym_4 w v * w E) ^ 7) ^ 7 := by
    intro E
    rw [aux_sym_344, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [aux_sym_9503, show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' h_step_55487 7) zero_le) ?_
  rcases le_total (t * w (aux_sym_260 D δ q (v ∘ swap 0 2))) (w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_9676 D v))
    with h | h
  · rw [max_eq_right h]
    have e : t * (w (aux_sym_165 D (v 1 / v 3)) * w (aux_sym_9676 D v)) ^ 7 =
        (t * w (aux_sym_9676 D v) ^ 7) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 := by
      rw [mul_pow, mul_comm (w (aux_sym_165 D (v 1 / v 3)) ^ 7), mul_assoc]
    rw [e]
    calc (t * w (aux_sym_9676 D v) ^ 7) * w (aux_sym_165 D (v 1 / v 3)) ^ 7 ≤ aux_sym_2 D w v * aux_sym_2 D w v :=
          mul_le_mul' hga h_step_41157
      _ = aux_sym_2 D w v ^ 2 := (sq _).symm
      _ < J ^ 2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (aux_lt_lem_328 aux_sym_9449 aux_sym_799 h_step_35628 hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le

theorem prod_le_of_valuation_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = aux_sym_4 w v) (h1 : w (v 1) = aux_sym_4 w v) (h3 : w (v 3) = aux_sym_4 w v) :
    w (∏ i, v i) ^ 2 / aux_sym_4 w v * w (aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v / v 1) ^ 7 ≤ aux_sym_2 D w v ^ 2 := by
  have hN : aux_sym_4 w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (aux_sym_6589 1)
  have h_step_22545 : w (v 2) ≤ aux_sym_4 w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / aux_sym_4 w v := ⟨_, rfl⟩
  have aux_sym_799 : t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact h_step_22545
  have hpe : ∀ i j, pp D w v i j ≤ aux_sym_2 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_39727 : pp D w v 0 1 = w (aux_sym_165 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have h_step_23490 : pp D w v 2 3 = t * w (aux_sym_165 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga : t * w (aux_sym_9676 D v) ^ 7 ≤ aux_sym_2 D w v := by
    have hle : w (aux_sym_9676 D v) ≤ max (w (aux_sym_165 D (v 0 / v 1))) (w (aux_sym_165 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine aux_le_lem_10592 ?_ (h_step_23490 ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' aux_sym_799) (h_step_39727 ▸ hpe 0 1)
  have hP : w (∏ i, v i) = aux_sym_4 w v * aux_sym_4 w v * w (v 2) * aux_sym_4 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e : w (∏ i, v i) ^ 2 / aux_sym_4 w v * w (aux_sym_165 D (v 2 / v 3) * aux_sym_9676 D v / v 1) ^ 7 =
      (t * w (aux_sym_165 D (v 2 / v 3)) ^ 7) * (t * w (aux_sym_9676 D v) ^ 7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (h_step_23490 ▸ hpe 2 3) hga

theorem lt_of_valuation_lem_62 {F : Type} [Field F] (w : Valuation F Γ) {x y c c' : F}
    (hx : w x = 1) (hy : w y = 1) (hc : w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have h_step_19795 : w c = 1 := by
    have e : c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have h_step_2965 : w c' = 1 := by
    have e : c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have aux_sym_3129 : y ≠ 0 := fun e => by simp [e] at hy
  have c0 : c' ≠ 0 := fun e => by simp [e] at h_step_2965
  have e : x / y - c / c' = ((x - c) * c' - c * (y - c')) / (y * c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, h_step_2965, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, h_step_2965, mul_one]
    exact hc
  · rw [map_mul, h_step_19795, one_mul]
    exact hc'

theorem aux_ne_lem_155 : ∀ (k a : Fin 4), k ≠ a →
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide

theorem aux_ne_lem_183 : ∀ (k a c : Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide

theorem of_derivation_alg_hom_lem_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ auxDef_5698 D S.aux_sym_6643 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E = aux_sym_5734 D S.aux_sym_6643 S.δ0 u) ∧
        (σ 0 ∉ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E < aux_sym_5734 D S.aux_sym_6643 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, aux_sym_9748 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.aux_sym_6643 u i j = aux_sym_2 D S.aux_sym_6643 u → ∀ d, 0 ≤ aux_sym_9748 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u) (aux_sym_5952 : aux_sym_2 D S.aux_sym_6643 u < aux_sym_1578 D S.aux_sym_6643 S.δ0 u) : False := by
  have hs : aux_sym_9970 D u := hS.2.1
  have aux_sym_6589 : ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.aux_sym_6643 S.δ0 q0 S.small S.aux_sym_1668 hS.2.2.2.1
  have hq : ∀ x, S.aux_sym_6643 (q0 x) ≤ S.aux_sym_6643 x ^ 2 := hS.2.2.2.1.bound
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (u k)) (Finset.mem_univ i)
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 u ≠ 0 := fun h =>
    (S.aux_sym_6643.ne_zero_iff.mpr (aux_sym_6589 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have h_step_35628 : 0 < aux_sym_1578 D S.aux_sym_6643 S.δ0 u := lt_of_le_of_lt zero_le aux_sym_5952
  have h_step_10213 : aux_sym_5734 D S.aux_sym_6643 S.δ0 u = aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 14 := by
    rw [aux_sym_5734, dite_eq_right hz]
    show max (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_1578 D S.aux_sym_6643 S.δ0 u) ^ 14 = _
    rw [max_eq_right aux_sym_5952.le]
  have hjk : ∀ ρ : Perm (Fin 4), aux_sym_7353 D S.aux_sym_6643 S.δ0 (u ∘ ρ) ≤ aux_sym_1578 D S.aux_sym_6643 S.δ0 u := by
    intro ρ
    have hR : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 14 =
        max (aux_sym_2 D S.aux_sym_6643 (u ∘ ρ)) (aux_sym_1578 D S.aux_sym_6643 S.δ0 (u ∘ ρ)) ^ 14 := by
      rw [← h_step_10213, ← hsy.2.1 ρ, aux_sym_5734, dite_eq_right fun h => hz (of_valuation_derivation_lem_9 D S.aux_sym_6643 u ρ h)]
      rfl
    have hm : max (aux_sym_2 D S.aux_sym_6643 (u ∘ ρ)) (aux_sym_1578 D S.aux_sym_6643 S.δ0 (u ∘ ρ)) ≤ aux_sym_1578 D S.aux_sym_6643 S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (14 : ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k : Fin 4 => aux_sym_7353 D S.aux_sym_6643 S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have h_step_42453 : ∀ ρ : Perm (Fin 4), ¬ aux_sym_7087 D S.aux_sym_6643 (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply of_valuation_derivation_lem_9 D S.aux_sym_6643 u ρ
    refine ⟨0, ?_⟩
    have e : aux_sym_7863 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [aux_sym_7863]
    rw [e]
    exact h.1
  have h_step_14936 : ∀ ρ : Perm (Fin 4), S.aux_sym_6643 (u (ρ 0)) = aux_sym_4 S.aux_sym_6643 u →
      auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ ρ) (aux_sym_260 D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := h_step_42453 (ρ * swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ aux_sym_7087 D S.aux_sym_6643 ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [aux_sym_7268]
      exact h
  have h_step_13830 : ∀ (ρ : Perm (Fin 4)) E, aux_sym_344 S.aux_sym_6643 (u ∘ ρ) E =
      (S.aux_sym_6643 (∏ i, u i) ^ 2 * S.aux_sym_6643 E ^ 7 / S.aux_sym_6643 (u (ρ 0))) ^ 7 := by
    intro ρ E
    have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [aux_sym_344, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have h_step_41736 : ∀ k, S.aux_sym_6643 (u k) < aux_sym_4 S.aux_sym_6643 u → k ∉ I := by
    intro k hk h_step_38230
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.aux_sym_6643 (u (σ 0)) < aux_sym_4 S.aux_sym_6643 u := by rw [hσ]; exact hk
    have h_step_42058 := (hB σ E hE).1 (by rw [hσ]; exact h_step_38230)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact h_step_42453 σ hn
    · rw [aux_sym_7268] at h0
      exact (ne_of_lt hk') h0
    · have h1 : S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u :=
        lt_of_derivation_lem_7 hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [aux_sym_7268] at h2 h3
      have hj2 := hjk (σ * swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := of_valuation_derivation_lem_44 D S.aux_sym_6643 S.δ0 q0 S.aux_sym_1668 hq (u ∘ σ) (fun i => aux_sym_6589 _)
        (aux_sym_1578 D S.aux_sym_6643 S.δ0 u) (by rw [aux_sym_7268]; exact hk') (by rw [aux_sym_7268]; exact h1)
        (by rw [aux_sym_7268]; exact h2) (by rw [aux_sym_7268]; exact h3) (by rw [eq_of_valuation_derivation_lem_301]; exact aux_sym_5952) hj2
      rw [h_step_42058, h_step_10213] at hb
      exact lt_irrefl _ hb
  have h_step_16059 : ∀ σ : Perm (Fin 4), S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, aux_sym_9748 (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0 : S.aux_sym_6643 (∏ i, u i) ≠ 0 :=
      S.aux_sym_6643.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_6589 i)
    have hc0 : 0 < S.aux_sym_6643 (∏ i, u i) ^ 2 / aux_sym_4 S.aux_sym_6643 u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) aux_sym_6804)
    have aux_sym_10327 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have h_step_38690 := h_step_14936 σ h0
    have h_step_8288 := h_step_14936 (σ * swap 0 1) (by rw [aux_sym_10327]; exact h1)
    rw [aux_sym_10327, Perm.coe_mul] at h_step_8288
    obtain ⟨aux_sym_10123, h_step_52279⟩ : ∃ aux_sym_10123, aux_sym_10123 = aux_sym_260 D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨aux_sym_8165, h_step_46348⟩ : ∃ aux_sym_8165, aux_sym_8165 = aux_sym_260 D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← h_step_52279] at h_step_38690
    rw [← h_step_46348] at h_step_8288
    have hQ : ∀ ρ : Perm (Fin 4), S.aux_sym_6643 (u (ρ 0)) = aux_sym_4 S.aux_sym_6643 u → ∀ E, aux_sym_344 S.aux_sym_6643 (u ∘ ρ) E =
        (S.aux_sym_6643 (∏ i, u i) ^ 2 / aux_sym_4 S.aux_sym_6643 u * S.aux_sym_6643 E ^ 7) ^ 7 := by
      intro ρ hρ E
      rw [h_step_13830, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have aux_sym_4936 : aux_sym_260 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1) =
        aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165 - aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1) := by
      rw [h_step_52279, h_step_46348]
      ring
    rw [aux_sym_4936, map_div₀, map_mul, map_pow, map_pow, h0, h_step_10213,
      mul_div_right_comm (S.aux_sym_6643 (∏ i, u i) ^ 2)] at hKs
    have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
    have hX : S.aux_sym_6643 (∏ i, u i) ^ 2 / aux_sym_4 S.aux_sym_6643 u *
        S.aux_sym_6643 (aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165 - aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) /
          u (σ 1)) ^ 7 < aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ h_step_35628.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY : S.aux_sym_6643 (∏ i, u i) ^ 2 / aux_sym_4 S.aux_sym_6643 u *
        S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1)) ^ 7 <
        aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 2 := by
      have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := prod_le_of_valuation_derivation_lem_17 D S.aux_sym_6643 (u ∘ σ) (fun i => aux_sym_6589 _) (by rw [aux_sym_7268]; exact h0)
        (by rw [aux_sym_7268]; exact h1) (by rw [aux_sym_7268]; exact h3)
      rw [hp, aux_sym_7268, eq_of_valuation_derivation_lem_301] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ aux_sym_5952 zero_le (by norm_num))
    have hsum : S.aux_sym_6643 (∏ i, u i) ^ 2 / aux_sym_4 S.aux_sym_6643 u * S.aux_sym_6643 (aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165) ^ 7 <
        aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 2 := by
      have e : aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165 =
          (aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165 - aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1)) +
            aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.aux_sym_6643.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.aux_sym_6643 (aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165 -
        aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1)))
        (S.aux_sym_6643 (aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ aux_sym_10123 h_step_38690).1 hI0
    rw [hQ σ h0, h_step_10213, show aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 14 = (aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 2) ^ 7 by
      rw [← pow_mul]] at hnA
    have hQa : S.aux_sym_6643 (∏ i, u i) ^ 2 / aux_sym_4 S.aux_sym_6643 u * S.aux_sym_6643 aux_sym_10123 ^ 7 = aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp hnA.ge)
    have h_step_24188 : S.aux_sym_6643 aux_sym_10123 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ h_step_35628.ne') hQa.symm
    have hlt : S.aux_sym_6643 (aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165) < S.aux_sym_6643 aux_sym_10123 := by
      by_contra aux_sym_1561
      refine (lt_irrefl (aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp aux_sym_1561) 7) zero_le
    have hr : S.aux_sym_6643 (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self aux_sym_6804]
    have h_step_37838 : S.aux_sym_6643 (u (σ 0) / u (σ 1) * aux_sym_8165) = S.aux_sym_6643 aux_sym_10123 := by
      have e : u (σ 0) / u (σ 1) * aux_sym_8165 = (aux_sym_10123 + u (σ 0) / u (σ 1) * aux_sym_8165) - aux_sym_10123 := by ring
      rw [e, S.aux_sym_6643.map_sub_eq_of_lt_right hlt]
    have h_step_43512 : S.aux_sym_6643 aux_sym_8165 = S.aux_sym_6643 aux_sym_10123 := by
      rw [← h_step_37838, map_mul, hr, one_mul]
    have h_step_32617 : σ 1 ∈ I := by
      by_contra hb
      have aux_sym_8976 := (hB (σ * swap 0 1) aux_sym_8165 (by rw [Perm.coe_mul]; exact h_step_8288)).2
        (by rw [aux_sym_10327]; exact hb)
      rw [hQ (σ * swap 0 1) (by rw [aux_sym_10327]; exact h1), h_step_43512, hQa, h_step_10213,
        show aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 14 = (aux_sym_1578 D S.aux_sym_6643 S.δ0 u ^ 2) ^ 7 by rw [← pow_mul]] at aux_sym_8976
      exact lt_irrefl _ aux_sym_8976
    refine ⟨h_step_32617, fun d => ?_⟩
    have h_step_25904 := (hR σ aux_sym_10123 h_step_38690 hI0).1 d
    have h_step_55938 := (hR (σ * swap 0 1) aux_sym_8165 (by rw [Perm.coe_mul]; exact h_step_8288)
      (by rw [aux_sym_10327]; exact h_step_32617)).1 d
    rw [aux_sym_10327] at h_step_55938
    have hu0 := aux_sym_6589 (σ 0)
    have hu1 := aux_sym_6589 (σ 1)
    have h_step_43576 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_6589 i
    have h_step_28373 : aux_sym_10123 ≠ 0 := fun h => h_step_24188 (by rw [h, map_zero])
    have h_step_28758 : aux_sym_8165 ≠ 0 := fun h => h_step_24188 (by rw [← h_step_43512, h, map_zero])
    have aux_sym_3994 : (∏ i, u i) ^ 2 * aux_sym_10123 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * aux_sym_8165 ^ 7 / u (σ 1)) =
        (∏ i, u i) ^ 2 * (aux_sym_10123 ^ 7 + (u (σ 0) / u (σ 1) * aux_sym_8165) ^ 7) / u (σ 0) := by
      field_simp
    have h_step_18726 : S.aux_sym_6643 ((∏ i, u i) ^ 2 * aux_sym_10123 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * aux_sym_8165 ^ 7 / u (σ 1))) <
        S.aux_sym_6643 ((∏ i, u i) ^ 2 * aux_sym_10123 ^ 7 / u (σ 0)) := by
      rw [aux_sym_3994, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.aux_sym_6643 (∏ i, u i) ^ 2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (le_of_valuation_lem_76 S.aux_sym_6643 _ _ h_step_37838) ?_
      rw [pow_succ' (S.aux_sym_6643 aux_sym_10123) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ h_step_24188))
    have h_step_43703 := lt_of_derivation_lem_102 S h_step_18726 d
    have h_step_23904 : S.w d ((u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * aux_sym_8165 ^ 7 / u (σ 1))) =
        S.w d ((∏ i, u i) ^ 2 * aux_sym_10123 ^ 7 / u (σ 0)) := by
      have e : (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * aux_sym_8165 ^ 7 / u (σ 1)) =
          ((∏ i, u i) ^ 2 * aux_sym_10123 ^ 7 / u (σ 0) +
            (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * aux_sym_8165 ^ 7 / u (σ 1))) -
          (∏ i, u i) ^ 2 * aux_sym_10123 ^ 7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right h_step_43703]
    have hr0 : S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have aux_sym_989 : S.w d ((∏ i, u i) ^ 2 * aux_sym_8165 ^ 7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_43576) (pow_ne_zero _ h_step_28758)) hu1)
    have ho := congrArg aux_sym_9748 h_step_23904
    rw [map_mul, aux_eq_lem_12041 (by rw [map_pow]; exact pow_ne_zero _ hr0) aux_sym_989, h_step_55938, h_step_25904,
      map_pow, aux_eq_lem_905 hr0] at ho
    omega
  obtain ⟨k, h_step_38230⟩ := hI
  have h_step_47642 : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := by
    by_contra h
    exact h_step_41736 k (lt_of_le_of_ne (hle k) h) h_step_38230
  have aux_sym_3753 : ∀ a, S.aux_sym_6643 (u a) = aux_sym_4 S.aux_sym_6643 u → ∃ c : K,
      S.aux_sym_6643 (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka : k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (aux_sym_6589 a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := aux_ne_lem_155 k a hka
    obtain ⟨c', h_step_18460, h_step_23981, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.aux_sym_6643 (u c') = aux_sym_4 S.aux_sym_6643 u := by
      by_cases hx : S.aux_sym_6643 (u x) = aux_sym_4 S.aux_sym_6643 u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, lt_of_derivation_lem_7 hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, aux_sym_7858⟩ := aux_ne_lem_183 k a c' hka (Ne.symm h_step_18460) (Ne.symm h_step_23981)
    have hp := h_step_16059 σ (by rw [e0]; exact h_step_47642) (by rw [e1]; exact ha) (by rw [aux_sym_7858]; exact hc')
      (by rw [e0]; exact h_step_38230)
    rw [e0, e1] at hp
    have h_step_22516 : ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      aux_le_lem_3676 ((S.w d).ne_zero_iff.mpr (div_ne_zero (aux_sym_6589 k) (aux_sym_6589 a)))
        (by rw [S.size, map_div₀, h_step_47642, ha, div_self aux_sym_6804]; exact aux_le_lem_589 one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ h_step_22516
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj : S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u
  · obtain ⟨ci, hci⟩ := aux_sym_3753 i hi
    obtain ⟨aux_sym_4629, hcj⟩ := aux_sym_3753 j hj
    apply hc (ci / aux_sym_4629)
    have hx : S.aux_sym_6643 (u k / u j) = 1 := by rw [map_div₀, h_step_47642, hj, div_self aux_sym_6804]
    have hy : S.aux_sym_6643 (u k / u i) = 1 := by rw [map_div₀, h_step_47642, hi, div_self aux_sym_6804]
    have := lt_of_valuation_lem_62 S.aux_sym_6643 hy hx hci hcj
    have e : u k / u i / (u k / u j) = u j / u i := by
      have := aux_sym_6589 i
      have := aux_sym_6589 j
      have := aux_sym_6589 k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.aux_sym_6643.ne_zero_iff.mpr (aux_sym_6589 i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj

theorem of_derivation_alg_hom_lem_17 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ auxDef_5698 D S.aux_sym_6643 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E = aux_sym_5734 D S.aux_sym_6643 S.δ0 u) ∧
        (σ 0 ∉ I → aux_sym_344 S.aux_sym_6643 (u ∘ σ) E < aux_sym_5734 D S.aux_sym_6643 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, auxDef_4460 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, aux_sym_9748 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.aux_sym_6643 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.aux_sym_6643 u i j = aux_sym_2 D S.aux_sym_6643 u → ∀ d, 0 ≤ aux_sym_9748 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.aux_sym_6643 (u (σ 0)) = aux_sym_4 S.aux_sym_6643 u → S.aux_sym_6643 (u (σ 1)) = aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 (u (σ 3)) = aux_sym_4 S.aux_sym_6643 u →
      S.aux_sym_6643 ((∏ i, u i) ^ 2 * (aux_sym_260 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * aux_sym_260 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        aux_sym_165 D (u (σ 2) / u (σ 3)) * aux_sym_9676 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u) (aux_sym_5952 : aux_sym_1578 D S.aux_sym_6643 S.δ0 u ≤ aux_sym_2 D S.aux_sym_6643 u) : False := by
  have hM : derivationAlgHomProdDef u S q0 I := ⟨hz, hB, hR, hP, hK, aux_sym_5952⟩
  obtain ⟨C⟩ := nonempty_of_derivation_lem_4 hS hM
  have hsq := finset_sum_lt_of_derivation_lem hS hM C
  by_cases hg : S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u ∨ aux_sym_9676 D u = 0
  · exact of_derivation_prod_lem hS hI hM C hg
  rw [not_or] at hg
  have hx : (∏ i, u i) * aux_sym_9676 D u ^ 7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.aux_sym_6643 (aux_sym_9676 D u) ^ 28 * S.aux_sym_6643 (∏ i, u i) ^ 4 < aux_decl_721 D S.aux_sym_6643 u := hg.1
  obtain ⟨d, hd⟩ := lt_of_derivation_lem_50 hS hx 4 (by norm_num)
  have hd' : 4 * aux_sym_9748 (aux_sym_4 (S.w d) u) < aux_sym_9748 (S.w d ((∏ i, u i) * aux_sym_9676 D u ^ 7)) := by
    exact_mod_cast hd
  exact of_derivation_finset_lem hS hM C hg' hsq d hd' (eq_of_derivation_finset_lem_3 hS hM C hg' hsq d hd')


theorem of_derivation_lem_54 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : AuxNs1802 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ auxDef_5698 D S.aux_sym_6643 u) : False := by
  have hB := fun σ E hE => lt_of_derivation_lem_122 hS σ E hE
  have hR := fun σ E hE hk => alg_hom_prod_eq_zero_of_derivation_lem hS σ E hE hk
  have hP := fun i j h d => le_of_derivation_lem_96 hS i j h d
  have hK := fun σ h0 h1 h3 => prod_le_of_derivation_lem_6 hS hz σ h0 h1 h3
  rcases lt_or_ge (aux_sym_2 D S.aux_sym_6643 u) (aux_sym_1578 D S.aux_sym_6643 S.δ0 u) with aux_sym_5952 | aux_sym_5952
  · exact of_derivation_alg_hom_lem_10 hS hI hz hB hR hP hK aux_sym_5952
  · exact of_derivation_alg_hom_lem_17 hS hI hz hB hR hP hK aux_sym_5952

theorem aux_lem_18366 (hL : Loc) : auxDef_3282 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb aux_sym_706 hf I hT hM hE i hi
  have hS : AuxNs1802 u S q0 q I := ⟨hL, hs, hb, aux_sym_706, hf, hT, hM, hE⟩
  have key : ∀ ρ : Perm (Fin 4), aux_sym_6 D S.aux_sym_6643 (u ∘ ρ) < aux_sym_2 D S.aux_sym_6643 u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := mem_of_derivation_lem_24 (of_derivation_lem_117 hS ρ) (by rwa [eq_of_valuation_derivation_lem_301]) (by simpa using h0)
    simpa using this
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_step_412 : aux_sym_6 D S.aux_sym_6643 (u ∘ τ) < aux_sym_2 D S.aux_sym_6643 u := hi
  have aux_sym_10234 : aux_sym_6 D S.aux_sym_6643 (u ∘ ⇑(τ * swap (0 : Fin 4) 1)) < aux_sym_2 D S.aux_sym_6643 u := by
    have e : u ∘ ⇑(τ * swap (0 : Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, eq_of_valuation_derivation_lem_272]
    exact h_step_412
  have hz2 : aux_sym_6 D S.aux_sym_6643 (u ∘ ⇑(τ * auxDef_9531)) < aux_sym_2 D S.aux_sym_6643 u := by
    have e : u ∘ ⇑(τ * auxDef_9531) = (u ∘ τ) ∘ auxDef_9531 := rfl
    rw [e, eq_of_valuation_derivation_lem_41]
    exact h_step_412
  have hz3 : aux_sym_6 D S.aux_sym_6643 (u ∘ ⇑(τ * auxDef_9531 * swap (0 : Fin 4) 1)) < aux_sym_2 D S.aux_sym_6643 u := by
    have e : u ∘ ⇑(τ * auxDef_9531 * swap (0 : Fin 4) 1) =
        (u ∘ ⇑(τ * auxDef_9531)) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, eq_of_valuation_derivation_lem_272]
    exact hz2
  have a := key τ h_step_412
  have b := key _ aux_sym_10234
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0 : auxDef_9531 0 = 2 := by decide
  have p1 : auxDef_9531 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem aux_lem_12976 (hL : Loc) : auxDef_2262 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb aux_sym_706 hf I hI hT hM hE
  by_contra hz
  exact of_derivation_lem_54 ⟨hL, hs, hb, aux_sym_706, hf, hT, hM, hE⟩ hI hz

end AuxNs2705

theorem AuxNs2705 : auxDef_13296 := by
  intro hL
  exact AuxNs2705.aux_lem_24034 (AuxNs2705.aux_lem_12976 hL) (AuxNs2705.aux_lem_18366 hL)

end aux_sym_5167.aux_sym_6426
