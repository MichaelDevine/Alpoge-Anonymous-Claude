import Proofs.IntermediateField.IntermediateFieldPolyFinrankLt

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2047
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} [H : aux_sym_190 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}
  {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

theorem exp_ne_zero_lem_3 {k F : Type} [Field k] [Field F] [Algebra k F] {P : aux_sym_360 k F} {u : F} (h : P.aux_sym_61 u = 1) :
    u ≠ 0 ∧ P.1 u = WithZero.exp (-1) ∧ P.1 u < 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [aux_sym_360.aux_sym_61] at h
  exact ⟨u0, by rw [P.aux_eq_lem_12141 u0, h], (P.aux_lem_281 u0).1 (by omega)⟩

theorem aux_le_lem_7222 {k F : Type} [Field k] [Field F] [Algebra k F] {P : aux_sym_360 k F} {u x : F} (h : P.aux_sym_61 u = 1)
    (hx : P.1 x < 1) : P.1 (x / u) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have := (P.aux_lem_281 x0).2 hx
  rw [map_div₀, P.aux_eq_lem_12141 x0, (exp_ne_zero_lem_3 h).2.1, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem alg_hom_eq_lem_81 (hx : x ∈ b.1.V) {a a' : W} (h : b.2.1 (b.1.aux_sym_27 (x - algebraMap K L a)) < 1)
    (h' : b.2.1 (b.1.aux_sym_27 (x - algebraMap K L a')) < 1) :
    b.1.aux_sym_27 (x - algebraMap K L a) = b.1.aux_sym_27 (x - algebraMap K L a') := by
  rw [alg_hom_eq_lem_328 hx] at h h' ⊢
  rw [alg_hom_eq_lem_328 hx, eq_of_alg_hom_lem_251 _ h h']

theorem aux_sym_1077 (hb : b.1 ∈ aux_decl_481 W f) (hb' : b'.1 ∈ aux_decl_481 W f) (e : b.aux_decl_367 f = b'.aux_decl_367 f) (ne : b ≠ b') :
    b ∈ ν.N ∧ ∀ b'' : AuxNs364 L W, b''.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = b''.aux_decl_367 f → b'' = b ∨ b'' = b' :=
  (H.h.exact K L W H.rat f m Q ν).2.1 b b' hb hb' e ne

variable (f b z) in
structure AuxStruct9 (a : W) : Prop where
  on : b.1 ∈ aux_decl_481 W f
  mem : z ∈ aux_sym_2147 W.toSubring f
  lt : b.ring.valuation (f - algebraMap K L a) < 1
  one : b.2.aux_sym_61 (b.1.aux_sym_27 z) = 1
  two : ∀ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f → b' ≠ b → b.aux_decl_367 f = b'.aux_decl_367 f →
    b'.2.1 (b'.1.aux_sym_27 z) < b'.2.1 (b'.1.aux_sym_27 (f - algebraMap K L a)) ∧
      b'.2.aux_sym_61 (b'.1.aux_sym_27 (f - algebraMap K L a)) = 1 ∧ b.2.aux_sym_61 (b.1.aux_sym_27 (f - algebraMap K L a)) = 1
  unit : ∀ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f → b'.ring.valuation (f - algebraMap K L a) < 1 → b.aux_decl_367 f ≠ b'.aux_decl_367 f →
    b'.2.1 (b'.1.aux_sym_27 z - 1) < b'.2.1 (b'.1.aux_sym_27 (f - algebraMap K L a))

theorem aux_sym_7249 (hb : b.1 ∈ aux_decl_481 W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.aux_decl_367 f = b.aux_decl_367 f → ∃ a ∈ W, b'.2.aux_sym_61 (b'.1.aux_sym_27 (f - algebraMap K L a)) = 1) :
    ∃ z a, AuxStruct9 f z b a := by
  obtain ⟨a, ha⟩ := alg_hom_lem_17 hr
  have lt (b' : AuxNs364 L W) (e : b.aux_decl_367 f = b'.aux_decl_367 f) := aux_lt_lem_761 ν.tr (aux_lem_11360 b) (aux_lem_11360 b') e
    (aux_le_lem_583 ν.tr (aux_lem_11360 b) hr (alg_hom_mem_lem_58 a)) ha
  have hN' (b') (h : b' ∈ ν.N) (e : b.aux_decl_367 f = b'.aux_decl_367 f) : b'.2.aux_sym_61 (b'.1.aux_sym_27 (f - algebraMap K L a)) = 1 := by
    obtain ⟨a', m', h'⟩ := hN b' h e.symm
    rwa [alg_hom_eq_lem_81 (ν.on b' h).1 (a' := ⟨a', m'⟩) (aux_iff_lem_666.1 (lt b' e)).2 (exp_ne_zero_lem_3 h').2.2]
  obtain ⟨z, hz, h⟩ := aux_sym_3864 ν (aux_lem_7396 ν.tr a)
    (fun b' => if b.aux_decl_367 f = b'.aux_decl_367 f then if b' = b then b'.2.u else 0 else 1)
    (fun b' => if b' = b then b'.2.1 b'.2.u else b'.2.1 (b'.1.aux_sym_27 (f - algebraMap K L a))) (fun b' h1 _ => by
      constructor
      · split_ifs <;> simp [(aux_lt_lem_1171 _).le]
      · split_ifs <;> simp [aux_ne_zero_lem_946, alg_hom_ne_zero_lem_5 h1]) fun b₁ _ b₂ _ _ e => by
      have z (b' : AuxNs364 L W) : b'.2.ev (if b' = b then b'.2.u else 0) = 0 := b'.2.aux_sym_4299 (by
        split_ifs <;> simp [aux_lt_lem_1171])
      have o (b' : AuxNs364 L W) : b'.2.ev 1 = 1 := b'.2.aux_sym_4299 (by simp)
      rw [← e]
      by_cases c : b.aux_decl_367 f = b₁.aux_decl_367 f
      · rw [if_pos c, if_pos c, z, z]
      · rw [if_neg c, if_neg c, o, o]
  refine ⟨z, a, hb, hz, ha, ?_, fun b' h1 ne e => ⟨?_, hN' b' (aux_sym_1077 ν h1 hb e.symm ne).1 e,
    hN' b (aux_sym_1077 ν hb h1 e ne.symm).1 rfl⟩, fun b' h1 h2 ne => ?_⟩
  · have := h b ⟨hb, ha⟩ hb hr
    simp only [if_true] at this
    rw [aux_sym_360.aux_sym_61, b.2.1.map_eq_of_sub_lt this]
    exact b.2.exp_ne_zero_lem_2.2.1
  · simpa [ne, e] using h b' ⟨h1, lt b' e⟩ h1 (aux_mem_lem_1699 (lt b' e))
  · have : b' ≠ b := fun c => ne (c ▸ rfl)
    simpa [ne, this] using h b' ⟨h1, h2⟩ h1 (aux_mem_lem_1699 h2)

variable {a : W} (c : AuxStruct9 f z b a)
include c

theorem AuxStruct9.aux_sym_53 : f ∈ b.ring := aux_mem_lem_1699 c.lt

theorem AuxStruct9.aux_lt_lem_628 : b.ring.valuation z < 1 := aux_iff_lem_666.2 ⟨by
  by_contra h; exact (exp_ne_zero_lem_3 c.one).1 (b.1.aux_eq_zero_lem_648 h), (exp_ne_zero_lem_3 c.one).2.2⟩

theorem AuxStruct9.unit' (h1 : b'.1 ∈ aux_decl_481 W f) (h2 : b'.ring.valuation (f - algebraMap K L a) < 1)
    (ne : b.aux_decl_367 f ≠ b'.aux_decl_367 f) : b'.2.1 (b'.1.aux_sym_27 z) = 1 := by
  simpa using b'.2.1.map_eq_of_sub_lt (x := 1) (by simpa using (c.unit b' h1 h2 ne).trans (aux_iff_lem_666.1 h2).2)

include ν

theorem AuxStruct9.flat (hx : x ∈ aux_sym_2147 W.toSubring f) : ∃ (c₀ c₁ : W) (x' : L),
    x = algebraMap K L c₀ + (f - algebraMap K L a) * algebraMap K L c₁ + x' ∧ b.ring.valuation x' < 1 ∧
      ∀ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f → b' ≠ b → b.aux_decl_367 f = b'.aux_decl_367 f →
        b'.2.1 (b'.1.aux_sym_27 x') < b'.2.1 (b'.1.aux_sym_27 (f - algebraMap K L a)) := by
  have hl := aux_le_lem_583 ν.tr (aux_lem_11360 b) c.aux_sym_53
  obtain ⟨c₀, h₀⟩ := alg_hom_lem_17 (aux_lem_1651 ν.tr (aux_lem_11360 b) (hl hx))
  have m₀ := sub_mem hx (alg_hom_mem_lem_15 (R := W.toSubring) c₀.2)
  by_cases h : ∃ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f ∧ b' ≠ b ∧ b.aux_decl_367 f = b'.aux_decl_367 f
  · obtain ⟨b', h1, ne, e⟩ := h
    have o := (c.two b' h1 ne e).2.1
    have l := aux_iff_lem_666.1 (aux_lt_lem_761 ν.tr (aux_lem_11360 b) (aux_lem_11360 b') e (hl m₀) h₀)
    have mt := aux_lem_2089 ν.tr h1 (alg_hom_mem_lem_58 a)
    obtain ⟨c₁, e₁⟩ := residue_surjective
      (b'.2.ev (b'.1.aux_sym_27 (x - algebraMap K L c₀) / b'.1.aux_sym_27 (f - algebraMap K L a)))
    have m₁ := (b'.1.above _).2 c₁.2
    refine ⟨c₀, c₁, x - algebraMap K L c₀ - (f - algebraMap K L a) * algebraMap K L c₁, by ring, ?_,
      fun b'' h2 ne' e' => ?_⟩
    · refine b.ring.valuation.map_sub_lt h₀ ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le c.lt (aux_sym_85.2 ((aux_lem_11360 b _).2 c₁.2))
    · obtain rfl := ((aux_sym_1077 ν c.on h1 e ne.symm).2 b'' h2 e').resolve_left ne'
      have := b''.2.aux_lem_12156 (aux_le_lem_7222 o l.2)
      rw [← e₁, div_sub' (exp_ne_zero_lem_3 o).1, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using (exp_ne_zero_lem_3 o).1)] at this
      rwa [b''.1.aux_eq_lem_5028 l.1 (mul_mem mt m₁), b''.1.aux_sym_6601 mt m₁, b''.1.aux_sym_4371]
  · exact ⟨c₀, 0, _, by simp, h₀, fun b' h1 h2 h3 => (h ⟨b', h1, h2, h3⟩).elim⟩

theorem AuxStruct9.split (hx : x ∈ aux_sym_2147 W.toSubring f) : ∃ c₀ μ : W, W.valuation (μ : K) < 1 ∧ ∃ u ∈ aux_sym_2147 W.toSubring f,
    ∃ v ∈ aux_sym_2147 W.toSubring f, ∃ r ∈ aux_sym_2147 W.toSubring f,
      x = algebraMap K L c₀ + ((f - algebraMap K L a) * u + z * v + algebraMap K L μ * r) := by
  obtain ⟨c₀, c₁, x', e, h1, h2⟩ := c.flat ν hx
  have ht := alg_hom_mem_lem_58 (f := f) a
  have hx' : x' ∈ aux_sym_2147 W.toSubring f := by
    have := sub_mem hx (add_mem (alg_hom_mem_lem_15 (R := W.toSubring) c₀.2) (mul_mem ht (alg_hom_mem_lem_15 c₁.2)))
    rwa [e, add_sub_cancel_left] at this
  have r₀ := aux_le_lem_7222 c.one (aux_iff_lem_666.1 h1).2
  set α : ∀ b' : AuxNs364 L W, b'.1.auxDef_206 := fun b' => if b.aux_decl_367 f = b'.aux_decl_367 f ∧ b' ≠ b then
    algebraMap _ _ (b.2.ev (b.1.aux_sym_27 x' / b.1.aux_sym_27 z)) else if b'.ring.valuation (f - algebraMap K L a) < 1 then
      b'.1.aux_sym_27 x' / b'.1.aux_sym_27 z else 0 with hα
  obtain ⟨v, aux_sym_6589, h⟩ := aux_sym_3864 ν (aux_lem_7396 ν.tr a) α (fun b' => b'.2.1 (b'.1.aux_sym_27 (f - algebraMap K L a)))
    (fun b' aux_sym_5336 aux_sym_5555 => ⟨by
      simp only [hα]
      split_ifs with aux_sym_7635 aux_sym_4725
      · exact alg_hom_le_lem_19 _ _
      · by_cases e : b.aux_decl_367 f = b'.aux_decl_367 f
        · obtain rfl : b' = b := by simpa [e] using aux_sym_7635
          exact r₀
        · rw [map_div₀, c.unit' aux_sym_5336 aux_sym_4725 e, div_one]; exact aux_le_lem_10284 ν.tr aux_sym_5555 hx'
      · simp, by simp [alg_hom_ne_zero_lem_5 aux_sym_5336]⟩) fun b₁ n₁ b₂ n₂ k e => by
      by_cases i : b.aux_decl_367 f = b₁.aux_decl_367 f
      · have (b' : AuxNs364 L W) (i : b.aux_decl_367 f = b'.aux_decl_367 f) : b'.2.ev (α b') = b.2.ev (b.1.aux_sym_27 x' / b.1.aux_sym_27 z) := by
          rcases eq_or_ne b' b with rfl | ne
          · simp [hα, c.lt]
          · exact b'.2.aux_sym_4299 (by simp [hα, i, ne])
        rw [this _ i, this _ (i.trans e)]
      · have i' : ¬ b.aux_decl_367 f = b₂.aux_decl_367 f := e ▸ i
        have l := aux_le_lem_583 ν.tr (aux_lem_11360 b₁) k ht
        simp only [hα, i, i', false_and, if_false]
        by_cases j : b₁.ring.valuation (f - algebraMap K L a) < 1
        · rw [if_pos j, if_pos (aux_lt_lem_761 ν.tr (aux_lem_11360 b₁) (aux_lem_11360 b₂) e l j)]
          exact aux_lem_4192 ν.tr k e hx' c.mem (c.unit' (ν.on _ n₁) j i)
        · rw [if_neg j, if_neg fun j' => j (aux_lt_lem_761 ν.tr (aux_lem_11360 b₂) (aux_lem_11360 b₁) e.symm
            (show _ ∈ b₂.aux_decl_367 f from e ▸ l) j'), (b₁.2.aux_iff_lem_914 (by simp)).2 (by simp),
            (b₂.2.aux_iff_lem_914 (by simp)).2 (by simp)]
  obtain ⟨u, hu, μ, hμ, r, hr, e'⟩ := aux_sym_3186 ν a (sub_mem hx' (mul_mem c.mem aux_sym_6589)) fun b' aux_sym_5336 aux_sym_5555 => by
    have k := aux_mem_lem_1699 aux_sym_5555
    have := h b' ⟨aux_sym_5336, aux_sym_5555⟩ aux_sym_5336 k
    rw [b'.1.aux_eq_lem_5028 (aux_lem_2089 ν.tr aux_sym_5336 hx') (aux_lem_2089 ν.tr aux_sym_5336 (mul_mem c.mem aux_sym_6589)),
      b'.1.aux_sym_6601 (aux_lem_2089 ν.tr aux_sym_5336 c.mem) (aux_lem_2089 ν.tr aux_sym_5336 aux_sym_6589)]
    by_cases i : b.aux_decl_367 f = b'.aux_decl_367 f ∧ b' ≠ b
    · refine b'.2.1.map_sub_lt (h2 b' aux_sym_5336 i.2 i.1) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' (aux_le_lem_10284 ν.tr k aux_sym_6589)).trans_lt (c.two b' aux_sym_5336 i.2 i.1).1
    · simp only [hα, i, aux_sym_5555, if_true, if_false] at this
      have z0 : b'.1.aux_sym_27 z ≠ 0 := by
        by_cases e : b.aux_decl_367 f = b'.aux_decl_367 f
        · obtain rfl : b' = b := by simpa [e] using i
          exact (exp_ne_zero_lem_3 c.one).1
        · exact fun z0 => by simpa [z0] using c.unit' aux_sym_5336 aux_sym_5555 e
      rw [b'.2.1.map_sub_swap, ← mul_div_cancel₀ (b'.1.aux_sym_27 x') z0, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (aux_le_lem_10284 ν.tr k c.mem)).trans_lt this
  exact ⟨c₀, μ, hμ, u + algebraMap K L c₁, add_mem hu (alg_hom_mem_lem_15 c₁.2), v, aux_sym_6589, r, hr, by
    linear_combination e + e'⟩

end aux_sym_5167.AuxNs99.AuxNs2047
