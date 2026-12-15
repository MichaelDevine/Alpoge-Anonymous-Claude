import Proofs.ArtinGalois.ArtinGaloisNs858AbelianHeightsExists

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} [H : CoreArithmeticNs104 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}
  {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

theorem artin_galois_ne_zero_lem_770 {k F : Type} [Field k] [Field F] [Algebra k F] {P : CoreArithmeticNs226 k F} {u : F} (h : P.nat_deg_exists_lem u = 1) :
    u ≠ 0 ∧ P.1 u = WithZero.exp (-1) ∧ P.1 u < 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [CoreArithmeticNs226.nat_deg_exists_lem] at h
  exact ⟨u0, by rw [P.sum_eq_zero_lem_206 u0, h], (P.val_lt_lem_2 u0).1 (by omega)⟩

theorem artin_galois_le_lem_2574 {k F : Type} [Field k] [Field F] [Algebra k F] {P : CoreArithmeticNs226 k F} {u x : F} (h : P.nat_deg_exists_lem u = 1)
    (hx : P.1 x < 1) : P.1 (x / u) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have := (P.val_lt_lem_2 x0).2 hx
  rw [map_div₀, P.sum_eq_zero_lem_206 x0, (artin_galois_ne_zero_lem_770 h).2.1, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem artin_galois_eq_lem_1988 (hx : x ∈ b.1.V) {a a' : W} (h : b.2.1 (b.1.zmodZmodDef (x - algebraMap K L a)) < 1)
    (h' : b.2.1 (b.1.zmodZmodDef (x - algebraMap K L a')) < 1) :
    b.1.zmodZmodDef (x - algebraMap K L a) = b.1.zmodZmodDef (x - algebraMap K L a') := by
  rw [artin_galois_eq_lem_8572 hx] at h h' ⊢
  rw [artin_galois_eq_lem_8572 hx, artin_galois_eq_lem_8752 _ h h']

theorem artin_galois_mem_lem_120 (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (hb' : b'.1 ∈ tot_deg_sum_prod_exists_lem W f) (e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f) (ne : b ≠ b') :
    b ∈ ν.N ∧ ∀ b'' : MatrixLinearNs118 L W, b''.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = b''.core_arithmetic_eq_lem_236 f → b'' = b ∨ b'' = b' :=
  (H.h.exact K L W H.rat f m Q ν).2.1 b b' hb hb' e ne

variable (f b z) in
structure SchemesCurvesNs6 (a : W) : Prop where
  on : b.1 ∈ tot_deg_sum_prod_exists_lem W f
  mem : z ∈ tendsto_eq_lem_112 W.toSubring f
  lt : b.ring.valuation (f - algebraMap K L a) < 1
  one : b.2.nat_deg_exists_lem (b.1.zmodZmodDef z) = 1
  two : ∀ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b' ≠ b → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f →
    b'.2.1 (b'.1.zmodZmodDef z) < b'.2.1 (b'.1.zmodZmodDef (f - algebraMap K L a)) ∧
      b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (f - algebraMap K L a)) = 1 ∧ b.2.nat_deg_exists_lem (b.1.zmodZmodDef (f - algebraMap K L a)) = 1
  unit : ∀ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b'.ring.valuation (f - algebraMap K L a) < 1 → b.core_arithmetic_eq_lem_236 f ≠ b'.core_arithmetic_eq_lem_236 f →
    b'.2.1 (b'.1.zmodZmodDef z - 1) < b'.2.1 (b'.1.zmodZmodDef (f - algebraMap K L a))

theorem convex_measure_eq_lem_4896 (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f → ∃ a ∈ W, b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (f - algebraMap K L a)) = 1) :
    ∃ z a, SchemesCurvesNs6 f z b a := by
  obtain ⟨a, ha⟩ := mvpoly_poly_eq_lem_198 hr
  have lt (b' : MatrixLinearNs118 L W) (e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f) := artin_galois_lt_lem_514 ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e
    (artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) hr (artin_galois_ne_zero_lem_744 a)) ha
  have hN' (b') (h : b' ∈ ν.N) (e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f) : b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (f - algebraMap K L a)) = 1 := by
    obtain ⟨a', m', h'⟩ := hN b' h e.symm
    rwa [artin_galois_eq_lem_1988 (ν.on b' h).1 (a' := ⟨a', m'⟩) (val_iff_lem_170.1 (lt b' e)).2 (artin_galois_ne_zero_lem_770 h').2.2]
  obtain ⟨z, hz, h⟩ := mvpoly_poly_ideal_eq_zero_lem_10 ν (abs_eq_zero_of_mvpoly_poly_lem_12 ν.tr a)
    (fun b' => if b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f then if b' = b then b'.2.u else 0 else 1)
    (fun b' => if b' = b then b'.2.1 b'.2.u else b'.2.1 (b'.1.zmodZmodDef (f - algebraMap K L a))) (fun b' h1 _ => by
      constructor
      · split_ifs <;> simp [(artin_galois_ne_zero_lem_778 _).le]
      · split_ifs <;> simp [artin_galois_ne_zero_lem_720, val_ne_zero_lem_12 h1]) fun b₁ _ b₂ _ _ e => by
      have z (b' : MatrixLinearNs118 L W) : b'.2.ev (if b' = b then b'.2.u else 0) = 0 := b'.2.mvpoly_poly_eq_lem_994 (by
        split_ifs <;> simp [artin_galois_ne_zero_lem_778])
      have o (b' : MatrixLinearNs118 L W) : b'.2.ev 1 = 1 := b'.2.mvpoly_poly_eq_lem_994 (by simp)
      rw [← e]
      by_cases c : b.core_arithmetic_eq_lem_236 f = b₁.core_arithmetic_eq_lem_236 f
      · rw [if_pos c, if_pos c, z, z]
      · rw [if_neg c, if_neg c, o, o]
  refine ⟨z, a, hb, hz, ha, ?_, fun b' h1 ne e => ⟨?_, hN' b' (artin_galois_mem_lem_120 ν h1 hb e.symm ne).1 e,
    hN' b (artin_galois_mem_lem_120 ν hb h1 e ne.symm).1 rfl⟩, fun b' h1 h2 ne => ?_⟩
  · have := h b ⟨hb, ha⟩ hb hr
    simp only [if_true] at this
    rw [CoreArithmeticNs226.nat_deg_exists_lem, b.2.1.map_eq_of_sub_lt this]
    exact b.2.artin_galois_ne_zero_lem_570.2.1
  · simpa [ne, e] using h b' ⟨h1, lt b' e⟩ h1 (artin_galois_mem_lem_850 (lt b' e))
  · have : b' ≠ b := fun c => ne (c ▸ rfl)
    simpa [ne, this] using h b' ⟨h1, h2⟩ h1 (artin_galois_mem_lem_850 h2)

variable {a : W} (c : SchemesCurvesNs6 f z b a)
include c

theorem SchemesCurvesNs6.matrix_linear_exists_lem : f ∈ b.ring := artin_galois_mem_lem_850 c.lt

theorem SchemesCurvesNs6.val_ne_lem_2 : b.ring.valuation z < 1 := val_iff_lem_170.2 ⟨by
  by_contra h; exact (artin_galois_ne_zero_lem_770 c.one).1 (b.1.core_arithmetic_eq_zero_lem_330 h), (artin_galois_ne_zero_lem_770 c.one).2.2⟩

theorem SchemesCurvesNs6.unit' (h1 : b'.1 ∈ tot_deg_sum_prod_exists_lem W f) (h2 : b'.ring.valuation (f - algebraMap K L a) < 1)
    (ne : b.core_arithmetic_eq_lem_236 f ≠ b'.core_arithmetic_eq_lem_236 f) : b'.2.1 (b'.1.zmodZmodDef z) = 1 := by
  simpa using b'.2.1.map_eq_of_sub_lt (x := 1) (by simpa using (c.unit b' h1 h2 ne).trans (val_iff_lem_170.1 h2).2)

include ν

theorem SchemesCurvesNs6.flat (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) : ∃ (c₀ c₁ : W) (x' : L),
    x = algebraMap K L c₀ + (f - algebraMap K L a) * algebraMap K L c₁ + x' ∧ b.ring.valuation x' < 1 ∧
      ∀ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b' ≠ b → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f →
        b'.2.1 (b'.1.zmodZmodDef x') < b'.2.1 (b'.1.zmodZmodDef (f - algebraMap K L a)) := by
  have hl := artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem
  obtain ⟨c₀, h₀⟩ := mvpoly_poly_eq_lem_198 (log_height_finrank_log_le_lem ν.tr (artin_galois_eq_lem_3492 b) (hl hx))
  have m₀ := sub_mem hx (core_arithmetic_mem_lem_386 (R := W.toSubring) c₀.2)
  by_cases h : ∃ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f ∧ b' ≠ b ∧ b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f
  · obtain ⟨b', h1, ne, e⟩ := h
    have o := (c.two b' h1 ne e).2.1
    have l := val_iff_lem_170.1 (artin_galois_lt_lem_514 ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e (hl m₀) h₀)
    have mt := val_iff_lem_46 ν.tr h1 (artin_galois_ne_zero_lem_744 a)
    obtain ⟨c₁, e₁⟩ := residue_surjective
      (b'.2.ev (b'.1.zmodZmodDef (x - algebraMap K L c₀) / b'.1.zmodZmodDef (f - algebraMap K L a)))
    have m₁ := (b'.1.above _).2 c₁.2
    refine ⟨c₀, c₁, x - algebraMap K L c₀ - (f - algebraMap K L a) * algebraMap K L c₁, by ring, ?_,
      fun b'' h2 ne' e' => ?_⟩
    · refine b.ring.valuation.map_sub_lt h₀ ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le c.lt (val_iff_lem.2 ((artin_galois_eq_lem_3492 b _).2 c₁.2))
    · obtain rfl := ((artin_galois_mem_lem_120 ν c.on h1 e ne.symm).2 b'' h2 e').resolve_left ne'
      have := b''.2.schemes_curves_le_lem_178 (artin_galois_le_lem_2574 o l.2)
      rw [← e₁, div_sub' (artin_galois_ne_zero_lem_770 o).1, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using (artin_galois_ne_zero_lem_770 o).1)] at this
      rwa [b''.1.core_arithmetic_eq_lem_7778 l.1 (mul_mem mt m₁), b''.1.zmod_le_lem_74 mt m₁, b''.1.val_iff_lem_208]
  · exact ⟨c₀, 0, _, by simp, h₀, fun b' h1 h2 h3 => (h ⟨b', h1, h2, h3⟩).elim⟩

theorem SchemesCurvesNs6.split (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) : ∃ c₀ μ : W, W.valuation (μ : K) < 1 ∧ ∃ u ∈ tendsto_eq_lem_112 W.toSubring f,
    ∃ v ∈ tendsto_eq_lem_112 W.toSubring f, ∃ r ∈ tendsto_eq_lem_112 W.toSubring f,
      x = algebraMap K L c₀ + ((f - algebraMap K L a) * u + z * v + algebraMap K L μ * r) := by
  obtain ⟨c₀, c₁, x', e, h1, h2⟩ := c.flat ν hx
  have ht := artin_galois_ne_zero_lem_744 (f := f) a
  have hx' : x' ∈ tendsto_eq_lem_112 W.toSubring f := by
    have := sub_mem hx (add_mem (core_arithmetic_mem_lem_386 (R := W.toSubring) c₀.2) (mul_mem ht (core_arithmetic_mem_lem_386 c₁.2)))
    rwa [e, add_sub_cancel_left] at this
  have r₀ := artin_galois_le_lem_2574 c.one (val_iff_lem_170.1 h1).2
  set α : ∀ b' : MatrixLinearNs118 L W, b'.1.PolynomialRingsStruct14 := fun b' => if b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f ∧ b' ≠ b then
    algebraMap _ _ (b.2.ev (b.1.zmodZmodDef x' / b.1.zmodZmodDef z)) else if b'.ring.valuation (f - algebraMap K L a) < 1 then
      b'.1.zmodZmodDef x' / b'.1.zmodZmodDef z else 0 with hα
  obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := mvpoly_poly_ideal_eq_zero_lem_10 ν (abs_eq_zero_of_mvpoly_poly_lem_12 ν.tr a) α (fun b' => b'.2.1 (b'.1.zmodZmodDef (f - algebraMap K L a)))
    (fun b' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => ⟨by
      simp only [hα]
      split_ifs with core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
      · exact abs_le_lem_1042 _ _
      · by_cases e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f
        · obtain rfl : b' = b := by simpa [e] using core_arithmetic_le_lem_4728
          exact r₀
        · rw [map_div₀, c.unit' linear_recurrence_eq_lem_486 core_arithmetic_le_lem_2850 e, div_one]; exact artin_galois_le_lem_3622 ν.tr linear_recurrence_eq_lem_500 hx'
      · simp, by simp [val_ne_zero_lem_12 linear_recurrence_eq_lem_486]⟩) fun b₁ n₁ b₂ n₂ k e => by
      by_cases i : b.core_arithmetic_eq_lem_236 f = b₁.core_arithmetic_eq_lem_236 f
      · have (b' : MatrixLinearNs118 L W) (i : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f) : b'.2.ev (α b') = b.2.ev (b.1.zmodZmodDef x' / b.1.zmodZmodDef z) := by
          rcases eq_or_ne b' b with rfl | ne
          · simp [hα, c.lt]
          · exact b'.2.mvpoly_poly_eq_lem_994 (by simp [hα, i, ne])
        rw [this _ i, this _ (i.trans e)]
      · have i' : ¬ b.core_arithmetic_eq_lem_236 f = b₂.core_arithmetic_eq_lem_236 f := e ▸ i
        have l := artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b₁) k ht
        simp only [hα, i, i', false_and, if_false]
        by_cases j : b₁.ring.valuation (f - algebraMap K L a) < 1
        · rw [if_pos j, if_pos (artin_galois_lt_lem_514 ν.tr (artin_galois_eq_lem_3492 b₁) (artin_galois_eq_lem_3492 b₂) e l j)]
          exact matrix_linear_ne_zero_of_val_lem ν.tr k e hx' c.mem (c.unit' (ν.on _ n₁) j i)
        · rw [if_neg j, if_neg fun j' => j (artin_galois_lt_lem_514 ν.tr (artin_galois_eq_lem_3492 b₂) (artin_galois_eq_lem_3492 b₁) e.symm
            (show _ ∈ b₂.core_arithmetic_eq_lem_236 f from e ▸ l) j'), (b₁.2.artin_galois_iff_lem_356 (by simp)).2 (by simp),
            (b₂.2.artin_galois_iff_lem_356 (by simp)).2 (by simp)]
  obtain ⟨u, hu, μ, hμ, r, hr, e'⟩ := WittSubspaceNs356 ν a (sub_mem hx' (mul_mem c.mem core_arithmetic_eq_lem_15176)) fun b' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => by
    have k := artin_galois_mem_lem_850 linear_recurrence_eq_lem_500
    have := h b' ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ linear_recurrence_eq_lem_486 k
    rw [b'.1.core_arithmetic_eq_lem_7778 (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 hx') (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 (mul_mem c.mem core_arithmetic_eq_lem_15176)),
      b'.1.zmod_le_lem_74 (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 c.mem) (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 core_arithmetic_eq_lem_15176)]
    by_cases i : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f ∧ b' ≠ b
    · refine b'.2.1.map_sub_lt (h2 b' linear_recurrence_eq_lem_486 i.2 i.1) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' (artin_galois_le_lem_3622 ν.tr k core_arithmetic_eq_lem_15176)).trans_lt (c.two b' linear_recurrence_eq_lem_486 i.2 i.1).1
    · simp only [hα, i, linear_recurrence_eq_lem_500, if_true, if_false] at this
      have z0 : b'.1.zmodZmodDef z ≠ 0 := by
        by_cases e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f
        · obtain rfl : b' = b := by simpa [e] using i
          exact (artin_galois_ne_zero_lem_770 c.one).1
        · exact fun z0 => by simpa [z0] using c.unit' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 e
      rw [b'.2.1.map_sub_swap, ← mul_div_cancel₀ (b'.1.zmodZmodDef x') z0, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (artin_galois_le_lem_3622 ν.tr k c.mem)).trans_lt this
  exact ⟨c₀, μ, hμ, u + algebraMap K L c₁, add_mem hu (core_arithmetic_mem_lem_386 c₁.2), v, core_arithmetic_eq_lem_15176, r, hr, by
    linear_combination e + e'⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
