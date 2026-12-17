import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs2768

theorem aux_eq_lem_10656 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [aux_sym_6360, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem aux_eq_lem_2500 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [aux_sym_9748, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem aux_lem_10854 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, aux_eq_lem_10656, aux_eq_lem_10656, aux_eq_lem_10656, toAdd_mul]
  rfl

theorem aux_eq_lem_503 {x : Γ} (hx : x ≠ 0) : aux_sym_6360 x⁻¹ = -aux_sym_6360 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, aux_eq_lem_10656, aux_eq_lem_10656, toAdd_inv]
  rfl

theorem aux_lt_lem_1332 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [aux_eq_lem_10656, aux_eq_lem_10656] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem aux_sym_6850 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (aux_lt_lem_1332 hx (not_le.mp c)))

theorem aux_eq_lem_5446 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (max x y) = max (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (aux_sym_6850 hx h)]
  · rw [max_eq_left h, max_eq_left (aux_sym_6850 hy h)]

theorem aux_iff_lem_28 {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def AuxNs2139 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ aux_sym_6360 x = aux_sym_6360 y

theorem AuxNs2139.aux_sym_169 (x : Γ) : AuxNs2139 x x := ⟨Iff.rfl, rfl⟩

theorem AuxNs2139.symm {x y : Γ} (h : AuxNs2139 x y) : AuxNs2139 y x := ⟨h.1.symm, h.2.symm⟩

theorem AuxNs2139.trans {x y z : Γ} (h : AuxNs2139 x y) (h' : AuxNs2139 y z) : AuxNs2139 x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem AuxNs2139.mul {x y x' y' : Γ} (h : AuxNs2139 x x') (h' : AuxNs2139 y y') : AuxNs2139 (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [aux_lem_10854 hx hy, aux_lem_10854 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem AuxNs2139.aux_decl_130 {x x' : Γ} (h : AuxNs2139 x x') : AuxNs2139 x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [aux_eq_lem_503 hx, aux_eq_lem_503 (mt h.1.mpr hx), h.2]

theorem AuxNs2139.aux_decl_448 {x y x' y' : Γ} (h : AuxNs2139 x x') (h' : AuxNs2139 y y') : AuxNs2139 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.aux_decl_130

theorem AuxNs2139.pow {x x' : Γ} (h : AuxNs2139 x x') (n : ℕ) : AuxNs2139 (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact AuxNs2139.aux_sym_169 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem AuxNs2139.max {x y x' y' : Γ} (h : AuxNs2139 x x') (h' : AuxNs2139 y y') : AuxNs2139 (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [aux_iff_lem_28, aux_iff_lem_28, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [aux_eq_lem_5446 hx hy, aux_eq_lem_5446 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem AuxNs2139.aux_decl_213 {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, AuxNs2139 (f i) (g i)) :
    AuxNs2139 (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact AuxNs2139.aux_sym_169 _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem aux_eq_lem_8565 {x y c : Γ} (h : AuxNs2139 x y) : aux_sym_6360 (max x c) = aux_sym_6360 (max y c) := by
  have := (h.max (AuxNs2139.aux_sym_169 c)).2
  exact this

theorem of_derivation_lem_49 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) : AuxNs2139 (S.w d g) (S.aux_sym_6643 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem aux_eq_lem_3879 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : aux_sym_6360 x = aux_sym_6360 y) (h2 : aux_sym_9748 x = aux_sym_9748 y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [aux_eq_lem_10656, aux_eq_lem_10656] at h1
  rw [aux_eq_lem_2500, aux_eq_lem_2500, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem eq_of_derivation_lem_201 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine aux_eq_lem_3879 (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.aux_sym_4058]
  have := S.const d 2
  rwa [map_ofNat] at this

end AuxNs2768

namespace AuxNs2768

theorem aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, aux_eq_lem_2500, aux_eq_lem_2500, aux_eq_lem_2500, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem aux_eq_lem_4225 {x : Γ} (hx : x ≠ 0) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, aux_eq_lem_2500, aux_eq_lem_2500, toAdd_inv]
  rfl

theorem aux_lt_lem_586 {x y : Γ} (hx : x ≠ 0) (h0x : aux_sym_9748 x = 0) (h_step_15993 : aux_sym_9748 y = 0) (h : x < y) :
    aux_sym_6360 x < aux_sym_6360 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (aux_sym_6850 hx h.le) with h' | h'
  · exact h'
  · exact absurd (aux_eq_lem_3879 hx hy h' (h0x.trans h_step_15993.symm)) h.ne

theorem aux_lt_lem_1325 {x y x' y' : Γ} (hx : AuxNs2139 x x') (hy : AuxNs2139 y y') (hy0 : y ≠ 0)
    (h : aux_sym_6360 x < aux_sym_6360 y) : x' < y' :=
  aux_lt_lem_1332 (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, AuxNs2139 (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem aux_lem_1613 : AuxNs2139 (aux_sym_4 w a) (aux_sym_4 w' a) := AuxNs2139.aux_decl_213 _ fun i _ => hw (a i)

theorem aux_lem_17623 : AuxNs2139 (aux_sym_2 D w a) (aux_sym_2 D w' a) :=
  (AuxNs2139.aux_decl_213 _ fun _ _ => hw _).aux_decl_448 ((aux_lem_1613 hw a).pow 2)

theorem aux_lem_26342 : AuxNs2139 (aux_sym_6 D w a) (aux_sym_6 D w' a) :=
  ((hw _).max (hw _)).aux_decl_448 ((aux_lem_1613 hw a).pow 2)

theorem aux_lem_30392 : AuxNs2139 (aux_sym_43 w a) (aux_sym_43 w' a) := by
  unfold aux_sym_43
  refine AuxNs2139.aux_decl_448 ?_ (aux_lem_1613 hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have h_step_44587 := h1.1.mp e1
      rw [e1, h_step_44587, min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have h_step_21217 := h2.1.mp e2
      rw [e2, h_step_21217, min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have aux_sym_6544 := mt h2.1.mpr e2
    rcases lt_trichotomy (aux_sym_6360 (max (w (a 0)) (w (a 1)))) (aux_sym_6360 (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (aux_lt_lem_1332 e2 l).le,
        min_eq_left (aux_lt_lem_1325 h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (aux_lt_lem_1332 e1 l).le,
        min_eq_right (aux_lt_lem_1325 h2 h1 e1 l).le, h2.2]

theorem aux_lem_31672 : AuxNs2139 (aux_sym w a) (aux_sym w' a) := ((hw _).max (hw _)).aux_decl_448 (aux_lem_1613 hw a)

theorem aux_lem_15782 : AuxNs2139 (aux_sym_5 w a) (aux_sym_5 w' a) := (hw _).aux_decl_448 ((aux_lem_1613 hw a).pow 8)

theorem aux_lem_10847 : AuxNs2139 (aux_sym_2030 D w a) (aux_sym_2030 D w' a) := (hw _).aux_decl_448 ((aux_lem_1613 hw a).pow 2)

theorem aux_lem_31855 (k : Fin 4) : AuxNs2139 (aux_sym_6281 D w δ a k) (aux_sym_6281 D w' δ a k) :=
  (hw _).aux_decl_448 ((aux_lem_1613 hw a).pow 3)

theorem aux_lem_8196 : AuxNs2139 (aux_sym_9735 D w δ a) (aux_sym_9735 D w' δ a) := AuxNs2139.aux_decl_213 _ fun k _ => aux_lem_31855 D hw δ a k

theorem aux_lem_29697 : AuxNs2139 (aux_sym_7 D w a) (aux_sym_7 D w' a) :=
  (((aux_lem_17623 D hw a).pow 4).mul ((aux_lem_15782 hw a).pow 2)).aux_decl_448
    (((aux_lem_31672 hw a).pow 4).mul ((aux_lem_15782 hw a).max ((hw 4).mul ((aux_lem_31672 hw a).pow 8))))

end
end AuxNs2768

namespace AuxNs2768

def aux_decl_607 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  aux_sym_2658 D w δ b ≤ (w 2 * (aux_sym w b * aux_sym_2 D w b) ^ 2) ^ 2

theorem eq_of_valuation_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    auxDef_5415 D w δ b = if aux_decl_607 D w δ b then aux_sym_6 D w b * aux_sym_2 D w b else finsetDef_69 D w δ b := by
  unfold auxDef_5415; exact if_congr Iff.rfl rfl rfl

theorem aux_eq_lem_4310 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : aux_sym_78 a ζ (0, false) = a := by
  simp [aux_sym_78, aux_sym_389, aux_sym_425]

theorem aux_eq_lem_5362 {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    aux_sym_648 b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem aux_eq_lem_8700 (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem eq_of_valuation_lem_456 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [aux_eq_lem_5362]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (aux_sym_648 b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [aux_eq_lem_5362, aux_eq_lem_8700] at this
    exact this

theorem of_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    aux_sym_68 D (aux_sym_648 b) i j =
      aux_sym_68 D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [aux_sym_68, aux_eq_lem_5362]

theorem eq_of_valuation_derivation_lem_128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_2 D w (aux_sym_648 b) = aux_sym_2 D w b := by
  unfold aux_sym_2
  rw [eq_of_valuation_lem_456]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [of_derivation_lem_3]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [of_derivation_lem_3, aux_eq_lem_8700] at this
    exact this

theorem eq_of_valuation_derivation_lem_142 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_6 D w (aux_sym_648 b) = aux_sym_6 D w b := by
  unfold aux_sym_6
  rw [eq_of_valuation_lem_456, show aux_sym_68 D (aux_sym_648 b) 0 1 = aux_sym_68 D b 2 3 from rfl,
    show aux_sym_68 D (aux_sym_648 b) 2 3 = aux_sym_68 D b 0 1 from rfl, max_comm]

theorem eq_of_valuation_derivation_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    aux_sym_6 D w (aux_sym_389 s b) * aux_sym_2 D w (aux_sym_389 s b) = aux_sym_6 D w b * aux_sym_2 D w b := by
  cases s
  · rfl
  · show aux_sym_6 D w (aux_sym_648 b) * aux_sym_2 D w (aux_sym_648 b) = _
    rw [eq_of_valuation_derivation_lem_142, eq_of_valuation_derivation_lem_128]

theorem of_derivation_lem_42 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    AuxNs2139 (aux_sym_6 D (S.w d) (aux_sym_78 a ζ (i, s)) * aux_sym_2 D (S.w d) (aux_sym_78 a ζ (i, s)))
      (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a ζ (i, s0)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i, s0))) := by
  unfold aux_sym_78
  rw [eq_of_valuation_derivation_lem_88, eq_of_valuation_derivation_lem_88]
  exact (aux_lem_26342 D (of_derivation_lem_49 S d) _).mul (aux_lem_17623 D (of_derivation_lem_49 S d) _)

theorem aux_eq_lem_4466 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    aux_sym_634 k (aux_sym_648 b) = aux_sym_634 (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem aux_eq_lem_3666 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    aux_sym_634 k b = aux_sym_634 (k + 2) (aux_sym_648 b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem eq_of_valuation_derivation_lem_137 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    finsetDef_69 D w δ (aux_sym_78 a ζ (i, s)) = finsetDef_69 D w δ (aux_sym_78 a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => aux_sym_8363 D w δ (aux_sym_634 k (aux_sym_389 true (aux_sym_425 ζ i a)))) =
      Finset.univ.sup (fun k => aux_sym_8363 D w δ (aux_sym_634 k (aux_sym_389 false (aux_sym_425 ζ i a))))
    simp only [aux_sym_389, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [aux_eq_lem_4466]
      exact Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k (aux_sym_425 ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [aux_eq_lem_3666]
      exact Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k (aux_sym_648 (aux_sym_425 ζ i a))))
        (Finset.mem_univ _)

theorem eq_of_valuation_lem_448 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h_step_21241 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd h_step_21241 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h_step_21241 (one_lt_pow₀ h (by norm_num)).ne'

theorem le_of_valuation_lem_26 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (aux_sym_78 a ζ q i) ≤ aux_sym_4 w a := by
  have hle : ∀ j, w (a j) ≤ aux_sym_4 w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hζ, hle]

theorem lt_of_valuation_lem_26 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (aux_sym_8036 : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : aux_sym w (aux_sym_78 a ζ q) < 1) :
    w (aux_sym_78 a ζ q 0) < aux_sym_4 w a ∧ w (aux_sym_78 a ζ q 1) < aux_sym_4 w a := by
  have hb : aux_sym_4 w (aux_sym_78 a ζ q) ≤ aux_sym_4 w a := Finset.sup_le fun i _ => le_of_valuation_lem_26 w a ζ hζ q i
  have hM : 0 < aux_sym_4 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (aux_sym_8036 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (aux_sym_78 a ζ q 0) ≤ aux_sym_4 w (aux_sym_78 a ζ q) :=
    Finset.le_sup (f := fun i => w (aux_sym_78 a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (aux_sym_78 a ζ q 1) ≤ aux_sym_4 w (aux_sym_78 a ζ q) :=
    Finset.le_sup (f := fun i => w (aux_sym_78 a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : aux_sym_4 w (aux_sym_78 a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < aux_sym_4 w (aux_sym_78 a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem lt_of_valuation_lem_151 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : aux_sym_9970 D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < aux_sym_4 w a) : False := by
  obtain ⟨aux_sym_5270, -, aux_sym_6142⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have h_step_2061 : w (a aux_sym_5270) = aux_sym_4 w a := aux_sym_6142.symm
  have hk : aux_sym_5270 = k := by
    by_contra c; exact absurd h_step_2061 (h aux_sym_5270 c).ne
  subst hk
  have e := hs.eq
  have key : w (a aux_sym_5270 ^ 8) < aux_sym_4 w a ^ 8 := by
    fin_cases aux_sym_5270 <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (lt_of_valuation_lem_151 w (h 1 (by decide)))
        (lt_of_valuation_lem_151 w (h 2 (by decide)))) (lt_of_valuation_lem_151           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (lt_of_valuation_lem_151 w (h 0 (by decide)))
        (lt_of_valuation_lem_151 w (h 3 (by decide)))) (lt_of_valuation_lem_151           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (lt_of_valuation_lem_151 w (h 0 (by decide)))
        (lt_of_valuation_lem_151 w (h 3 (by decide)))) (lt_of_valuation_lem_151           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (lt_of_valuation_lem_151 w (h 1 (by decide)))
        (lt_of_valuation_lem_151 w (h 2 (by decide)))) (lt_of_valuation_lem_151           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [h_step_2061] at key
  exact lt_irrefl _ key

theorem eq_of_valuation_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : aux_sym_9970 D a)
    (q q' : Fin 3 × Bool) (h : aux_sym w (aux_sym_78 a ζ q) < 1) (h' : aux_sym w (aux_sym_78 a ζ q') < 1) : q = q' := by
  have hw := eq_of_valuation_lem_448 w ζ hζ
  obtain ⟨h0, h1⟩ := lt_of_valuation_lem_26 w a ζ hw hs.ne q h
  obtain ⟨h_step_51736, h_step_48525⟩ := lt_of_valuation_lem_26 w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hw] at h0 h1 h_step_51736 h_step_48525 <;>
    try rfl
  all_goals first
    | (exfalso; refine of_valuation_derivation_lem_3 w a hs 0 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine of_valuation_derivation_lem_3 w a hs 1 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine of_valuation_derivation_lem_3 w a hs 2 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine of_valuation_derivation_lem_3 w a hs 3 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)

theorem eq_zero_of_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.aux_sym_6643 (b i))
  show aux_sym_9748 (Finset.univ.sup fun i => S.aux_sym_6643 (b i)) = 0
  rw [hi]
  exact S.aux_sym_4058 _

theorem eq_zero_of_derivation_lem_124 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (h0 : aux_sym S.aux_sym_6643 b ≠ 0) : aux_sym_9748 (aux_sym S.aux_sym_6643 b) = 0 := by
  have hN : aux_sym_4 S.aux_sym_6643 b ≠ 0 := by
    intro e; apply h0; unfold aux_sym; rw [e, div_zero]
  have hM : max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) ≠ 0 := by
    intro e; apply h0; unfold aux_sym; rw [e, zero_div]
  have h_step_3281 : aux_sym_9748 (max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1))) = 0 := by
    rcases max_choice (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) with e | e <;> rw [e] <;> exact S.aux_sym_4058 _
  unfold aux_sym
  rw [div_eq_mul_inv, aux_lem_10337 hM (inv_ne_zero hN), aux_eq_lem_4225 hN, h_step_3281, eq_zero_of_derivation_lem_26 S b]
  simp

theorem lt_of_derivation_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : aux_sym S.aux_sym_6643 b < 1) : aux_sym (S.w d) b < 1 := by
  have hs : AuxNs2139 (aux_sym (S.w d) b) (aux_sym S.aux_sym_6643 b) := aux_lem_31672 (fun g => of_derivation_lem_49 S d g) b
  by_cases h0 : aux_sym S.aux_sym_6643 b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : aux_sym_9748 (1 : Γ) = 0 := by simpa using S.aux_sym_4058 1
  have hl := aux_lt_lem_586 h0 (eq_zero_of_derivation_lem_124 S b h0) h1 h
  exact aux_lt_lem_1325 hs.symm (AuxNs2139.aux_sym_169 1) one_ne_zero hl

theorem eq_of_derivation_lem_799 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    aux_sym_14 D a (fun i => y i + φ * D (a i) + e i) k = aux_sym_14 D a y k + aux_sym_14 D a e k := by
  simp only [aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem eq_of_derivation_lem_248 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D a e k = e (k.succAbove 2) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * aux_sym_68 D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem finset_le_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (aux_sym_14 D a e k) ≤
      c * aux_sym_4 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
  rw [eq_of_derivation_lem_248]
  have hM : ∀ i s t, w (e i * aux_sym_68 D a s t) ≤
      c * aux_sym_4 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem le_of_derivation_lem_140 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.aux_sym_6643 (aux_sym_3 D (S.δ d) b k - aux_sym_3 D S.δ0 b k) ≤ S.aux_sym_6643 8 * (aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.aux_sym_6643 (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : aux_sym_3 D (S.δ d) b k - aux_sym_3 D S.δ0 b k =
      4 * aux_sym_14 D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold aux_sym_3; rw [hcol, eq_of_derivation_lem_799]; ring
  have aux_sym_7917 := finset_le_of_valuation_derivation_lem_7 D S.aux_sym_6643 b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.aux_sym_6643 2) k hφ'
  have h_step_21241 : S.aux_sym_6643 8 = S.aux_sym_6643 4 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, h_step_21241, mul_assoc]
  refine mul_le_mul_right (aux_sym_7917.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : aux_sym_4 S.aux_sym_6643 b = 0
  · simp [h0]
  · apply le_of_eq
    unfold aux_sym_2
    rw [show aux_sym_4 S.aux_sym_6643 b ^ 3 = aux_sym_4 S.aux_sym_6643 b ^ 2 * aux_sym_4 S.aux_sym_6643 b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem eq_of_finset_lem_304 {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, aux_sym_6360 (max (f i) c) = aux_sym_6360 (max (g i) c)) :
    aux_sym_6360 (max (s.sup f) c) = aux_sym_6360 (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (aux_iff_lem_28.mp m).2
    rw [e, e, aux_eq_lem_5446 (n _) (n _), aux_eq_lem_5446 (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem eq_of_valuation_derivation_lem_226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 k b)) c) = aux_sym_6360 (max (aux_sym_8363 D w' δ' (aux_sym_634 k b)) c)) :
    aux_sym_6360 (max (finsetDef_69 D w δ b) c) = aux_sym_6360 (max (finsetDef_69 D w' δ' b) c) :=
  eq_of_finset_lem_304 _ _ _ hc fun k _ => h k

theorem eq_zero_of_derivation_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (c : Fin 4 → F) : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.aux_sym_6643 (c i)
  unfold aux_sym_4; rw [e]; exact S.aux_sym_4058 _

theorem eq_of_derivation_lem_619 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = aux_sym_4 (S.w d) c) : S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 c := by
  have hs := aux_lem_1613 (of_derivation_lem_49 S d) c
  by_cases h0 : c i = 0
  · have e : aux_sym_4 (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.aux_sym_6643 (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have h_step_20923 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.aux_sym_6643 (c j)) (Finset.mem_univ i)) zero_le)
  refine aux_eq_lem_3879 n0 h_step_20923 ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.aux_sym_4058, eq_zero_of_derivation_lem_34]

theorem eq_of_valuation_lem_373 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have aux_sym_6589 : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at aux_sym_6589
      exact (mul_le_mul_right aux_sym_6589 r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at aux_sym_6589
      exact (mul_le_mul_right aux_sym_6589 r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem eq_of_valuation_lem_74 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem eq_of_derivation_lem_653 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (h_step_25536 aux_sym_5027 : F)
    (h : aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (h_step_25536 - aux_sym_5027) ≤ x0) :
    aux_sym_6360 (max (aux_sym_4 (S.w d) c * S.w d h_step_25536) x0) = aux_sym_6360 (max (aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 aux_sym_5027) x0) := by
  rw [aux_eq_lem_8565 ((aux_lem_1613 (of_derivation_lem_49 S d) c).mul (of_derivation_lem_49 S d h_step_25536)),
    eq_of_valuation_lem_373 S.aux_sym_6643 h_step_25536 aux_sym_5027 _ x0 h]

theorem eq_of_derivation_lem_207 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = aux_sym_4 (S.w d) c ↔ S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c)
    (t2 : S.w d (c 2) = aux_sym_4 (S.w d) c ↔ S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c)
    (hA : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c → aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c) ≤ x0)
    (hB : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c) ≤ x0)
    (hB' : S.aux_sym_6643 (c 0) ≠ aux_sym_4 S.aux_sym_6643 c → S.aux_sym_6643 (c 2) ≠ aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      auxDef_6083 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    aux_sym_6360 (max (aux_sym_8363 D (S.w d) (S.δ d) c) x0) = aux_sym_6360 (max (aux_sym_8363 D S.aux_sym_6643 S.δ0 c) x0) := by
  unfold aux_sym_8363
  by_cases e0 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c
  · rw [if_pos e0, if_pos (t0.mpr e0)]; exact eq_of_derivation_lem_653 S d c x0 _ _ (hA e0)
  rw [if_neg e0, if_neg (mt t0.mp e0)]
  by_cases e2 : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c
  · rw [if_pos e2, if_pos (t2.mpr e2)]; exact eq_of_derivation_lem_653 S d c x0 _ _ (hB e2)
  rw [if_neg e2, if_neg (mt t2.mp e2)]
  exact eq_of_derivation_lem_653 S d c x0 _ _ (hB' e0 e2)

theorem aux_eq_lem_8119 (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem aux_eq_lem_7501 {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem le_of_valuation_lem_315 {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← aux_eq_lem_8119, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem le_of_derivation_lem_86 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c) :
    aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c) ≤
      S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 0) := by
  by_cases hn : aux_sym_4 S.aux_sym_6643 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c =
      (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) *
        ((aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) + 2 * aux_sym_3 D S.δ0 c 0) / c 0 ^ 7 := by
    unfold aux_decl_519; rw [← aux_eq_lem_7501]; ring
  have hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 0) = aux_sym_6281 D S.aux_sym_6643 S.δ0 c 0 * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) ≤
      S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    rw [mul_assoc]; exact le_of_derivation_lem_140 S d c 0
  have hp := le_of_valuation_lem_315 S.aux_sym_6643 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < aux_sym_4 S.aux_sym_6643 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc aux_sym_4 S.aux_sym_6643 c * (S.aux_sym_6643 ((aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) *
        ((aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) + 2 * aux_sym_3 D S.δ0 c 0)) / aux_sym_4 S.aux_sym_6643 c ^ 7)
      ≤ aux_sym_4 S.aux_sym_6643 c * (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c *
          max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 0) *
          (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3) / aux_sym_4 S.aux_sym_6643 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_step_33036 : aux_sym_4 S.aux_sym_6643 c ^ 7 = aux_sym_4 S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_step_33036]
        ac_rfl

theorem le_of_derivation_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c) :
    aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c) ≤
      S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2) := by
  by_cases hn : aux_sym_4 S.aux_sym_6643 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c = c 0 ^ 7 *
      ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) *
        ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) + 2 * aux_sym_3 D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold auxDef_6083; rw [← aux_eq_lem_7501]; ring
  have hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2) = aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) ≤
      S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    rw [mul_assoc]; exact le_of_derivation_lem_140 S d c 2
  have hp := le_of_valuation_lem_315 S.aux_sym_6643 _ _ _ _ _ hu hm
  have h0 : S.aux_sym_6643 (c 0) ≤ aux_sym_4 S.aux_sym_6643 c :=
    Finset.le_sup (f := fun j => S.aux_sym_6643 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < aux_sym_4 S.aux_sym_6643 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc aux_sym_4 S.aux_sym_6643 c * (S.aux_sym_6643 (c 0) ^ 7 * S.aux_sym_6643 ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) *
        ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) + 2 * aux_sym_3 D S.δ0 c 2)) / aux_sym_4 S.aux_sym_6643 c ^ 14)
      ≤ aux_sym_4 S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 7 * (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c *
          max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2) *
          (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3)) / aux_sym_4 S.aux_sym_6643 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have h_step_8709 : aux_sym_4 S.aux_sym_6643 c ^ 14 =
            aux_sym_4 S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 7 * (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_step_8709]
        ac_rfl

theorem finset_eq_lem_17 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem eq_of_valuation_lem_428 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    aux_sym_4 w (aux_sym_634 k c) = aux_sym_4 w c := by
  fin_cases k <;> simp [aux_sym_634, aux_sym_648, aux_sym_4, finset_eq_lem_17] <;> ac_rfl


theorem ne_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = aux_sym_4 w a) :
    ∃ j, j ≠ k ∧ w (a j) = aux_sym_4 w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < aux_sym_4 w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = aux_sym_4 w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < aux_sym_4 w a ^ 8 → w y < aux_sym_4 w a ^ 8 → w t < aux_sym_4 w a ^ 8 →
      w (x + y - t) < aux_sym_4 w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have h_step_49941 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_step_49941 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem eq_of_valuation_lem_8 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (aux_sym_8910 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < aux_sym_4 w a) :
    w (a k) = aux_sym_4 w a ∧ w (a l) = aux_sym_4 w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = aux_sym_4 w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := ne_of_valuation_lem w a heq t ht'
  have mem : ∀ m, w (a m) = aux_sym_4 w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem lt_of_valuation_lem_166 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : aux_sym w b < 1) : w (b 0) < aux_sym_4 w b ∧ w (b 1) < aux_sym_4 w b := by
  have h0 : 0 < aux_sym_4 w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [aux_sym, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem iff_of_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : aux_sym S.aux_sym_6643 c < 1)
    (j : Fin 4) : S.w d (c j) = aux_sym_4 (S.w d) c ↔ S.aux_sym_6643 (c j) = aux_sym_4 S.aux_sym_6643 c := by
  have cls : ∀ v : Valuation F Γ, aux_sym v c < 1 →
      v (c 0) < aux_sym_4 v c ∧ v (c 1) < aux_sym_4 v c ∧ v (c 2) = aux_sym_4 v c ∧ v (c 3) = aux_sym_4 v c := by
    intro v aux_sym_6589
    obtain ⟨aux_sym_7933, l1⟩ := lt_of_valuation_lem_166 v c hb aux_sym_6589
    obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_8 v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact aux_sym_7933
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨aux_sym_7933, l1, e2, aux_sym_7858⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (lt_of_derivation_lem_76 S d c h)
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e aux_sym_3389.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e aux_sym_8407.ne⟩
  · exact ⟨fun _ => aux_sym_6691, fun _ => a2⟩
  · exact ⟨fun _ => aux_sym_5404, fun _ => a3⟩

theorem iff_of_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : aux_sym S.aux_sym_6643 c < 1)
    (k i : Fin 4) :
    S.w d (aux_sym_634 k c i) = aux_sym_4 (S.w d) (aux_sym_634 k c) ↔ S.aux_sym_6643 (aux_sym_634 k c i) = aux_sym_4 S.aux_sym_6643 (aux_sym_634 k c) := by
  rw [eq_of_valuation_lem_428, eq_of_valuation_lem_428]
  have key := iff_of_derivation_lem_10 S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem eq_of_derivation_lem_188 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    aux_sym_14 D a (fun i => y i + φ * D (a i) + e i) k = aux_sym_14 D a y k + aux_sym_14 D a e k := by
  simp only [aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem eq_of_derivation_lem_572 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D a e k = e (k.succAbove 2) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * aux_sym_68 D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem le_of_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.aux_sym_6643 (aux_sym_3 D (S.δ d) b k - aux_sym_3 D S.δ0 b k) ≤ S.aux_sym_6643 8 * max (max
      (S.aux_sym_6643 (b (k.succAbove 2)) * S.aux_sym_6643 (aux_sym_68 D b (k.succAbove 0) (k.succAbove 1)))
      (S.aux_sym_6643 (b (k.succAbove 1)) * S.aux_sym_6643 (aux_sym_68 D b (k.succAbove 0) (k.succAbove 2))))
      (S.aux_sym_6643 (b (k.succAbove 0)) * S.aux_sym_6643 (aux_sym_68 D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.aux_sym_6643 (e i) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : aux_sym_3 D (S.δ d) b k - aux_sym_3 D S.δ0 b k = 4 * aux_sym_14 D b e k := by
    unfold aux_sym_3; rw [hcol, eq_of_derivation_lem_188]; ring
  have term : ∀ i s t, S.aux_sym_6643 (e i * aux_sym_68 D b s t) ≤
      S.aux_sym_6643 2 * (S.aux_sym_6643 (b i) * S.aux_sym_6643 (aux_sym_68 D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, eq_of_derivation_lem_572]
  have h_step_21241 : S.aux_sym_6643 8 = S.aux_sym_6643 4 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  rw [h_step_21241, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace IntermediateFieldValuationNs18

theorem eq_of_derivation_lem_221 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h_step_25536 aux_sym_5027 : F) (h : aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (h_step_25536 - aux_sym_5027) ≤ x0 ∨ S.aux_sym_6643 (h_step_25536 - aux_sym_5027) < S.aux_sym_6643 aux_sym_5027) :
    aux_sym_6360 (max (aux_sym_4 (S.w d) c * S.w d h_step_25536) x0) = aux_sym_6360 (max (aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 aux_sym_5027) x0) := by
  rw [aux_eq_lem_8565 ((aux_lem_1613 (of_derivation_lem_49 S d) c).mul (of_derivation_lem_49 S d h_step_25536))]
  rcases h with h | h
  · rw [eq_of_valuation_lem_373 S.aux_sym_6643 h_step_25536 aux_sym_5027 _ x0 h]
  · rw [eq_of_valuation_lem_74 S.aux_sym_6643 h_step_25536 aux_sym_5027 _ x0 h]

theorem eq_of_derivation_lem_606 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c) ≤ x0 ∨
        S.aux_sym_6643 (aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c) < S.aux_sym_6643 (aux_decl_519 D S.δ0 c))
    (hB : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c) ≤ x0 ∨
        S.aux_sym_6643 (auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c) < S.aux_sym_6643 (auxDef_6083 D S.δ0 c))
    (hB' : S.aux_sym_6643 (c 1) = aux_sym_4 S.aux_sym_6643 c → S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) ![c 0, c 2, c 1, c 3] -
          auxDef_6083 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.aux_sym_6643 (auxDef_6083 D (S.δ d) ![c 0, c 2, c 1, c 3] - auxDef_6083 D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.aux_sym_6643 (auxDef_6083 D S.δ0 ![c 0, c 2, c 1, c 3]))
    (h_step_30150 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c → S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_decl_519 D S.δ0 c - auxDef_6083 D S.δ0 c) ≤ x0)
    (h_step_29267 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c → S.aux_sym_6643 (c 1) = aux_sym_4 S.aux_sym_6643 c → S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_decl_519 D S.δ0 c - auxDef_6083 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (h_step_42607 : S.aux_sym_6643 (c 0) < aux_sym_4 S.aux_sym_6643 c → S.aux_sym_6643 (c 1) = aux_sym_4 S.aux_sym_6643 c → S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c →
      S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c →
      aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D S.δ0 c - auxDef_6083 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    aux_sym_6360 (max (aux_sym_8363 D (S.w d) (S.δ d) c) x0) = aux_sym_6360 (max (aux_sym_8363 D S.aux_sym_6643 S.δ0 c) x0) := by
  have aux_sym_7842 : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ aux_sym_4 v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold aux_sym_8363
  by_cases d0 : S.w d (c 0) = aux_sym_4 (S.w d) c
  · have a0 := eq_of_derivation_lem_619 S d c 0 d0
    rw [if_pos d0, if_pos a0]
    exact eq_of_derivation_lem_221 S d c x0 _ _ (hA a0)
  rw [if_neg d0]
  by_cases d2 : S.w d (c 2) = aux_sym_4 (S.w d) c
  · have a2 := eq_of_derivation_lem_619 S d c 2 d2
    rw [if_pos d2, eq_of_derivation_lem_221 S d c x0 _ _ (hB a2)]
    by_cases a0 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c
    · rw [if_pos a0, eq_of_valuation_lem_373 S.aux_sym_6643 _ _ _ x0 (h_step_30150 a0 a2)]
    · rw [if_neg a0, if_pos a2]
  rw [if_neg d2]
  obtain ⟨d1, d3⟩ := eq_of_valuation_lem_8 (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (aux_sym_7842 _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (aux_sym_7842 _ 2) d2
    · exact absurd rfl h3
  have a1 := eq_of_derivation_lem_619 S d c 1 d1
  have a3 := eq_of_derivation_lem_619 S d c 3 d3
  rw [eq_of_derivation_lem_221 S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c
  · rw [if_pos a0, eq_of_valuation_lem_373 S.aux_sym_6643 _ _ _ x0 (h_step_29267 a0 a1 a3)]
  rw [if_neg a0]
  by_cases a2 : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c
  · rw [if_pos a2,
      eq_of_valuation_lem_373 S.aux_sym_6643 _ _ _ x0 (h_step_42607 (lt_of_le_of_ne (aux_sym_7842 _ 0) a0) a1 a2 a3)]
  rw [if_neg a2]

theorem finset_eq_lem_156 {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem eq_of_valuation_derivation_lem_223 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    aux_sym_4 w (c ∘ σ) = aux_sym_4 w c ∧ aux_sym_2 D w (c ∘ σ) = aux_sym_2 D w c := by
  have h1 : aux_sym_4 w (c ∘ σ) = aux_sym_4 w c :=
    finset_eq_lem_156 σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold aux_sym_2
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact finset_eq_lem_156 _ hs (fun q => w (aux_sym_68 D c q.1 q.2))

theorem eq_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (aux_sym_3 D δ (c ∘ σ) k) = w (aux_sym_3 D δ c (σ k))) :
    aux_sym_9735 D w δ (c ∘ σ) = aux_sym_9735 D w δ c := by
  unfold aux_sym_9735
  have h1 := (eq_of_valuation_derivation_lem_223 D w c σ hσ).1
  have : aux_sym_6281 D w δ (c ∘ σ) = fun k => aux_sym_6281 D w δ c (σ k) := by
    funext k
    simp only [aux_sym_6281, h1, hm]
  rw [this]
  exact finset_eq_lem_156 σ hσ (aux_sym_6281 D w δ c)

theorem eq_of_valuation_lem_219 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem eq_of_valuation_derivation_lem_351 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (aux_sym_3 D δ (c ∘ σ) k) = w (aux_sym_3 D δ c (σ k)) := by
  apply eq_of_valuation_lem_219
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem eq_of_derivation_lem_733 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_3 D δ ![c 0, c 2, c 1, c 3] 0 = -aux_sym_3 D δ c 0 := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem eq_of_valuation_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, aux_sym_4 w (aux_sym_634 k c) = aux_sym_4 w c ∧ aux_sym_2 D w (aux_sym_634 k c) = aux_sym_2 D w c ∧
      aux_sym_9735 D w δ (aux_sym_634 k c) = aux_sym_9735 D w δ c) ∧
    aux_sym_4 w ![c 0, c 2, c 1, c 3] = aux_sym_4 w c ∧ aux_sym_2 D w ![c 0, c 2, c 1, c 3] = aux_sym_2 D w c ∧
      aux_sym_9735 D w δ ![c 0, c 2, c 1, c 3] = aux_sym_9735 D w δ c ∧ aux_decl_519 D δ ![c 0, c 2, c 1, c 3] = aux_decl_519 D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, aux_sym_634 k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      aux_sym_634 k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have aux_sym_3246 : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      aux_sym_4 w (c ∘ σ) = aux_sym_4 w c ∧ aux_sym_2 D w (c ∘ σ) = aux_sym_2 D w c ∧ aux_sym_9735 D w δ (c ∘ σ) = aux_sym_9735 D w δ c :=
    fun σ hσ => ⟨(eq_of_valuation_derivation_lem_223 D w c σ (hsurj σ hσ)).1,
      (eq_of_valuation_derivation_lem_223 D w c σ (hsurj σ hσ)).2,
      eq_of_valuation_derivation_lem_5 D w δ c σ (hsurj σ hσ) (eq_of_valuation_derivation_lem_351 D w δ c σ hσ)⟩
  have h_step_12413 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := aux_sym_3246 ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← h_step_12413] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact aux_sym_3246 σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold aux_decl_519
    rw [eq_of_derivation_lem_733]
    simp only [aux_sym_68, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem le_of_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_9735 D S.aux_sym_6643 S.δ0 c) ≤ x0) :
    S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : aux_sym_6281 D S.aux_sym_6643 S.δ0 c k ≤ aux_sym_9735 D S.aux_sym_6643 S.δ0 c :=
    Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem le_of_derivation_lem_52 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_9735 D S.aux_sym_6643 S.δ0 c) ≤ x0) :
    (S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c → aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c) ≤ x0) ∧
    (S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c → aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c) ≤ x0) ∧
    (S.aux_sym_6643 (c 1) = aux_sym_4 S.aux_sym_6643 c → aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      auxDef_6083 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (le_of_derivation_lem_86 S d c h0).trans (le_of_derivation_lem_25 S c 0 x0 h),
    fun h2 => (le_of_derivation_lem_84 S d c h2).trans (le_of_derivation_lem_25 S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := eq_of_valuation_derivation_lem_21 D S.aux_sym_6643 S.δ0 c
  have h2' : S.aux_sym_6643 (![c 0, c 2, c 1, c 3] 2) = aux_sym_4 S.aux_sym_6643 ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := le_of_derivation_lem_84 S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : aux_sym_6281 D S.aux_sym_6643 S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ aux_sym_9735 D S.aux_sym_6643 S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem aux_lem_3003 {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 aux_sym_7858 : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {aux_sym_3078 aux_sym_1061 aux_sym_10698 h_step_11777 h_step_53994 m0 aux_sym_1112 H y K G : F}
    (h_step_16741 : aux_sym_3078 = a0 * d1 - a1 * d0) (h_step_7249 : aux_sym_1061 = a0 * d3 - a3 * d0)
    (h_step_47599 : aux_sym_10698 = a1 * d2 - a2 * d1) (h_step_39048 : h_step_11777 = a1 * d3 - a3 * d1)
    (h_step_13305 : h_step_53994 = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (aux_sym_7858 * aux_sym_10698 - e2 * h_step_11777 + e1 * h_step_53994))
    (aux_sym_3668 : aux_sym_1112 = 4 * (aux_sym_7858 * aux_sym_3078 - e1 * aux_sym_1061 + e0 * h_step_11777))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * aux_sym_7858 - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * h_step_11777 * h_step_53994) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * aux_sym_1112 ^ 2 + h_step_11777 * (a2 ^ 8 * a3 * aux_sym_3078 + (a0 ^ 8 - a1 ^ 8) * a0 * h_step_11777)) =
      2 * (a2 ^ 7 * m0 * (H - y) * h_step_11777 + H * y * h_step_11777 ^ 2 - (K + G) * h_step_11777 ^ 2) -
        H ^ 2 * h_step_11777 ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * aux_sym_1112 = (H - y) * h_step_11777 := by
    subst h_step_16741 h_step_7249 h_step_47599 h_step_39048 h_step_13305 hm0 aux_sym_3668 hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * aux_sym_7858 - 4 * d3 * e1) * h0 +
      (-4 * a1 * aux_sym_7858 + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * h_step_53994 - a0 ^ 7 * a2 ^ 8 * a3 * aux_sym_3078 -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * h_step_11777 = -K * h_step_11777 := by
    subst h_step_16741 h_step_39048 h_step_13305 hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have aux_sym_1252 : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * aux_sym_1112 - (H - y) * h_step_11777) * r1 + h_step_11777 * r2 +
    (-h_step_11777 ^ 2) * aux_sym_1252

theorem le_of_valuation_derivation_lem_213 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (aux_sym_8036 : ∀ j, c j ≠ 0) (h0 : w (c 0) = aux_sym_4 w c) (h2' : w (c 2) = aux_sym_4 w c) :
    aux_sym_4 w c * w (aux_decl_519 D δ c - auxDef_6083 D δ c) ≤ w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have h_step_7190 : (0 : Γ) < aux_sym_4 w c := zero_lt_iff.mpr aux_sym_6804
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (aux_sym_68 D c i j) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2 := by
    intro i j
    have e : aux_sym_2 D w c * aux_sym_4 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) := by
      unfold aux_sym_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    have h1 : w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (aux_sym_3 D δ c k) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3 := by
    intro k
    have h1 : aux_sym_6281 D w δ c k ≤ aux_sym_9735 D w δ c := Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ k)
    have e : w (aux_sym_3 D δ c k) = aux_sym_6281 D w δ c k * aux_sym_4 w c ^ 3 := by
      unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : aux_sym_3 D δ c 0 = 4 * (δ (c 3) * aux_sym_68 D c 1 2 - δ (c 2) * aux_sym_68 D c 1 3 +
      δ (c 1) * aux_sym_68 D c 2 3) := by
    unfold aux_sym_3; rw [eq_of_derivation_lem_572]; rfl
  have aux_sym_3668 : aux_sym_3 D δ c 2 = 4 * (δ (c 3) * aux_sym_68 D c 0 1 - δ (c 1) * aux_sym_68 D c 0 3 +
      δ (c 0) * aux_sym_68 D c 1 3) := by
    unfold aux_sym_3; rw [eq_of_derivation_lem_572]; rfl
  obtain ⟨H, h_step_46829⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, h_step_33282⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', h_step_13652⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, h_step_43943⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := aux_lem_3003 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (aux_sym_3078 := aux_sym_68 D c 0 1)
    (aux_sym_1061 := aux_sym_68 D c 0 3) (aux_sym_10698 := aux_sym_68 D c 1 2) (h_step_11777 := aux_sym_68 D c 1 3) (h_step_53994 := aux_sym_68 D c 2 3)
    rfl rfl rfl rfl rfl hm0 aux_sym_3668 h_step_46829 h_step_33282 h_step_13652 h_step_43943
  have h_step_53716 : w H ≤ w 2 * aux_sym_4 w c ^ 8 := by rw [h_step_46829]; exact (hR K F w δ h2 hap).1 c heq
  have aux_sym_9087 : ∀ i, w (c i ^ 4) ≤ aux_sym_4 w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have h_step_40029 : ∀ i, w (c i ^ 8) ≤ aux_sym_4 w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have aux_sym_8291 : aux_sym_4 w c ^ 8 = aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4 := by rw [← pow_add]
  have h_step_16852 : aux_sym_4 w c ^ 16 = aux_sym_4 w c ^ 8 * aux_sym_4 w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ aux_sym_4 w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (aux_sym_9087 0) (aux_sym_9087 3)) (aux_sym_9087 1)) (aux_sym_9087 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ aux_sym_4 w c ^ 4 := w.map_sub_le (aux_sym_9087 0) (aux_sym_9087 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ aux_sym_4 w c ^ 4 := w.map_sub_le (aux_sym_9087 0) (aux_sym_9087 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ aux_sym_4 w c ^ 8 := by
    rw [map_mul, aux_sym_8291]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ aux_sym_4 w c ^ 8 := by
    rw [h_step_33282]
    refine w.map_add_le hPQ ?_
    rw [map_mul, aux_sym_8291]; exact mul_le_mul' hS (aux_sym_9087 3)
  have h_step_33515 : w K' ≤ aux_sym_4 w c ^ 16 := by
    rw [h_step_13652, map_mul, h_step_16852]
    exact mul_le_mul' (w.map_sub_le (h_step_40029 0) (h_step_40029 1)) (w.map_sub_le (h_step_40029 0) (h_step_40029 2))
  have h_step_4260 : w G ≤ aux_sym_4 w c ^ 16 := by
    rw [h_step_43943]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, h_step_16852]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, aux_sym_8291]; exact mul_le_mul' hS (aux_sym_9087 3)
      · rw [map_mul, aux_sym_8291]; exact mul_le_mul' (aux_sym_9087 0) (w.map_add_le (aux_sym_9087 1) (aux_sym_9087 2))
    · rw [map_mul, h_step_16852]; exact mul_le_mul' (h_step_40029 3) hyb
  have h_step_789 : w H ≤ aux_sym_4 w c ^ 8 := h_step_53716.trans (mul_le_of_le_one_left' h21)
  have h_step_26561 : w (H - y) ≤ aux_sym_4 w c ^ 8 := w.map_sub_le h_step_789 hyb
  have hKG : w (K' + G) ≤ aux_sym_4 w c ^ 16 := w.map_add_le h_step_33515 h_step_4260
  have hU : w (c 2 ^ 7 * aux_sym_3 D δ c 0) ≤
      aux_sym_4 w c ^ 7 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (aux_sym_68 D c 1 3 ^ 2) ≤ (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * aux_sym_3 D δ c 0 * (H - y) * aux_sym_68 D c 1 3 + H * y * aux_sym_68 D c 1 3 ^ 2 -
      (K' + G) * aux_sym_68 D c 1 3 ^ 2) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * aux_sym_4 w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU h_step_26561) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' h_step_789 hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * aux_sym_3 D δ c 0 * (H - y) * aux_sym_68 D c 1 3 + H * y * aux_sym_68 D c 1 3 ^ 2 -
      (K' + G) * aux_sym_68 D c 1 3 ^ 2) - H ^ 2 * aux_sym_68 D c 1 3 ^ 2) ≤
      w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * aux_sym_4 w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (aux_sym_68 D c 1 3 ^ 2)
          ≤ (w 2 * aux_sym_4 w c ^ 8) ^ 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' h_step_53716 2) hp2
        _ = w 2 * (w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * aux_sym_4 w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * aux_sym_4 w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : aux_decl_519 D δ c - auxDef_6083 D δ c = (2 * (c 2 ^ 7 * aux_sym_3 D δ c 0 * (H - y) * aux_sym_68 D c 1 3 +
      H * y * aux_sym_68 D c 1 3 ^ 2 - (K' + G) * aux_sym_68 D c 1 3 ^ 2) - H ^ 2 * aux_sym_68 D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold aux_decl_519 auxDef_6083 aux_sym_246
    rw [div_sub_div _ _ (pow_ne_zero 7 (aux_sym_8036 0)) (pow_ne_zero 14 (aux_sym_8036 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos h_step_7190 7) (pow_pos h_step_7190 14))]
  calc aux_sym_4 w c * w (2 * (c 2 ^ 7 * aux_sym_3 D δ c 0 * (H - y) * aux_sym_68 D c 1 3 +
        H * y * aux_sym_68 D c 1 3 ^ 2 - (K' + G) * aux_sym_68 D c 1 3 ^ 2) - H ^ 2 * aux_sym_68 D c 1 3 ^ 2)
      ≤ aux_sym_4 w c * (w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * aux_sym_4 w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * (aux_sym_4 w c ^ 7 * aux_sym_4 w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem aux_lem_17053 {F : Type} [Field F] (x0 x1 aux_sym_9368 aux_sym_9616 m1 aux_sym_1112 H aux_sym_3078 h_step_17267 aux_sym_1061 h_step_11777 h_step_53994 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : aux_sym_9368 ≠ 0) (h3 : aux_sym_9616 ≠ 0)
    (h_step_12408 : x0 ^ 7 * aux_sym_1061 = x1 ^ 7 * h_step_11777 + aux_sym_9368 ^ 7 * h_step_53994)
    (h_step_8187 : x0 ^ 7 * aux_sym_9616 * aux_sym_3078 = x1 * aux_sym_9368 ^ 7 * h_step_53994 - (x0 ^ 8 - x1 ^ 8) * h_step_11777)
    (h_step_21208 : x0 ^ 7 * aux_sym_9616 * h_step_17267 = aux_sym_9368 * x1 ^ 7 * h_step_11777 - (x0 ^ 8 - aux_sym_9368 ^ 8) * h_step_53994)
    (hM : x1 ^ 7 * aux_sym_1112 + aux_sym_9368 ^ 7 * m1 = H * aux_sym_1061) :
    (x0 ^ 7 * aux_sym_1112 ^ 2 + h_step_11777 * (aux_sym_9368 ^ 8 * aux_sym_9616 * aux_sym_3078 + (x0 ^ 8 - x1 ^ 8) * x0 * h_step_11777)) / aux_sym_9368 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_step_53994 * (x1 ^ 8 * aux_sym_9616 * h_step_17267 + (x0 ^ 8 - aux_sym_9368 ^ 8) * x0 * h_step_53994)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - aux_sym_9368 ^ 8)) * aux_sym_1061 * (aux_sym_9368 ^ 7 * h_step_53994 - x1 ^ 7 * h_step_11777) +
        2 * H * (aux_sym_1112 * h_step_11777 * x1 ^ 14 - m1 * h_step_53994 * aux_sym_9368 ^ 14)) / (x1 ^ 14 * aux_sym_9368 ^ 14) := by
  have e1 : m1 = (H * aux_sym_1061 - x1 ^ 7 * aux_sym_1112) / aux_sym_9368 ^ 7 := by
    field_simp
    linear_combination hM
  have h_step_54770 : aux_sym_1061 = (x1 ^ 7 * h_step_11777 + aux_sym_9368 ^ 7 * h_step_53994) / x0 ^ 7 := by
    field_simp
    linear_combination h_step_12408
  have h_step_39727 : aux_sym_3078 = (x1 * aux_sym_9368 ^ 7 * h_step_53994 - (x0 ^ 8 - x1 ^ 8) * h_step_11777) / (x0 ^ 7 * aux_sym_9616) := by
    field_simp
    linear_combination h_step_8187
  have h_step_15640 : h_step_17267 = (aux_sym_9368 * x1 ^ 7 * h_step_11777 - (x0 ^ 8 - aux_sym_9368 ^ 8) * h_step_53994) / (x0 ^ 7 * aux_sym_9616) := by
    field_simp
    linear_combination h_step_21208
  subst e1
  subst h_step_54770
  subst h_step_39727
  subst h_step_15640
  field_simp
  ring

theorem le_of_valuation_lem_83 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem le_of_valuation_lem_45 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem le_of_valuation_derivation_lem_76 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (aux_sym_8036 : ∀ j, c j ≠ 0) (h0 : w (c 0) < aux_sym_4 w c) (h1 : w (c 1) = aux_sym_4 w c)
    (h2' : w (c 2) = aux_sym_4 w c) :
    aux_sym_4 w c * w (auxDef_6083 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : aux_sym_4 w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (aux_sym_8036 1)
  have h_step_31538 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have h_step_8279 : ∀ i, w (c i ^ 4) ≤ aux_sym_4 w c ^ 4 := fun i => le_of_valuation_lem_45 w (hci i) 4
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : aux_sym_2 D w c * aux_sym_4 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) := by
      simp only [aux_sym_2]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (aux_sym_3 D δ c k) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3 := by
    intro k
    have h : aux_sym_6281 D w δ c k ≤ aux_sym_9735 D w δ c := Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ k)
    have e : aux_sym_6281 D w δ c k * aux_sym_4 w c ^ 3 = w (aux_sym_3 D δ c k) := by
      simp only [aux_sym_6281]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_step_49655 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    norm_num at h
    linear_combination h
  have h_step_12408 : c 0 ^ 7 * aux_sym_68 D c 0 3 = c 1 ^ 7 * aux_sym_68 D c 1 3 + c 2 ^ 7 * aux_sym_68 D c 2 3 := by
    simp only [aux_sym_68]
    linear_combination D (c 3) * heq - c 3 * h_step_49655
  have h_step_8187 : c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1 =
      c 1 * c 2 ^ 7 * aux_sym_68 D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * aux_sym_68 D c 1 3 := by
    simp only [aux_sym_68]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_step_49655
  have h_step_21208 : c 0 ^ 7 * c 3 * aux_sym_68 D c 0 2 =
      c 2 * c 1 ^ 7 * aux_sym_68 D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * aux_sym_68 D c 2 3 := by
    simp only [aux_sym_68]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_step_49655
  have hM : c 1 ^ 7 * aux_sym_3 D δ c 2 + c 2 ^ 7 * aux_sym_3 D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        aux_sym_68 D c 0 3 := by
    simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_step_49655
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have aux_sym_9300 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at aux_sym_9300
  have key : auxDef_6083 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * aux_sym_68 D c 0 3 *
          (c 2 ^ 7 * aux_sym_68 D c 2 3 - c 1 ^ 7 * aux_sym_68 D c 1 3) +
        2 * H * (aux_sym_3 D δ c 2 * aux_sym_68 D c 1 3 * c 1 ^ 14 - aux_sym_3 D δ c 1 * aux_sym_68 D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : auxDef_6083 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * aux_sym_3 D δ c 1 ^ 2 + aux_sym_68 D c 2 3 *
        (c 1 ^ 8 * c 3 * aux_sym_68 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * aux_sym_68 D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : auxDef_6083 D δ c = (c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2 + aux_sym_68 D c 1 3 *
        (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * aux_sym_68 D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact aux_lem_17053 (c 0) (c 1) (c 2) (c 3) (aux_sym_3 D δ c 1) (aux_sym_3 D δ c 2) H (aux_sym_68 D c 0 1)
      (aux_sym_68 D c 0 2) (aux_sym_68 D c 0 3) (aux_sym_68 D c 1 3) (aux_sym_68 D c 2 3) (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)
      h_step_12408 h_step_8187 h_step_21208 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at aux_sym_9300
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_step_3918 : aux_sym_4 w c = N at *
  generalize h_step_23456 : max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) = T at *
  generalize h_step_28935 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize h_step_17269 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_step_43943 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_step_28935 ▸ w.map_sub_le (h_step_8279 0) (h_step_8279 1)
  have hQ : w Q ≤ N ^ 4 := h_step_17269 ▸ w.map_sub_le (h_step_8279 0) (h_step_8279 2)
  have hG : w G ≤ N ^ 4 :=
    h_step_43943 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (h_step_8279 0) (h_step_8279 3)) (h_step_8279 1)) (h_step_8279 2)
  have h_step_5484 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((le_of_valuation_lem_83 w hP hQ).trans_eq (by rw [← pow_add]))
      ((le_of_valuation_lem_83 w hG (h_step_8279 3)).trans_eq (by rw [← pow_add]))
  generalize h_step_53363 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := aux_sym_9300
  have h_step_53716 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_step_31538)) h_step_5484
  have aux_sym_5944 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w hP hQ) hG) (h_step_8279 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (le_of_valuation_lem_83 w h_step_5484 (le_of_valuation_lem_45 w (h_step_8279 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w hP hQ)
        (w.map_add_le (le_of_valuation_lem_83 w (h_step_8279 1) hQ) (le_of_valuation_lem_83 w (h_step_8279 2) hP))).trans_eq
        (by simp only [← pow_add])
    have aux_sym_6438 : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w
        (le_of_valuation_lem_83 w h_step_31538 hP) hQ) (h_step_8279 1)) (h_step_8279 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) aux_sym_6438
  have h_step_54309 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := le_of_valuation_lem_45 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_step_31538)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            le_of_valuation_lem_83 w (le_of_valuation_lem_83 w le_rfl hr) h_step_5484
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_step_31538)
    · exact le_of_valuation_lem_83 w le_rfl aux_sym_5944
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * aux_sym_68 D c 0 3 *
          (c 2 ^ 7 * aux_sym_68 D c 2 3 - c 1 ^ 7 * aux_sym_68 D c 1 3) +
        2 * H * (aux_sym_3 D δ c 2 * aux_sym_68 D c 1 3 * c 1 ^ 14 - aux_sym_3 D δ c 1 * aux_sym_68 D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w h_step_54309 (aux_sym_7039 0 3))
        (w.map_sub_le (le_of_valuation_lem_83 w (le_of_valuation_lem_45 w (hci 2) 7) (aux_sym_7039 2 3))
          (le_of_valuation_lem_83 w (le_of_valuation_lem_45 w (hci 1) 7) (aux_sym_7039 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w le_rfl h_step_53716)
        (w.map_sub_le
          (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w (hmi 2) (aux_sym_7039 1 3))
            (le_of_valuation_lem_45 w (hci 1) 14))
          (le_of_valuation_lem_83 w (le_of_valuation_lem_83 w (hmi 1) (aux_sym_7039 2 3))
            (le_of_valuation_lem_45 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * aux_sym_68 D c 0 3 *
          (c 2 ^ 7 * aux_sym_68 D c 2 3 - c 1 ^ 7 * aux_sym_68 D c 1 3) +
        2 * H * (aux_sym_3 D δ c 2 * aux_sym_68 D c 1 3 * c 1 ^ 14 - aux_sym_3 D δ c 1 * aux_sym_68 D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem aux_lem_19798 {F : Type} [Field F] [CharZero F] (a b s ρ p aux_sym_5737 aux_sym_4170 aux_sym_10278 aux_sym_6529 : F)
    (hab : a + b = s * p) (hs : s = ρ - (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ^ 2 / 2)
    (h1 : aux_sym_5737 ^ 2 + aux_sym_6529 ^ 2 = aux_sym_4170 ^ 2 + aux_sym_10278 ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (aux_sym_5737 ^ 2 - aux_sym_4170 ^ 2) * (aux_sym_10278 ^ 2 - aux_sym_5737 ^ 2)) =
      2 * (a * p * ρ - a * p * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) +
        p ^ 2 * ρ * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) -
        p ^ 2 * ((aux_sym_5737 - aux_sym_4170) ^ 2 * (aux_sym_5737 - aux_sym_10278) ^ 2 + (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529 +
          ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) * aux_sym_6529 ^ 2 +
          (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * ((aux_sym_5737 - aux_sym_4170) * aux_sym_10278 + (aux_sym_5737 - aux_sym_10278) * aux_sym_4170) +
          2 * (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * aux_sym_4170 * aux_sym_10278)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * aux_sym_5737 ^ 2 - 4 * p * aux_sym_5737 * aux_sym_4170 - 4 * p * aux_sym_5737 * aux_sym_10278 +
      4 * p * aux_sym_5737 * aux_sym_6529 + p * aux_sym_4170 ^ 2 + 4 * p * aux_sym_4170 * aux_sym_10278 - 4 * p * aux_sym_4170 * aux_sym_6529 + p * aux_sym_10278 ^ 2 -
      4 * p * aux_sym_10278 * aux_sym_6529 + 7 * p * aux_sym_6529 ^ 2) / 4) * h1

theorem aux_lem_14038 {F : Type} [Field F] [CharZero F]
    (x0 x1 aux_sym_9368 aux_sym_9616 d0 d1 d2 d3 aux_sym_6713 g1 g2 aux_sym_8244 m0 aux_sym_1112 ρ : F)
    (h1 : x0 ^ 8 + aux_sym_9616 ^ 8 = x1 ^ 8 + aux_sym_9368 ^ 8)
    (h2 : x0 ^ 7 * d0 + aux_sym_9616 ^ 7 * d3 = x1 ^ 7 * d1 + aux_sym_9368 ^ 7 * d2)
    (hm0 : m0 = 4 * (aux_sym_8244 * (x1 * d2 - aux_sym_9368 * d1) - g2 * (x1 * d3 - aux_sym_9616 * d1) +
      g1 * (aux_sym_9368 * d3 - aux_sym_9616 * d2)))
    (aux_sym_3668 : aux_sym_1112 = 4 * (aux_sym_8244 * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - aux_sym_9616 * d0) +
      aux_sym_6713 * (x1 * d3 - aux_sym_9616 * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * aux_sym_6713 + aux_sym_9616 ^ 7 * aux_sym_8244 - x1 ^ 7 * g1 - aux_sym_9368 ^ 7 * g2) +
      (x0 ^ 4 + aux_sym_9616 ^ 4 - x1 ^ 4 - aux_sym_9368 ^ 4) ^ 2 / 2) :
    aux_sym_9368 ^ 14 * (m0 ^ 2 + x1 * aux_sym_9368 * (x1 * d3 - aux_sym_9616 * d1) * (aux_sym_9368 * d3 - aux_sym_9616 * d2)) -
      x0 ^ 7 * (x0 ^ 7 * aux_sym_1112 ^ 2 + (x1 * d3 - aux_sym_9616 * d1) * (aux_sym_9368 ^ 8 * aux_sym_9616 * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - aux_sym_9616 * d1))) =
      2 * ((aux_sym_9368 ^ 7 * m0) * (x1 * d3 - aux_sym_9616 * d1) * ρ - (aux_sym_9368 ^ 7 * m0) * (x1 * d3 -
          aux_sym_9616 * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (aux_sym_9368 ^ 4)) + ((x0 ^ 4) + (aux_sym_9616 ^ 4) -
          (x1 ^ 4) - (aux_sym_9368 ^ 4)) * (aux_sym_9616 ^ 4)) +
        (x1 * d3 - aux_sym_9616 * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (aux_sym_9368 ^ 4)) + ((x0 ^ 4) +
            (aux_sym_9616 ^ 4) - (x1 ^ 4) - (aux_sym_9368 ^ 4)) * (aux_sym_9616 ^ 4)) -
        (x1 * d3 - aux_sym_9616 * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (aux_sym_9368 ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (aux_sym_9368 ^ 4)) * ((x0 ^ 4) + (aux_sym_9616 ^ 4) - (x1 ^ 4) -
            (aux_sym_9368 ^ 4)) * (aux_sym_9616 ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (aux_sym_9368 ^ 4)) + ((x0 ^ 4) + (aux_sym_9616 ^ 4) - (x1 ^ 4) -
              (aux_sym_9368 ^ 4)) * (aux_sym_9616 ^ 4)) * (aux_sym_9616 ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (aux_sym_9368 ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (aux_sym_9368 ^ 4) +
              ((x0 ^ 4) - (aux_sym_9368 ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (aux_sym_9368 ^ 4)) * (x1 ^ 4) * (aux_sym_9368 ^ 4))) -
      (x1 * d3 - aux_sym_9616 * d1) ^ 2 * ρ ^ 2 := by
  have hab : aux_sym_9368 ^ 7 * m0 + x0 ^ 7 * aux_sym_1112 =
      4 * (x0 ^ 7 * aux_sym_6713 + aux_sym_9616 ^ 7 * aux_sym_8244 - x1 ^ 7 * g1 - aux_sym_9368 ^ 7 * g2) * (x1 * d3 - aux_sym_9616 * d1) := by
    subst hm0 aux_sym_3668
    linear_combination 4 * (g1 * aux_sym_9616 - aux_sym_8244 * x1) * h2 + 4 * (d1 * aux_sym_8244 - d3 * g1) * h1
  have hq : x1 * aux_sym_9368 ^ 15 * (aux_sym_9368 * d3 - aux_sym_9616 * d2) - x0 ^ 7 * aux_sym_9368 ^ 8 * aux_sym_9616 * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - aux_sym_9616 * d1) =
      (x1 * d3 - aux_sym_9616 * d1) * (x0 ^ 8 - x1 ^ 8) * (aux_sym_9368 ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * aux_sym_9368 ^ 8 * aux_sym_9616) * h2 - (d3 * x1 * aux_sym_9368 ^ 8) * h1
  have h_step_48525 : (x0 ^ 4) ^ 2 + (aux_sym_9616 ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (aux_sym_9368 ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * aux_sym_6713 + aux_sym_9616 ^ 7 * aux_sym_8244 - x1 ^ 7 * g1 - aux_sym_9368 ^ 7 * g2) =
      ρ - (x0 ^ 4 + aux_sym_9616 ^ 4 - x1 ^ 4 - aux_sym_9368 ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← aux_lem_19798 _ _ _ ρ _ _ _ _ _ hab hs h_step_48525]
  linear_combination (x1 * d3 - aux_sym_9616 * d1) * hq

theorem le_of_valuation_lem_486 {F : Type} [Field F] (w : Valuation F Γ) (aux_sym_5737 aux_sym_4170 aux_sym_10278 aux_sym_6529 : F)
    (h : aux_sym_5737 ^ 2 + aux_sym_6529 ^ 2 = aux_sym_4170 ^ 2 + aux_sym_10278 ^ 2) (h0 : w aux_sym_5737 ≤ 1) (h2 : w aux_sym_10278 ≤ 1) (h3 : w aux_sym_6529 ≤ 1) :
    w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ≤ max (w (aux_sym_5737 - aux_sym_4170)) (w 2) := by
  have key : (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ^ 2 =
      2 * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) := lt_of_le_of_lt zero_le hc
  have hP : w (aux_sym_5737 - aux_sym_4170) < w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (aux_sym_5737 - aux_sym_10278) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) ≤
      w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ≤
      w 2 * w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have h_step_1831 : w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr h_step_1831)

theorem eq_of_valuation_lem_367 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have aux_sym_6589 : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, aux_sym_6589]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem le_of_valuation_lem_248 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem le_of_valuation_lem_347 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact le_of_valuation_lem_248 w hy hx

theorem le_of_valuation_lem_281 {F : Type} [Field F] (w : Valuation F Γ) (a p ρ aux_sym_5737 aux_sym_4170 aux_sym_10278 aux_sym_6529 : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w aux_sym_5737 ≤ 1) (h1 : w aux_sym_4170 ≤ 1)
    (h2 : w aux_sym_10278 ≤ 1) (h3 : w aux_sym_6529 ≤ 1) (hP : w (aux_sym_5737 - aux_sym_4170) ≤ M) (he : w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ≤ M)
    (h_step_50112 : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) +
          p ^ 2 * ρ * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) -
          p ^ 2 * ((aux_sym_5737 - aux_sym_4170) ^ 2 * (aux_sym_5737 - aux_sym_10278) ^ 2 + (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 -
              aux_sym_10278) * aux_sym_6529 +
            ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) * aux_sym_6529 ^ 2 +
            (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * ((aux_sym_5737 - aux_sym_4170) * aux_sym_10278 + (aux_sym_5737 - aux_sym_10278) * aux_sym_4170) +
            2 * (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * aux_sym_4170 * aux_sym_10278)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := h_step_50112.trans hM
  have hP1 : w (aux_sym_5737 - aux_sym_4170) ≤ 1 := hP.trans hM
  have hR : w (aux_sym_5737 - aux_sym_10278) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) ≤ 1 := he.trans hM
  have hPR : w ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278)) ≤ M := le_of_valuation_lem_248 w hP hR
  have hS : w ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (le_of_valuation_lem_248 w he h3))
  have hS1 : w ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((aux_sym_5737 - aux_sym_4170) ^ 2 * (aux_sym_5737 - aux_sym_10278) ^ 2 + (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529 +
      ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) * aux_sym_6529 ^ 2 +
      (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * ((aux_sym_5737 - aux_sym_4170) * aux_sym_10278 + (aux_sym_5737 - aux_sym_10278) * aux_sym_4170) + 2 * (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 -
               aux_sym_10278) * aux_sym_4170 * aux_sym_10278) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine le_of_valuation_lem_248 w ?_ (hsq _ hR)
      rw [pow_two]; exact le_of_valuation_lem_248 w hP hP1
    · exact le_of_valuation_lem_248 w (le_of_valuation_lem_248 w hPR he1) h3
    · exact le_of_valuation_lem_248 w hS (hsq _ h3)
    · refine le_of_valuation_lem_248 w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine le_of_valuation_lem_248 w (le_of_valuation_lem_248 w ?_ h1) h2
      rw [mul_assoc]; exact le_of_valuation_lem_347 w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have h_step_42392 : w (a * p * ρ - a * p * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) +
      p ^ 2 * ρ * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) - p ^ 2 * ((aux_sym_5737 -
      aux_sym_4170) ^ 2 * (aux_sym_5737 - aux_sym_10278) ^ 2 +
      (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529 + ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 -
               aux_sym_10278) * aux_sym_6529) * aux_sym_6529 ^ 2 + (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * ((aux_sym_5737 - aux_sym_4170) * aux_sym_10278 + (aux_sym_5737 - aux_sym_10278) * aux_sym_4170) +
      2 * (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * aux_sym_4170 * aux_sym_10278)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans h_step_50112)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 -
          aux_sym_10278) * aux_sym_6529) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl h_step_42392
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans h_step_50112)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]

theorem aux_lem_11277 {F : Type} [Field F] (u a p ρ aux_sym_5737 aux_sym_4170 aux_sym_10278 aux_sym_6529 : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) +
        p ^ 2 * ρ * ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) -
        p ^ 2 * ((aux_sym_5737 - aux_sym_4170) ^ 2 * (aux_sym_5737 - aux_sym_10278) ^ 2 + (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529 +
          ((aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) + (aux_sym_5737 + aux_sym_6529 - aux_sym_4170 - aux_sym_10278) * aux_sym_6529) * aux_sym_6529 ^ 2 +
          (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * ((aux_sym_5737 - aux_sym_4170) * aux_sym_10278 + (aux_sym_5737 - aux_sym_10278) * aux_sym_4170) +
          2 * (aux_sym_5737 - aux_sym_4170) * (aux_sym_5737 - aux_sym_10278) * aux_sym_4170 * aux_sym_10278)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((aux_sym_5737 / u ^ 4) - (aux_sym_4170 / u ^ 4)) * ((aux_sym_5737 / u ^ 4) -
          (aux_sym_10278 / u ^ 4)) + ((aux_sym_5737 / u ^ 4) + (aux_sym_6529 / u ^ 4) - (aux_sym_4170 / u ^ 4) -
          (aux_sym_10278 / u ^ 4)) * (aux_sym_6529 / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((aux_sym_5737 / u ^ 4) - (aux_sym_4170 / u ^ 4)) * ((aux_sym_5737 / u ^ 4) -
              (aux_sym_10278 / u ^ 4)) + ((aux_sym_5737 / u ^ 4) + (aux_sym_6529 / u ^ 4) - (aux_sym_4170 / u ^ 4) -
              (aux_sym_10278 / u ^ 4)) * (aux_sym_6529 / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((aux_sym_5737 / u ^ 4) - (aux_sym_4170 / u ^ 4)) ^ 2 * ((aux_sym_5737 / u ^ 4) - (aux_sym_10278 / u ^ 4)) ^ 2 +
              ((aux_sym_5737 / u ^ 4) - (aux_sym_4170 / u ^ 4)) * ((aux_sym_5737 / u ^ 4) - (aux_sym_10278 / u ^ 4)) * ((aux_sym_5737 / u ^ 4) +
              (aux_sym_6529 / u ^ 4) - (aux_sym_4170 / u ^ 4) - (aux_sym_10278 / u ^ 4)) * (aux_sym_6529 / u ^ 4) +
            (((aux_sym_5737 / u ^ 4) - (aux_sym_4170 / u ^ 4)) * ((aux_sym_5737 / u ^ 4) - (aux_sym_10278 / u ^ 4)) + ((aux_sym_5737 / u ^ 4) +
                (aux_sym_6529 / u ^ 4) - (aux_sym_4170 / u ^ 4) - (aux_sym_10278 / u ^ 4)) * (aux_sym_6529 / u ^ 4)) * (aux_sym_6529 / u ^ 4) ^ 2 +
            ((aux_sym_5737 / u ^ 4) - (aux_sym_4170 / u ^ 4)) * ((aux_sym_5737 / u ^ 4) - (aux_sym_10278 / u ^ 4)) * (((aux_sym_5737 / u ^ 4) -
                (aux_sym_4170 / u ^ 4)) * (aux_sym_10278 / u ^ 4) + ((aux_sym_5737 / u ^ 4) - (aux_sym_10278 / u ^ 4)) * (aux_sym_4170 / u ^ 4)) +
            2 * ((aux_sym_5737 / u ^ 4) - (aux_sym_4170 / u ^ 4)) * ((aux_sym_5737 / u ^ 4) -
                (aux_sym_10278 / u ^ 4)) * (aux_sym_4170 / u ^ 4) * (aux_sym_10278 / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem le_of_valuation_derivation_lem_107 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hr : aux_sym_644 D w δ c) (he : ¬ aux_sym w c < 1) :
    (aux_sym_4 w c * w (aux_decl_519 D δ c - auxDef_6083 D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (aux_sym_7 D w c) ((w 2 * aux_sym_2 D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, aux_sym_8036, -, -⟩ := hs
  have aux_sym_5944 : aux_sym w (aux_sym_648 c) = 1 ∧ aux_sym_5 w c < 1 ∧ aux_sym_6 D w c < aux_sym_2 D w c ∧ aux_sym_9735 D w δ c < aux_sym_2 D w c := by
    have h := hr
    unfold aux_sym_644 at h
    rwa [if_neg he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := aux_sym_5944
  have hle : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have aux_sym_1930 : 0 < aux_sym_4 w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (aux_sym_8036 0))) (hle 0)
  have hnz : aux_sym_4 w c ≠ 0 := aux_sym_1930.ne'
  have h_step_51421 : max (w (c 0)) (w (c 1)) = aux_sym_4 w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [aux_sym, div_lt_one₀ aux_sym_1930]; exact h)
  have h_step_38127 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    have hA : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := eq_of_valuation_lem_428 w c 2
    have e1 : aux_sym w (aux_sym_648 c) = max (w (c 2)) (w (c 3)) / aux_sym_4 w c := by
      rw [aux_sym, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 w c ^ 8 := by
    have h := hnb
    unfold aux_sym_5 aux_sym_246 at h
    rwa [div_lt_one₀ (pow_pos aux_sym_1930 8)] at h
  obtain ⟨h0, h1⟩ := eq_of_valuation_lem_367 w _ _ _ h_step_51421 hbe
  have h_step_41068 : w (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := eq_of_valuation_lem_367 w _ _ _ h_step_38127 h_step_41068
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h_step_21241 := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at h_step_21241
    linear_combination (1 / 8 : F) * h_step_21241
  have hm0 : aux_sym_3 D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [aux_sym_3, eq_of_derivation_lem_572]; rfl
  have aux_sym_3668 : aux_sym_3 D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [aux_sym_3, eq_of_derivation_lem_572]; rfl
  obtain ⟨ρ, h_step_25798⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * aux_sym_4 w c ^ 8 := by rw [h_step_25798]; exact (hR K F w δ h2 hap).1 c heq
  have hE := aux_lem_14038 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (aux_sym_3 D δ c 0) (aux_sym_3 D δ c 2) ρ heq hd hm0 aux_sym_3668 h_step_25798
  have c0 : c 0 ≠ 0 := aux_sym_8036 0
  have c2 : c 2 ≠ 0 := aux_sym_8036 2
  have hdiff : aux_decl_519 D δ c - auxDef_6083 D δ c = (c 2 ^ 14 * (aux_sym_3 D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold aux_decl_519 auxDef_6083 aux_sym_246 aux_sym_68
    field_simp
  rw [hE, aux_lem_11277 (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : aux_sym_4 w c * w (aux_decl_519 D δ c - auxDef_6083 D δ c) =
      w (2 * ((c 2 ^ 7 * aux_sym_3 D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * aux_sym_3 D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : aux_sym_4 w c ^ 7 * aux_sym_4 w c ^ 14 = aux_sym_4 w c * aux_sym_4 w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (aux_sym_4 w c * aux_sym_4 w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have h_step_39048 : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (aux_sym_3 D δ c 0) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
    have hmn : aux_sym_6281 D w δ c 0 ≤ aux_sym_9735 D w δ c := Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ 0)
    have e : w (aux_sym_3 D δ c 0) = aux_sym_6281 D w δ c 0 * aux_sym_4 w c ^ 3 := by
      unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * aux_sym_3 D δ c 0 / c 0 ^ 10) ≤ aux_sym_2 D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos aux_sym_1930 10)]
    calc aux_sym_4 w c ^ 7 * w (aux_sym_3 D δ c 0) ≤ aux_sym_4 w c ^ 7 * (aux_sym_2 D w c * aux_sym_4 w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = aux_sym_2 D w c * aux_sym_4 w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ aux_sym_2 D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos aux_sym_1930 2)]; exact h_step_39048
  have h_step_39170 : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos aux_sym_1930 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos aux_sym_1930 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have aux_sym_6200 : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have aux_sym_7719 := le_of_valuation_lem_486 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := le_of_valuation_lem_281 w _ _ _ _ _ _ _ (aux_sym_2 D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' h_step_39170
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) aux_sym_7719 (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : aux_sym w c = 1 := by rw [aux_sym, h_step_51421, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, aux_sym_6200, mul_one]; exact hc
    have h_step_28821 : aux_sym_5 w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold aux_sym_5 aux_sym_246
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have h_step_3163 : aux_sym_7 D w c = aux_sym_2 D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold aux_sym_7
      rw [hem, h_step_28821, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [h_step_3163, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem eq_of_derivation_lem_241 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * aux_sym_3 D δ c 1 = c 1 ^ 7 * aux_sym_3 D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * aux_sym_68 D c 2 3 := by
  have aux_sym_10327 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_step_19138 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_step_46467 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have aux_sym_6981 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h_step_39727 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h_step_15640 : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    aux_sym_10327, h_step_19138, h_step_46467, aux_sym_6981, h_step_39727, h_step_15640]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem eq_of_derivation_lem_171 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    auxDef_6083 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * aux_sym_3 D δ c 1 ^ 2 + aux_sym_68 D c 2 3 *
      (c 1 ^ 8 * c 3 * aux_sym_68 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * aux_sym_68 D c 2 3)) / c 1 ^ 14 := by
  have aux_sym_7247 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have aux_sym_2964 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h_step_45669 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have aux_sym_10327 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_step_19138 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_step_46467 : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [auxDef_6083, aux_sym_246, aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, aux_sym_7247, aux_sym_2964, h_step_45669, aux_sym_10327, h_step_19138, h_step_46467]

theorem of_derivation_lem_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (aux_decl_519 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3]) =
      -(aux_sym_68 D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * aux_sym_3 D δ c 0 + aux_sym_68 D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := eq_of_derivation_lem_241 D δ c heq hd
  rw [eq_of_derivation_lem_171, aux_decl_519]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := aux_sym_3 D δ c 0
  set m1 := aux_sym_3 D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * aux_sym_68 D c 1 3 * aux_sym_68 D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + aux_sym_68 D c 2 3 * (c 1 ^ 8 * c 3 * aux_sym_68 D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * aux_sym_68 D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * aux_sym_68 D c 1 3 * aux_sym_68 D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + aux_sym_68 D c 2 3 * (c 1 ^ 8 * c 3 * aux_sym_68 D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * aux_sym_68 D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [aux_sym_68] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem eq_of_derivation_lem_485 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h_step_21241 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_step_21241
  linear_combination h

theorem le_of_valuation_lem_373 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (h_step_15018 : w 2 * u ≤ Q) (h_step_37183 : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have aux_sym_2947 : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG aux_sym_2947 hrel
  have h_step_32599 : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have h_step_16104 : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have h_step_50981 : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have h_step_4984 : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) h_step_16104
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, aux_sym_2947]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans h_step_15018) (not_le.mpr hlt)
  have h_step_11323 : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ h_step_16104
    · rw [map_mul]; exact mul_le_mul' h_step_4984 hd
  have h_step_26647 : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left h_step_15018 u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans h_step_26647) h_step_11323
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * aux_sym_2947
  rw [hK]
  have h_step_6614 : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (h_step_11323.trans (mul_le_mul_left h_step_37183 u)) _
  have aux_sym_8200 : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel h_step_6614)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left h_step_15018 u) u) u) _
  have h_step_33515 : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ h_step_32599) h_step_16104) h_step_16104
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ h_step_16104) h_step_50981) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' h_step_11323 hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) h_step_16104) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) h_step_16104) (Valuation.map_add_le _ h_step_32599 h_step_16104)
  refine Valuation.map_add_le _ aux_sym_8200 ?_
  rw [map_mul]; exact mul_le_mul_right h_step_33515 _

theorem aux_eq_lem_12402 (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem aux_eq_lem_747 (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem aux_eq_lem_14713 (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem aux_eq_lem_9257 (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem aux_eq_lem_7772 (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem aux_eq_lem_12564 (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem aux_eq_lem_6091 (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem le_of_valuation_derivation_lem_141 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hr : aux_sym_644 D w δ c) (he : ¬ aux_sym w c < 1) :
    (aux_sym_4 w c * w (aux_decl_519 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (aux_sym_7 D w c) ((w 2 * aux_sym_2 D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_8036 := hs.ne
  have heq := hs.eq
  have hd := eq_of_derivation_lem_485 D c heq
  have hk := of_derivation_lem_112 D δ c heq hd (aux_sym_8036 0) (aux_sym_8036 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [aux_sym_644, if_neg he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 i)
  have aux_sym_1930 : 0 < aux_sym_4 w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < aux_sym_4 w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k aux_sym_1930.ne')
  have h_step_15944 : aux_sym w c = 1 :=
    le_antisymm ((div_le_one₀ aux_sym_1930).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = aux_sym_4 w c := (div_eq_one_iff_eq aux_sym_1930.ne').mp h_step_15944
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 w c ^ 8 := by
    have h := hnb
    rwa [aux_sym_5, aux_sym_246, div_lt_one₀ (hnk 8)] at h
  have h_step_41092 : w (c 0) = aux_sym_4 w c := by
    by_contra h
    have hlt : w (c 0) < aux_sym_4 w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = aux_sym_4 w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have h_step_21241 : w (c 0 ^ 8 - c 1 ^ 8) = aux_sym_4 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h_step_21241 hbe.ne
  have h_step_40022 : w (c 1) = aux_sym_4 w c := by
    by_contra h
    have hlt : w (c 1) < aux_sym_4 w c := lt_of_le_of_ne (hle 1) h
    have h_step_21241 : w (c 0 ^ 8 - c 1 ^ 8) = aux_sym_4 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h_step_41092]
      rw [Valuation.map_pow, Valuation.map_pow, h_step_41092]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h_step_21241 hbe.ne
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    intro i j
    rw [aux_sym_2, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (aux_sym_3 D δ c 0) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
    have h : aux_sym_6281 D w δ c 0 ≤ aux_sym_2 D w c :=
      (Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [aux_sym_6281, div_le_iff₀ (hnk 3)] at h
  have h_step_31538 : w 2 ≤ 1 := h2.le
  have h_step_8279 : ∀ i, w (c i ^ 4) ≤ aux_sym_4 w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * aux_sym_4 w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have h_step_15018 : w 2 * aux_sym_4 w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have h_step_37183 : Q ≤ aux_sym_4 w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (h_step_8279 0) (h_step_8279 1)) ?_
    calc w 2 * aux_sym_4 w c ^ 4 ≤ 1 * aux_sym_4 w c ^ 4 := mul_le_mul_left h_step_31538 _
      _ = aux_sym_4 w c ^ 4 := one_mul _
  have h_step_49645 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := le_of_valuation_lem_373 w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (h_step_8279 0) (h_step_8279 1) (h_step_8279 2) (h_step_8279 3) h_step_31538 hPQ h_step_15018 h_step_37183 h_step_49645
  have h_step_51704 : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [h_step_51704] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = aux_sym_2 D w c := ⟨_, rfl⟩
  rw [← hT] at aux_sym_7039 hm0
  have hA : w (2 * c 1 ^ 7 * H * aux_sym_3 D δ c 0) ≤ w 2 * T * Q * aux_sym_4 w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, h_step_40022]
    calc w 2 * aux_sym_4 w c ^ 7 * w H * w (aux_sym_3 D δ c 0) ≤
          w 2 * aux_sym_4 w c ^ 7 * (Q * aux_sym_4 w c ^ 4) * (T * aux_sym_4 w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * aux_sym_4 w c ^ 14 := aux_eq_lem_12402 _ _ _ _
  have hB : w (aux_sym_68 D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * aux_sym_4 w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * aux_sym_4 w c ^ 2 * (w 2 * (Q * aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4)) :=
          mul_le_mul' (aux_sym_7039 2 3) hX
      _ = w 2 * T * Q * aux_sym_4 w c ^ 14 := aux_eq_lem_747 _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (aux_decl_519 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3])) ≤
      T * aux_sym_4 w c ^ 2 * (w 2 * T * Q * aux_sym_4 w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (aux_sym_7039 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, h_step_41092, h_step_40022] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (aux_decl_519 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : aux_sym_4 w c * x * aux_sym_4 w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc aux_sym_4 w c ^ 16 * (aux_sym_4 w c * x * aux_sym_4 w c ^ 4) = aux_sym_4 w c ^ 7 * aux_sym_4 w c ^ 14 * x :=
          aux_eq_lem_14713 _ _
      _ ≤ T * aux_sym_4 w c ^ 2 * (w 2 * T * Q * aux_sym_4 w c ^ 14) := hY
      _ = aux_sym_4 w c ^ 16 * (w 2 * T * T * Q) := aux_eq_lem_9257 _ _ _ _
  have hsq : (aux_sym_4 w c * x) ^ 2 * aux_sym_4 w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (aux_sym_4 w c * x) ^ 2 * aux_sym_4 w c ^ 8 = (aux_sym_4 w c * x * aux_sym_4 w c ^ 4) ^ 2 := by
          rw [mul_pow _ (aux_sym_4 w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * aux_sym_4 w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), aux_eq_lem_7772]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have h_step_53852 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, h_step_40022]; exact hc
    have h_step_8698 : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left h_step_53852]
    have h_step_24631 : aux_sym_5 w c * aux_sym_4 w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [aux_sym_5, aux_sym_246, div_mul_cancel₀ _ (hnk 8).ne', h_step_8698]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have h_step_53090 : aux_sym_5 w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_step_24631
      exact mul_ne_zero hP0 hP0 h_step_24631.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have h_step_54778 : w 4 ≤ aux_sym_5 w c := by
      rw [aux_sym_5, aux_sym_246, le_div_iff₀ (hnk 8), h4, h_step_8698, aux_eq_lem_6091]
      exact mul_le_mul' hc.le hc.le
    have h_step_3163 : aux_sym_7 D w c = T ^ 4 * aux_sym_5 w c := by
      rw [aux_sym_7, h_step_15944, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left h_step_54778, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ h_step_53090]
    rw [aux_eq_lem_12564 _ _ _ _ _ h_step_24631, ← h_step_3163]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem eq_of_derivation_lem_566 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : aux_sym_3 D δ (aux_sym_648 c) 0 = aux_sym_3 D δ c 2 := by
  unfold aux_sym_3
  congr 1
  simp [aux_sym_14, aux_sym_648, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem ne_zero_of_valuation_lem_21 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : aux_sym_4 w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem le_of_derivation_lem_109 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) ≤
      S.aux_sym_6643 8 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
  have hn := ne_zero_of_valuation_lem_21 S.aux_sym_6643 c hb
  have hle : ∀ i, S.aux_sym_6643 (c i) ≤ aux_sym_4 S.aux_sym_6643 c := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ i)
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    intro i j
    unfold aux_sym_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.aux_sym_6643 (aux_sym_68 D c 0 1) = aux_sym_2030 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    unfold aux_sym_2030; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := by
    unfold aux_sym; rw [div_mul_cancel₀ _ hn]
  have aux_sym_7858 : aux_sym_4 S.aux_sym_6643 c ^ 3 = aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := pow_succ' (aux_sym_4 S.aux_sym_6643 c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.aux_sym_6643 (c i) * S.aux_sym_6643 (aux_sym_68 D c j l) ≤
      max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    intro i hi j l
    have hc : S.aux_sym_6643 (c i) ≤ aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.aux_sym_6643 (c i) * S.aux_sym_6643 (aux_sym_68 D c j l)
        ≤ (aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c) * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := mul_le_mul' hc (aux_sym_7039 j l)
      _ = aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by rw [aux_sym_7858]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have aux_sym_7269 : S.aux_sym_6643 (c 3) * S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤
      max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    calc S.aux_sym_6643 (c 3) * S.aux_sym_6643 (aux_sym_68 D c 0 1) ≤ aux_sym_4 S.aux_sym_6643 c * (aux_sym_2030 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = aux_sym_2030 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by rw [aux_sym_7858]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := le_of_derivation_lem_38 S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le aux_sym_7269 (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem le_of_derivation_lem_114 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c)
    (hu : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) ≤ S.aux_sym_6643 8 * E * aux_sym_4 S.aux_sym_6643 c ^ 3)
    (hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 0) = M * aux_sym_4 S.aux_sym_6643 c ^ 3) :
    aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c) ≤
      S.aux_sym_6643 8 * E * max (S.aux_sym_6643 8 * E) (S.aux_sym_6643 2 * M) := by
  by_cases hn : aux_sym_4 S.aux_sym_6643 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : aux_decl_519 D (S.δ d) c - aux_decl_519 D S.δ0 c =
      (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) *
        ((aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) + 2 * aux_sym_3 D S.δ0 c 0) / c 0 ^ 7 := by
    unfold aux_decl_519; rw [← aux_eq_lem_7501]; ring
  have hp := le_of_valuation_lem_315 S.aux_sym_6643 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < aux_sym_4 S.aux_sym_6643 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc aux_sym_4 S.aux_sym_6643 c * (S.aux_sym_6643 ((aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) *
        ((aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) + 2 * aux_sym_3 D S.δ0 c 0)) / aux_sym_4 S.aux_sym_6643 c ^ 7)
      ≤ aux_sym_4 S.aux_sym_6643 c * (S.aux_sym_6643 8 * E * max (S.aux_sym_6643 8 * E) (S.aux_sym_6643 2 * M) *
          (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3) / aux_sym_4 S.aux_sym_6643 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_step_33036 : aux_sym_4 S.aux_sym_6643 c ^ 7 = aux_sym_4 S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_step_33036]
        ac_rfl

theorem le_of_derivation_lem_108 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c)
    (hu : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) ≤ S.aux_sym_6643 8 * E * aux_sym_4 S.aux_sym_6643 c ^ 3) :
    aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c) ≤
      S.aux_sym_6643 8 * E * max (S.aux_sym_6643 8 * E) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2) := by
  by_cases hn : aux_sym_4 S.aux_sym_6643 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : auxDef_6083 D (S.δ d) c - auxDef_6083 D S.δ0 c = c 0 ^ 7 *
      ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) *
        ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) + 2 * aux_sym_3 D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold auxDef_6083; rw [← aux_eq_lem_7501]; ring
  have hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 2) = aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
    unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := le_of_valuation_lem_315 S.aux_sym_6643 _ _ _ _ _ hu hm
  have h0 : S.aux_sym_6643 (c 0) ≤ aux_sym_4 S.aux_sym_6643 c :=
    Finset.le_sup (f := fun j => S.aux_sym_6643 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < aux_sym_4 S.aux_sym_6643 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc aux_sym_4 S.aux_sym_6643 c * (S.aux_sym_6643 (c 0) ^ 7 * S.aux_sym_6643 ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) *
        ((aux_sym_3 D (S.δ d) c 2 - aux_sym_3 D S.δ0 c 2) + 2 * aux_sym_3 D S.δ0 c 2)) / aux_sym_4 S.aux_sym_6643 c ^ 14)
      ≤ aux_sym_4 S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 7 * (S.aux_sym_6643 8 * E *
          max (S.aux_sym_6643 8 * E) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2) *
          (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3)) / aux_sym_4 S.aux_sym_6643 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have h_step_8709 : aux_sym_4 S.aux_sym_6643 c ^ 14 =
            aux_sym_4 S.aux_sym_6643 c * (aux_sym_4 S.aux_sym_6643 c ^ 7 * (aux_sym_4 S.aux_sym_6643 c ^ 3 * aux_sym_4 S.aux_sym_6643 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_step_8709]
        ac_rfl

theorem of_derivation_lem_246 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (he : aux_sym S.aux_sym_6643 c < 1) (x0 : Γ)
    (h1 : S.aux_sym_6643 64 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤ x0)
    (h2 : S.aux_sym_6643 16 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    aux_sym_6360 (max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) x0) =
      aux_sym_6360 (max (aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) x0) := by
  have hb := hs.ne 0
  have hn := ne_zero_of_valuation_lem_21 S.aux_sym_6643 c hb
  obtain ⟨aux_sym_7933, l1⟩ := lt_of_valuation_lem_166 S.aux_sym_6643 c hb he
  obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_8 S.aux_sym_6643 c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact aux_sym_7933
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := le_of_derivation_lem_109 S d c hb
  have t := iff_of_derivation_lem_17 S d c hs.eq hb he
  set E := max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) with hE
  have hfin : S.aux_sym_6643 8 * E * max (S.aux_sym_6643 8 * E) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2) ≤ x0 := by
    have h_step_504 : S.aux_sym_6643 64 = S.aux_sym_6643 8 * S.aux_sym_6643 8 := by rw [← map_mul]; norm_num
    have h_step_17156 : S.aux_sym_6643 16 = S.aux_sym_6643 8 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.aux_sym_6643 8 * E) (S.aux_sym_6643 2 * aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [h_step_17156]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [h_step_504, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have aux_sym_5270 : aux_sym_634 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [aux_sym_5270] at t0 t2 ⊢
    refine eq_of_derivation_lem_207 S d c x0 t0 t2 (fun h => absurd h aux_sym_7933.ne)
      (fun _ => (le_of_derivation_lem_108 S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have aux_sym_5555 : aux_sym_634 2 c = aux_sym_648 c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [aux_sym_5555] at t0 t2 ⊢
    have nb : aux_sym_4 S.aux_sym_6643 (aux_sym_648 c) = aux_sym_4 S.aux_sym_6643 c := eq_of_valuation_lem_428 S.aux_sym_6643 c 2
    have h_step_51736 : S.aux_sym_6643 (aux_sym_648 c 0) = aux_sym_4 S.aux_sym_6643 (aux_sym_648 c) := by rw [nb]; exact e2
    have hu' : S.aux_sym_6643 (aux_sym_3 D (S.δ d) (aux_sym_648 c) 0 - aux_sym_3 D S.δ0 (aux_sym_648 c) 0) ≤
        S.aux_sym_6643 8 * E * aux_sym_4 S.aux_sym_6643 (aux_sym_648 c) ^ 3 := by
      rw [eq_of_derivation_lem_566, eq_of_derivation_lem_566, nb]; exact hu
    have hm' : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_648 c) 0) =
        aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 * aux_sym_4 S.aux_sym_6643 (aux_sym_648 c) ^ 3 := by
      rw [eq_of_derivation_lem_566, nb]; unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine eq_of_derivation_lem_207 S d (aux_sym_648 c) x0 t0 t2
      (fun _ => (le_of_derivation_lem_114 S d (aux_sym_648 c) E _ h_step_51736 hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) aux_sym_7933.ne) (fun h _ => absurd h_step_51736 h)

theorem aux_eq_lem_9320 (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem aux_le_lem_10032 {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [aux_eq_lem_9320]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem aux_lt_lem_1283 {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem aux_lt_lem_375 {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem aux_lt_lem_977 {a E M x0 mu r B : Γ} (h_step_53620 : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl h_step_53620) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem le_of_valuation_lem_386 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (h_step_53620 : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have h_step_27120 : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have h_step_16852 : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have aux_sym_8291 : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := le_of_valuation_lem_315 v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [h_step_16852]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le h_step_53620
          _ = v 64 * E ^ 2 := by rw [h_step_27120, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have h_step_33036 : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), h_step_33036]
          ac_rfl
  · right
    push Not at hA
    have h_step_27837 := hO hA
    have aux_sym_2439 : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at h_step_27837
      exact absurd h_step_27837 (not_lt_of_ge zero_le)
    have h_step_18236 : v 4 * E < M := by
      have h_step_31372 : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le h_step_53620
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le h_step_31372
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [aux_sym_8291, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right h_step_18236 hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have h_step_15217 : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have h_step_3446 : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact h_step_27837
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left h_step_3446, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr aux_sym_2439)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_15217) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem eq_of_derivation_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (h_step_25536 aux_sym_5027 : F)
    (h : aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (h_step_25536 - aux_sym_5027) ≤ x0 ∨ S.aux_sym_6643 (h_step_25536 - aux_sym_5027) < S.aux_sym_6643 aux_sym_5027) :
    aux_sym_6360 (max (aux_sym_4 (S.w d) c * S.w d h_step_25536) x0) = aux_sym_6360 (max (aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 aux_sym_5027) x0) := by
  rcases h with h | h
  · exact eq_of_derivation_lem_653 S d c x0 _ _ h
  · rw [aux_eq_lem_8565 ((aux_lem_1613 (of_derivation_lem_49 S d) c).mul (of_derivation_lem_49 S d h_step_25536)),
      Valuation.map_eq_of_sub_lt S.aux_sym_6643 h]

theorem lt_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (he : aux_sym w c < 1) :
    w (c 0) < aux_sym_4 w c ∧ w (c 1) < aux_sym_4 w c ∧ w (c 2) = aux_sym_4 w c ∧ w (c 3) = aux_sym_4 w c := by
  obtain ⟨aux_sym_7933, l1⟩ := lt_of_valuation_lem_166 w c (hs.ne 0) he
  obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_8 w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact aux_sym_7933
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨aux_sym_7933, l1, e2, aux_sym_7858⟩

theorem le_of_valuation_derivation_lem_375 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : aux_sym_4 w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * aux_sym_4 w c) ∧ w (c 0) ≤ aux_sym w c * aux_sym_4 w c ∧ w (c 1) ≤ aux_sym w c * aux_sym_4 w c ∧
    (∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2) ∧
    w (aux_sym_68 D c 1 0) ≤ aux_sym_2030 D w c * aux_sym_4 w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = aux_sym w c * aux_sym_4 w c := by
    unfold aux_sym; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold aux_sym_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 := by unfold aux_sym_68; ring
    unfold aux_sym_2030; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem le_of_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (he : aux_sym S.aux_sym_6643 c < 1) (x0 : Γ)
    (h2 : S.aux_sym_6643 2 < 1)
    (h1 : S.aux_sym_6643 64 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤ x0)
    (h4 : S.aux_sym_6643 256 * aux_sym S.aux_sym_6643 c ^ 7 * aux_sym_2 D S.aux_sym_6643 c *
      max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 3 ≤ x0 ^ 2) :
    aux_sym_4 S.aux_sym_6643 (aux_sym_634 1 c) * S.aux_sym_6643 (auxDef_6083 D (S.δ d) (aux_sym_634 1 c) - auxDef_6083 D S.δ0 (aux_sym_634 1 c)) ≤ x0 ∨
      S.aux_sym_6643 (auxDef_6083 D (S.δ d) (aux_sym_634 1 c) - auxDef_6083 D S.δ0 (aux_sym_634 1 c)) <
        S.aux_sym_6643 (auxDef_6083 D S.δ0 (aux_sym_634 1 c)) := by
  obtain ⟨aux_sym_7933, -, -, aux_sym_7858⟩ := lt_of_valuation_derivation_lem_5 S.aux_sym_6643 c hs he
  have hn : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le aux_sym_7933)
  obtain ⟨aux_sym_10091, aux_sym_3389, aux_sym_8407, bp, h_step_13397⟩ := le_of_valuation_derivation_lem_375 D S.aux_sym_6643 c hn
  rw [eq_of_valuation_lem_428]
  obtain ⟨b, hb⟩ : ∃ b, b = aux_sym_634 1 c := ⟨_, rfl⟩
  rw [← hb]
  have aux_sym_5270 : b 0 = c 1 := by rw [hb]; rfl
  have aux_sym_5336 : b 1 = c 0 := by rw [hb]; rfl
  have aux_sym_5555 : b 2 = c 3 := by rw [hb]; rfl
  have aux_sym_3657 : b 3 = c 2 := by rw [hb]; rfl
  have aux_sym_3078 : aux_sym_68 D b 0 1 = aux_sym_68 D c 1 0 := by rw [hb]; rfl
  have aux_sym_1061 : aux_sym_68 D b 0 3 = aux_sym_68 D c 1 2 := by rw [hb]; rfl
  have h_step_11777 : aux_sym_68 D b 1 3 = aux_sym_68 D c 0 2 := by rw [hb]; rfl
  set n := aux_sym_4 S.aux_sym_6643 c with hnd
  set E := max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) with hE
  have T1 : S.aux_sym_6643 (c 2) * S.aux_sym_6643 (aux_sym_68 D c 1 0) ≤ E * n ^ 3 :=
    aux_le_lem_10032 (aux_sym_10091 2) h_step_13397 (by rw [one_mul]; exact le_max_left _ _)
  have aux_sym_1183 : S.aux_sym_6643 (c 0) * S.aux_sym_6643 (aux_sym_68 D c 1 2) ≤ E * n ^ 3 :=
    aux_le_lem_10032 aux_sym_3389 (bp 1 2) (le_max_right _ _)
  have aux_sym_6445 : S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 0 2) ≤ E * n ^ 3 :=
    aux_le_lem_10032 aux_sym_8407 (bp 0 2) (le_max_right _ _)
  have hdm := le_of_derivation_lem_38 S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, aux_sym_3657, aux_sym_3078, aux_sym_5336, aux_sym_1061, aux_sym_5270, h_step_11777] at hdm
  have hu : S.aux_sym_6643 (aux_sym_3 D (S.δ d) b 2 - aux_sym_3 D S.δ0 b 2) ≤ S.aux_sym_6643 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 aux_sym_1183) aux_sym_6445))
  have h_step_6922 : auxDef_6083 D (S.δ d) b - auxDef_6083 D S.δ0 b = b 0 ^ 7 *
      ((aux_sym_3 D (S.δ d) b 2 - aux_sym_3 D S.δ0 b 2) *
        ((aux_sym_3 D (S.δ d) b 2 - aux_sym_3 D S.δ0 b 2) + 2 * aux_sym_3 D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold auxDef_6083; ring
  have aux_sym_11028 : auxDef_6083 D S.δ0 b = (b 0 ^ 7 * aux_sym_3 D S.δ0 b 2 ^ 2 +
      aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3)) / b 2 ^ 14 := rfl
  rw [h_step_6922, aux_sym_11028]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have h_step_15944 : aux_sym S.aux_sym_6643 c ≤ 1 := he.le
  have h_step_51288 : (S.aux_sym_6643 (c 1) / n) ^ 7 ≤ aux_sym S.aux_sym_6643 c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr aux_sym_8407) 7
  have hq : S.aux_sym_6643 (b 0 ^ 7) = (S.aux_sym_6643 (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, aux_sym_5270, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.aux_sym_6643 (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, aux_sym_5555, aux_sym_7858]
  have hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 b 2) = S.aux_sym_6643 (aux_sym_3 D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine le_of_valuation_lem_386 S.aux_sym_6643 h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (h_step_51288.trans (pow_le_one₀ zero_le h_step_15944)) hu hm h1 fun hx => ?_
  have h_step_53449 : S.aux_sym_6643 16 * S.aux_sym_6643 16 = S.aux_sym_6643 256 := by rw [← map_mul]; norm_num
  have h_step_6129 : S.aux_sym_6643 16 * S.aux_sym_6643 16 * aux_sym S.aux_sym_6643 c ^ 7 * aux_sym_2 D S.aux_sym_6643 c * E ^ 3 ≤ x0 ^ 2 := by
    rw [h_step_53449]; exact h4
  have hlt := aux_lt_lem_977 h_step_51288 h_step_6129 hx
  have hbe : S.aux_sym_6643 (aux_sym_246 b) ≤ n ^ 8 := by
    unfold aux_sym_246
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, aux_sym_5270]; exact pow_le_pow_left₀ zero_le ((aux_sym_10091 _).trans (one_mul n).le) 8
    · rw [map_pow, aux_sym_5336]; exact pow_le_pow_left₀ zero_le ((aux_sym_10091 _).trans (one_mul n).le) 8
  have hsum : S.aux_sym_6643 (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, aux_sym_5555, aux_sym_7858, aux_sym_3657, aux_sym_3078, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, aux_sym_5270, h_step_11777, mul_assoc]
      exact mul_le_mul' hbe aux_sym_6445
  have hP : S.aux_sym_6643 (aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3)) ≤
      aux_sym_2 D S.aux_sym_6643 c * E * n ^ 13 := by
    rw [map_mul]
    calc S.aux_sym_6643 (aux_sym_68 D b 1 3) * S.aux_sym_6643 (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3)
        ≤ aux_sym_2 D S.aux_sym_6643 c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [h_step_11777]; exact bp 0 2) hsum
      _ = aux_sym_2 D S.aux_sym_6643 c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.aux_sym_6643 (b 0 ^ 7) * S.aux_sym_6643 (aux_sym_3 D S.δ0 b 2) ^ 2 =
      (S.aux_sym_6643 (c 1) / n) ^ 7 * (S.aux_sym_6643 (aux_sym_3 D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem le_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (he : aux_sym S.aux_sym_6643 c < 1) (x0 : Γ) (h2 : S.aux_sym_6643 2 < 1)
    (h1 : S.aux_sym_6643 64 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤ x0)
    (h3 : S.aux_sym_6643 256 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 4 ≤ x0 ^ 2) :
    aux_sym_4 S.aux_sym_6643 (aux_sym_634 3 c) * S.aux_sym_6643 (aux_decl_519 D (S.δ d) (aux_sym_634 3 c) - aux_decl_519 D S.δ0 (aux_sym_634 3 c)) ≤ x0 ∨
      S.aux_sym_6643 (aux_decl_519 D (S.δ d) (aux_sym_634 3 c) - aux_decl_519 D S.δ0 (aux_sym_634 3 c)) <
        S.aux_sym_6643 (aux_decl_519 D S.δ0 (aux_sym_634 3 c)) := by
  obtain ⟨aux_sym_7933, -, -, aux_sym_7858⟩ := lt_of_valuation_derivation_lem_5 S.aux_sym_6643 c hs he
  have hn : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le aux_sym_7933)
  obtain ⟨aux_sym_10091, aux_sym_3389, aux_sym_8407, bp, h_step_13397⟩ := le_of_valuation_derivation_lem_375 D S.aux_sym_6643 c hn
  rw [eq_of_valuation_lem_428]
  obtain ⟨b, hb⟩ : ∃ b, b = aux_sym_634 3 c := ⟨_, rfl⟩
  rw [← hb]
  have aux_sym_5270 : b 0 = c 3 := by rw [hb]; rfl
  have aux_sym_5336 : b 1 = c 2 := by rw [hb]; rfl
  have aux_sym_5555 : b 2 = c 1 := by rw [hb]; rfl
  have aux_sym_3657 : b 3 = c 0 := by rw [hb]; rfl
  have aux_sym_10698 : aux_sym_68 D b 1 2 = aux_sym_68 D c 2 1 := by rw [hb]; rfl
  have h_step_11777 : aux_sym_68 D b 1 3 = aux_sym_68 D c 2 0 := by rw [hb]; rfl
  have h_step_53994 : aux_sym_68 D b 2 3 = aux_sym_68 D c 1 0 := by rw [hb]; rfl
  set n := aux_sym_4 S.aux_sym_6643 c with hnd
  set E := max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) with hE
  have T1 : S.aux_sym_6643 (c 2) * S.aux_sym_6643 (aux_sym_68 D c 1 0) ≤ E * n ^ 3 :=
    aux_le_lem_10032 (aux_sym_10091 2) h_step_13397 (by rw [one_mul]; exact le_max_left _ _)
  have aux_sym_1183 : S.aux_sym_6643 (c 0) * S.aux_sym_6643 (aux_sym_68 D c 2 1) ≤ E * n ^ 3 :=
    aux_le_lem_10032 aux_sym_3389 (bp 2 1) (le_max_right _ _)
  have aux_sym_6445 : S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 2 0) ≤ E * n ^ 3 :=
    aux_le_lem_10032 aux_sym_8407 (bp 2 0) (le_max_right _ _)
  have hdm := le_of_derivation_lem_38 S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, aux_sym_3657, aux_sym_10698, aux_sym_5555, h_step_11777, aux_sym_5336, h_step_53994] at hdm
  have hu : S.aux_sym_6643 (aux_sym_3 D (S.δ d) b 0 - aux_sym_3 D S.δ0 b 0) ≤ S.aux_sym_6643 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le aux_sym_1183 aux_sym_6445) T1))
  have h_step_6922 : aux_decl_519 D (S.δ d) b - aux_decl_519 D S.δ0 b = 1 *
      ((aux_sym_3 D (S.δ d) b 0 - aux_sym_3 D S.δ0 b 0) *
        ((aux_sym_3 D (S.δ d) b 0 - aux_sym_3 D S.δ0 b 0) + 2 * aux_sym_3 D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold aux_decl_519; ring
  have aux_sym_11028 : aux_decl_519 D S.δ0 b = (1 * aux_sym_3 D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) / b 0 ^ 7 := by
    unfold aux_decl_519; ring
  rw [h_step_6922, aux_sym_11028]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.aux_sym_6643 (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.aux_sym_6643 (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, aux_sym_5270, aux_sym_7858]
  have hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 b 0) = S.aux_sym_6643 (aux_sym_3 D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine le_of_valuation_lem_386 S.aux_sym_6643 h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have h_step_53449 : S.aux_sym_6643 16 * S.aux_sym_6643 16 = S.aux_sym_6643 256 := by rw [← map_mul]; norm_num
  have h_step_54981 : S.aux_sym_6643 16 * S.aux_sym_6643 16 * E ^ 4 ≤ x0 ^ 2 := by rw [h_step_53449]; exact h3
  have h_step_45233 := aux_lt_lem_375 h_step_54981 (by rwa [one_mul] at hx)
  have h_step_2949 : E * n ^ 3 < S.aux_sym_6643 (aux_sym_3 D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right h_step_45233 hn3
  rw [← hm] at h_step_2949
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, aux_sym_5336, aux_sym_5555, h_step_11777, h_step_53994]
  calc S.aux_sym_6643 (c 2) * S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 2 0) * S.aux_sym_6643 (aux_sym_68 D c 1 0)
      = (S.aux_sym_6643 (c 2) * S.aux_sym_6643 (aux_sym_68 D c 1 0)) * (S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 aux_sym_6445
    _ < S.aux_sym_6643 (aux_sym_3 D S.δ0 b 0) * S.aux_sym_6643 (aux_sym_3 D S.δ0 b 0) := aux_lt_lem_1283 h_step_2949

theorem of_derivation_lem_266 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (he : aux_sym S.aux_sym_6643 c < 1) (x0 : Γ)
    (h1 : S.aux_sym_6643 64 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤ x0)
    (h3 : S.aux_sym_6643 256 * max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.aux_sym_6643 256 * aux_sym S.aux_sym_6643 c ^ 7 * aux_sym_2 D S.aux_sym_6643 c *
      max (aux_sym_2030 D S.aux_sym_6643 c) (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    aux_sym_6360 (max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) x0) =
      aux_sym_6360 (max (aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) x0) := by
  have h2 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, aux_sym_7858⟩ := lt_of_valuation_derivation_lem_5 S.aux_sym_6643 c hs he
  rcases hk with rfl | rfl
  · have t0 := iff_of_derivation_lem_17 S d c hs.eq (hs.ne 0) he 1 0
    have t2 := iff_of_derivation_lem_17 S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.aux_sym_6643 (aux_sym_634 1 c 0) = aux_sym_4 S.aux_sym_6643 (aux_sym_634 1 c) := by
      rw [eq_of_valuation_lem_428]; exact l1.ne
    have y2 : S.aux_sym_6643 (aux_sym_634 1 c 2) = aux_sym_4 S.aux_sym_6643 (aux_sym_634 1 c) := by
      rw [eq_of_valuation_lem_428]; exact aux_sym_7858
    unfold aux_sym_8363
    rw [if_neg n0, if_neg (mt t0.mp n0), if_pos y2, if_pos (t2.mpr y2)]
    exact eq_of_derivation_lem_216 S d _ x0 _ _ (le_of_derivation_lem_23 S d c hs he x0 h2 h1 h4)
  · have t0 := iff_of_derivation_lem_17 S d c hs.eq (hs.ne 0) he 3 0
    have aux_sym_3129 : S.aux_sym_6643 (aux_sym_634 3 c 0) = aux_sym_4 S.aux_sym_6643 (aux_sym_634 3 c) := by
      rw [eq_of_valuation_lem_428]; exact aux_sym_7858
    unfold aux_sym_8363
    rw [if_pos aux_sym_3129, if_pos (t0.mpr aux_sym_3129)]
    exact eq_of_derivation_lem_216 S d _ x0 _ _ (le_of_derivation_lem_2 S d c hs he x0 h2 h1 h3)

theorem eq_of_valuation_lem_183 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h_step_21241, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_step_21241, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem aux_le_lem_5631 (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem eq_of_valuation_derivation_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (aux_sym_68 D a j i) = w (aux_sym_68 D a i j) := by
  rw [show aux_sym_68 D a j i = -aux_sym_68 D a i j by unfold aux_sym_68; ring, Valuation.map_neg]

theorem of_derivation_lem_95 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : aux_sym_9970 D c) (k : Fin 4) : aux_sym_9970 D (aux_sym_634 k c) := by
  obtain ⟨heq, aux_sym_8036, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [aux_sym_634, aux_sym_648] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [aux_sym_634, aux_sym_648, aux_sym_8036]
  · fin_cases k
    · exact ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => aux_sym_9003 h.symm, fun h => aux_sym_6212 (by linear_combination heq + h),
        fun h => aux_sym_2337 (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => aux_sym_9003 (by linear_combination heq + h), fun h => aux_sym_6212 h.symm,
        fun h => aux_sym_2337 (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => aux_sym_9003 (by linear_combination heq - h),
        fun h => aux_sym_6212 (by linear_combination heq - h),
        fun h => aux_sym_2337 (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [aux_sym_634, aux_sym_648] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem eq_of_valuation_lem_114 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (aux_sym_246 (aux_sym_634 k c)) = w (aux_sym_246 c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem eq_of_valuation_derivation_lem_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : aux_sym_6 D w (aux_sym_634 k c) = aux_sym_6 D w c := by
  unfold aux_sym_6
  rw [eq_of_valuation_lem_428]
  congr 1
  fin_cases k
  · rfl
  · show max (w (aux_sym_68 D c 1 0)) (w (aux_sym_68 D c 3 2)) = max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3))
    rw [eq_of_valuation_derivation_lem_262 D w c 0 1, eq_of_valuation_derivation_lem_262 D w c 2 3]
  · show max (w (aux_sym_68 D c 2 3)) (w (aux_sym_68 D c 0 1)) = max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3))
    exact max_comm _ _
  · show max (w (aux_sym_68 D c 3 2)) (w (aux_sym_68 D c 1 0)) = max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3))
    rw [eq_of_valuation_derivation_lem_262 D w c 2 3, eq_of_valuation_derivation_lem_262 D w c 0 1, max_comm]

theorem of_derivation_lem_13 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : aux_sym_9970 D c) (hr : aux_sym_644 D S.aux_sym_6643 S.δ0 c) (he : ¬ aux_sym S.aux_sym_6643 c < 1)
    (hnd : ¬ aux_decl_607 D S.aux_sym_6643 S.δ0 c) (X : Γ) (hX : aux_sym_2658 D S.aux_sym_6643 S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    aux_sym_6360 (max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) (S.aux_sym_6643 2 * X)) := by
  have h2 : S.aux_sym_6643 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.aux_sym_6643 (c i) ≤ aux_sym_4 S.aux_sym_6643 c := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ i)
  have hnpos : 0 < aux_sym_4 S.aux_sym_6643 c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : aux_sym_4 S.aux_sym_6643 c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold aux_sym_644 at hr'
  rw [if_neg he] at hr'
  obtain ⟨h_step_30052, hnb, hnn, hjm⟩ := hr'
  have h_step_51421 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = aux_sym_4 S.aux_sym_6643 c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold aux_sym; rw [div_lt_one₀ hnpos]; exact hlt
  have h_step_41031 : aux_sym_4 S.aux_sym_6643 (aux_sym_648 c) = aux_sym_4 S.aux_sym_6643 c := eq_of_valuation_lem_428 S.aux_sym_6643 c 2
  have h_step_38127 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = aux_sym_4 S.aux_sym_6643 c := by
    unfold aux_sym at h_step_30052
    rw [h_step_41031] at h_step_30052
    exact (div_eq_one_iff_eq hn).mp h_step_30052
  have h_step_53955 : S.aux_sym_6643 (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 S.aux_sym_6643 c ^ 8 := by
    unfold aux_sym_5 at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := eq_of_valuation_lem_183 S.aux_sym_6643 _ _ _ h_step_51421 h_step_53955
  have h_step_19822 : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 S.aux_sym_6643 c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_183 S.aux_sym_6643 _ _ _ h_step_38127 h_step_19822
  have aux_sym_3246 : ∀ i, S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact aux_sym_7858
  have hem : aux_sym S.aux_sym_6643 c = 1 := by unfold aux_sym; rw [h_step_51421, div_self hn]
  have h_step_47722 : (S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2) ^ 2 < X ^ 2 := by
    unfold aux_decl_607 at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have h_step_25101 : S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2 ≤ X := aux_le_lem_5631 _ _ h_step_47722.le
  have h_step_3163 : aux_sym_7 D S.aux_sym_6643 c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold aux_sym_2658
    exact (le_max_right _ _).trans (le_max_left _ _)
  have h_step_9995 : S.aux_sym_6643 8 ≤ S.aux_sym_6643 2 := by
    have e : S.aux_sym_6643 8 = S.aux_sym_6643 2 * (S.aux_sym_6643 2 * S.aux_sym_6643 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨h_step_28368, h_step_7206, h_step_54054⟩ := (eq_of_valuation_derivation_lem_21 D S.aux_sym_6643 S.δ0 c).1 k
  have h_step_53090 : aux_sym_4 S.aux_sym_6643 (aux_sym_634 k c) ≠ 0 := by rw [h_step_28368]; exact hn
  have h_step_17012 : ∀ i, S.aux_sym_6643 (aux_sym_634 k c i) = aux_sym_4 S.aux_sym_6643 (aux_sym_634 k c) := by
    intro i
    rw [h_step_28368]
    fin_cases k <;> fin_cases i <;> exact aux_sym_3246 _
  have emb : aux_sym S.aux_sym_6643 (aux_sym_634 k c) = 1 := by
    unfold aux_sym; rw [h_step_17012 0, h_step_17012 1, max_self, div_self h_step_53090]
  have h_step_42796 : ¬ aux_sym S.aux_sym_6643 (aux_sym_634 k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have h_step_24952 : aux_sym S.aux_sym_6643 (aux_sym_648 (aux_sym_634 k c)) = 1 := by
    have hA : aux_sym_4 S.aux_sym_6643 (aux_sym_648 (aux_sym_634 k c)) = aux_sym_4 S.aux_sym_6643 (aux_sym_634 k c) :=
      eq_of_valuation_lem_428 S.aux_sym_6643 (aux_sym_634 k c) 2
    have hM : max (S.aux_sym_6643 (aux_sym_648 (aux_sym_634 k c) 0)) (S.aux_sym_6643 (aux_sym_648 (aux_sym_634 k c) 1)) =
        aux_sym_4 S.aux_sym_6643 (aux_sym_634 k c) := by
      show max (S.aux_sym_6643 (aux_sym_634 k c 2)) (S.aux_sym_6643 (aux_sym_634 k c 3)) = _
      rw [h_step_17012 2, h_step_17012 3, max_self]
    unfold aux_sym
    rw [hA, hM, div_self h_step_53090]
  have h_step_5930 : aux_sym_5 S.aux_sym_6643 (aux_sym_634 k c) = aux_sym_5 S.aux_sym_6643 c := by
    unfold aux_sym_5; rw [eq_of_valuation_lem_114 S.aux_sym_6643 c heq k, h_step_28368]
  have aux_sym_9763 : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c) := by
    unfold aux_sym_644
    rw [if_neg h_step_42796]
    refine ⟨h_step_24952, h_step_5930 ▸ hnb, ?_, ?_⟩
    · rw [eq_of_valuation_derivation_lem_118, h_step_7206]; exact hnn
    · rw [h_step_54054, h_step_7206]; exact hjm
  have posb : aux_sym_7 D S.aux_sym_6643 (aux_sym_634 k c) = aux_sym_7 D S.aux_sym_6643 c := by
    unfold aux_sym_7; rw [h_step_7206, h_step_5930, emb, hem]
  have aux_sym_8090 := of_derivation_lem_95 c hs k
  have h_step_8670 : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 (aux_sym_634 k c) *
      max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 (aux_sym_634 k c)) (S.aux_sym_6643 2 * aux_sym_9735 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) ≤
      S.aux_sym_6643 2 * X := by
    rw [h_step_7206, h_step_54054]
    calc S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_9735 D S.aux_sym_6643 S.δ0 c)
        ≤ S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * (S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' h_step_9995 le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.aux_sym_6643 8 * (S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.aux_sym_6643 2 * X := mul_le_mul' h_step_9995 h_step_25101
  obtain ⟨aux_sym_10311, aux_sym_519, h_step_10525⟩ := le_of_derivation_lem_52 S d (aux_sym_634 k c) (S.aux_sym_6643 2 * X) h_step_8670
  have h_step_53187 : max (aux_sym_7 D S.aux_sym_6643 (aux_sym_634 k c)) ((S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 (aux_sym_634 k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, h_step_7206]; exact max_le h_step_3163 h_step_47722.le
  have aux_sym_410 : aux_sym_4 S.aux_sym_6643 (aux_sym_634 k c) *
      S.aux_sym_6643 (aux_decl_519 D S.δ0 (aux_sym_634 k c) - auxDef_6083 D S.δ0 (aux_sym_634 k c)) ≤ S.aux_sym_6643 2 * X := by
    refine aux_le_lem_5631 _ _ ((le_of_valuation_derivation_lem_107 hR D S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 _ aux_sym_8090 aux_sym_9763 h_step_42796).trans ?_)
    rw [mul_pow (S.aux_sym_6643 2) X]; exact mul_le_mul' le_rfl h_step_53187
  have aux_sym_987 : aux_sym_4 S.aux_sym_6643 (aux_sym_634 k c) * S.aux_sym_6643 (aux_decl_519 D S.δ0 (aux_sym_634 k c) -
      auxDef_6083 D S.δ0 ![aux_sym_634 k c 0, aux_sym_634 k c 2, aux_sym_634 k c 1, aux_sym_634 k c 3]) ≤ S.aux_sym_6643 2 * X := by
    refine aux_le_lem_5631 _ _ ((le_of_valuation_derivation_lem_141 hR D S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 _ aux_sym_8090 aux_sym_9763 h_step_42796).trans ?_)
    rw [mul_pow (S.aux_sym_6643 2) X]; exact mul_le_mul' le_rfl h_step_53187
  exact eq_of_derivation_lem_606 S d (aux_sym_634 k c) aux_sym_8090.eq (S.aux_sym_6643 2 * X) (fun h => Or.inl (aux_sym_10311 h))
    (fun h => Or.inl (aux_sym_519 h)) (fun h _ => Or.inl (h_step_10525 h)) (fun _ _ => aux_sym_410) (fun _ _ _ => aux_sym_987)
    (fun h => absurd (h_step_17012 0) h.ne)

theorem aux_le_lem_988 {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem ne_zero_of_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : aux_sym_9970 D c) (k : Fin 4) :
    (aux_sym_634 k c 0 ^ 8 + aux_sym_634 k c 3 ^ 8 = aux_sym_634 k c 1 ^ 8 + aux_sym_634 k c 2 ^ 8) ∧
      ∀ j, aux_sym_634 k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [aux_sym_634, aux_sym_648] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [aux_sym_634, aux_sym_648, n]

theorem of_derivation_lem_257 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : aux_sym_9970 D c) (X : Γ) (hX : max (aux_sym_2 D S.aux_sym_6643 c) (aux_sym_9735 D S.aux_sym_6643 S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    aux_sym_6360 (max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) (S.aux_sym_6643 2 * X)) := by
  obtain ⟨heq, aux_sym_8036⟩ := ne_zero_of_derivation_lem_26 hs k
  set c' := aux_sym_634 k c with hc'
  have hM := aux_le_lem_988 hX
  obtain ⟨hnA, hep, hjm⟩ := (eq_of_valuation_derivation_lem_21 D S.aux_sym_6643 S.δ0 c).1 k
  obtain ⟨-, h_step_56179, sep, h_step_46978, h_step_52262⟩ := eq_of_valuation_derivation_lem_21 D S.aux_sym_6643 S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.aux_sym_6643 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_step_9995 : S.aux_sym_6643 8 ≤ S.aux_sym_6643 2 := by
    have aux_sym_8291 : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [aux_sym_8291, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (aux_sym_2 D S.aux_sym_6643 c) (aux_sym_9735 D S.aux_sym_6643 S.δ0 c) with h_step_20107
  have hbound : ∀ y : Γ, y ≤ S.aux_sym_6643 2 * max (aux_sym_2 D S.aux_sym_6643 c') (aux_sym_9735 D S.aux_sym_6643 S.δ0 c') ^ 2 →
      y ≤ S.aux_sym_6643 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c' * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c') (S.aux_sym_6643 2 * aux_sym_9735 D S.aux_sym_6643 S.δ0 c') ≤
      S.aux_sym_6643 2 * X := by
    rw [hep, hjm]
    have a1 : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c ≤ M :=
      (mul_le_of_le_one_left' (h_step_9995.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_9735 D S.aux_sym_6643 S.δ0 c) ≤ S.aux_sym_6643 2 * M :=
      max_le ((mul_le_mul_left h_step_9995 _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c * max (S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 c) (S.aux_sym_6643 2 * aux_sym_9735 D S.aux_sym_6643 S.δ0 c)
        ≤ M * (S.aux_sym_6643 2 * M) := mul_le_mul' a1 a2
      _ = S.aux_sym_6643 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.aux_sym_6643 2 * X := mul_le_mul_right hM _
  obtain ⟨aux_sym_10311, aux_sym_519, h_step_10525⟩ := le_of_derivation_lem_52 S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine eq_of_derivation_lem_606 S d c' heq _ (fun h => Or.inl (aux_sym_10311 h)) (fun h => Or.inl (aux_sym_519 h))
    (fun h _ => Or.inl (h_step_10525 h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (le_of_valuation_derivation_lem_213 hR D S.aux_sym_6643 S.δ0 aux_sym_4595 S.aux_sym_1668 c' heq aux_sym_8036 h0 h2)
  · intro h0 h1 _
    have := le_of_valuation_derivation_lem_213 hR D S.aux_sym_6643 S.δ0 aux_sym_4595 S.aux_sym_1668 ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [aux_sym_8036])
      (by simpa [h_step_56179] using h0) (by simpa [h_step_56179] using h1)
    rw [h_step_56179, sep, h_step_46978, h_step_52262] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (le_of_valuation_derivation_lem_76 hR D S.aux_sym_6643 S.δ0 aux_sym_4595 S.aux_sym_1668 c' heq aux_sym_8036 h0 h1 h2)

theorem aux_eq_lem_14039 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem aux_le_lem_7118 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem aux_lt_lem_767 {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem eq_of_valuation_derivation_lem_178 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    aux_sym_2 D w b = aux_sym_2 D w a := by
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D b i j) = w (aux_sym_68 D a (σ i) (σ j)) := by
    intro i j
    have e : aux_sym_68 D b i j = u i * u j * aux_sym_68 D a (σ i) (σ j) := by
      simp only [aux_sym_68, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have aux_sym_6589 : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : aux_sym_4 w b = aux_sym_4 w a := by
    unfold aux_sym_4
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (aux_sym_6589 i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (aux_sym_6589 j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (aux_sym_7039 q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := aux_sym_7039 i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold aux_sym_2
  rw [hn, hs]

theorem eq_of_valuation_derivation_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have aux_sym_8753 : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact eq_of_valuation_derivation_lem_178 D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425])
  · exact eq_of_valuation_derivation_lem_178 D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
  · exact eq_of_valuation_derivation_lem_178 D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425])
  · exact eq_of_valuation_derivation_lem_178 D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
  · exact eq_of_valuation_derivation_lem_178 D w a _ _ ![0, 3, 2, 1] (by decide) aux_sym_8753 d2
      (by intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425])
  · exact eq_of_valuation_derivation_lem_178 D w a _ _ ![2, 1, 0, 3] (by decide) aux_sym_8753 d2
      (by intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])

theorem aux_le_lem_4707 (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have aux_sym_5630 : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have aux_sym_8244 : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (aux_sym_5630 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, aux_sym_8244, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (aux_sym_5630 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (aux_sym_5630 2) h2)
      _ = t * X := by rw [one_mul]
  · have h_step_33036 : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl h_step_33036) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := aux_sym_8244

theorem alg_hom_le_of_derivation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hX : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hq : (aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ∧
        aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ∧
        ¬ aux_decl_607 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) ∨
      ¬ ∃ q', aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q')) :
    S.aux_sym_6643 64 * max (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))
        (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2 ≤
      S.aux_sym_6643 2 * X ∧
    S.aux_sym_6643 16 * max (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))
        (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) *
        aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) 2 ≤ S.aux_sym_6643 2 * X ∧
    S.aux_sym_6643 256 * max (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))
        (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 4 ≤
      (S.aux_sym_6643 2 * X) ^ 2 ∧
    S.aux_sym_6643 256 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 7 * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) *
        max (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))
          (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 3 ≤
      (S.aux_sym_6643 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.aux_sym_6643 (algebraMap K F z) = 1 :=
    aux_eq_lem_14039 (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := eq_of_valuation_derivation_lem_40 D S.aux_sym_6643 a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.aux_sym_6643 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_step_504 : S.aux_sym_6643 64 = S.aux_sym_6643 2 ^ 6 := by rw [← map_pow]; norm_num
  have h_step_17156 : S.aux_sym_6643 16 = S.aux_sym_6643 2 ^ 4 := by rw [← map_pow]; norm_num
  have h_step_51120 : S.aux_sym_6643 256 = S.aux_sym_6643 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := aux_sym_78 a (algebraMap K F z) q with h_step_48490
  have hpe : aux_sym_2030 D S.aux_sym_6643 b ≤ aux_sym_2 D S.aux_sym_6643 b := by
    unfold aux_sym_2030 aux_sym_2
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.aux_sym_6643 2 * max (aux_sym_2030 D S.aux_sym_6643 b) (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 ≤ X ∧
      S.aux_sym_6643 2 * (max (aux_sym_2030 D S.aux_sym_6643 b) (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) * aux_sym_6281 D S.aux_sym_6643 S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold aux_sym_644 at hr
      rw [if_pos he] at hr
      have hE : max (aux_sym_2030 D S.aux_sym_6643 b) (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) = aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b :=
        max_eq_right hr.1.le
      unfold aux_decl_607 at hnd
      have hlt : S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 < X :=
        aux_lt_lem_767 ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have aux_sym_8036 : ∃ q', aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold aux_sym_5675 at hX
      rw [dif_neg hno, dif_pos aux_sym_8036] at hX
      have hc : aux_sym_8036.choose = q := eq_of_valuation_derivation_lem_29 S.aux_sym_6643 a _ hζ hs _ _ aux_sym_8036.choose_spec he
      rw [hc] at hX
      change max (aux_sym_2030 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 a) (aux_sym_6281 D S.aux_sym_6643 S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := aux_le_lem_7118 hX
      rw [← hep] at hM
      have hnr : ¬ aux_sym_644 D S.aux_sym_6643 S.δ0 b := fun h => hno ⟨q, h⟩
      unfold aux_sym_644 at hnr
      rw [if_pos he] at hnr
      have hsq : max (aux_sym_2030 D S.aux_sym_6643 b) (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 ≤ X := by
        rcases le_or_gt (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) (aux_sym_2030 D S.aux_sym_6643 b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b ≤ aux_sym_6281 D S.aux_sym_6643 S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : aux_sym_6281 D S.aux_sym_6643 S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (aux_sym_2030 D S.aux_sym_6643 b) (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b)) (aux_sym_6281 D S.aux_sym_6643 S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [h_step_504, h_step_17156, h_step_51120]
  exact aux_le_lem_4707 _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end IntermediateFieldValuationNs18


theorem alg_hom_of_derivation_lem_13 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q')) ∧
        (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q') →
      ¬ aux_decl_607 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q')) :
    aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) (S.aux_sym_6643 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.aux_sym_6643 2 < 1 := S.small
  have aux_sym_9176 := hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h2 S.aux_sym_1668 hζ hs
  have hx0 : S.aux_sym_6643 2 * X ≠ 0 := mul_ne_zero ((S.aux_sym_6643.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, aux_sym_6360 (max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) (S.aux_sym_6643 2 * X))) →
      aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) c) (S.aux_sym_6643 2 * X)) =
        aux_sym_6360 (max (finsetDef_69 D S.aux_sym_6643 S.δ0 c) (S.aux_sym_6643 2 * X)) :=
    fun c h => eq_of_valuation_derivation_lem_226 D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have h_step_20949 : ∀ q' : Fin 3 × Bool, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q') < 1 →
      ((aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q') ∧
        aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q') ∧
        ¬ aux_decl_607 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q'')) →
      aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q')) (S.aux_sym_6643 2 * X)) =
        aux_sym_6360 (max (finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q')) (S.aux_sym_6643 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := IntermediateFieldValuationNs18.alg_hom_le_of_derivation_lem_8 S a z X hz hs hB.2.2.1 q' he hc
    have aux_sym_9897 := (aux_sym_9176 q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact IntermediateFieldValuationNs18.of_derivation_lem_246 S d _ aux_sym_9897 he _ l1 aux_sym_1247 k hk
    · exact IntermediateFieldValuationNs18.of_derivation_lem_266 S d _ aux_sym_9897 he _ l1 aux_sym_2187 aux_sym_3490 k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨aux_sym_2439, h_step_37749⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), finsetDef_69 D w δ (aux_sym_78 a (algebraMap K F z) (i, t)) =
        finsetDef_69 D w δ (aux_sym_78 a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [eq_of_valuation_derivation_lem_137 D w δ a _ i t, eq_of_valuation_derivation_lem_137 D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((aux_sym_9176 (i, s)).2 hr).1
    have h_step_320 := hnd (i, s) hr
    by_cases he : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < 1
    · exact h_step_20949 (i, s) he (Or.inl ⟨hr, hxz, h_step_320⟩)
    · have hz2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => IntermediateFieldValuationNs18.of_derivation_lem_13 hR S d _ (aux_sym_9176 (i, s)).1 hr he h_step_320 X hz2 k
  · exact h_step_20949 (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ aux_sym_2439
    rw [aux_eq_lem_4310]
    have hx : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
        max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
      unfold aux_sym_5675
      rw [dif_neg hno, dif_neg (fun ⟨q', h⟩ => h_step_37749 q' h)]
    have h_step_15949 : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => IntermediateFieldValuationNs18.of_derivation_lem_257 hR S d a hs X h_step_15949 k

theorem finset_eq_lem_99 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def auxDef_8139 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem aux_eq_lem_6786 {F : Type} (b : Fin 4 → F) :
    aux_sym_648 b = fun i => b (auxDef_8139 i) := by
  funext i; fin_cases i <;> rfl

theorem aux_eq_lem_7328 {F : Type} (b : Fin 4 → F) : aux_sym_648 (aux_sym_648 b) = b := by
  funext i; fin_cases i <;> rfl

theorem eq_of_valuation_lem_469 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
  rw [aux_eq_lem_6786]
  exact finset_eq_lem_99 auxDef_8139 (fun i => w (b i))

theorem eq_of_valuation_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_2 D w (aux_sym_648 b) = aux_sym_2 D w b := by
  unfold aux_sym_2
  rw [eq_of_valuation_lem_469, aux_eq_lem_6786]
  congr 1
  exact finset_eq_lem_99 (Equiv.prodCongr auxDef_8139 auxDef_8139)
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))

theorem eq_of_valuation_derivation_lem_349 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    aux_sym_2 D w (aux_sym_389 s b) = aux_sym_2 D w b := by
  cases s
  · simp [aux_sym_389]
  · simpa [aux_sym_389] using eq_of_valuation_derivation_lem_47 D w b

theorem eq_of_valuation_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    aux_sym_2 D w (aux_sym_78 a ζ (i, t)) = aux_sym_2 D w (aux_sym_78 a ζ (i, t')) :=
  (eq_of_valuation_derivation_lem_349 D w (aux_sym_425 ζ i a) t).trans (eq_of_valuation_derivation_lem_349 D w (aux_sym_425 ζ i a) t').symm

theorem aux_eq_lem_7190 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : aux_sym_78 a ζ (i, t') = aux_sym_648 (aux_sym_78 a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [aux_sym_78, aux_sym_389, aux_eq_lem_7328]

theorem le_of_valuation_lem_164 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym w b ≤ 1 := by
  unfold aux_sym
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem ne_zero_of_valuation_lem_33 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : aux_sym_4 w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ aux_sym_4 w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem ne_zero_of_valuation_lem_43 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : aux_sym w b ≠ 0 := by
  unfold aux_sym
  refine div_ne_zero ?_ (ne_zero_of_valuation_lem_33 w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem ne_zero_of_valuation_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : aux_sym_68 D b 0 1 ≠ 0) :
    aux_sym_2 D w b ≠ 0 := by
  unfold aux_sym_2
  refine div_ne_zero ?_ (pow_ne_zero 2 (ne_zero_of_valuation_lem_33 w b h))
  have h1 : w (aux_sym_68 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (aux_sym_68 D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem aux_lem_12216 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x = aux_sym_6360 y) : AuxNs2139 x y :=
  ⟨iff_of_false hx hy, h⟩

theorem eq_of_valuation_derivation_lem_98 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : aux_sym_9970 D a)
    (i : Fin 3) (t t' : Bool) (h_step_36891 : t ≠ t') (h : aux_sym_644 D w δ (aux_sym_78 a ζ (i, t)))
    (h' : aux_sym_644 D w δ (aux_sym_78 a ζ (i, t'))) : aux_sym w (aux_sym_78 a ζ (i, t)) = 1 := by
  have fl : aux_sym_78 a ζ (i, t') = aux_sym_648 (aux_sym_78 a ζ (i, t)) := aux_eq_lem_7190 a ζ i t t' h_step_36891
  by_cases hl : aux_sym w (aux_sym_78 a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : aux_sym w (aux_sym_78 a ζ (i, t')) < 1
    · exact h_step_36891 (congrArg Prod.snd (eq_of_valuation_derivation_lem_29 w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [aux_sym_644, if_neg hl', fl, aux_eq_lem_7328] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [aux_sym_644, if_neg hl, ← fl] at h
    rw [aux_sym_644, if_neg (by rw [h.1]; exact lt_irrefl 1), fl, aux_eq_lem_7328] at h'
    exact h'.1

theorem iff_of_valuation_derivation_lem_5 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : aux_sym_9970 D a) (i : Fin 3) (t : Bool) (h : aux_sym_644 D w δ (aux_sym_78 a ζ (i, t))) :
    (∃ q, aux_sym_644 D w δ (aux_sym_78 a ζ q) ∧ aux_decl_607 D w δ (aux_sym_78 a ζ q)) ↔ aux_decl_607 D w δ (aux_sym_78 a ζ (i, t)) := by
  have h_step_29593 := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((h_step_29593 (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : aux_sym_2658 D w δ (aux_sym_78 a ζ (i, t')) = aux_sym_2658 D w δ (aux_sym_78 a ζ (i, t)) :=
      ((h_step_29593 (i, t')).2 hr).1.symm.trans ((h_step_29593 (i, t)).2 h).1
    have hep : aux_sym_2 D w (aux_sym_78 a ζ (i, t')) = aux_sym_2 D w (aux_sym_78 a ζ (i, t)) := eq_of_valuation_derivation_lem_31 D w a ζ i t' t
    have hem : aux_sym w (aux_sym_78 a ζ (i, t')) = aux_sym w (aux_sym_78 a ζ (i, t)) := by
      by_cases h_step_36891 : t' = t
      · rw [h_step_36891]
      · rw [eq_of_valuation_derivation_lem_98 w δ a ζ hζ hs i t' t h_step_36891 hr h,
          eq_of_valuation_derivation_lem_98 w δ a ζ hζ hs i t t' (Ne.symm h_step_36891) h hr]
    unfold aux_decl_607 at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem aux_eq_zero_lem_1664 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [aux_sym_9748]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [aux_sym_9748]
  rw [aux_lem_10337 h1 h2, hx, hy, add_zero]

theorem aux_eq_zero_lem_2144 {x : Γ} (hx : aux_sym_9748 x = 0) : aux_sym_9748 x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [aux_sym_9748]
  rw [aux_eq_lem_4225 h1, hx, neg_zero]

theorem aux_eq_zero_lem_1528 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact aux_eq_zero_lem_1664 hx (aux_eq_zero_lem_2144 hy)

theorem aux_eq_zero_lem_692 {x : Γ} (hx : aux_sym_9748 x = 0) (n : ℕ) : aux_sym_9748 (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := aux_lem_10337 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_1664 ih hx

theorem aux_eq_zero_lem_1699 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem eq_zero_of_finset_lem_46 {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, aux_sym_9748 (f i) = 0) :
    aux_sym_9748 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [aux_sym_9748]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact aux_eq_zero_lem_1699 (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem ne_zero_of_valuation_derivation_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : aux_sym_68 D b 0 1 ≠ 0) :
    aux_sym_6 D w b ≠ 0 := by
  unfold aux_sym_6
  refine div_ne_zero ?_ (pow_ne_zero 2 (ne_zero_of_valuation_lem_33 w b h))
  have h1 : w (aux_sym_68 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem eq_of_derivation_lem_330 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (hb : aux_sym_9970 D b)
    (h : aux_sym_6360 (aux_sym_2658 D S.aux_sym_6643 S.δ0 b) = aux_sym_6360 ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2)) :
    aux_sym_2658 D S.aux_sym_6643 S.δ0 b = (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2 := by
  have hw := S.aux_sym_4058
  have hA : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 b) = 0 := eq_zero_of_finset_lem_46 _ fun i _ => hw _
  have hnn : aux_sym_9748 (aux_sym_6 D S.aux_sym_6643 b) = 0 :=
    aux_eq_zero_lem_1528 (aux_eq_zero_lem_1699 (hw _) (hw _)) (aux_eq_zero_lem_692 hA 2)
  have hep : aux_sym_9748 (aux_sym_2 D S.aux_sym_6643 b) = 0 :=
    aux_eq_zero_lem_1528 (eq_zero_of_finset_lem_46 _ fun i _ => hw _) (aux_eq_zero_lem_692 hA 2)
  have hem : aux_sym_9748 (aux_sym S.aux_sym_6643 b) = 0 := aux_eq_zero_lem_1528 (aux_eq_zero_lem_1699 (hw _) (hw _)) hA
  have hnb : aux_sym_9748 (aux_sym_5 S.aux_sym_6643 b) = 0 := aux_eq_zero_lem_1528 (hw _) (aux_eq_zero_lem_692 hA 8)
  have hpos : aux_sym_9748 (aux_sym_7 D S.aux_sym_6643 b) = 0 :=
    aux_eq_zero_lem_1528 (aux_eq_zero_lem_1664 (aux_eq_zero_lem_692 hep 4) (aux_eq_zero_lem_692 hnb 2))
      (aux_eq_zero_lem_1664 (aux_eq_zero_lem_692 hem 4)
        (aux_eq_zero_lem_1699 hnb (aux_eq_zero_lem_1664 (hw _) (aux_eq_zero_lem_692 hem 8))))
  have hz : aux_sym_9748 (aux_sym_2658 D S.aux_sym_6643 S.δ0 b) = 0 := by
    unfold aux_sym_2658
    refine aux_eq_zero_lem_1699 (aux_eq_zero_lem_1699 (aux_eq_zero_lem_692
      (aux_eq_zero_lem_1664 hnn hep) 2) hpos) ?_
    split_ifs
    · exact aux_eq_zero_lem_692 (hw _) 2
    · simp [aux_sym_9748]
  have hr : aux_sym_9748 ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2) = 0 :=
    aux_eq_zero_lem_692 (aux_eq_zero_lem_1664 (hw _) (aux_eq_zero_lem_692
      (aux_eq_zero_lem_1664 hem hep) 2)) 2
  have hp : aux_sym_68 D b 0 1 ≠ 0 := hb.aux_sym_8187 0 1 (by decide)
  have nz : aux_sym_2658 D S.aux_sym_6643 S.δ0 b ≠ 0 := by
    have h1 : (aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (ne_zero_of_valuation_derivation_lem_40 D _ b (hb.ne 0) hp)
        (ne_zero_of_valuation_derivation_lem_13 D _ b (hb.ne 0) hp))
    have h2 : (aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 ≤ aux_sym_2658 D S.aux_sym_6643 S.δ0 b := by
      unfold aux_sym_2658; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have aux_sym_10648 : (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (ne_zero_of_valuation_lem_43 _ b (hb.ne 0))
        (ne_zero_of_valuation_derivation_lem_13 D _ b (hb.ne 0) hp))))
  exact aux_eq_lem_3879 nz aux_sym_10648 h (hz.trans hr.symm)

def derivationAlgHomDef_13 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), AuxNs297 → Choice → auxDef_34 → z ^ 8 = -1 →
    aux_sym_9970 D a → AuxNs203 S a (algebraMap K F z) X →
    aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (q.1, t0)) →
    aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (q.1, t0)) =
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (q.1, t0)) *
        aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) →
    ¬ aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) →
    aux_sym_6360 (aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) =
      aux_sym_6360 ((S.w d 2 * (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) *
        aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ^ 2) →
    aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) *
        aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) (S.aux_sym_6643 2 * X))

theorem alg_hom_of_derivation_lem_8 (h_step_20283 : derivationAlgHomDef_13) (hR : AuxNs297) (hC : Choice) (hT : auxDef_34)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_14397 : ¬ ((∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ∧
        aux_decl_607 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) ↔
      (∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ∧
        aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)))) :
    aux_sym_6360 (max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) := by
  set ζ := algebraMap K F z with h_step_35449
  have hζ : ζ ^ 8 = -1 := by rw [h_step_35449, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_38452 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_201 S d]; exact S.small
  have aux_sym_9176 := hC K F D S.aux_sym_6643 S.δ0 a ζ S.small S.aux_sym_1668 hζ hs
  have h_step_41877 := hC K F D (S.w d) (S.δ d) a ζ h_step_38452 (S.ap d) hζ hs
  have aux_sym_4786 := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, aux_sym_2439⟩ := h0
  obtain ⟨s1, hs1⟩ := (aux_sym_4786.2 d).2.2 i0 ⟨t0, aux_sym_2439⟩
  have e0 := ((aux_sym_9176 (i0, t0)).2 aux_sym_2439).2.1
  have aux_sym_7311 := ((h_step_41877 (i0, s1)).2 hs1).2.1
  have x0 := ((aux_sym_9176 (i0, t0)).2 aux_sym_2439).1
  have aux_sym_9684 := ((h_step_41877 (i0, s1)).2 hs1).1
  rw [iff_of_valuation_derivation_lem_5 hC S.aux_sym_6643 S.δ0 a ζ S.small S.aux_sym_1668 hζ hs i0 t0 aux_sym_2439,
    iff_of_valuation_derivation_lem_5 hC (S.w d) (S.δ d) a ζ h_step_38452 (S.ap d) hζ hs i0 s1 hs1] at h_step_14397
  unfold aux_decl_607 at h_step_14397
  have h_step_48665 : aux_sym_9970 D (aux_sym_78 a ζ (i0, t0)) := (aux_sym_9176 (i0, t0)).1
  have h_step_20639 : aux_sym_9970 D (aux_sym_78 a ζ (i0, s1)) := (h_step_41877 (i0, s1)).1
  have h_step_53872 : aux_sym_6360 (aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i0, s1))) =
      aux_sym_6360 (aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i0, t0))) := by
    rw [← x0, ← aux_sym_9684]; exact (aux_sym_4786.2 d).2.1
  have h_step_12670 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i0, t0)) ≠ 0 := x0 ▸ aux_sym_4786.1
  have h_step_13614 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i0, s1)) ≠ 0 := aux_sym_9684 ▸ (aux_sym_4786.2 d).1
  have sZ := aux_lem_12216 h_step_13614 h_step_12670 h_step_53872
  have lem : aux_sym_6360 (aux_sym (S.w d) (aux_sym_78 a ζ (i0, s1))) = aux_sym_6360 (aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (aux_lem_31672 (of_derivation_lem_49 S d) _).2
    · have aux_sym_8685 : aux_sym_78 a ζ (i0, s1) = aux_sym_648 (aux_sym_78 a ζ (i0, t0)) :=
        aux_eq_lem_7190 a ζ i0 t0 s1 (Ne.symm hst)
      have aux_sym_4594 : aux_sym_78 a ζ (i0, t0) = aux_sym_648 (aux_sym_78 a ζ (i0, s1)) :=
        aux_eq_lem_7190 a ζ i0 s1 t0 hst
      have key : aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0)) = 1 ∧ aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i0, s1)) = 1 := by
        by_cases hl : aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0)) < 1
        · exfalso
          have h_step_42921 := lt_of_derivation_lem_76 S d _ hl
          by_cases hl' : aux_sym (S.w d) (aux_sym_78 a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (eq_of_valuation_derivation_lem_29 (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' h_step_42921))
          · have r := hs1
            rw [aux_sym_644, if_neg hl', ← aux_sym_4594] at r
            rw [r.1] at h_step_42921
            exact lt_irrefl 1 h_step_42921
        · have r := aux_sym_2439
          rw [aux_sym_644, if_neg hl, ← aux_sym_8685] at r
          exact ⟨le_antisymm (le_of_valuation_lem_164 _ _) (not_lt.mp hl), r.1⟩
      rw [(aux_lem_31672 (of_derivation_lem_49 S d) _).2, key.1, key.2]
  have aux_sym_5620 : aux_sym_6360 (aux_sym_2 D (S.w d) (aux_sym_78 a ζ (i0, s1))) = aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0))) := by
    rw [(aux_lem_17623 D (of_derivation_lem_49 S d) _).2, eq_of_valuation_derivation_lem_31 D S.aux_sym_6643 a ζ i0 s1 t0]
  have aux_sym_10961 := ne_zero_of_valuation_lem_43 S.aux_sym_6643 _ (h_step_48665.ne 0)
  have h_step_43583 := ne_zero_of_valuation_lem_43 (S.w d) _ (h_step_20639.ne 0)
  have h_step_52536 := ne_zero_of_valuation_derivation_lem_13 D S.aux_sym_6643 _ (h_step_48665.ne 0) (h_step_48665.aux_sym_8187 0 1 (by decide))
  have h_step_14229 := ne_zero_of_valuation_derivation_lem_13 D (S.w d) _ (h_step_20639.ne 0) (h_step_20639.aux_sym_8187 0 1 (by decide))
  have h_step_53273 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : AuxNs2139 (S.w d 2) (S.aux_sym_6643 2) := by rw [eq_of_derivation_lem_201 S d]; exact AuxNs2139.aux_sym_169 _
  have aux_sym_10836 := (s2.mul (((aux_lem_12216 h_step_43583 aux_sym_10961 lem).mul
    (aux_lem_12216 h_step_14229 h_step_52536 aux_sym_5620)).pow 2)).pow 2
  have h_step_33454 : (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero h_step_53273 (pow_ne_zero _ (mul_ne_zero aux_sym_10961 h_step_52536)))
  have aux_sym_6207 : aux_sym_6360 (aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i0, t0))) =
      aux_sym_6360 ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (aux_sym_6360 (aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i0, t0))))
      (aux_sym_6360 ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (aux_lt_lem_1332 h_step_33454 l).le (aux_lt_lem_1325 sZ.symm aux_sym_10836.symm h_step_33454 l).le) h_step_14397
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (aux_lt_lem_1332 h_step_12670 l))
        (not_le.mpr (aux_lt_lem_1325 aux_sym_10836.symm sZ.symm h_step_12670 l))) h_step_14397
  have h_step_40770 : aux_sym_6360 (aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i0, s1))) =
      aux_sym_6360 ((S.w d 2 * (aux_sym (S.w d) (aux_sym_78 a ζ (i0, s1)) * aux_sym_2 D (S.w d) (aux_sym_78 a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [h_step_53872, aux_sym_6207, aux_sym_10836.2]
  have aux_sym_1305 : aux_sym_6360 (max (aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i0, t0))) (S.aux_sym_6643 2 * X)) := by
    rw [e0, eq_of_valuation_derivation_lem_19]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (eq_of_derivation_lem_330 S _ h_step_48665 aux_sym_6207)) hd
  have fd : aux_sym_6360 (max (aux_sym_261 D (S.w d) (S.δ d) a ζ) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_6 D (S.w d) (aux_sym_78 a ζ (i0, s1)) * aux_sym_2 D (S.w d) (aux_sym_78 a ζ (i0, s1))) (S.aux_sym_6643 2 * X)) := by
    rw [aux_sym_7311, eq_of_valuation_derivation_lem_19]
    split_ifs with hd
    · rfl
    · exact h_step_20283 K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB aux_sym_2439
        (eq_of_derivation_lem_330 S _ h_step_48665 aux_sym_6207) hs1 hd h_step_40770
  rw [fd, aux_sym_1305]
  exact aux_eq_lem_8565 (of_derivation_lem_42 S a ζ d i0 s1 t0)

namespace IntermediateFieldValuationNs23

def derivationDef_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![aux_decl_519 D δ b, auxDef_6083 D δ ![b 0, b 2, b 1, b 3], auxDef_6083 D δ b]

def valuationDerivationDef_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  aux_sym_9970 D b ∧ (∀ i, w (b i) = aux_sym_4 w b) ∧ aux_sym_5 w b ≤ w 4 ∧ aux_sym_6 D w b ≤ w 2 * aux_sym_2 D w b ∧
    aux_sym_9735 D w δ b ≤ w 2 * aux_sym_2 D w b

theorem aux_le_lem_10120 {x y x' y' : Γ} (hx : AuxNs2139 x x') (hy : AuxNs2139 y y') (h0x : aux_sym_9748 x' = 0)
    (h_step_15993 : aux_sym_9748 y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have h_step_54125 : x' ≠ 0 := mt hx.1.mpr hx0
  have h_step_2737 : y' ≠ 0 := mt hy.1.mpr hy0
  have l : aux_sym_6360 x' ≤ aux_sym_6360 y' := by rw [← hx.2, ← hy.2]; exact aux_sym_6850 hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (aux_lt_lem_1332 h_step_2737 l).le
  · exact (aux_eq_lem_3879 h_step_54125 h_step_2737 l (h0x.trans h_step_15993.symm)).le

theorem aux_eq_lem_561 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := aux_lem_10854 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem aux_eq_lem_12691 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y := by
  rw [div_eq_mul_inv, aux_lem_10854 hx (inv_ne_zero hy), aux_eq_lem_503 hy]; ring

theorem of_derivation_lem_83 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : aux_sym_9970 D b)
    (h_step_2177 : aux_sym_6360 (aux_sym_2658 D (S.w d) (S.δ d) b) =
      aux_sym_6360 ((S.w d 2 * (aux_sym (S.w d) b * aux_sym_2 D (S.w d) b) ^ 2) ^ 2)) :
    aux_sym_49 2 S.aux_sym_6643 (S.δ d) ∧ aux_decl_607 D S.aux_sym_6643 (S.δ d) b := by
  have hw := S.aux_sym_4058
  have aux_sym_947 := of_derivation_lem_49 S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact aux_le_lem_10120 (aux_sym_947 _) ((aux_sym_947 _).mul ((aux_sym_947 g).max (aux_sym_947 h))) (hw _)
      (aux_eq_zero_lem_1664 (hw _) (aux_eq_zero_lem_1699 (hw _) (hw _))) (ap.add g h)
  · exact aux_le_lem_10120 (aux_sym_947 _) ((aux_sym_947 _).mul ((aux_sym_947 g).mul (aux_sym_947 h))) (hw _)
      (aux_eq_zero_lem_1664 (hw _) (aux_eq_zero_lem_1664 (hw _) (hw _))) (ap.mul g h)
  · exact aux_le_lem_10120 (aux_sym_947 _) ((aux_sym_947 _).mul (aux_sym_947 _)) (hw _)
      (aux_eq_zero_lem_1664 (hw _) (hw _)) ap.prime
  have hp : aux_sym_68 D b 0 1 ≠ 0 := hs.aux_sym_8187 0 1 (by decide)
  have he : aux_sym S.aux_sym_6643 b ≠ 0 := ne_zero_of_valuation_lem_43 _ b (hs.ne 0)
  have hpz : aux_sym_2 D S.aux_sym_6643 b ≠ 0 := ne_zero_of_valuation_derivation_lem_13 D _ b (hs.ne 0) hp
  have hnA : aux_sym_4 S.aux_sym_6643 b ≠ 0 := ne_zero_of_valuation_lem_33 _ b (hs.ne 0)
  have hn : aux_sym_5 S.aux_sym_6643 b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have aux_sym_5848 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_10738 : aux_sym_6360 (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := aux_lem_10854 h1 h1
    rw [mul_one] at this; linarith
  have aux_sym_9003 : aux_sym_9748 (1 : Γ) = 0 := by simpa using hw 1
  have aux_sym_1149 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := aux_sym_10738 ▸ aux_lt_lem_586 aux_sym_5848 (hw _) aux_sym_9003 h2
  have aux_sym_4648 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h_step_18870 : S.aux_sym_6643 4 ≠ 0 := aux_sym_4648 ▸ mul_ne_zero aux_sym_5848 aux_sym_5848
  have h_step_26059 : aux_sym_6360 (S.aux_sym_6643 4) = 2 * aux_sym_6360 (S.aux_sym_6643 2) := by rw [aux_sym_4648, aux_lem_10854 aux_sym_5848 aux_sym_5848]; ring
  have h_step_37699 : aux_sym S.aux_sym_6643 b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b ≠ 0 := mul_ne_zero he hpz
  have aux_sym_10836 : AuxNs2139 ((S.w d 2 * (aux_sym (S.w d) b * aux_sym_2 D (S.w d) b) ^ 2) ^ 2)
      ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2) :=
    ((aux_sym_947 2).mul (((aux_lem_31672 aux_sym_947 b).mul (aux_lem_17623 D aux_sym_947 b)).pow 2)).pow 2
  have aux_sym_10648 : (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero aux_sym_5848 (pow_ne_zero _ hep))
  have aux_sym_8036 : aux_sym_6360 (aux_sym_5 S.aux_sym_6643 b) ≠ aux_sym_6360 (aux_sym S.aux_sym_6643 b ^ 8) := by
    intro e
    have h_step_39694 : max (aux_sym_5 S.aux_sym_6643 b) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have h_step_54988 : aux_sym_6360 (max (aux_sym_5 S.aux_sym_6643 b) (S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 b ^ 8)) = aux_sym_6360 (aux_sym_5 S.aux_sym_6643 b) := by
      rw [aux_eq_lem_5446 hn (mul_ne_zero h_step_18870 h_step_37699), aux_lem_10854 h_step_18870 h_step_37699, h_step_26059, ← e]
      exact max_eq_left (by linarith)
    have h_step_10084 : aux_sym_7 D S.aux_sym_6643 b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) h_step_39694)
    have aux_sym_8911 : aux_sym_6360 (aux_sym_7 D S.aux_sym_6643 b) = 4 * aux_sym_6360 (aux_sym S.aux_sym_6643 b) + 4 * aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 b) := by
      unfold aux_sym_7
      rw [aux_eq_lem_12691 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) h_step_39694),
        aux_lem_10854 (pow_ne_zero _ hpz) (pow_ne_zero _ hn), aux_lem_10854 (pow_ne_zero _ he) h_step_39694, h_step_54988,
        aux_eq_lem_561 hpz, aux_eq_lem_561 hn, aux_eq_lem_561 he]
      rw [aux_eq_lem_561 he] at e
      push_cast at e ⊢; linarith
    have lR : aux_sym_6360 ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2) =
        2 * aux_sym_6360 (S.aux_sym_6643 2) + 4 * aux_sym_6360 (aux_sym S.aux_sym_6643 b) + 4 * aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 b) := by
      rw [aux_eq_lem_561 (mul_ne_zero aux_sym_5848 (pow_ne_zero _ hep)),
        aux_lem_10854 aux_sym_5848 (pow_ne_zero _ hep),
        aux_eq_lem_561 hep, aux_lem_10854 he hpz]
      push_cast; ring
    have aux_sym_8803 := aux_lem_29697 D aux_sym_947 b
    have h_step_28935 : aux_sym_7 D (S.w d) b ≤ aux_sym_2658 D (S.w d) (S.δ d) b := by
      unfold aux_sym_2658; exact le_max_of_le_left (le_max_right _ _)
    have l := aux_sym_6850 (mt aux_sym_8803.1.mp h_step_10084) h_step_28935
    rw [aux_sym_8803.2, h_step_2177, aux_sym_10836.2, aux_sym_8911, lR] at l
    linarith
  have hE : AuxNs2139 (if aux_sym_5 (S.w d) b < aux_sym (S.w d) b ^ 8 then S.w d (aux_sym_2142 D (S.δ d) b) ^ 2 else 0)
      (if aux_sym_5 S.aux_sym_6643 b < aux_sym S.aux_sym_6643 b ^ 8 then S.aux_sym_6643 (aux_sym_2142 D (S.δ d) b) ^ 2 else 0) := by
    have aux_sym_7584 := aux_lem_15782 aux_sym_947 b
    have aux_sym_3644 := (aux_lem_31672 aux_sym_947 b).pow 8
    rcases lt_or_gt_of_ne aux_sym_8036 with l | l
    · rw [if_pos (aux_lt_lem_1325 aux_sym_7584.symm aux_sym_3644.symm h_step_37699 l), if_pos (aux_lt_lem_1332 h_step_37699 l)]
      exact (aux_sym_947 _).pow 2
    · rw [if_neg (not_lt.mpr (aux_lt_lem_1325 aux_sym_3644.symm aux_sym_7584.symm hn l).le),
        if_neg (not_lt.mpr (aux_lt_lem_1332 hn l).le)]
      exact AuxNs2139.aux_sym_169 0
  have sZ : AuxNs2139 (aux_sym_2658 D (S.w d) (S.δ d) b) (aux_sym_2658 D S.aux_sym_6643 (S.δ d) b) := by
    unfold aux_sym_2658
    exact ((((aux_lem_26342 D aux_sym_947 b).mul (aux_lem_17623 D aux_sym_947 b)).pow 2).max (aux_lem_29697 D aux_sym_947 b)).max hE
  have hA : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 b) = 0 := eq_zero_of_finset_lem_46 _ fun i _ => hw _
  have hnn : aux_sym_9748 (aux_sym_6 D S.aux_sym_6643 b) = 0 :=
    aux_eq_zero_lem_1528 (aux_eq_zero_lem_1699 (hw _) (hw _)) (aux_eq_zero_lem_692 hA 2)
  have h_step_20981 : aux_sym_9748 (aux_sym_2 D S.aux_sym_6643 b) = 0 :=
    aux_eq_zero_lem_1528 (eq_zero_of_finset_lem_46 _ fun i _ => hw _) (aux_eq_zero_lem_692 hA 2)
  have hem : aux_sym_9748 (aux_sym S.aux_sym_6643 b) = 0 := aux_eq_zero_lem_1528 (aux_eq_zero_lem_1699 (hw _) (hw _)) hA
  have hnb : aux_sym_9748 (aux_sym_5 S.aux_sym_6643 b) = 0 := aux_eq_zero_lem_1528 (hw _) (aux_eq_zero_lem_692 hA 8)
  have hpos : aux_sym_9748 (aux_sym_7 D S.aux_sym_6643 b) = 0 :=
    aux_eq_zero_lem_1528 (aux_eq_zero_lem_1664 (aux_eq_zero_lem_692 h_step_20981 4) (aux_eq_zero_lem_692 hnb 2))
      (aux_eq_zero_lem_1664 (aux_eq_zero_lem_692 hem 4)
        (aux_eq_zero_lem_1699 hnb (aux_eq_zero_lem_1664 (hw _) (aux_eq_zero_lem_692 hem 8))))
  have hz : aux_sym_9748 (aux_sym_2658 D S.aux_sym_6643 (S.δ d) b) = 0 := by
    unfold aux_sym_2658
    refine aux_eq_zero_lem_1699 (aux_eq_zero_lem_1699 (aux_eq_zero_lem_692
      (aux_eq_zero_lem_1664 hnn h_step_20981) 2) hpos) ?_
    split_ifs
    · exact aux_eq_zero_lem_692 (hw _) 2
    · simp [aux_sym_9748]
  have hr : aux_sym_9748 ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) ^ 2) = 0 :=
    aux_eq_zero_lem_692 (aux_eq_zero_lem_1664 (hw _) (aux_eq_zero_lem_692
      (aux_eq_zero_lem_1664 hem h_step_20981) 2)) 2
  have nz : aux_sym_2658 D S.aux_sym_6643 (S.δ d) b ≠ 0 := by
    have h1 : (aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (ne_zero_of_valuation_derivation_lem_40 D _ b (hs.ne 0) hp) hpz)
    have h3 : (aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 ≤ aux_sym_2658 D S.aux_sym_6643 (S.δ d) b := by
      unfold aux_sym_2658; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold aux_decl_607
  exact le_of_eq (aux_eq_lem_3879 nz aux_sym_10648 (by rw [← sZ.2, h_step_2177, aux_sym_10836.2]) (hz.trans hr.symm))

theorem of_derivation_lem_208 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : aux_sym_9970 D b)
    (h_step_2177 : aux_sym_6360 (aux_sym_2658 D (S.w d) (S.δ d) b) =
      aux_sym_6360 ((S.w d 2 * (aux_sym (S.w d) b * aux_sym_2 D (S.w d) b) ^ 2) ^ 2)) :
    aux_sym_49 2 S.aux_sym_6643 (S.δ d) ∧ aux_decl_607 D S.aux_sym_6643 (S.δ d) b :=
  of_derivation_lem_83 S d b hs h_step_2177

theorem eq_of_derivation_lem_377 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D (aux_sym_648 b) (δ ∘ aux_sym_648 b) k = aux_sym_14 D b (δ ∘ b) (auxDef_8139 k) := by
  fin_cases k <;>
    simp [aux_sym_14, Matrix.det_fin_three, aux_sym_648, auxDef_8139, Fin.succAbove] <;> ring

theorem eq_of_valuation_derivation_lem_133 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_9735 D w δ (aux_sym_648 b) = aux_sym_9735 D w δ b := by
  have h : aux_sym_6281 D w δ (aux_sym_648 b) = fun k => aux_sym_6281 D w δ b (auxDef_8139 k) := by
    funext k
    unfold aux_sym_6281 aux_sym_3
    rw [eq_of_valuation_lem_469, eq_of_derivation_lem_377]
  unfold aux_sym_9735
  rw [h]
  exact finset_eq_lem_99 auxDef_8139 (aux_sym_6281 D w δ b)

theorem eq_of_valuation_lem_298 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : aux_sym_5 w (aux_sym_648 b) = aux_sym_5 w b := by
  have h : aux_sym_246 (aux_sym_648 b) = aux_sym_246 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold aux_sym_5
  rw [eq_of_valuation_lem_469, h]

theorem eq_of_valuation_derivation_lem_270 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_6 D w (aux_sym_648 b) = aux_sym_6 D w b := by
  unfold aux_sym_6
  rw [eq_of_valuation_lem_469, max_comm]
  rfl

theorem aux_le_lem_328 {x y : Γ} (hy : y ≠ 0) (h_step_12583 : aux_sym_9748 x = 0) (h_step_29871 : aux_sym_9748 y = 0)
    (h : aux_sym_6360 x ≤ aux_sym_6360 y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (aux_lt_lem_1332 hy l).le
  · exact (aux_eq_lem_3879 hx hy l (h_step_12583.trans h_step_29871.symm)).le

theorem alg_hom_le_of_derivation_lem_18 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (h0 : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (q.1, t0)))
    (hd : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) :
    (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) = 1 ∧
             aux_sym_644 D S.aux_sym_6643 (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) ∨
      (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 ∧
        aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) <
          aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ∧
        aux_sym_6281 D S.aux_sym_6643 (S.δ d) (aux_sym_78 a (algebraMap K F z) q) 2 ≤
          aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with h_step_35449
  have hζ : ζ ^ 8 = -1 := by rw [h_step_35449, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have aux_sym_9176 := hC K F D S.aux_sym_6643 S.δ0 a ζ S.small S.aux_sym_1668 hζ hs
  have aux_sym_8090 : aux_sym_9970 D (aux_sym_78 a ζ (i, t)) := (aux_sym_9176 (i, t)).1
  have h_step_55684 : aux_sym_9970 D (aux_sym_78 a ζ (i, t0)) := (aux_sym_9176 (i, t0)).1
  have h_step_37854 : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 (aux_sym_78 a ζ (i, t))) = 0 := eq_zero_of_finset_lem_46 _ fun j _ => S.aux_sym_4058 _
  have aux_sym_10961 := ne_zero_of_valuation_lem_43 S.aux_sym_6643 _ (aux_sym_8090.ne 0)
  have h_step_52536 := ne_zero_of_valuation_derivation_lem_13 D S.aux_sym_6643 _ (aux_sym_8090.ne 0) (aux_sym_8090.aux_sym_8187 0 1 (by decide))
  have h_step_20923 := ne_zero_of_valuation_lem_33 S.aux_sym_6643 _ (aux_sym_8090.ne 0)
  by_cases hl : aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) < 1
  · right
    have h_step_36891 : t = t0 := by
      by_contra h_step_36891
      have fl : aux_sym_78 a ζ (i, t0) = aux_sym_648 (aux_sym_78 a ζ (i, t)) := aux_eq_lem_7190 a ζ i t t0 h_step_36891
      by_cases h_step_17229 : aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i, t0)) < 1
      · exact h_step_36891 (congrArg Prod.snd (eq_of_valuation_derivation_lem_29 S.aux_sym_6643 a ζ hζ hs (i, t) (i, t0) hl h_step_17229))
      · have r := h0
        rw [aux_sym_644, if_neg h_step_17229, fl, aux_eq_lem_7328] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst h_step_36891
    have aux_sym_6612 := h0
    rw [aux_sym_644, if_pos hl] at aux_sym_6612
    have h_step_42921 := lt_of_derivation_lem_76 S d _ hl
    have aux_sym_3555 := hd
    rw [aux_sym_644, if_pos h_step_42921] at aux_sym_3555
    refine ⟨hl, aux_sym_6612.1, ?_⟩
    by_cases hm : aux_sym_6281 D S.aux_sym_6643 (S.δ d) (aux_sym_78 a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have aux_sym_10448 := aux_lem_31855 D (of_derivation_lem_49 S d) (S.δ d) (aux_sym_78 a ζ (i, t)) 2
    have aux_sym_3644 := (aux_lem_31672 (of_derivation_lem_49 S d) (aux_sym_78 a ζ (i, t))).mul
      (aux_lem_17623 D (of_derivation_lem_49 S d) (aux_sym_78 a ζ (i, t)))
    have h_step_23904 : aux_sym_6281 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i, t)) 2 ≠ 0 := mt aux_sym_10448.1.mp hm
    have l := aux_sym_6850 h_step_23904 aux_sym_3555.2.le
    rw [aux_sym_10448.2, aux_sym_3644.2] at l
    exact aux_le_lem_328 (mul_ne_zero aux_sym_10961 h_step_52536)
      (aux_eq_zero_lem_1528 (S.aux_sym_4058 _) (aux_eq_zero_lem_692 h_step_37854 3))
      (aux_eq_zero_lem_1664 (aux_eq_zero_lem_1528 (aux_eq_zero_lem_1699 (S.aux_sym_4058 _) (S.aux_sym_4058 _)) h_step_37854)
        (aux_eq_zero_lem_1528 (eq_zero_of_finset_lem_46 _ fun j _ => S.aux_sym_4058 _) (aux_eq_zero_lem_692 h_step_37854 2)))
      l
  · left
    have he : aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) = 1 := le_antisymm (le_of_valuation_lem_164 _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have h_step_17229 : ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a ζ (i, t0)) < 1 := by
      by_cases h_step_36891 : t = t0
      · rw [← h_step_36891]; exact hl
      intro h_step_17229
      have fl : aux_sym_78 a ζ (i, t0) = aux_sym_648 (aux_sym_78 a ζ (i, t)) := aux_eq_lem_7190 a ζ i t t0 h_step_36891
      have h_step_42921 := lt_of_derivation_lem_76 S d _ h_step_17229
      by_cases hl' : aux_sym (S.w d) (aux_sym_78 a ζ (i, t)) < 1
      · exact h_step_36891 (congrArg Prod.snd (eq_of_valuation_derivation_lem_29 (S.w d) a ζ hζ hs (i, t) (i, t0) hl' h_step_42921))
      · have r := hd
        rw [aux_sym_644, if_neg hl', ← fl] at r
        rw [r.1] at h_step_42921
        exact lt_irrefl 1 h_step_42921
    have aux_sym_6612 := h0
    rw [aux_sym_644, if_neg h_step_17229] at aux_sym_6612
    have P : aux_sym S.aux_sym_6643 (aux_sym_648 (aux_sym_78 a ζ (i, t))) = 1 ∧ aux_sym_5 S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) < 1 ∧
        aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) ∧
        aux_sym_9735 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i, t)) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) := by
      by_cases h_step_36891 : t = t0
      · rw [h_step_36891]; exact aux_sym_6612
      have fl : aux_sym_78 a ζ (i, t) = aux_sym_648 (aux_sym_78 a ζ (i, t0)) :=
        aux_eq_lem_7190 a ζ i t0 t (Ne.symm h_step_36891)
      rw [fl, aux_eq_lem_7328, eq_of_valuation_lem_298 _ _ h_step_55684.eq, eq_of_valuation_derivation_lem_270,
        eq_of_valuation_derivation_lem_47, eq_of_valuation_derivation_lem_133]
      exact ⟨le_antisymm (le_of_valuation_lem_164 _ _) (not_lt.mp h_step_17229), aux_sym_6612.2.1, aux_sym_6612.2.2.1, aux_sym_6612.2.2.2⟩
    rw [aux_sym_644, if_neg hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have h_step_17985 : 0 < aux_sym_4 S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 h_step_20923))
    have hN : 0 < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) * aux_sym_4 S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h_step_52536 (pow_ne_zero 3 h_step_20923)))
    have h_step_21241 : S.aux_sym_6643 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold aux_sym_9735
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm h_step_52536)))).mpr
      fun k _ => ?_
    have aux_sym_6142 : aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i, t)) k < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold aux_sym_6281 at aux_sym_6142 ⊢
    rw [div_lt_iff₀ h_step_17985] at aux_sym_6142 ⊢
    have hsplit : aux_sym_3 D (S.δ d) (aux_sym_78 a ζ (i, t)) k =
        (aux_sym_3 D (S.δ d) (aux_sym_78 a ζ (i, t)) k - aux_sym_3 D S.δ0 (aux_sym_78 a ζ (i, t)) k) +
          aux_sym_3 D S.δ0 (aux_sym_78 a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ aux_sym_6142)
    exact lt_of_le_of_lt (le_of_derivation_lem_140 S d _ k) (mul_lt_of_lt_one_left hN h_step_21241)

theorem eq_of_valuation_lem_370 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem eq_of_valuation_lem_423 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem le_of_valuation_derivation_lem_291 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : aux_sym_9970 D b) (h_step_47722 : aux_decl_607 D w δ b) :
    aux_sym_6 D w b ≤ w 2 * aux_sym w b ^ 2 * aux_sym_2 D w b ∧ aux_sym_5 w b ≤ w 4 * aux_sym w b ^ 8 ∧
      (aux_sym w b < 1 → w (b 2) = aux_sym_4 w b ∧ w (b 3) = aux_sym_4 w b) ∧
      (aux_sym w b = 1 → aux_sym w (aux_sym_648 b) = 1 → aux_sym_5 w b < 1 → ∀ i, w (b i) = aux_sym_4 w b) := by
  have hA : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have h_step_35244 : 0 < aux_sym_4 w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : aux_sym w b ≠ 0 := ne_zero_of_valuation_lem_43 w b (hs.ne 0)
  have hep : aux_sym_2 D w b ≠ 0 := ne_zero_of_valuation_derivation_lem_13 D w b (hs.ne 0) (hs.aux_sym_8187 0 1 (by decide))
  have hbe : aux_sym_246 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : aux_sym_5 w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := eq_of_valuation_lem_423 w b
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_step_43565 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold aux_sym_246; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have aux_sym_10234 : (aux_sym_6 D w b * aux_sym_2 D w b) ^ 2 ≤ aux_sym_2658 D w δ b := by
    unfold aux_sym_2658; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : aux_sym_7 D w b ≤ aux_sym_2658 D w δ b := by
    unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold aux_decl_607 at h_step_47722
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (aux_sym_6 D w b * aux_sym_2 D w b) ^ 2 ≤ (w 2 * aux_sym w b ^ 2 * aux_sym_2 D w b * aux_sym_2 D w b) ^ 2 := by
      have e : (w 2 * (aux_sym w b * aux_sym_2 D w b) ^ 2) ^ 2 =
          (w 2 * aux_sym w b ^ 2 * aux_sym_2 D w b * aux_sym_2 D w b) ^ 2 := by
        rw [mul_pow (aux_sym w b), pow_two (aux_sym_2 D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans aux_sym_10234 h_step_47722
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * aux_sym w b ^ 8 ≤ aux_sym_5 w b
    · have hp := le_trans hz2 h_step_47722
      unfold aux_sym_7 at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < aux_sym w b ^ 4 * aux_sym_5 w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < aux_sym_2 D w b ^ 4 * aux_sym_5 w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : aux_sym_5 w b * (aux_sym_2 D w b ^ 4 * aux_sym_5 w b) = aux_sym_2 D w b ^ 4 * aux_sym_5 w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * aux_sym w b ^ 8 * (aux_sym_2 D w b ^ 4 * aux_sym_5 w b) =
          (w 2 * (aux_sym w b * aux_sym_2 D w b) ^ 2) ^ 2 * (aux_sym w b ^ 4 * aux_sym_5 w b) := by
        have aux_sym_8291 : aux_sym w b ^ 8 = aux_sym w b ^ 4 * aux_sym w b ^ 4 := by rw [← pow_add]
        rw [h4, aux_sym_8291]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold aux_sym at h1
    rw [div_lt_one₀ h_step_35244] at h1
    have hm : max (w (b 2)) (w (b 3)) = aux_sym_4 w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < aux_sym_4 w b ^ 8 := by
      rw [← h_step_43565]
      unfold aux_sym_246
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact eq_of_valuation_lem_370 w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold aux_sym at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [eq_of_valuation_lem_469, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = aux_sym_4 w b at h2
    unfold aux_sym_5 at h3
    rw [div_lt_one₀ (pow_pos h_step_35244 8)] at h3
    have p1 := eq_of_valuation_lem_370 w (hle 0) (hle 1) h1 h3
    rw [h_step_43565] at h3
    have p2 := eq_of_valuation_lem_370 w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def aux_sym_4633 : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (aux_sym_6360 x)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have : aux_sym_6360 (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, aux_eq_lem_10656]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, aux_lem_10854 hx hy, Real.exp_add]

theorem aux_le_lem_529 (x : Γ) : 0 ≤ aux_sym_4633 x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (aux_sym_6360 x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem aux_lt_lem_521 {x : Γ} (hx : x ≠ 0) : 0 < aux_sym_4633 x := by
  show 0 < (if x = 0 then 0 else Real.exp (aux_sym_6360 x))
  rw [if_neg hx]; exact Real.exp_pos _

theorem aux_le_lem_622 {x y : Γ} (h : x ≤ y) : aux_sym_4633 x ≤ aux_sym_4633 y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact aux_le_lem_529 y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (aux_sym_6360 x)) ≤ (if y = 0 then 0 else Real.exp (aux_sym_6360 y))
  rw [if_neg hx, if_neg hy]
  exact Real.exp_le_exp.mpr (aux_sym_6850 hx h)

theorem aux_eq_lem_4802 (x y : Γ) :
    aux_sym_4633 (max x y) = max (aux_sym_4633 x) (aux_sym_4633 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_622 h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_622 h)]

theorem aux_le_lem_2498 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0)
    (h : aux_sym_4633 x ≤ aux_sym_4633 y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (aux_lt_lem_521 hx0))
  have h' : Real.exp (aux_sym_6360 x) ≤ Real.exp (aux_sym_6360 y) := by
    have e1 : aux_sym_4633 x = Real.exp (aux_sym_6360 x) := if_neg hx0
    have e2 : aux_sym_4633 y = Real.exp (aux_sym_6360 y) := if_neg hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (aux_lt_lem_1332 hy0 hl).le
  · exact (aux_eq_lem_3879 hx0 hy0 hl (hx.trans hy.symm)).le

theorem le_of_valuation_lem_179 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_4633 (w (x + y)) ≤ max (aux_sym_4633 (w x)) (aux_sym_4633 (w y)) := by
  rw [← aux_eq_lem_4802]; exact aux_le_lem_622 (Valuation.map_add _ _ _)

theorem le_of_valuation_lem_236 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    aux_sym_4633 (w (x - y)) ≤ max (aux_sym_4633 (w x)) (aux_sym_4633 (w y)) := by
  rw [← aux_eq_lem_4802]; exact aux_le_lem_622 (Valuation.map_sub _ _ _)

theorem le_of_valuation_lem_451 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem le_of_valuation_lem_472 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (le_of_valuation_lem_451 w δ hap (pow_ne_zero k hx) hx) ih

theorem eq_of_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    aux_sym_3 D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (aux_sym_68 D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold aux_sym_3 aux_sym_14 symbol lam aux_sym_68
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = aux_sym_1602
  field_simp
  ring

theorem eq_of_derivation_lem_637 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (h_step_15702 : (2 : F) ≠ 0) (h_step_16647 : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    aux_sym_2142 D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
            (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero h_step_16647 (pow_ne_zero 8 h1)
  have hg : aux_sym_246 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold aux_sym_246; field_simp
  have hbe : aux_sym_246 b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold aux_sym_2142
  rw [hg, hbe]
  unfold symbol lam aux_sym_68
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = aux_sym_1602
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem finset_eq_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (hs : aux_sym_9970 D b) (hb2 : w (b 2) = aux_sym_4 w b) (h_step_52102 : w (b 3) = aux_sym_4 w b)
    (hnn : aux_sym_6 D w b ≤ w 2 * aux_sym w b ^ 2 * aux_sym_2 D w b)
    (hm : aux_sym_4633 (w (b 1)) = aux_sym_4633 (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) = w (aux_sym_68 D b 3 1) := by
  have aux_sym_8036 := hs.ne
  have aux_sym_989 := aux_sym_8036 0
  have hb1 := aux_sym_8036 1
  have h_step_23716 := aux_sym_8036 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ aux_sym_4633 x := aux_le_lem_529
  have aux_sym_799 : aux_sym_4633 (w 2) < 1 := by
    by_contra hc
    have h := aux_le_lem_2498 (aux_sym_1338 1) (aux_sym_1338 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have aux_sym_9449 : 0 ≤ aux_sym_4633 (w 2) := hnon _
  have hn : 0 < aux_sym_4633 (w (b 3)) := aux_lt_lem_521 (hw h_step_23716)
  have hm0 : 0 < aux_sym_4633 (w (b 0)) := aux_lt_lem_521 (hw aux_sym_989)
  have h_step_35814 : aux_sym_4633 (w (b 0)) ≤ aux_sym_4633 (w (b 3)) := by
    rw [h_step_52102]
    exact aux_le_lem_622 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, aux_sym_4633 (w (aux_sym_68 D b j i)) = aux_sym_4633 (w (aux_sym_68 D b i j)) := by
    intro i j
    rw [show aux_sym_68 D b j i = -aux_sym_68 D b i j by unfold aux_sym_68; ring, Valuation.map_neg]
  have hdiag : ∀ i, aux_sym_68 D b i i = 0 := fun i => by unfold aux_sym_68; ring
  have h_step_25019 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.aux_sym_8187 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have h_step_22719 := aux_lt_lem_521 h_step_25019
  have h_step_34559 : max (aux_sym_4633 (w (aux_sym_68 D b 0 1))) (aux_sym_4633 (w (aux_sym_68 D b 2 3))) ≤
      aux_sym_4633 (w 2) * (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) ^ 2 *
          aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) := by
    have h := aux_le_lem_622 hnn
    unfold aux_sym_6 aux_sym aux_sym_2 at h
    rw [← h_step_52102] at h
    simp only [map_div₀, map_mul, map_pow, aux_eq_lem_4802, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have h_step_16670 : aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3)) ≤ 1 := div_le_one_of_le₀ h_step_35814
      hn.le
  have hmn0 : 0 < aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3)) := div_pos hm0 hn
  have h_step_16741 : aux_sym_4633 (w (aux_sym_68 D b 0 1)) ≤ aux_sym_4633 (w 2) * aux_sym_4633
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (h_step_34559.trans ?_)
    have : (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_step_16670
    calc _ = aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (aux_sym_68 D b q.1 q.2)) *
          (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg aux_sym_9449 h_step_22719.le) this
  have h_step_13305 : aux_sym_4633 (w (aux_sym_68 D b 2 3)) ≤ aux_sym_4633 (w 2) * aux_sym_4633
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (h_step_34559.trans ?_)
    have : (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_step_16670
    calc _ = aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (aux_sym_68 D b q.1 q.2)) *
          (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg aux_sym_9449 h_step_22719.le) this
  have h_step_48512 : aux_sym_4633 (w (b 3)) / aux_sym_4633 (w (b 0)) * aux_sym_4633 (w (aux_sym_68 D
      b 0 1)) ≤
      aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans h_step_34559
    have e : aux_sym_4633 (w (b 3)) / aux_sym_4633 (w (b 0)) * (aux_sym_4633 (w 2) *
        (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) ^ 2 * aux_sym_4633
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))) =
        aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D
            b q.1 q.2)) * (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) := by
      field_simp
    calc _ ≤ aux_sym_4633 (w (b 3)) / aux_sym_4633 (w (b 0)) * (aux_sym_4633 (w 2) *
          (aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3))) ^ 2 * aux_sym_4633
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg aux_sym_9449 h_step_22719.le) h_step_16670
  have h_step_48799 : aux_sym_4633 (w (b 2)) = aux_sym_4633 (w (b 3)) := by rw [hb2, h_step_52102]
  have h_step_50904 : aux_sym_4633 (w (aux_sym_68 D b 1 2)) ≤ max (aux_sym_4633 (w (aux_sym_68 D b 3 1)))
      (aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D
      b q.1 q.2))) := by
    have e : aux_sym_68 D b 1 2 = b 1 / b 3 * aux_sym_68 D b 3 2 + b 2 / b 3 * aux_sym_68 D b 1 3 := by
      unfold aux_sym_68; field_simp; ring
    have u := le_of_valuation_lem_179 w (b 1 / b 3 * aux_sym_68 D b 3 2) (b 2 / b 3 * aux_sym_68 D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, h_step_48799, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) h_step_16670).trans h_step_13305)
  have h_step_9971 : aux_sym_4633 (w (aux_sym_68 D b 0 3)) ≤ max (aux_sym_4633 (w (aux_sym_68 D b 3 1)))
      (aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D
      b q.1 q.2))) := by
    have e : aux_sym_68 D b 0 3 = b 0 / b 1 * aux_sym_68 D b 1 3 + b 3 / b 1 * aux_sym_68 D b 0 1 := by
      unfold aux_sym_68; field_simp; ring
    have u := le_of_valuation_lem_179 w (b 0 / b 1 * aux_sym_68 D b 1 3) (b 3 / b 1 * aux_sym_68 D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right h_step_48512))
  have h_step_3269 : aux_sym_4633 (w (aux_sym_68 D b 0 2)) ≤ max (aux_sym_4633 (w (aux_sym_68 D b 3 1)))
      (aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D
      b q.1 q.2))) := by
    have e : aux_sym_68 D b 0 2 = b 0 / b 1 * aux_sym_68 D b 1 2 + b 2 / b 1 * aux_sym_68 D b 0 1 := by
      unfold aux_sym_68; field_simp; ring
    have u := le_of_valuation_lem_179 w (b 0 / b 1 * aux_sym_68 D b 1 2) (b 2 / b 1 * aux_sym_68 D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, h_step_48799, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le h_step_50904 (le_max_of_le_right h_step_48512))
  have h_step_55453 : aux_sym_4633 (w (aux_sym_68 D b 0 1)) ≤ max (aux_sym_4633 (w (aux_sym_68 D b 3 1)))
      (aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D
      b q.1 q.2))) :=
    le_max_of_le_right h_step_16741
  have h_step_27012 : aux_sym_4633 (w (aux_sym_68 D b 2 3)) ≤ max (aux_sym_4633 (w (aux_sym_68 D b 3 1)))
      (aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D
      b q.1 q.2))) :=
    le_max_of_le_right h_step_13305
  have h_step_34104 : aux_sym_4633 (w (aux_sym_68 D b 3 1)) ≤ max (aux_sym_4633 (w (aux_sym_68 D b 3 1)))
      (aux_sym_4633 (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      aux_sym_4633 (w (aux_sym_68 D b i j)) ≤ max (aux_sym_4633 (w (aux_sym_68 D b 3 1))) (aux_sym_4633
          (w 2) * aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rw [hanti]; assumption)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
  have h_step_39703 : aux_sym_4633 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) ≤
      aux_sym_4633 (w (aux_sym_68 D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (aux_sym_68 D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right aux_sym_799 h_step_22719]
  exact
    le_antisymm (Finset.sup_le fun q _ => aux_le_lem_2498 (aux_sym_1338 _) (aux_sym_1338 _)
      ((aux_le_lem_622 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ q))).trans h_step_39703))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem le_of_valuation_lem_402 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (A : F) (h_step_37079 : aux_sym_4633 (w A) = 1)
    (h_step_5909 : aux_sym_4633 (w (A ^ 8 - 1)) ≤ aux_sym_4633 (w 2) ^ 2) :
    aux_sym_4633 (w (A ^ 4 - 1)) ≤ aux_sym_4633 (w 2) ∧
      aux_sym_4633 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ aux_sym_4633
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ aux_sym_4633 x := aux_le_lem_529
  have aux_sym_799 : aux_sym_4633 (w 2) < 1 := by
    by_contra hc
    have h := aux_le_lem_2498 (aux_sym_1338 1) (aux_sym_1338 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have aux_sym_9449 : 0 ≤ aux_sym_4633 (w 2) := hnon _
  have aux_sym_4785 : aux_sym_4633 (w 4) = aux_sym_4633 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ aux_sym_4633 (w (A - 1)) := by
      have h := aux_le_lem_622 (not_lt.mp hc); rwa [map_one] at h
    have u1 := le_of_valuation_lem_236 w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ aux_sym_4633 (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have aux_sym_8753 := le_of_valuation_lem_236 w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, h_step_37079, mul_one] at aux_sym_8753
    have p2 : 1 ≤ aux_sym_4633 (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp aux_sym_8753 with h | h <;> nlinarith
    have u4 := le_of_valuation_lem_236 w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, h_step_37079, one_pow, mul_one] at u4
    have aux_sym_2364 : 1 ≤ aux_sym_4633 (w (A ^ 4 + 1)) := by
      have : 1 ≤ (aux_sym_4633 (w (A - 1)) *
          aux_sym_4633 (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have aux_sym_8291 : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [aux_sym_8291, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at h_step_5909
    have aux_sym_1323 := one_le_mul_of_one_le_of_one_le ha p1
    have aux_sym_1492 := one_le_mul_of_one_le_of_one_le aux_sym_1323 p2
    have aux_sym_4257 := one_le_mul_of_one_le_of_one_le aux_sym_1492 aux_sym_2364
    nlinarith
  have h_step_50050 : aux_sym_4633 (w (A - 1)) ≤ 1 := by
    have h := aux_le_lem_622 hA1.le; rwa [map_one] at h
  have h_step_25558 : aux_sym_4633 (w (A + 1)) ≤ 1 := by
    have u := le_of_valuation_lem_179 w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le h_step_50050 aux_sym_799.le)
  have hy : aux_sym_4633 (w (A ^ 4 - 1)) ≤ aux_sym_4633 (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := le_of_valuation_lem_236 w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at h_step_5909
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have h_step_6700 : aux_sym_4633 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ aux_sym_4633 (w 2) := by
    have h := aux_le_lem_622 hE
    rw [aux_eq_lem_4802, aux_eq_lem_4802, aux_sym_4785,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := mul_le_one₀ h_step_50050 (hnon _) h_step_25558
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, h_step_6700⟩

theorem le_of_valuation_lem_133 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := le_of_valuation_lem_451 w δ hap (pow_ne_zero 8 hx) hy
  have v := le_of_valuation_lem_472 w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem aux_le_lem_913 {t m n p s aux_sym_9551 r a aux_sym_3078 e2 aux_sym_7858 Q : ℝ} (aux_sym_9449 : 0 < t) (aux_sym_799 : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : aux_sym_9551 ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (aux_sym_5944 : (m / n) ^ 4 * (p / (m * n)) * s ≤ max aux_sym_9551 ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (h_step_16741 : aux_sym_3078 ≤ t * (m / n) ^ 2 * p) (ha : a = aux_sym_3078 / (m * m)) (aux_sym_5187 : e2 ≤ t) (h_step_9279 : aux_sym_7858 ≤ t)
    (h_step_44138 : 0 ≤ e2) (h_step_54178 : 0 ≤ aux_sym_7858)
    (hQ : Q ≤ max s (t ^ 2 * max (a * aux_sym_7858) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (aux_sym_5944.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine h_step_16741.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have aux_sym_3877 : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * aux_sym_7858 ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' h_step_9279 h_step_54178 aux_sym_3877).trans (mul_le_of_le_one_right aux_sym_3877 aux_sym_799.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left aux_sym_5187 hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * aux_sym_7858) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le h_step_44138)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem le_of_valuation_derivation_lem_96 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0)
    (hs : aux_sym_9970 D b) (hb2 : w (b 2) = aux_sym_4 w b) (h_step_52102 : w (b 3) = aux_sym_4 w b) (h_step_47722 : aux_decl_607 D w δ b) :
    aux_sym_6281 D w δ b 2 ≤ w 2 * aux_sym w b * aux_sym_2 D w b := by
  have aux_sym_8036 := hs.ne
  have aux_sym_989 := aux_sym_8036 0
  have hb1 := aux_sym_8036 1
  have h_step_21547 := aux_sym_8036 2
  have h_step_23716 := aux_sym_8036 3
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := le_of_valuation_derivation_lem_291 D w δ b hs h_step_47722
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < aux_sym_4633 (w x) :=
    fun hx => aux_lt_lem_521 (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ aux_sym_4633 x := aux_le_lem_529
  have aux_sym_799 : aux_sym_4633 (w 2) < 1 := by
    by_contra hc
    have h := aux_le_lem_2498 (aux_sym_1338 1) (aux_sym_1338 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have aux_sym_9449 : 0 < aux_sym_4633 (w 2) := hpos h_step_15702
  have aux_sym_4785 : aux_sym_4633 (w 4) = aux_sym_4633 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < aux_sym_4633 (w (b 3)) := hpos h_step_23716
  have hm0 : 0 < aux_sym_4633 (w (b 0)) := hpos aux_sym_989
  have hm1 : 0 < aux_sym_4633 (w (b 1)) := hpos hb1
  have h_step_35814 : aux_sym_4633 (w (b 0)) ≤ aux_sym_4633 (w (b 3)) := by
    rw [h_step_52102]
    exact aux_le_lem_622 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have h_step_16991 : aux_sym w b ≠ 0 := ne_zero_of_valuation_lem_43 w b aux_sym_989
  have h_step_11732 : aux_sym_4633 (w (aux_sym_246 b)) ≤ aux_sym_4633 (w 2) ^ 2 *
      max (aux_sym_4633 (w (b 0))) (aux_sym_4633 (w (b 1))) ^ 8 := by
    have h := aux_le_lem_622 hnb
    unfold aux_sym_5 aux_sym at h
    rw [← h_step_52102] at h
    simp only [map_div₀, map_mul, map_pow, aux_eq_lem_4802, aux_sym_4785] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : aux_sym_4633 (w (b 1)) = aux_sym_4633 (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - aux_sym_246 b := by unfold aux_sym_246; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + aux_sym_246 b := by unfold aux_sym_246; ring
    have u1 := le_of_valuation_lem_236 w (b 0 ^ 8) (aux_sym_246 b)
    have u0 := le_of_valuation_lem_179 w (b 1 ^ 8) (aux_sym_246 b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (aux_sym_4633 (w (b 0))) (aux_sym_4633 (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at h_step_11732
      have : aux_sym_4633 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at h_step_11732
      have : aux_sym_4633 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at h_step_11732

  have h_step_37079 : aux_sym_4633 (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have h_step_16647 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have aux_sym_4936 : (b 0 / b 1) ^ 8 - 1 = aux_sym_246 b / b 1 ^ 8 := by unfold aux_sym_246; field_simp
  have h_step_54353 : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [aux_sym_4936]; exact div_ne_zero h_step_16647 (pow_ne_zero 8 hb1)
  have h_step_5909 : aux_sym_4633 (w ((b 0 / b 1) ^ 8 - 1)) ≤ aux_sym_4633 (w 2) ^ 2 := by
    rw [aux_sym_4936, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact h_step_11732
  obtain ⟨hy, h_step_6700⟩ := le_of_valuation_lem_402 (K := K) hR w δ h2 hap aux_sym_1338 (b 0 / b 1) h_step_37079 h_step_5909
  have aux_sym_8602 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_step_23716
  have he1 := le_of_valuation_lem_133 w δ hap aux_sym_8602 h_step_54353
  have aux_sym_5187 : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := le_of_valuation_lem_451 w δ hap (div_ne_zero aux_sym_989 hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have h_step_9279 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := le_of_valuation_lem_451 w δ hap aux_sym_8602 h_step_23716
    rwa [div_mul_cancel₀ _ h_step_23716] at u

  have hsup := finset_eq_of_valuation_derivation_lem_2 D w b h2 aux_sym_1338 hs hb2 h_step_52102 hnn hm
  have h_step_22628 : 0 < aux_sym_4633 (w (aux_sym_68 D b 3 1)) := hpos (hs.aux_sym_8187 3 1 (by decide))
  have hlt : aux_sym_5 w b < aux_sym w b ^ 8 := by
    by_contra hc
    have h := aux_le_lem_622 ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, aux_sym_4785] at h
    have hp := pow_pos (aux_lt_lem_521 h_step_16991) 8
    have : aux_sym_4633 (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold aux_decl_607 at h_step_47722
  have hz : w (aux_sym_2142 D δ b) ^ 2 ≤ (w 2 * (aux_sym w b * aux_sym_2 D w b) ^ 2) ^ 2 :=
    le_trans (by unfold aux_sym_2658; rw [if_pos hlt]; exact le_max_right _ _) h_step_47722
  have hem : aux_sym_4633 (aux_sym w b) = aux_sym_4633 (w (b 0)) / aux_sym_4633 (w (b 3)) :=
      by
    unfold aux_sym; rw [← h_step_52102, map_div₀, aux_eq_lem_4802, hm, max_self]
  have hep : aux_sym_4633 (aux_sym_2 D w b) = aux_sym_4633 (w (aux_sym_68 D b 3 1)) / aux_sym_4633 (w
      (b 3)) ^ 2 := by
    unfold aux_sym_2; rw [hsup, ← h_step_52102, map_div₀, map_pow]
  have h_step_50191 : aux_sym_4633 (w (aux_sym_2142 D δ b)) ≤ aux_sym_4633 (w 2) * (aux_sym_4633 (w (b
      0)) / aux_sym_4633 (w (b 3)) *
      (aux_sym_4633 (w (aux_sym_68 D b 3 1)) / aux_sym_4633 (w (b 3)) ^ 2)) ^ 2 := by
    have h := aux_le_lem_622 hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg aux_sym_9449.le (sq_nonneg _)) two_ne_zero).mp h
  have h_step_34559 : aux_sym_4633 (w (aux_sym_68 D b 0 1)) ≤ aux_sym_4633 (w 2) * (aux_sym_4633 (w (b
      0)) / aux_sym_4633 (w (b 3))) ^ 2 *
      aux_sym_4633 (w (aux_sym_68 D b 3 1)) := by
    have h := aux_le_lem_622 hnn
    unfold aux_sym_6 aux_sym aux_sym_2 at h
    rw [hsup, ← h_step_52102] at h
    simp only [map_div₀, map_mul, map_pow, aux_eq_lem_4802, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : aux_sym_4633 (w (lam D b)) = aux_sym_4633 (w (aux_sym_68 D b 3 1)) / (aux_sym_4633
      (w (b 0)) * aux_sym_4633 (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : aux_sym_4633 (w (aux_sym_68 D b 1 0 / (b 0 * b 1))) =
      aux_sym_4633 (w (aux_sym_68 D b 0 1)) / (aux_sym_4633 (w (b 0)) * aux_sym_4633 (w (b 0)))
          := by
    rw [show aux_sym_68 D b 1 0 = -aux_sym_68 D b 0 1 by unfold aux_sym_68; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have h_step_31170 := aux_le_lem_622 he1
  have h_step_40100 := aux_le_lem_622 aux_sym_5187
  have h_step_27628 := aux_le_lem_622 h_step_9279
  have hI2 := eq_of_derivation_lem_637 D δ b hb1 h_step_23716 h_step_15702 h_step_16647
  have hI1 := eq_of_derivation_lem_25 D δ b aux_sym_989 hb1 h_step_23716
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = aux_sym_448 at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 h_step_6700
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 h_step_31170
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 h_step_40100
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = aux_sym_7858 at hI1 h_step_27628
  have aux_sym_5944 : aux_sym_4633 (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * aux_sym_448)) ≤
      max (aux_sym_4633 (w (aux_sym_2142 D δ b))) (aux_sym_4633 (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := le_of_valuation_lem_236 w (aux_sym_2142 D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : aux_sym_4633 (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      aux_sym_4633 (w 2) := by
    have u := le_of_valuation_lem_179 w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := le_of_valuation_lem_179 w ((b 0 / b 1) ^ 4 - 1) E
    have x : aux_sym_4633 (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ aux_sym_4633 (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ aux_sym_9449]
      have := mul_le_mul h_step_5909 h_step_31170 (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy h_step_6700)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at aux_sym_5944

  have hM : aux_sym_4633 (w (-aux_sym_448 + 4 * (aux_sym_68 D b 1 0 / (b 0 * b 1) * aux_sym_7858 - lam D b * e2))) ≤
      max (aux_sym_4633 (w aux_sym_448)) (aux_sym_4633 (w 2) ^ 2 * max (aux_sym_4633 (w (aux_sym_68 D b
          1 0 / (b 0 * b 1))) *
        aux_sym_4633 (w aux_sym_7858)) (aux_sym_4633 (w (lam D b)) * aux_sym_4633 (w e2))) := by
    have u := le_of_valuation_lem_179 w (-aux_sym_448) (4 * (aux_sym_68 D b 1 0 / (b 0 * b 1) * aux_sym_7858 - lam D b * e2))
    have v := le_of_valuation_lem_236 w (aux_sym_68 D b 1 0 / (b 0 * b 1) * aux_sym_7858) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, aux_sym_4785] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold aux_sym_6281 aux_sym aux_sym_2
  rw [hsup, ← h_step_52102]
  refine aux_le_lem_2498 (aux_eq_zero_lem_1528 (aux_sym_1338 _) (aux_eq_zero_lem_692 (aux_sym_1338 _) 3))
    (aux_eq_zero_lem_1664 (aux_eq_zero_lem_1664 (aux_sym_1338 2) (aux_eq_zero_lem_1528
      (aux_eq_zero_lem_1699 (aux_sym_1338 _) (aux_sym_1338 _)) (aux_sym_1338 _))) (aux_eq_zero_lem_1528 (aux_sym_1338 _)
        (aux_eq_zero_lem_692 (aux_sym_1338 _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, aux_eq_lem_4802, hm, max_self]
  exact aux_le_lem_913 aux_sym_9449 aux_sym_799 hm0 hn h_step_35814 h_step_22628 hRb h_step_50191 aux_sym_5944 h_step_34559 rfl h_step_40100 h_step_27628
    (hnon _) (hnon _) hM

theorem le_of_valuation_derivation_lem_332 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (hs : aux_sym_9970 D b)
    (hb2 : w (b 2) = aux_sym_4 w b) (h_step_52102 : w (b 3) = aux_sym_4 w b) (h_step_47722 : aux_decl_607 D w δ b) :
    aux_sym_6281 D w δ b 2 ≤ w 2 * aux_sym w b * aux_sym_2 D w b := by
  exact le_of_valuation_derivation_lem_96 hR D w δ b h2 hap aux_sym_1338 hs hb2 h_step_52102 h_step_47722

theorem le_of_valuation_lem_430 {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem eq_of_valuation_derivation_lem_297 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : aux_sym_9970 D b)
    (hu : ∀ i, w (b i) = aux_sym_4 w b) (h2 : w 2 < 1) (hnn : aux_sym_6 D w b ≤ w 2 * aux_sym_2 D w b) :
    w (aux_sym_68 D b 3 1) = aux_sym_2 D w b * aux_sym_4 w b ^ 2 := by
  have aux_sym_1930 : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have hn2 : aux_sym_4 w b ^ 2 ≠ 0 := pow_ne_zero 2 aux_sym_1930
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : aux_sym_2 D w b * aux_sym_4 w b ^ 2 = M := by rw [aux_sym_2, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have aux_sym_7333 : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (ne_zero_of_valuation_derivation_lem_13 D w b (hs.ne 0) (hs.aux_sym_8187 0 1 (by decide))) hn2
  have hle : ∀ i j, w (aux_sym_68 D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra h_step_14694
  have hlt := not_le.mp h_step_14694
  have aux_sym_4595 : max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [aux_sym_6, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have h_step_50112 : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr aux_sym_7333) h2
  have aux_sym_3145 : w (aux_sym_68 D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) aux_sym_4595) h_step_50112
  have h23 : w (aux_sym_68 D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) aux_sym_4595) h_step_50112
  have h_step_12413 : ∀ i j, w (aux_sym_68 D b j i) = w (aux_sym_68 D b i j) := fun i j => by
    rw [show aux_sym_68 D b j i = -aux_sym_68 D b i j by unfold aux_sym_68; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left h_step_21241
  have hc : ∀ i, w (b i ^ 7) = aux_sym_4 w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have aux_sym_7077 : ∀ i, w (-(b i ^ 7)) = aux_sym_4 w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have h_step_34422 : aux_sym_4 w b ^ 7 ≠ 0 := pow_ne_zero 7 aux_sym_1930
  have h_step_38790 : w (aux_sym_68 D b 3 0) < M := by
    have e : b 0 ^ 7 * aux_sym_68 D b 3 0 = b 1 ^ 7 * aux_sym_68 D b 3 1 + b 2 ^ 7 * aux_sym_68 D b 3 2 := by
      unfold aux_sym_68; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (le_of_valuation_lem_430 w h_step_34422 e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [h_step_12413]; exact h23
  have h_step_32407 : w (aux_sym_68 D b 0 2) < M := by
    have e : b 2 ^ 7 * aux_sym_68 D b 0 2 = b 3 ^ 7 * aux_sym_68 D b 0 3 + -(b 1 ^ 7) * aux_sym_68 D b 0 1 := by
      unfold aux_sym_68; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (le_of_valuation_lem_430 w h_step_34422 e (hc 2) (hc 3) (aux_sym_7077 1)) (max_lt ?_ aux_sym_3145)
    rw [h_step_12413]; exact h_step_38790
  have h12 : w (aux_sym_68 D b 1 2) < M := by
    have e : b 2 ^ 7 * aux_sym_68 D b 1 2 = b 3 ^ 7 * aux_sym_68 D b 1 3 + b 0 ^ 7 * aux_sym_68 D b 1 0 := by
      unfold aux_sym_68; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (le_of_valuation_lem_430 w h_step_34422 e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [h_step_12413]; exact hlt
    · rw [h_step_12413]; exact aux_sym_3145
  have hdiag : ∀ i, w (aux_sym_68 D b i i) < M := fun i => by
    rw [show aux_sym_68 D b i i = 0 by unfold aux_sym_68; ring, w.map_zero]; exact zero_lt_iff.mpr aux_sym_7333
  have aux_sym_3246 : ∀ i j, w (aux_sym_68 D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact aux_sym_3145 | exact h_step_32407 | exact h12 | exact h23 | exact h_step_38790 | exact hlt
      | (rw [h_step_12413]; exact aux_sym_3145) | (rw [h_step_12413]; exact h_step_32407) | (rw [h_step_12413]; exact h12)
      | (rw [h_step_12413]; exact h23) | (rw [h_step_12413]; exact h_step_38790) | (rw [h_step_12413]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
  have := aux_sym_3246 q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem le_of_valuation_derivation_lem_190 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (hs : aux_sym_9970 D b)
    (hu : ∀ i, w (b i) = aux_sym_4 w b) (h_step_47722 : aux_decl_607 D w δ b) :
    aux_sym_6281 D w δ b 0 ≤ w 2 * aux_sym_2 D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_step_29425, h_step_21032, -, -⟩ := le_of_valuation_derivation_lem_291 D w δ b hs h_step_47722
  have aux_sym_1930 : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have hem : aux_sym w b = 1 := by rw [aux_sym, hu 0, hu 1, max_self, div_self aux_sym_1930]
  simp only [hem, one_pow, mul_one] at h_step_29425 h_step_21032
  have hP := eq_of_valuation_derivation_lem_297 D w b hs hu h2 h_step_29425
  have h_step_4308 : aux_sym_2 D w b ≠ 0 := ne_zero_of_valuation_derivation_lem_13 D w b (hs.ne 0) (hs.aux_sym_8187 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, aux_sym_4 w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, aux_sym_2 D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at aux_sym_1930
  rw [hE] at h_step_4308 h_step_29425 hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 aux_sym_1930
  have h_step_41701 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have h_step_21241 : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have h_step_25670 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h_step_49782 : w (aux_sym_68 D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := h_step_29425
    rw [aux_sym_6, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show aux_sym_68 D b 3 2 = -aux_sym_68 D b 2 3 by unfold aux_sym_68; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have h_step_52102 : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self aux_sym_1930]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self aux_sym_1930]
  have h_step_32482 : D u = aux_sym_68 D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, aux_sym_68]
    field_simp
  have h_step_38058 : D v = aux_sym_68 D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, aux_sym_68]
    field_simp
  have h_step_18289 : w (D u) = E := by
    rw [h_step_32482, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have h_step_11050 : w (D v) ≤ w 2 * E := by
    rw [h_step_38058, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact h_step_49782
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : aux_sym_246 b = W * b 3 ^ 8 := by
    rw [aux_sym_246, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 h_step_52102), one_mul]
    linear_combination hs.eq
  have h_step_30850 : W ≠ 0 := by
    have h : aux_sym_246 b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have h_step_16462 : w W ≤ w 4 := by
    have h := h_step_21032
    rw [aux_sym_5, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 aux_sym_1930)] at h
    exact h
  have h_step_28133 : w (aux_sym_2142 D δ b) ≤ w 2 * E ^ 2 := by
    have hd := h_step_47722
    unfold aux_decl_607 aux_sym_2658 at hd
    have h_step_36862 : aux_sym_5 w b < aux_sym w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt h_step_21032 h_step_25670
    rw [if_pos h_step_36862, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have aux_sym_1520 : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ h_step_52102]
  have h_step_14952 : aux_sym_2142 D δ b = aux_sym_68 D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : aux_sym_246 b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 h_step_52102)]
    rw [aux_sym_2142, hg, ← hu', symbol, lam, hbe, hY', aux_sym_1520]
    field_simp
  have h_step_21484 : w Y ≤ w 2 ^ 2 * E := by
    have h := h_step_28133
    rw [h_step_14952, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_step_41701 hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero h_step_4308 hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have h_step_8279 : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, h_step_8279, one_mul, one_mul, one_mul]
    rw [h'] at h_step_16462
    exact absurd h_step_16462 (not_le.mpr h_step_25670)
  have h_step_4784 : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd h_step_16462 (not_le.mpr hlt)
  obtain ⟨-, h_step_30675⟩ := hR K F w δ h2 hap
  have hr := h_step_30675 v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans h_step_16462 h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le h_step_4784 hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have h_step_35685 : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have h_step_5674 : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have aux_sym_8526 : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', h_step_35685, h_step_5674]; ring
  have h_step_9326 : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← aux_sym_8526, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, h_step_21241, w.map_mul, w.map_mul,
      h_step_18289] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le h_step_21484 ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_step_41701))).mp h'
  obtain ⟨e1, h_step_38886⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, h_step_48250⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have h_step_42766 : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← aux_sym_1520, ← h_step_38886, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ h_step_52102]
  have h_step_30407 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← h_step_48250, hwv, hw 3, one_mul] at h
    exact h
  have aux_sym_2099 : aux_sym_14 D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', h_step_38886, h_step_48250, h_step_32482, h_step_38058]
    subst hu' hv'
    unfold aux_sym_14 aux_sym_68
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have aux_sym_2947 : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have aux_sym_10464 : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, h_step_18289]; exact mul_le_mul' le_rfl h_step_30407
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' h_step_11050 h_step_42766) aux_sym_2947
  rw [hE]
  unfold aux_sym_6281 aux_sym_3
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 aux_sym_1930)), aux_sym_2099, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl h_step_9326
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl aux_sym_10464)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem le_of_valuation_lem_324 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem eq_of_valuation_derivation_lem_222 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_68 D b j i) = w (aux_sym_68 D b i j) := by
  have e : aux_sym_68 D b j i = -aux_sym_68 D b i j := by simp only [aux_sym_68]; ring
  rw [e, Valuation.map_neg]

theorem eq_of_derivation_lem_131 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    aux_sym_68 D b 3 1 * aux_sym_14 D b c 1 = aux_sym_68 D b 3 0 * aux_sym_14 D b c 0 + aux_sym_68 D b 3 2 * aux_sym_14 D b c 2 ∧
      aux_sym_68 D b 1 3 * aux_sym_14 D b c 3 = aux_sym_68 D b 1 0 * aux_sym_14 D b c 0 + aux_sym_68 D b 1 2 * aux_sym_14 D b c 2 := by
  simp only [aux_sym_68, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem le_of_valuation_derivation_lem_138 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (aux_sym_14 D b (δ ∘ b) k) ≤
      max (w (aux_sym_14 D b (δ ∘ b) i)) (w (aux_sym_14 D b (δ ∘ b) j))) :
    aux_sym_6281 D w δ b k ≤ max (aux_sym_6281 D w δ b i) (aux_sym_6281 D w δ b j) := by
  have key : ∀ l, aux_sym_6281 D w δ b l = w 4 * w (aux_sym_14 D b (δ ∘ b) l) * (aux_sym_4 w b ^ 3)⁻¹ := fun l => by
    simp only [aux_sym_6281, aux_sym_3, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem le_of_valuation_derivation_lem_231 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : aux_sym_9970 D b)
    (hu : ∀ i, w (b i) = aux_sym_4 w b) (hnn : aux_sym_6 D w b < aux_sym_2 D w b) :
    aux_sym_6281 D w δ b 1 ≤ max (aux_sym_6281 D w δ b 0) (aux_sym_6281 D w δ b 2) ∧
      aux_sym_6281 D w δ b 3 ≤ max (aux_sym_6281 D w δ b 0) (aux_sym_6281 D w δ b 2) := by
  have hu0 : aux_sym_4 w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have aux_sym_9715 : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have aux_sym_2220 := eq_of_valuation_derivation_lem_222 D w b
  set s := max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) with h_step_18713
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) with h_step_25761
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : aux_sym_2 D w b ≤ aux_sym_6 D w b := by
      simp only [aux_sym_2, aux_sym_6, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have h_step_12017 : w (aux_sym_68 D b 0 3) ≤ max (w (aux_sym_68 D b 1 3)) s := by
    refine (le_of_valuation_lem_324 w (aux_sym_9715 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := aux_sym_68 D b 1 3) (Z := aux_sym_68 D b 0 1) (by simp only [aux_sym_68]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (aux_sym_68 D b 1 2) ≤ max (w (aux_sym_68 D b 1 3)) s := by
    refine (le_of_valuation_lem_324 w (aux_sym_9715 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := aux_sym_68 D b 1 3) (Z := aux_sym_68 D b 3 2) (by simp only [aux_sym_68]; ring)).trans ?_
    rw [aux_sym_2220 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have h_step_32407 : w (aux_sym_68 D b 0 2) ≤ max (w (aux_sym_68 D b 1 3)) s := by
    refine (le_of_valuation_lem_324 w (aux_sym_9715 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := aux_sym_68 D b 0 3) (Z := aux_sym_68 D b 3 2) (by simp only [aux_sym_68]; ring)).trans ?_
    rw [aux_sym_2220 2 3]
    exact max_le h_step_12017 (le_max_of_le_right (le_max_right _ _))
  have aux_sym_3145 : w (aux_sym_68 D b 0 1) ≤ max (w (aux_sym_68 D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (aux_sym_68 D b 2 3) ≤ max (w (aux_sym_68 D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (aux_sym_68 D b 1 3) ≤ max (w (aux_sym_68 D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (aux_sym_68 D b i i) = 0 := fun i => by simp [aux_sym_68]
  have aux_sym_3246 : ∀ i j, w (aux_sym_68 D b i j) ≤ max (w (aux_sym_68 D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact aux_sym_3145 | exact h23 | exact h13 | exact h_step_12017 | exact h12 | exact h_step_32407
      | (rw [aux_sym_2220]; first | exact aux_sym_3145 | exact h23 | exact h13 | exact h_step_12017 | exact h12 | exact h_step_32407)
      | (rw [hdiag]; exact zero_le)
  have h_step_49971 : S ≤ max (w (aux_sym_68 D b 1 3)) s := Finset.sup_le fun q _ => aux_sym_3246 q.1 q.2
  have h_step_32488 : S ≤ w (aux_sym_68 D b 1 3) := by
    rcases le_max_iff.mp h_step_49971 with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (aux_sym_68 D b i j) ≤ w (aux_sym_68 D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans h_step_32488
  have hP0 : w (aux_sym_68 D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le h_step_32488).ne'
  obtain ⟨e1, aux_sym_7858⟩ := eq_of_derivation_lem_131 D b (δ ∘ b)
  have m1 := le_of_valuation_lem_324 w (by rw [aux_sym_2220]; exact hP0) (by rw [aux_sym_2220 1 3]; exact hle 3 0)
    (by rw [aux_sym_2220 1 3]; exact hle 3 2) e1
  have aux_sym_9946 := le_of_valuation_lem_324 w hP0 (hle 1 0) (hle 1 2) aux_sym_7858
  exact ⟨le_of_valuation_derivation_lem_138 D w δ b 0 2 1 m1, le_of_valuation_derivation_lem_138 D w δ b 0 2 3 aux_sym_9946⟩

theorem eq_of_valuation_lem_326 {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (aux_sym_6589 : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra aux_sym_8036
  have hlt : w x < P := lt_of_le_of_ne hx aux_sym_8036
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, aux_sym_6589, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, aux_sym_6589, hy] at hz
  exact lt_irrefl _ hz

theorem eq_of_valuation_lem_443 {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem eq_of_derivation_lem_755 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : aux_sym_9970 D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * aux_sym_68 D b 2 3 - b 0 ^ 7 * b 3 * aux_sym_68 D b 0 1 = aux_sym_246 b * aux_sym_68 D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have h_step_21241 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ h_step_21241 (by linear_combination hd)
  unfold aux_sym_68 aux_sym_246
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem aux_eq_lem_827 (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c

theorem of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : valuationDerivationDef_2 D w δ b) :
    max (aux_sym_4 w b * w (aux_decl_519 D δ b)) (w 4 * aux_sym_2 D w b ^ 2) =
      max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * aux_sym_2 D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have aux_sym_6804 : 0 < aux_sym_4 w b := zero_lt_iff.mpr hN
  have h_step_49394 : ∀ i j,
      w (aux_sym_68 D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := aux_sym_4 w b with h_step_50861
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) with h_step_45036
  have hep : aux_sym_2 D w b = P / N ^ 2 := rfl
  have h_step_38392 : aux_sym_2 D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have h_step_23299 : 0 < w (aux_sym_68 D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.aux_sym_8187 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le h_step_23299 (h_step_49394 0 1)
  have hM : max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold aux_sym_6 at h
    rw [div_le_iff₀ (pow_pos aux_sym_6804 2), mul_assoc, h_step_38392] at h
    exact h
  have h_step_21213 : (2 : F) ≠ 0 := by
    intro e
    have : w (aux_sym_68 D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd h_step_23299 (not_lt.mpr this)
  have h_step_20813 : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have aux_sym_3145 : w (aux_sym_68 D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt h_step_20813
  have h23 : w (aux_sym_68 D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt h_step_20813
  have hsym : ∀ i j, w (aux_sym_68 D b j i) = w (aux_sym_68 D b i j) := by
    intro i j
    rw [show aux_sym_68 D b j i = -aux_sym_68 D b i j by unfold aux_sym_68; ring, Valuation.map_neg]
  have aux_sym_8385 : ∀ i j k, b i * aux_sym_68 D b j k - b j * aux_sym_68 D b i k = -(b k * aux_sym_68 D b i j) := by
    intro i j k; unfold aux_sym_68; ring
  have h_step_41736 : ∀ i j k, w (aux_sym_68 D b i j) < P → w (-(b k * aux_sym_68 D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h aux_sym_6804
  have h13 : w (aux_sym_68 D b 1 3) = P := by
    by_contra aux_sym_8036
    have h_step_39353 : w (aux_sym_68 D b 1 3) < P := lt_of_le_of_ne (h_step_49394 1 3) aux_sym_8036
    have h_step_18451 : w (aux_sym_68 D b 0 3) < P := by
      refine lt_of_le_of_ne (h_step_49394 0 3) fun e => aux_sym_8036 ?_
      refine eq_of_valuation_lem_326 w (h_step_49394 1 3) e (hu 0) (hu 1) hN ?_
      rw [aux_sym_8385 0 1 3]; exact h_step_41736 0 1 3 aux_sym_3145
    have h_step_12528 : w (aux_sym_68 D b 0 2) < P := by
      refine lt_of_le_of_ne (h_step_49394 0 2) fun e => ?_
      have e' : w (aux_sym_68 D b 2 0) = P := by rwa [hsym]
      have := eq_of_valuation_lem_326 w (h_step_49394 3 0) e' (hu 2) (hu 3) hN
        (by rw [aux_sym_8385 2 3 0]; exact h_step_41736 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt h_step_18451)
    have h_step_12603 : w (aux_sym_68 D b 1 2) < P := by
      refine lt_of_le_of_ne (h_step_49394 1 2) fun e => ?_
      have e' : w (aux_sym_68 D b 2 1) = P := by rwa [hsym]
      have := eq_of_valuation_lem_326 w (h_step_49394 3 1) e' (hu 2) (hu 3) hN
        (by rw [aux_sym_8385 2 3 1]; exact h_step_41736 2 3 1 h23)
      rw [hsym] at this
      exact aux_sym_8036 this
    have aux_sym_3246 : ∀ q : Fin 4 × Fin 4, w (aux_sym_68 D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [aux_sym_68, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => aux_sym_3246 q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (aux_sym_3 D δ b 0) ≤ w 2 * aux_sym_2 D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := aux_sym_6281 D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold aux_sym_6281 at h
    rwa [div_le_iff₀ (pow_pos aux_sym_6804 3)] at h
  have hbe : w (aux_sym_246 b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold aux_sym_5 at h
    rwa [div_le_iff₀ (pow_pos aux_sym_6804 8)] at h
  have h_step_2030 : w (aux_sym_68 D b 2 3) < w (aux_sym_68 D b 0 1) → w (aux_sym_68 D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * aux_sym_68 D b 2 3) < N ^ 8 * w (aux_sym_68 D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos aux_sym_6804 8)
    have g2 : w (aux_sym_246 b * aux_sym_68 D b 1 3) < N ^ 8 * w (aux_sym_68 D b 0 1) := by
      rw [map_mul, h13]
      calc w (aux_sym_246 b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (aux_sym_68 D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos aux_sym_6804 8)
    have aux_sym_8244 := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * aux_sym_68 D b 2 3 - aux_sym_246 b * aux_sym_68 D b 1 3 = b 0 ^ 7 * b 3 * aux_sym_68 D b 0 1 := by
      rw [← eq_of_derivation_lem_755 D b hs h_step_21213]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at aux_sym_8244
    exact lt_irrefl _ aux_sym_8244
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [aux_eq_lem_827, aux_eq_lem_827]
  have eA : N * w (aux_decl_519 D δ b) * N ^ 6 =
      w (aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) := by
    unfold aux_decl_519
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have aux_sym_801 : w 4 * aux_sym_2 D w b ^ 2 * N ^ 6 = (w 4 * aux_sym_2 D w b * N ^ 2) * (aux_sym_2 D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : aux_sym_6 D w b * aux_sym_2 D w b * N ^ 6 =
      max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) * (aux_sym_2 D w b * N ^ 4) := by
    unfold aux_sym_6
    calc max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) / N ^ 2 * aux_sym_2 D w b * N ^ 6
        = max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) / N ^ 2 * N ^ 2 * (aux_sym_2 D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) * (aux_sym_2 D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, aux_sym_801, eB]
  have hz : w (aux_sym_3 D δ b 0 ^ 2) ≤ w 4 * aux_sym_2 D w b * N ^ 2 * (aux_sym_2 D w b * N ^ 4) := by
    rw [map_pow]
    calc w (aux_sym_3 D δ b 0) ^ 2 ≤ (w 2 * aux_sym_2 D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * aux_sym_2 D w b * N ^ 2 * (aux_sym_2 D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [eq_of_valuation_lem_443 w hz]
  have hY : w (b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) = w (aux_sym_68 D b 2 3) * (aux_sym_2 D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← h_step_38392]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (aux_sym_68 D b 0 1) * (aux_sym_2 D w b * N ^ 4) ≤
        w 4 * aux_sym_2 D w b * N ^ 2 * (aux_sym_2 D w b * N ^ 4) := by
      calc w (aux_sym_68 D b 0 1) * (aux_sym_2 D w b * N ^ 4) ≤ w 4 * P * (aux_sym_2 D w b * N ^ 4) :=
            mul_le_mul_left (h_step_2030 hlt) _
        _ = w 4 * aux_sym_2 D w b * N ^ 2 * (aux_sym_2 D w b * N ^ 4) := by
          rw [← h_step_38392]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem eq_of_derivation_lem_161 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h_step_21241 : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ h_step_21241
  linear_combination h

theorem eq_zero_of_derivation_lem_86 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * aux_sym_68 D b 0 1 + b 2 ^ 7 * aux_sym_68 D b 1 2 - b 3 ^ 7 * aux_sym_68 D b 1 3 = 0 ∧
      b 0 ^ 7 * aux_sym_68 D b 0 2 - b 1 ^ 7 * aux_sym_68 D b 1 2 - b 3 ^ 7 * aux_sym_68 D b 2 3 = 0 ∧
      b 1 ^ 7 * aux_sym_68 D b 0 1 + b 2 ^ 7 * aux_sym_68 D b 0 2 - b 3 ^ 7 * aux_sym_68 D b 0 3 = 0 ∧
      b 0 ^ 7 * aux_sym_68 D b 0 3 - b 1 ^ 7 * aux_sym_68 D b 1 3 - b 2 ^ 7 * aux_sym_68 D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * aux_sym_68 D b 2 3 - b 0 ^ 7 * b 3 * aux_sym_68 D b 0 1 = aux_sym_246 b * aux_sym_68 D b 1 3 := by
  simp only [aux_sym_68, aux_sym_246]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem aux_le_lem_8267 (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (aux_sym_3145 : f 0 1 ≤ m) (h_step_32407 : f 0 2 ≤ m) (h_step_12017 : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem eq_of_valuation_lem_107 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem aux_le_lem_2671 {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem aux_lem_1723 {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (aux_le_lem_2671 (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem of_valuation_derivation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : valuationDerivationDef_2 D w δ b) :
    max (aux_sym_4 w b * w (auxDef_6083 D δ b)) (w 4 * aux_sym_2 D w b ^ 2) =
        max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * aux_sym_2 D w b ^ 2) ∧
      max (aux_sym_4 w b * w (auxDef_6083 D δ ![b 0, b 2, b 1, b 3])) (w 4 * aux_sym_2 D w b ^ 2) =
        max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * aux_sym_2 D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : aux_sym_4 w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have h_step_16365 : 0 < aux_sym_4 w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have h_step_18870 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : aux_sym_2 D w b = E / aux_sym_4 w b ^ 2 := by rw [hE]; rfl
  have h_step_33945 : aux_sym_6 D w b = max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) / aux_sym_4 w b ^ 2 := rfl
  have hle : ∀ i j, w (aux_sym_68 D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_4308 : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.aux_sym_8187 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_4308) h2
  have aux_sym_4595 : max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [h_step_33945, hep, div_le_iff₀ (pow_pos h_step_16365 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have aux_sym_3145 : w (aux_sym_68 D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans aux_sym_4595
  have h23 : w (aux_sym_68 D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans aux_sym_4595
  have h_step_16647 : aux_sym_246 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h_step_6539 : w (aux_sym_246 b) / aux_sym_4 w b ^ 8 ≤ w 4 := hnb
  have h_step_21213 : (2 : F) ≠ 0 := by
    intro h
    apply h_step_16647
    rw [← Valuation.zero_iff w]
    have h' : w (aux_sym_246 b) ≤ w 4 * aux_sym_4 w b ^ 8 := (div_le_iff₀ (pow_pos h_step_16365 8)).mp h_step_6539
    rw [h_step_18870, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have h_step_21241 : (8 : F) ≠ 0 := by
    have h_step_46257 : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [h_step_46257]; exact mul_ne_zero (mul_ne_zero h_step_21213 h_step_21213) h_step_21213
  obtain ⟨aux_sym_4330, aux_sym_8628, aux_sym_4416, aux_sym_4307, h_step_6184⟩ :=
    eq_zero_of_derivation_lem_86 D b hs.eq (eq_of_derivation_lem_161 D b h_step_21241 hs.eq)
  have aux_sym_1264 : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (aux_sym_68 D b j i) = w (aux_sym_68 D b i j) := by
    intro i j
    rw [show aux_sym_68 D b j i = -aux_sym_68 D b i j by simp only [aux_sym_68]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (aux_sym_68 D b i i) = 0 := by
    intro i; rw [show aux_sym_68 D b i i = 0 by simp only [aux_sym_68]; ring, map_zero]
  have aux_sym_3389 := hb 0
  have aux_sym_8407 := hb 1
  have aux_sym_6691 := hb 2
  have aux_sym_5404 := hb 3
  have eA : aux_sym_68 D b 1 3 = (b 0 / b 3) ^ 7 * aux_sym_68 D b 0 1 + (b 2 / b 3) ^ 7 * aux_sym_68 D b 1 2 := by
    field_simp
    linear_combination -aux_sym_4330
  have aux_sym_1064 : aux_sym_68 D b 1 2 = (b 3 / b 2) ^ 7 * aux_sym_68 D b 1 3 + (b 0 / b 2) ^ 7 * -aux_sym_68 D b 0 1 := by
    field_simp
    linear_combination aux_sym_4330
  have eB : aux_sym_68 D b 0 2 = (b 1 / b 0) ^ 7 * aux_sym_68 D b 1 2 + (b 3 / b 0) ^ 7 * aux_sym_68 D b 2 3 := by
    field_simp
    linear_combination aux_sym_8628
  have h_step_42892 : aux_sym_68 D b 1 2 = (b 0 / b 1) ^ 7 * aux_sym_68 D b 0 2 + (b 3 / b 1) ^ 7 * -aux_sym_68 D b 2 3 := by
    field_simp
    linear_combination -aux_sym_8628
  have aux_sym_2158 : aux_sym_68 D b 0 3 = (b 1 / b 3) ^ 7 * aux_sym_68 D b 0 1 + (b 2 / b 3) ^ 7 * aux_sym_68 D b 0 2 := by
    field_simp
    linear_combination -aux_sym_4416
  have aux_sym_1682 : aux_sym_68 D b 0 3 = (b 1 / b 0) ^ 7 * aux_sym_68 D b 1 3 + (b 2 / b 0) ^ 7 * aux_sym_68 D b 2 3 := by
    field_simp
    linear_combination aux_sym_4307
  have aux_sym_2443 : w (aux_sym_68 D b 1 3) ≤ max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 1 2)) := eA ▸ aux_sym_1264 _ _ _ _ _ _
  have h_step_13996 : w (aux_sym_68 D b 1 2) ≤ max (w (aux_sym_68 D b 1 3)) (w (aux_sym_68 D b 0 1)) := by
    have h := aux_sym_1264 3 2 0 2 (aux_sym_68 D b 1 3) (-aux_sym_68 D b 0 1)
    rwa [Valuation.map_neg, ← aux_sym_1064] at h
  have pB : w (aux_sym_68 D b 0 2) ≤ max (w (aux_sym_68 D b 1 2)) (w (aux_sym_68 D b 2 3)) := eB ▸ aux_sym_1264 _ _ _ _ _ _
  have h_step_55528 : w (aux_sym_68 D b 1 2) ≤ max (w (aux_sym_68 D b 0 2)) (w (aux_sym_68 D b 2 3)) := by
    have h := aux_sym_1264 0 1 3 1 (aux_sym_68 D b 0 2) (-aux_sym_68 D b 2 3)
    rwa [Valuation.map_neg, ← h_step_42892] at h
  have aux_sym_10198 : w (aux_sym_68 D b 0 3) ≤ max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 0 2)) := aux_sym_2158 ▸ aux_sym_1264 _ _ _ _ _ _
  have aux_sym_2382 : w (aux_sym_68 D b 0 3) ≤ max (w (aux_sym_68 D b 1 3)) (w (aux_sym_68 D b 2 3)) := aux_sym_1682 ▸ aux_sym_1264 _ _ _ _ _ _
  have top : ∀ i j, w (aux_sym_68 D b i j) ≤ max (w (aux_sym_68 D b i j)) (w 2 * E) ∧ (w (aux_sym_68 D b 0 1) ≤
      max (w (aux_sym_68 D b i j)) (w 2 * E)) ∧ w (aux_sym_68 D b 2 3) ≤ max (w (aux_sym_68 D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, aux_sym_3145.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have h_step_35559 : w (aux_sym_68 D b 1 3) = E := by
    obtain ⟨t1, h_step_29344, h_step_33917⟩ := top 1 3
    have h_step_4600 := h_step_13996.trans (max_le t1 h_step_29344)
    have h_step_32452 := pB.trans (max_le h_step_4600 h_step_33917)
    have h_step_53780 := aux_sym_2382.trans (max_le t1 h_step_33917)
    have h_step_7437 : E ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) ≤
          max (w (aux_sym_68 D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        aux_le_lem_8267 (fun i j => w (aux_sym_68 D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_step_29344 h_step_32452 h_step_53780 h_step_4600 t1 h_step_33917 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp h_step_7437 with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have h_step_5903 : w (aux_sym_68 D b 0 2) = E := by
    obtain ⟨t2, h_step_29344, h_step_33917⟩ := top 0 2
    have h_step_4600 := h_step_55528.trans (max_le t2 h_step_33917)
    have h_step_6516 := aux_sym_2443.trans (max_le h_step_29344 h_step_4600)
    have h_step_53780 := aux_sym_10198.trans (max_le h_step_29344 t2)
    have h_step_7437 : E ≤ max (w (aux_sym_68 D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) ≤
          max (w (aux_sym_68 D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        aux_le_lem_8267 (fun i j => w (aux_sym_68 D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_step_29344 t2 h_step_53780 h_step_4600 h_step_6516 h_step_33917 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp h_step_7437 with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have h_step_9451 : w (aux_sym_246 b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact h_step_6539
  have h_step_22155 : w (aux_sym_246 b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact h_step_6539
  have aux_sym_8859 : aux_sym_68 D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * aux_sym_68 D b 0 1 +
      aux_sym_246 b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * aux_sym_68 D b 1 3 := by
    field_simp
    linear_combination h_step_6184
  have h_step_47380 : aux_sym_68 D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * aux_sym_68 D b 2 3 +
      -(aux_sym_246 b / b 0 ^ 8 * (b 0 / b 3)) * aux_sym_68 D b 1 3 := by
    field_simp
    linear_combination -h_step_6184
  have h_step_53681 : w (aux_sym_68 D b 2 3) ≤ max (w (aux_sym_68 D b 0 1)) (w 4 * E) := by
    rw [aux_sym_8859]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, h_step_35559]
      exact mul_le_mul_left h_step_9451 _
  have h_step_27339 : w (aux_sym_68 D b 0 1) ≤ max (w (aux_sym_68 D b 2 3)) (w 4 * E) := by
    rw [h_step_47380]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, h_step_35559]
      exact mul_le_mul_left h_step_22155 _
  have hq : ∀ i j, w (aux_sym_68 D b i j / b 0 ^ 2) = w (aux_sym_68 D b i j) / aux_sym_4 w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (aux_sym_3 D δ b k / b 0 ^ 3) ≤ w 2 * aux_sym_2 D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := aux_sym_6281 D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * aux_sym_2 D w b → x ^ 2 ≤ w 4 * aux_sym_2 D w b ^ 2 := by
    intro x hx
    rw [h_step_18870, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have h_step_3050 : w (aux_sym_68 D b 2 3 / b 0 ^ 2) ≤ w 2 * aux_sym_2 D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact aux_le_lem_2671 (pow_ne_zero 2 hN) h23
  have h_step_37296 : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have h_step_40262 : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have h_step_31253 : b 0 * auxDef_6083 D δ b = aux_sym_68 D b 1 3 / b 0 ^ 2 * (aux_sym_68 D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((aux_sym_3 D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (aux_sym_68 D b 1 3 / b 0 ^ 2) ^ 2 * (aux_sym_246 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold auxDef_6083
      field_simp
      ring
    have h_step_41736 : w ((aux_sym_3 D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (aux_sym_68 D b 1 3 / b 0 ^ 2) ^ 2 * (aux_sym_246 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * aux_sym_2 D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, h_step_37296, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, h_step_37296, mul_one, map_mul, map_pow, hq, h_step_35559, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show aux_sym_4 w b * w (auxDef_6083 D δ b) = w (b 0 * auxDef_6083 D δ b) by rw [map_mul, hu], h_step_31253,
      eq_of_valuation_lem_107 w h_step_41736, map_mul, map_mul, h_step_40262, mul_one, hq, hq, h_step_35559, h_step_33945, hep]
    exact aux_lem_1723 hN h_step_53681
  · have hmi : aux_sym_3 D δ ![b 0, b 2, b 1, b 3] 2 = aux_sym_3 D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [aux_sym_3, aux_sym_14, Function.comp_def, key]
    have aux_sym_4074 : auxDef_6083 D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * aux_sym_3 D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        aux_sym_68 D b 2 3 * (b 1 ^ 8 * b 3 * aux_sym_68 D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * aux_sym_68 D b 2 3)) /
        b 1 ^ 14 := rfl
    have h_step_31253 : b 0 * auxDef_6083 D δ ![b 0, b 2, b 1, b 3] = aux_sym_68 D b 0 2 / b 0 ^ 2 *
        (aux_sym_68 D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((aux_sym_3 D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (aux_sym_68 D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [aux_sym_4074, hmi]
      field_simp
      ring
    have h_step_41736 : w ((aux_sym_3 D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (aux_sym_68 D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * aux_sym_2 D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, h_step_37296, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have aux_sym_3753 : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (h_step_37296 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (aux_sym_68 D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (aux_sym_68 D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right aux_sym_3753 _
          _ ≤ w 4 * aux_sym_2 D w b ^ 2 := by rw [mul_one]; exact hsq _ h_step_3050
    rw [show aux_sym_4 w b * w (auxDef_6083 D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * auxDef_6083 D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], h_step_31253,
      eq_of_valuation_lem_107 w h_step_41736, map_mul, map_mul, h_step_40262, mul_one, hq, hq, h_step_5903, h_step_33945, hep,
      max_comm (w (aux_sym_68 D b 0 1))]
    exact aux_lem_1723 hN h_step_27339

def auxDef_8511 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem aux_eq_lem_3694 (k i : Fin 4) : auxDef_8511 k (auxDef_8511 k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def auxDef_9350 (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨auxDef_8511 k, auxDef_8511 k, aux_eq_lem_3694 k, aux_eq_lem_3694 k⟩

theorem aux_eq_lem_3540 {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    aux_sym_634 k b = fun i => b (auxDef_8511 k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem aux_sym_5395 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem eq_of_valuation_lem_83 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    aux_sym_4 w (aux_sym_634 k b) = aux_sym_4 w b := by
  rw [aux_eq_lem_3540]
  exact finset_eq_lem_99 (auxDef_9350 k) (fun i => w (b i))

theorem eq_of_valuation_derivation_lem_320 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : aux_sym_2 D w (aux_sym_634 k b) = aux_sym_2 D w b := by
  unfold aux_sym_2
  rw [eq_of_valuation_lem_83, aux_eq_lem_3540]
  congr 1
  exact finset_eq_lem_99 (Equiv.prodCongr (auxDef_9350 k) (auxDef_9350 k))
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))

theorem eq_of_valuation_derivation_lem_209 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_68 D b i j) = w (aux_sym_68 D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold aux_sym_68
  ring

theorem eq_of_valuation_derivation_lem_194 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : aux_sym_6 D w (aux_sym_634 k b) = aux_sym_6 D w b := by
  unfold aux_sym_6
  rw [eq_of_valuation_lem_83]
  rcases aux_sym_5395 k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (aux_sym_68 D b 1 0)) (w (aux_sym_68 D b 3 2)) / aux_sym_4 w b ^ 2 = _
    rw [eq_of_valuation_derivation_lem_209 D w b 1 0, eq_of_valuation_derivation_lem_209 D w b 3 2]
  · show max (w (aux_sym_68 D b 2 3)) (w (aux_sym_68 D b 0 1)) / aux_sym_4 w b ^ 2 = _
    rw [max_comm]
  · show max (w (aux_sym_68 D b 3 2)) (w (aux_sym_68 D b 1 0)) / aux_sym_4 w b ^ 2 = _
    rw [eq_of_valuation_derivation_lem_209 D w b 3 2, eq_of_valuation_derivation_lem_209 D w b 1 0, max_comm]

theorem eq_of_valuation_lem_231 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (aux_sym_246 (aux_sym_634 k b)) = w (aux_sym_246 b) := by
  rcases aux_sym_5395 k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem eq_of_valuation_lem_354 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    aux_sym_5 w (aux_sym_634 k b) = aux_sym_5 w b := by
  unfold aux_sym_5
  rw [eq_of_valuation_lem_231 w b heq, eq_of_valuation_lem_83]

def derivationDef_136 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem eq_of_derivation_lem_425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : aux_sym_14 D a c 0 = derivationDef_136 D a c 1 2 3 := by
  rw [aux_sym_14, Matrix.det_fin_three]; rfl

theorem eq_of_derivation_lem_334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : aux_sym_14 D a c 1 = derivationDef_136 D a c 0 2 3 := by
  rw [aux_sym_14, Matrix.det_fin_three]; rfl

theorem eq_of_derivation_lem_162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : aux_sym_14 D a c 2 = derivationDef_136 D a c 0 1 3 := by
  rw [aux_sym_14, Matrix.det_fin_three]; rfl

theorem eq_of_derivation_lem_247 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : aux_sym_14 D a c 3 = derivationDef_136 D a c 0 1 2 := by
  rw [aux_sym_14, Matrix.det_fin_three]; rfl

theorem eq_of_valuation_derivation_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (aux_sym_3 D δ (aux_sym_634 k b) j) = w (aux_sym_3 D δ b (auxDef_8511 k j)) := by
  rcases aux_sym_5395 k with rfl | rfl | rfl | rfl <;>
  rcases aux_sym_5395 j with rfl | rfl | rfl | rfl <;>
  simp only [auxDef_8511, Matrix.cons_val] <;>
  simp only [aux_sym_3, eq_of_derivation_lem_425, eq_of_derivation_lem_334, eq_of_derivation_lem_162, eq_of_derivation_lem_247] <;>
  simp only [derivationDef_136, aux_sym_634, aux_sym_648, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem eq_of_valuation_derivation_lem_145 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    aux_sym_9735 D w δ (aux_sym_634 k b) = aux_sym_9735 D w δ b := by
  have e : aux_sym_6281 D w δ (aux_sym_634 k b) = fun j => aux_sym_6281 D w δ b (auxDef_8511 k j) := by
    funext j
    unfold aux_sym_6281
    rw [eq_of_valuation_derivation_lem_92, eq_of_valuation_lem_83]
  unfold aux_sym_9735
  rw [e]
  exact finset_eq_lem_99 (auxDef_9350 k) (aux_sym_6281 D w δ b)

theorem of_derivation_lem_195 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : aux_sym_9970 D b) (k : Fin 4) : aux_sym_9970 D (aux_sym_634 k b) := by
  obtain ⟨heq, aux_sym_8036, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, h_step_27897⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases aux_sym_5395 k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [aux_eq_lem_3540]
    exact aux_sym_8036 _
  · rcases aux_sym_5395 k with rfl | rfl | rfl | rfl
    · exact ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm aux_sym_9003, fun h => aux_sym_6212 (by linear_combination heq + h),
        fun h => aux_sym_2337 (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => aux_sym_9003 (by linear_combination heq + h), Ne.symm aux_sym_6212,
        fun h => aux_sym_2337 (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => aux_sym_9003 (by linear_combination heq - h),
        fun h => aux_sym_6212 (by linear_combination heq - h), fun h => aux_sym_2337 (by linear_combination h)⟩
  · rw [aux_eq_lem_3540]
    exact h_step_27897 _ _ fun h => hij ((auxDef_9350 k).injective h)

theorem eq_of_valuation_derivation_lem_69 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : valuationDerivationDef_2 D w δ b) (k : Fin 4) :
    valuationDerivationDef_2 D w δ (aux_sym_634 k b) ∧ aux_sym_4 w (aux_sym_634 k b) = aux_sym_4 w b ∧
      aux_sym_2 D w (aux_sym_634 k b) = aux_sym_2 D w b ∧ aux_sym_6 D w (aux_sym_634 k b) = aux_sym_6 D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := eq_of_valuation_lem_83 w b k
  have hep := eq_of_valuation_derivation_lem_320 D w b k
  have hN := eq_of_valuation_derivation_lem_194 D w b k
  refine ⟨⟨of_derivation_lem_195 D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, aux_eq_lem_3540]
    exact hu _
  · rw [eq_of_valuation_lem_354 w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [eq_of_valuation_derivation_lem_145, hep]
    exact hjm

theorem eq_of_derivation_lem_742 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * aux_sym_3 D δ b 0 = b 0 ^ 7 * aux_sym_3 D δ b 2 - 4 * E * aux_sym_68 D b 1 3 ∧
      -((-b 2 ^ 7) * aux_sym_3 D δ b 1) = (-b 1 ^ 7) * aux_sym_3 D δ b 2 + 4 * E * aux_sym_68 D b 0 3 ∧
      -((-b 2 ^ 7) * aux_sym_3 D δ b 3) = b 3 ^ 7 * aux_sym_3 D δ b 2 - 4 * E * aux_sym_68 D b 0 1 := by
  subst hE
  simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem le_of_valuation_lem_230 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem eq_of_valuation_derivation_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : aux_sym_9970 D b) (hem : aux_sym w b < 1) :
    w (b 2) = aux_sym_4 w b := by
  have aux_sym_6804 : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have aux_sym_3145 : max (w (b 0)) (w (b 1)) < aux_sym_4 w b := by
    unfold aux_sym at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr aux_sym_6804)] at hem
  by_contra h2
  have h2' : w (b 2) < aux_sym_4 w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : aux_sym_4 w b = w (b i) := hi
  have h3 : w (b 3) = aux_sym_4 w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : aux_sym_4 w b ≤ _) (not_le.mpr aux_sym_3145)
    · exact absurd (hi' ▸ le_max_right _ _ : aux_sym_4 w b ≤ _) (not_le.mpr aux_sym_3145)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < aux_sym_4 w b → w (b j ^ 8) < aux_sym_4 w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < aux_sym_4 w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) aux_sym_3145)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) aux_sym_3145)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem le_of_valuation_derivation_lem_426 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : aux_sym_9970 D b) (h_step_47722 : aux_decl_607 D w δ b) :
    w (aux_sym_246 b) ≤ w 4 * aux_sym_4 w b ^ 8 := by
  have hp : aux_sym_68 D b 0 1 ≠ 0 := hs.aux_sym_8187 0 1 (by decide)
  have aux_sym_6804 : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have aux_sym_7333 : aux_sym w b ≠ 0 := ne_zero_of_valuation_lem_43 w b (hs.ne 0)
  have aux_sym_4786 : aux_sym_2 D w b ≠ 0 := ne_zero_of_valuation_derivation_lem_13 D w b (hs.ne 0) hp
  have hM1 : aux_sym w b ≤ 1 := le_of_valuation_lem_164 w b
  have hpos : aux_sym_7 D w b ≤ (w 2 * (aux_sym w b * aux_sym_2 D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) h_step_47722
  have hnb : aux_sym_5 w b ≤ w 4 * aux_sym w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have h_step_53090 : aux_sym_5 w b ≠ 0 := ne_zero_of_lt hc
    unfold aux_sym_7 at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < aux_sym w b ^ 4 * aux_sym_5 w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ aux_sym_7333) h_step_53090)
    rw [div_le_iff₀ hd] at hpos
    have e1 : aux_sym_2 D w b ^ 4 * aux_sym_5 w b ^ 2 = aux_sym_5 w b * (aux_sym_2 D w b ^ 4 * aux_sym_5 w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (aux_sym w b * aux_sym_2 D w b) ^ 2) ^ 2 * (aux_sym w b ^ 4 * aux_sym_5 w b) =
        (w 4 * aux_sym w b ^ 8) * (aux_sym_2 D w b ^ 4 * aux_sym_5 w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show aux_sym w b ^ 8 = aux_sym w b ^ 4 * aux_sym w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < aux_sym_2 D w b ^ 4 * aux_sym_5 w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ aux_sym_4786) h_step_53090)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have h_step_53955 : aux_sym_5 w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold aux_sym_5 at h_step_53955
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804))] at h_step_53955

theorem le_of_valuation_lem_125 {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m aux_sym_1112 u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (aux_sym_6589 : w v ≤ N ^ 7) (aux_sym_3668 : w aux_sym_1112 ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * aux_sym_1112)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w aux_sym_1112 ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' aux_sym_6589 aux_sym_3668
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem le_of_valuation_derivation_lem_418 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (hs : aux_sym_9970 D b)
    (hem : aux_sym w b < 1) (hpn : aux_sym_2030 D w b < aux_sym w b * aux_sym_2 D w b)
    (hmn : aux_sym_6281 D w δ b 2 ≤ aux_sym w b * aux_sym_2 D w b) (h_step_47722 : aux_decl_607 D w δ b) :
    aux_sym_9735 D w δ b ≤ aux_sym_2 D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_6804 : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have aux_sym_4271 : 0 < aux_sym_4 w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 aux_sym_6804)
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = aux_sym_4 w b := eq_of_valuation_derivation_lem_62 w b hs hem
  have hbe := le_of_valuation_derivation_lem_426 w δ b hs h_step_47722
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * aux_sym_4 w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have h_step_21241 : w 4 * (aux_sym_4 w b ^ 4) ^ 2 = w 4 * aux_sym_4 w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * aux_sym_4 w b ^ 4 :=
    le_of_valuation_lem_230 w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [h_step_21241, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = aux_sym_246 b by
        unfold aux_sym_246; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * aux_sym_4 w b ^ 4 :=
    le_of_valuation_lem_230 w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [h_step_21241, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = aux_sym_246 b by
        unfold aux_sym_246; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * aux_sym_4 w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have aux_sym_5848 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h_step_21208 : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * aux_sym_4 w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr aux_sym_5848)]
    calc _ ≤ (w 2 * aux_sym_4 w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * aux_sym_4 w b ^ 8 * w 2 := by
        rw [show aux_sym_4 w b ^ 8 = (aux_sym_4 w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have aux_sym_9300 := (hR K F w δ h2 hap).1 b hs.eq
  have h_step_18236 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * aux_sym_4 w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le aux_sym_9300 h_step_21208)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, aux_sym_10146⟩ := eq_of_derivation_lem_742 D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (aux_sym_68 D b k l) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold aux_sym_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]; exact this
  have aux_sym_3668 : w (aux_sym_3 D δ b 2) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (le_of_valuation_lem_164 w b))
    unfold aux_sym_6281 at this; rwa [div_le_iff₀ aux_sym_4271] at this
  have hu : w (-b 2 ^ 7) = aux_sym_4 w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have aux_sym_6589 : ∀ i, w (b i ^ 7) ≤ aux_sym_4 w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have aux_sym_1305 : w (aux_sym_3 D δ b 0) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 3 :=
    le_of_valuation_lem_125 w _ _ _ _ _ _ _ _ aux_sym_6804 h2 hu (aux_sym_6589 0) aux_sym_3668 h_step_18236 (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (aux_sym_3 D δ b 1) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 3 :=
    le_of_valuation_lem_125 w _ _ _ _ _ _ _ _ aux_sym_6804 h2 hu (by rw [Valuation.map_neg]; exact aux_sym_6589 1) aux_sym_3668
      h_step_18236 (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * aux_sym_3 D δ b 1), c1]
                                exact Valuation.map_add w _ _)
  have aux_sym_2616 : w (aux_sym_3 D δ b 3) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 3 :=
    le_of_valuation_lem_125 w _ _ _ _ _ _ _ _ aux_sym_6804 h2 hu (aux_sym_6589 3) aux_sym_3668 h_step_18236 (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * aux_sym_3 D δ b 3), aux_sym_10146]; exact Valuation.map_sub w _ _)
  have h_step_13601 : ∀ j, aux_sym_6281 D w δ b j ≤ aux_sym_2 D w b := by
    intro j
    have hj : w (aux_sym_3 D δ b j) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by
      fin_cases j
      · exact aux_sym_1305
      · exact f1
      · exact aux_sym_3668
      · exact aux_sym_2616
    unfold aux_sym_6281; rw [div_le_iff₀ aux_sym_4271]; exact hj
  exact Finset.sup_le fun j _ => h_step_13601 j

theorem eq_of_valuation_lem_227 {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem aux_eq_lem_2394 (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem aux_lt_lem_1006 {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem aux_le_lem_2081 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem le_of_valuation_lem_47 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine aux_le_lem_2081 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem eq_of_valuation_derivation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_68 D b j i) = w (aux_sym_68 D b i j) := by
  have e : aux_sym_68 D b j i = -aux_sym_68 D b i j := by simp only [aux_sym_68]; ring
  rw [e, Valuation.map_neg]

theorem of_valuation_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (aux_sym_3 D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (aux_sym_246 a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (aux_sym_68 D a 1 3) = P * N ^ 2) :
    max (w (auxDef_6083 D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (aux_sym_68 D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (auxDef_6083 D δ a) * N ^ 14 = w (a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2 +
      aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1 + aux_sym_246 a * a 0 * aux_sym_68 D a 1 3)) := by
    rw [auxDef_6083, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2 +
      aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1 + aux_sym_246 a * a 0 * aux_sym_68 D a 1 3) =
      aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1) +
        (a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2 + aux_sym_246 a * a 0 * aux_sym_68 D a 1 3 ^ 2) := by ring
  have h_step_7688 : w (aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1)) =
      w (aux_sym_68 D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_step_53678 : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have h_step_2075 : w (a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (aux_sym_3 D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right h_step_53678 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_7756 : w (aux_sym_246 a * a 0 * aux_sym_68 D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (aux_sym_246 a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right h_step_53678 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, eq_of_valuation_lem_227 w _ _ ((w.map_add _ _).trans (max_le h_step_2075 h_step_7756)),
    h_step_7688]

theorem of_valuation_derivation_lem_35 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (hs : aux_sym_9970 D b)
    (hem : aux_sym w b < 1) (hpn : aux_sym_2030 D w b < aux_sym w b * aux_sym_2 D w b)
    (hmn : aux_sym_6281 D w δ b 2 ≤ w 2 * aux_sym w b * aux_sym_2 D w b) (hjm : aux_sym_9735 D w δ b ≤ aux_sym_2 D w b)
    (hnn : aux_sym_6 D w b ≤ w 2 * aux_sym w b ^ 2 * aux_sym_2 D w b) (hnb : aux_sym_5 w b ≤ w 4 * aux_sym w b ^ 8)
    (hb2 : w (b 2) = aux_sym_4 w b) (h_step_52102 : w (b 3) = aux_sym_4 w b) (h_step_47722 : aux_decl_607 D w δ b) :
    max (max (aux_sym_4 w b * w (auxDef_6083 D δ b)) (aux_sym_4 w b * w (auxDef_6083 D δ (aux_sym_634 1 b))))
        (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) =
      max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_989 : b 0 ≠ 0 := hs.ne 0
  have hN : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b aux_sym_989
  have h_step_4308 : aux_sym w b ≠ 0 := ne_zero_of_valuation_lem_43 w b aux_sym_989
  have h_step_18870 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = aux_sym w b * aux_sym_4 w b := by
    rw [aux_sym, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) =
      aux_sym_2 D w b * aux_sym_4 w b ^ 2 := by
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_step_23173 : max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) = aux_sym_6 D w b * aux_sym_4 w b ^ 2 := by
    rw [aux_sym_6, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_step_49887 : ∀ k, w (aux_sym_3 D δ b k) = aux_sym_6281 D w δ b k * aux_sym_4 w b ^ 3 := fun k => by
    rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_step_6539 : w (aux_sym_246 b) = aux_sym_5 w b * aux_sym_4 w b ^ 8 := by
    rw [aux_sym_5, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_step_11690 : ∀ k, aux_sym_6281 D w δ b k ≤ aux_sym_2 D w b := fun k =>
    (Finset.le_sup (f := aux_sym_6281 D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have h_step_8709 : ∀ x, aux_sym_4 w b * x * aux_sym_4 w b ^ 13 = x * aux_sym_4 w b ^ 14 := fun x => by
    rw [show aux_sym_4 w b ^ 14 = aux_sym_4 w b ^ 13 * aux_sym_4 w b from pow_succ _ _]; ac_rfl
  have aux_sym_4538 : w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2 * aux_sym_4 w b ^ 13 =
      w 2 * w 2 * aux_sym w b ^ 2 * aux_sym_2 D w b ^ 2 * aux_sym_4 w b ^ 13 := by
    rw [h_step_18870, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have aux_sym_2142 : aux_sym_6 D w b * aux_sym_2 D w b * aux_sym_4 w b ^ 13 =
      max (w (aux_sym_68 D b 0 1) * aux_sym_2 D w b * aux_sym_4 w b ^ 11) (w (aux_sym_68 D b 2 3) * aux_sym_2 D w b * aux_sym_4 w b ^ 11) := by
    rw [show aux_sym_4 w b ^ 13 = aux_sym_4 w b ^ 2 * aux_sym_4 w b ^ 11 by rw [← pow_add],
      show aux_sym_6 D w b * aux_sym_2 D w b * (aux_sym_4 w b ^ 2 * aux_sym_4 w b ^ 11) =
        aux_sym_6 D w b * aux_sym_4 w b ^ 2 * aux_sym_2 D w b * aux_sym_4 w b ^ 11 by ac_rfl,
      ← h_step_23173, aux_eq_lem_2394, aux_eq_lem_2394]
  rw [aux_eq_lem_2394, aux_eq_lem_2394, aux_eq_lem_2394, h_step_8709, h_step_8709, aux_sym_4538, aux_sym_2142]
  clear h_step_8709 aux_sym_4538 aux_sym_2142 h_step_47722 hpn
  generalize aux_sym_4 w b = N at *
  generalize aux_sym w b = E at *
  generalize aux_sym_2 D w b = P at *
  have hE : E ≤ 1 := hem.le
  have h_step_29946 : E * N ≠ 0 := mul_ne_zero h_step_4308 hN
  have aux_sym_2220 := eq_of_valuation_derivation_lem_27 D w b
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have h_step_12663 : w (aux_sym_3 D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [h_step_49887]; exact mul_le_mul_left hmn _
  have h_step_54468 : ∀ k, w (aux_sym_3 D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [h_step_49887]; exact mul_le_mul_left (h_step_11690 k) _
  have h_step_16741 : w (aux_sym_68 D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (h_step_23173.le.trans (mul_le_mul_left hnn _))
  have h_step_13305 : w (aux_sym_68 D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (h_step_23173.le.trans (mul_le_mul_left hnn _))
  have hbe : w (aux_sym_246 b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [h_step_6539, ← h_step_18870]; exact mul_le_mul_left hnb _
  have hlt : w (aux_sym_246 b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact aux_lt_lem_1006 (mul_lt_one' h2 h2) (pow_ne_zero 8 h_step_29946)
  have h_step_51704 : w (b 0) = w (b 1) := by
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with l | l
    · have e : w (aux_sym_246 b) = w (b 1) ^ 8 := by
        rw [aux_sym_246, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (aux_sym_246 b) = w (b 0) ^ 8 := by
        rw [aux_sym_246, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have h_step_20722 : w (b 0) = E * N := by rw [← hm, ← h_step_51704, max_self]
  have h_step_52743 : w (b 1) = E * N := by rw [← h_step_51704, h_step_20722]
  have aux_sym_4786 : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.aux_sym_8187 0 1 (by decide)))
      (le_antisymm ((aux_sym_7039 0 1).trans h0.le) zero_le)
  have h_step_52940 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := aux_lt_lem_1006 (mul_lt_one_of_lt_of_le h2 hE) aux_sym_4786
    simpa only [mul_assoc] using this
  have aux_sym_2947 : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have h_step_31063 : N * w (aux_sym_68 D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right h_step_16741 N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have h_step_28401 : E * N * w (aux_sym_68 D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (aux_sym_68 D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (h_step_13305.trans aux_sym_2947) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have h_step_21547 : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have h_step_23716 : w (b 3) ≠ 0 := by rw [h_step_52102]; exact hN
  have h_step_39322 : w (b 1) ≠ 0 := by rw [h_step_52743]; exact h_step_29946
  have h_step_7950 : w (b 0) ≠ 0 := by rw [h_step_20722]; exact h_step_29946
  have h12 : w (aux_sym_68 D b 1 2) ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_of_valuation_lem_47 w h_step_23716 (q := b 2) (r := b 1) (Y := aux_sym_68 D b 1 3) (Z := aux_sym_68 D b 3 2)
      (by simp only [aux_sym_68]; ring) (by rw [hb2, h_step_52102]) (by rw [h_step_52743, h_step_52102, aux_sym_2220]; exact h_step_28401)
  have h_step_32407 : w (aux_sym_68 D b 0 2) ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (le_of_valuation_lem_47 w h_step_39322 (q := b 2) (r := b 0) (Y := aux_sym_68 D b 0 1)
      (Z := aux_sym_68 D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [aux_sym_68]; ring)
      (by rw [hb2, h_step_52743]; exact h_step_31063)
      (by rw [h_step_20722, h_step_52743]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have h_step_12017 : w (aux_sym_68 D b 0 3) ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (le_of_valuation_lem_47 w h_step_39322 (q := b 3) (r := b 0) (Y := aux_sym_68 D b 0 1)
      (Z := aux_sym_68 D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (aux_sym_68 D b 1 3))
      (by simp only [aux_sym_68]; ring) (by rw [h_step_52102, h_step_52743]; exact h_step_31063)
      (by rw [h_step_20722, h_step_52743])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have aux_sym_3145 : w (aux_sym_68 D b 0 1) ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (h_step_16741.trans aux_sym_2947)
  have h23 : w (aux_sym_68 D b 2 3) ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (h_step_13305.trans aux_sym_2947)
  have h13 : w (aux_sym_68 D b 1 3) ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (aux_sym_68 D b i i) = 0 := fun i => by simp [aux_sym_68]
  have aux_sym_3246 : ∀ i j, w (aux_sym_68 D b i j) ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact aux_sym_3145 | exact h23 | exact h13 | exact h_step_12017 | exact h12 | exact h_step_32407
      | (rw [aux_sym_2220]; first | exact aux_sym_3145 | exact h23 | exact h13 | exact h_step_12017 | exact h12 | exact h_step_32407)
      | (rw [hdiag]; exact zero_le)
  have h_step_24761 : P * N ^ 2 ≤ max (w (aux_sym_68 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => aux_sym_3246 q.1 q.2
  have h_step_16673 : w (aux_sym_68 D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (aux_sym_7039 1 3) ?_
    rcases le_max_iff.mp h_step_24761 with h | h
    · exact h
    · exact absurd (h_step_52940.trans_le h) (lt_irrefl _)
  have aux_sym_8704 : w (aux_sym_68 D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (aux_sym_68 D b 0 2)) :=
    le_of_valuation_lem_47 w h_step_7950 (q := b 2) (r := b 1) (Y := aux_sym_68 D b 1 0) (Z := aux_sym_68 D b 0 2)
      (by simp only [aux_sym_68]; ring) (by rw [hb2, h_step_20722, aux_sym_2220]; exact h_step_31063) (by rw [h_step_52743, h_step_20722])
  have aux_sym_10082 : w (aux_sym_68 D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (aux_sym_68 D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    le_of_valuation_lem_47 w h_step_21547 (q := b 3) (r := b 1) (Y := aux_sym_68 D b 1 2) (Z := aux_sym_68 D b 2 3)
      (by simp only [aux_sym_68]; ring) (by rw [h_step_52102, hb2]; exact mul_le_mul_right aux_sym_8704 _)
      (by rw [h_step_52743, hb2]; exact h_step_28401)
  have h_step_42147 : w (aux_sym_68 D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (aux_sym_7039 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (aux_sym_68 D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← h_step_16673]
      exact aux_sym_10082.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (h_step_52940.trans_le h) (lt_irrefl _)
  have hmid : aux_sym_68 D b 1 3 * aux_sym_3 D δ b 3 = aux_sym_68 D b 1 0 * aux_sym_3 D δ b 0 + aux_sym_68 D b 1 2 * aux_sym_3 D δ b 2 := by
    simp only [aux_sym_68, aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have h_step_40744 : w (aux_sym_3 D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (aux_sym_68 D b 1 0) * w (aux_sym_3 D δ b 0) ≤ w (aux_sym_68 D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [aux_sym_2220, h_step_16673]
      calc w (aux_sym_68 D b 0 1) * w (aux_sym_3 D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' h_step_16741 (h_step_54468 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (aux_sym_68 D b 1 2) * w (aux_sym_3 D δ b 2) ≤ w (aux_sym_68 D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [h_step_16673]; exact mul_le_mul' (aux_sym_7039 1 2) h_step_12663
    have := le_of_valuation_lem_47 w (by rw [h_step_16673]; exact aux_sym_4786) hmid hq hr
    rwa [max_self] at this
  have hkmi : aux_sym_3 D δ (aux_sym_634 1 b) 2 = -aux_sym_3 D δ b 3 := by
    simp only [aux_sym_3, aux_sym_14, aux_sym_634, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have h_step_53340 : aux_sym_246 (aux_sym_634 1 b) = -aux_sym_246 b := by
    simp only [aux_sym_246]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have h_step_19543 : aux_sym_68 D (aux_sym_634 1 b) 1 3 = aux_sym_68 D b 0 2 := by simp only [aux_sym_68]; rfl
  have h_step_42368 : aux_sym_68 D (aux_sym_634 1 b) 0 1 = aux_sym_68 D b 1 0 := by simp only [aux_sym_68]; rfl
  have hA := of_valuation_derivation_lem_20 D w δ b hN hE hb2 h_step_52102 h_step_20722.le h_step_12663 hbe h_step_16673
  have hB := of_valuation_derivation_lem_20 D w δ (aux_sym_634 1 b) hN hE (h_step_52102 : w (aux_sym_634 1 b 2) = N)
    (hb2 : w (aux_sym_634 1 b 3) = N) (h_step_52743.le : w (aux_sym_634 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact h_step_40744) (by rw [h_step_53340, Valuation.map_neg]; exact hbe)
    (by rw [h_step_19543]; exact h_step_42147)
  rw [h_step_42368, aux_sym_2220] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h_step_21241 := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at h_step_21241
    have h_step_39587 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_39587
    linear_combination h_step_21241
  have aux_sym_8526 : b 2 ^ 8 * b 0 * b 1 * aux_sym_68 D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * b 2 * aux_sym_68 D b 1 3 := by
    simp only [aux_sym_246, aux_sym_68]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (aux_sym_68 D b 2 3) ≤ max (w (aux_sym_68 D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, h_step_20722, h_step_52743]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) h_step_29946) h_step_29946
    refine le_of_valuation_lem_47 w hpz aux_sym_8526 ?_ ?_
    · simp only [map_mul, map_pow]
      rw [h_step_20722, h_step_52743, hb2, h_step_52102]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [h_step_20722, hb2, h_step_52743, h_step_16673]
      calc w (aux_sym_246 b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have aux_sym_5944 : w (aux_sym_68 D b 2 3) * P * N ^ 11 ≤
      max (w (aux_sym_68 D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [aux_eq_lem_2394, aux_eq_lem_2394]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) aux_sym_5944) (le_max_right _ _)

theorem le_of_valuation_lem_480 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem le_of_valuation_lem_141 {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have h_step_53852 : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w h_step_53852
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem aux_le_lem_8593 {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem aux_le_lem_6445 {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem lt_of_valuation_lem_7 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (aux_sym_989 : b 0 ≠ 0) (h : aux_sym w b < 1) : w (b 0) < aux_sym_4 w b ∧ w (b 1) < aux_sym_4 w b := by
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b aux_sym_989
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : aux_sym w b = 1 := by
      unfold aux_sym; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : aux_sym w b = 1 := by
      unfold aux_sym; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem le_of_valuation_derivation_lem_381 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hs : aux_sym_9970 D b)
    (hpn : aux_sym_2030 D w b < aux_sym w b * aux_sym_2 D w b) (hmn : aux_sym_6281 D w δ b 2 ≤ w 2 * aux_sym w b * aux_sym_2 D w b)
    (hnb : aux_sym_5 w b ≤ w 4 * aux_sym w b ^ 8) (hb2 : w (b 2) = aux_sym_4 w b) (h_step_52102 : w (b 3) = aux_sym_4 w b) :
    w (aux_sym_3 D δ b 3) ≤ w 2 * aux_sym w b * aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < aux_sym_4 w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_step_15944 := le_of_valuation_lem_164 w b
  have h_step_41701 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (aux_sym_246 b) ≤ w 4 * aux_sym_4 w b ^ 8 := by
    have h := hnb
    unfold aux_sym_5 at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' h_step_15944 8)
  have aux_sym_7039 : w (aux_sym_68 D b 0 1) ≤ aux_sym w b * aux_sym_2 D w b * aux_sym_4 w b ^ 2 := by
    have h := hpn.le
    unfold aux_sym_2030 at h
    exact (div_le_iff₀ (hp 2)).mp h
  have aux_sym_3668 : w (aux_sym_3 D δ b 2) ≤ w 2 * aux_sym w b * aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by
    have h := hmn
    unfold aux_sym_6281 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have aux_sym_8526 : b 2 ^ 7 * aux_sym_3 D δ b 3 = b 3 ^ 7 * aux_sym_3 D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        aux_sym_68 D b 0 1 := by
    simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_68, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ aux_sym_4 w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have h_step_9292 : w 4 * aux_sym_4 w b ^ 8 = w 4 * (aux_sym_4 w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * aux_sym_4 w b ^ 4 := by
    refine le_of_valuation_lem_141 w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = aux_sym_246 b := by
      unfold aux_sym_246; ring
    rw [e, ← h_step_9292]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * aux_sym_4 w b ^ 4 := by
    refine le_of_valuation_lem_141 w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -aux_sym_246 b := by
      unfold aux_sym_246; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← h_step_9292]; exact hbe
  have h_step_6837 : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * aux_sym_4 w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact le_of_valuation_lem_480 w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * aux_sym_4 w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr h_step_41701)]
    calc _ ≤ (w 2 * aux_sym_4 w b ^ 4) ^ 2 := pow_le_pow_left' h_step_6837 2
      _ = w 2 * aux_sym_4 w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have h_step_14080 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * aux_sym_4 w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have h_step_27200 : w (b 2 ^ 7) = aux_sym_4 w b ^ 7 := by rw [map_pow, hb2]
  apply aux_le_lem_6445 (pow_ne_zero 7 hA)
  rw [← h_step_27200, ← map_mul, aux_sym_8526]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, h_step_52102, h_step_27200]
    exact mul_le_mul' le_rfl aux_sym_3668
  · rw [map_mul, h_step_27200]
    calc _ ≤ w 2 * aux_sym_4 w b ^ 8 * (aux_sym w b * aux_sym_2 D w b * aux_sym_4 w b ^ 2) := mul_le_mul' h_step_14080 aux_sym_7039
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem le_of_valuation_derivation_lem_77 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_1338 : ∀ g, aux_sym_9748 (w g) = 0) (hs : aux_sym_9970 D b)
    (hem : aux_sym w b < 1) (hpn : aux_sym_2030 D w b < aux_sym w b * aux_sym_2 D w b)
    (hmn : aux_sym_6281 D w δ b 2 ≤ w 2 * aux_sym w b * aux_sym_2 D w b) (hjm : aux_sym_9735 D w δ b ≤ aux_sym_2 D w b)
    (hnn : aux_sym_6 D w b ≤ w 2 * aux_sym w b ^ 2 * aux_sym_2 D w b) (hnb : aux_sym_5 w b ≤ w 4 * aux_sym w b ^ 8)
    (hb2 : w (b 2) = aux_sym_4 w b) (h_step_52102 : w (b 3) = aux_sym_4 w b) (h_step_47722 : aux_decl_607 D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (aux_sym_634 k b (Fin.castSucc c)) = aux_sym_4 w b) :
    aux_sym_4 w b * w (derivationDef_20 D δ (aux_sym_634 k b) c) ≤
      max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) := by
  have hA : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < aux_sym_4 w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have aux_sym_1236 := le_of_valuation_derivation_lem_381 hR D w δ b h2 hap hs hpn hmn hnb hb2 h_step_52102
  have aux_sym_3668 : w (aux_sym_3 D δ b 2) ≤ w 2 * aux_sym w b * aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by
    have h := hmn
    unfold aux_sym_6281 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (aux_sym_68 D b i j) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold aux_sym_2
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have h_step_1098 : w (aux_sym_68 D b 0 1) ≤ aux_sym_6 D w b * aux_sym_4 w b ^ 2 := by
    unfold aux_sym_6
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have h_step_8909 : w (aux_sym_68 D b 1 0) ≤ aux_sym_6 D w b * aux_sym_4 w b ^ 2 := by
    have e : aux_sym_68 D b 1 0 = -aux_sym_68 D b 0 1 := by unfold aux_sym_68; ring
    rw [e, Valuation.map_neg]; exact h_step_1098
  have aux_sym_9572 : ∀ x : F, w x ≤ w 2 * aux_sym w b * aux_sym_2 D w b * aux_sym_4 w b ^ 3 →
      w (x ^ 2) ≤ max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) * aux_sym_4 w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * aux_sym w b * aux_sym_2 D w b * aux_sym_4 w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2 * aux_sym_4 w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have aux_sym_10464 : ∀ u v p q : F, w u ≤ aux_sym_4 w b → w v ≤ aux_sym_4 w b → w p ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 →
      w q ≤ aux_sym_6 D w b * aux_sym_4 w b ^ 2 → w (u * v * p * q) ≤
        max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) * aux_sym_4 w b ^ 6 := by
    intro u v p q hu aux_sym_6589 hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ aux_sym_4 w b * aux_sym_4 w b * (aux_sym_2 D w b * aux_sym_4 w b ^ 2) * (aux_sym_6 D w b * aux_sym_4 w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu aux_sym_6589) hp') hq
      _ = aux_sym_6 D w b * aux_sym_2 D w b * aux_sym_4 w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have aux_sym_9278 : ∀ s u p : F, w s ≤ aux_sym_4 w b ^ 8 → w u ≤ aux_sym_4 w b → w p ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 →
      w (s * u * p) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ aux_sym_4 w b ^ 8 * aux_sym_4 w b * (aux_sym_2 D w b * aux_sym_4 w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have h_step_18568 : ∀ i, w (b i ^ 8) ≤ aux_sym_4 w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have h_step_40315 : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ aux_sym_4 w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (h_step_18568 i) (h_step_18568 j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = aux_sym_4 w b → w (x ^ 2) ≤
      max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) * aux_sym_4 w b ^ 6 →
      w q ≤ aux_sym_6 D w b * aux_sym_4 w b ^ 2 → w t ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) * aux_sym_4 w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine le_of_valuation_lem_480 w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ aux_sym_4 w b ^ 7 * (max (aux_sym_6 D w b * aux_sym_2 D w b) (w 4 * (aux_sym w b * aux_sym_2 D w b) ^ 2) *
            aux_sym_4 w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ aux_sym_6 D w b * aux_sym_4 w b ^ 2 * (aux_sym_2 D w b * aux_sym_4 w b ^ 11) := mul_le_mul' hq ht
        _ = aux_sym_6 D w b * aux_sym_2 D w b * aux_sym_4 w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨aux_sym_7933, l1⟩ := lt_of_valuation_lem_7 w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : derivationDef_20 D δ (aux_sym_634 2 b) 0 =
        (aux_sym_3 D δ b 2 ^ 2 + b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) / b 2 ^ 7 := by
      simp only [derivationDef_20, aux_sym_634, aux_sym_648, aux_decl_519, aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact aux_le_lem_8593 6 hA (le_of_valuation_lem_480 w (aux_sym_9572 _ aux_sym_3668)
      (aux_sym_10464 _ _ _ _ (hle 3) (hle 0) (hpe 3 1) h_step_1098))
  · have e : derivationDef_20 D δ (aux_sym_634 2 b) 1 =
        (b 2 ^ 7 * aux_sym_3 D δ b 3 ^ 2 + aux_sym_68 D b 0 1 * (b 3 ^ 8 * b 1 * aux_sym_68 D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * aux_sym_68 D b 0 1)) / b 3 ^ 14 := by
      simp only [derivationDef_20, aux_sym_634, aux_sym_648, auxDef_6083, aux_sym_246, aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_step_52102]
    exact aux_le_lem_8593 13 hA (hB _ _ _ 2 hb2 (aux_sym_9572 _ aux_sym_1236) h_step_1098
      (le_of_valuation_lem_480 w (aux_sym_9278 _ _ _ (h_step_18568 3) (hle 1) (hpe 2 0))
        (aux_sym_9278 _ _ _ (h_step_40315 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [aux_sym_634, aux_sym_648] at h
    exact absurd h (ne_of_lt aux_sym_7933)
  · have e : derivationDef_20 D δ (aux_sym_634 3 b) 0 =
        (aux_sym_3 D δ b 3 ^ 2 + b 2 * b 1 * aux_sym_68 D b 2 0 * aux_sym_68 D b 1 0) / b 3 ^ 7 := by
      simp only [derivationDef_20, aux_sym_634, aux_decl_519, aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_step_52102]
    exact aux_le_lem_8593 6 hA (le_of_valuation_lem_480 w (aux_sym_9572 _ aux_sym_1236)
      (aux_sym_10464 _ _ _ _ (hle 2) (hle 1) (hpe 2 0) h_step_8909))
  · have e : derivationDef_20 D δ (aux_sym_634 3 b) 1 =
        (b 3 ^ 7 * aux_sym_3 D δ b 2 ^ 2 + aux_sym_68 D b 1 0 * (b 2 ^ 8 * b 0 * aux_sym_68 D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * aux_sym_68 D b 1 0)) / b 2 ^ 14 := by
      simp only [derivationDef_20, aux_sym_634, auxDef_6083, aux_sym_246, aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact aux_le_lem_8593 13 hA (hB _ _ _ 3 h_step_52102 (aux_sym_9572 _ aux_sym_3668) h_step_8909
      (le_of_valuation_lem_480 w (aux_sym_9278 _ _ _ (h_step_18568 2) (hle 0) (hpe 3 1))
        (aux_sym_9278 _ _ _ (h_step_40315 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [aux_sym_634] at h
    exact absurd h (ne_of_lt l1)

def auxDef_11906 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def auxDef_5358 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem eq_of_valuation_lem_190 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : aux_sym_4 w (aux_sym_634 k b) = aux_sym_4 w b := by
  fin_cases k
  · rfl
  · show aux_sym_4 w (aux_sym_634 1 b) = aux_sym_4 w b
    have e : aux_sym_634 1 b = fun i => b (auxDef_11906 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact finset_eq_lem_99 auxDef_11906 (fun i => w (b i))
  · show aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b
    exact eq_of_valuation_lem_469 w b
  · show aux_sym_4 w (aux_sym_634 3 b) = aux_sym_4 w b
    have e : aux_sym_634 3 b = fun i => b (auxDef_5358 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact finset_eq_lem_99 auxDef_5358 (fun i => w (b i))

theorem eq_of_derivation_lem_158 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : derivationDef_20 D δ b 0 = aux_decl_519 D δ b :=
  rfl

theorem eq_of_derivation_lem_501 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    derivationDef_20 D δ b 1 = auxDef_6083 D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem eq_of_derivation_lem_397 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : derivationDef_20 D δ b 2 = auxDef_6083 D δ b :=
  rfl

theorem aux_sym_440 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem aux_lt_lem_1279 {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem eq_of_valuation_derivation_lem_271 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = aux_sym_4 w b ∧
      aux_sym_8363 D w δ b = aux_sym_4 w b * w (derivationDef_20 D δ b c) := by
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = aux_sym_4 w b
  · exact ⟨0, h0, by rw [aux_sym_8363, if_pos h0]; rfl⟩
  by_cases h2 : w (b 2) = aux_sym_4 w b
  · exact ⟨2, h2, by rw [aux_sym_8363, if_neg h0, if_pos h2]; rfl⟩
  refine ⟨1, ?_, by rw [aux_sym_8363, if_neg h0, if_neg h2]; rfl⟩
  show w (b 1) = aux_sym_4 w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have aux_sym_7933 := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have aux_sym_1247 := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = aux_sym_4 w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < aux_sym_4 w b → w (b j ^ 8) < aux_sym_4 w b ^ 8 := fun j hj => by
    rw [map_pow]; exact aux_lt_lem_1279 hj
  have : w (b 3 ^ 8) < aux_sym_4 w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 aux_sym_1247))) (hlt 0 aux_sym_7933))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem eq_of_derivation_lem_620 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = aux_sym_4 (S.w d) b) : S.aux_sym_6643 (b i) = aux_sym_4 S.aux_sym_6643 b := by
  have hA : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 b) = 0 := eq_zero_of_finset_lem_46 _ fun j _ => S.aux_sym_4058 _
  have n1 : S.aux_sym_6643 (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have aux_sym_6544 : aux_sym_4 S.aux_sym_6643 b ≠ 0 := ne_zero_of_valuation_lem_33 S.aux_sym_6643 b (hb 0)
  refine aux_eq_lem_3879 n1 aux_sym_6544 ?_ (by rw [S.aux_sym_4058, hA])
  rw [← S.size d, h]; exact (aux_lem_1613 (of_derivation_lem_49 S d) b).2

theorem lt_of_valuation_lem_103 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (aux_sym_989 : b 0 ≠ 0) (h : aux_sym w b < 1) : w (b 0) < aux_sym_4 w b ∧ w (b 1) < aux_sym_4 w b := by
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_33 w b aux_sym_989
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : aux_sym w b = 1 := by
      unfold aux_sym; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : aux_sym w b = 1 := by
      unfold aux_sym; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem aux_le_lem_5646 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : aux_sym_9748 x = 0) (h_step_15993 : aux_sym_9748 y = 0)
    (h : aux_sym_6360 x ≤ aux_sym_6360 y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (aux_lt_lem_1332 hy h).le
  · exact (aux_eq_lem_3879 hx hy h (h0x.trans h_step_15993.symm)).le

theorem aux_eq_lem_3437 {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem finset_eq_lem_64 (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem finset_eq_lem_51 (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem of_derivation_lem_127 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (aux_sym_8090 : aux_sym_9970 D b) (hX : aux_sym_9748 X = 0) (h_step_54353 : X ≠ 0)
    (h_step_37400 : aux_sym_2658 D (S.w d) (S.δ d) b ≤ X ^ 2) (h_step_18726 : aux_sym_2658 D (S.w d) (S.δ d) b ≠ 0)
    (h_step_2177 : aux_sym_6360 (aux_sym_2658 D (S.w d) (S.δ d) b) =
      aux_sym_6360 ((S.w d 2 * (aux_sym (S.w d) b * aux_sym_2 D (S.w d) b) ^ 2) ^ 2))
    (h_step_49023 : (aux_sym S.aux_sym_6643 b = 1 ∧ aux_sym_644 D S.aux_sym_6643 (S.δ d) b) ∨
      (aux_sym S.aux_sym_6643 b < 1 ∧ aux_sym_2030 D S.aux_sym_6643 b < aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b ∧
        aux_sym_6281 D S.aux_sym_6643 (S.δ d) b 2 ≤ aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b)) :
    aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) b) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_6 D (S.w d) b * aux_sym_2 D (S.w d) b) (S.aux_sym_6643 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_step_10395, h_step_40140⟩ := of_derivation_lem_208 S d b aux_sym_8090 h_step_2177
  have h_step_8113 : ∀ k : Fin 4,
      aux_sym_634 k b 0 ^ 8 + aux_sym_634 k b 3 ^ 8 = aux_sym_634 k b 1 ^ 8 + aux_sym_634 k b 2 ^ 8 := by
    intro k; have e := aux_sym_8090.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have h_step_50454 : ∀ k j, aux_sym_634 k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact aux_sym_8090.ne 0 | exact aux_sym_8090.ne 1 | exact aux_sym_8090.ne 2 | exact aux_sym_8090.ne 3
  choose c h_step_8070 hcf using fun k => eq_of_valuation_derivation_lem_271 D (S.w d) (S.δ d) (aux_sym_634 k b) (h_step_8113 k)
  have h_step_55435 : ∀ k, S.aux_sym_6643 (aux_sym_634 k b (Fin.castSucc (c k))) = aux_sym_4 S.aux_sym_6643 (aux_sym_634 k b) := fun k =>
    eq_of_derivation_lem_620 S d (aux_sym_634 k b) _ (h_step_50454 k) (h_step_8070 k)
  have sV : AuxNs2139 (finsetDef_69 D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      aux_sym_4 S.aux_sym_6643 (aux_sym_634 k b) * S.aux_sym_6643 (derivationDef_20 D (S.δ d) (aux_sym_634 k b) (c k))) := by
    unfold finsetDef_69
    refine AuxNs2139.aux_decl_213 _ fun k _ => ?_
    rw [hcf k]
    exact (aux_lem_1613 (of_derivation_lem_49 S d) _).mul (of_derivation_lem_49 S d _)
  have hp : aux_sym_68 D b 0 1 ≠ 0 := aux_sym_8090.aux_sym_8187 0 1 (by decide)
  have h_step_24372 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have aux_sym_10961 := ne_zero_of_valuation_lem_43 S.aux_sym_6643 b (aux_sym_8090.ne 0)
  have h_step_52536 := ne_zero_of_valuation_derivation_lem_13 D S.aux_sym_6643 b (aux_sym_8090.ne 0) hp
  obtain ⟨aux_sym_7579, h_step_12408⟩ : ∃ aux_sym_7579, aux_sym_7579 = S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 := ⟨_, rfl⟩
  have h_step_52934 : aux_sym_7579 ≠ 0 := h_step_12408 ▸ mul_ne_zero h_step_24372 (pow_ne_zero _ (mul_ne_zero aux_sym_10961 h_step_52536))
  have hA : aux_sym_9748 (aux_sym_4 S.aux_sym_6643 b) = 0 := eq_zero_of_finset_lem_46 _ fun i _ => S.aux_sym_4058 _
  have h_step_20568 : aux_sym_9748 (aux_sym_2 D S.aux_sym_6643 b) = 0 :=
    aux_eq_zero_lem_1528 (eq_zero_of_finset_lem_46 _ fun i _ => S.aux_sym_4058 _) (aux_eq_zero_lem_692 hA 2)
  have h_step_55991 : aux_sym_9748 (aux_sym S.aux_sym_6643 b) = 0 := aux_eq_zero_lem_1528 (aux_eq_zero_lem_1699 (S.aux_sym_4058 _) (S.aux_sym_4058 _)) hA
  have h_step_46801 : aux_sym_9748 aux_sym_7579 = 0 := h_step_12408 ▸ aux_eq_zero_lem_1664 (S.aux_sym_4058 _)
    (aux_eq_zero_lem_692 (aux_eq_zero_lem_1664 h_step_55991 h_step_20568) 2)
  have aux_sym_10836 : AuxNs2139 (S.w d 2 * (aux_sym (S.w d) b * aux_sym_2 D (S.w d) b) ^ 2) aux_sym_7579 := by
    rw [h_step_12408, eq_of_derivation_lem_201 S d]
    exact (AuxNs2139.aux_sym_169 _).mul (((aux_lem_31672 (of_derivation_lem_49 S d) b).mul (aux_lem_17623 D (of_derivation_lem_49 S d) b)).pow 2)
  have l1 : aux_sym_6360 (aux_sym_7579 ^ 2) ≤ aux_sym_6360 (X ^ 2) := by
    rw [← (aux_sym_10836.pow 2).2, ← h_step_2177]; exact aux_sym_6850 h_step_18726 h_step_37400
  have aux_sym_1247 : aux_sym_6360 aux_sym_7579 ≤ aux_sym_6360 X := by
    rw [sq, sq, aux_lem_10854 h_step_52934 h_step_52934, aux_lem_10854 h_step_54353 h_step_54353] at l1; linarith
  have h_step_20630 : aux_sym_7579 ≤ X := aux_le_lem_5646 h_step_52934 h_step_54353 h_step_46801 hX aux_sym_1247
  have h_step_37732 : S.aux_sym_6643 4 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2 ≤ S.aux_sym_6643 2 * X := by
    have aux_sym_755 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
    rw [aux_sym_755, mul_assoc, ← h_step_12408]
    exact mul_le_mul' le_rfl h_step_20630
  have hV : max (Finset.univ.sup fun k =>
      aux_sym_4 S.aux_sym_6643 (aux_sym_634 k b) * S.aux_sym_6643 (derivationDef_20 D (S.δ d) (aux_sym_634 k b) (c k)))
        (S.aux_sym_6643 4 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) =
      max (aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) (S.aux_sym_6643 4 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) := by
    rcases h_step_49023 with ⟨h_step_15944, h_step_3470⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := h_step_3470
      rw [aux_sym_644, if_neg (by rw [h_step_15944]; exact lt_irrefl 1)] at hr
      obtain ⟨h_step_48977, hnb, hnn, -⟩ := hr
      obtain ⟨h_step_29425, h_step_21032, -, hunit⟩ := le_of_valuation_derivation_lem_291 D S.aux_sym_6643 (S.δ d) b aux_sym_8090 h_step_40140
      have hu := hunit h_step_15944 h_step_48977 hnb
      rw [h_step_15944, one_pow, mul_one] at h_step_29425 h_step_21032
      have hD := le_of_valuation_derivation_lem_332 hR D S.aux_sym_6643 (S.δ d) b S.small h_step_10395 S.aux_sym_4058 aux_sym_8090 (hu 2) (hu 3) h_step_40140
      rw [h_step_15944, mul_one] at hD
      have hE := le_of_valuation_derivation_lem_190 hR D S.aux_sym_6643 (S.δ d) b S.small h_step_10395 S.aux_sym_4058 aux_sym_8090 hu h_step_40140
      have hF := le_of_valuation_derivation_lem_231 D S.aux_sym_6643 (S.δ d) b aux_sym_8090 hu hnn
      have hm : max (aux_sym_6281 D S.aux_sym_6643 (S.δ d) b 0) (aux_sym_6281 D S.aux_sym_6643 (S.δ d) b 2) ≤
          S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 b := max_le hE hD
      have hjm : aux_sym_9735 D S.aux_sym_6643 (S.δ d) b ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 b := by
        unfold aux_sym_9735
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : valuationDerivationDef_2 D S.aux_sym_6643 (S.δ d) b := ⟨aux_sym_8090, hu, h_step_21032, h_step_29425, hjm⟩
      rw [h_step_15944, one_mul]
      refine finset_eq_lem_64 _ fun k => ?_
      obtain ⟨hg', -, h_step_20194, hnn'⟩ := eq_of_valuation_derivation_lem_69 D S.aux_sym_6643 (S.δ d) b hg k
      have hG := of_valuation_derivation_lem_15 D S.aux_sym_6643 (S.δ d) (aux_sym_634 k b) S.small hg'
      have hH := of_valuation_derivation_lem_45 D S.aux_sym_6643 (S.δ d) (aux_sym_634 k b) S.small hg'
      rw [h_step_20194, hnn'] at hG hH
      rcases aux_sym_440 (c k) with h | h | h <;> rw [h]
      · rw [eq_of_derivation_lem_158]; exact hG
      · rw [eq_of_derivation_lem_501]; exact hH.2
      · rw [eq_of_derivation_lem_397]; exact hH.1
    ·
      obtain ⟨h_step_29425, h_step_21032, h23, -⟩ := le_of_valuation_derivation_lem_291 D S.aux_sym_6643 (S.δ d) b aux_sym_8090 h_step_40140
      obtain ⟨hb2, h_step_52102⟩ := h23 hem
      have h_step_46135 := le_of_valuation_derivation_lem_332 hR D S.aux_sym_6643 (S.δ d) b S.small h_step_10395 S.aux_sym_4058 aux_sym_8090 hb2 h_step_52102 h_step_40140
      have hjm := le_of_valuation_derivation_lem_418 hR D S.aux_sym_6643 (S.δ d) b S.small h_step_10395 S.aux_sym_4058 aux_sym_8090 hem hpn hmn h_step_40140
      have hK := of_valuation_derivation_lem_35 hR D S.aux_sym_6643 (S.δ d) b S.small h_step_10395 S.aux_sym_4058 aux_sym_8090 hem hpn h_step_46135 hjm
        h_step_29425 h_step_21032 hb2 h_step_52102 h_step_40140
      obtain ⟨aux_sym_7933, l1⟩ := lt_of_valuation_lem_103 S.aux_sym_6643 b (aux_sym_8090.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := h_step_55435 0
        rcases aux_sym_440 (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt aux_sym_7933)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := h_step_55435 1
        rw [eq_of_valuation_lem_190] at v
        rcases aux_sym_440 (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt aux_sym_7933)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          aux_sym_4 S.aux_sym_6643 (aux_sym_634 k b) * S.aux_sym_6643 (derivationDef_20 D (S.δ d) (aux_sym_634 k b) (c k)) ≤
            max (aux_sym_6 D S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) (S.aux_sym_6643 4 * (aux_sym S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 b) ^ 2) := by
        intro k hk
        have v := h_step_55435 k
        rw [eq_of_valuation_lem_190] at v ⊢
        exact le_of_valuation_derivation_lem_77 hR D S.aux_sym_6643 (S.δ d) b S.small h_step_10395 S.aux_sym_4058 aux_sym_8090 hem hpn h_step_46135 hjm h_step_29425
          h_step_21032 hb2 h_step_52102 h_step_40140 k hk (c k) v
      refine finset_eq_lem_51 _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (aux_sym_4 S.aux_sym_6643 (aux_sym_634 0 b) * S.aux_sym_6643 (derivationDef_20 D (S.δ d) (aux_sym_634 0 b) (c 0)))
        (aux_sym_4 S.aux_sym_6643 (aux_sym_634 1 b) * S.aux_sym_6643 (derivationDef_20 D (S.δ d) (aux_sym_634 1 b) (c 1)))) _ = _
      rw [hc0, hc1, eq_of_derivation_lem_397, eq_of_derivation_lem_397, eq_of_valuation_lem_190,
        eq_of_valuation_lem_190]
      exact hK
  rw [aux_eq_lem_8565 sV,
    aux_eq_lem_8565 ((aux_lem_26342 D (of_derivation_lem_49 S d) b).mul (aux_lem_17623 D (of_derivation_lem_49 S d) b)),
    aux_eq_lem_3437 hV h_step_37732]

theorem aux_lem_2688 : derivationAlgHomDef_13 := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ h_step_2177
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_38452 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_201 S d]; exact S.small
  have h_step_41877 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_38452 (S.ap d) hζ hs
  have aux_sym_4786 := hT K F D S a z X hz hs
  have hx := ((h_step_41877 q).2 hd).1
  refine of_derivation_lem_127 hR S d _ X (h_step_41877 q).1 hB.2.1 hB.1 ?_ ?_ h_step_2177
    (alg_hom_le_of_derivation_lem_18 hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (aux_sym_4786.2 d).1

end IntermediateFieldValuationNs23


theorem alg_hom_of_derivation_lem_20 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_14397 : ¬ ((∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ∧
        aux_decl_607 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) ↔
      (∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ∧
        aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)))) :
    aux_sym_6360 (max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) := by
  exact alg_hom_of_derivation_lem_8 IntermediateFieldValuationNs23.aux_lem_2688 hR hC hT S a z X hz hs hB d h0 h_step_14397

def auxDef_8124 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def aux_sym_6414 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem aux_eq_lem_14304 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : aux_sym_78 a ζ q j = aux_sym_6414 ζ q j * a (auxDef_8124 q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_6414, auxDef_8124]

theorem aux_eq_lem_15027 : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, auxDef_8124 q j = i := by
  decide

theorem eq_of_valuation_lem_3 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem eq_of_valuation_lem_338 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (aux_sym_78 a ζ q j) = w (a (auxDef_8124 q j)) := by
  have hc : w (aux_sym_6414 ζ q j) = 1 := by
    unfold aux_sym_6414; split_ifs
    · exact eq_of_valuation_lem_3 w hζ
    · exact w.map_one
  rw [aux_eq_lem_14304, w.map_mul, hc, one_mul]

theorem eq_of_valuation_lem_357 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : aux_sym_4 w (aux_sym_78 a ζ q) = aux_sym_4 w a := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [eq_of_valuation_lem_338 w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := aux_eq_lem_15027 q i
    rw [← eq_of_valuation_lem_338 w a hζ]
    exact Finset.le_sup (f := fun j => w (aux_sym_78 a ζ q j)) (Finset.mem_univ j)

theorem of_derivation_lem_234 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    aux_sym_68 D (aux_sym_78 a ζ q) i j =
      aux_sym_6414 ζ q i * aux_sym_6414 ζ q j * aux_sym_68 D a (auxDef_8124 q i) (auxDef_8124 q j) := by
  have hc : ∀ k, D (aux_sym_6414 ζ q k) = 0 := by
    intro k; unfold aux_sym_6414; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [aux_sym_68, aux_eq_lem_14304, D.leibniz, hc, smul_eq_mul]
  ring

theorem eq_of_valuation_derivation_lem_132 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  have h1 : ∀ k, w (aux_sym_6414 ζ q k) = 1 := by
    intro k; unfold aux_sym_6414; split_ifs
    · exact eq_of_valuation_lem_3 w hζ
    · exact w.map_one
  have aux_sym_6589 : ∀ i j, w (aux_sym_68 D (aux_sym_78 a ζ q) i j) =
      w (aux_sym_68 D a (auxDef_8124 q i) (auxDef_8124 q j)) := by
    intro i j
    rw [of_derivation_lem_234 D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold aux_sym_2
  rw [eq_of_valuation_lem_357 w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [aux_sym_6589]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (aux_sym_68 D a p.1 p.2))
      (Finset.mem_univ (auxDef_8124 q p.1, auxDef_8124 q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := aux_eq_lem_15027 q p.1
    obtain ⟨j, hj⟩ := aux_eq_lem_15027 q p.2
    have : w (aux_sym_68 D a p.1 p.2) = w (aux_sym_68 D (aux_sym_78 a ζ q) i j) := by rw [aux_sym_6589, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_78 a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem aux_ne_zero_lem_130 {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : aux_sym_78 a ζ q j ≠ 0 := by
  rw [aux_eq_lem_14304]
  refine mul_ne_zero ?_ (ha _)
  unfold aux_sym_6414; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem lt_of_valuation_lem_131 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < aux_sym_4 w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem le_of_valuation_lem_55 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : aux_sym w b ≤ 1 := by
  unfold aux_sym
  rw [div_le_one₀ (lt_of_valuation_lem_131 w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem ne_zero_of_valuation_lem_5 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : aux_sym w b ≠ 0 := by
  unfold aux_sym
  refine div_ne_zero ?_ (lt_of_valuation_lem_131 w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem ne_zero_of_valuation_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : aux_sym_9970 D a) : aux_sym_2 D w a ≠ 0 := by
  unfold aux_sym_2
  refine div_ne_zero ?_ (pow_ne_zero 2 (lt_of_valuation_lem_131 w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.aux_sym_8187 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem eq_of_valuation_lem_57 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = aux_sym_4 w b)
    (hl : w (b 0) < aux_sym_4 w b ∨ w (b 1) < aux_sym_4 w b) : aux_sym_5 w b = 1 := by
  have hn := (lt_of_valuation_lem_131 w b hb).ne'
  unfold aux_sym_5 aux_sym_246
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = aux_sym_4 w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = aux_sym_4 w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem aux_eq_lem_10099 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : aux_sym_648 (aux_sym_78 a ζ (i, !s)) = aux_sym_78 a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_648]

theorem aux_eq_zero_lem_2072 : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      auxDef_8124 q j = auxDef_8124 c j' := by
  decide

theorem aux_eq_zero_lem_1917 : aux_sym_6360 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_10656]; rfl

theorem eq_of_derivation_lem_752 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : aux_sym_9970 D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : aux_sym S.aux_sym_6643 (aux_sym_78 a ζ c) < 1)
    (hq : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ q)) : q = c := by
  have hcd : aux_sym (S.w d) (aux_sym_78 a ζ c) < 1 := lt_of_derivation_lem_76 S d _ hc
  by_cases h : aux_sym (S.w d) (aux_sym_78 a ζ q) < 1
  · exact eq_of_valuation_derivation_lem_29 (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold aux_sym_644 at hq
  rw [if_neg h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, aux_eq_lem_10099] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := aux_eq_zero_lem_2072 q c e' e
  have aux_sym_989 : aux_sym_78 a ζ q 0 ≠ 0 := aux_ne_zero_lem_130 a hζ hs.ne q 0
  have hc0 : aux_sym_78 a ζ c 0 ≠ 0 := aux_ne_zero_lem_130 a hζ hs.ne c 0
  have h_step_15944 : aux_sym (S.w d) (aux_sym_78 a ζ q) = 1 :=
    le_antisymm (le_of_valuation_lem_55 _ _ aux_sym_989) (not_lt.mp h)
  have hnd := (lt_of_valuation_lem_131 (S.w d) _ aux_sym_989).ne'
  have hm : max (S.w d (aux_sym_78 a ζ q 0)) (S.w d (aux_sym_78 a ζ q 1)) = aux_sym_4 (S.w d) (aux_sym_78 a ζ q) :=
    (div_eq_one_iff_eq hnd).mp h_step_15944
  have h_step_41736 : S.aux_sym_6643 (aux_sym_78 a ζ c j') < aux_sym_4 S.aux_sym_6643 (aux_sym_78 a ζ c) := by
    have hcc := hc
    unfold aux_sym at hcc
    rw [div_lt_one₀ (lt_of_valuation_lem_131 _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.aux_sym_6643 (a i))
  have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
  rw [eq_of_valuation_lem_357 S.aux_sym_6643 a hζ, hk'] at h_step_41736
  have e1 : aux_sym_6360 (aux_sym_4 (S.w d) a) = aux_sym_6360 (aux_sym_4 S.aux_sym_6643 a) := (aux_lem_1613 (fun g => of_derivation_lem_49 S d g) a).2
  have hlt : aux_sym_6360 (S.w d (aux_sym_78 a ζ q j)) < aux_sym_6360 (aux_sym_4 (S.w d) (aux_sym_78 a ζ q)) := by
    rw [S.size d, eq_of_valuation_lem_338 S.aux_sym_6643 a hζ q j, hj, ← eq_of_valuation_lem_338 S.aux_sym_6643 a hζ c j',
      eq_of_valuation_lem_357 (S.w d) a hζ q, e1, hk']
    exact aux_lt_lem_586 ((S.aux_sym_6643.ne_zero_iff).mpr (aux_ne_zero_lem_130 a hζ hs.ne c j')) (S.aux_sym_4058 _)
      (S.aux_sym_4058 _) h_step_41736
  have hlt' : S.w d (aux_sym_78 a ζ q j) < aux_sym_4 (S.w d) (aux_sym_78 a ζ q) := aux_lt_lem_1332 hnd hlt
  have h1 := eq_of_valuation_lem_57 (S.w d) _ aux_sym_989 hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem alg_hom_of_derivation_lem_32 (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (aux_sym_8976 : (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 a) ^ 4 ≤
      aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) :
    ¬ aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
  intro h_step_47722
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_38452 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_201 S d]; exact S.small
  have h_step_41877 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_38452 (S.ap d) hζ hs
  have aux_sym_9684 := ((h_step_41877 q).2 hq).1
  obtain ⟨-, h_step_23456⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := h_step_23456 d
  have hw : ∀ g, AuxNs2139 (S.w d g) (S.aux_sym_6643 g) := fun g => of_derivation_lem_49 S d g
  have aux_sym_989 := aux_ne_zero_lem_130 a hζ hs.ne q 0
  have hR := ((hw 2).mul (((aux_lem_31672 hw (aux_sym_78 a (algebraMap K F z) q)).mul
    (aux_lem_17623 D hw (aux_sym_78 a (algebraMap K F z) q))).pow 2)).pow 2
  rw [eq_of_valuation_derivation_lem_132 D S.aux_sym_6643 a hζ hD q] at hR
  have h2 : S.aux_sym_6643 2 ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr two_ne_zero
  have hL : (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (ne_zero_of_valuation_lem_5 S.aux_sym_6643 _ aux_sym_989) (ne_zero_of_valuation_derivation_lem_18 S.aux_sym_6643 a hs))
  have aux_sym_3783 : (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 a) ^ 2) ^ 2 =
      (S.aux_sym_6643 2 * S.aux_sym_6643 2) * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) ≤
      aux_sym_6360 ((S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 a) ^ 2) ^ 2) := by
    rw [← hlg, aux_sym_9684, ← hR.2]
    exact aux_sym_6850 (by rw [← aux_sym_9684]; exact hxd) h_step_47722
  have aux_sym_1247 := aux_sym_6850 hL aux_sym_8976
  rw [aux_sym_3783, aux_lem_10854 (mul_ne_zero h2 h2) hL, aux_lem_10854 h2 h2] at l1
  have aux_sym_2187 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have := aux_lt_lem_586 h2 (S.aux_sym_4058 2) (S.aux_sym_4058 1) (by rw [S.aux_sym_6643.map_one]; exact S.small)
    rwa [S.aux_sym_6643.map_one, aux_eq_zero_lem_1917] at this
  linarith

theorem eq_of_derivation_lem_649 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : aux_decl_519 D δ ![c 0, c 2, c 1, c 3] = aux_decl_519 D δ c := by
  simp [aux_decl_519, aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_68, Fin.succAbove]
  ring

theorem aux_lem_5980 {F : Type} [Field F] (x0 x1 aux_sym_9368 aux_sym_9616 m1 aux_sym_1112 H aux_sym_3078 h_step_17267 aux_sym_1061 h_step_11777 h_step_53994 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : aux_sym_9368 ≠ 0) (h3 : aux_sym_9616 ≠ 0)
    (h_step_12408 : x0 ^ 7 * aux_sym_1061 = x1 ^ 7 * h_step_11777 + aux_sym_9368 ^ 7 * h_step_53994)
    (h_step_8187 : x0 ^ 7 * aux_sym_9616 * aux_sym_3078 = x1 * aux_sym_9368 ^ 7 * h_step_53994 - (x0 ^ 8 - x1 ^ 8) * h_step_11777)
    (h_step_21208 : x0 ^ 7 * aux_sym_9616 * h_step_17267 = aux_sym_9368 * x1 ^ 7 * h_step_11777 - (x0 ^ 8 - aux_sym_9368 ^ 8) * h_step_53994)
    (hM : x1 ^ 7 * aux_sym_1112 + aux_sym_9368 ^ 7 * m1 = H * aux_sym_1061) :
    (x0 ^ 7 * aux_sym_1112 ^ 2 + h_step_11777 * (aux_sym_9368 ^ 8 * aux_sym_9616 * aux_sym_3078 + (x0 ^ 8 - x1 ^ 8) * x0 * h_step_11777)) / aux_sym_9368 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_step_53994 * (x1 ^ 8 * aux_sym_9616 * h_step_17267 + (x0 ^ 8 - aux_sym_9368 ^ 8) * x0 * h_step_53994)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - aux_sym_9368 ^ 8)) * aux_sym_1061 * (aux_sym_9368 ^ 7 * h_step_53994 - x1 ^ 7 * h_step_11777) +
        2 * H * (aux_sym_1112 * h_step_11777 * x1 ^ 14 - m1 * h_step_53994 * aux_sym_9368 ^ 14)) / (x1 ^ 14 * aux_sym_9368 ^ 14) := by
  have e1 : m1 = (H * aux_sym_1061 - x1 ^ 7 * aux_sym_1112) / aux_sym_9368 ^ 7 := by
    field_simp
    linear_combination hM
  have h_step_54770 : aux_sym_1061 = (x1 ^ 7 * h_step_11777 + aux_sym_9368 ^ 7 * h_step_53994) / x0 ^ 7 := by
    field_simp
    linear_combination h_step_12408
  have h_step_39727 : aux_sym_3078 = (x1 * aux_sym_9368 ^ 7 * h_step_53994 - (x0 ^ 8 - x1 ^ 8) * h_step_11777) / (x0 ^ 7 * aux_sym_9616) := by
    field_simp
    linear_combination h_step_8187
  have h_step_15640 : h_step_17267 = (aux_sym_9368 * x1 ^ 7 * h_step_11777 - (x0 ^ 8 - aux_sym_9368 ^ 8) * h_step_53994) / (x0 ^ 7 * aux_sym_9616) := by
    field_simp
    linear_combination h_step_21208
  subst e1
  subst h_step_54770
  subst h_step_39727
  subst h_step_15640
  field_simp
  ring

theorem le_of_valuation_lem_66 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem le_of_valuation_lem_107 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem le_of_valuation_derivation_lem_72 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (aux_sym_8036 : ∀ j, c j ≠ 0) (h0 : w (c 0) < aux_sym_4 w c) (h1 : w (c 1) = aux_sym_4 w c)
    (h2' : w (c 2) = aux_sym_4 w c) :
    aux_sym_4 w c * w (auxDef_6083 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : aux_sym_4 w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (aux_sym_8036 1)
  have h_step_31538 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have h_step_8279 : ∀ i, w (c i ^ 4) ≤ aux_sym_4 w c ^ 4 := fun i => le_of_valuation_lem_107 w (hci i) 4
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : aux_sym_2 D w c * aux_sym_4 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) := by
      simp only [aux_sym_2]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (aux_sym_3 D δ c k) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3 := by
    intro k
    have h : aux_sym_6281 D w δ c k ≤ aux_sym_9735 D w δ c := Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ k)
    have e : aux_sym_6281 D w δ c k * aux_sym_4 w c ^ 3 = w (aux_sym_3 D δ c k) := by
      simp only [aux_sym_6281]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_step_49655 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    norm_num at h
    linear_combination h
  have h_step_12408 : c 0 ^ 7 * aux_sym_68 D c 0 3 = c 1 ^ 7 * aux_sym_68 D c 1 3 + c 2 ^ 7 * aux_sym_68 D c 2 3 := by
    simp only [aux_sym_68]
    linear_combination D (c 3) * heq - c 3 * h_step_49655
  have h_step_8187 : c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1 =
      c 1 * c 2 ^ 7 * aux_sym_68 D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * aux_sym_68 D c 1 3 := by
    simp only [aux_sym_68]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_step_49655
  have h_step_21208 : c 0 ^ 7 * c 3 * aux_sym_68 D c 0 2 =
      c 2 * c 1 ^ 7 * aux_sym_68 D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * aux_sym_68 D c 2 3 := by
    simp only [aux_sym_68]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_step_49655
  have hM : c 1 ^ 7 * aux_sym_3 D δ c 2 + c 2 ^ 7 * aux_sym_3 D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        aux_sym_68 D c 0 3 := by
    simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_step_49655
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have aux_sym_9300 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at aux_sym_9300
  have key : auxDef_6083 D δ c - auxDef_6083 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * aux_sym_68 D c 0 3 *
          (c 2 ^ 7 * aux_sym_68 D c 2 3 - c 1 ^ 7 * aux_sym_68 D c 1 3) +
        2 * H * (aux_sym_3 D δ c 2 * aux_sym_68 D c 1 3 * c 1 ^ 14 - aux_sym_3 D δ c 1 * aux_sym_68 D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : auxDef_6083 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * aux_sym_3 D δ c 1 ^ 2 + aux_sym_68 D c 2 3 *
        (c 1 ^ 8 * c 3 * aux_sym_68 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * aux_sym_68 D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : auxDef_6083 D δ c = (c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2 + aux_sym_68 D c 1 3 *
        (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * aux_sym_68 D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact aux_lem_5980 (c 0) (c 1) (c 2) (c 3) (aux_sym_3 D δ c 1) (aux_sym_3 D δ c 2) H (aux_sym_68 D c 0 1)
      (aux_sym_68 D c 0 2) (aux_sym_68 D c 0 3) (aux_sym_68 D c 1 3) (aux_sym_68 D c 2 3) (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)
      h_step_12408 h_step_8187 h_step_21208 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at aux_sym_9300
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_step_3918 : aux_sym_4 w c = N at *
  generalize h_step_23456 : max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) = T at *
  generalize h_step_28935 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize h_step_17269 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_step_43943 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_step_28935 ▸ w.map_sub_le (h_step_8279 0) (h_step_8279 1)
  have hQ : w Q ≤ N ^ 4 := h_step_17269 ▸ w.map_sub_le (h_step_8279 0) (h_step_8279 2)
  have hG : w G ≤ N ^ 4 :=
    h_step_43943 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (h_step_8279 0) (h_step_8279 3)) (h_step_8279 1)) (h_step_8279 2)
  have h_step_5484 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((le_of_valuation_lem_66 w hP hQ).trans_eq (by rw [← pow_add]))
      ((le_of_valuation_lem_66 w hG (h_step_8279 3)).trans_eq (by rw [← pow_add]))
  generalize h_step_53363 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := aux_sym_9300
  have h_step_53716 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_step_31538)) h_step_5484
  have aux_sym_5944 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w hP hQ) hG) (h_step_8279 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (le_of_valuation_lem_66 w h_step_5484 (le_of_valuation_lem_107 w (h_step_8279 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w hP hQ)
        (w.map_add_le (le_of_valuation_lem_66 w (h_step_8279 1) hQ) (le_of_valuation_lem_66 w (h_step_8279 2) hP))).trans_eq
        (by simp only [← pow_add])
    have aux_sym_6438 : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w
        (le_of_valuation_lem_66 w h_step_31538 hP) hQ) (h_step_8279 1)) (h_step_8279 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) aux_sym_6438
  have h_step_54309 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := le_of_valuation_lem_107 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_step_31538)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            le_of_valuation_lem_66 w (le_of_valuation_lem_66 w le_rfl hr) h_step_5484
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_step_31538)
    · exact le_of_valuation_lem_66 w le_rfl aux_sym_5944
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * aux_sym_68 D c 0 3 *
          (c 2 ^ 7 * aux_sym_68 D c 2 3 - c 1 ^ 7 * aux_sym_68 D c 1 3) +
        2 * H * (aux_sym_3 D δ c 2 * aux_sym_68 D c 1 3 * c 1 ^ 14 - aux_sym_3 D δ c 1 * aux_sym_68 D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w h_step_54309 (aux_sym_7039 0 3))
        (w.map_sub_le (le_of_valuation_lem_66 w (le_of_valuation_lem_107 w (hci 2) 7) (aux_sym_7039 2 3))
          (le_of_valuation_lem_66 w (le_of_valuation_lem_107 w (hci 1) 7) (aux_sym_7039 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w le_rfl h_step_53716)
        (w.map_sub_le
          (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w (hmi 2) (aux_sym_7039 1 3))
            (le_of_valuation_lem_107 w (hci 1) 14))
          (le_of_valuation_lem_66 w (le_of_valuation_lem_66 w (hmi 1) (aux_sym_7039 2 3))
            (le_of_valuation_lem_107 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * aux_sym_68 D c 0 3 *
          (c 2 ^ 7 * aux_sym_68 D c 2 3 - c 1 ^ 7 * aux_sym_68 D c 1 3) +
        2 * H * (aux_sym_3 D δ c 2 * aux_sym_68 D c 1 3 * c 1 ^ 14 - aux_sym_3 D δ c 1 * aux_sym_68 D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem eq_of_valuation_lem_176 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ aux_sym_4 w c)
    (h1 : w (c 1) ≠ aux_sym_4 w c) : w (c 2) = aux_sym_4 w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ aux_sym_4 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : aux_sym_4 w c = w (c i) := hi
  have h3 : w (c 3) = aux_sym_4 w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ aux_sym_4 w c → w (c j) ^ 8 < aux_sym_4 w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = aux_sym_4 w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < aux_sym_4 w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem eq_of_derivation_lem_54 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    aux_sym_3 D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem eq_zero_of_valuation_lem_19 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem lt_of_valuation_lem_179 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := eq_of_valuation_lem_3 w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have h_step_14352 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have aux_sym_6438 : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact h_step_14352 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt aux_sym_6438 (h_step_14352 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (h_step_14352 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact h_step_14352 0)

theorem le_of_valuation_lem_175 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := eq_of_valuation_lem_3 w hζ
  have h_step_21213 : (2 : F) ≠ 0 := two_ne_zero
  have aux_sym_5848 : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_step_21213
  have h_step_31538 : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := eq_zero_of_valuation_lem_19 w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (lt_of_valuation_lem_179 w h2 hζ)
  have aux_sym_8291 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [aux_sym_8291] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl h_step_31538
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have h_step_6520 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr aux_sym_5848)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self h_step_21213]
      ring
    rw [e]
    exact w.map_sub_le h_step_6520 hA
  have aux_sym_8197 : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← aux_sym_8197, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem le_of_valuation_lem_25 {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 h_step_11777 h_step_53994 h_step_34684 h_step_24685 e1 aux_sym_7858 : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (aux_sym_514 : w c2 ≤ N) (h13 : w h_step_11777 ≤ Q * N ^ 2) (h23 : w h_step_53994 ≤ Q * N ^ 2)
    (h21 : w h_step_34684 ≤ Q * N ^ 2) (h32 : w h_step_24685 ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (h_step_9279 : w aux_sym_7858 ≤ w 2 * N) :
    w ((4 * z * (aux_sym_7858 * h_step_34684 + e1 * h_step_24685)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * h_step_11777)) + 4 * z * (aux_sym_7858 * h_step_34684 + e1 * h_step_24685)) +
      2 * z ^ 2 * t * M * (c2 * h_step_11777) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_step_11777) ^ 2 -
      2 * z ^ 4 * c1 * c2 * h_step_11777 * h_step_53994) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have h_step_31538 : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' h_step_31538 h_step_31538
  have h_step_397 : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have h_step_37723 : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans h_step_31538) h_step_397.le
  have aux_sym_2947 : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans h_step_31538) (by rw [w.map_mul, h_step_397, mul_one]; exact h_step_31538)
  have hP : w (c2 * h_step_11777) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w h_step_11777 ≤ N * (Q * N ^ 2) := mul_le_mul' aux_sym_514 h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (aux_sym_7858 * h_step_34684 + e1 * h_step_24685)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (aux_sym_7858 * h_step_34684 + e1 * h_step_24685) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w aux_sym_7858 * w h_step_34684 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' h_step_9279 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w h_step_24685 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (aux_sym_7858 * h_step_34684 + e1 * h_step_24685) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * h_step_11777)) + 4 * z * (aux_sym_7858 * h_step_34684 + e1 * h_step_24685)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have aux_sym_7472 : w (-(z ^ 2 * M) - t * (c2 * h_step_11777)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * h_step_11777) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_step_37723 hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * h_step_11777)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_step_31538 aux_sym_7472
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (aux_sym_7858 * h_step_34684 + e1 * h_step_24685)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_step_31538 le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (aux_sym_7858 * h_step_34684 + e1 * h_step_24685)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * h_step_11777)) + 4 * z * (aux_sym_7858 * h_step_34684 + e1 * h_step_24685))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * h_step_11777)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * h_step_11777)) = w 2 * w t * w M * w (c2 * h_step_11777) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h_step_37723) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have aux_sym_9222 : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_step_11777) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht aux_sym_2947) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have aux_sym_8421 : w (2 * z ^ 4 * c1 * c2 * h_step_11777 * h_step_53994) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * h_step_11777 * h_step_53994) = w 2 * w c1 * w c2 * w h_step_11777 * w h_step_53994 := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) aux_sym_514) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) aux_sym_9222) aux_sym_8421

theorem alg_hom_le_of_valuation_derivation_lem_8 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (aux_sym_8036 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = aux_sym_4 w c) :
    ∃ u : F, w u = 1 ∧ aux_sym_4 w c * w (aux_decl_519 D δ (aux_sym_425 (algebraMap K F y) 2 c) - u * aux_decl_519 D δ c) ≤
      w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have h_step_19052 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := le_of_valuation_lem_175 (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ h_step_19052 ht ⊢
  have hw := eq_of_valuation_lem_3 w hζ
  have h_step_48837 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, h_step_19052, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := aux_sym_8036 0
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2 := by
    intro i j
    have h1 : w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      unfold aux_sym_2
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (aux_sym_3 D δ c 0) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3 := by
    have h1 : aux_sym_6281 D w δ c 0 ≤ aux_sym_9735 D w δ c := Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ 0)
    have h3 : w (aux_sym_3 D δ c 0) = aux_sym_6281 D w δ c 0 * aux_sym_4 w c ^ 3 := by
      unfold aux_sym_6281
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [eq_of_derivation_lem_54] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * aux_sym_4 w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have aux_sym_1305 : aux_sym_425 ζ 2 c 0 = c 0 := rfl
  have f1 : aux_sym_425 ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : aux_sym_425 ζ 2 c 2 = c 2 := rfl
  have aux_sym_2616 : aux_sym_425 ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have aux_sym_8526 : aux_decl_519 D δ (aux_sym_425 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (aux_decl_519 D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [aux_decl_519, eq_of_derivation_lem_54, aux_sym_1305, f1, f2, aux_sym_2616, aux_sym_68, h_step_48837]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := le_of_valuation_lem_25 w (aux_sym_4 w c) (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (aux_sym_7039 1 3) (aux_sym_7039 2 3) (aux_sym_7039 2 1) (aux_sym_7039 3 2) hmi (he 1) (he 3)
  rw [← aux_sym_8526] at hT
  have e : aux_decl_519 D δ (aux_sym_425 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (aux_decl_519 D δ c * c 0 ^ 7) =
      (aux_decl_519 D δ (aux_sym_425 ζ 2 c) - ζ ^ 4 * aux_decl_519 D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have aux_sym_10106 : (0 : Γ) < aux_sym_4 w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 aux_sym_6804)
  have e2 : aux_sym_4 w c * w (aux_decl_519 D δ (aux_sym_425 ζ 2 c) - ζ ^ 4 * aux_decl_519 D δ c) =
      w (aux_decl_519 D δ (aux_sym_425 ζ 2 c) - ζ ^ 4 * aux_decl_519 D δ c) * aux_sym_4 w c ^ 7 / aux_sym_4 w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 aux_sym_6804)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ aux_sym_10106]
  calc _ ≤ w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * aux_sym_4 w c ^ 6) := hT
    _ = w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 * aux_sym_4 w c ^ 6 := (mul_assoc _ _ _).symm

theorem le_of_valuation_lem_377 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := eq_of_valuation_lem_3 w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have aux_sym_5848 : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_step_41701
  have h_step_7046 : w 2 ≤ 1 := h2.le
  have aux_sym_1264 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at aux_sym_1264 hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have aux_sym_10179 : w (δ (-1)) ≤ w 2 := by
    have := aux_sym_1264 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have aux_sym_9439 : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le aux_sym_10179 this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr aux_sym_5848)).mp (by rwa [mul_one])
  have aux_sym_6589 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have aux_sym_8729 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, aux_sym_6589, w.map_mul, hwi, mul_one] at aux_sym_8729
  have aux_sym_5471 := aux_sym_1264 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at aux_sym_5471
  have aux_sym_5185 := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at aux_sym_5185
  have aux_sym_755 : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have aux_sym_6691 : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [aux_sym_755]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le aux_sym_8729 (aux_sym_6691 _ aux_sym_5471))
      (aux_sym_6691 _ (d1.trans (le_of_eq rfl)))) aux_sym_5185) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr aux_sym_5848)).mp h4
  have aux_sym_6754 := hmul ζ ζ
  rw [hz, mul_one, mul_one] at aux_sym_6754
  have aux_sym_10151 := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at aux_sym_10151
  have h_step_10556 : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [h_step_10556] at aux_sym_10151
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le aux_sym_10151 ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem eq_of_derivation_lem_683 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    aux_sym_14 D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [aux_sym_14, Matrix.det_fin_three]
  rfl

theorem alg_hom_le_of_valuation_derivation_lem_13 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (aux_sym_8036 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < aux_sym_4 w c)
    (h2' : w (c 2) = aux_sym_4 w c) :
    ∃ u : F, w u = 1 ∧ aux_sym_4 w c * w (auxDef_6083 D δ (aux_sym_425 (algebraMap K F y) 2 c) - u * auxDef_6083 D δ c) ≤
      w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_41701 : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have h_step_19052 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ h_step_19052 ⊢
  have h_step_13026 := eq_of_valuation_lem_3 w hζ
  have h_step_48837 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, h_step_19052, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, h_step_13026, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (aux_sym_8036 2)
  have hc : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (aux_sym_68 D c i j) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2 := by
    intro i j
    have h1 : w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      unfold aux_sym_2
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have aux_sym_3668 : w (aux_sym_3 D δ c 2) ≤ max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3 := by
    have h1 : aux_sym_6281 D w δ c 2 ≤ aux_sym_9735 D w δ c :=
      Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ 2)
    have h3 : w (aux_sym_3 D δ c 2) = aux_sym_6281 D w δ c 2 * aux_sym_4 w c ^ 3 := by
      unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * aux_sym_4 w c := by
    intro i
    have := hmul ζ (c i)
    rw [h_step_13026, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := le_of_valuation_lem_377 w δ hap h2 h_step_41701 hζ
  have h_step_7046 : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have aux_sym_514 := hc 2
  have hc3 := hc 3
  have h_step_35559 := hP 1 3
  have h_step_18496 := hP 0 3
  have h_step_47847 := hP 0 1
  have he1 := he 1
  have h_step_9279 := he 3
  have aux_sym_9871 : aux_sym_425 ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [aux_sym_9871]
  have aux_sym_3389 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have aux_sym_8407 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have aux_sym_6691 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have aux_sym_5404 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have h_step_19122 : aux_sym_68 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * aux_sym_68 D c 1 3) := by
    simp only [aux_sym_68, aux_sym_8407, aux_sym_5404, h_step_48837]; ring
  have h_step_4541 : aux_sym_68 D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * aux_sym_68 D c 0 3 := by
    simp only [aux_sym_68, aux_sym_3389, aux_sym_8407, h_step_48837]; ring
  have hbe : aux_sym_246 ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [aux_sym_246, aux_sym_3389, aux_sym_8407]; linear_combination heq - c 3 ^ 8 * hζ
  have h_step_2602 : c 3 * aux_sym_68 D c 0 1 = c 1 * aux_sym_68 D c 0 3 - c 0 * aux_sym_68 D c 1 3 := by
    simp only [aux_sym_68]; ring
  have h_step_39758 : aux_sym_3 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(aux_sym_3 D δ c 2) + ζ ^ 4 * c 0 * aux_sym_68 D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * aux_sym_68 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * aux_sym_68 D c 0 1) +
        ζ ^ 2 * c 0 * aux_sym_68 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [aux_sym_3, eq_of_derivation_lem_683, Function.comp_apply, aux_sym_68, aux_sym_3389, aux_sym_8407, aux_sym_5404, h_step_48837]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : auxDef_6083 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * aux_sym_3 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        aux_sym_68 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          aux_sym_68 D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + aux_sym_246 ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            aux_sym_68 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : auxDef_6083 D δ c = (c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2 + aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * aux_sym_68 D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, h_step_19122, h_step_4541, hbe, h_step_39758]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * aux_sym_68 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * aux_sym_68 D c 0 1) +
        ζ ^ 2 * c 0 * aux_sym_68 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, h_step_13026, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * aux_sym_68 D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * aux_sym_68 D c 0 1)
          ≤ 1 * (w 2 * aux_sym_4 w c * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, h_step_13026, one_pow, one_mul]
      calc w (c 0) * w (aux_sym_68 D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ aux_sym_4 w c * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(aux_sym_3 D δ c 2) + ζ ^ 4 * c 0 * aux_sym_68 D c 1 3) ≤
      max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact aux_sym_3668) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, h_step_13026, one_pow, one_mul]
    calc w (c 0) * w (aux_sym_68 D c 1 3) ≤ aux_sym_4 w c * (max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 2) := by
          gcongr
      _ = max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) * aux_sym_4 w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * aux_sym_68 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * aux_sym_68 D c 0 1) +
        ζ ^ 2 * c 0 * aux_sym_68 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize aux_sym_68 D c 1 3 = aux_sym_763 at h_step_35559 h_step_2602 hA ⊢
  generalize aux_sym_68 D c 0 3 = h_step_44685 at h_step_18496 h_step_2602 ⊢
  generalize aux_sym_68 D c 0 1 = h_step_11978 at h_step_47847 h_step_2602 ⊢
  generalize aux_sym_3 D δ c 2 = aux_sym_1112 at aux_sym_3668 hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * aux_sym_763 * aux_sym_1112 +
      2 * ζ ^ 2 * (-aux_sym_1112 + ζ ^ 4 * c 0 * aux_sym_763) * E + E ^ 2) -
      2 * ζ ^ 4 * aux_sym_763 * (c 2 ^ 8 * c 1 * h_step_44685 - c 3 ^ 8 * c 0 * aux_sym_763) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * aux_sym_763 * aux_sym_1112 +
      2 * ζ ^ 2 * (-aux_sym_1112 + ζ ^ 4 * c 0 * aux_sym_763) * E + E ^ 2) -
      2 * ζ ^ 4 * aux_sym_763 * (c 2 ^ 8 * c 1 * h_step_44685 - c 3 ^ 8 * c 0 * aux_sym_763)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr aux_sym_6804) 14)]
    generalize max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) = M at h_step_35559 h_step_18496 h_step_47847 aux_sym_3668 hA hE ⊢
    generalize aux_sym_4 w c = N at hc0 hc1 aux_sym_514 hc3 h_step_35559 h_step_18496 h_step_47847 aux_sym_3668 hA hE ⊢
    generalize -aux_sym_1112 + ζ ^ 4 * c 0 * aux_sym_763 = A at hA ⊢
    have h_step_45970 : w (c 0 ^ 7 * (2 * c 0 * aux_sym_763 * aux_sym_1112 + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * aux_sym_763 * (c 2 ^ 8 * c 1 * h_step_44685 - c 3 ^ 8 * c 0 * aux_sym_763)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * aux_sym_763 * aux_sym_1112) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w aux_sym_763 * w aux_sym_1112 ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, h_step_13026, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have aux_sym_9222 : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * aux_sym_763 * aux_sym_1112 + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) aux_sym_9222
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * h_step_44685) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have aux_sym_8753 : w (c 3 ^ 8 * c 0 * aux_sym_763) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, h_step_13026, one_pow, mul_one]
        calc w 2 * w aux_sym_763 * w (c 2 ^ 8 * c 1 * h_step_44685 - c 3 ^ 8 * c 0 * aux_sym_763)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 aux_sym_8753
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * aux_sym_763 * aux_sym_1112 + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * aux_sym_763 * (c 2 ^ 8 * c 1 * h_step_44685 - c 3 ^ 8 * c 0 * aux_sym_763))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl h_step_45970
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * aux_sym_763 * aux_sym_1112 + ζ ^ 4 * c 0 ^ 9 * aux_sym_763 ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * aux_sym_763 ^ 2) * heq + (-ζ ^ 4 * aux_sym_763 * c 2 ^ 8) * h_step_2602

theorem matrix_det_lem_43 {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem eq_of_derivation_lem_586 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D a b k = b (k.succAbove 0) * aux_sym_68 D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 1) := by
  have h := matrix_det_lem_43 (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold aux_sym_14
  rw [h]
  simp only [aux_sym_68]

theorem le_of_valuation_derivation_lem_110 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (aux_sym_68 D c i j) ≤ P) (k : Fin 4) :
    w (aux_sym_3 D δ (η • c) k - η ^ 3 * aux_sym_3 D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : aux_sym_3 D δ (η • c) k - η ^ 3 * aux_sym_3 D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * aux_sym_68 D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * aux_sym_68 D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * aux_sym_68 D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [aux_sym_3, eq_of_derivation_lem_586, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, aux_sym_68,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * aux_sym_68 D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * aux_sym_68 D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * aux_sym_68 D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem le_of_valuation_lem_403 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem aux_le_lem_10038 {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem eq_of_derivation_lem_631 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    aux_sym_68 D (η • c) i j = η ^ 2 * aux_sym_68 D c i j := by
  simp only [aux_sym_68, Pi.smul_apply, smul_eq_mul, D.leibniz, hD, smul_zero, add_zero]
  ring

theorem le_of_valuation_derivation_lem_394 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : aux_sym_49 2 w δ)
    (η : F) (hη : w η = 1) (h_step_25833 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (aux_sym_6804 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (aux_sym_68 D c i j) ≤ P * N ^ 2) (aux_sym_5952 : w (aux_sym_3 D δ c 0) ≤ J * N ^ 3) :
    N * w (aux_decl_519 D δ (η • c) - η⁻¹ * aux_decl_519 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := le_of_valuation_derivation_lem_110 D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, aux_sym_7719⟩ : ∃ e, e = aux_sym_3 D δ (η • c) 0 - η ^ 3 * aux_sym_3 D δ c 0 := ⟨_, rfl⟩
  rw [← aux_sym_7719] at he
  have hm : aux_sym_3 D δ (η • c) 0 = η ^ 3 * aux_sym_3 D δ c 0 + e := by rw [aux_sym_7719]; ring
  have aux_sym_8526 : (aux_decl_519 D δ (η • c) - η⁻¹ * aux_decl_519 D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * aux_sym_3 D δ c 0 * e + e ^ 2 := by
    unfold aux_decl_519
    rw [hm]
    simp only [eq_of_derivation_lem_631 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have aux_sym_6589 := congrArg w aux_sym_8526
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at aux_sym_6589
  have hb := le_of_valuation_lem_403 w h2 η (aux_sym_3 D δ c 0) e hη N P J aux_sym_5952 he
  rw [← aux_sym_6589] at hb
  exact aux_le_lem_10038 7 6 rfl aux_sym_6804 hb

theorem le_of_valuation_derivation_lem_123 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : aux_sym_49 2 w δ)
    (η : F) (hη : w η = 1) (h_step_25833 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (aux_sym_6804 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (aux_sym_514 : c 2 ≠ 0)
    (hP : ∀ i j, w (aux_sym_68 D c i j) ≤ P * N ^ 2) (aux_sym_5952 : w (aux_sym_3 D δ c 2) ≤ J * N ^ 3) :
    N * w (auxDef_6083 D δ (η • c) - η⁻¹ * auxDef_6083 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := le_of_valuation_derivation_lem_110 D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, aux_sym_7719⟩ : ∃ e, e = aux_sym_3 D δ (η • c) 2 - η ^ 3 * aux_sym_3 D δ c 2 := ⟨_, rfl⟩
  rw [← aux_sym_7719] at he
  have hm : aux_sym_3 D δ (η • c) 2 = η ^ 3 * aux_sym_3 D δ c 2 + e := by rw [aux_sym_7719]; ring
  have aux_sym_8526 : (auxDef_6083 D δ (η • c) - η⁻¹ * auxDef_6083 D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * aux_sym_3 D δ c 2 * e + e ^ 2) := by
    unfold auxDef_6083 aux_sym_246
    rw [hm]
    simp only [eq_of_derivation_lem_631 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have aux_sym_6589 := congrArg w aux_sym_8526
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at aux_sym_6589
  have hb := le_of_valuation_lem_403 w h2 η (aux_sym_3 D δ c 2) e hη N P J aux_sym_5952 he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * aux_sym_3 D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← aux_sym_6589] at hb'
  exact aux_le_lem_10038 14 13 rfl aux_sym_6804 hb'

theorem eq_of_valuation_lem_18 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem alg_hom_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (b : Fin 4 → F)
    (aux_sym_8036 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ aux_sym_4 w b → w (b 2) ≠ aux_sym_4 w b → w (b 1) = aux_sym_4 w b) :
    max (aux_sym_8363 D w δ (algebraMap K F y • b)) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) =
      max (aux_sym_8363 D w δ b) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) := by
  have h_step_48699 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := eq_of_valuation_lem_3 w h_step_48699
  have h_step_25833 : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : aux_sym_4 w (algebraMap K F y • b) = aux_sym_4 w b := by simp only [aux_sym_4, hw]
  have aux_sym_6804 : aux_sym_4 w b ≠ 0 := (lt_of_valuation_lem_131 w b (aux_sym_8036 0)).ne'
  have hN : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (aux_sym_68 D b i j) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 := by
    intro i j
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have aux_sym_5952 : ∀ k, w (aux_sym_3 D δ b k) ≤ aux_sym_9735 D w δ b * aux_sym_4 w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := aux_sym_6281 D w δ b) (Finset.mem_univ k)
    have e : w (aux_sym_3 D δ b k) = aux_sym_6281 D w δ b k * aux_sym_4 w b ^ 3 := by
      rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold aux_sym_8363
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = aux_sym_4 w b
  · rw [if_pos h0, if_pos h0]
    exact eq_of_valuation_lem_18 w _ _ _ _ _ hu
      (le_of_valuation_derivation_lem_394 D w δ h2' hap _ hη h_step_25833 hD b _ _ _ aux_sym_6804 hN h0 (aux_sym_8036 0) hP (aux_sym_5952 0))
  · rw [if_neg h0, if_neg h0]
    by_cases aux_sym_514 : w (b 2) = aux_sym_4 w b
    · rw [if_pos aux_sym_514, if_pos aux_sym_514]
      exact eq_of_valuation_lem_18 w _ _ _ _ _ hu
        (le_of_valuation_derivation_lem_123 D w δ h2' hap _ hη h_step_25833 hD b _ _ _ aux_sym_6804 hN aux_sym_514 (aux_sym_8036 2) hP (aux_sym_5952 2))
    · rw [if_neg aux_sym_514, if_neg aux_sym_514]
      have hb1 := h1 h0 aux_sym_514
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ aux_sym_4 w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (aux_sym_68 D ![b 0, b 2, b 1, b 3] i j) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 := by
        intro i j
        simp only [aux_sym_68, hs']
        exact hP _ _
      have aux_sym_4595 : aux_sym_3 D δ ![b 0, b 2, b 1, b 3] 2 = aux_sym_3 D δ b 1 := by
        simp only [aux_sym_3, eq_of_derivation_lem_586]
        rfl
      exact eq_of_valuation_lem_18 w _ _ _ _ _ hu
        (le_of_valuation_derivation_lem_123 D w δ h2' hap _ hη h_step_25833 hD _ _ _ _ aux_sym_6804 hsN hb1 (aux_sym_8036 1) hsP
          (aux_sym_4595 ▸ aux_sym_5952 1))

theorem alg_hom_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (b : Fin 4 → F)
    (aux_sym_8036 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (aux_sym_8363 D w δ (algebraMap K F y • b)) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) =
      max (aux_sym_8363 D w δ b) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) := by
  refine alg_hom_of_valuation_derivation_lem_5 D w δ h2 hap b aux_sym_8036 y hy fun h0 aux_sym_514 => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : aux_sym_4 w ![b 0, b 2, b 1, b 3] = aux_sym_4 w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := eq_of_valuation_lem_176 w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact aux_sym_514)
  rw [hsA] at hc
  exact hc

theorem alg_hom_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (b : Fin 4 → F)
    (aux_sym_8036 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (aux_sym_8363 D w δ (algebraMap K F y • b)) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) =
      max (aux_sym_8363 D w δ b) (w 2 * max (aux_sym_2 D w b) (aux_sym_9735 D w δ b) ^ 2) :=
  alg_hom_of_valuation_derivation_lem D w δ h2 hap b aux_sym_8036 y hy heq

theorem finset_eq_lem_142 {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem eq_of_valuation_derivation_lem_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (aux_sym_3 D δ c' k) = w (aux_sym_3 D δ c (p k))) :
    aux_sym_4 w c' = aux_sym_4 w c ∧ aux_sym_2 D w c' = aux_sym_2 D w c ∧ aux_sym_9735 D w δ c' = aux_sym_9735 D w δ c := by
  have hN : aux_sym_4 w c' = aux_sym_4 w c := by
    unfold aux_sym_4
    exact finset_eq_lem_142 _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold aux_sym_2
    rw [hN]
    congr 1
    exact finset_eq_lem_142 _ _ (fun q => ⟨(p q.1, p q.2), by simp only [aux_sym_68, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [aux_sym_68, hc, hi, hj]⟩)
  · unfold aux_sym_9735
    exact finset_eq_lem_142 _ _ (fun k => ⟨p k, by simp only [aux_sym_6281, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [aux_sym_6281, hm, hN]⟩)

theorem eq_of_valuation_derivation_lem_189 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, aux_sym_4 w (aux_sym_634 k c) = aux_sym_4 w c ∧ aux_sym_2 D w (aux_sym_634 k c) = aux_sym_2 D w c ∧
      aux_sym_9735 D w δ (aux_sym_634 k c) = aux_sym_9735 D w δ c) ∧
    (aux_sym_4 w ![c 0, c 2, c 1, c 3] = aux_sym_4 w c ∧ aux_sym_2 D w ![c 0, c 2, c 1, c 3] = aux_sym_2 D w c ∧
      aux_sym_9735 D w δ ![c 0, c 2, c 1, c 3] = aux_sym_9735 D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine eq_of_valuation_derivation_lem_102 D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [aux_sym_3, aux_sym_3]; congr 1
           simp [aux_sym_14, aux_sym_634, aux_sym_648, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [aux_sym_3, aux_sym_3, ← mul_neg]; congr 1
           simp [aux_sym_14, aux_sym_634, aux_sym_648, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine eq_of_valuation_derivation_lem_102 D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [aux_sym_3, aux_sym_3]; congr 1
           simp [aux_sym_14, aux_sym_634, aux_sym_648, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [aux_sym_3, aux_sym_3, ← mul_neg]; congr 1
           simp [minor, aux_sym_634, aux_sym_648, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine eq_of_valuation_derivation_lem_102 D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [aux_sym_3, aux_sym_3]; congr 1
           simp [aux_sym_14, aux_sym_634, aux_sym_648, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [aux_sym_3, aux_sym_3, ← mul_neg]; congr 1
           simp [aux_sym_14, aux_sym_634, aux_sym_648, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · refine eq_of_valuation_derivation_lem_102 D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k <;> first
      | (congr 1; done)
      | (congr 1; rw [aux_sym_3, aux_sym_3]; congr 1
         simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)
      | (rw [← Valuation.map_neg]; congr 1; rw [aux_sym_3, aux_sym_3, ← mul_neg]; congr 1
         simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)

theorem lt_of_valuation_lem_117 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem lt_of_valuation_lem_15 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := eq_of_valuation_lem_3 w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have aux_sym_6438 : w (ζ ^ 4 + 1) < 1 := lt_of_valuation_lem_117 w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := lt_of_valuation_lem_117 w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt aux_sym_6438 (e2 2))
  exact lt_of_valuation_lem_117 w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem le_of_valuation_lem_190 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have h_step_11716 : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have aux_sym_6438 := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 aux_sym_6438
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans h_step_11716)
    (aux_sym_6438.trans h_step_11716)) le_rfl) a2) a1

theorem le_of_valuation_lem_441 (hR : AuxNs297) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := eq_of_valuation_lem_3 w hζ
  have aux_sym_5848 : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have h_step_2433 := (hR K F w δ h2 hap).2 ζ (lt_of_valuation_lem_15 w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at h_step_2433
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr aux_sym_5848)]; exact le_of_valuation_lem_190 w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have aux_sym_9197 : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have aux_sym_2752 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have aux_sym_2909 : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := h_step_2433.trans (max_le aux_sym_9197 (max_le aux_sym_2752 aux_sym_2909))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem le_of_valuation_lem_151 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := eq_of_valuation_lem_3 w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have h_step_18870 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h_step_18870 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem le_of_valuation_lem_127 {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem le_of_valuation_derivation_lem_195 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (aux_sym_8036 : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (aux_sym_3 D δ (aux_sym_425 ζ 2 c) k) ≤
      max (w (aux_sym_3 D δ c k')) (aux_sym_4 w c * (aux_sym_2 D w c * aux_sym_4 w c ^ 2)) := by
  have h1 := eq_of_valuation_lem_3 w hζ
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    intro i j
    have hN2 : aux_sym_4 w c ^ 2 ≠ 0 := pow_ne_zero 2 (lt_of_valuation_lem_131 w c aux_sym_8036).ne'
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact aux_sym_7039 i j
  have h_step_45960 : ∀ i j, w (-(ζ * aux_sym_68 D c i j)) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact aux_sym_7039 i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ aux_sym_4 w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ aux_sym_4 w c := by rw [w.map_zero]; exact zero_le
  have h_step_44196 : w (0 : F) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : aux_sym_3 D δ (aux_sym_425 ζ 2 c) 0 = (-ζ ^ 2) * aux_sym_3 D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * aux_sym_68 D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * aux_sym_68 D c 3 2) := by
      simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, aux_sym_68, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (le_of_valuation_lem_127 w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : aux_sym_3 D δ (aux_sym_425 ζ 2 c) 1 = (-ζ) * aux_sym_3 D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * aux_sym_68 D c 0 2 + 0 * 0 := by
      simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, aux_sym_68, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (le_of_valuation_lem_127 w hu1 (hG 1) (aux_sym_7039 0 2) h0 h_step_44196)
  · refine ⟨2, ?_⟩
    have e : aux_sym_3 D δ (aux_sym_425 ζ 2 c) 2 = (-ζ ^ 2) * aux_sym_3 D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * aux_sym_68 D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * aux_sym_68 D c 0 3) := by
      simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, aux_sym_68, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (le_of_valuation_lem_127 w hu2 (hG 3) (h_step_45960 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : aux_sym_3 D δ (aux_sym_425 ζ 2 c) 3 = (-ζ) * aux_sym_3 D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-aux_sym_68 D c 0 2) + 0 * 0 := by
      simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, aux_sym_68, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (le_of_valuation_lem_127 w hu1 (hG 3) (hn 0 2) h0 h_step_44196)

theorem alg_hom_le_of_valuation_derivation_lem_5 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (aux_sym_8036 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    aux_sym_4 w (aux_sym_425 (algebraMap K F y) 2 c) = aux_sym_4 w c ∧
      max (aux_sym_2 D w (aux_sym_425 (algebraMap K F y) 2 c)) (aux_sym_9735 D w δ (aux_sym_425 (algebraMap K F y) 2 c)) ≤
        max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : aux_sym_425 (algebraMap K F y) 2 c = aux_sym_78 c (algebraMap K F y) (2, false) := by
    simp [aux_sym_78, aux_sym_389]
  have hN : aux_sym_4 w (aux_sym_425 (algebraMap K F y) 2 c) = aux_sym_4 w c := by
    rw [hch]; exact eq_of_valuation_lem_357 w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, eq_of_valuation_derivation_lem_132 D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := le_of_valuation_lem_441 hR K w δ h2 hap hζ
  have hpos := lt_of_valuation_lem_131 w c (aux_sym_8036 0)
  have hp3 : 0 < aux_sym_4 w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    le_of_valuation_derivation_lem_195 D w δ c (aux_sym_8036 0) hζ hD (le_of_valuation_lem_151 w δ h2 hap hζ h4) k
  unfold aux_sym_6281
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : aux_sym_6281 D w δ c k' ≤ aux_sym_9735 D w δ c := Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ k')
    unfold aux_sym_6281 at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have aux_sym_7858 : aux_sym_4 w c * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [aux_sym_7858]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem iff_of_valuation_lem_43 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro h_step_14239
    by_contra h_step_18367
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, h_step_14239]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy h_step_18367) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, h_step_14239] at h
    exact lt_irrefl _ h
  · intro h_step_18367
    by_contra h_step_14239
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, h_step_18367]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx h_step_14239) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, h_step_18367] at h
    exact lt_irrefl _ h

theorem lt_of_valuation_lem_171 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (auxDef_8124 q 0)) < aux_sym_4 w a) (h1 : w (a (auxDef_8124 q 1)) < aux_sym_4 w a) :
    aux_sym w (aux_sym_78 a ζ q) < 1 := by
  unfold aux_sym
  rw [div_lt_one₀ (lt_of_valuation_lem_131 w _ (aux_ne_zero_lem_130 a hζ ha q 0)), max_lt_iff,
    eq_of_valuation_lem_338 w a hζ, eq_of_valuation_lem_338 w a hζ, eq_of_valuation_lem_357 w a hζ]
  exact ⟨h0, h1⟩

theorem eq_of_derivation_lem_463 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : aux_sym_9970 D a) (s : Bool) :
    aux_sym_246 (aux_sym_78 a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_246]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_246]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem ne_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : aux_sym_9970 D a)
    (s : Bool) (hq : aux_sym_644 D w δ (aux_sym_78 a ζ (2, s))) (k : Fin 4) :
    ¬ (w (aux_sym_634 k a 0) ≠ aux_sym_4 w a ∧ w (aux_sym_634 k a 2) ≠ aux_sym_4 w a) := by
  have hle : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨aux_sym_5270, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : aux_sym_4 w a = w (a aux_sym_5270) := hk
  have key : ¬ (w (a 0) ≠ aux_sym_4 w a ∧ w (a 2) ≠ aux_sym_4 w a) ∧
      ¬ (w (a 1) ≠ aux_sym_4 w a ∧ w (a 3) ≠ aux_sym_4 w a) := by
    unfold aux_sym_644 at hq
    split_ifs at hq with hem
    · have aux_sym_8036 : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ aux_sym w (aux_sym_78 a ζ c) < 1 :=
        fun c hc h => hc (eq_of_valuation_derivation_lem_29 w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact aux_sym_8036 (1, false) (by cases s <;> decide)
          (lt_of_valuation_lem_171 w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact aux_sym_8036 (1, true) (by cases s <;> decide)
          (lt_of_valuation_lem_171 w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := lt_of_valuation_lem_131 w _ (aux_ne_zero_lem_130 a hζ hs.ne (2, s) 0)
      unfold aux_sym_5 at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), eq_of_derivation_lem_463 a hζ hs s,
        eq_of_valuation_lem_357 w a hζ] at hnb
      have h_step_53955 : w (a 1 ^ 8 + a 2 ^ 8) < aux_sym_4 w a ^ 8 := by rw [← hs.eq]; exact hnb
      have h_step_54770 := iff_of_valuation_lem_43 w _ _ _ (hle 0) (hle 3) hnb
      have h_step_46467 := iff_of_valuation_lem_43 w _ _ _ (hle 1) (hle 2) h_step_53955
      have aux_sym_3246 : ¬ (w (a 0) ≠ aux_sym_4 w a ∧ w (a 1) ≠ aux_sym_4 w a ∧ w (a 2) ≠ aux_sym_4 w a ∧
          w (a 3) ≠ aux_sym_4 w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases aux_sym_5270
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact aux_sym_3246 ⟨h0, fun h => h2 (h_step_46467.mp h), h2, fun h => h0 (h_step_54770.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact aux_sym_3246 ⟨fun h => h3 (h_step_54770.mp h), h1, fun h => h1 (h_step_46467.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [aux_sym_634] using hA, by simpa [aux_sym_634] using hB⟩
  · exact key.2 ⟨by simpa [aux_sym_634] using hA, by simpa [aux_sym_634] using hB⟩
  · exact key.1 ⟨by simpa [aux_sym_634, aux_sym_648] using hB, by simpa [aux_sym_634, aux_sym_648] using hA⟩
  · exact key.2 ⟨by simpa [aux_sym_634] using hB, by simpa [aux_sym_634] using hA⟩

theorem eq_of_valuation_lem_17 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem aux_eq_lem_9999 {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem finset_eq_lem_27 (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem aux_eq_lem_13338 {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : aux_sym_6360 E ≤ aux_sym_6360 c) :
    aux_sym_6360 (max x c) = aux_sym_6360 (max y c) := by
  have key : ∀ t : Γ, t ≤ E → aux_sym_6360 (max t c) = aux_sym_6360 c := fun t ht => by
    by_cases aux_sym_9449 : t = 0
    · rw [aux_sym_9449, max_eq_right zero_le]
    · rw [aux_eq_lem_5446 aux_sym_9449 hc]
      exact max_eq_right (le_trans (aux_sym_6850 aux_sym_9449 ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem aux_eq_lem_6039 {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    aux_sym_634 k a 0 ^ 8 + aux_sym_634 k a 3 ^ 8 = aux_sym_634 k a 1 ^ 8 + aux_sym_634 k a 2 ^ 8 := by
  fin_cases k <;> simp [aux_sym_634, aux_sym_648] <;>
    first | linear_combination heq | linear_combination -heq

theorem aux_ne_zero_lem_493 {F : Type} [Field F] (a : Fin 4 → F) (aux_sym_8036 : ∀ j, a j ≠ 0)
    (k j : Fin 4) : aux_sym_634 k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [aux_sym_634, aux_sym_648, aux_sym_8036]

theorem aux_eq_lem_8374 {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    aux_sym_425 ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [aux_sym_425]

theorem aux_eq_lem_13639 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    aux_sym_634 k (aux_sym_425 ζ 1 a) = aux_sym_425 ζ 1 (aux_sym_634 (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [aux_sym_634, aux_sym_425, aux_sym_648]

theorem aux_eq_lem_9796 {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    aux_sym_634 0 (aux_sym_425 ζ 2 a) = aux_sym_425 ζ 2 (aux_sym_634 0 a) ∧
    aux_sym_634 1 (aux_sym_425 ζ 2 a) = ζ • aux_sym_425 ζ⁻¹ 2 (aux_sym_634 3 a) ∧
    aux_sym_634 2 (aux_sym_425 ζ 2 a) = aux_sym_425 ζ 2 (aux_sym_634 2 a) ∧
    aux_sym_634 3 (aux_sym_425 ζ 2 a) = ζ • aux_sym_425 ζ⁻¹ 2 (aux_sym_634 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [aux_sym_634, aux_sym_425, aux_sym_648, hζ]

theorem aux_eq_lem_8610 {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem of_valuation_derivation_lem_6 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (aux_sym_8036 : ∀ j, c j ≠ 0) :
    max (aux_sym_8363 D w δ (aux_sym_425 ζ 1 c)) (w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2) =
      max (aux_sym_8363 D w δ c) (w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2) := by
  rw [aux_eq_lem_8374]
  have hnA := (eq_of_valuation_derivation_lem_189 D w δ c).2.1
  unfold aux_sym_8363
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, aux_eq_lem_8610]
  by_cases h0 : w (c 0) = aux_sym_4 w c
  · rw [if_pos h0, if_pos h0, eq_of_derivation_lem_649]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w (c 1) = aux_sym_4 w c
    · rw [if_pos h1]
      by_cases h_step_53852 : w (c 2) = aux_sym_4 w c
      · rw [if_pos h_step_53852]
        have hb := le_of_valuation_derivation_lem_72 hR D w δ h2 hap c heq aux_sym_8036
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 h_step_53852
        refine eq_of_valuation_lem_17 w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [if_neg h_step_53852]
    · rw [if_neg h1, if_pos (eq_of_valuation_lem_176 w c heq h0 h1)]

theorem alg_hom_of_valuation_derivation_lem_6 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (aux_sym_8036 : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ aux_sym_4 w c ∧ w (c 2) ≠ aux_sym_4 w c)) :
    max (aux_sym_8363 D w δ (aux_sym_425 (algebraMap K F y) 2 c)) (w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2) =
      max (aux_sym_8363 D w δ c) (w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := alg_hom_le_of_valuation_derivation_lem_5 hR D w δ h2 hap c aux_sym_8036 y hy
  have aux_sym_989 : aux_sym_425 (algebraMap K F y) 2 c 0 = c 0 := by simp [aux_sym_425]
  have hb2 : aux_sym_425 (algebraMap K F y) 2 c 2 = c 2 := by simp [aux_sym_425]
  unfold aux_sym_8363
  rw [hnA, aux_sym_989, hb2]
  by_cases h0 : w (c 0) = aux_sym_4 w c
  · rw [if_pos h0, if_pos h0]
    obtain ⟨u, hu, hb⟩ := alg_hom_le_of_valuation_derivation_lem_8 hR D w δ h2 hap c heq aux_sym_8036 y hy h0
    exact eq_of_valuation_lem_17 w _ _ _ _ u hu hb
  · have h_step_53852 : w (c 2) = aux_sym_4 w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [if_neg h0, if_neg h0, if_pos h_step_53852, if_pos h_step_53852]
    obtain ⟨u, hu, hb⟩ := alg_hom_le_of_valuation_derivation_lem_13 hR D w δ h2 hap c heq aux_sym_8036 y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h_step_53852
    exact eq_of_valuation_lem_17 w _ _ _ _ u hu hb

theorem alg_hom_of_valuation_derivation_lem_8 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (aux_sym_8036 : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ aux_sym_4 w c ∧ w (c 2) ≠ aux_sym_4 w c)) :
    max (aux_sym_8363 D w δ (algebraMap K F y' • aux_sym_425 (algebraMap K F y) 2 c))
        (w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2) =
      max (aux_sym_8363 D w δ c) (w 2 * max (aux_sym_2 D w c) (aux_sym_9735 D w δ c) ^ 2) := by
  have h_step_8747 : ∀ j, aux_sym_425 (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [aux_sym_425, aux_sym_8036, hy0]
  have h_step_8698 : aux_sym_425 (algebraMap K F y) 2 c 0 ^ 8 + aux_sym_425 (algebraMap K F y) 2 c 3 ^ 8 =
      aux_sym_425 (algebraMap K F y) 2 c 1 ^ 8 + aux_sym_425 (algebraMap K F y) 2 c 2 ^ 8 := by
    have h_step_35764 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : aux_sym_425 (algebraMap K F y) 2 c 0 = c 0 := by simp [aux_sym_425]
    have e1 : aux_sym_425 (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [aux_sym_425]
    have e2 : aux_sym_425 (algebraMap K F y) 2 c 2 = c 2 := by simp [aux_sym_425]
    have aux_sym_7858 : aux_sym_425 (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [aux_sym_425]
    rw [e0, e1, e2, aux_sym_7858]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * h_step_35764
  have hF := alg_hom_of_valuation_derivation_lem_3 D w δ h2 hap _ h_step_8747 y' hy' h_step_8698
  have hle := (alg_hom_le_of_valuation_derivation_lem_5 hR D w δ h2 hap c aux_sym_8036 y hy).2
  have hF' := aux_eq_lem_9999 hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact alg_hom_of_valuation_derivation_lem_6 hR D w δ h2 hap c heq aux_sym_8036 y hy hx

theorem eq_of_derivation_lem_372 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D a e k = e (k.succAbove 0) * aux_sym_68 D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 1) := by
  unfold aux_sym_14 aux_sym_68
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem eq_of_derivation_lem_138 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    aux_sym_14 D a b k - aux_sym_14 D a b' k = aux_sym_14 D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [eq_of_derivation_lem_372, eq_of_derivation_lem_372, eq_of_derivation_lem_372]
  unfold aux_sym_68
  ring

theorem finset_le_of_valuation_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (aux_sym_14 D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
  rw [eq_of_derivation_lem_372]
  have hp : ∀ i j, w (aux_sym_68 D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * aux_sym_68 D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem eq_of_valuation_lem_175 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem aux_eq_lem_8781 (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]

theorem eq_of_valuation_derivation_lem_121 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : aux_sym_4 w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (aux_sym_6281 D w δ' a k) (aux_sym_2 D w a) = max (aux_sym_6281 D w δ a k) (aux_sym_2 D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ aux_sym_4 w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * aux_sym_4 w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = aux_sym_4 w a := one_mul _
  have hb : w (aux_sym_3 D δ' a k - aux_sym_3 D δ a k) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
    have e1 : aux_sym_3 D δ' a k - aux_sym_3 D δ a k =
        4 * aux_sym_14 D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold aux_sym_3
      rw [← eq_of_derivation_lem_138 D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : aux_sym_2 D w a * aux_sym_4 w a ^ 3 =
        aux_sym_4 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
      unfold aux_sym_2
      rw [show aux_sym_4 w a ^ 3 = aux_sym_4 w a ^ 2 * aux_sym_4 w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (aux_sym_14 D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (aux_sym_4 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) :=
        mul_le_mul' h4 (finset_le_of_valuation_derivation_lem_10 D w a _ _ he k)
      _ = _ := one_mul _
  have hc := eq_of_valuation_lem_175 w _ _ _ hb
  have hN : aux_sym_4 w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold aux_sym_6281
  calc max (w (aux_sym_3 D δ' a k) / aux_sym_4 w a ^ 3) (aux_sym_2 D w a) =
        max (w (aux_sym_3 D δ' a k) / aux_sym_4 w a ^ 3) (aux_sym_2 D w a * aux_sym_4 w a ^ 3 / aux_sym_4 w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (aux_sym_3 D δ' a k)) (aux_sym_2 D w a * aux_sym_4 w a ^ 3) / aux_sym_4 w a ^ 3 :=
        (aux_eq_lem_8781 _ _ _).symm
    _ = max (w (aux_sym_3 D δ a k)) (aux_sym_2 D w a * aux_sym_4 w a ^ 3) / aux_sym_4 w a ^ 3 := by rw [hc]
    _ = max (w (aux_sym_3 D δ a k) / aux_sym_4 w a ^ 3) (aux_sym_2 D w a * aux_sym_4 w a ^ 3 / aux_sym_4 w a ^ 3) :=
        aux_eq_lem_8781 _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem of_derivation_lem_296 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hs : aux_sym_9970 D a) (d : S.Dir) :
    aux_sym_6360 (max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a)) =
      aux_sym_6360 (max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a)) := by
  have hw : ∀ g, AuxNs2139 (S.w d g) (S.aux_sym_6643 g) := fun g => of_derivation_lem_49 S d g
  have s1 := (aux_lem_17623 D hw a).max (aux_lem_8196 D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.aux_sym_6643 2 < 1 := S.small
  have h4 : S.aux_sym_6643 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.aux_sym_6643.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro h
    have h0 : S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a :=
      Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (aux_sym_6281 D S.aux_sym_6643 (S.δ d) a k) (aux_sym_2 D S.aux_sym_6643 a) =
      max (aux_sym_6281 D S.aux_sym_6643 S.δ0 a k) (aux_sym_2 D S.aux_sym_6643 a) := fun k =>
    eq_of_valuation_derivation_lem_121 D S.aux_sym_6643 S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold aux_sym_9735
  rw [max_comm, max_comm (aux_sym_2 D S.aux_sym_6643 a)]
  exact finset_eq_lem_27 _ _ id Function.bijective_id _ key

theorem alg_hom_of_derivation_lem_12 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s)))
    (nd : ¬ aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s))) :
    aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, false))) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) a) (S.aux_sym_6643 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_38452 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_201 S d]; exact S.small
  have h_step_52485 := S.ap d
  have heq := hs.eq
  have aux_sym_8036 := hs.ne
  have h_step_18726 : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (aux_sym_2 D (S.w d) (aux_sym_634 k a)) (aux_sym_9735 D (S.w d) (S.δ d) (aux_sym_634 k a)) ^ 2
      = S.w d 2 * max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (eq_of_valuation_derivation_lem_189 D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : aux_sym_78 a (algebraMap K F z) (i, false) = aux_sym_425 (algebraMap K F z) i a := by
    simp [aux_sym_78, aux_sym_389]
  have key : max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a) ^ 2) =
      max (finsetDef_69 D (S.w d) (S.δ d) a)
      (S.w d 2 * max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a) ^ 2) := by
    unfold finsetDef_69
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine finset_eq_lem_27 _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k (aux_sym_425 (algebraMap K F z) 1 a))) _ =
        max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 (![0, 2, 1, 3] k) a)) _
      rw [aux_eq_lem_13639, ← hG (![0, 2, 1, 3] k)]
      exact of_valuation_derivation_lem_6 hR D _ _ h_step_38452 h_step_52485 _ _ (aux_eq_lem_6039 a heq _)
        (aux_ne_zero_lem_493 a aux_sym_8036 _)
    · have hx : ∀ k, ¬ (S.w d (aux_sym_634 k a 0) ≠ aux_sym_4 (S.w d) (aux_sym_634 k a) ∧
          S.w d (aux_sym_634 k a 2) ≠ aux_sym_4 (S.w d) (aux_sym_634 k a)) := fun k => by
        rw [((eq_of_valuation_derivation_lem_189 D (S.w d) (S.δ d) a).1 k).1]
        exact ne_of_valuation_derivation_lem (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_eq_lem_9796 _ h_step_18726 a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have h_step_1527 : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have aux_sym_6527 := fun k => aux_eq_lem_6039 a heq k
      have aux_sym_2375 := fun k => aux_ne_zero_lem_493 a aux_sym_8036 k
      refine finset_eq_lem_27 _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 0 (aux_sym_425 (algebraMap K F z) 2 a))) _ =
          max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 0 a)) _
        rw [aux_sym_5270, ← hG 0]
        exact alg_hom_of_valuation_derivation_lem_6 hR D _ _ h_step_38452 h_step_52485 _ (aux_sym_6527 0) (aux_sym_2375 0) z hz (hx 0)
      · show max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 1 (aux_sym_425 (algebraMap K F z) 2 a))) _ =
          max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 3 a)) _
        rw [aux_sym_5336, hzi, ← hG 3]
        exact alg_hom_of_valuation_derivation_lem_8 hR D _ _ h_step_38452 h_step_52485 _ (aux_sym_6527 3) (aux_sym_2375 3) z⁻¹ z h_step_1527 hz (hx 3)
      · show max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 2 (aux_sym_425 (algebraMap K F z) 2 a))) _ =
          max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 2 a)) _
        rw [aux_sym_5555, ← hG 2]
        exact alg_hom_of_valuation_derivation_lem_6 hR D _ _ h_step_38452 h_step_52485 _ (aux_sym_6527 2) (aux_sym_2375 2) z hz (hx 2)
      · show max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 3 (aux_sym_425 (algebraMap K F z) 2 a))) _ =
          max (aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 1 a)) _
        rw [aux_sym_3657, hzi, ← hG 1]
        exact alg_hom_of_valuation_derivation_lem_8 hR D _ _ h_step_38452 h_step_52485 _ (aux_sym_6527 1) (aux_sym_2375 1) z⁻¹ z h_step_1527 hz (hx 1)
  have h_step_41701 : S.aux_sym_6643 2 ≠ 0 := (S.aux_sym_6643.ne_zero_iff).mpr two_ne_zero
  have hc : S.aux_sym_6643 2 * X ≠ 0 := mul_ne_zero h_step_41701 hB.1
  refine aux_eq_lem_13338 key hc ?_
  have aux_sym_7333 : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (ne_zero_of_valuation_derivation_lem_18 S.aux_sym_6643 a hs)) (le_max_left _ _))
  have h_step_33150 : max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (ne_zero_of_valuation_derivation_lem_18 (S.w d) a hs)) (le_max_left _ _))
  have x0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    unfold aux_sym_5675
    rw [dif_neg h0, dif_neg (fun h => m0 h.choose h.choose_spec)]
  have h_step_37128 : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have h_step_26825 : ∀ t : Γ, t ≠ 0 → aux_sym_6360 (t ^ 2) = 2 * aux_sym_6360 t := fun t ht => by
    rw [pow_two, aux_lem_10854 ht ht]; ring
  rw [eq_of_derivation_lem_201 S d, aux_lem_10854 h_step_41701 (pow_ne_zero 2 h_step_33150), aux_lem_10854 h_step_41701 hB.1, h_step_26825 _ h_step_33150,
    of_derivation_lem_296 S a hs d, ← h_step_26825 _ aux_sym_7333]
  linarith [aux_sym_6850 (pow_ne_zero 2 aux_sym_7333) h_step_37128]

theorem alg_hom_of_derivation_lem_6 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (hd : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) :
    aux_sym_6360 (max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_38452 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_201 S d]; exact S.small
  have h_step_41877 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_38452 (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have aux_sym_1682 := ((h_step_41877 (i, s)).2 hq).2.1
  have aux_sym_989 := aux_ne_zero_lem_130 a hζ hs.ne (i, s) 0
  have hem := le_of_valuation_lem_55 S.aux_sym_6643 _ aux_sym_989
  by_cases M0 : ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
  · have aux_sym_1952 : (i, s) = M0.choose := eq_of_derivation_lem_752 S a hζ hs d _ _ M0.choose_spec hq
    have hc : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < 1 := aux_sym_1952 ▸ M0.choose_spec
    have x0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
        max (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a)
          (aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold aux_sym_5675; rw [dif_neg h0, dif_pos M0, ← aux_sym_1952]
    have nR : ¬ aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold aux_sym_644 at nR
    rw [if_pos hc, eq_of_valuation_derivation_lem_132 D S.aux_sym_6643 a hζ hD] at nR
    have aux_sym_8976 : (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a) ^ 4 ≤
        aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) <
          aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a) ^ 4
            = ((aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a) ^ 4
            = aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 2 *
              (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := alg_hom_of_derivation_lem_32 hC hT S a z X hz hs d (i, s) hq aux_sym_8976
    have e0 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
        finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) := by
      unfold aux_sym_261; rw [dif_neg h0, dif_pos M0, ← aux_sym_1952]
    rw [aux_sym_1682, eq_of_valuation_derivation_lem_19, if_neg nd, e0]
    exact alg_hom_of_derivation_lem_13 hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
        max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
      unfold aux_sym_5675; rw [dif_neg h0, dif_neg M0]
    have aux_sym_8976 : (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a) ^ 4 ≤
        aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 a) ^ 4 ≤ aux_sym_2 D S.aux_sym_6643 a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := alg_hom_of_derivation_lem_32 hC hT S a z X hz hs d (i, s) hq aux_sym_8976
    have e0 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
      unfold aux_sym_261; rw [dif_neg h0, dif_neg M0]
    have B := alg_hom_of_derivation_lem_13 hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [aux_eq_lem_4310] at B
    rw [aux_sym_1682, eq_of_valuation_derivation_lem_19, if_neg nd, e0, eq_of_valuation_derivation_lem_137 D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [aux_eq_lem_4310]
    · exact alg_hom_of_derivation_lem_12 hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem finset_eq_lem_100 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem eq_of_valuation_lem_115 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w ![c 0, c 2, c 1, c 3] = aux_sym_4 w c := by
  simp only [aux_sym_4, finset_eq_lem_100]
  simp
  rw [max_left_comm (w (c 2))]

theorem eq_of_valuation_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    aux_sym_4 w (aux_sym_634 k c) = aux_sym_4 w c := by
  fin_cases k <;> simp [aux_sym_634, aux_sym_648, aux_sym_4, finset_eq_lem_100] <;> ac_rfl

theorem eq_of_derivation_lem_244 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : aux_decl_519 D δ ![c 0, c 2, c 1, c 3] = aux_decl_519 D δ c := by
  simp only [aux_decl_519, aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem eq_of_valuation_derivation_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = aux_sym_4 w c ↔ w (c 2) ≠ aux_sym_4 w c) :
    aux_sym_8363 D w δ ![c 0, c 2, c 1, c 3] = aux_sym_8363 D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold aux_sym_8363
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have aux_sym_9368 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, eq_of_valuation_lem_115, eq_of_derivation_lem_244, x0, aux_sym_9368]
  by_cases h0 : w (c 0) = aux_sym_4 w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = aux_sym_4 w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = aux_sym_4 w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem eq_of_valuation_derivation_lem_248 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = aux_sym_4 w a ↔ w (a 2) ≠ aux_sym_4 w a)
    (h_step_12017 : w (a 0) = aux_sym_4 w a ↔ w (a 3) ≠ aux_sym_4 w a) :
    finsetDef_69 D w δ ![a 0, a 2, a 1, a 3] = finsetDef_69 D w δ a := by
  have aux_sym_2220 : ∀ k k' : Fin 4, aux_sym_634 k ![a 0, a 2, a 1, a 3] = aux_sym_634 k' a →
      aux_sym_8363 D w δ (aux_sym_634 k ![a 0, a 2, a 1, a 3]) = aux_sym_8363 D w δ (aux_sym_634 k' a) := by
    intro k k' e; rw [e]
  have e0 : aux_sym_634 0 ![a 0, a 2, a 1, a 3] = ![(aux_sym_634 0 a) 0, (aux_sym_634 0 a) 2, (aux_sym_634 0 a) 1,
      (aux_sym_634 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : aux_sym_634 1 ![a 0, a 2, a 1, a 3] = ![(aux_sym_634 2 a) 0, (aux_sym_634 2 a) 2, (aux_sym_634 2 a) 1,
      (aux_sym_634 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : aux_sym_634 2 ![a 0, a 2, a 1, a 3] = ![(aux_sym_634 1 a) 0, (aux_sym_634 1 a) 2, (aux_sym_634 1 a) 1,
      (aux_sym_634 1 a) 3] := by funext i; fin_cases i <;> rfl
  have aux_sym_7858 : aux_sym_634 3 ![a 0, a 2, a 1, a 3] = ![(aux_sym_634 3 a) 0, (aux_sym_634 3 a) 2, (aux_sym_634 3 a) 1,
      (aux_sym_634 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (aux_sym_634 k a 1) = aux_sym_4 w (aux_sym_634 k a) ↔ w (aux_sym_634 k a 2) ≠ aux_sym_4 w (aux_sym_634 k a)) := by
    intro k
    rw [eq_of_valuation_lem_4]
    fin_cases k <;> simp only [aux_sym_634, aux_sym_648] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact h_step_12017
    · constructor
      · intro e e'; exact (h_step_12017.mp e') e
      · intro e; by_contra e'; exact e (h_step_12017.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold finsetDef_69
  rw [finset_eq_lem_100, finset_eq_lem_100, e0, e1, e2, aux_sym_7858, eq_of_valuation_derivation_lem_236 D w δ _ (g 0),
    eq_of_valuation_derivation_lem_236 D w δ _ (g 2), eq_of_valuation_derivation_lem_236 D w δ _ (g 1),
    eq_of_valuation_derivation_lem_236 D w δ _ (g 3)]
  rw [max_left_comm (aux_sym_8363 D w δ (aux_sym_634 2 a))]

theorem ne_of_valuation_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = aux_sym_4 w a) :
    ∃ j, j ≠ k ∧ w (a j) = aux_sym_4 w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < aux_sym_4 w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = aux_sym_4 w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < aux_sym_4 w a ^ 8 → w y < aux_sym_4 w a ^ 8 → w t < aux_sym_4 w a ^ 8 →
      w (x + y - t) < aux_sym_4 w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have h_step_49941 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_step_49941 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem eq_of_valuation_lem_321 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (aux_sym_8910 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < aux_sym_4 w a) :
    w (a k) = aux_sym_4 w a ∧ w (a l) = aux_sym_4 w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = aux_sym_4 w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := ne_of_valuation_lem_2 w a heq t ht'
  have mem : ∀ m, w (a m) = aux_sym_4 w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem lt_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : aux_sym w b < 1) : w (b 0) < aux_sym_4 w b ∧ w (b 1) < aux_sym_4 w b := by
  have h0 : 0 < aux_sym_4 w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [aux_sym, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem eq_of_valuation_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : aux_sym_9970 D a) (s : Bool)
    (hq : aux_sym w (aux_sym_78 a ζ (1, s)) < 1) :
    finsetDef_69 D w δ (aux_sym_78 a ζ (1, false)) = finsetDef_69 D w δ a := by
  have hc : aux_sym_78 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := lt_of_valuation_lem w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [eq_of_valuation_lem_115] at p0 p2
    have h_step_50053 : w (a 0) < aux_sym_4 w a := p0
    have p2' : w (a 2) < aux_sym_4 w a := p2
    obtain ⟨aux_sym_8407, aux_sym_5404⟩ := eq_of_valuation_lem_321 w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact h_step_50053
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact eq_of_valuation_derivation_lem_248 D w δ a ⟨fun _ => p2'.ne, fun _ => aux_sym_8407⟩
      ⟨fun e => absurd e h_step_50053.ne, fun e => absurd aux_sym_5404 e⟩
  · have hc' : aux_sym_78 a ζ (1, true) = aux_sym_648 ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : aux_sym_4 w (aux_sym_648 ![a 0, a 2, a 1, a 3]) = aux_sym_4 w a := by
      rw [show aux_sym_648 ![a 0, a 2, a 1, a 3] = aux_sym_634 2 ![a 0, a 2, a 1, a 3] from rfl,
        eq_of_valuation_lem_4, eq_of_valuation_lem_115]
    obtain ⟨p1, aux_sym_838⟩ := lt_of_valuation_lem w (aux_sym_648 ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 aux_sym_838
    have p1' : w (a 1) < aux_sym_4 w a := p1
    have h_step_9620 : w (a 3) < aux_sym_4 w a := aux_sym_838
    obtain ⟨aux_sym_3389, aux_sym_6691⟩ := eq_of_valuation_lem_321 w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact h_step_9620)
    exact eq_of_valuation_derivation_lem_248 D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd aux_sym_6691 e⟩
      ⟨fun _ => h_step_9620.ne, fun _ => aux_sym_3389⟩

theorem finset_eq_lem_71 (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, aux_sym_6360 (max (u k) c) = aux_sym_6360 (max (v k) c)) :
    aux_sym_6360 (max (Finset.univ.sup u) c) = aux_sym_6360 (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (aux_iff_lem_28.mp e).2
  have f : ∀ x y : Γ, aux_sym_6360 (max (max x y) c) = max (aux_sym_6360 (max x c)) (aux_sym_6360 (max y c)) := fun x y => by
    rw [← aux_eq_lem_5446 (ne x) (ne y), max_max_max_comm, max_self]
  rw [finset_eq_lem_100, finset_eq_lem_100, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem le_of_valuation_lem_113 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem le_of_valuation_lem_156 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact le_of_valuation_lem_113 w c

theorem eq_of_valuation_lem_315 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem lt_of_valuation_lem_133 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := eq_of_valuation_lem_315 w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := le_of_valuation_lem_156 w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have h_step_21241 : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_step_21241

theorem le_of_valuation_lem_226 (hR : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := eq_of_valuation_lem_315 w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (lt_of_valuation_lem_133 w h2 hζ)
  have h_step_21241 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [h_step_21241] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have aux_sym_4352 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le aux_sym_4352 ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have aux_sym_1264 := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp aux_sym_1264
  rw [add_neg_cancel, h0, w.map_neg, max_self] at aux_sym_1264
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact aux_sym_1264) hp
  have h_step_21213 : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have aux_sym_5187 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self h_step_21213, mul_one]
  have h_step_15702 : (2 : F) ≠ 0 := fun e => h_step_21213 (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ h_step_15702
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE aux_sym_5187

theorem aux_eq_lem_1063 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, aux_eq_lem_10656]
    simp
  | succ n ih =>
    rw [pow_succ, aux_lem_10854 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem ne_zero_of_derivation_alg_hom_lem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (hs : aux_sym_9970 D a) (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) :
    max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * aux_sym_6360 (max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a)) ≤ aux_sym_6360 X := by
  have hw : ∀ g, AuxNs2139 (S.w d g) (S.aux_sym_6643 g) := of_derivation_lem_49 S d
  have hnA : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)
    have h' : S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    unfold aux_sym_2
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.aux_sym_8187 0 1 (by decide)) (le_antisymm h zero_le)
  have h_step_21241 : S.aux_sym_6643 8 ≤ 1 := by
    have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, aux_sym_6281 D S.aux_sym_6643 (S.δ d) a k ≤ max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) := by
    intro k
    have hH := le_of_derivation_lem_140 S d a k
    have h1 : S.aux_sym_6643 (aux_sym_3 D (S.δ d) a k) ≤
        max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
      have e : aux_sym_3 D (S.δ d) a k = (aux_sym_3 D (S.δ d) a k - aux_sym_3 D S.δ0 a k) + aux_sym_3 D S.δ0 a k := by ring
      rw [e]
      refine (S.aux_sym_6643.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 a ≤ 1 * aux_sym_2 D S.aux_sym_6643 a := mul_le_mul_left h_step_21241 _
          _ = aux_sym_2 D S.aux_sym_6643 a := one_mul _
          _ ≤ max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) := le_max_left _ _
      · have h3 : S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) = aux_sym_6281 D S.aux_sym_6643 S.δ0 a k * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
          rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [aux_sym_6281, div_eq_mul_inv]
    calc S.aux_sym_6643 (aux_sym_3 D (S.δ d) a k) * (aux_sym_4 S.aux_sym_6643 a ^ 3)⁻¹ ≤
        max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) * aux_sym_4 S.aux_sym_6643 a ^ 3 * (aux_sym_4 S.aux_sym_6643 a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : aux_sym_9735 D S.aux_sym_6643 (S.δ d) a ≤ max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have h_step_46083 : AuxNs2139 (max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a))
      (max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 (S.δ d) a)) :=
    (aux_lem_17623 D hw a).max (aux_lem_8196 D hw (S.δ d) a)
  have hM' : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 (S.δ d) a) ≠ 0 := fun e => hep (aux_iff_lem_28.mp e).1
  have hle : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 (S.δ d) a) ≤ max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt h_step_46083.1.mp hM', ?_⟩
  rw [h_step_46083.2]
  have l1 := aux_sym_6850 hM' hle
  have aux_sym_7333 : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ≠ 0 := fun e => hep (aux_iff_lem_28.mp e).1
  have hx : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    rw [aux_sym_5675, dif_neg h0, dif_neg (fun ⟨q, hq⟩ => m0 q hq)]
  have aux_sym_1247 := aux_sym_6850 (pow_ne_zero 4 aux_sym_7333) (hx ▸ hB.2.2.1)
  rw [aux_eq_lem_1063 aux_sym_7333, aux_eq_lem_1063 hB.1] at aux_sym_1247
  push_cast at aux_sym_1247
  linarith

theorem finset_eq_lem_30 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem aux_eq_lem_10824 {F : Type} (c : Fin 4 → F) : aux_sym_648 c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem eq_of_derivation_lem_471 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : aux_sym_3 D δ (aux_sym_648 c) k = aux_sym_3 D δ c (k + 2) := by
  unfold aux_sym_3
  congr 1
  fin_cases k <;> simp only [aux_sym_14, Matrix.det_fin_three] <;>
    simp [aux_sym_648, Fin.succAbove] <;> ring

theorem aux_eq_lem_14882 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    aux_sym_634 k (aux_sym_648 c) = aux_sym_634 (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem eq_of_valuation_derivation_lem_149 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_2 D w (aux_sym_648 c) = aux_sym_2 D w c ∧ aux_sym_9735 D w δ (aux_sym_648 c) = aux_sym_9735 D w δ c ∧
      finsetDef_69 D w δ (aux_sym_648 c) = finsetDef_69 D w δ c := by
  have hA : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := eq_of_valuation_lem_4 w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold aux_sym_2
    rw [hA, aux_eq_lem_10824]
    exact congrArg (· / aux_sym_4 w c ^ 2) (finset_eq_lem_30
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)))
  · have hm : aux_sym_6281 D w δ (aux_sym_648 c) = fun k => aux_sym_6281 D w δ c (k + 2) := by
      funext k; simp only [aux_sym_6281, hA, eq_of_derivation_lem_471]
    unfold aux_sym_9735
    rw [hm]
    exact finset_eq_lem_30 (Equiv.addRight (2 : Fin 4)) (aux_sym_6281 D w δ c)
  · unfold finsetDef_69
    simp only [aux_eq_lem_14882]
    exact finset_eq_lem_30 (Equiv.addRight (2 : Fin 4)) (fun k => aux_sym_8363 D w δ (aux_sym_634 k c))

theorem eq_of_derivation_lem_554 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (h_step_19052 : D ζ = 0) (a : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 a) 0 + ζ ^ 2 * (aux_sym_3 D δ a 0 + ζ ^ 4 * (a 3 * aux_sym_68 D a 1 2 + a 1 * aux_sym_68 D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * aux_sym_68 D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * aux_sym_68 D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * aux_sym_68 D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * aux_sym_68 D a 2 3 ∧
      aux_sym_3 D δ (aux_sym_425 ζ 2 a) 1 + ζ * (aux_sym_3 D δ a 3 - ζ ^ 4 * (a 1 * aux_sym_68 D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * aux_sym_68 D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * aux_sym_68 D a 0 2 ∧
      aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 + ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 * (a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * aux_sym_68 D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * aux_sym_68 D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * aux_sym_68 D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * aux_sym_68 D a 0 1 ∧
      aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * aux_sym_68 D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * aux_sym_68 D a 0 2 := by
  simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, aux_sym_425]
  simp [Fin.succAbove, h_step_19052]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem le_of_valuation_derivation_lem_140 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0) (h_step_8037 : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (aux_sym_8036 : ∀ i, a i ≠ 0) :
    w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 0 + ζ ^ 2 * (aux_sym_3 D δ a 0 + ζ ^ 4 * (a 3 * aux_sym_68 D a 1 2 + a 1 * aux_sym_68 D a 2 3)))
        ≤ w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) ∧
      w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 1 + ζ * (aux_sym_3 D δ a 3 - ζ ^ 4 * (a 1 * aux_sym_68 D a 0 2)))
        ≤ w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) ∧
      w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 + ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 * (a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1)))
        ≤ w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) ∧
      w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2)))
        ≤ w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) := by
  have hnA : aux_sym_4 w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D a i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := fun i j => by
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have h_step_21241 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_step_21241 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h_step_21241 (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * aux_sym_4 w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * aux_sym_4 w a := fun i => by
    rw [map_mul]; exact mul_le_mul' h_step_8037 (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * aux_sym_4 w a →
      w (c * x * aux_sym_68 D a i j) ≤ w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (aux_sym_7039 i j)).trans (le_of_eq ?_)
    rw [one_mul, show aux_sym_4 w a ^ 3 = aux_sym_4 w a ^ 2 * aux_sym_4 w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have aux_sym_7368 : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have aux_sym_3055 : w (1 : F) ≤ 1 := by rw [map_one]
  have h_step_27313 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, aux_sym_7858⟩ := eq_of_derivation_lem_554 D δ ζ h_step_19052 a
  rw [e0, e1, e2, aux_sym_7858]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ aux_sym_7368 (hη 3))
      (term _ _ _ _ aux_sym_7368 (hη 1))) (term _ _ _ _ aux_sym_7368 (hE 3))) (term _ _ _ _ aux_sym_7368 (hE 1))
  · exact w.map_add_le (term _ _ _ _ aux_sym_3055 (hη 1)) (term _ _ _ _ aux_sym_3055 (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ aux_sym_7368 (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ aux_sym_7368 (hE 3))
  · exact w.map_add_le (term _ _ _ _ h_step_27313 (hη 3)) (term _ _ _ _ h_step_27313 (hE 3))

theorem eq_of_valuation_lem_371 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem eq_of_valuation_lem_139 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem eq_of_derivation_lem_791 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    aux_sym_3 D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 := by
  simp only [aux_sym_3, aux_sym_14]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, aux_sym_425]
  ring

theorem eq_of_derivation_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : aux_sym_3 D δ ![a 2, a 3, a 0, a 1] 0 = aux_sym_3 D δ a 2 := by
  simp only [aux_sym_3, aux_sym_14]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem of_valuation_derivation_lem_42 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0) (h_step_8037 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : aux_sym_9970 D a) (hq : aux_sym w (aux_sym_425 ζ 2 a) < 1) :
    aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 2 (aux_sym_425 ζ 2 a))) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) =
      aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 2 a)) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) := by
  have hz := eq_of_valuation_lem_371 w ζ hζ
  have h_step_10556 : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : aux_sym_425 ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : aux_sym_4 w (aux_sym_425 ζ 2 a) = aux_sym_4 w a := by
    rw [hb]; simp only [aux_sym_4, finset_eq_lem_100]; simp [hz]; ac_rfl
  obtain ⟨aux_sym_7933, aux_sym_2187⟩ := lt_of_valuation_lem w (aux_sym_425 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at aux_sym_7933 aux_sym_2187
  have h_step_44865 : w (a 0) < aux_sym_4 w a := aux_sym_7933
  have h_step_8740 : w (a 3) < aux_sym_4 w a := by
    have e : w ((aux_sym_425 ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at aux_sym_2187
  obtain ⟨e1, e2⟩ := eq_of_valuation_lem_321 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_step_44865
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h_step_8740)
  have aux_sym_6804 : aux_sym_4 w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : aux_sym_634 2 (aux_sym_425 ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : aux_sym_634 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : aux_sym_4 w (aux_sym_634 2 (aux_sym_425 ζ 2 a)) = aux_sym_4 w a := by rw [eq_of_valuation_lem_4, hnb]
  have h_step_13192 : aux_sym_4 w (aux_sym_634 2 a) = aux_sym_4 w a := eq_of_valuation_lem_4 w a 2
  have hu1 : aux_sym_8363 D w δ (aux_sym_634 2 (aux_sym_425 ζ 2 a)) = aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_634 2 (aux_sym_425 ζ 2 a))) := by
    unfold aux_sym_8363; rw [hnc, if_pos]; rw [hc]; exact e2
  have h_step_46587 : aux_sym_8363 D w δ (aux_sym_634 2 a) = aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_634 2 a)) := by
    unfold aux_sym_8363; rw [h_step_13192, if_pos]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D a i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := fun i j => by
    unfold aux_sym_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (aux_sym_3 D δ a k) ≤ aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3 := fun k => by
    have h1 : aux_sym_6281 D w δ a k ≤ aux_sym_9735 D w δ a := Finset.le_sup (f := aux_sym_6281 D w δ a) (Finset.mem_univ k)
    calc w (aux_sym_3 D δ a k) = aux_sym_6281 D w δ a k * aux_sym_4 w a ^ 3 := by
          rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * aux_sym_4 w a ^ 3 := ⟨_, rfl⟩
  have h_step_40784 : w (aux_sym_3 D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have h_step_15045 : ∀ i j l, w (a i * aux_sym_68 D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (aux_sym_68 D a j l) ≤ aux_sym_4 w a * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) := mul_le_mul' (ha i) (aux_sym_7039 j l)
      _ = aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
          rw [show aux_sym_4 w a ^ 3 = aux_sym_4 w a * aux_sym_4 w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, aux_sym_5308, -⟩ := le_of_valuation_derivation_lem_140 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = aux_sym_3 D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at aux_sym_5308
  rw [← hm] at h_step_40784
  have h_step_23409 : w e ≤ w 2 * G := aux_sym_5308.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have h_step_29788 : w e ≤ G := h_step_23409.trans (mul_le_of_le_one_left' h2.le)
  have h_step_11323 : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (h_step_15045 1 0 3) (h_step_15045 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w h_step_40784 (by rw [map_mul, h_step_10556, one_mul]; exact h_step_11323)
  have h_step_23320 : a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1 = a 0 * aux_sym_68 D a 1 3 := by simp only [aux_sym_68]; ring
  have hp1 : aux_sym_68 D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * aux_sym_68 D a 1 3 := by
    simp [aux_sym_68, h_step_19052]; ring
  have hp2 : aux_sym_68 D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * aux_sym_68 D a 0 3 := by
    simp [aux_sym_68, h_step_19052]; ring
  have hp3 : aux_sym_68 D ![a 2, a 3, a 0, a 1] 1 3 = -aux_sym_68 D a 1 3 := by simp [aux_sym_68]
  have h_step_24319 : aux_sym_68 D ![a 2, a 3, a 0, a 1] 2 3 = aux_sym_68 D a 0 1 := by simp [aux_sym_68]
  have hb2 : aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : aux_decl_519 D δ (aux_sym_634 2 (aux_sym_425 ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * aux_sym_68 D a 1 3) * (ζ * aux_sym_68 D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold aux_decl_519; rw [eq_of_derivation_lem_791, hb2, hp1, hp2]; rfl
  have hA2 : aux_decl_519 D δ (aux_sym_634 2 a) =
      (m ^ 2 + a 3 * a 0 * (-aux_sym_68 D a 1 3) * aux_sym_68 D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold aux_decl_519; rw [eq_of_derivation_lem_58, ← hm, hp3, h_step_24319]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * aux_sym_68 D a 1 3) +
      ζ ^ 4 * ((a 0 * aux_sym_68 D a 1 3) * (a 3 * aux_sym_68 D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (aux_decl_519 D δ (aux_sym_634 2 (aux_sym_425 ζ 2 a)) - ζ ^ 4 * aux_decl_519 D δ (aux_sym_634 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1) +
      ζ ^ 4 * (a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1)) * h_step_23320
  have h_step_13020 : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' h_step_40784 (h_step_15045 0 1 3)
      · rw [map_mul, h_step_10556, one_mul, map_mul]; exact mul_le_mul' (h_step_15045 0 1 3) (h_step_15045 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX h_step_29788
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' h_step_23409 h_step_29788
  have h_step_2030 : aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_634 2 (aux_sym_425 ζ 2 a)) - ζ ^ 4 * aux_decl_519 D δ (aux_sym_634 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < aux_sym_4 w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 aux_sym_6804)
    rw [← mul_le_mul_iff_left₀ pos]
    calc aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_634 2 (aux_sym_425 ζ 2 a)) - ζ ^ 4 * aux_decl_519 D δ (aux_sym_634 2 a)) * aux_sym_4 w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show aux_sym_4 w a ^ 7 = aux_sym_4 w a ^ 6 * aux_sym_4 w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := h_step_13020
      _ = w 2 * M ^ 2 * aux_sym_4 w a ^ 6 := by
          rw [hG, pow_two, show aux_sym_4 w a ^ 6 = aux_sym_4 w a ^ 3 * aux_sym_4 w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, h_step_46587, ← hM, eq_of_valuation_lem_139 w _ _ _ _ _ h_step_10556 h_step_2030]

theorem eq_of_valuation_lem_331 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem eq_of_valuation_lem_246 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem eq_of_derivation_lem_579 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_634 3 b) 0 = -aux_sym_3 D δ b 3 ∧ aux_sym_3 D δ (aux_sym_634 1 b) 0 = -aux_sym_3 D δ b 1 := by
  constructor <;> simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_634, Fin.succAbove] <;> ring

theorem of_derivation_lem_87 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (aux_decl_519 D δ (aux_sym_634 3 (aux_sym_425 ζ 2 a)) - ζ ^ 3 * aux_decl_519 D δ (aux_sym_634 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))) ^ 2 -
        2 * (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))) *
          (ζ * aux_sym_3 D δ a 1 + ζ ^ 5 * (a 3 * aux_sym_68 D a 0 2)) +
        2 * ζ ^ 2 * aux_sym_3 D δ a 1 ^ 2 + 2 * ζ ^ 6 * aux_sym_3 D δ a 1 * (a 3 * aux_sym_68 D a 0 2) := by
  obtain ⟨h3, -⟩ := eq_of_derivation_lem_579 D δ (aux_sym_425 ζ 2 a)
  obtain ⟨-, h1⟩ := eq_of_derivation_lem_579 D δ a
  have e1 : aux_decl_519 D δ (aux_sym_634 3 (aux_sym_425 ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * aux_sym_68 D a 0 2 * aux_sym_68 D a 0 3) := by
    rw [aux_decl_519, h3]
    have c0 : aux_sym_634 3 (aux_sym_425 ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : aux_sym_634 3 (aux_sym_425 ζ 2 a) 1 = a 2 := rfl
    have c2 : aux_sym_634 3 (aux_sym_425 ζ 2 a) 2 = ζ * a 3 := rfl
    have aux_sym_10146 : aux_sym_634 3 (aux_sym_425 ζ 2 a) 3 = a 0 := rfl
    simp only [aux_sym_68, c0, c1, c2, aux_sym_10146, Derivation.leibniz, h_step_19052, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : aux_decl_519 D δ (aux_sym_634 1 a) * a 1 ^ 7 =
      aux_sym_3 D δ a 1 ^ 2 - a 0 * a 3 * aux_sym_68 D a 0 2 * aux_sym_68 D a 2 3 := by
    rw [aux_decl_519, h1]
    have c0 : aux_sym_634 1 a 0 = a 1 := rfl
    have c1 : aux_sym_634 1 a 1 = a 0 := rfl
    have c2 : aux_sym_634 1 a 2 = a 3 := rfl
    have aux_sym_10146 : aux_sym_634 1 a 3 = a 2 := rfl
    simp only [aux_sym_68, c0, c1, c2, aux_sym_10146]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [aux_sym_68] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - aux_sym_3 D δ a 1 ^ 2)) * hζ

theorem of_valuation_derivation_lem_89 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0) (h_step_8037 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : aux_sym_9970 D a) (hq : aux_sym w (aux_sym_425 ζ 2 a) < 1) :
    aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 3 (aux_sym_425 ζ 2 a))) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) =
      aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 1 a)) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) := by
  have aux_sym_8036 := hs.ne
  have aux_sym_992 := eq_of_valuation_lem_331 w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at aux_sym_992; exact zero_ne_one aux_sym_992
  have hpos : 0 < aux_sym_4 w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : aux_sym_4 w a ≠ 0 := hpos.ne'
  have h_step_28368 : aux_sym_4 w (aux_sym_425 ζ 2 a) = aux_sym_4 w a := by
    simp only [aux_sym_4, finset_eq_lem_100]
    simp [aux_sym_425, aux_sym_992]
    ac_rfl
  obtain ⟨p0, p1⟩ := lt_of_valuation_lem w (aux_sym_425 ζ 2 a) (aux_sym_8036 0) hq
  rw [h_step_28368] at p0 p1
  have h_step_50053 : w (a 0) < aux_sym_4 w a := p0
  have h_step_9620 : w (a 3) < aux_sym_4 w a := by
    have e : aux_sym_425 ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, aux_sym_992, one_mul] at p1
  obtain ⟨aux_sym_8407, -⟩ := eq_of_valuation_lem_321 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact h_step_50053
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact h_step_9620)
  have c0 : w (aux_sym_634 3 (aux_sym_425 ζ 2 a) 0) = aux_sym_4 w a := by
    show w (ζ * a 1) = aux_sym_4 w a
    rw [map_mul, aux_sym_992, one_mul, aux_sym_8407]
  have n1 : aux_sym_8363 D w δ (aux_sym_634 3 (aux_sym_425 ζ 2 a)) = aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_634 3 (aux_sym_425 ζ 2 a))) := by
    rw [aux_sym_8363, eq_of_valuation_lem_4, h_step_28368, if_pos c0]
  have aux_sym_6544 : aux_sym_8363 D w δ (aux_sym_634 1 a) = aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_634 1 a)) := by
    rw [aux_sym_8363, eq_of_valuation_lem_4, if_pos (show w (aux_sym_634 1 a 0) = aux_sym_4 w a from aux_sym_8407)]
  rw [n1, aux_sym_6544]
  congr 1
  set M := max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) with hM
  have hm : w (aux_sym_3 D δ a 1) ≤ M * aux_sym_4 w a ^ 3 := by
    calc w (aux_sym_3 D δ a 1) = aux_sym_6281 D w δ a 1 * aux_sym_4 w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * aux_sym_4 w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := aux_sym_6281 D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * aux_sym_68 D a 0 2) ≤ M * aux_sym_4 w a ^ 3 := by
    have aux_sym_7039 : w (aux_sym_68 D a 0 2) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
      rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * aux_sym_68 D a 0 2) = w (a 3) * w (aux_sym_68 D a 0 2) := map_mul _ _ _
      _ ≤ aux_sym_4 w a * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) aux_sym_7039
      _ = aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
          rw [show aux_sym_4 w a ^ 3 = aux_sym_4 w a ^ 2 * aux_sym_4 w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * aux_sym_4 w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * aux_sym_4 w a ^ 3 with hQ
  have hE : w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))) ≤
      w 2 * Q :=
    (le_of_valuation_derivation_lem_140 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a aux_sym_8036).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have h_step_4984 : w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * aux_sym_3 D δ a 1 + ζ ^ 5 * (a 3 * aux_sym_68 D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, aux_sym_992, one_mul]; exact hm)
      (by rw [map_mul, map_pow, aux_sym_992, one_pow, one_mul]; exact hp)
  have hR : w ((aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))) ^ 2 -
        2 * (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))) *
          (ζ * aux_sym_3 D δ a 1 + ζ ^ 5 * (a 3 * aux_sym_68 D a 0 2)) +
        2 * ζ ^ 2 * aux_sym_3 D δ a 1 ^ 2 + 2 * ζ ^ 6 * aux_sym_3 D δ a 1 * (a 3 * aux_sym_68 D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE h_step_4984
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl h_step_4984) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, aux_sym_992, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, aux_sym_992, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (aux_decl_519 D δ (aux_sym_634 3 (aux_sym_425 ζ 2 a)) - ζ ^ 3 * aux_decl_519 D δ (aux_sym_634 1 a)) * aux_sym_4 w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (of_derivation_lem_87 D δ ζ hζ h_step_19052 a (aux_sym_8036 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, aux_sym_992, one_pow, one_mul, aux_sym_8407] at e
    rw [e]
    exact hR
  have key : aux_sym_4 w a * w (aux_decl_519 D δ (aux_sym_634 3 (aux_sym_425 ζ 2 a)) - ζ ^ 3 * aux_decl_519 D δ (aux_sym_634 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := aux_sym_4 w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (aux_decl_519 D δ (aux_sym_634 3 (aux_sym_425 ζ 2 a)) - ζ ^ 3 * aux_decl_519 D δ (aux_sym_634 1 a)) * aux_sym_4 w a ^ 7 := by
          rw [show aux_sym_4 w a ^ 7 = aux_sym_4 w a * aux_sym_4 w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * aux_sym_4 w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [eq_of_valuation_lem_246 w _ _ _ _ key, map_mul, map_pow, aux_sym_992, one_pow, one_mul]

theorem aux_lem_15186 {F : Type} [Field F] (x0 x1 aux_sym_9368 aux_sym_9616 z aux_sym_763 h_step_44685 h_step_11978 m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + aux_sym_9616 ^ 8 = x1 ^ 8 + aux_sym_9368 ^ 8)
    (hp : x0 * aux_sym_763 - x1 * h_step_44685 + aux_sym_9616 * h_step_11978 = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * h_step_44685 - aux_sym_9616 * h_step_11978))) ^ 2 +
        -(z ^ 2 * aux_sym_763) * (aux_sym_9368 ^ 8 * (z * x1) * (z * h_step_44685) +
          (x0 ^ 8 - (z * aux_sym_9616) ^ 8) * x0 * -(z ^ 2 * aux_sym_763)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + aux_sym_763 * (aux_sym_9368 ^ 8 * aux_sym_9616 * h_step_11978 + (x0 ^ 8 - x1 ^ 8) * x0 * aux_sym_763)) =
    2 * (x0 ^ 8 * m * aux_sym_763 - z ^ 4 * x1 * aux_sym_9368 ^ 8 * aux_sym_763 * h_step_44685 + z ^ 4 * x0 * aux_sym_9616 ^ 8 * aux_sym_763 ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * aux_sym_763)) := by
  linear_combination
    (x0 * (h_step_11978 ^ 2 * x0 ^ 6 * aux_sym_9616 ^ 2 * z ^ 4 - 2 * h_step_11978 * h_step_44685 * x0 ^ 6 * x1 * aux_sym_9616 * z ^ 4 +
      2 * h_step_11978 * m * x0 ^ 6 * aux_sym_9616 + h_step_44685 ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * h_step_44685 * m * x0 ^ 6 * x1 -
      aux_sym_763 ^ 2 * aux_sym_9616 ^ 8 * z ^ 4)) * hz +
    (-(aux_sym_763 ^ 2 * x0 * z ^ 4)) * heq +
    (-(h_step_11978 * x0 ^ 7 * aux_sym_9616 * z ^ 4) + h_step_44685 * x0 ^ 7 * x1 * z ^ 4 + aux_sym_763 * x0 ^ 8 * z ^ 4 -
      aux_sym_763 * aux_sym_9368 ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem eq_of_valuation_lem_113 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem eq_of_valuation_lem_375 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h_step_21241 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem of_valuation_derivation_lem_60 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0) (h_step_8037 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : aux_sym_9970 D a) (hq : aux_sym w (aux_sym_425 ζ 2 a) < 1) :
    aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 0 (aux_sym_425 ζ 2 a))) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) =
      aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 0 a)) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) := by
  have hwz := eq_of_valuation_lem_375 w ζ hζ
  have heq := hs.eq
  set N := aux_sym_4 w a with h_step_50861
  set M := max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) with h_step_20107
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have aux_sym_6804 : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : aux_sym_2 D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
      rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (aux_sym_3 D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := aux_sym_6281 D w δ a) (Finset.mem_univ k)
    have e : aux_sym_6281 D w δ a k * N ^ 3 = w (aux_sym_3 D δ a k) := by
      rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have aux_sym_5848 : w 2 ≤ 1 := h2.le
  have hnb : aux_sym_4 w (aux_sym_425 ζ 2 a) = N := by
    simp only [h_step_50861, aux_sym_4, finset_eq_lem_100]
    simp [aux_sym_425, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := lt_of_valuation_lem w (aux_sym_425 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have h_step_50053 : w (a 0) < N := p0
  have h_step_9620 : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, aux_sym_6691⟩ := eq_of_valuation_lem_321 w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_step_50053
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h_step_9620)
  have aux_sym_10896 : aux_sym_8363 D w δ (aux_sym_634 0 a) = N * w (auxDef_6083 D δ a) := by
    rw [show aux_sym_634 0 a = a from rfl]
    unfold aux_sym_8363
    rw [if_neg h_step_50053.ne, if_pos aux_sym_6691]
  have aux_sym_8738 : aux_sym_8363 D w δ (aux_sym_634 0 (aux_sym_425 ζ 2 a)) = N * w (auxDef_6083 D δ (aux_sym_425 ζ 2 a)) := by
    rw [show aux_sym_634 0 (aux_sym_425 ζ 2 a) = aux_sym_425 ζ 2 a from rfl]
    unfold aux_sym_8363
    rw [hnb, show (aux_sym_425 ζ 2 a) 0 = a 0 from rfl, show (aux_sym_425 ζ 2 a) 2 = a 2 from rfl,
      if_neg h_step_50053.ne, if_pos aux_sym_6691]
  have h_step_11777 : aux_sym_68 D (aux_sym_425 ζ 2 a) 1 3 = -(ζ ^ 2 * aux_sym_68 D a 1 3) := by
    simp [aux_sym_68, aux_sym_425, Derivation.leibniz, h_step_19052]
    ring
  have aux_sym_3078 : aux_sym_68 D (aux_sym_425 ζ 2 a) 0 1 = ζ * aux_sym_68 D a 0 3 := by
    simp [aux_sym_68, aux_sym_425, Derivation.leibniz, h_step_19052]
    ring
  have hp : a 0 * aux_sym_68 D a 1 3 - a 1 * aux_sym_68 D a 0 3 + a 3 * aux_sym_68 D a 0 1 = 0 := by
    simp only [aux_sym_68]
    ring
  obtain ⟨-, -, hE, -⟩ := le_of_valuation_derivation_lem_140 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a hs.ne
  set e := aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 + ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 *
    (a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1)) with he
  have hmb : aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 = e - ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 *
      (a 1 * aux_sym_68 D a 0 3 - a 3 * aux_sym_68 D a 0 1)) := by
    rw [he]
    ring
  have hdiff : auxDef_6083 D δ (aux_sym_425 ζ 2 a) - ζ ^ 4 * auxDef_6083 D δ a =
      (2 * (a 0 ^ 8 * aux_sym_3 D δ a 2 * aux_sym_68 D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * aux_sym_68 D a 1 3 * aux_sym_68 D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * aux_sym_68 D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 * a 0 * aux_sym_68 D a 1 3))) / a 2 ^ 14 := by
    rw [← aux_lem_15186 (a 0) (a 1) (a 2) (a 3) ζ (aux_sym_68 D a 1 3) (aux_sym_68 D a 0 3) (aux_sym_68 D a 0 1)
      (aux_sym_3 D δ a 2) e hζ heq hp]
    unfold auxDef_6083 aux_sym_246
    rw [h_step_11777, aux_sym_3078, hmb]
    simp only [aux_sym_425, Matrix.cons_val]
    ring
  have h_step_30619 : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (aux_sym_3 D δ a 2 - ζ ^ 4 * a 0 * aux_sym_68 D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← h_step_30619]
    exact mul_le_mul' (hai 0) (aux_sym_7039 1 3)
  have h_step_42058 : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have aux_sym_4735 : w e ≤ M * N ^ 3 := h_step_42058.trans (mul_le_of_le_one_left' aux_sym_5848)
  have aux_sym_5944 : w (e - 2 * ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 * a 0 * aux_sym_68 D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ aux_sym_4735 ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' aux_sym_5848).trans hY
  have hS : w (a 0 ^ 8 * aux_sym_3 D δ a 2 * aux_sym_68 D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * aux_sym_68 D a 1 3 * aux_sym_68 D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * aux_sym_68 D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (aux_sym_3 D δ a 2) * w (aux_sym_68 D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (aux_sym_7039 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (aux_sym_68 D a 1 3) * w (aux_sym_68 D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (aux_sym_7039 1 3)) (aux_sym_7039 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (aux_sym_68 D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (aux_sym_7039 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * aux_sym_3 D δ a 2 * aux_sym_68 D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * aux_sym_68 D a 1 3 * aux_sym_68 D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * aux_sym_68 D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 * a 0 * aux_sym_68 D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (aux_sym_3 D δ a 2 - ζ ^ 4 * a 0 * aux_sym_68 D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) h_step_42058) aux_sym_5944
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (auxDef_6083 D δ (aux_sym_425 ζ 2 a) - ζ ^ 4 * auxDef_6083 D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, aux_sym_6691, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ aux_sym_6804,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr aux_sym_6804) 13)]
    exact hR
  rw [aux_sym_10896, aux_sym_8738, eq_of_valuation_lem_113 w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem eq_of_valuation_lem_232 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem eq_of_derivation_lem_115 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : aux_sym_3 D δ (aux_sym_634 1 c) 2 = -aux_sym_3 D δ c 3 := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three]
  simp [aux_sym_634, Fin.succAbove]
  ring

theorem eq_of_derivation_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : aux_sym_3 D δ (aux_sym_634 3 c) 2 = -aux_sym_3 D δ c 1 := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three]
  simp [aux_sym_634, Fin.succAbove]
  ring

theorem aux_lem_32636 {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem le_of_valuation_lem_231 {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have h_step_3210 : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have h_step_33477 : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY h_step_3210
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY h_step_33477)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have aux_sym_7635 : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have aux_sym_4725 : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have aux_sym_5959 : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le aux_sym_7635 aux_sym_4725) aux_sym_5959)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem le_of_valuation_lem_293 {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := eq_of_valuation_lem_232 w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, aux_lem_32636 z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact le_of_valuation_lem_231 w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem eq_of_valuation_lem_203 {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem of_valuation_derivation_lem_64 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0) (h_step_8037 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : aux_sym_9970 D a) (hq : aux_sym w (aux_sym_425 ζ 2 a) < 1) :
    aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 1 (aux_sym_425 ζ 2 a))) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) =
      aux_sym_6360 (max (aux_sym_8363 D w δ (aux_sym_634 3 a)) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) := by
  have wz := eq_of_valuation_lem_232 w hζ
  have h_step_18726 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : aux_sym_4 w (aux_sym_425 ζ 2 a) = aux_sym_4 w a := by
    simp only [aux_sym_4, finset_eq_lem_100]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := lt_of_valuation_lem w (aux_sym_425 ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have aux_sym_4257 : w (a 3) < aux_sym_4 w a := by
    have e : w (aux_sym_425 ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have h_step_29482 : w (a 0) < aux_sym_4 w a := q0
  obtain ⟨t1, -⟩ := eq_of_valuation_lem_321 w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact h_step_29482
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact aux_sym_4257)
  have n1 : aux_sym_8363 D w δ (aux_sym_634 1 (aux_sym_425 ζ 2 a)) = aux_sym_4 w a * w (auxDef_6083 D δ (aux_sym_634 1 (aux_sym_425 ζ 2 a))) := by
    have c0 : w (aux_sym_634 1 (aux_sym_425 ζ 2 a) 0) ≠ aux_sym_4 w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact aux_sym_4257.ne
    have c2 : w (aux_sym_634 1 (aux_sym_425 ζ 2 a) 2) = aux_sym_4 w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold aux_sym_8363
    rw [eq_of_valuation_lem_4, hb, if_neg c0, if_pos c2]
  have aux_sym_1186 : aux_sym_8363 D w δ (aux_sym_634 3 a) = aux_sym_4 w a * w (auxDef_6083 D δ (aux_sym_634 3 a)) := by
    unfold aux_sym_8363
    rw [eq_of_valuation_lem_4, if_neg (show w (aux_sym_634 3 a 0) ≠ aux_sym_4 w a from aux_sym_4257.ne),
      if_pos (show w (aux_sym_634 3 a 2) = aux_sym_4 w a from t1)]
  have hN : aux_sym_4 w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D a i j) ≤ max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) * aux_sym_4 w a ^ 2 := by
    intro i j
    have e : w (aux_sym_68 D a i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
      unfold aux_sym_2
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (aux_sym_3 D δ a 1) ≤ max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) * aux_sym_4 w a ^ 3 := by
    have e1 : aux_sym_6281 D w δ a 1 ≤ aux_sym_9735 D w δ a := Finset.le_sup (f := aux_sym_6281 D w δ a) (Finset.mem_univ 1)
    have e2 : w (aux_sym_3 D δ a 1) = aux_sym_6281 D w δ a 1 * aux_sym_4 w a ^ 3 := by
      unfold aux_sym_6281
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (le_of_valuation_derivation_lem_140 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a hs.ne).2.2.2
  have hY' : w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 + ζ * (aux_sym_3 D δ a 1 + ζ ^ 4 * (a 3 * aux_sym_68 D a 0 2))) ≤
      w 2 * (max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) * aux_sym_4 w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have aux_sym_5308 : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, h_step_19052, smul_zero, add_zero, smul_eq_mul]
  have e1 : auxDef_6083 D δ (aux_sym_634 1 (aux_sym_425 ζ 2 a)) = ((ζ * a 3) ^ 7 * (-aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold auxDef_6083 aux_sym_246 aux_sym_68
    rw [eq_of_derivation_lem_115]
    rfl
  have aux_sym_7858 : auxDef_6083 D δ (aux_sym_634 3 a) = (a 3 ^ 7 * (-aux_sym_3 D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold auxDef_6083 aux_sym_246 aux_sym_68
    rw [eq_of_derivation_lem_30]
    rfl
  have aux_sym_4153 := hs.ne 1
  have hB := le_of_valuation_lem_293 w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3) (aux_sym_3 D δ a 1)
    ((auxDef_6083 D δ (aux_sym_634 1 (aux_sym_425 ζ 2 a)) + ζ ^ 3 * auxDef_6083 D δ (aux_sym_634 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (aux_sym_2 D w a) (aux_sym_9735 D w δ a)) (aux_sym_4 w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (aux_sym_7039 0 2) (aux_sym_7039 2 3) hmi hY' (by
      rw [e1, aux_sym_7858, aux_sym_5308]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : aux_sym_4 w a * w (auxDef_6083 D δ (aux_sym_634 1 (aux_sym_425 ζ 2 a)) + ζ ^ 3 * auxDef_6083 D δ (aux_sym_634 3 a)) ≤
      w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2 := by
    have hpos : 0 < aux_sym_4 w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc aux_sym_4 w a * w (auxDef_6083 D δ (aux_sym_634 1 (aux_sym_425 ζ 2 a)) + ζ ^ 3 * auxDef_6083 D δ (aux_sym_634 3 a)) * aux_sym_4 w a ^ 13
        = w (auxDef_6083 D δ (aux_sym_634 1 (aux_sym_425 ζ 2 a)) + ζ ^ 3 * auxDef_6083 D δ (aux_sym_634 3 a)) * aux_sym_4 w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2 * aux_sym_4 w a ^ 13) := hB
      _ = w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2 * aux_sym_4 w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, aux_sym_1186, eq_of_valuation_lem_203 w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem aux_eq_lem_8941 {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : aux_sym_6360 c ≤ aux_sym_6360 c')
    (h : aux_sym_6360 (max u c) = aux_sym_6360 (max v c)) : aux_sym_6360 (max u c') = aux_sym_6360 (max v c') := by
  have key : ∀ x : Γ, aux_sym_6360 (max x c') = max (aux_sym_6360 (max x c)) (aux_sym_6360 c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [aux_eq_lem_5446 hx hc', aux_eq_lem_5446 hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem aux_eq_lem_585 {x0 x1 aux_sym_9368 aux_sym_9616 aux_sym_3129 aux_sym_2778 y2 h_step_28263 c : Γ} (hc : c ≠ 0)
    (h0 : aux_sym_6360 (max x0 c) = aux_sym_6360 (max aux_sym_3129 c)) (h1 : aux_sym_6360 (max x1 c) = aux_sym_6360 (max aux_sym_2778 c))
    (h2 : aux_sym_6360 (max aux_sym_9368 c) = aux_sym_6360 (max y2 c)) (h3 : aux_sym_6360 (max aux_sym_9616 c) = aux_sym_6360 (max h_step_28263 c)) :
    aux_sym_6360 (max (max x0 (max x1 (max aux_sym_9368 aux_sym_9616))) c) = aux_sym_6360 (max (max aux_sym_3129 (max aux_sym_2778 (max y2 h_step_28263))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (aux_iff_lem_28.mp e).2
  have f : ∀ x y : Γ, aux_sym_6360 (max (max x y) c) = max (aux_sym_6360 (max x c)) (aux_sym_6360 (max y c)) := fun x y => by
    rw [← aux_eq_lem_5446 (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem of_valuation_derivation_lem_54 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_19052 : D ζ = 0) (h_step_8037 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : aux_sym_9970 D a) (hq : aux_sym w (aux_sym_425 ζ 2 a) < 1)
    (hE : w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2 ≠ 0) :
    aux_sym_6360 (max (finsetDef_69 D w δ (aux_sym_425 ζ 2 a)) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) =
      aux_sym_6360 (max (finsetDef_69 D w δ a) (w 2 * max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 2)) := by
  have e0 := of_valuation_derivation_lem_60 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a hs hq
  have e1 := of_valuation_derivation_lem_64 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a hs hq
  have e2 := of_valuation_derivation_lem_42 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a hs hq
  have aux_sym_7858 := of_valuation_derivation_lem_89 D w δ h2 hA ζ hζ h_step_19052 h_step_8037 a hs hq
  unfold finsetDef_69
  rw [finset_eq_lem_100, finset_eq_lem_100]
  have r : max (aux_sym_8363 D w δ (aux_sym_634 0 a)) (max (aux_sym_8363 D w δ (aux_sym_634 1 a))
      (max (aux_sym_8363 D w δ (aux_sym_634 2 a)) (aux_sym_8363 D w δ (aux_sym_634 3 a)))) =
      max (aux_sym_8363 D w δ (aux_sym_634 0 a)) (max (aux_sym_8363 D w δ (aux_sym_634 3 a))
      (max (aux_sym_8363 D w δ (aux_sym_634 2 a)) (aux_sym_8363 D w δ (aux_sym_634 1 a)))) := by ac_rfl
  rw [r]
  exact aux_eq_lem_585 hE e0 e1 e2 aux_sym_7858

theorem alg_hom_of_derivation_lem_11 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1) :
    aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, false))) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (finsetDef_69 D (S.w d) (S.δ d) a) (S.aux_sym_6643 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_19052 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_201 S d]; exact S.small
  have hA := S.ap d
  have h_step_8037 := le_of_valuation_lem_226 hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨h_step_4308, hfl⟩ := ne_zero_of_derivation_alg_hom_lem S a z X hz hs hB d h0 m0
  have h_step_54353 : X ≠ 0 := hB.1
  have aux_sym_5848 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [eq_of_derivation_lem_201 S d]; exact mul_ne_zero aux_sym_5848 (pow_ne_zero 2 h_step_4308)
  have hc' : S.aux_sym_6643 2 * X ≠ 0 := mul_ne_zero aux_sym_5848 h_step_54353
  have hl : aux_sym_6360 (S.w d 2 * max (aux_sym_2 D (S.w d) a) (aux_sym_9735 D (S.w d) (S.δ d) a) ^ 2) ≤
      aux_sym_6360 (S.aux_sym_6643 2 * X) := by
    rw [eq_of_derivation_lem_201 S d, aux_lem_10854 aux_sym_5848 (pow_ne_zero 2 h_step_4308), aux_lem_10854 aux_sym_5848 h_step_54353, pow_two, aux_lem_10854 h_step_4308 h_step_4308]
    linarith
  have hch : aux_sym_78 a (algebraMap K F z) (2, false) = aux_sym_425 (algebraMap K F z) 2 a := by
    simp [aux_sym_78, aux_sym_389]
  rw [hch]
  cases s
  · have hq' : aux_sym (S.w d) (aux_sym_425 (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact aux_eq_lem_8941 hc hc' hl
      (of_valuation_derivation_lem_54 D (S.w d) (S.δ d) h2 hA _ hζ h_step_19052 h_step_8037 a hs           hq' hc)
  · have hsa : aux_sym_9970 D (aux_sym_648 a) := by
      have e : aux_sym_78 a (algebraMap K F z) (0, true) = aux_sym_648 a := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : aux_sym_425 (algebraMap K F z) 2 (aux_sym_648 a) = aux_sym_648 (aux_sym_425 (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : aux_sym_78 a (algebraMap K F z) (2, true) = aux_sym_648 (aux_sym_425 (algebraMap K F z) 2 a) := by
      simp [aux_sym_78, aux_sym_389]
    have hq' : aux_sym (S.w d) (aux_sym_425 (algebraMap K F z) 2 (aux_sym_648 a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, h_step_13830⟩ := eq_of_valuation_derivation_lem_149 D (S.w d) (S.δ d) a
    have aux_sym_514 : S.w d 2 * max (aux_sym_2 D (S.w d) (aux_sym_648 a)) (aux_sym_9735 D (S.w d) (S.δ d) (aux_sym_648 a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := of_valuation_derivation_lem_54 D (S.w d) (S.δ d) h2 hA _ hζ h_step_19052 h_step_8037 (aux_sym_648 a) hsa hq' aux_sym_514
    rw [hf, (eq_of_valuation_derivation_lem_149 D (S.w d) (S.δ d) (aux_sym_425 (algebraMap K F z) 2 a)).2.2, hep, hjm, h_step_13830] at key
    exact aux_eq_lem_8941 hc hc' hl key

theorem alg_hom_of_derivation_lem_30 (hR : AuxNs297) (hC : Choice) (hT : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (hB : AuxNs203 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (aux_sym_5355 : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    aux_sym_6360 (max (aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) =
      aux_sym_6360 (max (aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) (S.aux_sym_6643 2 * X)) := by
  have e0 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
    unfold aux_sym_261
    rw [dif_neg h0, dif_neg (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have aux_sym_7311 : aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) =
      finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) aux_sym_5355.choose) := by
    unfold aux_sym_261
    rw [dif_neg hd, dif_pos aux_sym_5355]
  have hB0 := alg_hom_of_derivation_lem_13 hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [aux_eq_lem_4310] at hB0
  rw [e0, aux_sym_7311, ← hB0]
  have hq := aux_sym_5355.choose_spec
  generalize aux_sym_5355.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [eq_of_valuation_derivation_lem_137 D (S.w d) (S.δ d) a _ i s]
  have aux_sym_9044 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases aux_sym_9044 with rfl | rfl | rfl
  · rw [aux_eq_lem_4310]
  · rw [eq_of_valuation_derivation_lem_12 D (S.w d) (S.δ d) a _ hs s hq]
  · exact alg_hom_of_derivation_lem_11 hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end AuxNs2768

theorem AuxNs2768 : AuxStruct28 auxDef_8660 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_38452 : S.w d 2 < 1 := by rw [AuxNs2768.eq_of_derivation_lem_201 S d]; exact S.small
  have aux_sym_9176 := hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) S.small S.aux_sym_1668 hζ hs
  have h_step_41877 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_step_38452 (S.ap d) hζ hs
  have h_step_23456 := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases aux_sym_7579 : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, aux_sym_2439⟩ := aux_sym_7579
    obtain ⟨s1, hs1⟩ := h_step_23456 i0 ⟨t0, aux_sym_2439⟩
    have e0 := ((aux_sym_9176 (i0, t0)).2 aux_sym_2439).2.1
    have aux_sym_7311 := ((h_step_41877 (i0, s1)).2 hs1).2.1
    by_cases aux_sym_1531 : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) ∧
        AuxNs2768.aux_decl_607 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)
    · by_cases aux_sym_4596 : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ∧
          AuxNs2768.aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)
      · obtain ⟨⟨aux_sym_7635, t1⟩, r1, d1⟩ := aux_sym_1531
        obtain ⟨⟨aux_sym_4725, t2⟩, r2, d2⟩ := aux_sym_4596
        have f1 : aux_sym_7635 = i0 := ((aux_sym_9176 (i0, t0)).2 aux_sym_2439).2.2 (aux_sym_7635, t1) r1
        have f2 : aux_sym_4725 = i0 := ((h_step_41877 (i0, s1)).2 hs1).2.2 (aux_sym_4725, t2) r2
        rw [((aux_sym_9176 (aux_sym_7635, t1)).2 r1).2.1, ((h_step_41877 (aux_sym_4725, t2)).2 r2).2.1, AuxNs2768.eq_of_valuation_derivation_lem_19,
          AuxNs2768.eq_of_valuation_derivation_lem_19, if_pos d1, if_pos d2, f1, f2]
        exact AuxNs2768.aux_eq_lem_8565 (AuxNs2768.of_derivation_lem_42 S a _ d i0 t2 t1)
      · exact AuxNs2768.alg_hom_of_derivation_lem_20 hR hC hT S a z X hz hs hB d ⟨(i0, t0), aux_sym_2439⟩
          (fun h => aux_sym_4596 (h.mp aux_sym_1531))
    · by_cases aux_sym_4596 : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ∧
          AuxNs2768.aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)
      · exact AuxNs2768.alg_hom_of_derivation_lem_20 hR hC hT S a z X hz hs hB d ⟨(i0, t0), aux_sym_2439⟩
          (fun h => aux_sym_1531 (h.mpr aux_sym_4596))
      · have n0 : ¬ AuxNs2768.aux_decl_607 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i0, t0)) :=
          fun h => aux_sym_1531 ⟨_, aux_sym_2439, h⟩
        have nd : ¬ AuxNs2768.aux_decl_607 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i0, s1)) :=
          fun h => aux_sym_4596 ⟨_, hs1, h⟩
        rw [e0, aux_sym_7311, AuxNs2768.eq_of_valuation_derivation_lem_19, AuxNs2768.eq_of_valuation_derivation_lem_19, if_neg n0, if_neg nd,
          AuxNs2768.eq_of_valuation_derivation_lem_137 D (S.w d) (S.δ d) a _ i0 s1,
          AuxNs2768.eq_of_valuation_derivation_lem_137 D S.aux_sym_6643 S.δ0 a _ i0 t0]
        exact AuxNs2768.alg_hom_of_derivation_lem_13 hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, aux_sym_2439⟩) (fun q r h => aux_sym_1531 ⟨q, r, h⟩)
  · by_cases aux_sym_6687 : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)
    · exact AuxNs2768.alg_hom_of_derivation_lem_6 hR hC hT S a z X hz hs hB d aux_sym_7579 aux_sym_6687
    · have e0 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
          if h : ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 then
            finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) h.choose) else finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
        unfold aux_sym_261; rw [dif_neg aux_sym_7579]
      have aux_sym_7311 : aux_sym_261 D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 then
            finsetDef_69 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) h.choose) else finsetDef_69 D (S.w d) (S.δ d) a := by
        unfold aux_sym_261; rw [dif_neg aux_sym_6687]
      by_cases M0 : ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
      · have aux_sym_6412 : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, AuxNs2768.lt_of_derivation_lem_76 S d _ M0.choose_spec⟩
        have aux_sym_1952 : aux_sym_6412.choose = M0.choose :=
          AuxNs2768.eq_of_valuation_derivation_lem_29 (S.w d) a _ hζ hs _ _ aux_sym_6412.choose_spec
            (AuxNs2768.lt_of_derivation_lem_76 S d _ M0.choose_spec)
        rw [e0, aux_sym_7311, dif_pos M0, dif_pos aux_sym_6412, aux_sym_1952]
        exact AuxNs2768.alg_hom_of_derivation_lem_13 hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨aux_sym_7579, Or.inl M0.choose_spec⟩) (fun q r _ => aux_sym_7579 ⟨q, r⟩)
      · by_cases aux_sym_6412 : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1
        · exact AuxNs2768.alg_hom_of_derivation_lem_30 hR hC hT S a z X hz hs hB d aux_sym_7579 aux_sym_6687
            (fun q h => M0 ⟨q, h⟩) aux_sym_6412
        · rw [e0, aux_sym_7311, dif_neg M0, dif_neg aux_sym_6412]
          have := AuxNs2768.alg_hom_of_derivation_lem_13 hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨aux_sym_7579, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => aux_sym_7579 ⟨q, r⟩)
          rwa [AuxNs2768.aux_eq_lem_4310] at this

end aux_sym_5167.aux_sym_4461
