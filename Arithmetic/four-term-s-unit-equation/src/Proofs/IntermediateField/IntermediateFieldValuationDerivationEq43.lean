import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs2499

theorem aux_eq_lem_2280 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_sym_85 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') :
    γ ≤ γ' ↔ aux_sym_9748 γ' ≤ aux_sym_9748 γ := by
  have e : γ ≤ γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) ≤ toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem aux_sym_5763 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') (ho : aux_sym_9748 γ = aux_sym_9748 γ') :
    γ = γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', hl, ho]

theorem eq_zero_of_derivation_lem_114 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (g : F) (h : ∀ d, 0 ≤ aux_sym_9748 (S.w d g)) (d : S.Dir) :
    aux_sym_9748 (S.w d g) = 0 := by
  by_contra aux_sym_8036
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm aux_sym_8036)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem eq_of_derivation_lem_710 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (Y : Γ) (hY : Y ≠ 0) (aux_sym_1338 : aux_sym_9748 Y = 0)
    (f : S.Dir → Γ) (aux_sym_706 : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, aux_sym_6360 (f d) = aux_sym_6360 Y)
    (g : F) (hg0 : g ≠ 0) (hgl : aux_sym_6360 (S.aux_sym_6643 g) = aux_sym_6360 Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, aux_sym_6360 (S.w d g) = aux_sym_6360 (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ aux_sym_9748 (f d) := fun d => by
    have := (aux_sym_85 (aux_sym_706 d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, aux_sym_9748 (f d) ≤ aux_sym_9748 (S.w d g) := fun d => (aux_sym_85 (hw0 d) (aux_sym_706 d) (hwl d)).mp (hg d)
  have h3 := eq_zero_of_derivation_lem_114 S g (fun d => le_trans (h1 d) (h2 d)) d
  exact aux_sym_5763 (aux_sym_706 d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem aux_lem_24034 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ q))
    (hx : ∀ d, X ^ 2 ≤ aux_sym_5675 D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    AuxStruct21 D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem eq_of_valuation_lem_93 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem eq_of_valuation_lem_159 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem alg_hom_eq_of_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem aux_eq_lem_12634 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, aux_sym_78 a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩

theorem eq_of_valuation_lem_485 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : aux_sym_4 w (aux_sym_78 a ζ q) = aux_sym_4 w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := aux_eq_lem_12634 a ζ q
  have hw : ∀ i, w (aux_sym_78 a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (aux_sym_78 a ζ q i)) (Finset.mem_univ _)

theorem alg_hom_eq_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a (algebraMap K F z) q) = aux_sym_2 D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := aux_eq_lem_12634 a (algebraMap K F z) q
  have hD : ∀ i, D (aux_sym_78 a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, alg_hom_eq_of_derivation_lem_10]
  have hw : ∀ i j, w (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) i j) = w (aux_sym_68 D a (σ i) (σ j)) :=
    fun i j => by
    have e : aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) i j = c i * c j * aux_sym_68 D a (σ i) (σ j) := by
      unfold aux_sym_68
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold aux_sym_2
  rw [eq_of_valuation_lem_485 w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (aux_sym_68 D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (aux_sym_68 D a p.1 p.2) = w (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem eq_of_derivation_lem_280 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : aux_sym_68 D b j i = - aux_sym_68 D b i j := by
  unfold aux_sym_68; ring


theorem le_of_valuation_lem_39 {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem le_of_valuation_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem lt_of_valuation_lem_104 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem le_of_valuation_derivation_lem_372 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h_step_21241 : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (aux_sym_3668 : w (aux_sym_68 D b 0 2) ≤ m) (aux_sym_1236 : w (aux_sym_68 D b 1 3) ≤ m)
    (i j : Fin 4) : w (aux_sym_68 D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have h_step_34422 : 0 < n ^ 7 := pow_pos hn 7
  have h_step_29922 : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have h_step_950 : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp h_step_950).resolve_left h_step_21241
  have aux_sym_6612 : b 3 ^ 7 * aux_sym_68 D b 0 3 = b 1 ^ 7 * aux_sym_68 D b 0 1 + b 2 ^ 7 * aux_sym_68 D b 0 2 := by
    unfold aux_sym_68; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * aux_sym_68 D b 1 2 = b 0 ^ 7 * aux_sym_68 D b 1 0 + b 3 ^ 7 * aux_sym_68 D b 1 3 := by
    unfold aux_sym_68; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * aux_sym_68 D b 2 3 = b 1 ^ 7 * aux_sym_68 D b 2 1 - b 0 ^ 7 * aux_sym_68 D b 2 0 := by
    unfold aux_sym_68; linear_combination b 2 * hS - D (b 2) * heq
  have aux_sym_8905 : b 2 * aux_sym_68 D b 0 1 = b 0 * aux_sym_68 D b 2 1 - b 1 * aux_sym_68 D b 2 0 := by
    unfold aux_sym_68; ring
  have hp : ∀ i j, w (aux_sym_68 D b j i) = w (aux_sym_68 D b i j) := fun i j => by
    rw [eq_of_derivation_lem_280, Valuation.map_neg]
  have hs : ∀ i j, w (aux_sym_68 D b i j) ≤ m → w (aux_sym_68 D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (aux_sym_68 D b 1 2) ≤ max (μ ^ 7 * w (aux_sym_68 D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right aux_sym_1236 _
  have e2 : n * w (aux_sym_68 D b 0 1) ≤ μ * max (w (aux_sym_68 D b 1 2)) m := by
    have h := congrArg w aux_sym_8905
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 aux_sym_3668)
  have aux_sym_3145 : w (aux_sym_68 D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (aux_sym_68 D b 1 2) ≤ w (aux_sym_68 D b 0 1) := by
      have h : n ^ 7 * w (aux_sym_68 D b 1 2) ≤ n ^ 7 * w (aux_sym_68 D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left h_step_29922 _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h h_step_34422
    have hp0 : 0 < w (aux_sym_68 D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (aux_sym_68 D b 0 1) ≤ μ * w (aux_sym_68 D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (aux_sym_68 D b 1 2) ≤ m := by
    have h : n ^ 7 * w (aux_sym_68 D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' h_step_29922 aux_sym_3145) le_rfl)
    exact le_of_mul_le_mul_left h h_step_34422
  have h_step_12017 : w (aux_sym_68 D b 0 3) ≤ m := by
    have h := congrArg w aux_sym_6612
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (aux_sym_68 D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans h_step_29922) aux_sym_3145
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right aux_sym_3668 _
    exact le_of_mul_le_mul_left h' h_step_34422
  have h23 : w (aux_sym_68 D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (aux_sym_68 D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans h_step_29922) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans h_step_29922) aux_sym_3668
    exact le_of_mul_le_mul_left h' h_step_34422
  have hd : ∀ i, w (aux_sym_68 D b i i) ≤ m := fun i => by simp [aux_sym_68]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact aux_sym_3145 | exact h12 | exact h_step_12017 | exact h23 | exact aux_sym_3668 | exact aux_sym_1236
    | exact hs _ _ aux_sym_3145 | exact hs _ _ h12 | exact hs _ _ h_step_12017 | exact hs _ _ h23
    | exact hs _ _ aux_sym_3668 | exact hs _ _ aux_sym_1236

theorem aux_lem_2146 (t X M T p aux_sym_1112 aux_sym_9946 A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (aux_sym_1112 ^ 2) = X) (hR : ¬ (p < M * T ∧ aux_sym_1112 < M * T))
    (h1 : aux_sym_1112 ^ 2 ≤ max (t * X) (M * T * p)) (h2 : aux_sym_9946 ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * aux_sym_9946 ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * aux_sym_1112 ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have h_step_54353 : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left h_step_54353 ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left h_step_54353 (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have h_step_41627 : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have aux_sym_3668 : aux_sym_1112 ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX h_step_41627)
  have aux_sym_1236 : aux_sym_9946 ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX h_step_41627)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (aux_sym_1112 ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt aux_sym_3668)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) aux_sym_3668.le)
  have h_step_47421 : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) aux_sym_1236.le) hc))
  have h_step_21788 : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) aux_sym_3668.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt h_step_47421 h_step_21788
  exact absurd hXe (ne_of_lt h)

theorem eq_of_derivation_lem_57 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : aux_sym_3 D δ ![b 2, b 3, b 0, b 1] 0 = aux_sym_3 D δ b 2 := by
  simp only [aux_sym_3]
  congr 1
  simp only [aux_sym_14, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem eq_of_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : aux_sym_3 D δ ![b 3, b 2, b 1, b 0] 0 = - aux_sym_3 D δ b 3 := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem eq_of_derivation_lem_314 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : aux_sym_3 D δ ![b 1, b 0, b 3, b 2] 2 = - aux_sym_3 D δ b 3 := by
  simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : aux_sym_9970 D b) (h_step_21241 : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : aux_sym w b < 1)
    (hR : ¬ aux_sym_644 D w δ b) (hx : max (aux_sym_2030 D w b * aux_sym_2 D w b) (aux_sym_6281 D w δ b 2 ^ 2) = X)
    (hn : finsetDef_69 D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, aux_sym_8036, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (aux_sym_8036 i)
  obtain ⟨n, hnA⟩ : ∃ n, aux_sym_4 w b = n := ⟨_, rfl⟩
  obtain ⟨μ, h_step_29192⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := h_step_29192 ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := h_step_29192 ▸ le_max_right _ _
  have h_step_29335 := eq_of_valuation_lem_93 w b
  rw [hnA, h_step_29192] at h_step_29335
  have aux_sym_989 : w (b 0) ≤ n := h_step_29335 ▸ le_max_of_le_left h0
  have aux_sym_1930 : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) aux_sym_989
  have hem : aux_sym w b = μ / n := by unfold aux_sym; rw [hnA, h_step_29192]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ aux_sym_1930, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at h_step_29335; exact absurd h_step_29335 (ne_of_gt hμ)
    · rw [h] at h_step_29335; exact h_step_29335.symm
  have h_step_8410 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (lt_of_valuation_lem_104 w _ _ _ _ (h_step_8410 1 (lt_of_le_of_lt h1 hμ))
      (h_step_8410 2 hl) (h_step_8410 0 (lt_of_le_of_lt h0 hμ))))
  have h_step_27707 : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (lt_of_valuation_lem_104 w _ _ _ _ (h_step_8410 0 (lt_of_le_of_lt h0 hμ))
      (h_step_8410 3 hl) (h_step_8410 1 (lt_of_le_of_lt h1 hμ))))
  have aux_sym_3543 : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have h_step_38136 : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h_step_27707]
  have aux_sym_4595 : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have aux_sym_4074 : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have h_step_49251 : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h_step_27707, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have h_step_5163 : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, h_step_27707, div_self aux_sym_1930.ne']
  have h_step_46266 : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, h_step_27707, div_self aux_sym_1930.ne']
  have hT : ∀ i j, w (aux_sym_68 D b i j) / n ^ 2 ≤ aux_sym_2 D w b := fun i j => by
    unfold aux_sym_2
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (aux_sym_68 D b 0 1) / n ^ 2 = aux_sym_2030 D w b := by unfold aux_sym_2030; rw [hnA]
  have hp' : w (aux_sym_68 D b 1 0) / n ^ 2 = aux_sym_2030 D w b := by
    rw [eq_of_derivation_lem_280, Valuation.map_neg, hp]
  have aux_sym_3668 : w (aux_sym_3 D δ b 2) / n ^ 3 = aux_sym_6281 D w δ b 2 := by unfold aux_sym_6281; rw [hnA]
  have aux_sym_1236 : w (aux_sym_3 D δ b 3) / n ^ 3 = aux_sym_6281 D w δ b 3 := by unfold aux_sym_6281; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => aux_sym_4595 _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold finsetDef_69 at hn
  have hk : ∀ k, aux_sym_8363 D w δ (aux_sym_634 k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k b)) (Finset.mem_univ k)) hn
  have h_step_1158 : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have h_step_27555 : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have h_step_24898 : μ ≤ n := hμ.le
  have aux_sym_1305 : w (b 2 * auxDef_6083 D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show aux_sym_634 0 b = b from rfl] at h
    unfold aux_sym_8363 at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false h_step_1158), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * auxDef_6083 D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show aux_sym_634 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : aux_sym_4 w ![b 1, b 0, b 3, b 2] = n := by
      rw [eq_of_valuation_lem_93]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, h_step_27707, max_self, max_eq_right (max_le (h1.trans h_step_24898) (h0.trans h_step_24898))]
    unfold aux_sym_8363 at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from h_step_27555)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from h_step_27707))] at h
    rwa [map_mul, h_step_27707]
  have f2 : w (b 2 * aux_decl_519 D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show aux_sym_634 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : aux_sym_4 w ![b 2, b 3, b 0, b 1] = n := by
      rw [eq_of_valuation_lem_93]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, h_step_27707, max_self, max_eq_left (max_le (h0.trans h_step_24898) (h1.trans h_step_24898))]
    unfold aux_sym_8363 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have aux_sym_2616 : w (b 3 * aux_decl_519 D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show aux_sym_634 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : aux_sym_4 w ![b 3, b 2, b 1, b 0] = n := by
      rw [eq_of_valuation_lem_93]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, h_step_27707, max_self, max_eq_left (max_le (h1.trans h_step_24898) (h0.trans h_step_24898))]
    unfold aux_sym_8363 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from h_step_27707))]
      at h
    rwa [map_mul, h_step_27707]
  have hb2 := aux_sym_8036 2
  have h_step_52102 := aux_sym_8036 3
  have aux_sym_7350 : b 2 * auxDef_6083 D δ b = (b 0 / b 2) ^ 7 * (aux_sym_3 D δ b 2 / b 2 ^ 3) ^ 2 +
      aux_sym_68 D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (aux_sym_68 D b 0 1 / b 2 ^ 2) +
      aux_sym_246 b / b 2 ^ 8 * (b 0 / b 2) * (aux_sym_68 D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold auxDef_6083; field_simp; ring
  have aux_sym_8671 : b 3 * auxDef_6083 D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (aux_sym_3 D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      aux_sym_68 D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (aux_sym_68 D b 1 0 / b 3 ^ 2) +
      aux_sym_246 ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (aux_sym_68 D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show auxDef_6083 D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * aux_sym_3 D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      aux_sym_68 D b 0 2 * (b 3 ^ 8 * b 2 * aux_sym_68 D b 1 0 + aux_sym_246 ![b 1, b 0, b 3, b 2] * b 1 * aux_sym_68 D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have aux_sym_10340 : b 2 * aux_decl_519 D δ ![b 2, b 3, b 0, b 1] = (aux_sym_3 D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (aux_sym_68 D b 3 1 / b 2 ^ 2) * (aux_sym_68 D b 0 1 / b 2 ^ 2) := by
    rw [show aux_decl_519 D δ ![b 2, b 3, b 0, b 1] = (aux_sym_3 D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have aux_sym_7506 : b 3 * aux_decl_519 D δ ![b 3, b 2, b 1, b 0] = (aux_sym_3 D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (aux_sym_68 D b 2 0 / b 3 ^ 2) * (aux_sym_68 D b 1 0 / b 3 ^ 2) := by
    rw [show aux_decl_519 D δ ![b 3, b 2, b 1, b 0] = (aux_sym_3 D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * aux_sym_68 D b 2 0 * aux_sym_68 D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : aux_sym_6281 D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * aux_sym_2 D w b * aux_sym_2030 D w b) := by
    have g := le_of_valuation_lem_39 w _ _ _ _ f2 aux_sym_10340
    rw [map_pow, aux_sym_3543, eq_of_derivation_lem_57, aux_sym_3668] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, h_step_5163, one_mul, aux_sym_3543, aux_sym_3543, hp]
    exact mul_le_mul_left (mul_le_mul' (aux_sym_4074 0 h0) (hT 3 1)) _
  have aux_sym_7858 : aux_sym_6281 D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * aux_sym_2 D w b * aux_sym_2030 D w b) := by
    have g := le_of_valuation_lem_39 w _ _ _ _ aux_sym_2616 aux_sym_7506
    rw [map_pow, h_step_38136, eq_of_derivation_lem_16, Valuation.map_neg, aux_sym_1236] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, h_step_46266, one_mul, h_step_38136, h_step_38136, hp']
    exact mul_le_mul_left (mul_le_mul' (h_step_49251 1 h1) (hT 2 0)) _
  have h_step_44255 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ aux_sym_2 D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * aux_sym_2 D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (aux_sym_68 D b 1 3) / n ^ 2 * aux_sym_2030 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * aux_sym_6281 D w δ b 2 ^ 2) ((μ / n) ^ 9 * aux_sym_2 D w b ^ 2)) := by
    have g := le_of_valuation_lem_2 w _ _ _ _ _ aux_sym_1305 aux_sym_7350
    rw [map_mul, map_mul, h_step_5163, mul_one, aux_sym_3543, aux_sym_3543, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, aux_sym_3543, aux_sym_3668]
      exact mul_le_mul_left (pow_le_pow_left' (aux_sym_4074 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, aux_sym_3543]
      exact h_step_44255 _ _ _ (hbe _ _ h0 h1) (aux_sym_4074 0 h0) (by rw [aux_sym_3543]; exact hT 1 3)
  have eA : w (aux_sym_68 D b 0 2) / n ^ 2 * aux_sym_2030 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * aux_sym_6281 D w δ b 3 ^ 2) ((μ / n) ^ 9 * aux_sym_2 D w b ^ 2)) := by
    have g := le_of_valuation_lem_2 w _ _ _ _ _ f1 aux_sym_8671
    rw [map_mul, map_mul, h_step_46266, mul_one, h_step_38136, h_step_38136, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, h_step_38136, eq_of_derivation_lem_314, Valuation.map_neg, aux_sym_1236]
      exact mul_le_mul_left (pow_le_pow_left' (h_step_49251 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, h_step_38136]
      exact h_step_44255 _ _ _ (hbe _ _ h1 h0) (h_step_49251 1 h1) (by rw [h_step_38136]; exact hT 0 2)
  have hTm : aux_sym_2 D w b ≤ max (w (aux_sym_68 D b 0 2) / n ^ 2) (w (aux_sym_68 D b 1 3) / n ^ 2) := by
    unfold aux_sym_2
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact le_of_valuation_derivation_lem_372 D w b heq h_step_21241 μ n _ h0 h1 hμ h2n h_step_27707 (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold aux_sym_644 at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact aux_lem_2146 _ X (μ / n) (aux_sym_2 D w b) (aux_sym_2030 D w b) (aux_sym_6281 D w δ b 2) (aux_sym_6281 D w δ b 3) _ _ ht
    hM hX hx hR e2 aux_sym_7858 eA eB hTm

theorem alg_hom_lt_of_derivation_lem_9 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.aux_sym_6643 (algebraMap K F z) = 1 := eq_of_valuation_lem_159 _ _ hz'
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_21241 : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, aux_sym_9403⟩ := ho
  unfold aux_sym_5675 at hxi
  unfold aux_sym_261 at aux_sym_9403
  rw [dif_neg hnR, dif_pos hex] at hxi aux_sym_9403
  rw [← alg_hom_eq_of_valuation_derivation_lem_2 D S.aux_sym_6643 a z hζ hex.choose] at hxi
  have h_step_2799 := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h2 S.aux_sym_1668 hz' hs hex.choose).1
  exact of_valuation_derivation_lem_4 D S.aux_sym_6643 S.δ0 _ X h_step_2799 h_step_21241 h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) aux_sym_9403

theorem eq_of_derivation_lem_676 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (h_step_38690 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (h_step_24047 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * aux_sym_14 D a b j = s * (E j * aux_sym_14 D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * aux_sym_68 D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [aux_sym_68]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * h_step_38690 + (-a 2*b 3 + a 3*b 2) * h_step_24047
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * h_step_38690 + (-a 1*b 3 + a 3*b 1) * h_step_24047
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * h_step_38690 + (-a 1*b 2 + a 2*b 1) * h_step_24047
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * h_step_38690 + (-a 2*b 3 + a 3*b 2) * h_step_24047
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [aux_sym_68]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * h_step_38690 + (a 0*b 3 - a 3*b 0) * h_step_24047
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * h_step_38690 + (a 0*b 2 - a 2*b 0) * h_step_24047
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * h_step_38690 + (a 1*b 3 - a 3*b 1) * h_step_24047
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * h_step_38690 + (a 0*b 3 - a 3*b 0) * h_step_24047
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [aux_sym_68]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * h_step_38690 + (-a 0*b 1 + a 1*b 0) * h_step_24047
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * h_step_38690 + (-a 1*b 2 + a 2*b 1) * h_step_24047
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * h_step_38690 + (-a 0*b 2 + a 2*b 0) * h_step_24047
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * h_step_38690 + (-a 0*b 1 + a 1*b 0) * h_step_24047
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [aux_sym_68]⟩

theorem eq_of_derivation_lem_276 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ aux_sym_634 k a = a ∘ σ ∧
      (aux_sym_3 D δ (aux_sym_634 k a) 0 = aux_sym_3 D δ a k ∨ aux_sym_3 D δ (aux_sym_634 k a) 0 = -aux_sym_3 D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [aux_sym_634])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [aux_sym_3, aux_sym_14, aux_sym_634, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [aux_sym_3, aux_sym_14, aux_sym_634, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, aux_sym_648]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [aux_sym_3, aux_sym_14, aux_sym_634, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem eq_of_valuation_lem_460 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : aux_sym_4 w (a ∘ σ) = aux_sym_4 w a := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem aux_eq_lem_2656 (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem le_of_valuation_derivation_lem_319 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hs : aux_sym_9970 D a)
    (hlt : aux_sym_2 D w a < aux_sym_9735 D w δ a) : aux_sym_9735 D w δ a ^ 2 ≤ finsetDef_69 D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have aux_sym_6804 : aux_sym_4 w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have h_step_16365 : ∀ n : ℕ, 0 < aux_sym_4 w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n aux_sym_6804)
  obtain ⟨i0, -, aux_sym_8999⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have h_step_3861 : w (a i0) = aux_sym_4 w a := aux_sym_8999.symm
  obtain ⟨aux_sym_3336, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (aux_sym_6281 D w δ a)
  have h_step_48126 : w (aux_sym_3 D δ a aux_sym_3336) = aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3 := by
    have h : aux_sym_9735 D w δ a = aux_sym_6281 D w δ a aux_sym_3336 := hj0
    rw [h, aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero 3 aux_sym_6804)]
  have aux_sym_7039 : ∀ k l, w (aux_sym_68 D a k l) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
    intro k l
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have aux_sym_7858 : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have h_step_5862 : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, aux_sym_7858]
  have h_step_38690 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, aux_sym_7858]; linear_combination hs.eq
  have h_step_24047 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, aux_sym_7858]
    have h_step_21241 : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h_step_21241 with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have h_step_18870 : ∀ i, w (a i ^ 4) ≤ aux_sym_4 w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ aux_sym_4 w a ^ 8 := by
    have aux_sym_8526 : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [aux_sym_8526]
    have hP := w.map_sub_le (h_step_18870 0) (h_step_18870 1)
    have hR := w.map_sub_le (h_step_18870 0) (h_step_18870 2)
    have h_step_53135 := w.map_sub_le (w.map_sub_le (w.map_add_le (h_step_18870 0) (h_step_18870 3)) (h_step_18870 1)) (h_step_18870 2)
    have h_step_20334 : aux_sym_4 w a ^ 4 * aux_sym_4 w a ^ 4 = aux_sym_4 w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← h_step_20334]; exact mul_le_mul' hP hR
    · rw [map_mul, ← h_step_20334]; exact mul_le_mul' h_step_53135 (h_step_18870 3)
  have h_step_36684 : w Y ≤ aux_sym_4 w a ^ 8 := by
    have h_step_30107 := (aux_sym_9300 K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans h_step_30107 (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, aux_sym_799, aux_sym_8526⟩ := eq_of_derivation_lem_676 D a (δ ∘ a) E h_step_38690 h_step_24047 i0 aux_sym_3336
  have h_step_45080 : E i0 * aux_sym_3 D δ a aux_sym_3336 = s * (E aux_sym_3336 * aux_sym_3 D δ a i0) + t * (Y * aux_sym_68 D a k l) := by
    simp only [aux_sym_3]
    rw [e0, e1, e2, aux_sym_7858] at aux_sym_8526
    simp only [Function.comp_apply] at aux_sym_8526
    rw [hY]
    linear_combination 4 * aux_sym_8526
  have aux_sym_4750 : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases aux_sym_799 with rfl | rfl <;> simp
  have hlhs : w (E i0 * aux_sym_3 D δ a aux_sym_3336) = aux_sym_4 w a ^ 7 * (aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3) := by
    rw [map_mul, h_step_5862, h_step_3861, h_step_48126]
  have h_step_38032 : w (t * (Y * aux_sym_68 D a k l)) ≤ aux_sym_4 w a ^ 8 * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' h_step_36684 (aux_sym_7039 k l)
  have hstrict : aux_sym_4 w a ^ 8 * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) <
      aux_sym_4 w a ^ 7 * (aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3) := by
    rw [aux_eq_lem_2656]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (h_step_16365 3)) (h_step_16365 7)
  have h_step_2030 : aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3 ≤ w (aux_sym_3 D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E aux_sym_3336 * aux_sym_3 D δ a i0)) < aux_sym_4 w a ^ 7 * (aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3) := by
      rw [map_mul, aux_sym_4750, one_mul, map_mul, h_step_5862]
      calc w (a aux_sym_3336) ^ 7 * w (aux_sym_3 D δ a i0) ≤ aux_sym_4 w a ^ 7 * w (aux_sym_3 D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle aux_sym_3336) 7) zero_le'
        _ < aux_sym_4 w a ^ 7 * (aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3) := mul_lt_mul_of_pos_left hcon (h_step_16365 7)
    have h2' := w.map_add (s * (E aux_sym_3336 * aux_sym_3 D δ a i0)) (t * (Y * aux_sym_68 D a k l))
    rw [← h_step_45080, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt h_step_38032 hstrict)))
  obtain ⟨σ, h_step_41279, h_step_26281, aux_sym_8910, hmi⟩ := eq_of_derivation_lem_276 D δ a i0
  have hb : aux_sym_4 w (aux_sym_634 i0 a) = aux_sym_4 w a := by rw [aux_sym_8910]; exact eq_of_valuation_lem_460 w a σ h_step_26281
  have aux_sym_989 : w (aux_sym_634 i0 a 0) = aux_sym_4 w (aux_sym_634 i0 a) := by
    rw [hb, aux_sym_8910, Function.comp_apply, h_step_41279, h_step_3861]
  have h_step_25748 : aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3 ≤ w (aux_sym_3 D δ (aux_sym_634 i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact h_step_2030
    · rw [Valuation.map_neg]; exact h_step_2030
  have hbx : ∀ i, w (aux_sym_634 i0 a i) ≤ aux_sym_4 w a := fun i => by rw [aux_sym_8910]; exact hle (σ i)
  have h_step_8378 : ∀ x y, w (aux_sym_68 D (aux_sym_634 i0 a) x y) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := fun x y => by
    rw [aux_sym_8910]; exact aux_sym_7039 (σ x) (σ y)
  have h_step_41736 : w (aux_sym_634 i0 a 1 * aux_sym_634 i0 a 2 * aux_sym_68 D (aux_sym_634 i0 a) 1 3 * aux_sym_68 D (aux_sym_634 i0 a) 2 3) <
      w (aux_sym_3 D δ (aux_sym_634 i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (aux_sym_634 i0 a 1 * aux_sym_634 i0 a 2 * aux_sym_68 D (aux_sym_634 i0 a) 1 3 * aux_sym_68 D (aux_sym_634 i0 a) 2 3)
        ≤ aux_sym_4 w a * aux_sym_4 w a * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (h_step_8378 1 3)) (h_step_8378 2 3)
      _ = (aux_sym_2 D w a * aux_sym_4 w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (h_step_16365 3)) zero_le' two_ne_zero
      _ ≤ w (aux_sym_3 D δ (aux_sym_634 i0 a) 0) ^ 2 := pow_le_pow_left' h_step_25748 2
  have h_step_13830 : aux_sym_9735 D w δ a ^ 2 ≤ aux_sym_8363 D w δ (aux_sym_634 i0 a) := by
    rw [aux_sym_8363, if_pos aux_sym_989, hb, aux_decl_519, map_div₀, w.map_add_eq_of_lt_left h_step_41736,
      map_pow (w) (aux_sym_634 i0 a 0),
      aux_sym_989, hb, ← mul_div_assoc, le_div_iff₀ (h_step_16365 7)]
    calc aux_sym_9735 D w δ a ^ 2 * aux_sym_4 w a ^ 7 = aux_sym_4 w a * (aux_sym_9735 D w δ a * aux_sym_4 w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ aux_sym_4 w a * w (aux_sym_3 D δ (aux_sym_634 i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' h_step_25748 2)
  exact le_trans h_step_13830 (Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k a)) (Finset.mem_univ i0))

theorem eq_of_derivation_alg_hom_lem_19 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) :
    X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4 := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    unfold aux_sym_5675; rw [dif_neg hR, dif_neg hE]
  have aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
    unfold aux_sym_261; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) (aux_sym_2 D S.aux_sym_6643 a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := le_of_valuation_derivation_lem_319 aux_sym_9300 D S.aux_sym_6643 S.δ0 a h2 S.aux_sym_1668 hs hlt
    have hN := ho.2.2
    rw [aux_sym_9403] at hN
    have hj0 : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have h_step_54353 : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have h_step_28252 : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_54353) h2)
    have h4 := pow_lt_pow_left₀ h_step_28252 zero_le' two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem aux_lt_lem_631 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem aux_lt_lem_73 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = aux_sym_9748 γ')
    (hlt : γ < γ') : aux_sym_6360 γ < aux_sym_6360 γ' := by
  rcases lt_trichotomy (aux_sym_6360 γ) (aux_sym_6360 γ') with hl | hl | hl
  · exact hl
  · exact absurd (aux_sym_5763 h h' hl ho) (ne_of_lt hlt)
  · exact absurd (aux_lt_lem_631 h' h hl) (lt_asymm hlt)

theorem alg_hom_eq_of_valuation_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_21241 : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem ne_zero_of_derivation_lem_31 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.aux_sym_6643 (a i))
  have hj' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.aux_sym_6643 (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have h_step_51736 : S.aux_sym_6643 (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.aux_sym_6643 (a i - a j) < S.aux_sym_6643 (a j) := hj' ▸ hO i j
  have h2 : aux_sym_6360 (S.aux_sym_6643 (a i - a j)) < aux_sym_6360 (S.aux_sym_6643 (a j)) :=
    aux_lt_lem_73 h0 h_step_51736 (by rw [S.aux_sym_4058, S.aux_sym_4058]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    aux_lt_lem_631 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem eq_of_valuation_lem_329 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : aux_sym w b = 1 := by
  have hA : aux_sym_4 w b = N := by
    unfold aux_sym_4
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold aux_sym
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem eq_of_valuation_lem_196 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (aux_sym_78 a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (aux_sym_425 ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [aux_sym_425, ha, hζ]
  cases s <;> fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_648, hf]

theorem alg_hom_lt_of_derivation_lem_12 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) :
    ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := ne_zero_of_derivation_lem_31 S a hs.ne hO d
  rw [eq_of_valuation_lem_329 (S.w d) _ N hN
    (eq_of_valuation_lem_196 (S.w d) a _ (alg_hom_eq_of_valuation_lem_30 (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem aux_lt_lem_715 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem aux_lt_lem_916 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = aux_sym_9748 γ')
    (hlt : γ < γ') : aux_sym_6360 γ < aux_sym_6360 γ' := by
  rcases lt_trichotomy (aux_sym_6360 γ) (aux_sym_6360 γ') with hl | hl | hl
  · exact hl
  · exact absurd (aux_sym_5763 h h' hl ho) (ne_of_lt hlt)
  · exact absurd (aux_lt_lem_715 h hl) (not_lt_of_gt hlt)

theorem eq_of_derivation_lem_666 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = aux_sym_4 (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.aux_sym_6643 (a i))
  have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply aux_lt_lem_715 (by simpa using hak)
    rw [S.size, S.size]
    apply aux_lt_lem_916 (by simpa using hz) (by simpa using hak)
      (by rw [S.aux_sym_4058, S.aux_sym_4058])
    rw [← hk']; exact hO j k
  have hs : aux_sym_4 (S.w d) a = S.w d (a k) := by
    unfold aux_sym_4
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem le_of_derivation_lem_121 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4) (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a ζ q) < 1)
    (hR : ∀ d q, ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ aux_sym_2 D (S.w d) a ^ 4 := by
  have h_step_6769 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, aux_sym_2 D (S.w d) a ≤ aux_sym_2 D S.aux_sym_6643 a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold aux_sym_5675 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (aux_sym_9735 D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
  set g := aux_sym_68 D a q.1 q.2 / (a q.1 * a q.2) with hg
  have aux_sym_1515 : ∀ v : Valuation F Γ, (∀ i, v (a i) = aux_sym_4 v a) → v g ≤ aux_sym_2 D v a := by
    intro v aux_sym_6589
    rw [hg, map_div₀, map_mul, aux_sym_6589, aux_sym_6589, ← pow_two, aux_sym_2, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.aux_sym_6643 g = aux_sym_2 D S.aux_sym_6643 a := by
    rw [hg, map_div₀, map_mul, h_step_6769, h_step_6769, ← pow_two, aux_sym_2]
    exact congrArg (· / aux_sym_4 S.aux_sym_6643 a ^ 2) hq.symm
  have hY : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have h_step_45511 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have aux_sym_1338 : ∀ d, 0 ≤ aux_sym_9748 (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ aux_sym_2 D S.aux_sym_6643 a :=
      le_trans (aux_sym_1515 (S.w d) (eq_of_derivation_lem_666 S a hO d)) (hle d)
    have h2 := (aux_sym_85 (h_step_45511 d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.aux_sym_4058] at h2
    exact h2
  have heq : S.w d g = aux_sym_2 D S.aux_sym_6643 a :=
    aux_sym_5763 (h_step_45511 d) hY (by rw [S.size, hg0]) (by rw [eq_zero_of_derivation_lem_114 S g aux_sym_1338 d, ← hg0, S.aux_sym_4058])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact aux_sym_1515 (S.w d) (eq_of_derivation_lem_666 S a hO d)

theorem eq_of_valuation_lem_12 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : aux_sym_4 v c = t := by
  unfold aux_sym_4
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem alg_hom_le_of_valuation_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![aux_sym_68 D a 2 3, aux_sym_68 D a 1 3, aux_sym_68 D a 1 2] q.1) / t ^ 2 ≤ aux_sym_6 D v (aux_sym_78 a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (aux_sym_78 a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, hz, ht]
  unfold aux_sym_6
  rw [eq_of_valuation_lem_12 v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem alg_hom_of_derivation_lem_29 (h_step_24630 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = aux_sym_2 D S.aux_sym_6643 a) (hgn : S.w d g ≤ aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) :
    ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold aux_sym_644 at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases h_step_41701 : S.w d (2 : F) = 0
    · rw [h_step_41701]; exact zero_lt_one
    have h0 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
    have h_step_21213 : (2 : F) ≠ 0 := fun h => h_step_41701 (by rw [h, map_zero])
    apply aux_lt_lem_715 one_ne_zero
    rw [S.size]
    have := aux_lt_lem_916 (γ := S.aux_sym_6643 (2 : F)) (γ' := S.aux_sym_6643 1) (by simpa using h_step_21213)
      (by simp) (by rw [S.aux_sym_4058, S.aux_sym_4058]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_24240 := (h_step_24630 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_step_24240.1, hB] at hb
  have hz2 : (aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) *
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2 ≤ aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
    unfold aux_sym_2658
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_33655 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : aux_sym_2 D S.aux_sym_6643 a ≤ aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr h_step_33655) hY
  have hm : aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a <
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have aux_sym_3668 := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a) ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at aux_sym_3668
  exact absurd (lt_of_lt_of_le aux_sym_3668 (le_trans hz2 hb)) (lt_irrefl _)

theorem alg_hom_eq_of_valuation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h_step_21241 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem alg_hom_of_derivation_lem_15 (h_step_24630 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![aux_sym_68 D a 2 3 / (a 2 * a 3), aux_sym_68 D a 1 3 / (a 1 * a 3),
      aux_sym_68 D a 1 2 / (a 1 * a 2)] f) = aux_sym_2 D S.aux_sym_6643 a) :
    ∀ d q, ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
  intro d q
  have ht' := eq_of_derivation_lem_666 S a hO d
  have aux_sym_1561 := alg_hom_le_of_valuation_derivation_lem_10 D (S.w d) a z (aux_sym_4 (S.w d) a) (alg_hom_eq_of_valuation_lem_13 _ z hz) ht' q
  refine alg_hom_of_derivation_lem_29 h_step_24630 D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) aux_sym_1561
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem eq_of_derivation_alg_hom_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.aux_sym_6643 (algebraMap K F κ) = Y) (hg : S.aux_sym_6643 (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have h_step_6707 : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact aux_sym_5763 h_step_6707 (by simpa using hc0) (S.size _ _) (by rw [S.const, S.aux_sym_4058])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr h_step_6707
  apply aux_lt_lem_715 h_step_6707
  rw [S.size, S.size]
  exact aux_lt_lem_916 (by simpa using hz) (by simpa using hc0) (by rw [S.aux_sym_4058, S.aux_sym_4058])
    (hκ ▸ hg)

namespace IntermediateFieldValuationNs38

theorem finset_eq_lem_133 {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_144 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    aux_sym_4 w c = aux_sym_4 w a ∧ aux_sym_2 D w c = aux_sym_2 D w a := by
  have aux_sym_6589 : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (aux_sym_68 D c i j) = w (aux_sym_68 D a (e i) (e j)) := by
    intro i j
    have h : aux_sym_68 D c i j = u i * u j * aux_sym_68 D a (e i) (e j) := by
      simp only [aux_sym_68, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : aux_sym_4 w c = aux_sym_4 w a := by
    unfold aux_sym_4
    simp only [aux_sym_6589]
    exact finset_eq_lem_133 e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold aux_sym_2
  rw [hn]
  congr 1
  simp only [hp]
  exact finset_eq_lem_133 (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))

theorem alg_hom_eq_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    aux_sym_4 w (aux_sym_78 a (algebraMap K F z) q) = aux_sym_4 w a ∧ aux_sym_2 D w (aux_sym_78 a (algebraMap K F z) q) = aux_sym_2 D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have h_step_43379 : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact eq_of_valuation_derivation_lem_144 D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
  · exact eq_of_valuation_derivation_lem_144 D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
  · exact eq_of_valuation_derivation_lem_144 D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
  · exact eq_of_valuation_derivation_lem_144 D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
  · exact eq_of_valuation_derivation_lem_144 D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      h_step_43379 hwz (by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
  · exact eq_of_valuation_derivation_lem_144 D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      h_step_43379 hwz (by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])

theorem lt_of_derivation_alg_hom_lem_2 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) < aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  have aux_sym_8036 := hs.ne
  have h_step_6769 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← h_step_6769 0]; simpa using aux_sym_8036 0
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_53387 : X ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    have h : X ^ 2 ≤ (aux_sym_2 D S.aux_sym_6643 a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h_step_33477 : 0 < aux_sym_2 D S.aux_sym_6643 a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
    unfold aux_sym_261
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have h_step_13830 : aux_sym_8363 D S.aux_sym_6643 S.δ0 a ≤ finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
    unfold finsetDef_69
    exact Finset.le_sup (f := fun k => aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a)) (Finset.mem_univ 0)
  have h_step_9175 : aux_sym_8363 D S.aux_sym_6643 S.δ0 a = aux_sym_4 S.aux_sym_6643 a * S.aux_sym_6643 (aux_decl_519 D S.δ0 a) := by
    unfold aux_sym_8363; rw [if_pos (h_step_6769 0)]
  have aux_sym_9572 : S.aux_sym_6643 (aux_decl_519 D S.δ0 a * a 0) < aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    rw [map_mul, h_step_6769 0, mul_comm, ← h_step_9175]
    calc aux_sym_8363 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) := aux_sym_9403 ▸ h_step_13830
      _ ≤ S.aux_sym_6643 2 * X := ht.2.2.1
      _ ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2 := mul_le_mul' le_rfl h_step_53387
      _ < aux_sym_2 D S.aux_sym_6643 a ^ 2 := mul_lt_of_lt_one_left h_step_33477 h2
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j)) ≤ aux_sym_2 D S.aux_sym_6643 a := by
    intro i j
    rw [map_div₀, map_mul, h_step_6769, h_step_6769, ← pow_two, aux_sym_2, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.aux_sym_6643 (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [aux_sym_8036 0]
    rw [e, map_div₀, h_step_6769 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.aux_sym_6643 (x - 1) < 1 → S.aux_sym_6643 (y - 1) < 1 → S.aux_sym_6643 (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.aux_sym_6643 y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.aux_sym_6643 (by rwa [map_one] : S.aux_sym_6643 (y - 1) < S.aux_sym_6643 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.aux_sym_6643 (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [aux_sym_8036 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have aux_sym_4352 : S.aux_sym_6643 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have aux_sym_10464 : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_68 D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a * S.aux_sym_6643 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (aux_sym_7039 1 3) (aux_sym_7039 2 3)) le_rfl
      _ < aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a := mul_lt_of_lt_one_right (by rw [← sq]; exact h_step_33477) aux_sym_4352
      _ = aux_sym_2 D S.aux_sym_6643 a ^ 2 := (sq _).symm
  have e : (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_68 D a 2 3 / (a 2 * a 3)) =
      aux_decl_519 D S.δ0 a * a 0 + aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_68 D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [aux_decl_519]
    field_simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 2, aux_sym_8036 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ aux_sym_9572 aux_sym_10464

theorem eq_of_derivation_lem_802 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_3 D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    aux_sym_3 D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    aux_sym_3 D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    aux_sym_3 D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem eq_of_derivation_lem_605 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, aux_sym_3 D δ (aux_sym_78 a ζ q) k = aux_sym_3 D δ a j ∨ aux_sym_3 D δ (aux_sym_78 a ζ q) k = -aux_sym_3 D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := eq_of_derivation_lem_802 D δ (aux_sym_78 a ζ (i, s))
  obtain ⟨aux_sym_6713, g1, g2, aux_sym_8244⟩ := eq_of_derivation_lem_802 D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [aux_sym_6713] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [aux_sym_6713] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [aux_sym_8244] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [aux_sym_8244] <;> ring1)

theorem lt_of_valuation_lem_122 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem of_derivation_lem_172 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * aux_sym_3 D δ a 1 - a 1 ^ 7 * aux_sym_3 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        aux_sym_68 D a 2 3 ∧
    a 0 ^ 7 * aux_sym_3 D δ a 2 + a 2 ^ 7 * aux_sym_3 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        aux_sym_68 D a 1 3 ∧
    a 0 ^ 7 * aux_sym_3 D δ a 3 + a 3 ^ 7 * aux_sym_3 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        aux_sym_68 D a 1 2 := by
  obtain ⟨aux_sym_6713, g1, g2, aux_sym_8244⟩ := eq_of_derivation_lem_802 D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_6713, g1, aux_sym_68]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [aux_sym_6713, g2, aux_sym_68]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [aux_sym_6713, aux_sym_8244, aux_sym_68]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem lt_of_valuation_lem_95 {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N aux_sym_2 : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : aux_sym_2 ≠ 0) (h2 : v 2 < 1) (aux_sym_7333 : v M0 ≤ aux_sym_2 * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ aux_sym_2 * N ^ 2) (aux_sym_8526 : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < aux_sym_2 * N ^ 3 := by
  have hE : 0 < aux_sym_2 * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have aux_sym_2947 : 0 < aux_sym_2 * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have aux_sym_8366 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (aux_sym_2 * N ^ 2) = N ^ 7 * (aux_sym_2 * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (aux_sym_2 * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη aux_sym_2947)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (aux_sym_2 * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := lt_of_valuation_lem_122 v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left aux_sym_7333 zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < aux_sym_2 * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← aux_sym_8526]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (aux_sym_2 * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ aux_sym_8366).mp h3
  rcases hs with rfl | rfl
  · have aux_sym_7858 : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [aux_sym_7858]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      aux_sym_7333 zero_le) (mul_lt_of_lt_one_left hE h2)
  · have aux_sym_7858 : M - M0 = M + -1 * M0 := by ring
    rw [aux_sym_7858]; exact hC

theorem alg_hom_lt_of_derivation_lem_4 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) q) k - aux_sym_3 D S.δ0 a 0) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_6589 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hm' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← aux_sym_6589 0]; simpa using hs.ne 0
  have hep : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.aux_sym_6643 (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.aux_sym_6643 (aux_sym_3 D S.δ0 a j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
    have hxi := ho.2.1
    unfold aux_sym_5675 at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ≤ aux_sym_2 D S.aux_sym_6643 a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : aux_sym_6281 D S.aux_sym_6643 S.δ0 a j ≤ aux_sym_2 D S.aux_sym_6643 a :=
      le_trans (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold aux_sym_6281 at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have h_step_18870 : ∀ i j, S.aux_sym_6643 (a i ^ 4 - a j ^ 4) < aux_sym_4 S.aux_sym_6643 a ^ 4 := fun i j =>
    lt_of_valuation_lem_122 S.aux_sym_6643 _ _ _ (aux_sym_6589 i).le (aux_sym_6589 j).le (hO i j) 4 (by norm_num)
  have h_step_24319 : ∀ i, S.aux_sym_6643 (a i ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 4 := fun i => by rw [map_pow, aux_sym_6589]
  have hc : S.aux_sym_6643 (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (h_step_24319 1) (h_step_24319 2)) (h_step_24319 0)
  have aux_sym_8526 : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have aux_sym_5187 : S.aux_sym_6643 e ^ 2 < S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 := by
    have hb : S.aux_sym_6643 e ^ 2 ≤ S.aux_sym_6643 2 * max (S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 4)
        (S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) * S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, aux_sym_8526, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have aux_sym_8200 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) * S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 S.aux_sym_6643 a ^ 8 := by
      have := mul_lt_mul'' (h_step_18870 0 1) (h_step_18870 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have h_step_22137 : 0 < S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 4)
        (S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) * S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left aux_sym_8200 h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.aux_sym_6643 e = 0
      · rw [he0, zero_pow two_ne_zero]; exact h_step_22137
      have h1 : S.aux_sym_6643 e ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 4 := by
        have h3 : S.aux_sym_6643 e * S.aux_sym_6643 e ≤ S.aux_sym_6643 e * (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have aux_sym_755 : (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 4) ^ 2 = S.aux_sym_6643 2 * (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.aux_sym_6643 e ^ 2 ≤ (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.aux_sym_6643 2 * (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8) := aux_sym_755
        _ < S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_lt_of_lt_one_left h_step_22137 h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (aux_sym_9300 K F S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668).1 a hs.eq
  rw [← hη, ← he] at hR1
  have h_step_6121 : S.aux_sym_6643 η < aux_sym_4 S.aux_sym_6643 a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact aux_sym_5187
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    norm_num at h
    linear_combination h
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := of_derivation_lem_172 D S.δ0 a hs.eq hd
  rw [← hη] at aux_sym_7635 aux_sym_4725 aux_sym_5959
  have aux_sym_7039 : ∀ r s, S.aux_sym_6643 (aux_sym_68 D a r s) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := by
    intro r s
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have h_step_16059 : ∀ j, S.aux_sym_6643 (aux_sym_3 D S.δ0 a j - aux_sym_3 D S.δ0 a 0) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact lt_of_valuation_lem_95 S.aux_sym_6643 (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (aux_sym_6589 0) (aux_sym_6589 1)
        (hO 1 0) hN hep h2 (hjm 0) h_step_6121 (aux_sym_7039 2 3) (by rw [← aux_sym_7635]; ring)
    · exact lt_of_valuation_lem_95 S.aux_sym_6643 (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (aux_sym_6589 0) (aux_sym_6589 2)
        (hO 2 0) hN hep h2 (hjm 0) h_step_6121 (aux_sym_7039 1 3) (by rw [← aux_sym_4725]; ring)
    · exact lt_of_valuation_lem_95 S.aux_sym_6643 (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (aux_sym_6589 0) (aux_sym_6589 3)
        (hO 3 0) hN hep h2 (hjm 0) h_step_6121 (aux_sym_7039 1 2) (by rw [← aux_sym_5959]; ring)
  have aux_sym_3246 : ∀ j, S.aux_sym_6643 (aux_sym_3 D S.δ0 a j - aux_sym_3 D S.δ0 a 0) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 ∧
      S.aux_sym_6643 (-aux_sym_3 D S.δ0 a j - aux_sym_3 D S.δ0 a 0) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
    intro j
    refine ⟨h_step_16059 j, ?_⟩
    have e1 : -aux_sym_3 D S.δ0 a j - aux_sym_3 D S.δ0 a 0 =
        -(aux_sym_3 D S.δ0 a j - aux_sym_3 D S.δ0 a 0) - 2 * aux_sym_3 D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact h_step_16059 j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := eq_of_derivation_lem_605 D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(aux_sym_3246 j).1, (aux_sym_3246 j).2]

theorem aux_lt_lem_1012 {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem aux_lt_lem_57 {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem aux_lt_lem_164 {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem le_of_valuation_lem_185 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem lt_of_valuation_lem_31 {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (le_of_valuation_lem_185 w hc) le_rfl) (by rwa [one_mul])

theorem lt_of_valuation_lem_36 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact lt_of_valuation_lem_31 w ih hc

theorem lt_of_valuation_lem_52 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem lt_of_valuation_lem_148 {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem lt_of_valuation_lem_85 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem lt_of_valuation_lem_24 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply aux_lt_lem_164
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply aux_lt_lem_164
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply aux_lt_lem_164
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem lt_of_valuation_lem_183 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have aux_sym_5848 : w (2 : F) ≠ 0 := by simpa using h_step_41701
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have h_step_26474 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have aux_sym_8116 : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have h_step_29735 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le h_step_29735 aux_sym_8116) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl h_step_26474
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr aux_sym_5848)).mpr hsum) h2

theorem lt_of_valuation_lem_188 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (h_step_41701 : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (aux_sym_9300 K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have aux_sym_3777 : w (ζ ^ 2 - 1) ≤ 1 := (lt_of_valuation_lem_36 w hU 2).le
  have h_step_33604 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl aux_sym_3777).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := lt_of_valuation_lem_183 w δ hap h2 h_step_41701
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR h_step_33604) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (lt_of_valuation_lem_36 w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem lt_of_valuation_lem_78 {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 aux_sym_7535 T R : F) (he : M = c1 * m + c2 * aux_sym_7535 + R) (hc1 : w (c1 - 1) < 1)
    (aux_sym_514 : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w aux_sym_7535 ≤ E)
    (h_step_24382 : w (aux_sym_7535 - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * aux_sym_7535 - aux_sym_7535) + (aux_sym_7535 - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) h_step_24382) hR
  · exact lt_of_valuation_lem_148 w hc1 hm hE
  · exact lt_of_valuation_lem_148 w aux_sym_514 hD hE

theorem eq_of_derivation_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    aux_sym_3 D δ (aux_sym_648 b) k = aux_sym_3 D δ b (k + 2) := by
  simp only [aux_sym_3]
  congr 1
  fin_cases k <;> simp [aux_sym_14, aux_sym_648, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem eq_of_derivation_lem_378 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 a) 0 = -ζ ^ 2 * aux_sym_3 D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * aux_sym_68 D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * aux_sym_68 D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * aux_sym_68 D a 2 1) := by
  simp [aux_sym_3, aux_sym_14, aux_sym_425, aux_sym_68, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem eq_of_derivation_lem_621 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 a) 1 = -ζ * aux_sym_3 D δ a 3 + (4 * δ ζ) * (a 1 * aux_sym_68 D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * aux_sym_68 D a 0 2) := by
  simp [aux_sym_3, aux_sym_14, aux_sym_425, aux_sym_68, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem eq_of_derivation_lem_219 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 a) 2 = -ζ ^ 2 * aux_sym_3 D δ a 2 + (4 * ζ * δ ζ) * (a 0 * aux_sym_68 D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * aux_sym_68 D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * aux_sym_68 D a 1 0) := by
  simp [aux_sym_3, aux_sym_14, aux_sym_425, aux_sym_68, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem eq_of_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 a) 3 = -ζ * aux_sym_3 D δ a 1 + (-4 * δ ζ) * (a 3 * aux_sym_68 D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * aux_sym_68 D a 2 0) := by
  simp [aux_sym_3, aux_sym_14, aux_sym_425, aux_sym_68, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem alg_hom_of_derivation_lem_3 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) q) k - aux_sym_3 D S.δ0 a 0) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3) :
    ∀ s k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) (2, s)) k - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * (aux_sym_68 D a 1 3 / (a 1 * a 3)))) <
      aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
  have hζ1 : S.aux_sym_6643 (algebraMap K F z) = 1 := alg_hom_eq_of_valuation_lem_13 _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have h_step_41701 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have aux_sym_4153 := hs.ne 1
  have aux_sym_2090 := hs.ne 2
  have aux_sym_8664 := hs.ne 3
  have h_step_6769 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← h_step_6769 0]; simpa using ha0
  have h_step_16365 : 0 < aux_sym_4 S.aux_sym_6643 a := zero_lt_iff.mpr hN
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := by
    intro i j
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have h := aux_sym_7039 0 1
    rw [h0, zero_mul] at h
    exact hs.aux_sym_8187 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 with h_step_41183
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have h_step_36968 : 0 < E := zero_lt_iff.mpr hE
  have hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a := by
    have h := ht.2.1
    unfold aux_sym_5675 at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) ≤ E := by
    intro k
    have h1 : aux_sym_6281 D S.aux_sym_6643 S.δ0 a k ≤ aux_sym_2 D S.aux_sym_6643 a :=
      le_trans (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 a) (Finset.mem_univ k)) hjm
    rw [aux_sym_6281, div_le_iff₀ (pow_pos h_step_16365 3)] at h1
    exact h1
  have aux_sym_7333 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 a k - aux_sym_3 D S.δ0 a 0) < E := by
    intro k
    simpa [aux_sym_78, aux_sym_389, aux_sym_425] using hM (0, false) (by decide) k
  have h_step_63 : S.aux_sym_6643 (algebraMap K F z - 1) < 1 := lt_of_valuation_lem_24 S.aux_sym_6643 h2 hz' hζ1
  have h_step_49992 : S.aux_sym_6643 (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    lt_of_valuation_lem_188 aux_sym_9300 (K := K) S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 h_step_41701 _ hz' hζ1 h_step_63
  have hr : ∀ i, S.aux_sym_6643 (a i / a 0 - 1) < 1 := fun i =>
    lt_of_valuation_lem_85 S.aux_sym_6643 ha0 (by rw [h_step_6769 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 → aux_sym_4 S.aux_sym_6643 a * x ≤ E := by
    intro x hx
    calc aux_sym_4 S.aux_sym_6643 a * x ≤ aux_sym_4 S.aux_sym_6643 a * (aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [h_step_41183, mul_left_comm, ← pow_succ']
  have h_step_19628 : ∀ i j l, S.aux_sym_6643 (a i * aux_sym_68 D a j l) ≤ E := by
    intro i j l
    rw [map_mul, h_step_6769]
    exact hNN _ (aux_sym_7039 j l)
  set T := a 0 ^ 3 * (aux_sym_68 D a 1 3 / (a 1 * a 3)) with hT
  have h_step_24761 : S.aux_sym_6643 T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [h_step_6769]
    have h1 : S.aux_sym_6643 (aux_sym_68 D a 1 3) / (aux_sym_4 S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a) ≤ aux_sym_2 D S.aux_sym_6643 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact aux_sym_7039 1 3
    rw [h_step_41183, mul_comm (aux_sym_2 D S.aux_sym_6643 a)]
    exact mul_le_mul' le_rfl h1
  have h_step_25391 : ∀ i, S.aux_sym_6643 (a i * aux_sym_68 D a 1 3 - T) < E := by
    intro i
    have e : a i * aux_sym_68 D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact lt_of_valuation_lem_148 S.aux_sym_6643
      (lt_of_valuation_lem_31 S.aux_sym_6643 (hr i) (lt_of_valuation_lem_31 S.aux_sym_6643 (hr 1) (hr 3)))
      h_step_24761 hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * aux_sym_68 D a 0 2 - a 0 ^ 8 * a 2 * aux_sym_68 D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * aux_sym_68 D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * aux_sym_68 D a 2 3) := by
    simp only [aux_sym_68]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have h_step_21241 : ∀ i, S.aux_sym_6643 (a i ^ 8 - a 0 ^ 8) < aux_sym_4 S.aux_sym_6643 a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact lt_of_valuation_lem_148 S.aux_sym_6643 (lt_of_valuation_lem_36 S.aux_sym_6643 (hr i) 8)
      (le_of_eq (by rw [map_pow, h_step_6769])) (pow_ne_zero 8 hN)
  have h_step_39649 : S.aux_sym_6643 (a 0 ^ 7 * a 1 * a 3 * aux_sym_68 D a 0 2 - a 0 ^ 8 * a 2 * aux_sym_68 D a 1 3) <
      aux_sym_4 S.aux_sym_6643 a ^ 8 * E := by
    rw [hW]
    refine S.aux_sym_6643.map_sub_lt ?_ ?_
    · rw [map_mul]; exact aux_lt_lem_57 (h_step_21241 1) (h_step_19628 2 1 3) h_step_36968
    · rw [map_mul, Valuation.map_sub_swap]
      exact aux_lt_lem_57 (h_step_21241 2) (h_step_19628 1 2 3) h_step_36968
  have h_step_32256 : ∀ i, S.aux_sym_6643 (a i * aux_sym_68 D a 0 2 - T) < E := by
    intro i
    have e : a i * aux_sym_68 D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * aux_sym_68 D a 0 2 - a 0 ^ 8 * a 2 * aux_sym_68 D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.aux_sym_6643.map_add_lt ?_ (lt_of_valuation_lem_148 S.aux_sym_6643
      (lt_of_valuation_lem_31 S.aux_sym_6643 (hr i) (hr 2)) h_step_24761 hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [h_step_6769]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc aux_sym_4 S.aux_sym_6643 a * S.aux_sym_6643 (a 0 ^ 7 * a 1 * a 3 * aux_sym_68 D a 0 2 - a 0 ^ 8 * a 2 * aux_sym_68 D a 1 3)
        < aux_sym_4 S.aux_sym_6643 a * (aux_sym_4 S.aux_sym_6643 a ^ 8 * E) := mul_lt_mul_of_pos_left h_step_39649 h_step_16365
      _ = E * (aux_sym_4 S.aux_sym_6643 a ^ 7 * aux_sym_4 S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have aux_sym_9763 : ∀ i j l, S.aux_sym_6643 ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * aux_sym_68 D a j l) ≤ S.aux_sym_6643 2 * E := by
    intro i j l
    have h := S.aux_sym_1668.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, h_step_6769] at h
    rw [map_mul, h_step_41183]
    calc _ ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a * (aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2) := mul_le_mul' h (aux_sym_7039 j l)
      _ = S.aux_sym_6643 2 * (aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_48767 : S.aux_sym_6643 (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have h_step_47396 : ∀ x : F, S.aux_sym_6643 x ≤ S.aux_sym_6643 2 * E →
      S.aux_sym_6643 (4 * x) < E ∧ S.aux_sym_6643 (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.aux_sym_6643 x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 h_step_36968)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' h_step_48767 le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' h_step_48767 le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.aux_sym_6643 (-algebraMap K F z - 1) < 1 := lt_of_valuation_lem_52 S.aux_sym_6643 h2 h_step_63
  have aux_sym_514 : S.aux_sym_6643 (-algebraMap K F z ^ 2 - 1) < 1 :=
    lt_of_valuation_lem_52 S.aux_sym_6643 h2 (lt_of_valuation_lem_36 S.aux_sym_6643 h_step_63 2)
  have h_step_2030 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_425 (algebraMap K F z) 2 a) k -
      (aux_sym_3 D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine lt_of_valuation_lem_78 S.aux_sym_6643 hE _ _ _ _ _ _ _ _
        (eq_of_derivation_lem_378 D S.δ0 a _ hDz) aux_sym_514 ?_ (hmi 0) (aux_sym_7333 0) (h_step_19628 2 1 3)
        (h_step_25391 2) (h_step_47396 _ (S.aux_sym_6643.map_add_le (aux_sym_9763 1 3 2) (aux_sym_9763 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact lt_of_valuation_lem_52 S.aux_sym_6643 h2 (lt_of_valuation_lem_31 S.aux_sym_6643 h_step_63 h_step_49992)
    · exact lt_of_valuation_lem_78 S.aux_sym_6643 hE _ _ _ _ _ _ _ _
        (eq_of_derivation_lem_621 D S.δ0 a _ hDz) hc1 h_step_49992 (hmi 3) (aux_sym_7333 3) (h_step_19628 1 0 2)
        (h_step_32256 1) (h_step_47396 _ (aux_sym_9763 1 0 2)).1
    · refine lt_of_valuation_lem_78 S.aux_sym_6643 hE _ _ _ _ _ _ _ _
        (eq_of_derivation_lem_219 D S.δ0 a _ hDz) aux_sym_514 ?_ (hmi 2) (aux_sym_7333 2) (h_step_19628 0 1 3)
        (h_step_25391 0) (h_step_47396 _ (S.aux_sym_6643.map_add_le (aux_sym_9763 1 0 3) (aux_sym_9763 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact lt_of_valuation_lem_31 S.aux_sym_6643 h_step_63 h_step_49992
    · refine lt_of_valuation_lem_78 S.aux_sym_6643 hE _ _ _ _ _ _ _ _
        (eq_of_derivation_lem_47 D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (aux_sym_7333 1) (h_step_19628 3 0 2)
        (h_step_32256 3) (h_step_47396 _ (aux_sym_9763 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact lt_of_valuation_lem_52 S.aux_sym_6643 h2 h_step_49992
  intro s k
  cases s
  · have hc : aux_sym_78 a (algebraMap K F z) (2, false) = aux_sym_425 (algebraMap K F z) 2 a := by
      simp [aux_sym_78, aux_sym_389]
    rw [hc]
    exact h_step_2030 k
  · have hc : aux_sym_78 a (algebraMap K F z) (2, true) = aux_sym_648 (aux_sym_425 (algebraMap K F z) 2 a) := by
      simp [aux_sym_78, aux_sym_389]
    rw [hc, eq_of_derivation_lem_80]
    exact h_step_2030 (k + 2)

theorem aux_lt_lem_954 {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem lt_of_valuation_lem_181 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem aux_lt_lem_926 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem eq_of_derivation_lem_529 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_3 D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem lt_of_valuation_derivation_lem_41 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (aux_sym_8036 : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (aux_sym_6589 : ∀ i, w (b i) = aux_sym_4 w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : aux_sym_2 D w b ≠ 0) :
    w (aux_sym_2142 D δ b + aux_sym_68 D b 1 3 / (b 1 * b 3) * (aux_sym_3 D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < aux_sym_2 D w b ^ 2 := by
  have h1 := aux_sym_8036 1
  have h2' := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have h_step_15702 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have h_step_43565 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
  have hg : aux_sym_246 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), h_step_43565]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← h_step_43565]; unfold aux_sym_246; exact sub_ne_zero.mpr hbe
  have h_step_47408 : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, h_step_43565]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : aux_sym_2142 D δ b + aux_sym_68 D b 1 3 / (b 1 * b 3) * (aux_sym_3 D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (aux_sym_68 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
               (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                 ((b 2 / b 3) ^ 4 - 1)) +
        (aux_sym_68 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (aux_sym_68 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        aux_sym_68 D b 1 3 / (b 1 * b 3) * (aux_sym_68 D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [eq_of_derivation_lem_529]
    unfold aux_sym_2142 symbol lam
    rw [hg, h_step_43565]
    simp only [aux_sym_68, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = h_step_10505
    generalize δ (b 1 / b 3) = aux_sym_1602
    field_simp
    ring
  rw [key]
  have aux_sym_9449 : aux_sym_4 w b ≠ 0 := by rw [← aux_sym_6589 0]; simpa using aux_sym_8036 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, aux_sym_6589, aux_sym_6589, div_self aux_sym_9449]
  have h_step_28211 : w (b 2 / b 3) = 1 := by rw [map_div₀, aux_sym_6589, aux_sym_6589, div_self aux_sym_9449]
  have aux_sym_7039 : ∀ i j : Fin 4, w (aux_sym_68 D b i j / (b i * b j)) ≤ aux_sym_2 D w b := by
    intro i j
    rw [map_div₀, map_mul, aux_sym_6589, aux_sym_6589, ← pow_two, aux_sym_2, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := aux_sym_7039 1 3
  have hC := aux_sym_7039 2 3
  have aux_sym_2416 : w (2 : F) < 1 := h2
  have aux_sym_4648 : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact aux_lt_lem_926 aux_sym_2416 (le_of_lt aux_sym_2416)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, aux_sym_6589 i, aux_sym_6589 3, div_self aux_sym_9449, one_mul] at hm
    rw [map_div₀, aux_sym_6589 i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (aux_sym_4 w b)⁻¹
        ≤ w 2 * aux_sym_4 w b * (aux_sym_4 w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ aux_sym_9449 _
  have h_step_55665 : aux_sym_2 D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((aux_sym_68 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ aux_sym_2 D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (aux_sym_68 D b 1 3 / (b 1 * b 3) * (aux_sym_68 D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ aux_sym_2 D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, h_step_28211, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (aux_sym_9300 K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt aux_sym_4648 ?_))
    · rw [map_mul]
      refine aux_lt_lem_926 aux_sym_2416 (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, h_step_28211, one_pow, map_one, max_self]
    · exact lt_of_valuation_lem_181 w _ h_step_28211 hB 8
  have h_step_48140 : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, h_step_28211, one_pow, mul_one]
    exact aux_lt_lem_926 aux_sym_4648 (le_trans (he 2) (le_of_lt aux_sym_2416))
  have h_step_53135 : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact aux_lt_lem_926 aux_sym_4648 (le_trans (he 1) (le_of_lt aux_sym_2416))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact aux_lt_lem_954 hP1 hR1 h_step_55665
  · rw [map_mul]
    exact aux_lt_lem_954 hP1 (lt_of_valuation_lem_181 w _ h_step_28211 hB 4) h_step_55665
  · rw [map_mul]; exact aux_lt_lem_954 hP1 h_step_48140 h_step_55665
  · rw [map_mul]; exact aux_lt_lem_954 hP2 h_step_53135 h_step_55665

theorem le_of_valuation_derivation_lem_57 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : aux_sym_4 v b ≠ 0)
    (i j : Fin 4) : v (aux_sym_68 D b i j) ≤ aux_sym_2 D v b * aux_sym_4 v b ^ 2 := by
  rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem of_derivation_lem_177 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D b (δ ∘ b) k - aux_sym_14 D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          aux_sym_68 D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          aux_sym_68 D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          aux_sym_68 D b (k.succAbove 0) (k.succAbove 1) := by
  simp [aux_sym_14, Matrix.det_fin_three, aux_sym_68]
  ring

theorem aux_lem_30346 {F : Type} [Field F] (B l aux_sym_8407 aux_sym_5404 x1 aux_sym_9368 aux_sym_2778 y2 φ aux_sym_3888 h_step_44952 : F)
    (hB : B ≠ 0) (h1 : aux_sym_8407 ≠ 0) (h3 : aux_sym_5404 ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * h_step_44952 - aux_sym_2778 * aux_sym_3888) / (B / aux_sym_5404 ^ 8 * (aux_sym_8407 / aux_sym_5404))) / (2 * aux_sym_8407 ^ 4 * aux_sym_5404 ^ 4) -
      B * l * ((aux_sym_9368 * h_step_44952 - y2 * aux_sym_3888) / (B / aux_sym_5404 ^ 8 * (aux_sym_8407 / aux_sym_5404))) / (2 * aux_sym_8407 ^ 4 * aux_sym_5404 ^ 4) =
      l * ((x1 - aux_sym_9368 - φ * aux_sym_3888) * h_step_44952 - (aux_sym_2778 - y2 - φ * h_step_44952) * aux_sym_3888) * aux_sym_5404 ^ 5 / (2 * aux_sym_8407 ^ 5) := by
  field_simp
  ring

theorem eq_of_derivation_lem_351 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = aux_sym_68 D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, aux_sym_68]
  field_simp

theorem eq_of_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (aux_sym_246 b / b 3 ^ 8) = 8 * (b 0 ^ 7 * aux_sym_68 D b 3 0 - b 1 ^ 7 * aux_sym_68 D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [aux_sym_246, Derivation.leibniz_pow, aux_sym_68]
  field_simp
  ring

theorem lt_of_valuation_lem_170 {F : Type} [Field F] (v : Valuation F Γ) (h_step_37178 aux_sym_2954 aux_sym_3888 h_step_44952 : F)
    (t e aux_sym_9160 aux_sym_1876 : Γ) (ht : 0 < t) (he : 0 < e) (hG : v h_step_37178 ≤ t * aux_sym_1876) (hH : v aux_sym_2954 ≤ t)
    (h_step_39596 : v h_step_44952 ≤ e) (h_step_21523 : v aux_sym_3888 ≤ aux_sym_9160 * e) (h_step_47354 : aux_sym_1876 < 1) (h_step_20240 : aux_sym_9160 < 1) :
    v (h_step_37178 * h_step_44952 - aux_sym_2954 * aux_sym_3888) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v h_step_37178 * v h_step_44952 ≤ t * aux_sym_1876 * e := mul_le_mul' hG h_step_39596
      _ = aux_sym_1876 * (t * e) := by rw [mul_comm t aux_sym_1876, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte h_step_47354
  · calc v aux_sym_2954 * v aux_sym_3888 ≤ t * (aux_sym_9160 * e) := mul_le_mul' hH h_step_21523
      _ = aux_sym_9160 * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte h_step_20240

theorem lt_of_derivation_lem_112 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (aux_sym_8036 : ∀ i, b i ≠ 0)
    (aux_sym_6589 : ∀ i, S.aux_sym_6643 (b i) = aux_sym_4 S.aux_sym_6643 b) (hep : aux_sym_2 D S.aux_sym_6643 b ≠ 0) (hnb : aux_sym_5 S.aux_sym_6643 b < 1) :
    (∀ k, S.aux_sym_6643 (aux_sym_3 D (S.δ d) b k - aux_sym_3 D S.δ0 b k) < aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 3) ∧
    S.aux_sym_6643 (aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b) < aux_sym_2 D S.aux_sym_6643 b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have hn : aux_sym_4 S.aux_sym_6643 b ≠ 0 := by rw [← aux_sym_6589 0]; simpa using aux_sym_8036 0
  have hnpos : 0 < aux_sym_4 S.aux_sym_6643 b := zero_lt_iff.mpr hn
  have h_step_31376 : 0 < aux_sym_2 D S.aux_sym_6643 b := zero_lt_iff.mpr hep
  have aux_sym_7039 := le_of_valuation_derivation_lem_57 D S.aux_sym_6643 b hn
  constructor
  · intro k
    have e : aux_sym_3 D (S.δ d) b k - aux_sym_3 D S.δ0 b k =
        4 * (aux_sym_14 D b (S.δ d ∘ b) k - aux_sym_14 D b (S.δ0 ∘ b) k) := by
      simp only [aux_sym_3]; ring
    rw [e, of_derivation_lem_177 D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.aux_sym_6643 ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * aux_sym_68 D b j l) ≤
        S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 b * (aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← aux_sym_6589 i]; exact hE _) (aux_sym_7039 j l)
    have h4 : S.aux_sym_6643 (4 : F) = S.aux_sym_6643 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.aux_sym_6643 2 ^ 2 * (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 b * (aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 2)) =
        S.aux_sym_6643 2 ^ 3 * (aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos h_step_31376 (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases h_step_41701 : (2 : F) = 0
    · have z : aux_sym_2142 D (S.δ d) b = 0 ∧ aux_sym_2142 D S.δ0 b = 0 := by simp [aux_sym_2142, h_step_41701]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos h_step_31376 2
    by_cases aux_sym_989 : aux_sym_246 b = 0
    · have z : aux_sym_2142 D (S.δ d) b = 0 ∧ aux_sym_2142 D S.δ0 b = 0 := by simp [aux_sym_2142, aux_sym_989]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos h_step_31376 2
    have h1 := aux_sym_8036 1
    have h3 := aux_sym_8036 3
    have key : aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b = _ :=
      aux_lem_30346 (aux_sym_246 b) (lam D b) (b 1) (b 3) (S.δ d (aux_sym_246 b / b 3 ^ 8))
        (S.δ0 (aux_sym_246 b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (aux_sym_246 b / b 3 ^ 8)) (D (b 1 / b 3)) aux_sym_989 h1 h3 h_step_41701
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, aux_sym_6589 1, aux_sym_6589 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have h_step_22430 : 0 < S.aux_sym_6643 (2 : F) := zero_lt_iff.mpr (by simpa using h_step_41701)
    rw [div_lt_iff₀ h_step_22430]
    have aux_sym_6910 : S.aux_sym_6643 (lam D b) ≤ aux_sym_2 D S.aux_sym_6643 b := by
      rw [lam, map_div₀, map_mul, aux_sym_6589 1, aux_sym_6589 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact aux_sym_7039 3 1
    have hH : S.aux_sym_6643 (b 1 / b 3) = 1 := by
      rw [map_div₀, aux_sym_6589 1, aux_sym_6589 3, div_self hn]
    have hG : S.aux_sym_6643 (aux_sym_246 b / b 3 ^ 8) = aux_sym_5 S.aux_sym_6643 b := by
      rw [map_div₀, map_pow, aux_sym_6589 3, aux_sym_5]
    have h_step_39596 : S.aux_sym_6643 (D (b 1 / b 3)) ≤ aux_sym_2 D S.aux_sym_6643 b := by
      rw [eq_of_derivation_lem_351 D b h3, map_div₀, map_pow, aux_sym_6589 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact aux_sym_7039 3 1
    have h_step_21241 : S.aux_sym_6643 (8 : F) = S.aux_sym_6643 2 ^ 3 := by rw [← map_pow]; norm_num
    have h_step_21523 : S.aux_sym_6643 (D (aux_sym_246 b / b 3 ^ 8)) ≤ S.aux_sym_6643 2 ^ 3 * aux_sym_2 D S.aux_sym_6643 b := by
      rw [eq_of_derivation_lem_9 D b h3, map_div₀, map_mul, h_step_21241, map_pow, aux_sym_6589 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.aux_sym_6643 (b i ^ 7 * aux_sym_68 D b 3 j) ≤ aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, aux_sym_6589 i]
        calc aux_sym_4 S.aux_sym_6643 b ^ 7 * S.aux_sym_6643 (aux_sym_68 D b 3 j) ≤ aux_sym_4 S.aux_sym_6643 b ^ 7 * (aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 2) :=
              mul_le_mul' le_rfl (aux_sym_7039 3 j)
          _ = aux_sym_2 D S.aux_sym_6643 b * aux_sym_4 S.aux_sym_6643 b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := lt_of_valuation_lem_170 S.aux_sym_6643
      (S.δ d (aux_sym_246 b / b 3 ^ 8) - S.δ0 (aux_sym_246 b / b 3 ^ 8) - φ * D (aux_sym_246 b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (aux_sym_246 b / b 3 ^ 8)) (D (b 1 / b 3)) (S.aux_sym_6643 2) (aux_sym_2 D S.aux_sym_6643 b) (S.aux_sym_6643 2 ^ 3)
      (aux_sym_5 S.aux_sym_6643 b) h_step_22430 h_step_31376 (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      h_step_39596 h_step_21523 hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.aux_sym_6643 (lam D b) * S.aux_sym_6643 _ ≤ aux_sym_2 D S.aux_sym_6643 b * S.aux_sym_6643 _ := mul_le_mul' aux_sym_6910 le_rfl
      _ < aux_sym_2 D S.aux_sym_6643 b * (S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 b) := mul_lt_mul_of_pos_left hY h_step_31376
      _ = aux_sym_2 D S.aux_sym_6643 b ^ 2 * S.aux_sym_6643 2 := by rw [sq]; ac_rfl

theorem aux_lt_lem_710 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem aux_sym_7469 {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem of_valuation_derivation_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (aux_sym_6589 : ∀ i, w (b i) = n) (hbe : w (aux_sym_246 b) < n ^ 8)
    (aux_sym_3145 : w (aux_sym_68 D b 0 1) < e * n ^ 2) (h23 : w (aux_sym_68 D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (aux_sym_3 D δ b k) < e * n ^ 3) (hep : aux_sym_2 D w b = e) : aux_sym_644 D w δ b := by
  have hA : aux_sym_4 w b = n := eq_of_valuation_lem_12 w b n aux_sym_6589
  have hA' : aux_sym_4 w (aux_sym_648 b) = n :=
    eq_of_valuation_lem_12 w _ n (fun i => by fin_cases i <;> simp [aux_sym_648, aux_sym_6589])
  have hem : aux_sym w b = 1 := by
    unfold aux_sym; rw [aux_sym_6589, aux_sym_6589, hA, max_self, div_self hn]
  have h_step_7172 : aux_sym w (aux_sym_648 b) = 1 := by
    unfold aux_sym; rw [hA']; simp [aux_sym_648, aux_sym_6589, div_self hn]
  unfold aux_sym_644
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨h_step_7172, ?_, ?_, ?_⟩
  · unfold aux_sym_5; rw [hA]
    exact aux_lt_lem_710 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold aux_sym_6; rw [hA, hep]
    exact aux_lt_lem_710 (pow_ne_zero _ hn) (max_lt aux_sym_3145 h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (aux_sym_6281 D w δ b)
    rw [hep]; unfold aux_sym_9735; rw [hk]; unfold aux_sym_6281; rw [hA]
    exact aux_lt_lem_710 (pow_ne_zero _ hn) (hm k)


theorem eq_of_derivation_alg_hom_lem_24 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hN : S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) < aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) q) k - aux_sym_3 D S.δ0 a 0) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3)
    (hM2 : ∀ s k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) (2, s)) k - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * (aux_sym_68 D a 1 3 / (a 1 * a 3)))) <
      aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3) :
    S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a := by
  have aux_sym_8036 := hs.ne
  have aux_sym_6589 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := aux_sym_4 S.aux_sym_6643 a with h_step_51294
  set e := aux_sym_2 D S.aux_sym_6643 a with h_step_49467
  set ζ := algebraMap K F z with h_step_20530
  have hn : n ≠ 0 := by rw [← aux_sym_6589 0]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.aux_sym_6643 ζ = 1 := alg_hom_eq_of_valuation_lem_13 _ z hz
  have h_step_19052 : D ζ = 0 := D.map_algebraMap z
  have h_step_40277 : ζ ^ 8 = -1 := by rw [h_step_20530, ← map_pow, hz, map_neg, map_one]
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have h_step_21241 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with h_step_6068
  have aux_sym_7039 : ∀ i j, aux_sym_68 D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [h_step_6068, aux_sym_68]; field_simp [aux_sym_8036 i, aux_sym_8036 j]
  have hX : ∀ i j, aux_sym_68 D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [aux_sym_7039, mul_div_cancel_right₀ _ (mul_ne_zero (aux_sym_8036 i) (aux_sym_8036 j))]
  have h_step_8522 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) = S.aux_sym_6643 (l j - l i) * n ^ 2 := by
    intro i j; rw [aux_sym_7039, map_mul, map_mul, aux_sym_6589, aux_sym_6589, ← pow_two]
  have hle : ∀ i j, S.aux_sym_6643 (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.aux_sym_6643 (aux_sym_68 D a i j) / n ^ 2 ≤ e := by
      rw [h_step_49467, aux_sym_2]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [h_step_8522, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.aux_sym_6643 (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, aux_sym_6589]
  have hdiff : ∀ i j, S.aux_sym_6643 (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.aux_sym_6643 (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, aux_sym_6589, aux_sym_6589, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.aux_sym_6643 (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.aux_sym_6643 (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.aux_sym_6643 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [h_step_6068]; field_simp [aux_sym_8036 i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ h_step_21241
    linear_combination h
  have aux_sym_6736 : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have aux_sym_7689 : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have aux_sym_4211 : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.aux_sym_6643 (a 0 ^ 8 * x) < n ^ 8 * e → S.aux_sym_6643 x < e := by
    intro x h; rw [map_mul, hu] at h; exact aux_sym_7469 h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.aux_sym_6643 (x / a 0 ^ 3) < e → S.aux_sym_6643 x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [aux_sym_8036 0], map_mul, map_pow, aux_sym_6589]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have h_step_27913 : S.aux_sym_6643 (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a ζ q) k) < e * n ^ 3 := by
    intro h_step_13391 q hq k
    rw [show aux_sym_3 D S.δ0 (aux_sym_78 a ζ q) k =
      (aux_sym_3 D S.δ0 (aux_sym_78 a ζ q) k - aux_sym_3 D S.δ0 a 0) + aux_sym_3 D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ h_step_13391)
  have h_step_1372 : S.aux_sym_6643 ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.aux_sym_6643 (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : aux_sym_78 a ζ (0, false) = a := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
  have hc1 : aux_sym_78 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
  have aux_sym_514 : aux_sym_78 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have h_step_9230 : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := h_step_27913 (h_step_1372 (by
      rw [map_mul, pow_two]
      calc _ ≤ S.aux_sym_6643 (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA h_step_9230))
    have h_step_34910 : S.aux_sym_6643 (l 2 - l 0) < e := by
      apply hcan; rw [aux_sym_7689]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.aux_sym_6643 (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) h_step_9230
    refine ho.1 ⟨(1, false), of_valuation_derivation_lem_80 D S.aux_sym_6643 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (alg_hom_eq_of_valuation_derivation_lem_4 D S.aux_sym_6643 a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [aux_sym_6589]
    · rw [hc1]; simpa [aux_sym_246] using hdiff 0 2
    · rw [hc1, show aux_sym_68 D ![a 0, a 2, a 1, a 3] 0 1 = aux_sym_68 D a 0 2 by simp [aux_sym_68], h_step_8522]
      exact mul_lt_mul_of_pos_right h_step_34910 (hnp 2)
    · rw [hc1, show aux_sym_68 D ![a 0, a 2, a 1, a 3] 2 3 = aux_sym_68 D a 1 3 by simp [aux_sym_68], h_step_8522]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have h_step_9230 : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := h_step_27913 (h_step_1372 (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.aux_sym_6643 (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC h_step_9230))
    have h_step_28091 : S.aux_sym_6643 (l 1 - l 0) < e := by
      apply hcan; rw [aux_sym_6736]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.aux_sym_6643 (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) h_step_9230
    refine ho.1 ⟨(0, false), of_valuation_derivation_lem_80 D S.aux_sym_6643 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (alg_hom_eq_of_valuation_derivation_lem_4 D S.aux_sym_6643 a z hzu (0, false)).2⟩
    · rw [hc0]; exact aux_sym_6589
    · rw [hc0]; simpa [aux_sym_246] using hdiff 0 1
    · rw [hc0, h_step_8522]; exact mul_lt_mul_of_pos_right h_step_28091 (hnp 2)
    · rw [hc0, h_step_8522]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have h_step_9230 : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.aux_sym_6643 (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have h_step_41962 : S.aux_sym_6643 (l 3 - l 0) < e := by
      apply hcan; rw [aux_sym_4211]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.aux_sym_6643 (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) h_step_9230
    set N := aux_sym_3 D S.δ0 a 0 / a 0 ^ 3 with h_step_11421
    set A := l 3 - l 1 with h_step_49589
    set C := l 3 - l 2 with h_step_18410
    have aux_sym_8200 : S.aux_sym_6643 ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [h_step_49589, h_step_18410]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.aux_sym_6643 (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC h_step_9230
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.aux_sym_6643 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos h_step_9230 h_step_9230)
          _ = e * e := one_mul _
    have h_step_35558 : S.aux_sym_6643 (N + A) < e := by
      refine lt_of_not_ge fun aux_sym_1561 => ?_
      have h_step_22664 : S.aux_sym_6643 (N - A - (N + A)) < S.aux_sym_6643 (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.aux_sym_6643 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 h_step_9230
          _ = e := one_mul _
          _ ≤ _ := aux_sym_1561
      rw [map_mul, Valuation.map_eq_of_sub_lt _ h_step_22664, ← pow_two] at aux_sym_8200
      exact absurd aux_sym_8200 (not_lt.mpr (pow_le_pow_left' aux_sym_1561 2))
    have hm0 : S.aux_sym_6643 (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [h_step_11421]; field_simp [aux_sym_8036 0]]
      exact h_step_35558
    refine ho.1 ⟨(2, false), of_valuation_derivation_lem_80 D S.aux_sym_6643 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (alg_hom_eq_of_valuation_derivation_lem_4 D S.aux_sym_6643 a z hzu (2, false)).2⟩
    · rw [aux_sym_514]; intro i; fin_cases i <;> simp [aux_sym_6589, hzu]
    · rw [aux_sym_514]; simpa [aux_sym_246, mul_pow, h_step_40277] using hsum 0 3
    · rw [aux_sym_514, show aux_sym_68 D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * aux_sym_68 D a 0 3 by
        simp [aux_sym_68, h_step_19052]; ring, map_mul, hzu, one_mul, h_step_8522]
      exact mul_lt_mul_of_pos_right h_step_41962 (hnp 2)
    · rw [aux_sym_514, show aux_sym_68 D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * aux_sym_68 D a 2 1 by
        simp [aux_sym_68, h_step_19052]; ring, map_mul, hzu, one_mul, h_step_8522]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show aux_sym_3 D S.δ0 (aux_sym_78 a ζ (2, false)) k = (aux_sym_3 D S.δ0 (aux_sym_78 a ζ (2, false)) k -
        (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A)) + (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem of_derivation_lem_212 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : aux_sym_9970 D a) :
    a 0 ^ 8 * (aux_sym_68 D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (aux_sym_68 D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (aux_sym_68 D a 2 3 / (a 2 * a 3)) := by
  have h_step_21241 : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h_step_21241
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold aux_sym_68
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem eq_of_derivation_alg_hom_lem_26 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a) :
    ∀ d, aux_sym_2 D (S.w d) a = max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a := eq_of_derivation_lem_666 S a hO d
  have aux_sym_6804 : aux_sym_4 (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have h_step_22137 : 0 < aux_sym_4 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 aux_sym_6804)
  have hL : ∀ i, S.w d (aux_sym_68 D a i 3 / (a i * a 3)) ≤
      max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (aux_sym_68 D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (of_derivation_lem_212 D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ h_step_22137
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : aux_sym_68 D a 3 3 = 0 := by unfold aux_sym_68; ring
      simp [this]
  have aux_sym_7039 : ∀ i j, S.w d (aux_sym_68 D a i j) =
      S.w d (aux_sym_68 D a i 3 / (a i * a 3) - aux_sym_68 D a j 3 / (a j * a 3)) * aux_sym_4 (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : aux_sym_68 D a i j = (aux_sym_68 D a i 3 / (a i * a 3) - aux_sym_68 D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold aux_sym_68
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have h_step_32283 : aux_sym_68 D a 3 3 / (a 3 * a 3) = 0 := by unfold aux_sym_68; simp
  unfold aux_sym_2
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2)) =
      max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))) *
        aux_sym_4 (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [aux_sym_7039]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [aux_sym_7039, h_step_32283, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [aux_sym_7039, h_step_32283, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 aux_sym_6804)]

theorem lt_of_valuation_lem_138 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (aux_sym_6589 : ∀ i, v (a i) = aux_sym_4 v a) (aux_sym_3145 : v (a 0 - a 1) < aux_sym_4 v a) : aux_sym_5 v a < 1 := by
  have hpos : 0 < aux_sym_4 v a := lt_of_le_of_lt zero_le aux_sym_3145
  have e : aux_sym_246 a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold aux_sym_246; ring
  have h1 : v (a 0 + a 1) ≤ aux_sym_4 v a := v.map_add_le (le_of_eq (aux_sym_6589 0)) (le_of_eq (aux_sym_6589 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ aux_sym_4 v a ^ 2 :=
    v.map_add_le (by rw [map_pow, aux_sym_6589]) (by rw [map_pow, aux_sym_6589])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ aux_sym_4 v a ^ 4 :=
    v.map_add_le (by rw [map_pow, aux_sym_6589]) (by rw [map_pow, aux_sym_6589])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ aux_sym_4 v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ aux_sym_4 v a * aux_sym_4 v a ^ 2 * aux_sym_4 v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = aux_sym_4 v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (aux_sym_246 a) < aux_sym_4 v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * aux_sym_4 v a ^ 7 := mul_le_mul' le_rfl hr
      _ < aux_sym_4 v a * aux_sym_4 v a ^ 7 := mul_lt_mul_of_pos_right aux_sym_3145 (pow_pos hpos 7)
      _ = aux_sym_4 v a ^ 8 := (pow_succ' _ 7).symm
  unfold aux_sym_5
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem le_of_valuation_derivation_lem_67 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (aux_sym_6589 : ∀ i, v (a i) = aux_sym_4 v a)
    (i j : Fin 4) : v (aux_sym_68 D a i j / (a i * a j)) ≤ aux_sym_2 D v a := by
  rw [map_div₀, map_mul, aux_sym_6589, aux_sym_6589, ← pow_two, aux_sym_2, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem alg_hom_le_of_derivation_lem_22 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) → S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 1 3 / (a 1 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 ∧ S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 2 3 / (a 2 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  intro d hR
  have h_step_6769 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := eq_of_derivation_lem_666 S a hO d
  have hle : aux_sym_2 D (S.w d) a ≤ aux_sym_2 D S.aux_sym_6643 a ∧ aux_sym_9735 D (S.w d) (S.δ d) a ≤ aux_sym_2 D S.aux_sym_6643 a := by
    have h1 := ht.1.2.2.2 d
    unfold aux_sym_5675 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
  have hg0 : S.aux_sym_6643 (aux_sym_68 D a q.1 q.2 / (a q.1 * a q.2)) = aux_sym_2 D S.aux_sym_6643 a := by
    rw [map_div₀, map_mul, h_step_6769, h_step_6769, ← pow_two, aux_sym_2]
    exact congrArg (· / aux_sym_4 S.aux_sym_6643 a ^ 2) hq.symm
  have hY : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < aux_sym_4 S.aux_sym_6643 a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := lt_of_valuation_lem_138 S.aux_sym_6643 a h_step_6769 (hO 0 1)
  have hF := (lt_of_derivation_lem_112 S d a hs.ne h_step_6769 hY hnb).1 0
  have h_step_4308 : S.aux_sym_6643 ((aux_sym_3 D (S.δ d) a 0 - aux_sym_3 D S.δ0 a 0) / a 0 ^ 3) < aux_sym_2 D S.aux_sym_6643 a := by
    rw [map_div₀, map_pow, h_step_6769]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((aux_sym_3 D (S.δ d) a 0 - aux_sym_3 D S.δ0 a 0) / a 0 ^ 3) ≤ aux_sym_2 D S.aux_sym_6643 a := by
    by_cases hz : (aux_sym_3 D (S.δ d) a 0 - aux_sym_3 D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply aux_lt_lem_715 hY
    rw [S.size]
    apply aux_lt_lem_916 (by simpa using hz) hY
      (by rw [← hg0, S.aux_sym_4058, S.aux_sym_4058]) h_step_4308
  have hm1 : S.w d (aux_sym_3 D (S.δ d) a 0 / a 0 ^ 3) ≤ aux_sym_2 D S.aux_sym_6643 a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := aux_sym_6281 D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ≤ aux_sym_2 D S.aux_sym_6643 a := by
    have e : aux_sym_3 D S.δ0 a 0 / a 0 ^ 3 = aux_sym_3 D (S.δ d) a 0 / a 0 ^ 3 -
        (aux_sym_3 D (S.δ d) a 0 - aux_sym_3 D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ aux_sym_2 D S.aux_sym_6643 a →
      S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (le_of_valuation_derivation_lem_67 D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (le_of_valuation_derivation_lem_67 D (S.w d) a htop 2 3) hle.1)⟩

theorem lt_of_derivation_lem_35 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (g h : F) (Y : Γ) (hY : S.aux_sym_6643 h = Y)
    (hgh : S.aux_sym_6643 g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.aux_sym_6643 h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply aux_lt_lem_715 hh
  rw [S.size]
  exact aux_lt_lem_916 (by simpa using hg) hh (by rw [S.aux_sym_4058, S.aux_sym_4058]) hgh

theorem le_of_valuation_lem_177 {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem alg_hom_eq_of_valuation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (aux_sym_78 a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, hz, ht]

theorem aux_eq_lem_8115 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, aux_sym_78 a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · cases s <;> fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · exact absurd rfl hq

theorem alg_hom_le_of_valuation_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (aux_sym_68 D a 2 3 / (a 2 * a 3)) ≤ aux_sym_6 D v (aux_sym_78 a (algebraMap K F z) q) ∧
      (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) 1 3 /
               (aux_sym_78 a (algebraMap K F z) q 1 * aux_sym_78 a (algebraMap K F z) q 3) =
               aux_sym_68 D a 1 3 / (a 1 * a 3) ∨
        aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) 1 3 /
          (aux_sym_78 a (algebraMap K F z) q 1 * aux_sym_78 a (algebraMap K F z) q 3) =
          -(aux_sym_68 D a 1 3 / (a 1 * a 3)))) ∨
    (v (aux_sym_68 D a 1 3 / (a 1 * a 3)) ≤ aux_sym_6 D v (aux_sym_78 a (algebraMap K F z) q) ∧
      (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) 1 3 /
               (aux_sym_78 a (algebraMap K F z) q 1 * aux_sym_78 a (algebraMap K F z) q 3) =
               aux_sym_68 D a 2 3 / (a 2 * a 3) ∨
        aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) 1 3 /
          (aux_sym_78 a (algebraMap K F z) q 1 * aux_sym_78 a (algebraMap K F z) q 3) =
          -(aux_sym_68 D a 2 3 / (a 2 * a 3)))) := by
  have aux_sym_1561 := alg_hom_le_of_valuation_derivation_lem_10 D v a z t hz ht q
  have e : ∀ i j, v (aux_sym_68 D a i j / (a i * a j)) = v (aux_sym_68 D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using aux_sym_1561, ?_⟩
    cases s
    · left; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68]
    · right; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68]; ring
  · right
    refine ⟨by rw [e]; simpa using aux_sym_1561, ?_⟩
    cases s
    · left; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68]
    · right; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68]; ring
  · exact absurd rfl hq

theorem aux_lem_6508 {F : Type} [Field F] (la m m0 a0 c1 c2 aux_sym_10146 : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : aux_sym_10146 ≠ 0) :
    la * (m / (c1 * c2 * aux_sym_10146)) * (c2 ^ 8 / (c1 ^ 4 * aux_sym_10146 ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / aux_sym_10146) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / aux_sym_10146)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / aux_sym_10146) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / aux_sym_10146)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem alg_hom_le_of_derivation_lem_24 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hN : S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) < aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) q) k - aux_sym_3 D S.δ0 a 0) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a)
    (hE : ∀ d, aux_sym_2 D (S.w d) a = max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) → S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 1 3 / (a 1 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 ∧ S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 2 3 / (a 2 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  intro d q hq hR
  have h_step_6769 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := eq_of_derivation_lem_666 S a hO d
  have hu0 := alg_hom_eq_of_valuation_lem_13 S.aux_sym_6643 z hz
  have hud := alg_hom_eq_of_valuation_lem_13 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_step_41701 : S.w d (2 : F) = 0
    · rw [h_step_41701]; exact zero_lt_one
    have h0 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
    have h_step_21213 : (2 : F) ≠ 0 := fun h => h_step_41701 (by rw [h, map_zero])
    apply aux_lt_lem_715 one_ne_zero
    rw [S.size]
    have := aux_lt_lem_916 (γ := S.aux_sym_6643 (2 : F)) (γ' := S.aux_sym_6643 1) (by simpa using h_step_21213)
      (by simp) (by rw [S.aux_sym_4058, S.aux_sym_4058]) (by simpa using h0)
    simpa using this
  have h_step_41701 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_24240 := h_step_24630 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have aux_sym_9871 := alg_hom_le_of_valuation_derivation_lem_17 D (S.w d) a z (aux_sym_4 (S.w d) a) hud htd q hq
  have h_step_1308 := aux_eq_lem_8115 a (algebraMap K F z) q hq
  have hc0 := alg_hom_eq_of_valuation_lem_29 S.aux_sym_6643 a z (aux_sym_4 S.aux_sym_6643 a) hu0 h_step_6769 q
  have hcd := alg_hom_eq_of_valuation_lem_29 (S.w d) a z (aux_sym_4 (S.w d) a) hud htd q
  have h_step_54753 := (alg_hom_eq_of_valuation_derivation_lem_4 D (S.w d) a z hud q).2
  have h_step_20981 := (alg_hom_eq_of_valuation_derivation_lem_4 D S.aux_sym_6643 a z hu0 q).2
  have aux_sym_7333 := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := aux_sym_78 a ζ q with h_step_9736
  set t0 := aux_sym_4 S.aux_sym_6643 a with aux_sym_9449
  set t := aux_sym_4 (S.w d) a with h_step_36891
  set e0 := aux_sym_2 D S.aux_sym_6643 a with he0
  set A := aux_sym_68 D a 1 3 / (a 1 * a 3) with hA
  set C := aux_sym_68 D a 2 3 / (a 2 * a 3) with h_step_29206
  set N := aux_sym_3 D S.δ0 a 0 / a 0 ^ 3 with h_step_50861
  have aux_sym_9897 : aux_sym_9970 D c := h_step_24240.1
  have h_step_53348 : aux_sym_4 S.aux_sym_6643 c = t0 := eq_of_valuation_lem_12 _ _ _ hc0
  have h_step_19744 : aux_sym_4 (S.w d) c = t := eq_of_valuation_lem_12 _ _ _ hcd
  have h_step_22764 : t0 ≠ 0 := by rw [← h_step_6769 0]; simpa using hs.ne 0
  have h_step_12114 : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have h_step_20478 : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : aux_sym_2658 D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (h_step_24240.2 hR).1]; exact hxb
  have hR' := hR
  unfold aux_sym_644 at hR'
  rw [if_neg (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : aux_sym (S.w d) c = 1 := by
    unfold aux_sym; rw [hcd, hcd, max_self, h_step_19744]; exact div_self h_step_12114
  have h_step_38268 : (aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2 ≤ aux_sym_2658 D (S.w d) (S.δ d) c := by
    unfold aux_sym_2658; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_6724 : S.w d (aux_sym_2142 D (S.δ d) c) ^ 2 ≤ aux_sym_2658 D (S.w d) (S.δ d) c := by
    unfold aux_sym_2658
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have h_step_13426 : aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans h_step_38268 hzb)
  have h_step_11819 : S.w d (aux_sym_2142 D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans h_step_6724 hzb)
  have h_step_45864 : aux_sym_2 D (S.w d) c = max (S.w d A) (S.w d C) := by rw [h_step_54753]; exact hE d
  have hY : S.aux_sym_6643 (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := aux_sym_68 D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, h_step_43576, h_step_16660⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ aux_sym_6 D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases aux_sym_9871 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have h_step_17208 : S.aux_sym_6643 Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have h_step_16797 : S.aux_sym_6643 la = e0 := by
    rcases h_step_16660 with h | h <;> rw [h]
    · exact h_step_17208
    · rw [Valuation.map_neg]; exact h_step_17208
  have h_step_31482 : S.w d la = S.w d Q := by
    rcases h_step_16660 with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt h_step_43576 hnn
    rw [h_step_45864, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have h_step_45674 : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' h_step_43576 ?_) h_step_13426
    rw [h_step_45864, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have h_step_3918 := lt_of_derivation_lem_35 S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_step_3918) ?_)
    rw [hAC]; exact h_step_45674
  have hdiff : ∀ j k, S.aux_sym_6643 (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := h_step_1308 j
    obtain ⟨k', hk⟩ := h_step_1308 k
    rw [hj, hk]; exact hO j' k'
  have aux_sym_10642 : ∀ i, S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 c := fun i => by rw [h_step_53348, hc0]
  have h_step_48511 : aux_sym_2 D S.aux_sym_6643 c ≠ 0 := by rw [h_step_20981]; exact h_step_20478
  have h_step_10407 : S.aux_sym_6643 (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (aux_sym_9897.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr h_step_22764)]
    exact hdiff 2 3
  have h_step_53090 : aux_sym_5 S.aux_sym_6643 c < 1 := by
    unfold aux_sym_5 aux_sym_246
    rw [h_step_53348, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_22764)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.aux_sym_6643 (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ h_step_22764))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := lt_of_valuation_derivation_lem_41 aux_sym_9300 D S.aux_sym_6643 S.δ0 h_step_41701 S.aux_sym_1668 c aux_sym_9897.eq aux_sym_9897.ne aux_sym_9897.off.1 aux_sym_10642 h_step_10407
    h_step_48511
  have hDF := (lt_of_derivation_lem_112 S d c aux_sym_9897.ne aux_sym_10642 h_step_48511 h_step_53090).2
  rw [h_step_20981] at hDE hDF
  set aux_sym_8380 := la * (aux_sym_3 D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with aux_sym_4786
  have hg2 : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) c + aux_sym_8380) < e0 ^ 2 := by
    have e : aux_sym_2142 D (S.δ d) c + aux_sym_8380 =
        (aux_sym_2142 D (S.δ d) c - aux_sym_2142 D S.δ0 c) + (aux_sym_2142 D S.δ0 c + aux_sym_8380) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have h_step_43698 : S.w d aux_sym_8380 ≤ e0 ^ 2 := by
    have h_step_3168 := lt_of_derivation_lem_35 S _ (A * A) _ hY hg2 d
    have e : aux_sym_8380 = (aux_sym_2142 D (S.δ d) c + aux_sym_8380) - aux_sym_2142 D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_step_3168) h_step_11819)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((aux_sym_3 D S.δ0 c 0 - aux_sym_3 D S.δ0 a 0) / a 0 ^ 3) with h_step_41183
  have h_step_14318 : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs aux_sym_10975
    simp only [hU, map_mul, map_pow, map_div₀, hcs, aux_sym_10975, div_self hs0, one_pow, mul_one]
  have key : aux_sym_8380 = la * U * N + E :=
    aux_lem_6508 la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (aux_sym_9897.ne 1) (aux_sym_9897.ne 2) (aux_sym_9897.ne 3)
  have h_step_4308 : S.aux_sym_6643 E < e0 ^ 2 := by
    rw [h_step_41183, map_mul, map_mul, h_step_14318 S.aux_sym_6643 t0 h_step_22764 hc0 (h_step_6769 0), mul_one, h_step_16797, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr h_step_20478)
    rw [map_div₀, map_pow, h_step_6769 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_22764))]
    exact aux_sym_7333
  have h_step_17581 : S.w d (Q * N) ≤ e0 ^ 2 := by
    have h_step_24047 := lt_of_derivation_lem_35 S E (A * A) _ hY h_step_4308 d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = aux_sym_8380 - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le h_step_43698 (le_of_lt h_step_24047))
    rwa [map_mul, map_mul, h_step_14318 (S.w d) t h_step_12114 hcd (htd 0), mul_one, h_step_31482, ← map_mul] at h
  have hfin := le_of_valuation_lem_177 (S.w d) N P Q (e0 ^ 2) hlt h_step_45674 h_step_17581 hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace IntermediateFieldValuationNs64

theorem le_of_valuation_lem_158 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have h_step_13826 : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h_step_13826)]
  simpa using hm

theorem of_derivation_lem_190 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - aux_sym_3 D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (aux_sym_68 D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (aux_sym_68 D c 3 2 / (c 2 * c 3))) := by
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have aux_sym_10327 : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have h_step_19138 : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have h_step_46467 : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [aux_sym_3, aux_sym_14, symbol, aux_sym_68, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, aux_sym_10327, h_step_19138, h_step_46467, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_382 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = aux_sym_4 w c) (i j : Fin 4) :
    w (aux_sym_68 D c i j / (c j * c i)) ≤ aux_sym_2 D w c := by
  have hle : w (aux_sym_68 D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [aux_sym_2, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem le_of_valuation_derivation_lem_244 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = aux_sym_4 w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - aux_sym_3 D δ c 0) ≤
      w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
  have hA := le_of_valuation_lem_158 w δ hap (c 2) (c 3) (aux_sym_8036 2) (aux_sym_8036 3)
  have hB := le_of_valuation_lem_158 w δ hap (c 1) (c 3) (aux_sym_8036 1) (aux_sym_8036 3)
  have hX1 := le_of_valuation_derivation_lem_382 D w c hc 3 1
  have hX2 := le_of_valuation_derivation_lem_382 D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = aux_sym_4 w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have h_step_21241 : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [of_derivation_lem_190 D δ c aux_sym_8036, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (aux_sym_68 D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (aux_sym_68 D c 3 2 / (c 2 * c 3))) ≤ w 2 * aux_sym_2 D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * aux_sym_4 w c ^ 3 * _ ≤ w 4 * aux_sym_4 w c ^ 3 * (w 2 * aux_sym_2 D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by rw [h_step_21241]; ac_rfl

theorem of_derivation_lem_203 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h_step_21241 : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply h_step_21241
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have h_step_35767 : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero h_step_21241 (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [h_step_35767]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem eq_of_derivation_lem_390 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h_step_21241 : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    aux_sym_2142 D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have hbe : aux_sym_246 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold aux_sym_246
    field_simp
    linear_combination heq
  have aux_sym_6910 : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam aux_sym_68
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := of_derivation_lem_203 D δ h_step_21241 h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← aux_sym_6910] at key
  rw [← key]
  unfold aux_sym_2142
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem le_of_valuation_lem_271 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem le_of_valuation_lem_89 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (le_of_valuation_lem_271 w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem lt_of_valuation_lem_147 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with h_step_5469
  have aux_sym_8526 : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [h_step_5469]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := le_of_valuation_lem_89 w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have h_step_45376 : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have h_step_36220 : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have h_step_15018 : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := h_step_45376
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [aux_sym_8526]
    exact w.map_sub_lt (lt_of_lt_of_le hB h_step_36220) h_step_15018
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem le_of_valuation_lem_11 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have aux_sym_5406 : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set aux_sym_1112 := w 2 with aux_sym_3668
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := aux_sym_5406 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have h_step_22870 : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right h_step_22870 t
  have h_step_25923 : aux_sym_1112 ≤ 1 := h2.le
  have h_step_4836 : w (2 * (B ^ 2 - 1)) ≤ aux_sym_1112 := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 aux_sym_1112
  have h_step_12318 : w 4 ≤ aux_sym_1112 := by
    rw [h4, pow_two]; simpa using mul_le_mul_right h_step_25923 aux_sym_1112
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t aux_sym_1112 with hc | hc
  · have hum : w u ≤ aux_sym_1112 :=
      hu.trans (max_le (hr.trans (max_le h_step_4836 (max_le h_step_12318 (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have aux_sym_9449 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have aux_sym_1982 : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (aux_sym_1112 * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ aux_sym_9449, mul_inv_cancel_right₀ aux_sym_9449] at h'
        exact absurd h' (not_le.mpr hc)
    have aux_sym_1930 : n ≠ 0 := by
      intro h0; rw [h0] at aux_sym_1982
      exact aux_sym_9449 (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm aux_sym_1982 zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans aux_sym_1982
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (h_step_4836.trans hc.le)
        (max_le (h_step_12318.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ aux_sym_1930]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right aux_sym_1982 _

theorem aux_ne_zero_lem_957 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem aux_le_lem_2353 {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem le_of_valuation_lem_199 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem le_of_valuation_derivation_lem_180 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (aux_sym_8036 : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = aux_sym_4 w c) (hb : aux_sym_5 w c < 1) :
    (w (lam D c * aux_sym_3 D δ c 0) / aux_sym_4 w c ^ 3) ^ 2 ≤ max (aux_sym_2658 D w δ c) ((w 2 * aux_sym_2 D w c ^ 2) ^ 2) := by
  have h_step_21241 : (8 : F) ≠ 0 := by
    exact_mod_cast aux_ne_zero_lem_957 (K := K) (F := F) 8 (by norm_num)
  have h_step_41701 : (2 : F) ≠ 0 := by
    exact_mod_cast aux_ne_zero_lem_957 (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (aux_sym_8036 0)
  have aux_sym_3753 : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self aux_sym_6804]
  have hwB : w (c 2 / c 3) = 1 := aux_sym_3753 2 3
  have h_step_37318 : w (c 3 / c 1) = 1 := aux_sym_3753 3 1
  have h_step_26305 : w (c 1 * c 2 * c 3) = aux_sym_4 w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : aux_sym_246 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [aux_sym_246, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (aux_sym_8036 3)]
    linear_combination heq
  have hnb : aux_sym_5 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [aux_sym_5, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 aux_sym_6804),
      mul_one]
  have hem : aux_sym w c = 1 := by rw [aux_sym, hc, hc, max_self, div_self aux_sym_6804]
  have hL : w (lam D c) ≤ aux_sym_2 D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, aux_sym_2, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have aux_sym_10234 : w (aux_sym_2142 D δ c) ^ 2 ≤ aux_sym_2658 D w δ c := by
    rw [aux_sym_2658, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : aux_sym_7 D w c ≤ aux_sym_2658 D w δ c := by
    rw [aux_sym_2658]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : aux_sym_7 D w c =
      aux_sym_2 D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [aux_sym_7, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := lt_of_valuation_lem_147 w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (aux_sym_9300 K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := le_of_valuation_lem_11 w h2 h_step_41701 (c 2 / c 3) _ (aux_sym_2 D w c) hB1 hr
  have hC := eq_of_derivation_lem_390 D δ c h_step_21241 h0 heq aux_sym_8036
  have h_step_12468 := le_of_valuation_derivation_lem_244 D w δ hap c aux_sym_8036 hc
  have hP : w (aux_sym_2142 D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, h_step_37318, one_pow, one_mul]
  have h_step_2030 : (c 2 / c 3) ^ 8 * (lam D c * aux_sym_3 D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - aux_sym_3 D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * aux_sym_3 D δ c 0)) = w (lam D c * aux_sym_3 D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * aux_sym_3 D δ c 0) ≤ max (aux_sym_4 w c ^ 3 * max (w (aux_sym_2142 D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * aux_sym_2 D w c ^ 2))
      (aux_sym_2 D w c * (w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 3)) := by
    rw [← hx, h_step_2030]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, h_step_26305, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL h_step_12468
  have hY : w (lam D c * aux_sym_3 D δ c 0) ≤ aux_sym_4 w c ^ 3 * max (w (aux_sym_2142 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * aux_sym_2 D w c ^ 2)
        (w 2 * aux_sym_2 D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : aux_sym_2 D w c * (w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 3) = aux_sym_4 w c ^ 3 * (w 8 * aux_sym_2 D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (le_of_valuation_lem_199 w h2) _
  refine le_trans (pow_le_pow_left' (aux_le_lem_2353 (pow_ne_zero 3 aux_sym_6804) hY) 2) ?_
  rcases max_choice (w (aux_sym_2142 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * aux_sym_2 D w c ^ 2)
        (w 2 * aux_sym_2 D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans aux_sym_10234 (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * aux_sym_2 D w c ^ 2)
        (w 2 * aux_sym_2 D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem lt_of_derivation_lem_59 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.aux_sym_6643 g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have h_step_33477 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr h_step_33477
  have h_step_21213 : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have aux_sym_4595 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have hgp : S.aux_sym_6643 (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply aux_lt_lem_715 h_step_33477
  rw [S.size]
  have e : Y ^ 2 = S.aux_sym_6643 (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply aux_lt_lem_916 (by simpa using h_step_21213) hgp (by rw [S.aux_sym_4058, S.aux_sym_4058])
  rw [map_mul]
  calc S.aux_sym_6643 2 * S.aux_sym_6643 (g ^ 2) < 1 * S.aux_sym_6643 (g ^ 2) :=
        mul_lt_mul_of_pos_right aux_sym_4595 (zero_lt_iff.mpr hgp)
    _ = S.aux_sym_6643 (g ^ 2) := one_mul _


theorem alg_hom_le_of_derivation_lem_2 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a)
    (hE : ∀ d, aux_sym_2 D (S.w d) a = max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) →
      S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0) ≤
        aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := alg_hom_eq_of_valuation_lem_13 _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_step_41701 : S.w d (2 : F) = 0
    · rw [h_step_41701]; exact zero_lt_one
    have h0 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
    have h_step_21213 : (2 : F) ≠ 0 := fun h => h_step_41701 (by rw [h, map_zero])
    apply aux_lt_lem_715 one_ne_zero
    rw [S.size]
    have := aux_lt_lem_916 (γ := S.aux_sym_6643 (2 : F)) (γ' := S.aux_sym_6643 1) (by simpa using h_step_21213)
      (by simp) (by rw [S.aux_sym_4058, S.aux_sym_4058]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_24240 := h_step_24630 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (h_step_24240.2 hR).1
  have htop := eq_of_derivation_lem_666 S a hO d
  have h_step_8070 : ∀ i, S.w d (aux_sym_78 a (algebraMap K F z) (2, s) i) = aux_sym_4 (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, hζ1, htop]
  have hnc : aux_sym_4 (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) = aux_sym_4 (S.w d) a :=
    eq_of_valuation_lem_12 _ _ _ h_step_8070
  have hDA := alg_hom_eq_of_valuation_derivation_lem_4 D (S.w d) a z hζ1 (2, s)
  have hb : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold aux_sym_644 at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := le_of_valuation_derivation_lem_180 aux_sym_9300 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) h2
    (S.ap d) h_step_24240.1.eq h_step_24240.1.ne (fun i => by rw [h_step_8070, hnc]) hb
  have aux_sym_6910 : S.w d (lam D (aux_sym_78 a (algebraMap K F z) (2, s)) *
      aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0) =
      S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have aux_sym_4691 : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have aux_sym_4153 := hs.ne 1
    have aux_sym_8664 := hs.ne 3
    cases s
    · have e : lam D (aux_sym_78 a (algebraMap K F z) (2, false)) = aux_sym_68 D a 1 3 / (a 1 * a 3) := by
        simp only [lam, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (aux_sym_78 a (algebraMap K F z) (2, true)) = -(aux_sym_68 D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [aux_sym_6910, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * aux_sym_2 D (S.w d) a ^ 2 < aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact lt_of_derivation_lem_59 S d _ _ h_step_20981 hF.1
    · rw [hm]; exact lt_of_derivation_lem_59 S d _ _ h_step_20981 hF.2.1
  have aux_sym_755 : (aux_sym_2 D S.aux_sym_6643 a ^ 2) ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * aux_sym_2 D (S.w d) a ^ 2) ^ 2 ≤ aux_sym_2 D S.aux_sym_6643 a ^ 4 := by
    rw [← aux_sym_755]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0) /
      aux_sym_4 (S.w d) a ^ 3) ^ 2 ≤ (aux_sym_2 D S.aux_sym_6643 a ^ 2) ^ 2 := by
    rw [aux_sym_755]; exact le_trans hF' (max_le hX hsq)
  have aux_sym_969 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have aux_sym_1930 : aux_sym_4 (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0) /
        aux_sym_4 (S.w d) a ^ 3 * aux_sym_4 (S.w d) a ^ 3 := (div_mul_cancel₀ _ aux_sym_1930).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right aux_sym_969 zero_le

theorem aux_eq_lem_3198 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [aux_sym_6360]

theorem aux_eq_lem_4137 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, aux_eq_lem_3198, aux_eq_lem_3198,
    aux_eq_lem_3198, toAdd_mul, ofLex_add, Prod.fst_add]

theorem aux_eq_lem_13474 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : aux_sym_6360 (γ ^ n) = n * aux_sym_6360 γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, aux_eq_lem_3198]
    simp
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_4137 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem eq_of_derivation_lem_771 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    aux_sym_3 D δ b 0 - aux_sym_3 D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * aux_sym_68 D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * aux_sym_68 D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * aux_sym_68 D b 1 2) := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_68, Fin.succAbove]
  ring

theorem alg_hom_lt_of_derivation_lem_5 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a)
    (hE : ∀ d, aux_sym_2 D (S.w d) a = max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0 -
      aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) (2, s)) 0)) < aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.aux_sym_6643 (algebraMap K F z) = 1 := alg_hom_eq_of_valuation_lem_13 _ z hz
  obtain ⟨hnA, hep⟩ := alg_hom_eq_of_valuation_derivation_lem_4 D S.aux_sym_6643 a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_step_6769 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := aux_sym_78 a (algebraMap K F z) (2, s) with hc
  set g := aux_sym_68 D a 1 3 / (a 1 * a 3) with hg
  have h_step_8070 : ∀ i, S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, hu0, h_step_6769]
  have hnz : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← h_step_6769 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.aux_sym_8187 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have h_step_54729 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have aux_sym_7039 : ∀ j k, S.aux_sym_6643 (aux_sym_68 D c j k) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := by
    intro j k
    have h1 : S.aux_sym_6643 (aux_sym_68 D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2)) =
        aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
      rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.aux_sym_6643 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a := by
    intro i
    have := hφ (c i)
    rw [h_step_8070 i] at this
    simpa using this
  have h_step_12338 : ∀ i j k, S.aux_sym_6643 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * aux_sym_68 D c j k) ≤
      S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a * (aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (aux_sym_7039 j k)
  have hdiff : S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) ≤
      S.aux_sym_6643 4 * (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a * (aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2)) := by
    rw [eq_of_derivation_lem_771 D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_step_12338 1 2 3) (h_step_12338 2 1 3)) (h_step_12338 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.aux_sym_6643 y = aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, h_step_6769]
  have hy0 : S.aux_sym_6643 y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ h_step_54729) (pow_ne_zero _ hnz)
  have h_step_21241 : S.aux_sym_6643 (8 : F) = S.aux_sym_6643 4 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h_step_46257 : S.aux_sym_6643 (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have h_step_14694 : S.aux_sym_6643 (g * (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0)) < S.aux_sym_6643 y := by
    rw [map_mul, hF.1]
    calc aux_sym_2 D S.aux_sym_6643 a * S.aux_sym_6643 (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0)
        ≤ aux_sym_2 D S.aux_sym_6643 a * (S.aux_sym_6643 4 * (S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a * (aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.aux_sym_6643 (8 : F) * S.aux_sym_6643 y := by
          rw [h_step_21241, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.aux_sym_6643 y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) h_step_46257
  have hnd : S.w d (a 0) = aux_sym_4 (S.w d) a := eq_of_derivation_lem_666 S a hO d 0
  have h_step_24535 : aux_sym_4 (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have h_step_12408 : aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_step_54729) (pow_ne_zero _ h_step_24535)
  by_cases hx : g * (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr h_step_12408
  apply aux_lt_lem_715 h_step_12408
  rw [S.size]
  have hl := aux_lt_lem_916 (by simpa using hx) hy0 (by rw [S.aux_sym_4058, S.aux_sym_4058]) h_step_14694
  have hlg : aux_sym_6360 (aux_sym_4 (S.w d) a) = aux_sym_6360 (aux_sym_4 S.aux_sym_6643 a) := by rw [← hnd, ← h_step_6769 0, S.size]
  rw [hwy, aux_eq_lem_4137 (pow_ne_zero _ h_step_54729) (pow_ne_zero _ hnz),
    aux_eq_lem_13474 hnz, ← hlg, ← aux_eq_lem_13474 h_step_24535,
    ← aux_eq_lem_4137 (pow_ne_zero _ h_step_54729) (pow_ne_zero _ h_step_24535)] at hl
  exact hl

theorem alg_hom_le_of_derivation_lem_13 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a)
    (hE : ∀ d, aux_sym_2 D (S.w d) a = max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) (2, s)) k - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * (aux_sym_68 D a 1 3 / (a 1 * a 3)))) <
      aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3)
    (hK : ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) →
      S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0) ≤
        aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) 0 -
      aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) (2, s)) 0)) < aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3) :
    ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) →
      S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3 + aux_sym_68 D a 1 3 / (a 1 * a 3))) ≤
        aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  intro d s hR
  set A := aux_sym_68 D a 1 3 / (a 1 * a 3) with h_step_49589
  set c := aux_sym_78 a (algebraMap K F z) (2, s) with h_step_12036
  have h_step_33655 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h_step_6769 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have h_step_24993 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => h_step_24993 (by rw [← h_step_6769 0, h, map_zero])
  have aux_sym_6653 : S.w d (a 0) = aux_sym_4 (S.w d) a := eq_of_derivation_lem_666 S a hO d 0
  have h_step_20600 : aux_sym_4 (S.w d) a ≠ 0 := by rw [← aux_sym_6653]; simpa using ha0
  have h1 : S.w d (A * aux_sym_3 D S.δ0 c 0) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3 := by
    have e : A * aux_sym_3 D S.δ0 c 0 =
        A * aux_sym_3 D (S.δ d) c 0 - A * (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (aux_sym_3 D S.δ0 c 0 - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A))) <
      aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3 := by
    have hw0 : S.aux_sym_6643 (A * (aux_sym_3 D S.δ0 c 0 - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A))) <
        aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
      rw [map_mul, hF.1]
      calc aux_sym_2 D S.aux_sym_6643 a * S.aux_sym_6643 (aux_sym_3 D S.δ0 c 0 - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A))
          < aux_sym_2 D S.aux_sym_6643 a * (aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr h_step_33655)
        _ = aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have h_step_18868 : S.aux_sym_6643 (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a := hκ.symm.trans hF.1
    have h_step_16605 : algebraMap K F κ ≠ 0 := fun h => h_step_33655 (by rw [← h_step_18868, h, map_zero])
    have h_step_53948 : S.w d (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a := by
      rw [← h_step_18868]
      exact aux_sym_5763 (by simpa using h_step_16605) (by simpa using h_step_16605) (S.size _ _)
        (by rw [S.const, S.aux_sym_4058])
    have h_step_39519 : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_step_16605) (pow_ne_zero _ ha0)
    have h_step_24047 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_step_53948, aux_sym_6653]
    have h_step_4308 : S.aux_sym_6643 (algebraMap K F κ ^ 2 * a 0 ^ 3) = aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_step_18868, h_step_6769 0]
    rw [← h_step_24047]
    by_cases h_step_18726 : A * (aux_sym_3 D S.δ0 c 0 - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [h_step_18726, map_zero]; exact zero_lt_iff.mpr (by simpa using h_step_39519)
    apply aux_lt_lem_715 (by simpa using h_step_39519)
    rw [S.size, S.size]
    exact aux_lt_lem_916 (by simpa using h_step_18726) (by simpa using h_step_39519) (by rw [S.aux_sym_4058, S.aux_sym_4058])
      (h_step_4308 ▸ hw0)
  have h3 : S.w d (A * (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 (S.w d) a ^ 3 := by
    have e : A * (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * aux_sym_3 D S.δ0 c 0 - A * (aux_sym_3 D S.δ0 c 0 - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3 + A) = A * (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, aux_sym_6653]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_20600))).mpr h3

theorem aux_eq_lem_15576 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem aux_eq_zero_lem_1314 : aux_sym_6360 (1 : Γ) = 0 := by
  have h := aux_eq_lem_15576 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem alg_hom_le_of_derivation_lem_12 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a)
    (hE : ∀ d, aux_sym_2 D (S.w d) a = max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) →
      S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) - aux_sym_68 D a 2 3 / (a 2 * a 3)) *
          max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 ∧
        S.w d 2 * max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))) ^ 2 <
          aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  intro d s hR
  have hY : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := eq_of_derivation_lem_666 S a hO d
  have hu := alg_hom_eq_of_valuation_lem_13 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_step_41701 : S.w d (2 : F) = 0
    · rw [h_step_41701]; exact zero_lt_one
    have h0 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
    have h_step_21213 : (2 : F) ≠ 0 := fun h => h_step_41701 (by rw [h, map_zero])
    apply aux_lt_lem_715 one_ne_zero
    rw [S.size]
    have := aux_lt_lem_916 (γ := S.aux_sym_6643 (2 : F)) (γ' := S.aux_sym_6643 1) (by simpa using h_step_21213)
      (by simp) (by rw [S.aux_sym_4058, S.aux_sym_4058]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_24240 := (h_step_24630 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_step_24240.1, hB] at hb
  have hz2 : (aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) *
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s))) ^ 2 ≤
      aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) := by
    unfold aux_sym_2658
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) *
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    have h4 : (aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) *
        aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s))) ^ 2 ≤ (aux_sym_2 D S.aux_sym_6643 a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have aux_sym_1561 := alg_hom_le_of_valuation_derivation_lem_10 D (S.w d) a z (aux_sym_4 (S.w d) a) hu ht' (2, s)
  have aux_sym_8036 := hs.ne
  have e : aux_sym_68 D a 1 3 / (a 1 * a 3) - aux_sym_68 D a 2 3 / (a 2 * a 3) = aux_sym_68 D a 1 2 / (a 1 * a 2) := by
    have h1 := aux_sym_8036 1
    have h2' := aux_sym_8036 2
    have h3 := aux_sym_8036 3
    simp only [aux_sym_68]
    field_simp
    ring
  have hAC : S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) - aux_sym_68 D a 2 3 / (a 2 * a 3)) ≤
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using aux_sym_1561
  have hep : aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) =
      max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))) := by
    rw [(alg_hom_eq_of_valuation_derivation_lem_4 D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3))) with h_step_20107
    have h_step_37854 : aux_sym_68 D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have aux_sym_7333 : M ≠ 0 := by
      intro h0
      have : S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact h_step_37854 ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have h_step_7713 : aux_sym_6360 M = aux_sym_6360 (aux_sym_2 D S.aux_sym_6643 a) := by
      rcases max_choice (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [h_step_20107, h, S.size, hF.1]
      · rw [h_step_20107, h, S.size, hF.2.1]
    by_cases h_step_41701 : (2 : F) = 0
    · rw [h_step_41701, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have aux_sym_5848 : S.w d (2 : F) ≠ 0 := by simpa using h_step_41701
    have aux_sym_7560 : aux_sym_6360 (S.w d 2) < 0 := by
      rw [S.size, ← aux_eq_zero_lem_1314]
      have h0 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
      have := aux_lt_lem_916 (γ := S.aux_sym_6643 (2 : F)) (γ' := S.aux_sym_6643 1) (by simpa using h_step_41701)
        (by simp) (by rw [S.aux_sym_4058, S.aux_sym_4058]) (by simpa using h0)
      simpa using this
    apply aux_lt_lem_715 (pow_ne_zero 2 hY)
    rw [sq, sq, aux_eq_lem_15576 aux_sym_5848 (mul_ne_zero aux_sym_7333 aux_sym_7333),
      aux_eq_lem_15576 aux_sym_7333 aux_sym_7333, aux_eq_lem_15576 hY hY, h_step_7713]
    linarith

theorem eq_of_derivation_lem_747 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, aux_sym_2 D S.aux_sym_6643 a ^ 2 = S.aux_sym_6643 g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.aux_sym_6643 (a i))
  have hk' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) := hk
  refine ⟨(aux_sym_68 D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : aux_sym_2 D S.aux_sym_6643 a = S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) / aux_sym_4 S.aux_sym_6643 a ^ 2 := by
    unfold aux_sym_2; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem of_derivation_lem_289 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (hN : S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) < aux_sym_2 D S.aux_sym_6643 a ^ 2) :
    ∀ d, S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) <
      aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := eq_of_derivation_lem_747 S a
  have hpos : 0 < aux_sym_2 D S.aux_sym_6643 a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.aux_sym_6643 g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply aux_lt_lem_715 hg0
  rw [S.size]
  exact aux_lt_lem_916 (by simpa using hx) hg0 (by rw [S.aux_sym_4058, S.aux_sym_4058]) hN

theorem le_of_valuation_lem_316 {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (h_step_46618 : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with h_step_46596
  have h_step_38850 : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases aux_sym_6589 : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) aux_sym_6589
    have hc : w C ≤ e := le_trans (le_max_right _ _) aux_sym_6589
    have h_step_28921 : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le h_step_46618.le h_step_28921)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge aux_sym_6589
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [h_step_46596, h, max_self], by rw [h_step_46596, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have h_step_8368 : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [h_step_8368]; exact lt_trans h_step_46618 hE), h_step_8368]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have h_step_35558 : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le h_step_35558 (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (h_step_38850 _ _ _) (max_le (max_le h_step_35558 hm) (h2' C hc).le)

end IntermediateFieldValuationNs64

theorem alg_hom_le_of_derivation_lem_17 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hN : S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) < aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (hM2 : ∀ s k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_78 a (algebraMap K F z) (2, s)) k - (aux_sym_3 D S.δ0 a 0 + a 0 ^ 3 * (aux_sym_68 D a 1 3 / (a 1 * a 3)))) <
      aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a)
    (hE : ∀ d, aux_sym_2 D (S.w d) a = max (S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3))) (S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) → S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 1 3 / (a 1 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 ∧ S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 2 3 / (a 2 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := IntermediateFieldValuationNs64.alg_hom_le_of_derivation_lem_12 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact IntermediateFieldValuationNs64.le_of_valuation_lem_316 (S.w d) _ _ _ _
    (IntermediateFieldValuationNs64.alg_hom_le_of_derivation_lem_13 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (IntermediateFieldValuationNs64.alg_hom_le_of_derivation_lem_2 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hF hE)
      (IntermediateFieldValuationNs64.alg_hom_lt_of_derivation_lem_5 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (IntermediateFieldValuationNs64.of_derivation_lem_289 S a hN d) h2

theorem aux_eq_lem_2805 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem aux_lt_lem_416 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem lt_of_derivation_lem_49 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.aux_sym_6643 g < S.aux_sym_6643 h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le' (Ne.symm hd)
  have h0 : S.aux_sym_6643 h ≠ 0 := S.aux_sym_6643.ne_zero_iff.mpr hh
  have aux_sym_6713 : S.aux_sym_6643 g ≠ 0 := S.aux_sym_6643.ne_zero_iff.mpr hg
  have hl : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (aux_lt_lem_416 h0 aux_sym_6713 H).le)
    · exact absurd hlt (by rw [aux_sym_5763 h0 aux_sym_6713 H (by rw [S.aux_sym_4058, S.aux_sym_4058])]; exact lt_irrefl _)
  exact aux_lt_lem_416 ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem eq_of_derivation_lem_225 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.aux_sym_6643 g) (d : S.Dir) : S.w d g = S.aux_sym_6643 g :=
  eq_of_derivation_lem_710 S (S.aux_sym_6643 g) (S.aux_sym_6643.ne_zero_iff.mpr hg) (S.aux_sym_4058 g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem lt_of_valuation_lem_76 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem eq_of_valuation_lem_265 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_step_21492 : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have aux_sym_8200 : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h_step_21492 zero_le' he
  have aux_sym_8526 : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have aux_sym_4595 : v (Y * (Y + X)) < e ^ 2 := by
    rw [aux_sym_8526]; exact Valuation.map_sub_lt _ hN aux_sym_8200
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at aux_sym_4595
    exact absurd aux_sym_4595 (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have h_step_53198 : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [h_step_53198]; exact Valuation.map_sub_lt _ hYX (lt_of_valuation_lem_76 v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem lt_of_valuation_lem_68 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have aux_sym_5187 : 0 < e ^ 2 := pow_pos he0 2
  have h_step_30943 : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have aux_sym_8526 : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [aux_sym_8526, Valuation.map_sub_eq_of_lt_right _ (by rw [h_step_30943]; exact hN), h_step_30943]
  have hNe : v N = e := aux_eq_lem_2805 (by rw [← map_pow, hN2])
  have h_step_12645 : v (C + N) = e := eq_of_valuation_lem_265 v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine eq_of_valuation_lem_265 v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have aux_sym_8526 : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have aux_sym_6589 : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, h_step_12645, sq]
    rw [aux_sym_8526, Valuation.map_sub_eq_of_lt_right _ (by rw [aux_sym_6589]; exact hN), aux_sym_6589]
  have aux_sym_4074 : v (N * (N - C)) = e ^ 2 := by
    have aux_sym_8526 : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have aux_sym_6589 : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [aux_sym_8526, Valuation.map_sub_eq_of_lt_right _ (by rw [aux_sym_6589]; exact hN), aux_sym_6589]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have aux_sym_8526 : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have h_step_35558 : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [aux_sym_8526, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact lt_of_valuation_lem_76 v h2 he0 h_step_35558), hNe, hAC, sq]
  have aux_sym_4595 : v (N ^ 2 - A * C) < e ^ 2 := by
    have aux_sym_8526 : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [aux_sym_8526]
    exact Valuation.map_sub_lt _ hN (lt_of_valuation_lem_76 v h2 aux_sym_5187 h_step_30943.le)
  refine ⟨hNe, hs1, aux_sym_4074, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left aux_sym_4595 aux_sym_5187

theorem eq_of_derivation_lem_687 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (h2 : S.aux_sym_6643 2 < 1) {N A C : F} {e : Γ}
    (hA : S.aux_sym_6643 A = e) (hC : S.aux_sym_6643 C = e) (hAC : S.aux_sym_6643 (A - C) = e)
    (hN : S.aux_sym_6643 (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, aux_sym_4595⟩ := lt_of_valuation_lem_68 S.aux_sym_6643 h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have aux_sym_6804 : N ≠ 0 := S.aux_sym_6643.ne_zero_iff.mp (by rw [hNe]; exact he)
  have aux_sym_8036 : ∀ {g : F}, S.aux_sym_6643 g = e ^ 2 → g ≠ 0 := fun hg =>
    S.aux_sym_6643.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact eq_of_derivation_lem_225 S (aux_sym_8036 h1) (fun d => by rw [h1]; exact (hS d).1) d
  have aux_sym_4074 : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact eq_of_derivation_lem_225 S (aux_sym_8036 h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine eq_of_derivation_lem_225 S (aux_sym_8036 ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, aux_sym_4074, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, aux_sym_4074, ← pow_add]
  have h_step_3918 : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      lt_of_derivation_lem_49 S (aux_sym_8036 h1 |> fun h => mul_ne_zero h (aux_sym_8036 h2'))
        (by rw [map_mul S.aux_sym_6643 (N * (N - A)), h1, h2', ← pow_add]; exact aux_sym_4595) d
    have aux_sym_8526 : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have aux_sym_6589 := congrArg (S.w d) aux_sym_8526
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at aux_sym_6589
    exact aux_eq_lem_2805 (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) aux_sym_6589)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, h_step_3918]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have h_step_590 : ∀ d, S.w d A ≤ S.aux_sym_6643 A := fun d => by
    have aux_sym_8526 : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, aux_sym_8526]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_step_3918 d).le (hq d (hs1 d).le))
  have h_step_32698 : ∀ d, S.w d C ≤ S.aux_sym_6643 C := fun d => by
    have aux_sym_8526 : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, aux_sym_8526]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_step_3918 d).le (hq d (aux_sym_4074 d).le))
  have h_step_19628 : ∀ d, S.w d (A - C) ≤ S.aux_sym_6643 (A - C) := fun d => by
    have aux_sym_8526 : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, aux_sym_8526]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, aux_sym_4074, max_self]))
  have n0 : ∀ {g : F}, S.aux_sym_6643 g = e → g ≠ 0 := fun hg =>
    S.aux_sym_6643.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(eq_of_derivation_lem_225 S (n0 hA) h_step_590 d).trans hA,
    (eq_of_derivation_lem_225 S (n0 hC) h_step_32698 d).trans hC,
    (eq_of_derivation_lem_225 S (n0 hAC) h_step_19628 d).trans hAC⟩

theorem eq_of_derivation_alg_hom_lem_3 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hN : S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) < aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (hF : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) = aux_sym_2 D S.aux_sym_6643 a ∧ S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3)) - (aux_sym_68 D a 2 3 / (a 2 * a 3))) = aux_sym_2 D S.aux_sym_6643 a)
    (hS : ∀ d, S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 1 3 / (a 1 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 ∧ S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 2 3 / (a 2 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![aux_sym_68 D a 2 3 / (a 2 * a 3), aux_sym_68 D a 1 3 / (a 1 * a 3), aux_sym_68 D a 1 2 / (a 1 * a 2)] f) = aux_sym_2 D S.aux_sym_6643 a := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hm := eq_of_derivation_lem_687 S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : aux_sym_68 D a 1 2 / (a 1 * a 2) =
      aux_sym_68 D a 1 3 / (a 1 * a 3) - aux_sym_68 D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [aux_sym_68]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (aux_sym_68 D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end IntermediateFieldValuationNs38

theorem alg_hom_le_of_derivation_lem_16 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) (hC : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) ∧ X ^ 2 ≤ aux_sym_2 D (S.w d) a ^ 4 := by
  have hN := IntermediateFieldValuationNs38.lt_of_derivation_alg_hom_lem_2 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC
  have hM := IntermediateFieldValuationNs38.alg_hom_lt_of_derivation_lem_4 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC
  have hM2 := IntermediateFieldValuationNs38.alg_hom_of_derivation_lem_3 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hM
  have hF := IntermediateFieldValuationNs38.eq_of_derivation_alg_hom_lem_24 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := IntermediateFieldValuationNs38.eq_of_derivation_alg_hom_lem_26 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 1 3 / (a 1 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 ∧
      S.w d ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) * ((aux_sym_3 D S.δ0 a 0 / a 0 ^ 3) - (aux_sym_68 D a 2 3 / (a 2 * a 3)))) ≤ aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    intro d
    by_cases h : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact IntermediateFieldValuationNs38.alg_hom_le_of_derivation_lem_17 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact IntermediateFieldValuationNs38.alg_hom_le_of_derivation_lem_24 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact IntermediateFieldValuationNs38.alg_hom_le_of_derivation_lem_22 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := IntermediateFieldValuationNs38.eq_of_derivation_alg_hom_lem_3 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := alg_hom_of_derivation_lem_15 h_step_24630 D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, le_of_derivation_lem_121 S a _ X ht hB hO hC hR d⟩

theorem alg_hom_lt_of_derivation_lem_8 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.aux_sym_6643 g) :
    ∃ κ : K, S.aux_sym_6643 (algebraMap K F κ) = S.aux_sym_6643 g ∧ S.aux_sym_6643 (g - algebraMap K F κ) < S.aux_sym_6643 g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.aux_sym_6643 g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have aux_sym_9176 : S.aux_sym_6643 (algebraMap K F c) ≠ 0 := by simpa using hC
  have h_step_40688 : ∀ d, S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := fun d =>
    aux_sym_5763 (by simpa using hC) aux_sym_9176 (S.size d _) (by rw [S.const d c, S.aux_sym_4058])
  have hpos : 0 < S.aux_sym_6643 (algebraMap K F c) := zero_lt_iff.mpr aux_sym_9176
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, h_step_40688, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.aux_sym_6643 (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.aux_sym_6643 (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem alg_hom_eq_of_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hP : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (hR : S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (hQ : S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.aux_sym_6643 (algebraMap K F c) = 1 ∧ S.aux_sym_6643 (algebraMap K F c - 1) = 1 ∧
      S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        aux_sym_4 S.aux_sym_6643 a ^ 4 := by
  have aux_sym_9796 : aux_sym_4 S.aux_sym_6643 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have h_step_12408 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact aux_sym_9796 hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact aux_sym_9796 hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with h_step_45057
  have hg1 : S.aux_sym_6643 g = 1 := by rw [h_step_45057, map_div₀, hP, hR, div_self aux_sym_9796]
  obtain ⟨κ, hκ, h_step_21145⟩ := alg_hom_lt_of_derivation_lem_8 S g (div_ne_zero hP0 h_step_12408)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ h_step_21145
  have h_step_14340 : S.aux_sym_6643 (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [h_step_45057]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self aux_sym_9796]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, h_step_14340]; exact h_step_21145),
      h_step_14340]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [h_step_45057]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr aux_sym_9796) h_step_21145

theorem alg_hom_lt_of_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hs : aux_sym_9970 D a)
    (h : ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j)) = aux_sym_2 D S.aux_sym_6643 a ∧
      ∀ d, S.w d (aux_sym_68 D a i j / (a i * a j)) ≤ aux_sym_2 D S.aux_sym_6643 a) :
    ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → ∃ κ : K,
      S.aux_sym_6643 (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a ∧
      S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - algebraMap K F κ) < aux_sym_2 D S.aux_sym_6643 a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have aux_sym_8036 : aux_sym_68 D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.aux_sym_8187 i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, h_step_21145⟩ := alg_hom_lt_of_derivation_lem_8 S _ aux_sym_8036 (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ h_step_21145⟩

namespace IntermediateFieldValuationNs26

theorem eq_of_valuation_lem_445 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ aux_sym w c < 1) : max (w (c 0)) (w (c 1)) = aux_sym_4 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ aux_sym_4 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : aux_sym_4 w c = 0
  · exfalso
    apply h
    simp only [aux_sym, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold aux_sym at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem eq_of_valuation_lem_75 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [aux_sym_4]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem eq_of_valuation_lem_264 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_step_21241 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_step_21241

theorem le_of_derivation_alg_hom_lem_16 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) :
    (∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a) ∧
    X = aux_sym_2 D S.aux_sym_6643 a ^ 2 ∧ aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a ∧
    ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.aux_sym_6643 ζ = 1 :=
    eq_of_valuation_lem_264 S.aux_sym_6643 ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.aux_sym_6643 (aux_sym_78 a ζ q 0)) (S.aux_sym_6643 (aux_sym_78 a ζ q 1)) = aux_sym_4 S.aux_sym_6643 (aux_sym_78 a ζ q) :=
    fun q => eq_of_valuation_lem_445 S.aux_sym_6643 _ (hA q)
  have key : ∀ q, aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (aux_sym_78 a ζ q 0)) (S.aux_sym_6643 (aux_sym_78 a ζ q 1)) := by
    intro q
    rw [hq q, eq_of_valuation_lem_75 S.aux_sym_6643 a, eq_of_valuation_lem_75 S.aux_sym_6643 (aux_sym_78 a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hu, le_max_iff]
  have hle : ∀ i j, max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) ≤ aux_sym_4 S.aux_sym_6643 a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ j))
  have aux_sym_5336 : aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 1)) := by
    simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hu] using key (0, false)
  have aux_sym_5555 : aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (a 2)) (S.aux_sym_6643 (a 3)) := by
    simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hu] using key (0, true)
  have aux_sym_3657 : aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 2)) := by
    simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hu] using key (1, false)
  have aux_sym_9236 : aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (a 1)) (S.aux_sym_6643 (a 3)) := by
    simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hu] using key (1, true)
  have aux_sym_4183 : aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (a 0)) (S.aux_sym_6643 (a 3)) := by
    simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hu] using key (2, false)
  have aux_sym_7150 : aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (a 2)) (S.aux_sym_6643 (a 1)) := by
    simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hu] using key (2, true)
  have hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ = max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    unfold aux_sym_5675
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) = aux_sym_2 D S.aux_sym_6643 a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have aux_sym_9403 : aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ = finsetDef_69 D S.aux_sym_6643 S.δ0 a := by
    unfold aux_sym_261
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → aux_sym_4 S.aux_sym_6643 a ≤ max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact aux_sym_5336 | exact aux_sym_5555 | exact aux_sym_3657 | exact aux_sym_9236 | exact aux_sym_4183 | exact aux_sym_7150
      | exact aux_sym_5336.trans_eq (max_comm _ _) | exact aux_sym_5555.trans_eq (max_comm _ _)
      | exact aux_sym_3657.trans_eq (max_comm _ _) | exact aux_sym_9236.trans_eq (max_comm _ _)
      | exact aux_sym_4183.trans_eq (max_comm _ _) | exact aux_sym_7150.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ finsetDef_69 D S.aux_sym_6643 S.δ0 a :=
          Finset.le_sup (f := fun k => aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a)) (Finset.mem_univ k)
      _ = aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ := aux_sym_9403.symm
      _ ≤ S.aux_sym_6643 2 * X := ho.2.2
      _ = S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2 := by rw [hX]

theorem of_derivation_lem_194 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = aux_sym_68 D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * aux_sym_68 D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [aux_sym_68]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem lt_of_valuation_derivation_lem_49 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (aux_sym_68 D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * aux_sym_68 D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (h_step_37854 : w (n ^ 2 + b 2 * aux_sym_68 D b 1 3 * (b 1 * aux_sym_68 D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * aux_sym_68 D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = aux_sym_68 D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have aux_sym_8526 := of_derivation_lem_194 D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq h_step_37854
  have h_step_31538 : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have h_step_51153 : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le' hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have aux_sym_10106 : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 aux_sym_10106) (not_lt.mpr hlt.le)
  have aux_sym_5187 : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_step_51153 le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have h_step_11059 : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have h_step_20240 : w g ≤ N ^ 8 := by
    rw [h_step_11059]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' h_step_31538 le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_step_51153 le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [h_step_11059]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' aux_sym_5187 le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' h_step_31538 le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have h_step_29265 : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ h_step_20240 hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have aux_sym_9222 : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have aux_sym_8421 : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_18568 : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have aux_sym_9739 : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have aux_sym_4655 := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) aux_sym_9222) aux_sym_8421) aux_sym_9739)
  have aux_sym_569 : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_12531 : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * aux_sym_68 D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * aux_sym_68 D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl h_step_37854
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_51801 : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have aux_sym_3246 : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [aux_sym_8526]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ aux_sym_4655 aux_sym_569) h_step_12531) h_step_51801
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at aux_sym_3246
    have aux_sym_10106 : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := aux_sym_3246
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left aux_sym_10106 (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have h_step_54353 : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have aux_sym_8036 : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ h_step_54353
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr aux_sym_8036) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have h_step_18055 : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_54353) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' h_step_18055)

theorem eq_of_derivation_lem_114 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have h_step_21241 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_step_21241
  norm_num at h1
  linear_combination h1

theorem of_derivation_lem_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_14 D b (δ ∘ b) 0 =
      δ (b 1) * aux_sym_68 D b 2 3 - δ (b 2) * aux_sym_68 D b 1 3 + δ (b 3) * aux_sym_68 D b 1 2 := by
  simp only [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem of_derivation_lem_265 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_14 D b (δ ∘ b) 2 =
      δ (b 0) * aux_sym_68 D b 1 3 - δ (b 1) * aux_sym_68 D b 0 3 + δ (b 3) * aux_sym_68 D b 0 1 := by
  simp only [aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem eq_of_derivation_lem_573 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_648 b) 0 = aux_sym_3 D δ b 2 := by
  have e : aux_sym_14 D (aux_sym_648 b) (δ ∘ aux_sym_648 b) 0 = aux_sym_14 D b (δ ∘ b) 2 := by
    simp only [aux_sym_14, aux_sym_648, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * aux_sym_14 D (aux_sym_648 b) (δ ∘ aux_sym_648 b) 0 = 4 * aux_sym_14 D b (δ ∘ b) 2
  rw [e]

theorem eq_of_derivation_lem_385 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * aux_sym_3 D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * aux_sym_68 D b 1 3 - b 2 ^ 7 * aux_sym_3 D δ b 0 := by
  show b 0 ^ 7 * (4 * aux_sym_14 D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * aux_sym_14 D b (δ ∘ b) 0)
  rw [of_derivation_lem_104, of_derivation_lem_265]
  simp only [aux_sym_68]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem eq_of_derivation_lem_678 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, aux_sym_3 D δ (aux_sym_634 k a) 0 = aux_sym_3 D δ a j ∨ aux_sym_3 D δ (aux_sym_634 k a) 0 = -aux_sym_3 D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : aux_sym_14 D (aux_sym_634 1 a) (δ ∘ aux_sym_634 1 a) 0 = -aux_sym_14 D a (δ ∘ a) 1 := by
      simp only [aux_sym_14, aux_sym_634, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * aux_sym_14 D (aux_sym_634 1 a) (δ ∘ aux_sym_634 1 a) 0 = -(4 * aux_sym_14 D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (eq_of_derivation_lem_573 D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : aux_sym_14 D (aux_sym_634 3 a) (δ ∘ aux_sym_634 3 a) 0 = -aux_sym_14 D a (δ ∘ a) 3 := by
      simp only [aux_sym_14, aux_sym_634, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * aux_sym_14 D (aux_sym_634 3 a) (δ ∘ aux_sym_634 3 a) 0 = -(4 * aux_sym_14 D a (δ ∘ a) 3)
    rw [e]; ring

theorem le_of_valuation_derivation_lem_249 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (aux_sym_989 : w (b 0) = N) (hnA : aux_sym_4 w b = N) (h : aux_sym_8363 D w δ b ≤ w 2 * E ^ 2) :
    w (aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [aux_sym_8363, if_pos (by rw [hnA, aux_sym_989]), hnA, aux_decl_519, map_div₀, map_pow, aux_sym_989] at h
  have aux_sym_8366 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have h_step_33036 : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) / N ^ 7) * N ^ 6 =
      w (aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← h_step_33036, div_mul_cancel₀ _ aux_sym_8366]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem of_derivation_alg_hom_lem_8 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) :
    ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 +
      (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
        aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6 ∧
    S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) -
      (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) * (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3)) <
        aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    rw [← aux_sym_3246 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have aux_sym_8910 : ∀ k i, ∃ j, aux_sym_634 k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have h_step_47642 : ∀ k i, S.aux_sym_6643 (aux_sym_634 k a i) = aux_sym_4 S.aux_sym_6643 a := fun k i => by
    obtain ⟨j, hj⟩ := aux_sym_8910 k i; rw [hj, aux_sym_3246]
  have h_step_11448 : ∀ k, aux_sym_4 S.aux_sym_6643 (aux_sym_634 k a) = aux_sym_4 S.aux_sym_6643 a := by
    intro k
    show Finset.univ.sup (fun i => S.aux_sym_6643 (aux_sym_634 k a i)) = _
    rw [show (fun i => S.aux_sym_6643 (aux_sym_634 k a i)) = fun _ => aux_sym_4 S.aux_sym_6643 a from funext (h_step_47642 k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2)) =
      aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := by
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_6804)]
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_4308 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have h1 := aux_sym_7039 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.aux_sym_8187 0 1 (by decide) h1
  have hmi : ∀ j, S.aux_sym_6643 (aux_sym_3 D S.δ0 a j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := fun j => by
    have h1 : aux_sym_6281 D S.aux_sym_6643 S.δ0 a j ≤ aux_sym_2 D S.aux_sym_6643 a :=
      le_trans (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.aux_sym_6643 (aux_sym_3 D S.δ0 a j) = aux_sym_6281 D S.aux_sym_6643 S.δ0 a j * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
      rw [aux_sym_6281, div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_6804)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have h_step_8113 : ∀ k, aux_sym_634 k a 0 ^ 8 + aux_sym_634 k a 3 ^ 8 = aux_sym_634 k a 1 ^ 8 + aux_sym_634 k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have h_step_30052 : ∀ k, ∃ k', aux_sym_634 k' a = aux_sym_648 (aux_sym_634 k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := h_step_30052 k
  have h_step_37854 := le_of_valuation_derivation_lem_249 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) _ _ aux_sym_6804 (h_step_47642 k 0) (h_step_11448 k) (h_step_13830 k)
  have hA2 := le_of_valuation_derivation_lem_249 D S.aux_sym_6643 S.δ0 (aux_sym_648 (aux_sym_634 k a)) _ _ aux_sym_6804
    (by rw [← hk']; exact h_step_47642 k' 0) (by rw [← hk']; exact h_step_11448 k')
    (by rw [← hk']; exact h_step_13830 k')
  rw [eq_of_derivation_lem_573] at hA2
  have h_step_25448 : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 2 ^ 2 + aux_sym_634 k a 3 * aux_sym_634 k a 0 *
      aux_sym_68 D (aux_sym_634 k a) 3 1 * aux_sym_68 D (aux_sym_634 k a) 0 1) ≤
      S.aux_sym_6643 2 * (aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6) := hA2
  have h_step_43276 : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 +
      aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3 * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) ≤
      S.aux_sym_6643 2 * (aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6) := by
    rw [show aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 +
      aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3 * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3) =
      aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 + aux_sym_634 k a 1 * aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3 *
        aux_sym_68 D (aux_sym_634 k a) 2 3 by ring]
    exact h_step_37854
  have hq : S.aux_sym_6643 (aux_sym_68 D (aux_sym_634 k a) 1 3) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := by
    obtain ⟨j, hj⟩ := aux_sym_8910 k 1
    obtain ⟨j', hj'⟩ := aux_sym_8910 k 3
    rw [show aux_sym_68 D (aux_sym_634 k a) 1 3 = aux_sym_68 D a j j' by simp only [aux_sym_68, hj, hj']]
    exact aux_sym_7039 j j'
  have hn : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := eq_of_derivation_lem_678 D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (aux_sym_9300 K F S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668).1 (aux_sym_634 k a) (h_step_8113 k)
  rw [h_step_11448 k] at hR
  have hD := eq_of_derivation_lem_114 D (aux_sym_634 k a) (h_step_8113 k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt h_step_43276 (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 h_step_4308) (pow_ne_zero 6 aux_sym_6804))) h2)
  · exact lt_of_valuation_derivation_lem_49 D S.aux_sym_6643 (aux_sym_634 k a) _ _ _ _ _ (h_step_47642 k) hq hn h2 h_step_4308 aux_sym_6804
      (h_step_8113 k) hD (eq_of_derivation_lem_385 D S.δ0 (aux_sym_634 k a) (h_step_8113 k) hD) hR h_step_43276 h_step_25448

theorem aux_eq_zero_lem_888 {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 aux_sym_9368 aux_sym_9616 h_step_9258 h_step_9583 h_step_44721 h_step_7347 u v : k) (hx1 : x1 ≠ 0) (hx2 : aux_sym_9368 ≠ 0)
    (heq : 1 + aux_sym_9616 ^ 8 - x1 ^ 8 - aux_sym_9368 ^ 8 = 0)
    (aux_sym_10077 : h_step_9583 - (x1 ^ 7 * h_step_44721 + aux_sym_9368 ^ 7 * h_step_7347) = 0)
    (h_step_3314 : h_step_7347 - aux_sym_9368 * h_step_9583 + aux_sym_9616 * h_step_9258 = 0)
    (aux_sym_4735 : u ^ 2 + aux_sym_9368 * h_step_44721 * (x1 * h_step_7347) = 0)
    (aux_sym_2947 : u * (1 - aux_sym_9368 ^ 4) - (1 - x1 ^ 4) * (aux_sym_9368 * h_step_44721) = 0)
    (h_step_8508 : v ^ 2 + aux_sym_9616 * h_step_9258 * -h_step_7347 = 0)
    (h_step_37692 : v * (x1 ^ 4 - aux_sym_9616 ^ 4) - (x1 ^ 4 - 1) * (aux_sym_9616 * h_step_9258) = 0) :
    u * (1 - x1 ^ 4) - (1 - aux_sym_9368 ^ 4) * (x1 * h_step_7347) = 0 := by
  by_cases hq : h_step_44721 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination aux_sym_4735
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : aux_sym_9616 * h_step_9258 = (aux_sym_9368 ^ 8 - 1) * h_step_7347 := by linear_combination h_step_3314 + aux_sym_9368 * aux_sym_10077
    have hB : v = h_step_7347 * (1 - aux_sym_9368 ^ 4) := by
      have h : (v - h_step_7347 * (1 - aux_sym_9368 ^ 4)) ^ 2 = 0 := by
        linear_combination h_step_8508 + h_step_7347 * hA + h_step_7347 * (aux_sym_9368 ^ 4 - 1) * (h_step_7347 * aux_sym_9368 ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - aux_sym_9616 ^ 4 = 1 - aux_sym_9368 ^ 4 := by
      have h : (x1 ^ 4 - aux_sym_9616 ^ 4 - (1 - aux_sym_9368 ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * aux_sym_9368 ^ 4 - x1 ^ 4 * aux_sym_9616 ^ 4 - x1 ^ 4 - aux_sym_9368 ^ 4 * aux_sym_9616 ^ 4
          - aux_sym_9368 ^ 4 + aux_sym_9616 ^ 8 + aux_sym_9616 ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (h_step_7347 * (1 - aux_sym_9368 ^ 4) ^ 2) = 0 := by
      linear_combination -(h_step_37692 - v * hC - (1 - aux_sym_9368 ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - h_step_7347 * (x1 ^ 4 - aux_sym_9368 ^ 4) * (aux_sym_9368 ^ 4 - 1) * h2
    have hE : h_step_7347 * (1 - aux_sym_9368 ^ 4) = 0 := by
      have h3 : h_step_7347 * (1 - aux_sym_9368 ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (h_step_7347 * (1 - aux_sym_9368 ^ 4)) ^ 2 = 0 := by linear_combination h_step_7347 * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : aux_sym_9368 * h_step_44721 * (u * (1 - x1 ^ 4) - (1 - aux_sym_9368 ^ 4) * (x1 * h_step_7347)) = 0 := by
      linear_combination u * aux_sym_2947 - (1 - aux_sym_9368 ^ 4) * aux_sym_4735 - h_step_44721 * u * aux_sym_9368 * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem local_ring_iff_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem local_ring_ne_zero_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem eq_of_valuation_lem_473 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem lt_of_valuation_lem_86 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 aux_sym_9368 aux_sym_9616 h_step_17267 aux_sym_1061 h_step_11777 h_step_53994 m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w aux_sym_9368 = w x0) (hx3 : w aux_sym_9616 = w x0)
    (h_step_3859 : w h_step_17267 ≤ w e) (h_step_7249 : w aux_sym_1061 ≤ w e) (h_step_39048 : w h_step_11777 ≤ w e) (h_step_13305 : w h_step_53994 ≤ w e)
    (heq : x0 ^ 8 + aux_sym_9616 ^ 8 = x1 ^ 8 + aux_sym_9368 ^ 8)
    (aux_sym_10077 : x0 ^ 7 * aux_sym_1061 = x1 ^ 7 * h_step_11777 + aux_sym_9368 ^ 7 * h_step_53994)
    (h_step_3314 : x0 * h_step_53994 - aux_sym_9368 * aux_sym_1061 + aux_sym_9616 * h_step_17267 = 0)
    (aux_sym_4735 : w (m0 ^ 2 + aux_sym_9368 * h_step_11777 * (x1 * h_step_53994)) < (w e * w x0) ^ 2)
    (aux_sym_2947 : w (m0 * (x0 ^ 4 - aux_sym_9368 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (aux_sym_9368 * h_step_11777)) < w e * w x0 ^ 5)
    (h_step_8508 : w (m1 ^ 2 + aux_sym_9616 * h_step_17267 * (x0 * -h_step_53994)) < (w e * w x0) ^ 2)
    (h_step_37692 : w (m1 * (x1 ^ 4 - aux_sym_9616 ^ 4) - (x1 ^ 4 - x0 ^ 4) * (aux_sym_9616 * h_step_17267)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - aux_sym_9368 ^ 4) * (x1 * h_step_53994)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have h_step_5418 : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 h_step_48525
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le h_step_48525
    rw [Valuation.map_pow] at h3
    rw [h_step_5418]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have aux_sym_1386 : w (aux_sym_9368 * h_step_11777 * (x1 * h_step_53994)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_step_39048) (mul_le_mul' le_rfl h_step_13305)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have aux_sym_5010 : w (aux_sym_9616 * h_step_17267 * (x0 * -h_step_53994)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_step_3859) (mul_le_mul' le_rfl h_step_13305)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨aux_sym_6754, h_step_40752⟩ := eq_of_valuation_lem_473 w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨aux_sym_10151, h_step_33477⟩ := eq_of_valuation_lem_473 w (aux_sym_9368 / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨aux_sym_9243, h_step_35208⟩ := eq_of_valuation_lem_473 w (aux_sym_9616 / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨h_step_43294, h_step_13145⟩ := eq_of_valuation_lem_473 w (h_step_17267 / e) (hl _ _ he h_step_3859)
  obtain ⟨h_step_10164, h_step_37989⟩ := eq_of_valuation_lem_473 w (aux_sym_1061 / e) (hl _ _ he h_step_7249)
  obtain ⟨aux_sym_9033, h_step_32581⟩ := eq_of_valuation_lem_473 w (h_step_11777 / e) (hl _ _ he h_step_39048)
  obtain ⟨h_step_5273, h_step_31409⟩ := eq_of_valuation_lem_473 w (h_step_53994 / e) (hl _ _ he h_step_13305)
  obtain ⟨U, hU⟩ := eq_of_valuation_lem_473 w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ aux_sym_4735 aux_sym_1386))
  obtain ⟨V, hV⟩ := eq_of_valuation_lem_473 w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ h_step_8508 aux_sym_5010))
  have h_step_24811 : x1 = (aux_sym_6754 : F) * x0 := by rw [h_step_40752]; exact hd _ _ hx0
  have h_step_32973 : aux_sym_9368 = (aux_sym_10151 : F) * x0 := by rw [h_step_33477]; exact hd _ _ hx0
  have h_step_13562 : aux_sym_9616 = (aux_sym_9243 : F) * x0 := by rw [h_step_35208]; exact hd _ _ hx0
  have h_step_42334 : h_step_17267 = (h_step_43294 : F) * e := by rw [h_step_13145]; exact hd _ _ he
  have h_step_13581 : aux_sym_1061 = (h_step_10164 : F) * e := by rw [h_step_37989]; exact hd _ _ he
  have h_step_47518 : h_step_11777 = (aux_sym_9033 : F) * e := by rw [h_step_32581]; exact hd _ _ he
  have h_step_14661 : h_step_53994 = (h_step_5273 : F) * e := by rw [h_step_31409]; exact hd _ _ he
  have aux_sym_1384 : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have aux_sym_10544 : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply local_ring_ne_zero_of_valuation_lem
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have aux_sym_4595 : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (local_ring_iff_of_valuation_lem w y).2 h
  have h_step_19109 : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + aux_sym_9243 ^ 8 - aux_sym_6754 ^ 8 - aux_sym_10151 ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [h_step_24811, h_step_32973, h_step_13562]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (h_step_10164 - (aux_sym_6754 ^ 7 * aux_sym_9033 + aux_sym_10151 ^ 7 * h_step_5273)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [h_step_24811, h_step_32973, h_step_13581, h_step_47518, h_step_14661]; ring)
      (sub_eq_zero.2 aux_sym_10077) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have aux_sym_1252 := hr (h_step_5273 - aux_sym_10151 * h_step_10164 + aux_sym_9243 * h_step_43294) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [h_step_32973, h_step_13562, h_step_42334, h_step_13581, h_step_14661]; ring) h_step_3314 h_step_19109)
  have aux_sym_8663 := hr (U ^ 2 + aux_sym_10151 * aux_sym_9033 * (aux_sym_6754 * h_step_5273)) (by
    push_cast
    exact aux_sym_4595 _ ((e * x0) ^ 2) _ _ (by simp only [aux_sym_1384, h_step_24811, h_step_32973, h_step_47518, h_step_14661]; ring) aux_sym_4735
      (by rw [Valuation.map_pow, h_step_5418]))
  have aux_sym_1726 := hr (U * (1 - aux_sym_10151 ^ 4) - (1 - aux_sym_6754 ^ 4) * (aux_sym_10151 * aux_sym_9033)) (by
    push_cast
    exact aux_sym_4595 _ (e * x0 ^ 5) _ _ (by simp only [aux_sym_1384, h_step_24811, h_step_32973, h_step_47518]; ring) aux_sym_2947
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have aux_sym_9842 := hr (V ^ 2 + aux_sym_9243 * h_step_43294 * -h_step_5273) (by
    push_cast
    exact aux_sym_4595 _ ((e * x0) ^ 2) _ _ (by simp only [aux_sym_10544, h_step_13562, h_step_42334, h_step_14661]; ring) h_step_8508
      (by rw [Valuation.map_pow, h_step_5418]))
  have aux_sym_6830 := hr (V * (aux_sym_6754 ^ 4 - aux_sym_9243 ^ 4) - (aux_sym_6754 ^ 4 - 1) * (aux_sym_9243 * h_step_43294)) (by
    push_cast
    exact aux_sym_4595 _ (e * x0 ^ 5) _ _ (by simp only [aux_sym_10544, h_step_24811, h_step_13562, h_step_42334]; ring) h_step_37692
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have aux_sym_10713 := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726 aux_sym_9842 aux_sym_6830 aux_sym_10713
  have key := aux_eq_zero_lem_888 (by linear_combination aux_sym_10713)
    (IsLocalRing.residue w.valuationSubring aux_sym_6754) (IsLocalRing.residue w.valuationSubring aux_sym_10151)
    (IsLocalRing.residue w.valuationSubring aux_sym_9243) (IsLocalRing.residue w.valuationSubring h_step_43294)
    (IsLocalRing.residue w.valuationSubring h_step_10164) (IsLocalRing.residue w.valuationSubring aux_sym_9033)
    (IsLocalRing.residue w.valuationSubring h_step_5273) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 aux_sym_6754 x1 h_step_40752 hx1) (hu1 aux_sym_10151 aux_sym_9368 h_step_33477 hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination aux_sym_1252) (by linear_combination aux_sym_8663) (by linear_combination aux_sym_1726)
    (by linear_combination aux_sym_9842) (by linear_combination aux_sym_6830)
  have hT : w ((U * (1 - aux_sym_6754 ^ 4) - (1 - aux_sym_10151 ^ 4) * (aux_sym_6754 * h_step_5273) : w.valuationSubring) : F) < 1 :=
    (local_ring_iff_of_valuation_lem w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - aux_sym_9368 ^ 4) * (x1 * h_step_53994) =
      ((U : F) * (1 - aux_sym_6754 ^ 4) - (1 - aux_sym_10151 ^ 4) * (aux_sym_6754 * h_step_5273)) * (e * x0 ^ 5) := by
    simp only [aux_sym_1384, h_step_24811, h_step_32973, h_step_14661]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem of_derivation_alg_hom_lem_11 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) :
    ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) -
      (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
        aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7 := by
  intro k
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← aux_sym_3246 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have aux_sym_5060 : ∀ k' i, ∃ j, aux_sym_634 k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [aux_sym_634, aux_sym_648]
  have hk : ∃ k', aux_sym_634 k' a = aux_sym_634 1 (aux_sym_634 k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [aux_sym_634, aux_sym_648]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [aux_sym_634, aux_sym_648]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [aux_sym_634, aux_sym_648]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [aux_sym_634, aux_sym_648]⟩
  have h_step_40690 : aux_sym_634 k a 0 ^ 8 + aux_sym_634 k a 3 ^ 8 = aux_sym_634 k a 1 ^ 8 + aux_sym_634 k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [aux_sym_634, aux_sym_648] <;>
      first | linear_combination h | linear_combination -h
  have h_step_46571 : aux_sym_634 k a 0 ^ 7 * D (aux_sym_634 k a 0) + aux_sym_634 k a 3 ^ 7 * D (aux_sym_634 k a 3) =
      aux_sym_634 k a 1 ^ 7 * D (aux_sym_634 k a 1) + aux_sym_634 k a 2 ^ 7 * D (aux_sym_634 k a 2) := by
    have h := congrArg D h_step_40690
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    linear_combination h
  have h_step_13933 : aux_sym_634 k a 0 ^ 7 * aux_sym_68 D (aux_sym_634 k a) 0 3 =
      aux_sym_634 k a 1 ^ 7 * aux_sym_68 D (aux_sym_634 k a) 1 3 + aux_sym_634 k a 2 ^ 7 * aux_sym_68 D (aux_sym_634 k a) 2 3 := by
    simp only [aux_sym_68]
    linear_combination D (aux_sym_634 k a 3) * h_step_40690 - aux_sym_634 k a 3 * h_step_46571
  have h_step_1252 : aux_sym_634 k a 0 * aux_sym_68 D (aux_sym_634 k a) 2 3 - aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 0 3 +
      aux_sym_634 k a 3 * aux_sym_68 D (aux_sym_634 k a) 0 2 = 0 := by
    simp only [aux_sym_68]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2)) =
      S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := hq
  have hle : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 = S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : aux_sym_68 D a q.1 q.2 ≠ 0 := by
    intro h0
    have aux_sym_3145 := hle 0 1
    rw [h0, Valuation.map_zero] at aux_sym_3145
    exact hs.aux_sym_8187 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm aux_sym_3145 zero_le))
  have hwb : ∀ i, S.aux_sym_6643 (aux_sym_634 k a i) = aux_sym_4 S.aux_sym_6643 a := fun i => by
    obtain ⟨j, hj⟩ := aux_sym_5060 k i
    rw [hj, aux_sym_3246]
  have aux_sym_989 : aux_sym_634 k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D (aux_sym_634 k a) i j) ≤ S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := aux_sym_5060 k i
    obtain ⟨j', hj⟩ := aux_sym_5060 k j
    have h : aux_sym_68 D (aux_sym_634 k a) i j = aux_sym_68 D a i' j' := by simp only [aux_sym_68, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6 =
      (S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) * S.aux_sym_6643 (aux_sym_634 k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have aux_sym_514 : aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7 =
      S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) * S.aux_sym_6643 (aux_sym_634 k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_step_21099 := of_derivation_alg_hom_lem_8 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 aux_sym_3246
  obtain ⟨k', hk'⟩ := hk
  have H0 := h_step_21099 k
  have H1 := h_step_21099 k'
  rw [hk'] at H1
  have h_step_10892 : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 1 (aux_sym_634 k a)) 0 ^ 2 +
      aux_sym_634 k a 3 * aux_sym_68 D (aux_sym_634 k a) 0 2 * (aux_sym_634 k a 0 * aux_sym_68 D (aux_sym_634 k a) 3 2)) <
        aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6 := H1.1
  have aux_sym_3736 : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 1 (aux_sym_634 k a)) 0 * (aux_sym_634 k a 1 ^ 4 - aux_sym_634 k a 3 ^ 4) -
      (aux_sym_634 k a 1 ^ 4 - aux_sym_634 k a 0 ^ 4) * (aux_sym_634 k a 3 * aux_sym_68 D (aux_sym_634 k a) 0 2)) <
        aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7 := H1.2
  rw [show aux_sym_68 D (aux_sym_634 k a) 3 2 = -aux_sym_68 D (aux_sym_634 k a) 2 3 by simp only [aux_sym_68]; ring] at h_step_10892
  rw [hc1] at h_step_10892
  rw [aux_sym_514] at aux_sym_3736
  have h_step_40709 := H0.1
  have h_step_19423 := H0.2
  rw [hc1] at h_step_40709
  rw [aux_sym_514] at h_step_19423
  have hfin := lt_of_valuation_lem_86 S.aux_sym_6643 h2 (aux_sym_634 k a 0) (aux_sym_634 k a 1) (aux_sym_634 k a 2)
    (aux_sym_634 k a 3) (aux_sym_68 D (aux_sym_634 k a) 0 2) (aux_sym_68 D (aux_sym_634 k a) 0 3) (aux_sym_68 D (aux_sym_634 k a) 1 3)
    (aux_sym_68 D (aux_sym_634 k a) 2 3) (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0) (aux_sym_3 D S.δ0 (aux_sym_634 1 (aux_sym_634 k a)) 0)
    (aux_sym_68 D a q.1 q.2) aux_sym_989 he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (aux_sym_7039 0 2) (aux_sym_7039 0 3) (aux_sym_7039 1 3) (aux_sym_7039 2 3) h_step_40690 h_step_13933 h_step_1252 h_step_40709 h_step_19423 h_step_10892 aux_sym_3736
  rw [← aux_sym_514] at hfin
  exact hfin

theorem lt_of_valuation_lem_58 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem eq_of_valuation_lem_362 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_step_28230 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_step_8918 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_step_28230 h_step_8918)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le h_step_28230 h_step_8918)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have aux_sym_9796 : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_8410 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt aux_sym_9796
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr h_step_8410)

theorem eq_of_valuation_lem_162 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_step_28230 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_step_8918 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_step_28230 h_step_8918)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have h_step_22137 : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' h_step_28230 h_step_8918)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left h_step_22137 h2
  have h_step_8410 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at h_step_8410
  exact absurd h (not_le.mpr h_step_8410)

theorem eq_of_derivation_alg_hom_lem_11 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (hk : ∃ k, S.aux_sym_6643 (a k) < aux_sym_4 S.aux_sym_6643 a) :
    S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
  have h2 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have h_step_27684 : ∀ i, i ≠ k → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := fun i hi => by
    have h := h_step_16059 i k hi
    rcases le_total (S.aux_sym_6643 (a k)) (S.aux_sym_6643 (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.aux_sym_6643 (a i) ≤ aux_sym_4 S.aux_sym_6643 a := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ i)
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← h_step_27684 i hi]; simpa using hs.ne i
  have aux_sym_8015 := fun i (hi : i ≠ k) => lt_of_valuation_lem_58 S.aux_sym_6643 (h_step_27684 i hi) hk
  have sub := fun i j => eq_of_valuation_lem_362 S.aux_sym_6643 hN (hle i) (hle j)
  have add := fun i j => eq_of_valuation_lem_162 S.aux_sym_6643 h2 hN (hle i) (hle j)
  have h_step_39727 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_step_15640 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_step_46467 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h_step_54209 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_step_54209 with rfl | rfl | rfl | rfl
  · have aux_sym_5369 := aux_sym_8015 1 (by decide); have aux_sym_4354 := aux_sym_8015 2 (by decide); have aux_sym_10335 := aux_sym_8015 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ aux_sym_5369.1).trans aux_sym_5369.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ aux_sym_4354.1).trans aux_sym_4354.2).ge
    · rw [h_step_46467]; exact ((Valuation.map_add_eq_of_lt_right _ aux_sym_10335.1).trans aux_sym_10335.2).ge
  · have aux_sym_849 := aux_sym_8015 0 (by decide); have aux_sym_4354 := aux_sym_8015 2 (by decide); have aux_sym_10335 := aux_sym_8015 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ aux_sym_849.1).trans aux_sym_849.2).ge
    · rw [h_step_15640]; exact ((Valuation.map_sub_eq_of_lt_right _ aux_sym_10335.1).trans aux_sym_10335.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ aux_sym_4354.1).trans aux_sym_4354.2).ge
  · have aux_sym_849 := aux_sym_8015 0 (by decide); have aux_sym_5369 := aux_sym_8015 1 (by decide); have aux_sym_10335 := aux_sym_8015 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [h_step_39727]; exact ((Valuation.map_sub_eq_of_lt_right _ aux_sym_10335.1).trans aux_sym_10335.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ aux_sym_849.1).trans aux_sym_849.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ aux_sym_5369.1).trans aux_sym_5369.2).ge
  · have aux_sym_849 := aux_sym_8015 0 (by decide); have aux_sym_5369 := aux_sym_8015 1 (by decide); have aux_sym_4354 := aux_sym_8015 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [h_step_39727]; exact ((Valuation.map_sub_eq_of_lt_left _ aux_sym_4354.1).trans aux_sym_4354.2).ge
    · rw [h_step_15640]; exact ((Valuation.map_sub_eq_of_lt_left _ aux_sym_5369.1).trans aux_sym_5369.2).ge
    · rw [h_step_46467]; exact ((Valuation.map_add_eq_of_lt_left _ aux_sym_849.1).trans aux_sym_849.2).ge

theorem lt_of_valuation_lem_27 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push_neg at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have aux_sym_6804 : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left aux_sym_6804 h2) aux_sym_6804
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem lt_of_valuation_lem_155 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine lt_of_valuation_lem_27 w h2 x y N hx hy ?_
  exact lt_of_valuation_lem_27 w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem lt_of_valuation_lem_49 {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have h_step_38524 : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have h_step_51366 : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_step_38524 h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at h_step_51366
    exact absurd h_step_51366 (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le'
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem eq_of_valuation_lem_153 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : aux_sym_4 w b = N := by
  unfold aux_sym_4
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem eq_of_valuation_derivation_lem_276 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : aux_sym_4 w (a ∘ σ) = aux_sym_4 w a ∧ aux_sym_2 D w (a ∘ σ) = aux_sym_2 D w a := by
  have hn : aux_sym_4 w (a ∘ σ) = aux_sym_4 w a := by
    unfold aux_sym_4
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold aux_sym_2
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [aux_sym_68, hσ] using this

theorem eq_of_valuation_derivation_lem_330 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (aux_sym_3 D δ (aux_sym_634 k a) 0) = w (aux_sym_3 D δ a k) := by
  have key : aux_sym_3 D δ (aux_sym_634 k a) 0 = aux_sym_3 D δ a k ∨ aux_sym_3 D δ (aux_sym_634 k a) 0 = -aux_sym_3 D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold aux_sym_3; congr 1
         simp [aux_sym_14, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
      | (right; unfold aux_sym_3; rw [← mul_neg]; congr 1
         simp [aux_sym_14, Matrix.det_fin_three, aux_sym_634, aux_sym_648, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem eq_of_valuation_derivation_lem_114 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (aux_sym_3 D δ (a ∘ ![0, 2, 1, 3]) k) = w (aux_sym_3 D δ a (![0, 2, 1, 3] k)) := by
  have key : aux_sym_3 D δ (a ∘ ![0, 2, 1, 3]) k = aux_sym_3 D δ a (![0, 2, 1, 3] k) ∨
      aux_sym_3 D δ (a ∘ ![0, 2, 1, 3]) k = -aux_sym_3 D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem lt_of_valuation_derivation_lem_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (aux_sym_7039 : ∀ i j, w (aux_sym_68 D b i j) ≤ E * N ^ 2) (hn : w (aux_sym_3 D δ b 0) ≤ E * N ^ 3)
    (h1 : w (aux_sym_3 D δ b 0 ^ 2 + (b 2 * aux_sym_68 D b 1 3) * (b 1 * aux_sym_68 D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (aux_sym_3 D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * aux_sym_68 D b 1 3)) <
      E * N ^ 7)
    (h3 : w (aux_sym_3 D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * aux_sym_68 D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (aux_sym_68 D b 2 3) < E * N ^ 2 ∧ w (aux_sym_3 D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (aux_sym_68 D b 1 3) < E * N ^ 2 ∧ w (aux_sym_3 D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have h_step_42012 : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have h_step_40981 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have aux_sym_7858 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * aux_sym_68 D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, aux_sym_7858]
    exact mul_le_mul_of_nonneg_left (aux_sym_7039 j k) zero_le'
  have h_step_41736 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, aux_sym_7858] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [h_step_42012] at h1
  rw [h_step_40981] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := lt_of_valuation_lem_49 w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨h_step_41736 1 _ hC, hn'⟩
  · have h_step_48525 : w (aux_sym_3 D δ b 0 ^ 2 + (b 1 * aux_sym_68 D b 2 3) * (b 2 * aux_sym_68 D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := lt_of_valuation_lem_49 w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP h_step_48525 h2
    exact ⟨h_step_41736 2 _ hC, hn'⟩

theorem of_valuation_derivation_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ aux_sym_2 D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (aux_sym_3145 : w (aux_sym_68 D b 0 1) < E * N ^ 2)
    (h23 : w (aux_sym_68 D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (aux_sym_3 D δ b k) < E * N ^ 3) :
    aux_sym_644 D w δ b := by
  have hnA : aux_sym_4 w b = N := eq_of_valuation_lem_153 w b N hb
  have hem : aux_sym w b = 1 := by
    rw [aux_sym, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold aux_sym_644
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (aux_sym_648 b i) = N := by
      intro i
      fin_cases i <;> simp [aux_sym_648, hb]
    rw [aux_sym, eq_of_valuation_lem_153 w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [aux_sym_5, aux_sym_246, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [aux_sym_6, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt aux_sym_3145 h23
  · refine lt_of_lt_of_le ?_ hep
    unfold aux_sym_9735
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [aux_sym_6281, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem eq_of_derivation_alg_hom_lem_18 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (h_step_49162 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 +
        (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
          aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6 ∧
      S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) -
        (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) * (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3)) <
          aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7)
    (h_step_19514 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) -
        (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
          aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7) :
    S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
  obtain ⟨N, h_step_3918⟩ : ∃ N, aux_sym_4 S.aux_sym_6643 a = N := ⟨_, rfl⟩
  obtain ⟨E, h_step_24047⟩ : ∃ E, aux_sym_2 D S.aux_sym_6643 a = E := ⟨_, rfl⟩
  rw [h_step_3918] at aux_sym_3246 hO h_step_49162 h_step_19514 ⊢
  rw [h_step_24047] at hjm h_step_49162 h_step_19514
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have aux_sym_6804 : N ≠ 0 := by
    rw [← aux_sym_3246 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← h_step_24047, aux_sym_2, h_step_3918, div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_6804)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_36968 : 0 < E := by
    have aux_sym_3145 : S.aux_sym_6643 (aux_sym_68 D a 0 1) ≠ 0 := by simpa using hs.aux_sym_8187 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => aux_sym_3145 (le_antisymm ?_ zero_le')
    simpa [hE] using aux_sym_7039 0 1
  have hmi : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [aux_sym_6281, h_step_3918, div_le_iff₀ (pow_pos hN 3)] at this
  have aux_sym_9466 : ∀ i, S.aux_sym_6643 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, aux_sym_3246]
  have hle : ∀ i j, S.aux_sym_6643 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (aux_sym_9466 i).le (aux_sym_9466 j).le)
  have h_step_21241 : ∀ i j, S.aux_sym_6643 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.aux_sym_6643 (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.aux_sym_6643 (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (aux_sym_9466 i).le (aux_sym_9466 j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.aux_sym_6643 (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.aux_sym_6643 (a i ^ 8 - a j ^ 8) < N ^ 8 → S.aux_sym_6643 (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine lt_of_valuation_lem_27 S.aux_sym_6643 h2 _ _ (N ^ 4) (aux_sym_9466 i).le (aux_sym_9466 j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.aux_sym_6643 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.aux_sym_6643 (a i - a j) < N := fun i j h =>
    lt_of_valuation_lem_155 S.aux_sym_6643 h2 _ _ N (aux_sym_3246 i).le (aux_sym_3246 j).le h
  have h_step_20175 : ¬ (S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have h_step_38790 : S.aux_sym_6643 (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (h_step_21241 0 2 hR))
      rw [Valuation.map_neg]
      exact h_step_21241 0 1 hP
    have hd : ∀ i, S.aux_sym_6643 (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 h_step_38790
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have h_step_3546 : ∀ k, ∃ σ : Fin 4 → Fin 4, aux_sym_634 k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => lt_of_valuation_derivation_lem_61 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) E N h_step_36968 hN
    (by obtain ⟨σ, hσ⟩ := h_step_3546 k; rw [hσ]; exact fun i => aux_sym_3246 (σ i))
    (by obtain ⟨σ, hσ⟩ := h_step_3546 k; rw [hσ]; exact fun i j => aux_sym_7039 (σ i) (σ j))
    (by rw [eq_of_valuation_derivation_lem_330]; exact hmi k) (h_step_49162 k).1 (h_step_49162 k).2 (h_step_19514 k)
  have hPf : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra aux_sym_8036
    have hP := lt_of_le_of_ne (hle 0 1) aux_sym_8036
    have hR : S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact h_step_20175 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.aux_sym_6643 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact h_step_21241 0 1 hP
    have h13 : S.aux_sym_6643 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.aux_sym_6643 (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.aux_sym_6643 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨aux_sym_1492, aux_sym_1112⟩ := (hI 2).1
      (by show S.aux_sym_6643 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.aux_sym_6643 (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, aux_sym_9946⟩ := (hI 3).1
      (by show S.aux_sym_6643 (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.aux_sym_6643 (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [eq_of_valuation_derivation_lem_330] at m0 m1 aux_sym_1112 aux_sym_9946
    have h_step_53994 : S.aux_sym_6643 (aux_sym_68 D a 2 3) < E * N ^ 2 := q0
    have aux_sym_3078 : S.aux_sym_6643 (aux_sym_68 D a 0 1) < E * N ^ 2 := aux_sym_1492
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : aux_sym_78 a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine of_valuation_derivation_lem_74 D S.aux_sym_6643 S.δ0 a E N h_step_36968 hN aux_sym_3246 h_step_24047.ge (h_step_21241 0 1 hP) aux_sym_3078 h_step_53994 ?_
    intro k
    fin_cases k
    exacts [m0, m1, aux_sym_1112, aux_sym_9946]
  have h_step_50592 : S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra aux_sym_8036
    have hR := lt_of_le_of_ne (hle 0 2) aux_sym_8036
    have h31 : S.aux_sym_6643 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact h_step_21241 0 2 hR
    have h23 : S.aux_sym_6643 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨aux_sym_1323, m1⟩ := (hI 1).2
      (by show S.aux_sym_6643 (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.aux_sym_6643 (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, aux_sym_1112⟩ := (hI 2).2
      (by show S.aux_sym_6643 (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.aux_sym_6643 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, aux_sym_9946⟩ := (hI 3).2
      (by show S.aux_sym_6643 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.aux_sym_6643 (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [eq_of_valuation_derivation_lem_330] at m0 m1 aux_sym_1112 aux_sym_9946
    have hm : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, aux_sym_1112, aux_sym_9946]
    have h_step_11777 : S.aux_sym_6643 (aux_sym_68 D a 1 3) < E * N ^ 2 := q0
    have h_step_17267 : S.aux_sym_6643 (aux_sym_68 D a 0 2) < E * N ^ 2 := aux_sym_1323
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : aux_sym_78 a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := eq_of_valuation_derivation_lem_276 D S.aux_sym_6643 a _ hσ
    refine of_valuation_derivation_lem_74 D S.aux_sym_6643 S.δ0 _ E N h_step_36968 hN (fun i => aux_sym_3246 _) (hep.trans h_step_24047).ge
      (by show S.aux_sym_6643 (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact h_step_21241 0 2 hR) h_step_17267 h_step_11777 ?_
    intro k
    rw [eq_of_valuation_derivation_lem_114]
    exact hm _
  exact ⟨hPf, h_step_50592⟩

theorem aux_lt_lem_363 {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem eq_of_valuation_lem_38 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : aux_sym_4 w c = N := by
  unfold aux_sym_4
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem eq_of_valuation_lem_332 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : aux_sym w c = 1 := by
  unfold aux_sym
  rw [eq_of_valuation_lem_38 w c N h, h 0, h 1, max_self, div_self hN]

theorem le_of_valuation_derivation_lem_245 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : aux_sym_4 w a ≠ 0) (i j : Fin 4) :
    w (aux_sym_68 D a i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
  unfold aux_sym_2
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem le_of_valuation_derivation_lem_115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : aux_sym_4 w a ≠ 0)
    (h : ∀ i j, w (aux_sym_68 D a i j) ≤ Y * aux_sym_4 w a ^ 2) : aux_sym_2 D w a ≤ Y := by
  unfold aux_sym_2
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem le_of_valuation_derivation_lem_152 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : aux_sym_4 w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (aux_sym_68 D c i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : aux_sym_68 D c i j = aux_sym_68 D a i' j' := by simp only [aux_sym_68, hi, hj]
  rw [e]
  exact le_of_valuation_derivation_lem_245 D w a hN i' j'

theorem aux_eq_lem_14252 {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, aux_sym_634 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [aux_sym_634, aux_sym_648]

theorem eq_of_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    aux_sym_68 D (fun k => c k * a (σ k)) i j = c i * c j * aux_sym_68 D a (σ i) (σ j) := by
  simp only [aux_sym_68, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem le_of_valuation_lem_105 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem lt_of_valuation_lem_130 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact aux_lt_lem_363 hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem lt_of_valuation_lem_186 {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem lt_of_valuation_lem_127 {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := aux_lt_lem_363 hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem lt_of_valuation_lem_115 {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (h_step_33053 : w (R - P) < M) (h_step_51502 : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have aux_sym_7333 : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact h_step_33053), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' h_step_51502 le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right aux_sym_7333).1 h1
  have aux_sym_4595 : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact aux_lt_lem_363 hn h_step_33053 hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 aux_sym_4595
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left aux_sym_7333).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 aux_sym_4595
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left aux_sym_7333).1 h
theorem lt_of_valuation_lem_80 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0) (hA : aux_sym_49 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have aux_sym_5848 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_step_41701)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have aux_sym_1264 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have h_step_21241 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h_step_21241
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have h_step_10146 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, h_step_10146, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have aux_sym_1538 : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [h_step_10146, hs] at e1
  have e2 := aux_sym_1264 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have aux_sym_7858 := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at aux_sym_7858
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have aux_sym_9222 : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) aux_sym_1538
        _ = w 2 * w 2 := by rw [mul_one]
    have aux_sym_8421 : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ aux_sym_7858 e1) t2) aux_sym_9222) aux_sym_8421
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left aux_sym_5848).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have h_step_35943 : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have aux_sym_4295 : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [aux_sym_4295]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have aux_sym_9222 : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) aux_sym_9222) h_step_35943
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem lt_of_valuation_lem_153 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem of_derivation_lem_175 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(aux_sym_3 D δ (aux_sym_634 0 a) 0) - aux_sym_634 0 a 2 * aux_sym_68 D (aux_sym_634 0 a) 1 3) -
      ζ * (aux_sym_68 D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        aux_sym_68 D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        aux_sym_68 D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_634, aux_sym_648, aux_sym_68, hD]
  ring

theorem of_derivation_lem_160 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (aux_sym_3 D δ (aux_sym_634 3 a) 0 - aux_sym_634 3 a 2 * aux_sym_68 D (aux_sym_634 3 a) 1 3) +
      aux_sym_68 D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_634, aux_sym_648, aux_sym_68, hD]
  ring

theorem of_derivation_lem_260 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(aux_sym_3 D δ (aux_sym_634 2 a) 0) - aux_sym_634 2 a 2 * aux_sym_68 D (aux_sym_634 2 a) 1 3) +
      ζ * (aux_sym_68 D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        aux_sym_68 D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        aux_sym_68 D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_634, aux_sym_648, aux_sym_68, hD]
  ring

theorem of_derivation_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (aux_sym_3 D δ (aux_sym_634 1 a) 0 - aux_sym_634 1 a 2 * aux_sym_68 D (aux_sym_634 1 a) 1 3) -
      aux_sym_68 D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_634, aux_sym_648, aux_sym_68, hD]
  ring

theorem eq_of_derivation_alg_hom_lem_17 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (h_step_49162 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 +
        (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
          aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6 ∧
      S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) -
        (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) * (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3)) <
          aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7)
    (h_step_19514 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) -
        (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
          aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7) :
    S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
  set w := S.aux_sym_6643 with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with h_step_35449
  set N := aux_sym_4 w a with h_step_50861
  set E := aux_sym_2 D w a with h_step_41183
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have h_step_41701 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_37854 : aux_sym_49 2 w δ := S.aux_sym_1668
  have h_step_40277 : ζ ^ 8 = -1 := by rw [h_step_35449, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have h_step_21241 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h_step_40277, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h_step_21241
  have h_step_19052 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, h_step_35449, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← aux_sym_3246 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D a i j) ≤ E * N ^ 2 := le_of_valuation_derivation_lem_245 D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := aux_sym_7039 0 1
    rw [h0, zero_mul] at h
    exact hs.aux_sym_8187 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have aux_sym_4271 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have h_step_48767 : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, aux_sym_3246 1]))
      (le_of_eq (by rw [map_pow, aux_sym_3246 2]))
  by_contra aux_sym_8036
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne h_step_48767 aux_sym_8036
  obtain ⟨aux_sym_3145, h_step_32407⟩ := eq_of_derivation_alg_hom_lem_18 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX
    hjm h_step_13830 aux_sym_3246 h_step_49162 h_step_19514
  have h_step_22137 : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have h_step_50472 : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 h_step_22137
      _ = N ^ 8 := one_mul _
  have h_step_50359 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (h_step_50472 _ _ (aux_sym_3246 1) (aux_sym_3246 2))
  have h_step_12017 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (h_step_50472 _ _ (aux_sym_3246 1) (aux_sym_3246 2)))
        (h_step_50472 _ _ (aux_sym_3246 0) (aux_sym_3246 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [h_step_32407]; exact h_step_12017
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, h_step_32407]
  have h_step_13890 : ∀ aux_sym_2730 : Fin 4, w (aux_sym_634 aux_sym_2730 a 0 ^ 4 - aux_sym_634 aux_sym_2730 a 1 ^ 4) = N ^ 4 := by
    intro aux_sym_2730
    fin_cases aux_sym_2730 <;> simp [aux_sym_634, aux_sym_648] <;>
      first | exact aux_sym_3145 | exact h23 | (rw [Valuation.map_sub_swap]; exact aux_sym_3145) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have h_step_37970 : ∀ aux_sym_2730 : Fin 4, w ((aux_sym_634 aux_sym_2730 a 0 ^ 4 - aux_sym_634 aux_sym_2730 a 2 ^ 4) -
      (aux_sym_634 aux_sym_2730 a 0 ^ 4 - aux_sym_634 aux_sym_2730 a 1 ^ 4)) < N ^ 4 := by
    intro aux_sym_2730
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases aux_sym_2730 <;> simp [aux_sym_634, aux_sym_648] <;>
      first | exact hlt | exact h_step_12017 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact h_step_12017)
  have h_step_47642 : ∀ aux_sym_2730 i, w (aux_sym_634 aux_sym_2730 a i) = N := by
    intro aux_sym_2730 i
    obtain ⟨j, hj⟩ := aux_eq_lem_14252 a aux_sym_2730 i
    rw [hj]; exact aux_sym_3246 j
  have h_step_2602 : ∀ aux_sym_2730 i j, w (aux_sym_68 D (aux_sym_634 aux_sym_2730 a) i j) ≤ E * N ^ 2 := fun aux_sym_2730 =>
    le_of_valuation_derivation_lem_152 D w a (aux_sym_634 aux_sym_2730 a) hN (aux_eq_lem_14252 a aux_sym_2730)
  have h_step_5159 : ∀ aux_sym_2730, w (aux_sym_634 aux_sym_2730 a 2 * aux_sym_68 D (aux_sym_634 aux_sym_2730 a) 1 3) ≤ E * N ^ 3 := fun aux_sym_2730 =>
    le_of_valuation_lem_105 w _ _ N E (h_step_47642 aux_sym_2730 2) (h_step_2602 aux_sym_2730 1 3)
  have hrel : ∀ aux_sym_2730, w (aux_sym_3 D δ (aux_sym_634 aux_sym_2730 a) 0 - aux_sym_634 aux_sym_2730 a 2 * aux_sym_68 D (aux_sym_634 aux_sym_2730 a) 1 3) <
      E * N ^ 3 ∧ w (aux_sym_3 D δ (aux_sym_634 aux_sym_2730 a) 0 - aux_sym_634 aux_sym_2730 a 1 * aux_sym_68 D (aux_sym_634 aux_sym_2730 a) 2 3) <
      E * N ^ 3 := by
    intro aux_sym_2730
    have h_step_33036 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (h_step_49162 aux_sym_2730).2
    have h_step_54981 := h_step_19514 aux_sym_2730
    rw [h_step_33036] at h2' h_step_54981
    exact lt_of_valuation_lem_115 w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (h_step_13890 aux_sym_2730)
      (h_step_37970 aux_sym_2730) (h_step_5159 aux_sym_2730) h2' h_step_54981
  have h_step_26450 : w (aux_sym_68 D a 1 2) < E * N ^ 2 := by
    obtain ⟨h_step_43276, h_step_35525⟩ := hrel 0
    have e : a 3 * aux_sym_68 D a 1 2 =
        (aux_sym_3 D δ (aux_sym_634 0 a) 0 - aux_sym_634 0 a 1 * aux_sym_68 D (aux_sym_634 0 a) 2 3) -
        (aux_sym_3 D δ (aux_sym_634 0 a) 0 - aux_sym_634 0 a 2 * aux_sym_68 D (aux_sym_634 0 a) 1 3) := by
      simp only [aux_sym_634, aux_sym_68, Matrix.cons_val_zero]; ring
    have h : w (a 3 * aux_sym_68 D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ h_step_35525 h_step_43276
    rw [map_mul, aux_sym_3246 3, aux_sym_4271] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have h_step_758 : w (aux_sym_68 D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, aux_sym_9197⟩ := hrel 1
    have e : a 2 * aux_sym_68 D a 0 3 =
        (aux_sym_3 D δ (aux_sym_634 1 a) 0 - aux_sym_634 1 a 1 * aux_sym_68 D (aux_sym_634 1 a) 2 3) -
        (aux_sym_3 D δ (aux_sym_634 1 a) 0 - aux_sym_634 1 a 2 * aux_sym_68 D (aux_sym_634 1 a) 1 3) := by
      simp [aux_sym_634, aux_sym_68]; ring
    have h : w (a 2 * aux_sym_68 D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ aux_sym_9197 hA1
    rw [map_mul, aux_sym_3246 2, aux_sym_4271] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := lt_of_valuation_lem_80 w δ ζ h2 h_step_41701 h_step_37854 h_step_40277
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← aux_sym_3246 1]
    exact lt_of_valuation_lem_153 w δ ζ (a 1) h2 h_step_37854 hζ (by rw [aux_sym_3246 1]; exact hN)
  have h_step_1713 : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← aux_sym_3246 3]
    exact lt_of_valuation_lem_153 w δ ζ (a 3) h2 h_step_37854 hζ (by rw [aux_sym_3246 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    lt_of_valuation_lem_186 w _ _ N hN (aux_sym_3246 i) hu
  have aux_sym_10448 : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => lt_of_valuation_lem_130 w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have aux_sym_10234 : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [of_derivation_lem_175 D δ a ζ h_step_19052]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact lt_of_valuation_lem_127 w _ _ _ h2 hT (hrel 0).1 (h_step_5159 0)
    · rw [aux_sym_10234]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (aux_sym_10448 _ _ (aux_sym_7039 1 3) (hau 2))
        (aux_sym_10448 _ _ (aux_sym_7039 1 2) h_step_1713)) (aux_sym_10448 _ _ (aux_sym_7039 2 3) hr1)
  have hm1 : w (aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [of_derivation_lem_160 D δ a ζ h_step_19052]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [aux_sym_10234]; exact (hrel 3).1
    · exact aux_sym_10448 _ _ (aux_sym_7039 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have aux_sym_3668 : w (aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [of_derivation_lem_260 D δ a ζ h_step_19052]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact lt_of_valuation_lem_127 w _ _ _ h2 hT (hrel 2).1 (h_step_5159 2)
    · rw [aux_sym_10234]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (aux_sym_10448 _ _ (aux_sym_7039 1 3) (hau 0))
        (aux_sym_10448 _ _ (aux_sym_7039 1 0) h_step_1713)) (aux_sym_10448 _ _ (aux_sym_7039 0 3) hr1)
  have aux_sym_1236 : w (aux_sym_3 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [of_derivation_lem_62 D δ a ζ h_step_19052]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [aux_sym_10234]; exact (hrel 1).1
    · exact aux_sym_10448 _ _ (aux_sym_7039 0 2) (Valuation.map_add_lt _ (hau 3) h_step_1713)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : aux_sym_78 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with h_step_48490
  have h_step_20824 : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [h_step_48490, aux_sym_10234, aux_sym_3246]
  have h_step_11398 : aux_sym_4 w b = N := eq_of_valuation_lem_38 w b N h_step_20824
  have hem : aux_sym w b = 1 := eq_of_valuation_lem_332 w b N h_step_20824 hN
  have h_step_30052 : ∀ i, w (aux_sym_648 b i) = N := by
    intro i
    fin_cases i <;> simp [aux_sym_648, h_step_20824]
  have h_step_36264 : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [h_step_35449]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have h_step_26281 : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [h_step_48490]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (aux_sym_68 D b i j) =
      w (aux_sym_68 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, eq_of_derivation_lem_48 D a _ _ h_step_36264, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have h_step_10465 : ∀ i j, w (aux_sym_68 D b i j) ≤ aux_sym_2 D w b * N ^ 2 := by
    intro i j
    rw [← h_step_11398]
    exact le_of_valuation_derivation_lem_245 D w b (by rw [h_step_11398]; exact hN) i j
  have h_step_8288 : E ≤ aux_sym_2 D w b := by
    refine le_of_valuation_derivation_lem_115 D w a (aux_sym_2 D w b) hN fun i j => ?_
    have h := h_step_10465 ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, h_step_26281, h_step_26281] at h
  have hnn : aux_sym_6 D w b < aux_sym_2 D w b := by
    unfold aux_sym_6
    rw [h_step_11398, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (aux_sym_68 D a 2 1) = w (aux_sym_68 D a 1 2) := by
      rw [show aux_sym_68 D a 2 1 = -aux_sym_68 D a 1 2 by unfold aux_sym_68; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (aux_sym_68 D a 0 3) < E * N ^ 2 from h_step_758) (mul_le_mul' h_step_8288 le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' h_step_8288 le_rfl)
      show w (aux_sym_68 D a 2 1) < E * N ^ 2
      rw [h21]; exact h_step_26450
  have h_step_54054 : aux_sym_9735 D w δ b < aux_sym_2 D w b := by
    refine lt_of_lt_of_le ?_ h_step_8288
    unfold aux_sym_9735
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold aux_sym_6281
    rw [h_step_11398, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact aux_sym_3668
    · exact aux_sym_1236
  unfold aux_sym_644
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨eq_of_valuation_lem_332 w (aux_sym_648 b) N h_step_30052 hN, ?_, hnn, h_step_54054⟩
  unfold aux_sym_5
  rw [h_step_11398, div_lt_one₀ h_step_22137]
  have hbe : aux_sym_246 b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, h_step_40277]
    linear_combination hs.eq
  rw [hbe]
  exact h_step_50359

theorem aux_lt_lem_832 {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem aux_lt_lem_922 {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem lt_of_valuation_lem_158 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact aux_lt_lem_832 hy h2 hM
    _ = M := one_mul M

theorem eq_of_valuation_lem_90 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have h_step_21208 : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← h_step_21208]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, h_step_21208]
  exact lt_of_valuation_lem_158 w h2 hy (pow_ne_zero _ hM)

theorem lt_of_valuation_lem_75 {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have aux_sym_8526 : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [aux_sym_8526]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact aux_lt_lem_922 (by simpa using h2) hM

theorem lt_of_valuation_lem_44 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have aux_sym_8526 : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [aux_sym_8526]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact lt_of_valuation_lem_158 w h2 (by rw [map_mul]; exact he) hE

theorem lt_of_valuation_lem_51 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e aux_sym_6996 aux_sym_2324 h_step_15322 : F} {E : Γ} (hE : E ≠ 0) (he : w e * w aux_sym_2324 ≤ E)
    (hx : w (x - e * (aux_sym_6996 + aux_sym_2324)) < E) (hy : w (y - e * (aux_sym_2324 + h_step_15322)) < E) :
    w (x + y - e * (aux_sym_6996 + h_step_15322)) < E := by
  have aux_sym_8526 : x + y - e * (aux_sym_6996 + h_step_15322) =
      (x - e * (aux_sym_6996 + aux_sym_2324)) + (y - e * (aux_sym_2324 + h_step_15322)) + 2 * (e * aux_sym_2324) := by ring
  rw [aux_sym_8526]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (lt_of_valuation_lem_158 w h2 (by rw [map_mul]; exact he) hE)

theorem of_valuation_lem_3 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 aux_sym_9368 aux_sym_9616 h_step_11777 h_step_53994 n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w aux_sym_9368 = N) (hx3 : w aux_sym_9616 = N)
    (heq : x0 ^ 8 + aux_sym_9616 ^ 8 = x1 ^ 8 + aux_sym_9368 ^ 8)
    (h_step_39048 : w h_step_11777 ≤ E * N ^ 2) (h_step_13305 : w h_step_53994 ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - aux_sym_9368 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (aux_sym_9368 * h_step_11777)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - aux_sym_9368 ^ 4) * (x1 * h_step_53994)) < E * N ^ 7) :
    w (h_step_11777 / (x1 * aux_sym_9616) * (aux_sym_9368 ^ 8 + aux_sym_9616 ^ 8) - h_step_53994 / (aux_sym_9368 * aux_sym_9616) * (x1 ^ 8 + aux_sym_9616 ^ 8)) <
      E * N ^ 8 := by
  have aux_sym_8036 : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have h_step_21241 : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - aux_sym_9368 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have h_step_40752 : w (x0 ^ 4 * x1 ^ 4 + aux_sym_9616 ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (h_step_21241 hx3).le) (h_step_21241 hx1).le
  have h_step_33477 : w (x0 ^ 4 * aux_sym_9368 ^ 4 + aux_sym_9616 ^ 8 - aux_sym_9368 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (h_step_21241 hx3).le) (h_step_21241 hx2).le
  have hA : w (aux_sym_9368 * h_step_11777) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w h_step_11777 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_step_39048
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * h_step_53994) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w h_step_53994 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_step_13305
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have aux_sym_5944 : w (aux_sym_9368 * h_step_11777 * (x0 ^ 4 * x1 ^ 4 + aux_sym_9616 ^ 8 - x1 ^ 8) -
      x1 * h_step_53994 * (x0 ^ 4 * aux_sym_9368 ^ 4 + aux_sym_9616 ^ 8 - aux_sym_9368 ^ 8)) ≤ E * N ^ 11 := by
    have h_step_19138 : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← h_step_19138]; exact mul_le_mul' hA h_step_40752
    · rw [map_mul, ← h_step_19138]; exact mul_le_mul' hC h_step_33477
  have h_step_19138 : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have h_step_29946 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (aux_sym_9368 * h_step_11777 * (aux_sym_9368 ^ 8 + aux_sym_9616 ^ 8) - x1 * h_step_53994 * (x1 ^ 8 + aux_sym_9616 ^ 8)) < E * N ^ 11 := by
    have aux_sym_8526 : aux_sym_9368 * h_step_11777 * (aux_sym_9368 ^ 8 + aux_sym_9616 ^ 8) - x1 * h_step_53994 * (x1 ^ 8 + aux_sym_9616 ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - aux_sym_9368 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (aux_sym_9368 * h_step_11777)) +
        (x0 ^ 4 - aux_sym_9368 ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - aux_sym_9368 ^ 4) * (x1 * h_step_53994)) +
        2 * (aux_sym_9368 * h_step_11777 * (x0 ^ 4 * x1 ^ 4 + aux_sym_9616 ^ 8 - x1 ^ 8) -
          x1 * h_step_53994 * (x0 ^ 4 * aux_sym_9368 ^ 4 + aux_sym_9616 ^ 8 - aux_sym_9368 ^ 8)) := by
      linear_combination (x1 * h_step_53994 - aux_sym_9368 * h_step_11777) * heq
    rw [aux_sym_8526]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (lt_of_valuation_lem_158 w h2 aux_sym_5944 h_step_29946)
    · rw [map_mul, Valuation.map_neg, ← h_step_19138]
      exact aux_lt_lem_832 hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← h_step_19138]
      exact aux_lt_lem_832 hR h3 (pow_ne_zero _ hN)
  have aux_sym_2075 : (h_step_11777 / (x1 * aux_sym_9616) * (aux_sym_9368 ^ 8 + aux_sym_9616 ^ 8) - h_step_53994 / (aux_sym_9368 * aux_sym_9616) * (x1 ^ 8 + aux_sym_9616 ^ 8)) *
      (x1 * aux_sym_9368 * aux_sym_9616) = aux_sym_9368 * h_step_11777 * (aux_sym_9368 ^ 8 + aux_sym_9616 ^ 8) - x1 * h_step_53994 * (x1 ^ 8 + aux_sym_9616 ^ 8) := by
    field_simp [aux_sym_8036 hx1, aux_sym_8036 hx2, aux_sym_8036 hx3]
  have h_step_26305 : w (x1 * aux_sym_9368 * aux_sym_9616) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← aux_sym_2075, map_mul, h_step_26305] at hX
  apply aux_lt_lem_922 (a := N ^ 3) _ (pow_ne_zero _ hN)
  have aux_sym_7858 : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [aux_sym_7858, mul_comm (N ^ 3)]
  exact hX

theorem lt_of_derivation_alg_hom_lem_11 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (h_step_49162 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 +
        (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
          aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6 ∧
      S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) -
        (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) * (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3)) <
          aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7)
    (h_step_19514 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) -
        (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
          aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) :
    ∃ e : F, S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  set N := aux_sym_4 S.aux_sym_6643 a with h_step_3918
  set E := aux_sym_2 D S.aux_sym_6643 a with h_step_24047
  have hN : N ≠ 0 := by rw [← aux_sym_3246 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := by
    have h_step_42058 : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2)) / N ^ 2 := rfl
    rw [h_step_42058]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have aux_sym_3145 := aux_sym_7039 0 1
    rw [h0, zero_mul] at aux_sym_3145
    exact hs.aux_sym_8187 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm aux_sym_3145 zero_le'))
  have h4 : ∀ i, S.aux_sym_6643 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, aux_sym_3246]
  have h_step_21241 : ∀ i, S.aux_sym_6643 (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, aux_sym_3246]
  have hm : ∀ i j, S.aux_sym_6643 (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have h_step_7411 : S.aux_sym_6643 (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    eq_of_valuation_lem_90 S.aux_sym_6643 h2 hN h1.1 (hm 0 1).le (by ring)
  have h_step_16743 : S.aux_sym_6643 (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    eq_of_valuation_lem_90 S.aux_sym_6643 h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (h_step_21241 3).le) (h_step_21241 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_step_50181 : S.aux_sym_6643 (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    eq_of_valuation_lem_90 S.aux_sym_6643 h2 hN h1.2.1 (hm 0 2).le (by ring)
  have h_step_35383 : S.aux_sym_6643 (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    eq_of_valuation_lem_90 S.aux_sym_6643 h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (h_step_21241 3).le) (h_step_21241 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_step_52850 : S.aux_sym_6643 (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    eq_of_valuation_lem_90 S.aux_sym_6643 h2 hN h1.2.2 (hm 1 2).le (by ring)
  have h_step_3535 : S.aux_sym_6643 (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    eq_of_valuation_lem_90 S.aux_sym_6643 h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = aux_sym_68 D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have h_step_16886 : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [aux_sym_68]; field_simp [hs.ne i, hs.ne j]; ring
  have h_step_31527 : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [aux_sym_68]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have h_step_36443 : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [h_step_35383]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have h_step_47537 : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ h_step_36443
  have h_step_21490 : S.aux_sym_6643 (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = aux_sym_68 D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.aux_sym_6643 (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.aux_sym_6643 (L 1 3) * N ^ 2 = S.aux_sym_6643 (aux_sym_68 D a 1 3) := by
        rw [← hp, map_mul, map_mul, aux_sym_3246, aux_sym_3246, sq]
      rw [hq]; exact aux_sym_7039 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.aux_sym_6643 e * N ^ 8 ≤ E := by rw [← h_step_35383, ← map_mul, h_step_47537]; exact h_step_21490
  have h_step_41992 : ∀ i, S.aux_sym_6643 e * S.aux_sym_6643 (a i ^ 8) ≤ E := fun i => by rw [h_step_21241]; exact hle
  have h_step_15009 : ∀ i j, i ≠ j → S.aux_sym_6643 e * S.aux_sym_6643 (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have h_step_22137 : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have h_step_6516 : S.aux_sym_6643 (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [h_step_47537, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := of_valuation_lem_3 S.aux_sym_6643 h2 (a 0) (a 1) (a 2) (a 3) (aux_sym_68 D a 1 3) (aux_sym_68 D a 2 3)
    (aux_sym_3 D S.δ0 a 0) hN hE (aux_sym_3246 0) (aux_sym_3246 1) (aux_sym_3246 2) (aux_sym_3246 3) hs.eq (aux_sym_7039 1 3) (aux_sym_7039 2 3)
    (h_step_49162 0).2 (h_step_19514 0)
  rw [← hL, ← hL] at c0
  have h_step_33917 : S.aux_sym_6643 (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    lt_of_valuation_lem_75 S.aux_sym_6643 h_step_16743 h_step_35383 h_step_22137 c0 h_step_6516
  have h_step_4367 : S.aux_sym_6643 (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := lt_of_valuation_lem_44 S.aux_sym_6643 h2 hE (h_step_15009 2 3 (by decide)) h_step_33917
    rwa [← h_step_16886, add_comm] at this
  have c1 := of_valuation_lem_3 S.aux_sym_6643 h2 (a 1) (a 0) (a 3) (a 2) (aux_sym_68 D a 0 2) (aux_sym_68 D a 3 2)
    (aux_sym_3 D S.δ0 (aux_sym_634 1 a) 0) hN hE (aux_sym_3246 1) (aux_sym_3246 0) (aux_sym_3246 3) (aux_sym_3246 2)
    (by linear_combination (-1 : F) * hs.eq) (aux_sym_7039 0 2) (aux_sym_7039 3 2) (h_step_49162 1).2 (h_step_19514 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have h_step_32452 : S.aux_sym_6643 (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    lt_of_valuation_lem_75 S.aux_sym_6643 h_step_50181 (by rw [add_comm]; exact h_step_16743) h_step_22137 c1 h_step_4367
  have h_step_4600 : S.aux_sym_6643 (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← h_step_31527 1 3 2]; exact lt_of_valuation_lem_51 S.aux_sym_6643 h2 hE (h_step_41992 3) h_step_6516 h_step_4367
  have h_step_14198 : S.aux_sym_6643 (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := lt_of_valuation_lem_44 S.aux_sym_6643 h2 hE (h_step_15009 1 2 (by decide)) h_step_4600
    rwa [← h_step_16886, add_comm] at this
  have h_step_53780 : S.aux_sym_6643 (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← h_step_31527 0 2 3]; exact lt_of_valuation_lem_51 S.aux_sym_6643 h2 hE (h_step_41992 2) h_step_32452 h_step_33917
  have h_step_29344 : S.aux_sym_6643 (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← h_step_31527 0 2 1]; exact lt_of_valuation_lem_51 S.aux_sym_6643 h2 hE (h_step_41992 2) h_step_32452 h_step_14198
  have t10 : S.aux_sym_6643 (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := lt_of_valuation_lem_44 S.aux_sym_6643 h2 hE (h_step_15009 0 1 (by decide)) h_step_29344
    rwa [← h_step_16886, add_comm] at this
  have h_step_24029 : S.aux_sym_6643 (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := lt_of_valuation_lem_44 S.aux_sym_6643 h2 hE (h_step_15009 0 2 (by decide)) h_step_32452
    rwa [← h_step_16886, add_comm] at this
  have h_step_40590 : S.aux_sym_6643 (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := lt_of_valuation_lem_44 S.aux_sym_6643 h2 hE (h_step_15009 0 3 (by decide)) h_step_53780
    rwa [← h_step_16886, add_comm] at this
  have h_step_10815 : S.aux_sym_6643 (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := lt_of_valuation_lem_44 S.aux_sym_6643 h2 hE (h_step_15009 1 3 (by decide)) h_step_6516
    rwa [← h_step_16886, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.aux_sym_6643 (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have h_step_42209 : E ≤ S.aux_sym_6643 e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, aux_sym_68, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have h_step_30974 : S.aux_sym_6643 (L q.1 q.2) < E := by
          have aux_sym_8526 : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [aux_sym_8526]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : aux_sym_68 D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, aux_sym_3246, aux_sym_3246, ← sq]
        exact mul_lt_mul_of_pos_right h_step_30974 (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle h_step_42209, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem aux_lt_lem_1080 {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem eq_of_valuation_lem_401 {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem lt_of_valuation_lem_63 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem lt_of_valuation_lem_43 {F : Type} [Field F] (w : Valuation F Γ) (N aux_sym_2 : Γ)
    (hN : 0 < N) (hep : 0 < aux_sym_2) (h2 : w 2 < 1)
    (c0 c1 c2 aux_sym_10146 h_step_32503 aux_sym_763 h_step_33798 aux_sym_4884 aux_sym_6486 aux_sym_10036 m0 m1 aux_sym_1112 aux_sym_9946 : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (aux_sym_514 : w c2 = N) (hc3 : w aux_sym_10146 = N)
    (h_step_32520 : w h_step_32503 ≤ aux_sym_2 * N ^ 2) (h_step_35559 : w aux_sym_763 ≤ aux_sym_2 * N ^ 2) (h_step_20535 : w h_step_33798 ≤ aux_sym_2 * N ^ 2)
    (h_step_8187 : w aux_sym_4884 ≤ aux_sym_2 * N ^ 2) (h_step_21208 : w aux_sym_6486 ≤ aux_sym_2 * N ^ 2) (h_step_48140 : w aux_sym_10036 ≤ aux_sym_2 * N ^ 2)
    (h_step_19212 : w h_step_32503 < aux_sym_2 * N ^ 2 → w aux_sym_763 < aux_sym_2 * N ^ 2 → w h_step_33798 < aux_sym_2 * N ^ 2 →
      w aux_sym_4884 < aux_sym_2 * N ^ 2 → w aux_sym_6486 < aux_sym_2 * N ^ 2 → w aux_sym_10036 < aux_sym_2 * N ^ 2 → False)
    (h_step_47916 : c1 * aux_sym_6486 - c2 * aux_sym_4884 = c0 * h_step_32503) (h_step_40530 : c1 * aux_sym_10036 - aux_sym_10146 * aux_sym_4884 = c0 * aux_sym_763)
    (h_step_3050 : c2 * aux_sym_10036 - aux_sym_10146 * aux_sym_6486 = c0 * h_step_33798)
    (hm0 : w m0 ≤ aux_sym_2 * N ^ 3) (hm1 : w m1 < aux_sym_2 * N ^ 3) (aux_sym_3668 : w aux_sym_1112 < aux_sym_2 * N ^ 3)
    (aux_sym_1236 : w (aux_sym_9946 ^ 2 + c1 * c2 * aux_sym_4884 * aux_sym_6486) < aux_sym_2 ^ 2 * N ^ 6)
    (h_step_5051 : w (c0 * m0) < aux_sym_2 * N ^ 4 → w (c1 * m1) < aux_sym_2 * N ^ 4 → w (c2 * aux_sym_1112) < aux_sym_2 * N ^ 4 →
      w (aux_sym_10146 * aux_sym_9946) < aux_sym_2 * N ^ 4)
    (aux_sym_9303 : w (c2 ^ 7 * h_step_32503 + aux_sym_10146 ^ 7 * aux_sym_763) < N ^ 7 * (aux_sym_2 * N ^ 2))
    (hL2 : w (c1 ^ 7 * h_step_32503 + aux_sym_10146 ^ 7 * h_step_33798) < N ^ 7 * (aux_sym_2 * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + aux_sym_10146 ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = aux_sym_2 ∧
      w (h_step_32503 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < aux_sym_2 ∧
      w (aux_sym_763 / (c1 * aux_sym_10146) - e * (c1 ^ 8 + aux_sym_10146 ^ 8)) < aux_sym_2 ∧
      w (h_step_33798 / (c2 * aux_sym_10146) - e * (c2 ^ 8 + aux_sym_10146 ^ 8)) < aux_sym_2 := by
  have aux_sym_6804 : N ≠ 0 := ne_of_gt hN
  have h_step_50863 : w h_step_32503 = aux_sym_2 * N ^ 2 ∨ w aux_sym_763 = aux_sym_2 * N ^ 2 ∨ w h_step_33798 = aux_sym_2 * N ^ 2 ∨
      w aux_sym_4884 = aux_sym_2 * N ^ 2 ∨ w aux_sym_6486 = aux_sym_2 * N ^ 2 ∨ w aux_sym_10036 = aux_sym_2 * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact h_step_19212 (lt_of_le_of_ne h_step_32520 hn.1) (lt_of_le_of_ne h_step_35559 hn.2.1)
      (lt_of_le_of_ne h_step_20535 hn.2.2.1) (lt_of_le_of_ne h_step_8187 hn.2.2.2.1)
      (lt_of_le_of_ne h_step_21208 hn.2.2.2.2.1) (lt_of_le_of_ne h_step_48140 hn.2.2.2.2.2)
  have h_step_4308 : 0 < aux_sym_2 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have aux_sym_2965 : ∀ P : F, w P ≤ aux_sym_2 * N ^ 2 → w (c0 * P) < N * (aux_sym_2 * N ^ 2) := fun P hP => by
    rw [map_mul]; exact aux_lt_lem_1080 hc0 hP h_step_4308
  have aux_sym_755 : N * (aux_sym_2 * N ^ 3) = aux_sym_2 * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_19043 : w aux_sym_4884 = aux_sym_2 * N ^ 2 → w aux_sym_6486 = aux_sym_2 * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * aux_sym_4884 * aux_sym_6486) = aux_sym_2 ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, aux_sym_514, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h_step_4495 : aux_sym_2 * N ^ 3 ≤ w aux_sym_9946 := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (aux_sym_9946 ^ 2) < aux_sym_2 ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w aux_sym_9946 ^ 2 < (aux_sym_2 * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = aux_sym_2 ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * aux_sym_4884 * aux_sym_6486 = (aux_sym_9946 ^ 2 + c1 * c2 * aux_sym_4884 * aux_sym_6486) - aux_sym_9946 ^ 2 := by ring
      have hh := Valuation.map_sub_lt w aux_sym_1236 hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < aux_sym_2 * N ^ 4 := by
      rw [map_mul, ← aux_sym_755]
      exact aux_lt_lem_1080 hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < aux_sym_2 * N ^ 4 := by
      rw [map_mul, hc1, ← aux_sym_755]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * aux_sym_1112) < aux_sym_2 * N ^ 4 := by
      rw [map_mul, aux_sym_514, ← aux_sym_755]; exact mul_lt_mul_of_pos_left aux_sym_3668 hN
    have h3 := h_step_5051 h0 h1 h2'
    rw [map_mul, hc3, ← aux_sym_755] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left h_step_4495 zero_le))
  have h_step_4600 : w aux_sym_4884 = aux_sym_2 * N ^ 2 → w aux_sym_6486 = aux_sym_2 * N ^ 2 :=
    eq_of_valuation_lem_401 w aux_sym_6804 h_step_47916 hc1 aux_sym_514 (aux_sym_2965 _ h_step_32520)
  have h_step_14198 : w aux_sym_6486 = aux_sym_2 * N ^ 2 → w aux_sym_4884 = aux_sym_2 * N ^ 2 :=
    eq_of_valuation_lem_401 w aux_sym_6804 (by linear_combination -h_step_47916 : c2 * aux_sym_4884 - c1 * aux_sym_6486 = -(c0 * h_step_32503))
      aux_sym_514 hc1 (by rw [Valuation.map_neg]; exact aux_sym_2965 _ h_step_32520)
  have h_step_10815 : w aux_sym_10036 = aux_sym_2 * N ^ 2 → w aux_sym_4884 = aux_sym_2 * N ^ 2 :=
    eq_of_valuation_lem_401 w aux_sym_6804 (by linear_combination -h_step_40530 : aux_sym_10146 * aux_sym_4884 - c1 * aux_sym_10036 = -(c0 * aux_sym_763))
      hc3 hc1 (by rw [Valuation.map_neg]; exact aux_sym_2965 _ h_step_35559)
  have h_step_4367 : w aux_sym_10036 = aux_sym_2 * N ^ 2 → w aux_sym_6486 = aux_sym_2 * N ^ 2 :=
    eq_of_valuation_lem_401 w aux_sym_6804 (by linear_combination -h_step_3050 : aux_sym_10146 * aux_sym_6486 - c2 * aux_sym_10036 = -(c0 * h_step_33798))
      hc3 aux_sym_514 (by rw [Valuation.map_neg]; exact aux_sym_2965 _ h_step_20535)
  have aux_sym_8366 : N ^ 7 ≠ 0 := pow_ne_zero 7 aux_sym_6804
  have h_step_1217 : w h_step_32503 = aux_sym_2 * N ^ 2 := by
    rcases h_step_50863 with h | h | h | h | h | h
    · exact h
    · exact eq_of_valuation_lem_401 w aux_sym_8366 (x' := aux_sym_10146 ^ 7) (y' := -aux_sym_763)
        (by ring : c2 ^ 7 * h_step_32503 - aux_sym_10146 ^ 7 * -aux_sym_763 = c2 ^ 7 * h_step_32503 + aux_sym_10146 ^ 7 * aux_sym_763)
        (by rw [map_pow, aux_sym_514]) (by rw [map_pow, hc3]) aux_sym_9303 (by rw [Valuation.map_neg, h])
    · exact eq_of_valuation_lem_401 w aux_sym_8366 (x' := aux_sym_10146 ^ 7) (y' := -h_step_33798)
        (by ring : c1 ^ 7 * h_step_32503 - aux_sym_10146 ^ 7 * -h_step_33798 = c1 ^ 7 * h_step_32503 + aux_sym_10146 ^ 7 * h_step_33798)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (h_step_19043 h (h_step_4600 h)).elim
    · exact (h_step_19043 (h_step_14198 h) h).elim
    · exact (h_step_19043 (h_step_10815 h) (h_step_4367 h)).elim
  have aux_sym_5208 : c1 ≠ 0 := fun h => aux_sym_6804 (by rw [← hc1, h, map_zero])
  have aux_sym_9058 : c2 ≠ 0 := fun h => aux_sym_6804 (by rw [← aux_sym_514, h, map_zero])
  have h_step_17009 : aux_sym_10146 ≠ 0 := fun h => aux_sym_6804 (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = h_step_32503 / (c1 * c2 * aux_sym_10146 ^ 8) := ⟨_, rfl⟩
  have hP : h_step_32503 = e * (c1 * c2 * aux_sym_10146 ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = aux_sym_2 := by
    have hw : w e * (N ^ 8 * N ^ 2) = aux_sym_2 * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, aux_sym_514, hc3, h_step_1217]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero aux_sym_6804 aux_sym_6804) (pow_ne_zero 8 aux_sym_6804))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 aux_sym_6804) hw
  have h_step_52493 : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + aux_sym_10146 ^ 8)) < aux_sym_2 := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU h_step_52493
  have h_step_1831 : w (2 * (e * aux_sym_10146 ^ 8)) < aux_sym_2 := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (aux_sym_2 * N ^ 2) → w (R / (c * aux_sym_10146 ^ 8)) < aux_sym_2 := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (aux_sym_2 * N ^ 2) := hR'
      _ = aux_sym_2 * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show h_step_32503 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + aux_sym_10146 ^ 8)) + 2 * (e * aux_sym_10146 ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) h_step_1831
  · rw [show aux_sym_763 / (c1 * aux_sym_10146) - e * (c1 ^ 8 + aux_sym_10146 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + aux_sym_10146 ^ 8)) + (c2 ^ 7 * h_step_32503 + aux_sym_10146 ^ 7 * aux_sym_763) / (c1 * aux_sym_10146 ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 aux_sym_9303)
  · rw [show h_step_33798 / (c2 * aux_sym_10146) - e * (c2 ^ 8 + aux_sym_10146 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + aux_sym_10146 ^ 8)) + (c1 ^ 7 * h_step_32503 + aux_sym_10146 ^ 7 * h_step_33798) / (c2 * aux_sym_10146 ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ aux_sym_514 hL2)

theorem eq_of_derivation_lem_735 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : aux_sym_68 D a j i = -aux_sym_68 D a i j := by
  unfold aux_sym_68; ring

theorem eq_of_derivation_lem_249 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * aux_sym_68 D a s k - a k * aux_sym_68 D a s j = a s * aux_sym_68 D a j k := by
  unfold aux_sym_68; ring

theorem eq_zero_of_derivation_lem_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * aux_sym_3 D δ a 0 - a 1 * aux_sym_3 D δ a 1 + a 2 * aux_sym_3 D δ a 2 - a 3 * aux_sym_3 D δ a 3 = 0 := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem eq_zero_of_derivation_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * aux_sym_68 D a r 0 - a 1 ^ 7 * aux_sym_68 D a r 1 - a 2 ^ 7 * aux_sym_68 D a r 2 +
      a 3 ^ 7 * aux_sym_68 D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h_step_21241 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have h_step_46257 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_46257
    linear_combination h
  unfold aux_sym_68
  linear_combination a r * h_step_21241 - D (a r) * heq

theorem eq_of_derivation_lem_670 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    aux_sym_3 D δ (aux_sym_634 k a) 0 ^ 2 = aux_sym_3 D δ a k ^ 2 := by
  fin_cases k <;> simp [aux_sym_3, aux_sym_14, aux_sym_634, aux_sym_648, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem aux_eq_lem_9944 {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, aux_sym_634 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [aux_sym_634, aux_sym_648]

theorem aux_eq_lem_7847 {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, aux_sym_634 k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [aux_sym_634, aux_sym_648]; done)
    | (refine ⟨1, ?_⟩; simp [aux_sym_634, aux_sym_648]; done)
    | (refine ⟨2, ?_⟩; simp [aux_sym_634, aux_sym_648]; done)
    | (refine ⟨3, ?_⟩; simp [aux_sym_634, aux_sym_648]; done)

theorem eq_of_valuation_lem_396 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : aux_sym_4 w (aux_sym_634 k a) = aux_sym_4 w a := by
  unfold aux_sym_4
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := aux_eq_lem_9944 a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := aux_eq_lem_7847 a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (aux_sym_634 k a i)) (Finset.mem_univ j)

theorem lt_of_valuation_lem_79 {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem lt_of_valuation_derivation_lem_43 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < aux_sym_4 w a) (hep : 0 < aux_sym_2 D w a) (hk : w (a k) = aux_sym_4 w a)
    (h : aux_sym_8363 D w δ (aux_sym_634 k a) ≤ w 2 * aux_sym_2 D w a ^ 2) :
    w (aux_sym_3 D δ (aux_sym_634 k a) 0 ^ 2 + aux_sym_634 k a 1 * aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3 *
      aux_sym_68 D (aux_sym_634 k a) 2 3) < aux_sym_2 D w a ^ 2 * aux_sym_4 w a ^ 6 := by
  have aux_sym_989 : aux_sym_634 k a 0 = a k := by fin_cases k <;> simp [aux_sym_634, aux_sym_648]
  have aux_sym_6804 : aux_sym_4 w a ≠ 0 := hN.ne'
  unfold aux_sym_8363 at h
  rw [eq_of_valuation_lem_396, if_pos (by rw [aux_sym_989, hk])] at h
  unfold aux_decl_519 at h
  rw [map_div₀, map_pow, aux_sym_989, hk] at h
  have h_step_33036 : aux_sym_4 w a * aux_sym_4 w a ^ 6 = aux_sym_4 w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (aux_sym_3 D δ (aux_sym_634 k a) 0 ^ 2 + aux_sym_634 k a 1 * aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3 *
          aux_sym_68 D (aux_sym_634 k a) 2 3) / aux_sym_4 w a ^ 7 * aux_sym_4 w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 aux_sym_6804)).symm
    _ = aux_sym_4 w a * (w (aux_sym_3 D δ (aux_sym_634 k a) 0 ^ 2 + aux_sym_634 k a 1 * aux_sym_634 k a 2 *
          aux_sym_68 D (aux_sym_634 k a) 1 3 * aux_sym_68 D (aux_sym_634 k a) 2 3) / aux_sym_4 w a ^ 7) * aux_sym_4 w a ^ 6 := by
        rw [← h_step_33036]; ac_rfl
    _ ≤ w 2 * aux_sym_2 D w a ^ 2 * aux_sym_4 w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < aux_sym_2 D w a ^ 2 * aux_sym_4 w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem lt_of_valuation_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N aux_sym_2 : Γ) (hN : 0 < N) (hep : 0 < aux_sym_2) (hle : ∀ i, w (a i) ≤ N)
    (aux_sym_7039 : ∀ i j, w (aux_sym_68 D a i j) ≤ aux_sym_2 * N ^ 2)
    (h_step_13830 : w (aux_sym_3 D δ (aux_sym_634 k a) 0 ^ 2 + aux_sym_634 k a 1 * aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3 *
      aux_sym_68 D (aux_sym_634 k a) 2 3) < aux_sym_2 ^ 2 * N ^ 6)
    (aux_sym_4595 : w (aux_sym_634 k a 1) < N ∨ w (aux_sym_634 k a 2) < N) : w (aux_sym_3 D δ a k) < aux_sym_2 * N ^ 3 := by
  have hb : ∀ i, w (aux_sym_634 k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := aux_eq_lem_9944 a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (aux_sym_68 D (aux_sym_634 k a) i j) ≤ aux_sym_2 * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := aux_eq_lem_9944 a k i
    obtain ⟨j', hj⟩ := aux_eq_lem_9944 a k j
    unfold aux_sym_68; rw [hi, hj]; exact aux_sym_7039 i' j'
  have hE : 0 < aux_sym_2 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (aux_sym_634 k a 1 * aux_sym_634 k a 2) < N * N := by
    rw [map_mul]
    rcases aux_sym_4595 with h | h
    · exact aux_lt_lem_1080 h (hb 2) hN
    · rw [mul_comm (w _)]; exact aux_lt_lem_1080 h (hb 1) hN
  have hT : w (aux_sym_634 k a 1 * aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3 * aux_sym_68 D (aux_sym_634 k a) 2 3) <
      aux_sym_2 ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (aux_sym_2 * N ^ 2) * (aux_sym_2 * N ^ 2) :=
          aux_lt_lem_1080 (aux_lt_lem_1080 h12 (hp 1 3) hE) (hp 2 3) hE
      _ = aux_sym_2 ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (aux_sym_3 D δ a k ^ 2) < aux_sym_2 ^ 2 * N ^ 6 := by
    rw [← eq_of_derivation_lem_670 D δ a k,
      show aux_sym_3 D δ (aux_sym_634 k a) 0 ^ 2 = (aux_sym_3 D δ (aux_sym_634 k a) 0 ^ 2 + aux_sym_634 k a 1 * aux_sym_634 k a 2 *
        aux_sym_68 D (aux_sym_634 k a) 1 3 * aux_sym_68 D (aux_sym_634 k a) 2 3) - aux_sym_634 k a 1 * aux_sym_634 k a 2 *
        aux_sym_68 D (aux_sym_634 k a) 1 3 * aux_sym_68 D (aux_sym_634 k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ h_step_13830 hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem lt_of_valuation_derivation_lem_51 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N aux_sym_2 : Γ) (hN : 0 < N)
    (hep : 0 < aux_sym_2) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (aux_sym_7039 : ∀ i j, w (aux_sym_68 D a i j) ≤ aux_sym_2 * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * aux_sym_68 D a r 0 + a 1 ^ 7 * aux_sym_68 D a r 1 + a 2 ^ 7 * aux_sym_68 D a r 2 +
      a 3 ^ 7 * aux_sym_68 D a r 3 - a s ^ 7 * aux_sym_68 D a r s) : w X < N ^ 7 * (aux_sym_2 * N ^ 2) := by
  have hE : 0 < N ^ 7 * (aux_sym_2 * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have h_step_12338 : ∀ l, w (a l ^ 7 * aux_sym_68 D a r l) ≤ N ^ 7 * (aux_sym_2 * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (aux_sym_7039 r l)
  have hsum : w (a 0 ^ 7 * aux_sym_68 D a r 0 + a 1 ^ 7 * aux_sym_68 D a r 1 + a 2 ^ 7 * aux_sym_68 D a r 2 +
      a 3 ^ 7 * aux_sym_68 D a r 3) < N ^ 7 * (aux_sym_2 * N ^ 2) := by
    rw [show a 0 ^ 7 * aux_sym_68 D a r 0 + a 1 ^ 7 * aux_sym_68 D a r 1 + a 2 ^ 7 * aux_sym_68 D a r 2 +
        a 3 ^ 7 * aux_sym_68 D a r 3 = 2 * (a 1 ^ 7 * aux_sym_68 D a r 1 + a 2 ^ 7 * aux_sym_68 D a r 2) by
        linear_combination eq_zero_of_derivation_lem_88 D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * aux_sym_68 D a r 1 + a 2 ^ 7 * aux_sym_68 D a r 2) ≤
          w 2 * (N ^ 7 * (aux_sym_2 * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h_step_12338 1) (h_step_12338 2)) zero_le
      _ < N ^ 7 * (aux_sym_2 * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have h_step_41736 : w (a s ^ 7 * aux_sym_68 D a r s) < N ^ 7 * (aux_sym_2 * N ^ 2) := by
    rw [map_mul, map_pow]
    exact aux_lt_lem_1080 (pow_lt_pow_left₀ hs zero_le (by norm_num)) (aux_sym_7039 r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum h_step_41736

theorem lt_of_valuation_lem_154 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have h_step_21241 : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h_step_21241 1) (h_step_21241 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem lt_of_valuation_derivation_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N aux_sym_2 : Γ) (hep : 0 < aux_sym_2)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = aux_sym_2) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (aux_sym_68 D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < aux_sym_2) := by
  have h_step_10197 : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [h_step_10197]; exact hU), h_step_10197]
  have h_step_1831 : w (2 * (e * (a i ^ 8 + a j ^ 8))) < aux_sym_2 := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show aux_sym_68 D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [eq_of_derivation_lem_735]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem lt_of_derivation_alg_hom_lem_3 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (hk : ∃ k, S.aux_sym_6643 (a k) < aux_sym_4 S.aux_sym_6643 a)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) :
    ∃ e : F, S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.aux_sym_6643 x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.aux_sym_6643 (a i) ≤ aux_sym_4 S.aux_sym_6643 a := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ i)
  have hN : 0 < aux_sym_4 S.aux_sym_6643 a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, aux_sym_4595⟩ := hk
  have htop : ∀ i, i ≠ s → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := fun i hi => by
    have h := h_step_16059 i s hi
    rcases le_total (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt aux_sym_4595)
    · rwa [max_eq_left h'] at h
  have h_step_41183 : aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := by
    unfold aux_sym_2
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := fun i j => by
    rw [h_step_41183]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_4308 : 0 < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.aux_sym_8187 0 1 (by decide))) (aux_sym_7039 0 1)
  have hep : 0 < aux_sym_2 D S.aux_sym_6643 a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at h_step_4308
    exact lt_irrefl _ h_step_4308
  have h_step_19212 : (∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
    have h' := h q.1 q.2
    rw [h_step_41183, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold aux_sym_6281 at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have h_step_46373 := fun k hk => lt_of_valuation_derivation_lem_43 D S.aux_sym_6643 S.δ0 a k h2 hN hep hk (h_step_13830 k)
  fin_cases s
  · have hs0 : S.aux_sym_6643 (a 0) < aux_sym_4 S.aux_sym_6643 a := aux_sym_4595
    obtain ⟨e, hwe, h_step_12536, h_step_36347, h_step_51273⟩ := lt_of_valuation_lem_43 S.aux_sym_6643 (aux_sym_4 S.aux_sym_6643 a)
      (aux_sym_2 D S.aux_sym_6643 a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (aux_sym_68 D a 1 2)
      (aux_sym_68 D a 1 3) (aux_sym_68 D a 2 3) (aux_sym_68 D a 0 1) (aux_sym_68 D a 0 2)
      (aux_sym_68 D a 0 3) (aux_sym_3 D S.δ0 a 0) (aux_sym_3 D S.δ0 a 1) (aux_sym_3 D S.δ0 a 2)
      (aux_sym_3 D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _)
      (fun h12 h13 h23 aux_sym_1386 aux_sym_5010 hq3 => h_step_19212 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [eq_of_derivation_lem_735, Valuation.map_neg]; assumption)
          | (simp [aux_sym_68]; exact h_step_4308))
      (eq_of_derivation_lem_249 D a 0 1 2)
      (eq_of_derivation_lem_249 D a 0 1 3)
      (eq_of_derivation_lem_249 D a 0 2 3) (hmi 0)
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 1 _ _ hN hep hle aux_sym_7039
        (h_step_46373 1 (htop 1 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 2 _ _ hN hep hle aux_sym_7039
        (h_step_46373 2 (htop 2 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (by
        have h := h_step_46373 3 (htop 3 (by decide))
        rw [eq_of_derivation_lem_670] at h
        convert h using 3
        simp [aux_sym_634, aux_sym_648, aux_sym_68]
        try ring)
      (fun h0 h1 h2' => lt_of_valuation_lem_79 S.aux_sym_6643 (fun k => a k * aux_sym_3 D S.δ0 a k) _
        (eq_zero_of_derivation_lem_110 D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 1 0 hs0 _
        (by unfold aux_sym_68; ring))
      (by
        have h := lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 2 0 hs0
          (a 3 ^ 7 * aux_sym_68 D a 2 3 - a 1 ^ 7 * aux_sym_68 D a 1 2) (by unfold aux_sym_68; ring)
        rw [add_comm]
        refine lt_of_valuation_lem_63 S.aux_sym_6643 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (aux_sym_7039 _ _))
      (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have h_step_49911 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_step_12536
    have h_step_41408 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_step_36347
    have h_step_49662 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_step_51273
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_step_49911.1
      | exact h_step_49911.2
      | exact h_step_41408.1
      | exact h_step_41408.2
      | exact h_step_49662.1
      | exact h_step_49662.2
  · have hs0 : S.aux_sym_6643 (a 1) < aux_sym_4 S.aux_sym_6643 a := aux_sym_4595
    obtain ⟨e, hwe, h_step_12536, h_step_36347, h_step_51273⟩ := lt_of_valuation_lem_43 S.aux_sym_6643 (aux_sym_4 S.aux_sym_6643 a)
      (aux_sym_2 D S.aux_sym_6643 a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (aux_sym_68 D a 0 3)
      (aux_sym_68 D a 0 2) (aux_sym_68 D a 3 2) (aux_sym_68 D a 1 0) (aux_sym_68 D a 1 3)
      (aux_sym_68 D a 1 2) (aux_sym_3 D S.δ0 a 1) (aux_sym_3 D S.δ0 a 0) (aux_sym_3 D S.δ0 a 3)
      (aux_sym_3 D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _)
      (fun h12 h13 h23 aux_sym_1386 aux_sym_5010 hq3 => h_step_19212 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [eq_of_derivation_lem_735, Valuation.map_neg]; assumption)
          | (simp [aux_sym_68]; exact h_step_4308))
      (eq_of_derivation_lem_249 D a 1 0 3)
      (eq_of_derivation_lem_249 D a 1 0 2)
      (eq_of_derivation_lem_249 D a 1 3 2) (hmi 1)
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 0 _ _ hN hep hle aux_sym_7039
        (h_step_46373 0 (htop 0 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 3 _ _ hN hep hle aux_sym_7039
        (h_step_46373 3 (htop 3 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (by
        have h := h_step_46373 2 (htop 2 (by decide))
        rw [eq_of_derivation_lem_670] at h
        convert h using 3
        simp [aux_sym_634, aux_sym_648, aux_sym_68]
        try ring)
      (fun h0 h1 h2' => lt_of_valuation_lem_79 S.aux_sym_6643 (fun k => a k * aux_sym_3 D S.δ0 a k) _
        (eq_zero_of_derivation_lem_110 D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 0 1 hs0 _
        (by unfold aux_sym_68; ring))
      (by
        have h := lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 3 1 hs0
          (a 2 ^ 7 * aux_sym_68 D a 3 2 - a 0 ^ 7 * aux_sym_68 D a 0 3) (by unfold aux_sym_68; ring)
        rw [add_comm]
        refine lt_of_valuation_lem_63 S.aux_sym_6643 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (aux_sym_7039 _ _))
      (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have h_step_49911 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_step_12536
    have h_step_41408 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_step_36347
    have h_step_49662 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_step_51273
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_step_49911.1
      | exact h_step_49911.2
      | exact h_step_41408.1
      | exact h_step_41408.2
      | exact h_step_49662.1
      | exact h_step_49662.2
  · have hs0 : S.aux_sym_6643 (a 2) < aux_sym_4 S.aux_sym_6643 a := aux_sym_4595
    obtain ⟨e, hwe, h_step_12536, h_step_36347, h_step_51273⟩ := lt_of_valuation_lem_43 S.aux_sym_6643 (aux_sym_4 S.aux_sym_6643 a)
      (aux_sym_2 D S.aux_sym_6643 a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (aux_sym_68 D a 0 3)
      (aux_sym_68 D a 0 1) (aux_sym_68 D a 3 1) (aux_sym_68 D a 2 0) (aux_sym_68 D a 2 3)
      (aux_sym_68 D a 2 1) (aux_sym_3 D S.δ0 a 2) (aux_sym_3 D S.δ0 a 0) (aux_sym_3 D S.δ0 a 3)
      (aux_sym_3 D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _)
      (fun h12 h13 h23 aux_sym_1386 aux_sym_5010 hq3 => h_step_19212 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [eq_of_derivation_lem_735, Valuation.map_neg]; assumption)
          | (simp [aux_sym_68]; exact h_step_4308))
      (eq_of_derivation_lem_249 D a 2 0 3)
      (eq_of_derivation_lem_249 D a 2 0 1)
      (eq_of_derivation_lem_249 D a 2 3 1) (hmi 2)
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 0 _ _ hN hep hle aux_sym_7039
        (h_step_46373 0 (htop 0 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 3 _ _ hN hep hle aux_sym_7039
        (h_step_46373 3 (htop 3 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (by
        have h := h_step_46373 1 (htop 1 (by decide))
        rw [eq_of_derivation_lem_670] at h
        convert h using 3
        simp [aux_sym_634, aux_sym_648, aux_sym_68]
        try ring)
      (fun h0 h1 h2' => lt_of_valuation_lem_79 S.aux_sym_6643 (fun k => a k * aux_sym_3 D S.δ0 a k) _
        (eq_zero_of_derivation_lem_110 D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 0 2 hs0 _
        (by unfold aux_sym_68; ring))
      (by
        have h := lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 3 2 hs0
          (a 1 ^ 7 * aux_sym_68 D a 3 1 - a 0 ^ 7 * aux_sym_68 D a 0 3) (by unfold aux_sym_68; ring)
        rw [add_comm]
        refine lt_of_valuation_lem_63 S.aux_sym_6643 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (aux_sym_7039 _ _))
      (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have h_step_49911 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_step_12536
    have h_step_41408 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_step_36347
    have h_step_49662 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_step_51273
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_step_49911.1
      | exact h_step_49911.2
      | exact h_step_41408.1
      | exact h_step_41408.2
      | exact h_step_49662.1
      | exact h_step_49662.2
  · have hs0 : S.aux_sym_6643 (a 3) < aux_sym_4 S.aux_sym_6643 a := aux_sym_4595
    obtain ⟨e, hwe, h_step_12536, h_step_36347, h_step_51273⟩ := lt_of_valuation_lem_43 S.aux_sym_6643 (aux_sym_4 S.aux_sym_6643 a)
      (aux_sym_2 D S.aux_sym_6643 a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (aux_sym_68 D a 1 2)
      (aux_sym_68 D a 1 0) (aux_sym_68 D a 2 0) (aux_sym_68 D a 3 1) (aux_sym_68 D a 3 2)
      (aux_sym_68 D a 3 0) (aux_sym_3 D S.δ0 a 3) (aux_sym_3 D S.δ0 a 1) (aux_sym_3 D S.δ0 a 2)
      (aux_sym_3 D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _) (aux_sym_7039 _ _)
      (fun h12 h13 h23 aux_sym_1386 aux_sym_5010 hq3 => h_step_19212 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [eq_of_derivation_lem_735, Valuation.map_neg]; assumption)
          | (simp [aux_sym_68]; exact h_step_4308))
      (eq_of_derivation_lem_249 D a 3 1 2)
      (eq_of_derivation_lem_249 D a 3 1 0)
      (eq_of_derivation_lem_249 D a 3 2 0) (hmi 3)
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 1 _ _ hN hep hle aux_sym_7039
        (h_step_46373 1 (htop 1 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (lt_of_valuation_derivation_lem_29 D S.aux_sym_6643 S.δ0 a 2 _ _ hN hep hle aux_sym_7039
        (h_step_46373 2 (htop 2 (by decide))) (by simp [aux_sym_634, aux_sym_648, hs0]))
      (by
        have h := h_step_46373 0 (htop 0 (by decide))
        rw [eq_of_derivation_lem_670] at h
        convert h using 3
        simp [aux_sym_634, aux_sym_648, aux_sym_68]
        try ring)
      (fun h0 h1 h2' => lt_of_valuation_lem_79 S.aux_sym_6643 (fun k => a k * aux_sym_3 D S.δ0 a k) _
        (eq_zero_of_derivation_lem_110 D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 1 3 hs0 _
        (by unfold aux_sym_68; ring))
      (by
        have h := lt_of_valuation_derivation_lem_51 D S.aux_sym_6643 a _ _ hN hep h2 hle aux_sym_7039 hs.eq 2 3 hs0
          (a 0 ^ 7 * aux_sym_68 D a 2 0 - a 1 ^ 7 * aux_sym_68 D a 1 2) (by unfold aux_sym_68; ring)
        rw [add_comm]
        refine lt_of_valuation_lem_63 S.aux_sym_6643 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (aux_sym_7039 _ _))
      (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have h_step_49911 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_step_12536
    have h_step_41408 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_step_36347
    have h_step_49662 := lt_of_valuation_derivation_lem_68 D S.aux_sym_6643 a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (lt_of_valuation_lem_154 S.aux_sym_6643 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_step_51273
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_step_49911.1
      | exact h_step_49911.2
      | exact h_step_41408.1
      | exact h_step_41408.2
      | exact h_step_49662.1
      | exact h_step_49662.2

theorem aux_lt_lem_503 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem lt_of_derivation_lem_140 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
  have hg0 : S.aux_sym_6643 g ≠ 0 := by simpa using hg
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (aux_sym_6360 (S.aux_sym_6643 g)) (aux_sym_6360 (S.aux_sym_6643 h)) with hl | hl | hl
  · exact hl
  · exact absurd (aux_sym_5763 hg0 aux_sym_8602 hl (by rw [S.aux_sym_4058, S.aux_sym_4058])) (ne_of_lt hgh)
  · exact absurd (aux_lt_lem_503 aux_sym_8602 hg0 hl) (not_lt_of_gt hgh)

theorem eq_of_derivation_lem_612 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g g' : F} (h : S.aux_sym_6643 (g' - g) < S.aux_sym_6643 g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := lt_of_derivation_lem_140 S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    aux_lt_lem_503 (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem lt_of_derivation_lem_96 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact aux_lt_lem_503 (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact lt_of_derivation_lem_140 S hg hh hgh)

theorem lt_of_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.aux_sym_6643 2 < S.aux_sym_6643 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := lt_of_derivation_lem_96 S hs d
  rwa [map_one] at this


theorem eq_of_derivation_lem_782 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) (hj : S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (aux_sym_68 D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (eq_of_derivation_lem_612 S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem alg_hom_le_of_derivation_lem_19 (h_step_24630 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) :
    aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ≤ X ^ 2 ∧
      auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (h_step_24630 K F D (S.w d) (S.δ d) a _ (lt_of_derivation_lem_14 S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem aux_eq_lem_6591 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_9748 (γ * γ') = aux_sym_9748 γ + aux_sym_9748 γ' ∧ aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem aux_le_lem_9135 {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 X)
    (aux_sym_1338 : aux_sym_9748 X = 0) (h0 : 0 ≤ aux_sym_9748 γ) : γ ≤ X :=
  (aux_sym_85 h hX hl).mpr (by omega)

theorem eq_of_valuation_lem_100 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem finset_eq_lem_43 {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem eq_of_valuation_derivation_lem_323 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    aux_sym_4 w b = aux_sym_4 w a ∧ aux_sym_2 D w b = aux_sym_2 D w a := by
  have aux_sym_6589 : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (aux_sym_68 D b i j) = w (aux_sym_68 D a (σ i) (σ j)) := by
    intro i j
    have e : aux_sym_68 D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * aux_sym_68 D a (σ i) (σ j) := by
      simp only [aux_sym_68, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : aux_sym_4 w b = aux_sym_4 w a := finset_eq_lem_43 _ _ σ aux_sym_6589
  refine ⟨hN, ?_⟩
  unfold aux_sym_2
  rw [hN, finset_eq_lem_43 (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem alg_hom_eq_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, aux_sym_78 a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩

theorem alg_hom_eq_of_valuation_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    aux_sym_4 w (aux_sym_78 a (algebraMap K F z) q) = aux_sym_4 w a ∧ aux_sym_2 D w (aux_sym_78 a (algebraMap K F z) q) = aux_sym_2 D w a := by
  obtain ⟨σ, c, hc, hb⟩ := alg_hom_eq_lem_88 a z q
  have hu : w (algebraMap K F z) = 1 :=
    eq_of_valuation_lem_100 w (by rw [← map_pow, hz, map_neg, map_one])
  refine eq_of_valuation_derivation_lem_323 D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem le_of_derivation_lem_22 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.aux_sym_6643 (a i ^ 4 * a j ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 := by
  have hi : S.aux_sym_6643 (a i) ≤ aux_sym_4 S.aux_sym_6643 a :=
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ i)
  have hj : S.aux_sym_6643 (a j) ≤ aux_sym_4 S.aux_sym_6643 a :=
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem eq_of_derivation_lem_55 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hy : S.aux_sym_6643 y = aux_sym_4 S.aux_sym_6643 a ^ 8) (hc : S.aux_sym_6643 c ≤ aux_sym_4 S.aux_sym_6643 a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine eq_of_derivation_lem_612 S ?_ d
  have h2 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < aux_sym_4 S.aux_sym_6643 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.aux_sym_6643 2 * S.aux_sym_6643 c ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_le_mul' le_rfl hc
    _ < aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem eq_of_derivation_lem_257 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0) (hP : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eq_of_derivation_lem_55 S a _ _ _ hN hy (le_of_derivation_lem_22 S a 0 1) (by ring) d
  · exact eq_of_derivation_lem_55 S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_derivation_lem_22 S a 2 2)
        (le_of_derivation_lem_22 S a 0 0)) (le_of_derivation_lem_22 S a 0 1))
      (by linear_combination heq) d

theorem eq_of_derivation_lem_790 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0) (hR : S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.aux_sym_6643 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eq_of_derivation_lem_55 S a _ _ _ hN hy (le_of_derivation_lem_22 S a 0 2) (by ring) d
  · exact eq_of_derivation_lem_55 S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_derivation_lem_22 S a 1 1)
        (le_of_derivation_lem_22 S a 0 0)) (le_of_derivation_lem_22 S a 0 2))
      (by linear_combination heq) d

theorem eq_of_derivation_lem_348 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0) (hQ : S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.aux_sym_6643 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eq_of_derivation_lem_55 S a _ _ _ hN hy (le_of_derivation_lem_22 S a 1 2) (by ring) d
  · exact eq_of_derivation_lem_55 S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (le_of_derivation_lem_22 S a 1 2)
      (by linear_combination heq) d

theorem eq_of_valuation_lem_56 {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 aux_sym_6390 aux_sym_4540 aux_sym_9513 aux_sym_8256 : F) (h1 : w (e * aux_sym_4540) = w L1) (h2 : w (e * aux_sym_9513) = w L2)
    (h3 : w (e * aux_sym_8256) = w aux_sym_6390) (aux_sym_8118 : w aux_sym_4540 = w P ^ 2) (aux_sym_3777 : w aux_sym_9513 = w R ^ 2)
    (h_step_832 : w aux_sym_8256 = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w aux_sym_6390 ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w aux_sym_6390 := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, aux_sym_8118, aux_sym_3777, h_step_832, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem le_of_derivation_lem_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0) (X : Γ)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (aux_sym_8910 : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) (hj : S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a)
    (hk : S.aux_sym_6643 (a k) = aux_sym_4 S.aux_sym_6643 a) (hl : S.aux_sym_6643 (a l) = aux_sym_4 S.aux_sym_6643 a)
    (hm : S.aux_sym_6643 (a m) = aux_sym_4 S.aux_sym_6643 a) (hn : S.aux_sym_6643 (a n) = aux_sym_4 S.aux_sym_6643 a)
    (hG : S.w d (aux_sym_68 D a i j / (a i * a j)) ^ 2 * S.w d (aux_sym_68 D a k l / (a k * a l)) *
      S.w d (aux_sym_68 D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (aux_sym_68 D a i j / (a i * a j)) * S.w d (aux_sym_68 D a k l / (a k * a l)) ^ 2 *
      S.w d (aux_sym_68 D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have h_step_17190 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_4374 : k ≠ l := by rcases aux_sym_8910 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_54272 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := eq_of_valuation_lem_56 (S.w d) e _ _ _ _ _ _ _ _ _
    (eq_of_derivation_lem_782 S a e he i j h_step_17190 hi hj d)
    (eq_of_derivation_lem_782 S a e he k l h_step_4374 hk hl d)
    (eq_of_derivation_lem_782 S a e he m n h_step_54272 hm hn d)
    (eq_of_derivation_lem_257 S a heq hN h1.1 i j hij d)
    (eq_of_derivation_lem_790 S a heq hN h1.2.1 k l aux_sym_8910 d)
    (eq_of_derivation_lem_348 S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem eq_zero_of_valuation_lem_8 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (h_step_16059 : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = aux_sym_4 w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = aux_sym_4 w a ∧ w (a j) = aux_sym_4 w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = aux_sym_4 w a ∧ w (a j) = aux_sym_4 w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = aux_sym_4 w a ∧ w (a j) = aux_sym_4 w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = aux_sym_4 w a ∨ w (a j) = aux_sym_4 w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [h_step_16059 i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have h_step_29344 := t 0 1 (by decide)
  have h_step_32452 := t 0 2 (by decide)
  have h_step_53780 := t 0 3 (by decide)
  have h_step_4600 := t 1 2 (by decide)
  have h_step_6516 := t 1 3 (by decide)
  have h_step_33917 := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = aux_sym_4 w a
    · by_cases h1 : w (a 1) = aux_sym_4 w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, h_step_4600.resolve_left h1, h_step_6516.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, h_step_32452.resolve_left h0, h_step_53780.resolve_left h0⟩
  · by_cases h0 : w (a 0) = aux_sym_4 w a
    · by_cases h2 : w (a 2) = aux_sym_4 w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, h_step_4600.resolve_right h2, h_step_33917.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, h_step_29344.resolve_left h0, h_step_53780.resolve_left h0⟩
  · by_cases h1 : w (a 1) = aux_sym_4 w a
    · by_cases h2 : w (a 2) = aux_sym_4 w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, h_step_32452.resolve_right h2, h_step_33917.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, h_step_29344.resolve_right h1, h_step_6516.resolve_left h1⟩

namespace IntermediateFieldValuationNs50

theorem aux_le_lem_2811 {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (h_step_13302 : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (aux_sym_5944 : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at aux_sym_5944
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := aux_sym_5944
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' h_step_13302 le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem eq_of_valuation_lem_238 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, aux_sym_4 w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem ne_zero_of_valuation_lem_35 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : aux_sym_4 w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem eq_of_valuation_lem_312 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (aux_sym_6589 : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra aux_sym_8036
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne aux_sym_6589 aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra aux_sym_8036
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem eq_of_derivation_lem_749 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (aux_sym_3759 : Γ)
    (hmax : max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_3759) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.aux_sym_6643 (a c) = aux_sym_3759 ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) with h | h | h
  · have hd := lt_of_derivation_lem_96 S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.aux_sym_6643 (a i) = aux_sym_3759 := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := lt_of_derivation_lem_96 S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem eq_of_derivation_lem_156 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = aux_sym_4 (S.w d) a) : S.aux_sym_6643 (a t) = aux_sym_4 S.aux_sym_6643 a := by
  obtain ⟨k, hk⟩ := eq_of_valuation_lem_238 S.aux_sym_6643 a
  refine le_antisymm (Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := lt_of_derivation_lem_96 S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem eq_of_derivation_lem_715 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hP : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.aux_sym_6643 (a 1) ≤ aux_sym_4 S.aux_sym_6643 a :=
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 1)
  have hc : S.aux_sym_6643 (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact eq_of_derivation_lem_55 S a _ _ _ hN hy hc (by ring) d

theorem lt_of_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hP : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.aux_sym_6643 (a c) ≤ aux_sym_4 S.aux_sym_6643 a :=
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ c)
  have hpos : 0 < aux_sym_4 S.aux_sym_6643 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.aux_sym_6643 (4 * a c ^ 8) < S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 2 * S.aux_sym_6643 (a c) ^ 8 ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := lt_of_derivation_lem_96 S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem le_of_valuation_derivation_lem_89 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : aux_sym_4 w a ≠ 0) (h_step_20824 : aux_sym_4 w b = aux_sym_4 w a) (h_step_30244 : aux_sym_2 D w b = aux_sym_2 D w a)
    (hbe : w (aux_sym_246 b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * aux_sym_4 w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (aux_sym_68 D a i j / (a i * a j)) = w e * aux_sym_4 w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (aux_sym_5944 : aux_sym_7 D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have h_step_13302 : w (a 0 ^ 4 - a 1 ^ 4) ≤ aux_sym_4 w a ^ 4 := by
    have h0 : w (a 0) ≤ aux_sym_4 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ aux_sym_4 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (aux_sym_68 D a i j) = w e * aux_sym_4 w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * aux_sym_4 w a ^ 8 * max (w (b 0)) (w (b 1)) * aux_sym_4 w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / aux_sym_4 w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold aux_sym_7 aux_sym_5 aux_sym at aux_sym_5944
  rw [h_step_30244, h_step_20824, hbe] at aux_sym_5944
  have h := aux_le_lem_2811 hN hm0 hp h_step_13302 hε hq' aux_sym_5944
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem le_of_derivation_alg_hom_lem_25 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)))
    (hc : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨h_step_20824, h_step_30244⟩ := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (0, s)
  have hN := ne_zero_of_valuation_lem_35 (S.w d) a (hs.ne 0)
  have aux_sym_6804 := ne_zero_of_valuation_lem_35 S.aux_sym_6643 a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 aux_sym_6804 h'.symm
  have hpos : aux_sym_7 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) aux_sym_5944
  have hem : max (S.w d (aux_sym_78 a (algebraMap K F z) (0, s) 0))
      (S.w d (aux_sym_78 a (algebraMap K F z) (0, s) 1)) < aux_sym_4 (S.w d) a := by
    unfold aux_sym at hc
    rw [h_step_20824, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have h_step_16647 := eq_of_derivation_lem_715 S a aux_sym_6804 h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ aux_sym_4 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := eq_of_valuation_lem_238 (S.w d) a
  have h_step_54209 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : aux_sym_78 a (algebraMap K F z) (0, false) = a := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
    rw [hb] at hem hpos h_step_20824 h_step_30244
    have hx : S.w d (a 0) < aux_sym_4 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < aux_sym_4 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = aux_sym_4 (S.w d) a ∨ S.w d (a 1) = aux_sym_4 (S.w d) a ∨
        S.w d (a 2) = aux_sym_4 (S.w d) a ∨ S.w d (a 3) = aux_sym_4 (S.w d) a := by
      rcases h_step_54209 with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := eq_of_valuation_lem_312 (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have h_step_53852 := eq_of_derivation_lem_156 S a 2 d h2
    obtain ⟨c, h_step_27785, hc0, hcd⟩ := eq_of_derivation_lem_749                     S a 0 1 _ (h_step_16059 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have aux_sym_514 : c ≠ 2 := by rcases h_step_27785 with rfl | rfl <;> decide
    have hL : S.w d (aux_sym_68 D a c 2 / (a c * a 2)) = S.w d e * aux_sym_4 (S.w d) a ^ 8 := by
      rw [← eq_of_derivation_lem_782 S a e he c 2 aux_sym_514 hc0 h_step_53852 d,          map_mul]
      rcases h_step_27785 with rfl | rfl
      · rw [eq_of_derivation_lem_790 S a hs.eq aux_sym_6804 h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [eq_of_derivation_lem_348 S a hs.eq aux_sym_6804 h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine le_of_valuation_derivation_lem_89 D (S.w d) a a e X c 2 hN                      h_step_20824 h_step_30244 h_step_16647
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact lt_of_derivation_lem_71 S a aux_sym_6804                  h1.1 c d) hpos
  · have hb : aux_sym_78 a (algebraMap K F z) (0, true) = aux_sym_648 a := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
    have aux_sym_989 : aux_sym_648 a 0 = a 2 := rfl
    have hb1 : aux_sym_648 a 1 = a 3 := rfl
    rw [hb] at hem hpos h_step_20824 h_step_30244
    rw [aux_sym_989, hb1] at hem
    have hx : S.w d (a 2) < aux_sym_4 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < aux_sym_4 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = aux_sym_4 (S.w d) a ∨ S.w d (a 3) = aux_sym_4 (S.w d) a ∨
        S.w d (a 0) = aux_sym_4 (S.w d) a ∨ S.w d (a 1) = aux_sym_4 (S.w d) a := by
      rcases h_step_54209 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, h_step_48525⟩ := eq_of_valuation_lem_312 (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have h_step_28244 := eq_of_derivation_lem_156 S a 0 d h0
    obtain ⟨c, h_step_27785, hc0, hcd⟩ := eq_of_derivation_lem_749 S a 2                      3 _ (h_step_16059 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h_step_48525]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        h_step_48525]
    have aux_sym_514 : (0 : Fin 4) ≠ c := by rcases h_step_27785 with rfl | rfl <;> decide
    have hL : S.w d (aux_sym_68 D a 0 c / (a 0 * a c)) = S.w d e * aux_sym_4 (S.w d) a ^ 8 := by
      rw [← eq_of_derivation_lem_782 S a e he 0 c aux_sym_514 h_step_28244 hc0 d, map_mul]
      rcases h_step_27785 with rfl | rfl
      · rw [eq_of_derivation_lem_790 S a hs.eq aux_sym_6804 h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [eq_of_derivation_lem_348 S a hs.eq aux_sym_6804 h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : aux_sym_246 (aux_sym_648 a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold aux_sym_246
      rw [aux_sym_989, hb1]
      linear_combination (-1 : F) * hs.eq
    refine le_of_valuation_derivation_lem_89 D (S.w d) a (aux_sym_648 a) e X 0                        c hN h_step_20824 h_step_30244
      (by rw [hbe]; exact h_step_16647)
      (by rw [aux_sym_989]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [aux_sym_989, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [aux_sym_989, hb1, ← hcd]; exact lt_of_derivation_lem_71 S a                   aux_sym_6804 h1.1 c d) hpos

theorem aux_le_lem_3705 (ε N m r p q aux_sym_2 h_step_50901 aux_sym_4648 X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ aux_sym_2 * N ^ 2) (hnb : h_step_50901 * N ^ 8 = r ^ 2)
    (h4 : aux_sym_4648 * m ^ 8 ≤ r ^ 2)
    (aux_sym_5944 : aux_sym_2 ^ 4 * h_step_50901 ^ 2 / ((m / N) ^ 4 * max h_step_50901 (aux_sym_4648 * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (h_step_45546 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have h_step_22137 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_53090 : h_step_50901 ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have h_step_54988 : max h_step_50901 (aux_sym_4648 * (m / N) ^ 8) = h_step_50901 := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ h_step_22137, hnb]
    exact h4
  rw [h_step_54988] at aux_sym_5944
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have h_step_20194 : ε * N ^ 8 * (m / N) ≤ aux_sym_2 := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ aux_sym_2 * N ^ 2 := hep
  generalize m / N = t at aux_sym_5944 h_step_20194 ht
  have hden : (0 : Γ) < t ^ 4 * h_step_50901 := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) h_step_53090)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ aux_sym_5944
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * h_step_50901)
        = ε ^ 4 * N ^ 24 * t ^ 4 * h_step_50901 * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * h_step_50901 ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ aux_sym_2 ^ 4 * h_step_50901 ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le h_step_20194 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl h_step_45546)) hq

theorem lt_of_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (aux_sym_8910 : k ≠ l)
    (huv : u ≠ v) (aux_sym_3246 : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < aux_sym_4 (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a ∧ S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a ∧
      S.w d (a j) = aux_sym_4 (S.w d) a ∧ S.w d (a i) < aux_sym_4 (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ aux_sym_4 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_step_35814 : ∀ t, S.aux_sym_6643 (a t) ≤ aux_sym_4 S.aux_sym_6643 a := fun t =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < aux_sym_4 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < aux_sym_4 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have h_step_21241 : ∀ t, S.w d (a t) < aux_sym_4 (S.w d) a → S.w d (a t ^ 8) < aux_sym_4 (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < aux_sym_4 (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h_step_21241 k hk) (h_step_21241 l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < aux_sym_4 (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < aux_sym_4 (S.w d) a ^ 8 →
      S.w d (a x) = aux_sym_4 (S.w d) a → S.w d (a y) = aux_sym_4 (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := h_step_21241 y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : aux_sym_4 (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = aux_sym_4 (S.w d) a ∧ S.w d (a v) = aux_sym_4 (S.w d) a := by
    rcases aux_sym_3246 t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.aux_sym_6643 (a x) = aux_sym_4 S.aux_sym_6643 a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.aux_sym_6643 (a x) < aux_sym_4 S.aux_sym_6643 a := lt_of_le_of_ne (h_step_35814 x) hx
    have hy : S.aux_sym_6643 (a y) = aux_sym_4 S.aux_sym_6643 a := by
      rcases max_choice (S.aux_sym_6643 (a x)) (S.aux_sym_6643 (a y)) with e | e <;> rw [h_step_16059 x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (lt_of_derivation_lem_96 S
      (show S.aux_sym_6643 (a x) < S.aux_sym_6643 (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, h_step_47659, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a := by
    rcases max_choice (S.aux_sym_6643 (a u)) (S.aux_sym_6643 (a v)) with e | e <;> rw [h_step_16059 u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have h_step_4516 : S.w d (a j) = aux_sym_4 (S.w d) a := by
    rcases h_step_47659 with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm aux_sym_8910) h, hj0, h_step_4516, hl, max_eq_right h⟩
    rcases h_step_47659 with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l aux_sym_8910 h, hj0, h_step_4516, hk, max_eq_left h⟩
    rcases h_step_47659 with rfl | rfl
    exacts [hku, hkv]

theorem eq_of_derivation_lem_587 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hR : S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.aux_sym_6643 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact eq_of_derivation_lem_55 S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (le_of_derivation_lem_22 S a 0 2) (le_of_derivation_lem_22 S a 2 2))
    (by ring) d

theorem le_of_derivation_lem_73 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (aux_sym_8036 : ∀ i, a i ≠ 0) (e : F)
    (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (i j : Fin 4) (hij : i ≠ j) (aux_sym_8999 : S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) (hj0 : S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a)
    (d : S.Dir) (h_step_4516 : S.w d (a j) = aux_sym_4 (S.w d) a) (aux_sym_8526 : S.w d (a i) < aux_sym_4 (S.w d) a) :
    S.w d e * aux_sym_4 (S.w d) a ^ 8 * S.w d (a i) * aux_sym_4 (S.w d) a ≤
      aux_sym_2 D (S.w d) a * aux_sym_4 (S.w d) a ^ 2 := by
  have hl := eq_of_derivation_lem_782 S a e he i j hij aux_sym_8999 hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = aux_sym_4 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h_step_4516]
    rw [map_pow, map_pow, h_step_4516]
    exact pow_lt_pow_left₀ aux_sym_8526 zero_le (by norm_num)
  have hN : aux_sym_4 (S.w d) a ≠ 0 := by rw [← h_step_4516]; simpa using aux_sym_8036 j
  have aux_sym_7039 : S.w d (aux_sym_68 D a i j) =
      S.w d e * aux_sym_4 (S.w d) a ^ 8 * S.w d (a i) * aux_sym_4 (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (aux_sym_8036 i) (aux_sym_8036 j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (aux_sym_68 D a i j) hm, map_mul, ← hl, map_mul, h_step_4516]
    simp only [mul_assoc]
  rw [← aux_sym_7039]
  unfold aux_sym_2
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem le_of_derivation_alg_hom_lem_15 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)))
    (hc : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have aux_sym_8036 := hs.ne
  obtain ⟨h_step_16038, h_step_8288⟩ := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (1, s)
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 0)))
      (Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ aux_sym_4 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_step_3918 : aux_sym_4 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 0))) (hle 0)).ne'
  have h_step_12408 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact aux_sym_6804 ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (aux_sym_78 a (algebraMap K F z) (1, s) 0))
      (S.w d (aux_sym_78 a (algebraMap K F z) (1, s) 1)) < aux_sym_4 (S.w d) a := by
    have h' := hc
    unfold aux_sym at h'
    rwa [h_step_16038, div_lt_one₀ (zero_lt_iff.mpr h_step_3918)] at h'
  obtain ⟨i, j, hij, aux_sym_8999, hj0, h_step_4516, aux_sym_8526, h_step_54988, hbe⟩ : ∃ i j, i ≠ j ∧
      S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a ∧ S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a ∧
      S.w d (a j) = aux_sym_4 (S.w d) a ∧ S.w d (a i) < aux_sym_4 (S.w d) a ∧
      max (S.w d (aux_sym_78 a (algebraMap K F z) (1, s) 0))
        (S.w d (aux_sym_78 a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (aux_sym_246 (aux_sym_78 a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : aux_sym_78 a (algebraMap K F z) (1, false) 0 = a 0 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      have e1 : aux_sym_78 a (algebraMap K F z) (1, false) 1 = a 2 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      have aux_sym_8738 : aux_sym_246 (aux_sym_78 a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [aux_sym_246, aux_sym_78, aux_sym_389, aux_sym_425]
      rw [e0, e1] at hc' ⊢
      rw [aux_sym_8738, eq_of_derivation_lem_587 S a aux_sym_6804 h1.2.1 d]
      obtain ⟨i, j, h⟩ := lt_of_derivation_lem_5 S a h_step_16059 d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : aux_sym_78 a (algebraMap K F z) (1, true) 0 = a 1 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have e1 : aux_sym_78 a (algebraMap K F z) (1, true) 1 = a 3 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have aux_sym_8738 : aux_sym_246 (aux_sym_78 a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [aux_sym_246, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [aux_sym_8738, eq_of_derivation_lem_587 S a aux_sym_6804 h1.2.1 d]
      obtain ⟨i, j, h⟩ := lt_of_derivation_lem_5 S a h_step_16059 d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have h_step_14199 : aux_sym_7 D (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold aux_sym_2658; exact le_max_of_le_left (le_max_right _ _)) aux_sym_5944
  unfold aux_sym_7 aux_sym at h_step_14199
  rw [h_step_8288, h_step_16038, h_step_54988] at h_step_14199
  have hnb : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) * aux_sym_4 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold aux_sym_5
    rw [h_step_16038, div_mul_cancel₀ _ (pow_ne_zero _ h_step_3918), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.aux_sym_6643 (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have h_step_6129 : S.aux_sym_6643 (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.aux_sym_6643 (4 * a i ^ 8) < S.aux_sym_6643 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, aux_sym_8999, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)) h_step_6129
    have h' := lt_of_derivation_lem_96 S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have h_step_20334 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ aux_sym_4 (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (aux_sym_8036 i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_12408
  have h_step_20283 := aux_le_lem_3705 (S.w d e) (aux_sym_4 (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (aux_sym_2 D (S.w d) a) (aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s))) (S.w d 4) X h_step_3918 hm0 hr0
    (le_of_derivation_lem_73 S a aux_sym_8036 e he i j hij aux_sym_8999 hj0 d h_step_4516 aux_sym_8526) hnb h4 h_step_14199
    (h_step_20334 0 1) (h_step_20334 1 2) (h_step_20334 0 2)
  simp only [map_mul, map_pow]
  exact h_step_20283

theorem eq_of_valuation_lem_228 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (aux_sym_6589 : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra aux_sym_8036
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne aux_sym_6589 aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra aux_sym_8036
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem eq_of_valuation_lem_417 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem eq_of_derivation_lem_542 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.aux_sym_6643 (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.aux_sym_6643 (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.aux_sym_6643 (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have aux_sym_6598 : S.aux_sym_6643 (a i) = N ∨ S.aux_sym_6643 (a j) = N := by
    rcases max_choice (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.aux_sym_6643 (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := aux_sym_6598.resolve_left hx
      have hlt : S.aux_sym_6643 (a i) < S.aux_sym_6643 (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (lt_of_derivation_lem_96 S hlt d))
  · by_cases hy : S.aux_sym_6643 (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := aux_sym_6598.resolve_right hy
      have hlt : S.aux_sym_6643 (a j) < S.aux_sym_6643 (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (lt_of_derivation_lem_96 S hlt d))

theorem le_of_derivation_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_8036 : ∀ i, a i ≠ 0) (X : Γ)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hQ : S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < aux_sym_4 (S.w d) a)
    (hpos : aux_sym_2 D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / aux_sym_4 (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / aux_sym_4 (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / aux_sym_4 (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / aux_sym_4 (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using aux_sym_8036 0))
      (Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0))).ne'
  have h_step_3918 : aux_sym_4 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using aux_sym_8036 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have h_step_2072 : ∀ i, S.w d (a i) ≤ aux_sym_4 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < aux_sym_4 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have aux_sym_514 : S.w d (a c2) < aux_sym_4 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, aux_sym_8999⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have h_step_3861 : aux_sym_4 (S.w d) a = S.w d (a i0) := aux_sym_8999
  have aux_sym_3246 : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = aux_sym_4 (S.w d) a ∨ S.w d (a t2) = aux_sym_4 (S.w d) a := by
    rcases aux_sym_3246 i0 with h | h | h | h <;> subst h
    · exact absurd h_step_3861.symm (ne_of_lt hc1)
    · exact absurd h_step_3861.symm (ne_of_lt aux_sym_514)
    · exact Or.inl h_step_3861.symm
    · exact Or.inr h_step_3861.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨aux_sym_799, aux_sym_4050⟩ := eq_of_valuation_lem_228 (S.w d) _ _ _ _ _ heq' hc1 aux_sym_514 (h_step_2072 t1)
    (h_step_2072 t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(eq_of_valuation_lem_417 _ _ _ _ hc1 aux_sym_799).1,
        (eq_of_valuation_lem_417 _ _ _ _ hc1 aux_sym_4050).1⟩
    · exact ⟨(eq_of_valuation_lem_417 _ _ _ _ aux_sym_514 aux_sym_799).2,
        (eq_of_valuation_lem_417 _ _ _ _ hc1 aux_sym_799).2⟩
  have h_step_19645 : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have h_step_42367 : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, aux_sym_7610, hc0, hcd⟩ := eq_of_derivation_lem_542 S a c1 c2 _ (h_step_16059 c1 c2 h_step_19645) d
  obtain ⟨t, htm, aux_sym_9449, -⟩ := eq_of_derivation_lem_542 S a t1 t2 _ (h_step_16059 t1 t2 h_step_42367) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases aux_sym_7610 with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = aux_sym_4 (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with h_step_20107
  set aux_sym_10849 := aux_sym_4 (S.w d) a with h_step_48537
  have hM : M ≠ 0 := by rw [← hcd]; simpa using aux_sym_8036 c
  have h_step_15032 : S.w d (a c) < aux_sym_10849 := by rw [hcd]; exact hc
  have h_step_21241 : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ h_step_15032 zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = aux_sym_10849 ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ h_step_21241, map_pow, htd]
  have hl := eq_of_derivation_lem_782 S a e he c t hct hc0 aux_sym_9449 d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have aux_sym_7039 : S.w d (aux_sym_68 D a c t) = S.w d e * aux_sym_10849 ^ 8 * (M * aux_sym_10849) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM h_step_3918)]
  have hep : S.w d e * aux_sym_10849 ^ 7 * M ≤ aux_sym_2 D (S.w d) a := by
    have h' : S.w d e * aux_sym_10849 ^ 7 * M = S.w d (aux_sym_68 D a c t) / aux_sym_10849 ^ 2 := by
      rw [aux_sym_7039]; field_simp
    rw [h']
    unfold aux_sym_2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := eq_of_derivation_lem_348 S a heq aux_sym_6804 hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have h_step_42869 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 aux_sym_6804 hQ.symm
  have h_step_17269 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using h_step_42869
  have h4 : S.aux_sym_6643 (4 : F) < 1 := by
    have h2 : S.aux_sym_6643 (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have aux_sym_4296 : S.aux_sym_6643 (4 * a c ^ 8) < S.aux_sym_6643 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)) h4
  have hdir := lt_of_derivation_lem_96 S aux_sym_4296 d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / aux_sym_10849 ^ 8) (S.w d 4 * (M / aux_sym_10849) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / aux_sym_10849 ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have aux_sym_8526 : (S.w d e * aux_sym_10849 ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / aux_sym_10849 ^ 8) ^ 2 /
      ((M / aux_sym_10849) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / aux_sym_10849 ^ 8)) =
      (S.w d e ^ 2 * (aux_sym_10849 ^ 4) ^ 2 * aux_sym_10849 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (aux_sym_10849 ^ 4) ^ 2 * aux_sym_10849 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← aux_sym_8526]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (aux_sym_2 D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (aux_sym_10849 ^ 4) ^ 2 * aux_sym_10849 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (aux_sym_10849 ^ 4) ^ 2 * aux_sym_10849 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem le_of_derivation_alg_hom_lem_35 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)))
    (hc : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := eq_of_valuation_lem_100 _ hz'
  obtain ⟨hnA, hep⟩ := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (2, s)
  have hpos : aux_sym_7 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) aux_sym_5944
  unfold aux_sym_7 at hpos
  rw [hep] at hpos
  have h_step_3918 : aux_sym_4 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have aux_sym_989 : aux_sym_78 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
    have hb1 : aux_sym_78 a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [aux_sym_78, aux_sym_389, aux_sym_425]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / aux_sym_4 (S.w d) a := by
      unfold aux_sym; rw [aux_sym_989, hb1, map_mul, hu, one_mul, hnA]
    have hnb : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / aux_sym_4 (S.w d) a ^ 8 := by
      unfold aux_sym_5 aux_sym_246; rw [aux_sym_989, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact le_of_derivation_lem_70 S a hs.eq hs.ne X h_step_16059 h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        h_step_3918)).mp hc) hpos
  · have aux_sym_989 : aux_sym_78 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
    have hb1 : aux_sym_78 a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / aux_sym_4 (S.w d) a := by
      unfold aux_sym; rw [aux_sym_989, hb1, map_mul, hu, one_mul, hnA]
    have hnb : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / aux_sym_4 (S.w d) a ^ 8 := by
      unfold aux_sym_5 aux_sym_246; rw [aux_sym_989, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact le_of_derivation_lem_70 S a hs.eq hs.ne X h_step_16059 h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       h_step_3918)).mp hc) hpos

theorem eq_of_valuation_lem_209 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_step_21241, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem eq_of_valuation_lem_197 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : aux_sym_4 w c ≠ 0) (h : ¬ aux_sym w c < 1) : max (w (c 0)) (w (c 1)) = aux_sym_4 w c := by
  have h0 : w (c 0) ≤ aux_sym_4 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ aux_sym_4 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold aux_sym
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem aux_eq_lem_4219 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : aux_sym_6360 (γ ^ n) = n * aux_sym_6360 γ := by
  induction n with
  | zero => simp [aux_sym_6360]; rfl
  | succ n ih =>
    rw [pow_succ, (aux_eq_lem_6591 (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem le_of_derivation_lem_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (h_step_17304 : max (S.w d (a 0)) (S.w d (a 1)) = aux_sym_4 (S.w d) a)
    (h_step_25355 : max (S.w d (a 2)) (S.w d (a 3)) = aux_sym_4 (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < aux_sym_4 (S.w d) a ^ 8)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) δ b ≤ X ^ 2) (h_step_13798 : aux_sym (S.w d) b = 1)
    (h_step_46344 : aux_sym_5 (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / aux_sym_4 (S.w d) a ^ 8)
    (h_step_55948 : aux_sym_6 D (S.w d) b =
      max (S.w d (aux_sym_68 D a 0 1)) (S.w d (aux_sym_68 D a 2 3)) / aux_sym_4 (S.w d) a ^ 2)
    (h_step_7206 : aux_sym_2 D (S.w d) b = aux_sym_2 D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    have : S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a :=
      Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using aux_sym_8036 0)) this)
  have h_step_41068 : S.w d (a 2 ^ 8 - a 3 ^ 8) < aux_sym_4 (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨h_step_31896, h_step_32168⟩ := eq_of_valuation_lem_209 (S.w d) _ _ _ h_step_17304 hbe
  obtain ⟨h_step_39082, h_step_12034⟩ := eq_of_valuation_lem_209 (S.w d) _ _ _ h_step_25355 h_step_41068
  have aux_sym_3246 : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : aux_sym_4 (S.w d) a ≠ 0 := by rw [← h_step_31896]; simpa using aux_sym_8036 0
  have h_step_16365 : 0 < aux_sym_4 (S.w d) a := zero_lt_iff.mpr hN
  have h_step_12116 : aux_sym_6360 (1 : Γ) = 0 := by simp [aux_sym_6360]; rfl
  obtain ⟨⟨i0, aux_sym_3336, -, aux_sym_8999, -⟩, -, -⟩ := eq_zero_of_valuation_lem_8 S.aux_sym_6643 a h_step_16059
  have h_step_5943 : aux_sym_6360 (aux_sym_4 (S.w d) a) = aux_sym_6360 (aux_sym_4 S.aux_sym_6643 a) := by rw [← aux_sym_3246 i0, ← aux_sym_8999, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have h_step_24736 : aux_sym_6360 (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * aux_sym_6360 (aux_sym_4 (S.w d) a) := by
    rw [S.size, h1.1, aux_eq_lem_4219 aux_sym_6804, h_step_5943]; norm_num
  have h_step_41701 : S.w d 2 ≠ 0 := by simpa using h2
  have h_step_4419 : aux_sym_6360 (S.w d 2) < 0 := by
    have hs : S.aux_sym_6643 2 < S.aux_sym_6643 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := lt_of_derivation_lem_140 S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, h_step_12116] at this
  have h_step_30231 : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero h_step_41701 (pow_ne_zero 4 (by simpa using aux_sym_8036 1))
    apply aux_lt_lem_503 hne2 hp0
    rw [map_mul, map_pow, aux_sym_3246 1, (aux_eq_lem_6591 h_step_41701 (pow_ne_zero 4 hN)).2,
      aux_eq_lem_4219 hN, h_step_24736]
    push_cast
    linarith
  have h_step_8698 : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ h_step_30231, sq]
  have h_step_13302 : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (aux_sym_4 (S.w d) a ^ 4) ^ 2 := by
      rw [← h_step_8698, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (aux_sym_68 D a i j / (a i * a j)) = S.w d (aux_sym_68 D a i j) / aux_sym_4 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, aux_sym_3246, aux_sym_3246, sq]
  have hN2 : 0 < aux_sym_4 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have h_step_41892 : ∀ i j, S.w d (aux_sym_68 D a i j / (a i * a j)) ≤ aux_sym_2 D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, aux_sym_8910, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    eq_zero_of_valuation_lem_8 S.aux_sym_6643 a h_step_16059
  have h_step_17190 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_4374 : k ≠ l := by rcases aux_sym_8910 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_54272 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have aux_sym_8911 := eq_of_derivation_lem_782 S a e he i j h_step_17190 hi hj d
  have lR := eq_of_derivation_lem_782 S a e he k l h_step_4374 hk hl d
  have h_step_4615 := eq_of_derivation_lem_782 S a e he m n h_step_54272 hm hn d
  rw [map_mul, eq_of_derivation_lem_257 S a heq aux_sym_6804 h1.1 i j hij d] at aux_sym_8911
  rw [map_mul, eq_of_derivation_lem_790 S a heq aux_sym_6804 h1.2.1 k l aux_sym_8910 d] at lR
  rw [map_mul, eq_of_derivation_lem_348 S a heq aux_sym_6804 h1.2.2 m n hmn d] at h_step_4615
  have h_step_45546 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ aux_sym_4 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, aux_sym_3246]) (by rw [map_pow, aux_sym_3246])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ aux_sym_4 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, aux_sym_3246]) (by rw [map_pow, aux_sym_3246])
  have aux_sym_8291 : (aux_sym_4 (S.w d) a ^ 4) ^ 2 = aux_sym_4 (S.w d) a ^ 8 := by rw [← pow_mul]
  have h_step_29946 : S.w d e * aux_sym_4 (S.w d) a ^ 8 ≤ aux_sym_2 D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨h_step_13302, hr, hq⟩)
      rw [hq, aux_sym_8291] at h_step_4615
      rw [h_step_4615]; exact h_step_41892 m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 := le_antisymm h_step_45546 (not_lt.mp hr)
      rw [hr', aux_sym_8291] at lR
      rw [lR]; exact h_step_41892 k l
  unfold aux_sym_2658 at aux_sym_5944
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) aux_sym_5944
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) aux_sym_5944
  rw [h_step_55948, h_step_7206] at hA
  unfold aux_sym_7 at hB
  rw [h_step_7206, h_step_13798, h_step_46344, h_step_8698] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have h_step_22137 : aux_sym_4 (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have h_step_53406 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) h_step_22137
  have h_step_34660 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8 * aux_sym_4 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ h_step_22137
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8 := by
    have aux_sym_755 : (4 : F) = 2 * 2 := by norm_num
    rw [aux_sym_755, map_mul]
    apply aux_lt_lem_503 (mul_ne_zero h_step_41701 h_step_41701) h_step_53406
    have hx := (aux_eq_lem_6591 h_step_53406 h_step_22137).2
    rw [h_step_34660, aux_eq_lem_4219 hp0, aux_eq_lem_4219 hN, h_step_24736] at hx
    rw [(aux_eq_lem_6591 h_step_41701 h_step_41701).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ h_step_53406] at hB
  have aux_sym_9303 : S.w d (aux_sym_68 D a i j / (a i * a j)) ≤
      max (S.w d (aux_sym_68 D a 0 1)) (S.w d (aux_sym_68 D a 2 3)) / aux_sym_4 (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h_step_40826 : S.w d (aux_sym_68 D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8 * aux_sym_2 D (S.w d) a := by
    rw [← aux_sym_8911]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8 * (S.w d e * aux_sym_4 (S.w d) a ^ 8) := by
          rw [mul_left_comm, h_step_34660]
      _ ≤ _ := mul_le_mul' le_rfl h_step_29946
  refine le_of_derivation_lem_46 S a heq aux_sym_6804 X h1 e he d i j k l m n hij aux_sym_8910 hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (aux_sym_68 D a i j / (a i * a j)) ^ 2 * S.w d (aux_sym_68 D a k l / (a k * a l)) *
          S.w d (aux_sym_68 D a m n / (a m * a n))
        ≤ (max (S.w d (aux_sym_68 D a 0 1)) (S.w d (aux_sym_68 D a 2 3)) / aux_sym_4 (S.w d) a ^ 2) ^ 2 *
          aux_sym_2 D (S.w d) a * aux_sym_2 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' aux_sym_9303 2) (h_step_41892 k l)) (h_step_41892 m n)
      _ = _ := by rw [mul_pow, sq (aux_sym_2 D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (aux_sym_68 D a i j / (a i * a j)) * S.w d (aux_sym_68 D a k l / (a k * a l)) ^ 2 *
          S.w d (aux_sym_68 D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8 * aux_sym_2 D (S.w d) a *
          aux_sym_2 D (S.w d) a ^ 2 * aux_sym_2 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' h_step_40826 (pow_le_pow_left' (h_step_41892 k l) 2)) (h_step_41892 m n)
      _ = aux_sym_2 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / aux_sym_4 (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem le_of_derivation_alg_hom_lem_21 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : aux_sym_78 a (algebraMap K F z) (0, s) = aux_sym_389 s a := by simp [aux_sym_78, aux_sym_425]
  rw [hb] at hr hc aux_sym_5944
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have h_step_55367 : aux_sym_4 (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ aux_sym_4 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have h_step_30052 : aux_sym_78 a (algebraMap K F z) (0, true) = aux_sym_648 a := by simp [aux_sym_78, aux_sym_425, aux_sym_389]
  obtain ⟨h_step_28801, h_step_45864⟩ := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (0, true)
  rw [h_step_30052] at h_step_28801 h_step_45864
  have aux_sym_9233 : aux_sym_648 (aux_sym_648 a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold aux_sym_644 at hr
  rw [if_neg hc] at hr
  obtain ⟨h_step_15935, hnb, -, -⟩ := hr
  have h_step_22137 : 0 < aux_sym_4 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 h_step_55367)
  cases s
  · simp only [aux_sym_389, Bool.false_eq_true, if_false] at h_step_15935 hnb hc aux_sym_5944
    have h_step_17304 := eq_of_valuation_lem_197 (S.w d) a h_step_55367 hc
    have h_step_25355 := eq_of_valuation_lem_197 (S.w d) (aux_sym_648 a) (h_step_28801 ▸ h_step_55367)
      (by rw [h_step_15935]; exact lt_irrefl 1)
    rw [h_step_28801] at h_step_25355
    refine le_of_derivation_lem_100 S a a (S.δ d) X hs.eq hs.ne hP0 h2 h_step_16059 h1 e he d h_step_17304
      h_step_25355 ?_ aux_sym_5944 ?_ rfl rfl rfl hoff
    · unfold aux_sym_5 aux_sym_246 at hnb
      exact (div_lt_one₀ h_step_22137).mp hnb
    · unfold aux_sym
      rw [h_step_17304, div_self h_step_55367]
  · simp only [aux_sym_389, if_true] at h_step_15935 hnb hc aux_sym_5944
    rw [aux_sym_9233] at h_step_15935
    have h_step_17304 := eq_of_valuation_lem_197 (S.w d) a h_step_55367 (by rw [h_step_15935]; exact lt_irrefl 1)
    have h_step_25355 := eq_of_valuation_lem_197 (S.w d) (aux_sym_648 a) (h_step_28801 ▸ h_step_55367) hc
    rw [h_step_28801] at h_step_25355
    refine le_of_derivation_lem_100 S a (aux_sym_648 a) (S.δ d) X hs.eq hs.ne hP0 h2 h_step_16059 h1 e he d
      h_step_17304 h_step_25355 ?_ aux_sym_5944 ?_ ?_ ?_ h_step_45864 hoff
    · unfold aux_sym_5 aux_sym_246 at hnb
      rw [h_step_28801] at hnb
      rw [← hd]
      exact (div_lt_one₀ h_step_22137).mp hnb
    · unfold aux_sym
      rw [h_step_28801]
      exact (congrArg (· / aux_sym_4 (S.w d) a) h_step_25355).trans (div_self h_step_55367)
    · unfold aux_sym_5 aux_sym_246
      rw [h_step_28801, ← hd]
      rfl
    · unfold aux_sym_6
      rw [h_step_28801, max_comm]
      rfl

theorem eq_of_valuation_lem_82 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (h_step_21241 : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu aux_sym_6589 h
    by_contra aux_sym_8036
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, aux_sym_6589]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, aux_sym_6589] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact h_step_21241)⟩
  · have aux_sym_5223 : w y = N := le_antisymm hy h
    exact ⟨key x y hx aux_sym_5223 h_step_21241, aux_sym_5223⟩

theorem lt_of_valuation_derivation_lem_73 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : aux_sym_644 D w δ b) (hc : ¬ aux_sym w b < 1) :
    (∀ i, w (b i) = aux_sym_4 w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < aux_sym_4 w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ aux_sym_4 w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : aux_sym_4 w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < aux_sym_4 w b := zero_lt_iff.mpr hN
  have hac : aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b :=
    finset_eq_lem_43 _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold aux_sym_644 at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold aux_sym at hc h2
  unfold aux_sym_5 aux_sym_246 at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := eq_of_valuation_lem_82 w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_82 w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, aux_sym_7858]

theorem le_of_valuation_derivation_lem_237 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = aux_sym_4 w b) (hN : aux_sym_4 w b ≠ 0) (h4 : w 4 < aux_sym_5 w b)
    (aux_sym_5944 : aux_sym_2658 D w δ b ≤ X ^ 2) :
    aux_sym_2 D w b ^ 4 * aux_sym_5 w b ≤ X ^ 2 ∧ aux_sym_6 D w b * aux_sym_2 D w b ≤ X := by
  have hem : aux_sym w b = 1 := by
    unfold aux_sym
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : aux_sym_5 w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : aux_sym_7 D w b = aux_sym_2 D w b ^ 4 * aux_sym_5 w b := by
    unfold aux_sym_7
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := aux_sym_5944
  unfold aux_sym_2658 at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem eq_of_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a) (aux_sym_8036 : ∀ i, a i ≠ 0) :
    ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.aux_sym_6643 (a k))
  intro i
  unfold aux_sym_4
  rw [hm]
  exact aux_sym_5763 (by simpa using aux_sym_8036 i) (by simpa using aux_sym_8036 m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.aux_sym_4058, S.aux_sym_4058])

theorem eq_of_derivation_lem_302 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hR : S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine eq_of_derivation_lem_55 S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.aux_sym_6643 (a 2) ≤ aux_sym_4 S.aux_sym_6643 a := Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem le_of_derivation_lem_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hs : aux_sym_9970 D a) (X : Γ)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a) (h_step_46732 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (aux_sym_4595 : S.w d (a 0 ^ 8 - a 2 ^ 8) < aux_sym_4 (S.w d) a ^ 8)
    (hB : aux_sym_2 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / aux_sym_4 (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (aux_sym_68 D a 0 2) / aux_sym_4 (S.w d) a ^ 2 * aux_sym_2 D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← h_step_46732 0]; simpa using hs.ne 0
  have hN : aux_sym_4 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : aux_sym_4 (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have h_step_52482 : 0 < aux_sym_4 (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have h_step_21241 : aux_sym_4 (S.w d) a ^ 8 = aux_sym_4 (S.w d) a ^ 4 * aux_sym_4 (S.w d) a ^ 4 := by rw [← pow_add]
  have h_step_10213 : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact eq_of_derivation_lem_302 S a aux_sym_6804 h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 := by
    have := aux_sym_4595
    rw [h_step_10213, h_step_21241, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have h_step_2857 : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ aux_sym_4 (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 := by
    have aux_sym_2418 : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have aux_sym_1855 : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 (S.w d) a ^ 4 :=
        le_antisymm (h_step_2857 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [aux_sym_2418, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 (S.w d) a ^ 4 :=
        le_antisymm (h_step_2857 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [aux_sym_1855, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (aux_sym_68 D a i j / (a i * a j)) = S.w d (aux_sym_68 D a i j) / aux_sym_4 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (aux_sym_68 D a i j) / aux_sym_4 (S.w d) a ^ 2 ≤ aux_sym_2 D (S.w d) a := fun i j => by
    unfold aux_sym_2
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (aux_sym_4 (S.w d) a ^ 4 * aux_sym_4 (S.w d) a ^ 4) ≤ aux_sym_2 D (S.w d) a := by
    have l := eq_of_derivation_lem_782 S a e he 0 1 (by decide) (h_step_46732 0) (h_step_46732 1) d
    have u := eq_of_derivation_lem_257 S a hs.eq aux_sym_6804 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have h_step_27643 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * aux_sym_2 D (S.w d) a ≤ X := by
    have l := eq_of_derivation_lem_782 S a e he 0 2 (by decide) (h_step_46732 0) (h_step_46732 2) d
    have u := eq_of_derivation_lem_790 S a hs.eq aux_sym_6804 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have h_step_45557 : aux_sym_2 D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (aux_sym_4 (S.w d) a ^ 4 * aux_sym_4 (S.w d) a ^ 4) := by
    rw [h_step_10213, h_step_21241] at hB
    have := mul_le_mul_left hB (aux_sym_4 (S.w d) a ^ 4 * aux_sym_4 (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA h_step_27643 h_step_45557 ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at h_step_27643 h_step_45557 ⊢
  generalize aux_sym_2 D (S.w d) a = p at hA h_step_27643 h_step_45557
  generalize aux_sym_4 (S.w d) a ^ 4 = M at hA h_step_45557 h_step_52482 hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) h_step_45557
    have h3 := (le_div_iff₀ (mul_pos h_step_52482 h_step_52482)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := h_step_27643

theorem le_of_derivation_alg_hom_lem_8 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (1, s)
  generalize hb : aux_sym_78 a (algebraMap K F z) (1, s) = b at hr hc aux_sym_5944 h_step_45072 hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  have h_step_2030 : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, h_step_48525, -, -⟩ | ⟨h0, h_step_48525, -, -⟩ <;> rw [h0, h_step_48525]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, h_step_48525, h2, h3⟩ | ⟨h0, h_step_48525, h2, h3⟩ <;> rw [h0, h_step_48525, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have aux_sym_989 : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨aux_sym_3246, aux_sym_4595⟩ := lt_of_valuation_derivation_lem_73 D (S.w d) (S.δ d) b aux_sym_989 heq hr hc
  have htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a := by
    have e0 := aux_sym_3246 0
    have e1 := aux_sym_3246 1
    have e2 := aux_sym_3246 2
    have aux_sym_7858 := aux_sym_3246 3
    rw [hN] at e0 e1 e2 aux_sym_7858
    rcases hbv with ⟨h0, h_step_48525, h2, h3⟩ | ⟨h0, h_step_48525, h2, h3⟩ <;> rw [h0] at e0 <;> rw [h_step_48525] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at aux_sym_7858 <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, aux_sym_7858, e2, e0, aux_sym_7858, e1]
  have h_step_46732 := eq_of_derivation_lem_28 S a d htop hs.ne
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← h_step_46732 0]; simpa using hs.ne 0
  have h_step_3918 : aux_sym_4 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < aux_sym_5 (S.w d) b := by
    unfold aux_sym_5 aux_sym_246
    rw [h_step_2030, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr h_step_3918) 8)]
    have h2 : S.aux_sym_6643 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have h_step_31637 : S.aux_sym_6643 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.aux_sym_6643 2 * S.aux_sym_6643 2 ≤ S.aux_sym_6643 2 * 1 := mul_le_mul_right h2.le _
        _ = S.aux_sym_6643 2 := mul_one _
        _ < 1 := h2
    have c : S.aux_sym_6643 (4 * a 0 ^ 8) < S.aux_sym_6643 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, h_step_46732 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr aux_sym_6804) 8) h_step_31637
    have := lt_of_derivation_lem_96 S c d
    rw [map_mul, map_pow, htop 0, ← eq_of_derivation_lem_302 S a aux_sym_6804 h1.2.1 d] at this
    exact this
  obtain ⟨aux_sym_1266, hZ2⟩ := le_of_valuation_derivation_lem_237 D (S.w d) (S.δ d) b X aux_sym_3246
    (by rw [hN]; exact h_step_3918) h4 aux_sym_5944
  rw [hN] at aux_sym_4595
  rw [h_step_2030] at aux_sym_4595
  refine le_of_derivation_lem_42 S a hs X h1 e he d htop h_step_46732 aux_sym_4595 ?_ ?_ hoff
  · unfold aux_sym_5 aux_sym_246 at aux_sym_1266
    rwa [hE, h_step_2030, hN] at aux_sym_1266
  · unfold aux_sym_6 at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, h_step_48525, h2, h3⟩ | ⟨h0, h_step_48525, h2, h3⟩
    · have ep' : aux_sym_68 D b 0 1 = aux_sym_68 D a 0 2 := by simp only [aux_sym_68, h0, h_step_48525]
      rw [ep']; exact le_max_left _ _
    · have ep' : aux_sym_68 D b 2 3 = aux_sym_68 D a 0 2 := by simp only [aux_sym_68, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem eq_of_valuation_lem_441 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ h_step_21241, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ h_step_21241, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem eq_of_valuation_lem_433 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : aux_sym_4 w b = N) (aux_sym_6804 : N ≠ 0) (h : ¬ aux_sym w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ aux_sym_4 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ aux_sym_4 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [aux_sym, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr aux_sym_6804)).mpr hlt

theorem ne_zero_of_valuation_lem_22 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : aux_sym_4 w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ aux_sym_4 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem aux_le_lem_6950 (A M r aux_sym_2 X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ aux_sym_2) (h2 : aux_sym_2 ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem le_of_derivation_alg_hom_lem_10 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := eq_of_valuation_lem_100 (S.w d) hz'
  have heq := hs.eq
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_22 S.aux_sym_6643 a (hs.ne 0)
  obtain ⟨h_step_16341, h_step_7328⟩ := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (2, s)
  have h_step_21100 : aux_sym_4 (S.w d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, s))) = aux_sym_4 (S.w d) a := by
    cases s
    · exact (alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (2, true)).1
    · have e : aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, true)) = aux_sym_78 a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      rw [e]
      exact (alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (2, false)).1
  obtain ⟨N, h_step_50861⟩ : ∃ N, aux_sym_4 (S.w d) a = N := ⟨_, rfl⟩
  rw [h_step_50861] at h_step_16341 h_step_21100 hoff
  have h_step_3918 : N ≠ 0 := h_step_50861 ▸ ne_zero_of_valuation_lem_22 (S.w d) a (hs.ne 0)
  have hr' : aux_sym (S.w d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, s))) = 1 ∧
      aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold aux_sym_644 at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := eq_of_valuation_lem_433 (S.w d) _ N h_step_16341 h_step_3918 hc
  have hem : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) = 1 := by
    rw [aux_sym, h_step_16341, hm1, div_self h_step_3918]
  have aux_sym_3668 : max (S.w d (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, s)) 0))
      (S.w d (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [aux_sym, h_step_21100, div_eq_one_iff_eq h_step_3918] at h
    exact h
  have h_step_206 : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      aux_sym_246 (aux_sym_78 a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : aux_sym_78 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      have e1 : aux_sym_78 a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [aux_sym_78, aux_sym_389, aux_sym_425]
      have e2 : aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have aux_sym_7858 : aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, aux_sym_7858, map_mul, hu, one_mul] at aux_sym_3668
      refine ⟨hm1, by rw [max_comm]; exact aux_sym_3668, ?_⟩
      rw [aux_sym_246, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : aux_sym_78 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have e1 : aux_sym_78 a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have e2 : aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have aux_sym_7858 : aux_sym_648 (aux_sym_78 a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, aux_sym_7858, map_mul, hu, one_mul] at aux_sym_3668
      refine ⟨aux_sym_3668, by rw [max_comm]; exact hm1, ?_⟩
      rw [aux_sym_246, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := h_step_206
  have h_step_17269 : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    eq_of_derivation_lem_348 S a heq aux_sym_6804 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have h_step_28821 : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [aux_sym_5, h_step_16341, hbe, h_step_17269]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [h_step_28821, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_3918)), ← h_step_17269] at h
    exact h
  obtain ⟨h_step_26893, h_step_38452⟩ := eq_of_valuation_lem_441 (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, h_step_37123⟩ :=
    eq_of_valuation_lem_441 (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have aux_sym_3246 : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, h_step_26893, h_step_38452, h_step_37123]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, aux_sym_3246 i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [h_step_17269, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have h_step_39703 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have h_step_31068 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have h_step_28935 : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra aux_sym_8036
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne h_step_39703 aux_sym_8036
    have h_step_29834 : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm h_step_31068 (not_lt.mp fun h_step_24145 => hoff ⟨hPl, h_step_24145, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_step_29834]; exact hRs), h_step_29834]
      at aux_sym_8036
    exact aux_sym_8036 rfl
  obtain ⟨⟨i, j, hij, aux_sym_8999, hj0⟩, -, -⟩ := eq_zero_of_valuation_lem_8 S.aux_sym_6643 a h_step_16059
  have h_step_17190 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ aux_sym_2 D (S.w d) a := by
    have h := eq_of_derivation_lem_782 S a e he i j h_step_17190 aux_sym_8999 hj0 d
    rw [map_mul, eq_of_derivation_lem_257 S a heq aux_sym_6804 h1.1 i j hij d, h_step_28935, map_div₀, map_mul,
      aux_sym_3246 i, aux_sym_3246 j] at h
    rw [h, aux_sym_2, h_step_50861, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have h_step_53852 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_step_40515 : S.aux_sym_6643 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 2 ≤ S.aux_sym_6643 2 * 1 := mul_le_mul_right h_step_53852.le _
      _ < 1 := by rw [mul_one]; exact h_step_53852
  have h_step_14694 : S.aux_sym_6643 (4 * a 0 ^ 8) < S.aux_sym_6643 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a := Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.aux_sym_6643 4 * S.aux_sym_6643 (a 0) ^ 8 ≤ S.aux_sym_6643 4 * aux_sym_4 S.aux_sym_6643 a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < aux_sym_4 S.aux_sym_6643 a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)) h_step_40515
  have hlt := lt_of_derivation_lem_96 S h_step_14694 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have h_step_48767 : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_3918))).mpr hlt.le
  have h_step_53090 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ h_step_3918)
  have hZ2 : aux_sym_7 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := aux_sym_5944
    unfold aux_sym_2658 at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [aux_sym_7, hem, h_step_7328, h_step_28821, one_pow, one_pow, mul_one, one_mul, max_eq_left h_step_48767,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ h_step_53090, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := aux_le_lem_6950 (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (aux_sym_2 D (S.w d) a) X _ _ (pow_ne_zero _ h_step_3918) h_step_39703 h_step_31068 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem eq_of_valuation_lem_372 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 w a ^ 4) :
    ∀ i, w (a i) = aux_sym_4 w a := by
  have hle : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have aux_sym_1009 : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = aux_sym_4 w a ^ n → w x = aux_sym_4 w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < aux_sym_4 w a ^ 4 → w x = aux_sym_4 w a → w y = aux_sym_4 w a := by
    intro x y h hx
    apply aux_sym_1009 4 y (by norm_num)
    have h_step_28230 : w (x ^ 4) = aux_sym_4 w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [h_step_28230]; exact h), h_step_28230]
  have aux_sym_2220 : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < aux_sym_4 w a ^ 4 := by rw [aux_sym_2220]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < aux_sym_4 w a ^ 4 := by rw [aux_sym_2220]; exact hR
  have h0 : w (a 0) = aux_sym_4 w a := by
    by_contra h0
    have h1 : w (a 1) ≠ aux_sym_4 w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ aux_sym_4 w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : aux_sym_4 w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ aux_sym_4 w a → w (a i ^ 8) < aux_sym_4 w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have aux_sym_7858 : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = aux_sym_4 w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < aux_sym_4 w a ^ 8 := by
        rw [aux_sym_7858]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = aux_sym_4 w a := tr _ _ hP' h0
  have h2 : w (a 2) = aux_sym_4 w a := tr _ _ hR' h0
  have hN : aux_sym_4 w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = aux_sym_4 w a
    apply aux_sym_1009 8 _ (by norm_num)
    have h_step_45654 : w (a 2 ^ 8) = aux_sym_4 w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ aux_sym_4 w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have aux_sym_7858 : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [aux_sym_7858, Valuation.map_neg, map_mul, h_step_45654, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * aux_sym_4 w a ^ 4 := mul_le_mul' le_rfl hS
        _ < aux_sym_4 w a ^ 4 * aux_sym_4 w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, h_step_45654]

theorem eq_of_derivation_lem_278 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (aux_sym_8036 : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a) : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
  have e : ∀ i, S.aux_sym_6643 (a i) = S.aux_sym_6643 (a 0) := fun i =>
    aux_sym_5763 (by simpa using aux_sym_8036 i) (by simpa using aux_sym_8036 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.aux_sym_4058, S.aux_sym_4058])
  intro i
  rw [e i]
  unfold aux_sym_4
  exact le_antisymm (Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem eq_of_derivation_lem_332 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (aux_sym_8036 : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (aux_sym_68 D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (aux_sym_68 D a i j) = S.w d e * S.w d Y ^ 2 * aux_sym_4 (S.w d) a ^ 2 := by
  have e1 : aux_sym_68 D a i j = aux_sym_68 D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (aux_sym_8036 i) (aux_sym_8036 j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem le_of_derivation_alg_hom_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : aux_sym_9970 D a) (aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (s : Bool) (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a)
    (hnx : aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) *
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have aux_sym_8036 := hs.ne
  have heq := hs.eq
  have hN : aux_sym_4 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using aux_sym_8036 0
  have hM : 0 < aux_sym_4 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_31720 := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (0, s)
  rw [h_step_31720.2] at hnx
  have h_step_14691 := eq_of_derivation_lem_332 S a e _ d 0 1 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 0 1 (by decide) (aux_sym_3246 0) (aux_sym_3246 1) d)
    (eq_of_derivation_lem_257 S a heq aux_sym_6804 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_step_55104 := eq_of_derivation_lem_332 S a e _ d 0 2 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 0 2 (by decide) (aux_sym_3246 0) (aux_sym_3246 2) d)
    (eq_of_derivation_lem_790 S a heq aux_sym_6804 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have aux_sym_9543 := eq_of_derivation_lem_332 S a e _ d 1 2 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 1 2 (by decide) (aux_sym_3246 1) (aux_sym_3246 2) d)
    (eq_of_derivation_lem_348 S a heq aux_sym_6804 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (aux_sym_68 D a q.1 q.2) ≤ aux_sym_2 D (S.w d) a * aux_sym_4 (S.w d) a ^ 2 := by
    intro q
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (aux_sym_68 D a 0 1) ≤
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) * aux_sym_4 (S.w d) a ^ 2 := by
    unfold aux_sym_6
    rw [h_step_31720.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68]
  have hA := le_of_mul_le_mul_right (h_step_14691 ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (h_step_55104 ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (aux_sym_9543 ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) ^ 2 * (aux_sym_2 D (S.w d) a * aux_sym_2 D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) * aux_sym_2 D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem eq_of_derivation_lem_690 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : aux_sym_246 b ≠ 0) :
    aux_sym_2142 D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : aux_sym_246 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold aux_sym_246
    field_simp
    linear_combination heq
  have h_step_41068 : aux_sym_246 b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold aux_sym_2142 symbol
  rw [hg, hD, h_step_41068]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = aux_sym_8753
  generalize δ (b 2 / b 3) = aux_sym_10939
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = h_step_45198
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem eq_of_derivation_lem_369 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    aux_sym_3 D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold aux_sym_3 aux_sym_14
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have aux_sym_7858 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, aux_sym_7858,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = aux_sym_8753
  generalize δ (b 2 / b 3) = aux_sym_10939
  field_simp
  ring

theorem eq_of_valuation_derivation_lem_85 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : aux_sym_246 b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (h_step_12352 : w r < w ((b 2 / b 3) ^ 7 * aux_sym_3 D δ b 0 / b 3 ^ 3)) :
    w (aux_sym_2142 D δ b) * N ^ 3 = w (lam D b) * w (aux_sym_3 D δ b 0) := by
  have aux_sym_6804 : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self aux_sym_6804]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self aux_sym_6804]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * aux_sym_3 D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, eq_of_derivation_lem_369 D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have aux_sym_8077 : (b 2 / b 3) ^ 7 * aux_sym_3 D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * aux_sym_3 D δ b 0 := by
    field_simp
  rw [eq_of_derivation_lem_690 D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ h_step_12352, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, aux_sym_8077, map_mul, map_pow, hB, one_pow, one_mul]

theorem eq_of_derivation_lem_66 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : aux_sym_68 D a i j = - aux_sym_68 D a j i := by
  unfold aux_sym_68
  ring

theorem le_of_derivation_lem_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hs : aux_sym_9970 D a)
    (aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (aux_sym_68 D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * aux_sym_4 (S.w d) a ^ 2 := by
  have aux_sym_8036 := hs.ne
  have heq := hs.eq
  have h_step_14691 := eq_of_derivation_lem_332 S a e _ d 0 1 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 0 1 (by decide) (aux_sym_3246 0) (aux_sym_3246 1) d)
    (eq_of_derivation_lem_257 S a heq aux_sym_6804 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_step_5437 := eq_of_derivation_lem_332 S a e _ d 2 3 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 2 3 (by decide) (aux_sym_3246 2) (aux_sym_3246 3) d)
    (eq_of_derivation_lem_257 S a heq aux_sym_6804 h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have h_step_55104 := eq_of_derivation_lem_332 S a e _ d 0 2 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 0 2 (by decide) (aux_sym_3246 0) (aux_sym_3246 2) d)
    (eq_of_derivation_lem_790 S a heq aux_sym_6804 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have h_step_47593 := eq_of_derivation_lem_332 S a e _ d 1 3 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 1 3 (by decide) (aux_sym_3246 1) (aux_sym_3246 3) d)
    (eq_of_derivation_lem_790 S a heq aux_sym_6804 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have aux_sym_9543 := eq_of_derivation_lem_332 S a e _ d 1 2 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 1 2 (by decide) (aux_sym_3246 1) (aux_sym_3246 2) d)
    (eq_of_derivation_lem_348 S a heq aux_sym_6804 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have h_step_18934 := eq_of_derivation_lem_332 S a e _ d 0 3 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 0 3 (by decide) (aux_sym_3246 0) (aux_sym_3246 3) d)
    (eq_of_derivation_lem_348 S a heq aux_sym_6804 h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have aux_sym_2220 : ∀ i j, S.w d (aux_sym_68 D a i j) = S.w d (aux_sym_68 D a j i) := fun i j => by
    rw [eq_of_derivation_lem_66 D a i j, Valuation.map_neg]
  have aux_sym_9583 : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * aux_sym_4 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * aux_sym_4 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have h_step_33566 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * aux_sym_4 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * aux_sym_4 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * aux_sym_4 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * aux_sym_4 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (aux_sym_68 D a 0 0) ≤ _; simp [aux_sym_68])
    | (show S.w d (aux_sym_68 D a 0 1) ≤ _; rw [h_step_14691]; exact aux_sym_9583)
    | (show S.w d (aux_sym_68 D a 0 2) ≤ _; rw [h_step_55104]; exact h_step_33566)
    | (show S.w d (aux_sym_68 D a 0 3) ≤ _; rw [h_step_18934]; exact bQ)
    | (show S.w d (aux_sym_68 D a 1 0) ≤ _; rw [aux_sym_2220, h_step_14691]; exact aux_sym_9583)
    | (show S.w d (aux_sym_68 D a 1 1) ≤ _; simp [aux_sym_68])
    | (show S.w d (aux_sym_68 D a 1 2) ≤ _; rw [aux_sym_9543]; exact bQ)
    | (show S.w d (aux_sym_68 D a 1 3) ≤ _; rw [h_step_47593]; exact h_step_33566)
    | (show S.w d (aux_sym_68 D a 2 0) ≤ _; rw [aux_sym_2220, h_step_55104]; exact h_step_33566)
    | (show S.w d (aux_sym_68 D a 2 1) ≤ _; rw [aux_sym_2220, aux_sym_9543]; exact bQ)
    | (show S.w d (aux_sym_68 D a 2 2) ≤ _; simp [aux_sym_68])
    | (show S.w d (aux_sym_68 D a 2 3) ≤ _; rw [h_step_5437]; exact aux_sym_9583)
    | (show S.w d (aux_sym_68 D a 3 0) ≤ _; rw [aux_sym_2220, h_step_18934]; exact bQ)
    | (show S.w d (aux_sym_68 D a 3 1) ≤ _; rw [aux_sym_2220, h_step_47593]; exact h_step_33566)
    | (show S.w d (aux_sym_68 D a 3 2) ≤ _; rw [aux_sym_2220, h_step_5437]; exact aux_sym_9583)
    | (show S.w d (aux_sym_68 D a 3 3) ≤ _; simp [aux_sym_68])

theorem le_of_derivation_alg_hom_lem_7 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : aux_sym_9970 D a) (aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (s : Bool) (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a) (b : Fin 4 → F)
    (hb : b = aux_sym_78 a (algebraMap K F z) (0, s))
    (hnn : aux_sym_6 D (S.w d) b < aux_sym_2 D (S.w d) b)
    (hmi : S.w d (aux_sym_3 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * aux_sym_4 (S.w d) a ^ 3)
    (h_step_12352 : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * aux_sym_3 D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (aux_sym_2142 D (S.δ d) b) := by
  have aux_sym_8036 := hs.ne
  have heq := hs.eq
  have hN : aux_sym_4 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using aux_sym_8036 0
  have hM : 0 < aux_sym_4 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_31720 := alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (0, s)
  rw [← hb] at h_step_31720
  have h_step_40690 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [aux_sym_78, aux_sym_389, aux_sym_425] using heq
    · simp only [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, if_true]
      simp
      linear_combination (-1 : F) * heq
  have h_step_20824 : ∀ i, S.w d (b i) = aux_sym_4 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, htop]
  have aux_sym_989 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_8036]
  have hbe : aux_sym_246 b ≠ 0 := by
    rw [hb]
    unfold aux_sym_246
    cases s
    · simpa [aux_sym_78, aux_sym_389, aux_sym_425, sub_eq_zero] using hs.off.1
    · simp only [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, if_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := eq_of_valuation_derivation_lem_85 D (S.δ d) (S.w d) b (aux_sym_4 (S.w d) a) h_step_40690 (aux_sym_989 1) (aux_sym_989 3)
    hbe h_step_20824 _ rfl h_step_12352
  have h_step_14691 := eq_of_derivation_lem_332 S a e _ d 0 1 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 0 1 (by decide) (aux_sym_3246 0) (aux_sym_3246 1) d)
    (eq_of_derivation_lem_257 S a heq aux_sym_6804 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_step_47593 := eq_of_derivation_lem_332 S a e _ d 1 3 aux_sym_8036 htop
    (eq_of_derivation_lem_782 S a e he 1 3 (by decide) (aux_sym_3246 1) (aux_sym_3246 3) d)
    (eq_of_derivation_lem_790 S a heq aux_sym_6804 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have aux_sym_6910 : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (aux_sym_68 D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (aux_sym_989 1) (aux_sym_989 3)), hb]
      cases s
      · simp only [aux_sym_78, aux_sym_389, aux_sym_425]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [eq_of_derivation_lem_66, Valuation.map_neg]
      · simp only [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, if_true]
        simp [aux_sym_68]
    rw [h_step_20824, h_step_20824, ← sq, h_step_47593] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have h_step_20143 : S.w d (aux_sym_2142 D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [aux_sym_6910, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : aux_sym_2 D (S.w d) a * aux_sym_4 (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * aux_sym_4 (S.w d) a ^ 2 := by
      unfold aux_sym_2
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := le_of_derivation_lem_106 S a hs aux_sym_6804 h1 e he d aux_sym_3246 htop q
      rwa [hmax] at this
    have h_step_19919 : S.w d (aux_sym_68 D a 0 1) ≤ aux_sym_6 D (S.w d) b * aux_sym_4 (S.w d) a ^ 2 := by
      unfold aux_sym_6
      rw [h_step_31720.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68]
    rw [h_step_14691] at h_step_19919
    rw [h_step_31720.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep h_step_19919) hM) hnn
    exact lt_irrefl _ this
  rw [h_step_20143]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem le_of_valuation_lem_246 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem of_derivation_lem_91 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (h_step_20824 : ∀ i, S.w d (b i) = N) (aux_sym_989 : ∀ i, b i ≠ 0)
    (h_step_7688 : S.w d ((b 2 / b 3) ^ 7 * aux_sym_3 D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (h_step_39816 : S.w d (2 * D (b 1 / b 3)) < S.w d T) (h_step_35767 : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (aux_sym_5852 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * aux_sym_3 D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [h_step_7688]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have aux_sym_6804 : N ≠ 0 := by rw [← h_step_20824 0]; simpa using aux_sym_989 0
  have h_step_16365 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, h_step_20824, h_step_20824, div_self aux_sym_6804]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, h_step_20824, h_step_20824, div_self aux_sym_6804]
  have h2 : w 2 < 1 := lt_of_derivation_lem_14 S d
  have h_step_31538 : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' h_step_31538
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact h_step_31538
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have h_step_6129 : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt aux_sym_5852 ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at h_step_6129
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_step_6129
  have h_step_21489 := (aux_sym_9300 K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have aux_sym_4735 := le_of_valuation_lem_246 w δ (S.ap d) (b 1) (b 3) (aux_sym_989 3)
  have aux_sym_2947 := le_of_valuation_lem_246 w δ (S.ap d) (b 2) (b 3) (aux_sym_989 3)
  rw [hh, h_step_20824 3, one_mul] at aux_sym_4735
  rw [hB, h_step_20824 3, one_mul] at aux_sym_2947
  have h_step_24779 : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact h_step_39816
  have h_step_33038 : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact h_step_35767
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' h_step_21489 le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) h_step_24779
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ h_step_24779
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, h_step_20824 3]
    rw [div_lt_iff₀ h_step_16365]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have aux_sym_5336 : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl aux_sym_2947
    have aux_sym_5555 : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl aux_sym_4735
    have h_step_48767 : w 4 ≤ 1 := le_trans h4 h_step_31538
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' h_step_48767
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := aux_sym_5555
        _ < w T * N := mul_lt_mul_of_pos_right h_step_33038 h_step_16365
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' h_step_48767
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := aux_sym_5336
        _ < w T * N := mul_lt_mul_of_pos_right h_step_24779 h_step_16365
  have h_step_20959 : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_step_20959 hL)

theorem le_of_derivation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hP : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have h_step_53852 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have aux_sym_2965 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine lt_of_derivation_lem_96 S ?_ d
    rw [map_mul, map_pow, aux_sym_3246, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)) h_step_53852
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (aux_sym_2965 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_step_49251 : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (aux_sym_2965 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, h_step_49251, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem le_of_derivation_alg_hom_lem_18 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : aux_sym_9970 D a) (aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0) (aux_sym_4786 : aux_sym_2 D S.aux_sym_6643 a ≠ 0)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (s : Bool) (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = aux_sym_78 a (algebraMap K F z) (0, s))
    (hnn : aux_sym_6 D (S.w d) b < aux_sym_2 D (S.w d) b)
    (hmi : S.w d (aux_sym_3 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * aux_sym_4 (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (aux_sym_2142 D (S.δ d) b) := by
  have aux_sym_8036 := hs.ne
  have heq := hs.eq
  have hN : aux_sym_4 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using aux_sym_8036 0
  have aux_sym_9796 : 0 < aux_sym_4 (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_20824 : ∀ i, S.w d (b i) = aux_sym_4 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, htop]
  have h_step_24318 : ∀ i, S.aux_sym_6643 (b i) = aux_sym_4 S.aux_sym_6643 a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_3246]
  have aux_sym_989 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_8036]
  have h_step_53852 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_step_55311 := alg_hom_eq_of_valuation_derivation_lem_6 D S.aux_sym_6643 a z hz (0, s)
  rw [← hb] at h_step_55311
  have he0 : e ≠ 0 := by
    rintro rfl
    apply aux_sym_4786
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 aux_sym_6804 (by rw [← h1.1, h, map_zero])
  have h_step_12408 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 aux_sym_6804 (by rw [← h1.2.1, h, map_zero])
  have hT : S.aux_sym_6643 (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = aux_sym_2 D S.aux_sym_6643 a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have h_step_12366 : ∀ i, D (b i / b 3) = aux_sym_68 D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold aux_sym_68
    field_simp
  have h_step_3241 : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine lt_of_derivation_lem_96 S ?_ d
    rw [hT, map_mul, h_step_12366, map_div₀, map_pow, h_step_24318]
    have hle : S.aux_sym_6643 (aux_sym_68 D b 3 i) / aux_sym_4 S.aux_sym_6643 a ^ 2 ≤ aux_sym_2 D S.aux_sym_6643 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)), ← h_step_55311.2, ← h_step_55311.1]
      unfold aux_sym_2
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_step_55311.1]; exact aux_sym_6804))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.aux_sym_6643 2 * (S.aux_sym_6643 (aux_sym_68 D b 3 i) / aux_sym_4 S.aux_sym_6643 a ^ 2) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a :=
          mul_le_mul' le_rfl hle
      _ < aux_sym_2 D S.aux_sym_6643 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr aux_sym_4786) h_step_53852
  have h_step_39816 : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h_step_47593 := eq_of_derivation_lem_332 S a e _ d 1 3 aux_sym_8036 htop
      (eq_of_derivation_lem_782 S a e he 1 3 (by decide) (aux_sym_3246 1) (aux_sym_3246 3) d)
      (eq_of_derivation_lem_790 S a hs.eq aux_sym_6804 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (aux_sym_68 D b 3 1) = S.w d (aux_sym_68 D a 1 3) := by
      rw [hb]
      cases s
      · simp only [aux_sym_78, aux_sym_389, aux_sym_425]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [eq_of_derivation_lem_66, Valuation.map_neg]
      · simp only [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, if_true]
        simp [aux_sym_68]
    rw [h_step_12366, map_div₀, map_pow, h_step_20824, e1, h_step_47593, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_step_7031 : S.w d ((b 2 / b 3) ^ 4 - 1) * aux_sym_4 (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← h_step_20824 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := aux_sym_989 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) h_step_12408)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_step_39816, ← mul_lt_mul_iff_of_pos_right aux_sym_9796]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          aux_sym_4 (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← h_step_7031]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            aux_sym_4 (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * aux_sym_4 (S.w d) a ^ 4 := by
          simp only [map_mul]
  have aux_sym_5852 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right aux_sym_9796, h_step_7031, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have h_step_7688 : S.w d ((b 2 / b 3) ^ 7 * aux_sym_3 D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, h_step_20824, h_step_20824, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, h_step_20824 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact le_of_derivation_alg_hom_lem_7 D S a z hz hs aux_sym_6804 h1 e he d s aux_sym_3246 htop b hb hnn hmi
    (of_derivation_lem_91 aux_sym_9300 D S d b _ _ h_step_20824 aux_sym_989 h_step_7688 (h_step_3241 1) (h_step_3241 2) hQ aux_sym_5852)

theorem eq_of_derivation_lem_466 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    aux_sym_3 D δ' c 0 - aux_sym_3 D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * aux_sym_68 D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * aux_sym_68 D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * aux_sym_68 D c 1 2) := by
  have aux_sym_7858 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold aux_sym_3 aux_sym_14 aux_sym_68
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, aux_sym_7858,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem of_derivation_lem_288 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (e g : F) (aux_sym_3759 h_step_52536 : Γ)
    (aux_sym_6804 : aux_sym_3759 ≠ 0) (h_step_20981 : h_step_52536 ≠ 0) (h_step_7475 : ∀ i, S.aux_sym_6643 (c i) = aux_sym_3759) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.aux_sym_6643 (c 0 ^ 4 - c 1 ^ 4) = aux_sym_3759 ^ 4) (hR : S.aux_sym_6643 (c 0 ^ 4 - c 2 ^ 4) = aux_sym_3759 ^ 4)
    (aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ h_step_52536 * aux_sym_3759 ^ 2)
    (he0 : S.aux_sym_6643 e * aux_sym_3759 ^ 8 = h_step_52536)
    (h_step_10691 : S.aux_sym_6643 (aux_sym_68 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < h_step_52536)
    (h_step_21099 : S.aux_sym_6643 (aux_sym_3 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * aux_sym_68 D c 1 3)) <
      h_step_52536 * aux_sym_3759 ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (h_step_26496 : S.aux_sym_6643 g ≤ aux_sym_3759 ^ 8)
    (d : S.Dir) :
    S.w d (aux_sym_3 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have h_step_53852 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < h_step_52536 * aux_sym_3759 ^ 7 := zero_lt_iff.mpr (mul_ne_zero h_step_20981 (pow_ne_zero _ aux_sym_6804))
  have h_step_1058 : 0 < aux_sym_3759 := zero_lt_iff.mpr aux_sym_6804
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.aux_sym_6643 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.aux_sym_6643 2 * aux_sym_3759 := fun i => by
    rw [← h_step_7475 i]; exact hφ (c i)
  have aux_sym_799 : S.aux_sym_6643 ((aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < h_step_52536 * aux_sym_3759 ^ 7 := by
    rw [eq_of_derivation_lem_466, map_mul, map_mul, hR]
    have h_step_12338 : ∀ i j k, S.aux_sym_6643 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * aux_sym_68 D c j k) ≤
        S.aux_sym_6643 2 * aux_sym_3759 * (h_step_52536 * aux_sym_3759 ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (aux_sym_7039 j k)
    have hsum := Valuation.map_add_le S.aux_sym_6643 (Valuation.map_sub_le S.aux_sym_6643 (h_step_12338 1 2 3) (h_step_12338 2 1 3))
      (h_step_12338 3 1 2)
    have h4 : S.aux_sym_6643 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' h_step_53852.le h_step_53852.le
    calc S.aux_sym_6643 4 * S.aux_sym_6643 ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * aux_sym_68 D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * aux_sym_68 D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * aux_sym_68 D c 1 2) * aux_sym_3759 ^ 4
        ≤ 1 * (S.aux_sym_6643 2 * aux_sym_3759 * (h_step_52536 * aux_sym_3759 ^ 2)) * aux_sym_3759 ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.aux_sym_6643 2 * (h_step_52536 * aux_sym_3759 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_step_52536 * aux_sym_3759 ^ 7 := mul_lt_of_lt_one_left hpos h_step_53852
  have aux_sym_393 : S.aux_sym_6643 ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (aux_sym_68 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < h_step_52536 * aux_sym_3759 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, h_step_7475, h_step_7475, h_step_7475]
    calc aux_sym_3759 ^ 4 * aux_sym_3759 * (aux_sym_3759 * aux_sym_3759) * S.aux_sym_6643 (aux_sym_68 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < aux_sym_3759 ^ 4 * aux_sym_3759 * (aux_sym_3759 * aux_sym_3759) * h_step_52536 :=
          mul_lt_mul_of_pos_left h_step_10691 (by
            exact zero_lt_iff.mpr (by simp [aux_sym_6804]))
      _ = h_step_52536 * aux_sym_3759 ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have aux_sym_4785 : S.aux_sym_6643 ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < h_step_52536 * aux_sym_3759 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, h_step_7475, h_step_7475, h_step_7475]
    calc aux_sym_3759 ^ 4 * (aux_sym_3759 * aux_sym_3759 * aux_sym_3759) * S.aux_sym_6643 e * (S.aux_sym_6643 2 * S.aux_sym_6643 g)
        ≤ aux_sym_3759 ^ 4 * (aux_sym_3759 * aux_sym_3759 * aux_sym_3759) * S.aux_sym_6643 e * (S.aux_sym_6643 2 * aux_sym_3759 ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl h_step_26496)
      _ = S.aux_sym_6643 2 * ((S.aux_sym_6643 e * aux_sym_3759 ^ 8) * aux_sym_3759 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_step_52536 * aux_sym_3759 ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos h_step_53852
  have hsplit : aux_sym_3 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (aux_sym_3 D (S.δ d) c 0 - aux_sym_3 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (aux_sym_3 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * aux_sym_68 D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (aux_sym_68 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.aux_sym_6643 (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      h_step_52536 * aux_sym_3759 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, h_step_7475, h_step_7475, h_step_7475, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine eq_of_derivation_lem_612 S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt aux_sym_799 h_step_21099)) aux_sym_393)) aux_sym_4785)

theorem eq_of_derivation_lem_511 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hP : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (le_of_derivation_lem_31 S a heq aux_sym_6804 hP aux_sym_3246 d) ?_
  have h_step_53852 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have aux_sym_2965 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine lt_of_derivation_lem_96 S ?_ d
    rw [map_mul, map_pow, aux_sym_3246, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)) h_step_53852
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (aux_sym_2965 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_step_49251 : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (aux_sym_2965 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt h_step_49251 zero_le zero_le))

theorem eq_of_derivation_lem_753 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (hP : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) :
    S.aux_sym_6643 (a 2 ^ 4 - a 3 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
  have h_step_53852 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.aux_sym_6643 (a x ^ 4 + t * a y ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, aux_sym_3246]
      · rcases ht with rfl | rfl <;> simp [aux_sym_3246]
  have hs1 : S.aux_sym_6643 (a 0 ^ 4 + a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, aux_sym_3246, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)) h_step_53852), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.aux_sym_6643 (a 2 ^ 4 - a 3 ^ 4) * S.aux_sym_6643 (a 2 ^ 4 + a 3 ^ 4) =
      S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) * S.aux_sym_6643 (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.aux_sym_6643 (a 2 ^ 4 - a 3 ^ 4) * S.aux_sym_6643 (a 2 ^ 4 + a 3 ^ 4) < aux_sym_4 S.aux_sym_6643 a ^ 4 * aux_sym_4 S.aux_sym_6643 a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)))
  exact absurd prod (ne_of_lt this)

theorem le_of_derivation_alg_hom_lem_34 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have aux_sym_8036 := hs.ne
  have htop := eq_of_valuation_lem_372 (S.w d) a hs.eq hon.1 hon.2.1
  have aux_sym_3246 := eq_of_derivation_lem_278 S a aux_sym_8036 d htop
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← aux_sym_3246 0]; simpa using aux_sym_8036 0
  have hem : 1 ≤ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold aux_sym_644 at hR
  rw [if_neg hc] at hR
  have hnb : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) <
      aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := aux_sym_5944
  unfold aux_sym_2658 at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) *
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have h_step_20143 : S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨le_of_derivation_alg_hom_lem_37 S a z hz X hs aux_sym_6804 h1 e he d s aux_sym_3246 htop hnx, ?_⟩
  have aux_sym_4786 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (le_of_derivation_alg_hom_lem_18 aux_sym_9300 D S a z hz hs aux_sym_6804 aux_sym_4786 h1 e he d s aux_sym_3246 htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) h_step_20143
  · have h_step_21099 := IntermediateFieldValuationNs26.of_derivation_alg_hom_lem_8 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO
      h_step_16059 hX hjm h_step_13830 aux_sym_3246
    have hN : aux_sym_4 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using aux_sym_8036 0
    have h_step_55311 := alg_hom_eq_of_valuation_derivation_lem_6 D S.aux_sym_6643 a z hz (0, s)
    have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) (0, s)) i j) ≤
        aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := fun i j => by
      rw [← h_step_55311.2, ← h_step_55311.1]
      unfold aux_sym_2
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_step_55311.1]; exact aux_sym_6804))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.aux_sym_6643 (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have h_step_20981 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have h_step_26496 : S.aux_sym_6643 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, aux_sym_3246]
      · rw [map_pow, aux_sym_3246]
      · rw [map_mul, map_pow, map_pow, aux_sym_3246, aux_sym_3246, ← pow_add]
    have h_step_29834 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have h_step_51736 : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 aux_sym_6804
      rw [← h1.2.1, h_step_51736, map_zero]
    cases s
    · have hk : aux_sym_634 0 a = aux_sym_78 a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425]
      have hm := of_derivation_lem_288 S (aux_sym_78 a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (aux_sym_4 S.aux_sym_6643 a) (aux_sym_2 D S.aux_sym_6643 a) aux_sym_6804 h_step_20981
        (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_3246])
        (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_8036])
        (by simpa [aux_sym_78, aux_sym_389, aux_sym_425] using h1.1) (by simpa [aux_sym_78, aux_sym_389, aux_sym_425] using h1.2.1) aux_sym_7039 he.1
        (by simpa [aux_sym_78, aux_sym_389, aux_sym_425] using (he.2 1 3 (by decide) (aux_sym_3246 1) (aux_sym_3246 3)).2)
        (by rw [← hk]; exact ((h_step_21099 0).2))
        (by simp only [aux_sym_78, aux_sym_389, aux_sym_425]; simp; linear_combination hs.eq) h_step_26496 d
      have e0 : aux_sym_78 a (algebraMap K F z) (0, false) 0 = a 0 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      have e1 : aux_sym_78 a (algebraMap K F z) (0, false) 1 = a 1 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      have e2 : aux_sym_78 a (algebraMap K F z) (0, false) 2 = a 2 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      have aux_sym_7858 : aux_sym_78 a (algebraMap K F z) (0, false) 3 = a 3 := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
      rw [e0, e1, e2, aux_sym_7858] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ h_step_29834
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : aux_sym_634 2 a = aux_sym_78 a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [aux_sym_634, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have hm := of_derivation_lem_288 S (aux_sym_78 a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (aux_sym_4 S.aux_sym_6643 a) (aux_sym_2 D S.aux_sym_6643 a) aux_sym_6804 h_step_20981
        (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_3246])
        (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_8036])
        (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648] using
          eq_of_derivation_lem_753 S a hs.eq aux_sym_6804 h1.1 aux_sym_3246)
        (by
          have : S.aux_sym_6643 (a 2 ^ 4 - a 0 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648] using this) aux_sym_7039 he.1
        (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68] using (he.2 3 1 (by decide) (aux_sym_3246 3) (aux_sym_3246 1)).2)
        (by rw [← hk]; exact ((h_step_21099 2).2))
        (by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]; linear_combination hs.eq) h_step_26496 d
      have h_step_28935 := eq_of_derivation_lem_511 S a hs.eq aux_sym_6804 h1.1 aux_sym_3246 d
      have h_step_47027 : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : aux_sym_78 a (algebraMap K F z) (0, true) 0 = a 2 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have e1 : aux_sym_78 a (algebraMap K F z) (0, true) 1 = a 3 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have e2 : aux_sym_78 a (algebraMap K F z) (0, true) 2 = a 0 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      have aux_sym_7858 : aux_sym_78 a (algebraMap K F z) (0, true) 3 = a 1 := by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
      rw [e0, e1, e2, aux_sym_7858] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, h_step_28935,
        h_step_47027] at hm
      apply mul_right_cancel₀ h_step_29834
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact le_of_derivation_lem_31 S a hs.eq aux_sym_6804 h1.1 aux_sym_3246 d
    · simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]

theorem eq_of_valuation_lem_37 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 w a ^ 4) :
    ∀ i, w (a i) = aux_sym_4 w a := by
  have hle : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = aux_sym_4 w a ^ 4 → w (a i) = aux_sym_4 w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < aux_sym_4 w a ^ 4 → w (a i) = aux_sym_4 w a →
      w (a j) = aux_sym_4 w a := by
    intro i j hd hi
    apply h4
    have h_step_28542 : w (a i ^ 4) = aux_sym_4 w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [h_step_28542]; exact hd), h_step_28542]
  have h_step_12413 : ∀ i j, w (a i ^ 4 - a j ^ 4) < aux_sym_4 w a ^ 4 → w (a j ^ 4 - a i ^ 4) < aux_sym_4 w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have h_step_8410 : ∀ i, w (a i) < aux_sym_4 w a → w (a i ^ 8) < aux_sym_4 w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨aux_sym_3145, h_step_32407, h12⟩ := hon
  have h0 : w (a 0) = aux_sym_4 w a := by
    by_contra h0
    have aux_sym_7933 := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (h_step_12413 0 1 aux_sym_3145) h)
    have aux_sym_1247 := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (h_step_12413 0 2 h_step_32407) h)
    have aux_sym_2187 : w (a 3) < aux_sym_4 w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < aux_sym_4 w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (h_step_8410 1 l1) (h_step_8410 2 aux_sym_1247))) (h_step_8410 0 aux_sym_7933))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : aux_sym_4 w a = w (a t) := ht
    have aux_sym_3246 : ∀ t, w (a t) < aux_sym_4 w a := by intro t; fin_cases t <;> assumption
    have hlt := aux_sym_3246 t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 aux_sym_3145 h0
  have h2 := hp 0 2 h_step_32407 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < aux_sym_4 w a ^ 4 := lt_of_le_of_lt zero_le aux_sym_3145
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < aux_sym_4 w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ aux_sym_4 w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * aux_sym_4 w a ^ 4 := mul_le_mul' le_rfl hy
        _ < aux_sym_4 w a ^ 4 * aux_sym_4 w a ^ 4 := mul_lt_mul_of_pos_right (h_step_12413 0 1 aux_sym_3145) hpos
    have h_step_45654 : w (a 2 ^ 8) = aux_sym_4 w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have h_step_53984 : w (a 3) ^ 8 = aux_sym_4 w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [h_step_45654]; exact hP), h_step_45654]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp h_step_53984.ge)

theorem alg_hom_of_valuation_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    aux_sym_6 D w (aux_sym_78 a (algebraMap K F z) (1, s)) =
      max (w (aux_sym_68 D a 0 2)) (w (aux_sym_68 D a 1 3)) / aux_sym_4 w a ^ 2 := by
  have hA := (alg_hom_eq_of_valuation_derivation_lem_6 D w a z hz (1, s)).1
  unfold aux_sym_6
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / aux_sym_4 w a ^ 2) (max_comm _ _)

theorem eq_of_derivation_lem_731 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a) : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.aux_sym_6643 (a k))
  intro i
  have hle : S.aux_sym_6643 (a i) ≤ aux_sym_4 S.aux_sym_6643 a := Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a t) := ht
  rw [ht'] at hlt
  have h := lt_of_derivation_lem_96 S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem alg_hom_le_of_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s))) ≤ X := by
  unfold aux_sym_644 at hr
  rw [if_neg hc] at hr
  have hnb : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) <
      aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ aux_sym_5944
    unfold aux_sym_2658
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem le_of_derivation_alg_hom_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (s : Bool)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)
    (aux_sym_1779 : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, aux_sym_8910, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    eq_zero_of_valuation_lem_8 S.aux_sym_6643 a h_step_16059
  have h_step_17190 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_4374 : k ≠ l := by rcases aux_sym_8910 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_54272 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := eq_of_valuation_lem_37 (S.w d) a heq hon
  have hL : ∀ u v, S.w d (aux_sym_68 D a u v / (a u * a v)) = S.w d (aux_sym_68 D a u v) * (aux_sym_4 (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have h_step_36575 : ∀ u v, S.w d (aux_sym_68 D a u v / (a u * a v)) ≤ aux_sym_2 D (S.w d) a := fun u v => by
    rw [hL, aux_sym_2, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set aux_sym_6833 := aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) with hnc
  have aux_sym_11025 : S.w d (aux_sym_68 D a k l / (a k * a l)) ≤ aux_sym_6833 := by
    rw [hL, hnc, alg_hom_of_valuation_derivation_lem_9 D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases aux_sym_8910 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (aux_sym_6833 * aux_sym_2 D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ aux_sym_5944
    rw [← (alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (1, s)).2]
    unfold aux_sym_2658
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := eq_of_valuation_lem_56 (S.w d) e _ _ _ _ _ _ _ _ _
    (eq_of_derivation_lem_782 S a e he i j h_step_17190 hi hj d)
    (eq_of_derivation_lem_782 S a e he k l h_step_4374 hk hl d)
    (eq_of_derivation_lem_782 S a e he m n h_step_54272 hm hn d)
    (eq_of_derivation_lem_257 S a heq hN h1.1 i j hij d)
    (eq_of_derivation_lem_790 S a heq hN h1.2.1 k l aux_sym_8910 d)
    (eq_of_derivation_lem_348 S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact aux_sym_1779 hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (aux_sym_68 D a i j / (a i * a j)) ≤ S.w d (aux_sym_68 D a k l / (a k * a l)) := by
        rw [← eq_of_derivation_lem_782 S a e he i j h_step_17190 hi hj d,
          ← eq_of_derivation_lem_782 S a e he k l h_step_4374 hk hl d, map_mul, map_mul,
          eq_of_derivation_lem_257 S a heq hN h1.1 i j hij d,
          eq_of_derivation_lem_790 S a heq hN h1.2.1 k l aux_sym_8910 d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (aux_sym_68 D a i j / (a i * a j)) ^ 2 * S.w d (aux_sym_68 D a k l / (a k * a l)) *
            S.w d (aux_sym_68 D a m n / (a m * a n))
          ≤ aux_sym_2 D (S.w d) a * aux_sym_6833 * aux_sym_6833 * aux_sym_2 D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (h_step_36575 i j) (hA.trans aux_sym_11025)) aux_sym_11025) (h_step_36575 m n)
        _ = (aux_sym_6833 * aux_sym_2 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (aux_sym_68 D a i j / (a i * a j)) * S.w d (aux_sym_68 D a k l / (a k * a l)) ^ 2 *
          S.w d (aux_sym_68 D a m n / (a m * a n))
        ≤ aux_sym_2 D (S.w d) a * (aux_sym_6833 * aux_sym_6833) * aux_sym_2 D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (h_step_36575 i j) (mul_le_mul' aux_sym_11025 aux_sym_11025)) (h_step_36575 m n)
      _ = (aux_sym_6833 * aux_sym_2 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem le_of_valuation_lem_60 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have aux_sym_1112 := hA.mul (h ^ 2) (h ^ 2)
  have aux_sym_9946 := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at aux_sym_9946
  rw [a2] at aux_sym_1112
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 aux_sym_1112 aux_sym_9946
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine aux_sym_9946.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) aux_sym_1112
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem aux_lem_13533 {F : Type} [Field F]
    (h_step_11878 h_step_46340 aux_sym_2374 aux_sym_5554 h_step_14038 h_step_45130 h_step_19695 h_step_52887 h_step_7704 h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : h_step_19695 = h ^ 8 * h_step_14038 + E * h_step_45130 + e1) (r2 : h_step_45130 = 8 * h ^ 7 * h_step_46340 + e2)
    (aux_sym_1252 : h_step_14038 = 2 * (4 * B ^ 7 * h_step_11878 + (B ^ 4 - 1) + ρ)) (aux_sym_8663 : h_step_52887 = 8 * B ^ 7 * aux_sym_2374)
    (aux_sym_1726 : h_step_7704 = h ^ 8 * h_step_52887 + E * (8 * h ^ 7 * aux_sym_5554)) :
    h ^ 4 * E * (aux_sym_5554 / h) * ((h_step_19695 * aux_sym_5554 - h_step_46340 * h_step_7704) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (aux_sym_5554 / h) * (B ^ 8 * (4 * ((h_step_11878 * aux_sym_5554 - h_step_46340 * aux_sym_2374) / (B * h))) +
        ((B ^ 4 - 1) * (aux_sym_5554 / h) + ρ * (aux_sym_5554 / h) + (E * e2 + e1) * (aux_sym_5554 / h) / (2 * h ^ 8))) := by
  subst r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726
  field_simp
  ring

theorem eq_of_valuation_derivation_lem_319 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : aux_sym_49 2 w δ) (h2 : w 2 < 1)
    (h_step_15702 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (h_step_52102 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (h_step_7795 : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (aux_sym_5336 : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (aux_sym_5555 : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (aux_sym_3657 : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (aux_sym_2142 D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam aux_sym_68
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : aux_sym_246 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold aux_sym_246
    rw [mul_pow, h_step_7795, one_mul]
    field_simp
  have h_step_36023 : aux_sym_246 b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold aux_sym_246
    rw [mul_pow, h_step_7795, one_mul]
    field_simp
  have h_step_16362 : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using h_step_52102)]
  have aux_sym_8602 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_step_52102
  have aux_sym_9403 : aux_sym_2142 D δ b = aux_sym_246 b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3) := by
    unfold aux_sym_2142; ring
  rw [aux_sym_9403, h_step_36023, hbe, hL]
  rw [hL] at aux_sym_5336 aux_sym_5555 aux_sym_3657
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with h_step_41183
  set L := D h / h with h_step_47527
  set J := 4 * symbol D δ B h with h_step_5234
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have aux_sym_5187 := le_of_valuation_lem_60 w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have aux_sym_8526 := aux_lem_13533 (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) aux_sym_8602 hB0 hE h_step_15702
    (by ring) (by ring) (by field_simp; ring)
    (by rw [h_step_41183, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have h_step_7688 : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [h_step_47527, h_step_5234]; unfold symbol
    rw [← aux_sym_8526]; ring
  rw [h_step_7688]
  have aux_sym_5848 : w 2 ≠ 0 := by simpa using h_step_15702
  have h_step_35628 : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le aux_sym_5555)
  have h_step_48128 : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have aux_sym_4104 : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ aux_sym_5555
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) aux_sym_4104) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ aux_sym_5555
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact aux_sym_3657
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have aux_sym_9222 : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, h_step_16362, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact aux_sym_3657)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl aux_sym_5187
          _ = w 2 * w E := by rw [h_step_16362, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, h_step_16362, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ aux_sym_5848, one_mul, one_mul] at this
  have h_step_12352 : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [h_step_48128]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt aux_sym_5336 t2)) aux_sym_9222)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_step_12352, h_step_48128, map_pow, h_step_16362, one_pow,
    one_mul]

theorem le_of_valuation_lem_469 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : aux_sym_49 2 w δ) (h2 : w 2 ≤ 1) (c : F) (h_step_8279 : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, h_step_8279, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have aux_sym_1112 := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 aux_sym_1112 m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, h_step_8279] at aux_sym_1112
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at h_step_8279
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine aux_sym_1112.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem aux_lem_29215 {F : Type} [Field F]
    (x y t c h_step_28366 h_step_32023 h_step_52920 h_step_32269 h_step_40587 h_step_46340 h_step_23688 h_step_5249 h_step_36262 φ aux_sym_2727 aux_sym_2073 AuxStruct54 Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((h_step_5249 * ((t * aux_sym_2073 - y * AuxStruct54) / t ^ 2) - h_step_36262 * (c * ((y * aux_sym_2727 - x * aux_sym_2073) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (AuxStruct54 * h_step_32023 - h_step_52920 * aux_sym_2073) - aux_sym_2727 * (t * h_step_32023 - h_step_52920 * y) + h_step_28366 * (t * aux_sym_2073 - AuxStruct54 * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((h_step_5249 - h_step_23688 - φ * (c * ((y * aux_sym_2727 - x * aux_sym_2073) / y ^ 2))) / (c * (x / y))) *
        (((t * aux_sym_2073 - y * AuxStruct54) / t ^ 2) / (y / t)) -
      4 * ((h_step_36262 - h_step_46340 - φ * ((t * aux_sym_2073 - y * AuxStruct54) / t ^ 2)) / (y / t)) *
        (((y * aux_sym_2727 - x * aux_sym_2073) / y ^ 2) / (x / y)) +
      4 * ((h_step_23688 - c * h_step_40587 - x / y * h_step_32269) / (c * (x / y))) * (((t * aux_sym_2073 - y * AuxStruct54) / t ^ 2) / (y / t)) +
      4 * h_step_32269 / c * (((t * aux_sym_2073 - y * AuxStruct54) / t ^ 2) / (y / t)) -
      4 * ((h_step_28366 - x / y * h_step_32023 - y * h_step_40587) / x) * (((t * aux_sym_2073 - y * AuxStruct54) / t ^ 2) / (y / t)) +
      4 * ((h_step_32023 - y / t * h_step_52920 - t * h_step_46340) / y) * (((y * aux_sym_2727 - x * aux_sym_2073) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem le_of_valuation_lem_301 {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem lt_of_valuation_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : aux_sym_49 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (h_step_8279 : c ^ 4 = 1) (h_step_3241 : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (aux_sym_1247 : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at h_step_8279
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, h_step_8279, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have h_step_39816 : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have h_step_9709 : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, h_step_3241, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have aux_sym_1602 : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have h_step_38456 : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [h_step_9709] at hφ1
  have hφ2 := hφ (y / t)
  rw [h_step_39816] at hφ2
  have aux_sym_9946 := hA.mul c (x / y)
  have aux_sym_3185 := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at aux_sym_3185
  have aux_sym_8362 := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at aux_sym_8362
  simp only [Nat.cast_ofNat] at aux_sym_9946 aux_sym_3185 aux_sym_8362
  unfold symbol
  rw [h_step_39816, h_step_9709, aux_lem_29215 x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, aux_sym_1602, dA]
  have h_step_14072 : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using h_step_14072
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := le_of_valuation_lem_301 w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 aux_sym_1247
  have t2 := le_of_valuation_lem_301 w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have aux_sym_9222 := le_of_valuation_lem_301 w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (aux_sym_9946.trans (le_of_eq (by rw [map_mul]))) aux_sym_1247
  have aux_sym_9739 := le_of_valuation_lem_301 w _ _ (D y / y - D t / t) Λ h2' hx
    (aux_sym_3185.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) aux_sym_1247
  have aux_sym_7625 := le_of_valuation_lem_301 w _ _ (D x / x - D y / y) Λ h2' hy
    (aux_sym_8362.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have aux_sym_8421 : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (le_of_valuation_lem_469 w δ hA h2' c h_step_8279) aux_sym_1247
  have L := fun {u v : F} (hu : w u < Λ) (aux_sym_6589 : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu aux_sym_6589),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu aux_sym_6589)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt h_step_38456)).1 (t2.trans_lt h_step_38456)).2 (aux_sym_9222.trans_lt h_step_38456)).1
    (aux_sym_8421.trans_lt h_step_38456)).1 (aux_sym_9739.trans_lt h_step_38456)).2 (aux_sym_7625.trans_lt h_step_38456)).1

theorem alg_hom_lt_of_valuation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have h_step_10146 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, h_step_10146, map_neg, map_one]
  by_contra hno
  push_neg at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, h_step_10146]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, h_step_10146]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem eq_of_derivation_lem_803 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (aux_sym_989 : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (h_step_52102 : b 3 ≠ 0) (Q : F) (hQ : S.aux_sym_6643 Q = aux_sym_2 D S.aux_sym_6643 a) (hep : aux_sym_2 D S.aux_sym_6643 a ≠ 0)
    (hn : S.aux_sym_6643 (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < aux_sym_2 D S.aux_sym_6643 a * S.aux_sym_6643 (b 0 * b 1 * b 3))
    (l1 : S.aux_sym_6643 (D (b 0) / b 0 - D (b 1) / b 1) ≤ aux_sym_2 D S.aux_sym_6643 a)
    (aux_sym_1247 : S.aux_sym_6643 (D (b 1) / b 1 - D (b 3) / b 3) ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_14704 : S.aux_sym_6643 (lam D b) ≤ aux_sym_2 D S.aux_sym_6643 a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (aux_sym_9466 : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (aux_sym_6640 : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (aux_sym_2142 D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.aux_sym_6643 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, h_step_6706, hB⟩ := alg_hom_lt_of_valuation_lem_12 (S.w d) z hz (b 0 / b 1) aux_sym_9466
  set c := algebraMap K F κ with h_step_47321
  have h_step_8279 : c ^ 4 = 1 := by rw [h_step_47321, ← map_pow, h_step_6706, map_one]
  have h_step_7795 : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, h_step_8279, one_pow]
  have h_step_3241 : D c = 0 := Derivation.map_algebraMap D κ
  have aux_sym_1668 := S.aux_sym_1668
  have h_step_35628 := lt_of_valuation_derivation_lem_32 D S.aux_sym_6643 S.δ0 (S.δ d) aux_sym_1668 φ hφ hs0 (b 0) (b 1) (b 3) c Q
    aux_sym_989 hb1 h_step_52102 h_step_8279 h_step_3241 (aux_sym_2 D S.aux_sym_6643 a) hep l1 aux_sym_1247 hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with h_step_5234
  have h_step_21458 : S.aux_sym_6643 J = aux_sym_2 D S.aux_sym_6643 a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact h_step_35628)
  have h_step_27322 : S.w d J = S.w d Q := eq_of_derivation_lem_612 S (by rw [hQ]; exact h_step_35628) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have aux_sym_5852 : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, h_step_8279, one_mul]
  have aux_sym_5336 : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [aux_sym_5852, map_mul, h_step_27322]; exact aux_sym_6640
  have aux_sym_5555 : S.w d (2 * lam D b) < S.w d J := by
    refine lt_of_derivation_lem_96 S ?_ d
    rw [h_step_21458, map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 (lam D b) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a := mul_le_mul' le_rfl h_step_14704
      _ < aux_sym_2 D S.aux_sym_6643 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have aux_sym_3657 : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ aux_sym_5336
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have h_step_22870 : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl h_step_22870) le_rfl
      _ = _ := by rw [mul_one]
  have h_step_42058 : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, h_step_7795, one_mul]; exact hE
  have hrel := (aux_sym_9300 K F (S.w d) (S.δ d) (lt_of_derivation_lem_14 S d) (S.ap d)).2
  rw [eq_of_valuation_derivation_lem_319 D (S.w d) (S.δ d) (S.ap d) (lt_of_derivation_lem_14 S d) h_step_15702 hrel b
    hb1 h_step_52102 hw c h_step_7795 hB h_step_42058 aux_sym_5336 aux_sym_5555 aux_sym_3657, h_step_27322]

theorem eq_of_derivation_lem_283 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_634 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold aux_sym_3 aux_sym_14 aux_sym_634
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem eq_of_derivation_lem_441 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_634 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold aux_sym_3 aux_sym_14 aux_sym_634
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem aux_lt_lem_666 (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have aux_sym_9796 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero aux_sym_9796))
      _ = 1 := mul_inv_cancel₀ aux_sym_9796
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem lt_of_valuation_lem_100 {F : Type} [Field F] (w : Valuation F Γ) (N aux_sym_2 : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = aux_sym_2) (hep : aux_sym_2 ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h_step_21099 : w (n * R - P * (t * m)) < aux_sym_2 * N ^ 7) (hm : w (m / (x * y) - e * u) < aux_sym_2)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < aux_sym_2 * w (x * y * t) := by
  have h_step_12408 : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have h_step_14072 : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have h_step_43609 : 0 < aux_sym_2 * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have aux_sym_6691 : w (P * t * (x * y) * (m / (x * y) - e * u)) < aux_sym_2 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * aux_sym_2 := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = aux_sym_2 * N ^ 7 := mul_comm _ _
  have aux_sym_5404 : w (P * (x * y * t) * e * (2 * s)) < aux_sym_2 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, h_step_14072, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (aux_sym_2 * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < aux_sym_2 * N ^ 7 := mul_lt_of_lt_one_left h_step_43609 h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < aux_sym_2 * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt h_step_21099 aux_sym_6691)) aux_sym_5404)
  rw [key, map_div₀, hR, h_step_14072, div_eq_mul_inv]
  have aux_sym_9796 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < aux_sym_2 * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero aux_sym_9796))
    _ = aux_sym_2 * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ aux_sym_9796, mul_one]

theorem lt_of_valuation_lem_173 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with h_step_5469
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have h_step_55359 : w x ≤ N ^ 4 := by
    have h_step_6129 : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (h_step_6129 1) (h_step_6129 3))
      (Valuation.map_sub_le _ (h_step_6129 0) (h_step_6129 2))
  refine lt_of_le_of_ne h_step_55359 fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [h_step_5469]; linear_combination heq
  have h_step_22137 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_41736 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left h_step_22137 h2
  have h_step_34892 : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h_step_34892]; exact h_step_41736), h_step_34892]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left h_step_22137 h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem le_of_derivation_alg_hom_lem_6 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (h_step_21099 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 ^ 2 +
      (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3) * (aux_sym_634 k a 1 * aux_sym_68 D (aux_sym_634 k a) 2 3)) <
        aux_sym_2 D S.aux_sym_6643 a ^ 2 * aux_sym_4 S.aux_sym_6643 a ^ 6 ∧
    S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 k a) 0 * (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 2 ^ 4) -
      (aux_sym_634 k a 0 ^ 4 - aux_sym_634 k a 1 ^ 4) * (aux_sym_634 k a 2 * aux_sym_68 D (aux_sym_634 k a) 1 3)) <
        aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0)
    change S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := eq_of_valuation_lem_37 (S.w d) a hs.eq hon
  have aux_sym_3246 := eq_of_derivation_lem_731 S a d htd
  have h_step_3918 : aux_sym_4 (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have h_step_17401 : S.aux_sym_6643 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.aux_sym_6643 (a i) ≤ aux_sym_4 S.aux_sym_6643 a := fun i => le_of_eq (aux_sym_3246 i)
  have aux_sym_3189 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := fun i j => by
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have := aux_sym_3189 0 1
    rw [h0, zero_mul] at this
    exact hs.aux_sym_8187 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.aux_sym_6643 (a 0) * S.aux_sym_6643 (a 0) = aux_sym_4 S.aux_sym_6643 a ^ 2 := by rw [aux_sym_3246 0, sq]
  have pdiv : ∀ i j k l, S.aux_sym_6643 (aux_sym_68 D a i j / (a k * a l)) ≤ aux_sym_2 D S.aux_sym_6643 a := fun i j k l => by
    rw [map_div₀, map_mul, aux_sym_3246 k, aux_sym_3246 l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact aux_sym_3189 i j
  have dl : ∀ i j, S.aux_sym_6643 (D (a i) / a i - D (a j) / a j) ≤ aux_sym_2 D S.aux_sym_6643 a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = aux_sym_68 D a j i / (a j * a i) := by
      unfold aux_sym_68; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have h_step_52212 := lt_of_valuation_lem_173 S.aux_sym_6643 a (aux_sym_4 S.aux_sym_6643 a) hN h_step_17401 hle hs.eq h1.2.1
  have h_step_54561 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    eq_of_derivation_lem_612 S (by rw [h1.2.1]; exact h_step_52212) d
  have h_step_25687 : S.aux_sym_6643 (a 1 ^ 4 - a 3 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact h_step_52212)
  have h_step_44596 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have aux_sym_6910 : S.w d (aux_sym_68 D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← eq_of_derivation_lem_782 S a e he 2 3 (by decide) (aux_sym_3246 2) (aux_sym_3246 3) d, map_mul,
      eq_of_derivation_lem_257 S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have h_step_12408 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have h_step_33014 : S.aux_sym_6643 (a 1 ^ 4 - a 0 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have h_step_18299 : ∀ u v : F, S.aux_sym_6643 u = aux_sym_4 S.aux_sym_6643 a ^ 4 → S.aux_sym_6643 v = aux_sym_4 S.aux_sym_6643 a ^ 4 →
      S.aux_sym_6643 (u * e * v) = aux_sym_2 D S.aux_sym_6643 a := fun u v hu aux_sym_6589 => by
    rw [map_mul, map_mul, hu, aux_sym_6589, ← he.1, mul_comm (aux_sym_4 S.aux_sym_6643 a ^ 4), mul_assoc, ← pow_add]
  have hE := alg_hom_le_of_derivation_lem_9 S a z X d s hr hc aux_sym_5944
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, map_pow, h_step_44596, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : aux_sym_78 a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have aux_sym_10280 : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * aux_sym_68 D a 0 2)) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7 := (h_step_21099 1).2
    rw [eq_of_derivation_lem_283] at aux_sym_10280
    have hn := lt_of_valuation_lem_100 S.aux_sym_6643 (aux_sym_4 S.aux_sym_6643 a) (aux_sym_2 D S.aux_sym_6643 a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (aux_sym_68 D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN h_step_17401 h_step_25687
      h_step_33014 he.1 hep (aux_sym_3246 0) (aux_sym_3246 2) (aux_sym_3246 3) (hs.ne 0) (hs.ne 2) aux_sym_10280
      (he.2 0 2 (by decide) (aux_sym_3246 0) (aux_sym_3246 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_derivation_lem_22 S a 2 2)
        (le_of_derivation_lem_22 S a 3 3)) (le_of_derivation_lem_22 S a 1 3))
    have h_step_29010 : lam D ![a 0, a 2, a 1, a 3] = -(aux_sym_68 D a 2 3 / (a 2 * a 3)) := by
      unfold lam aux_sym_68; simp; ring
    have aux_sym_9466 : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / aux_sym_4 (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have h_step_15425 := eq_of_derivation_lem_803 aux_sym_9300 D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (h_step_18299 _ _ h_step_33014 h_step_25687) hep hn
      (dl 0 2) (dl 2 3) (by rw [h_step_29010, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [aux_sym_9466, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_3918))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [aux_sym_9466, h_step_29010, Valuation.map_neg, aux_sym_6910, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_step_54561]
        exact aux_lt_lem_666 _ _ _ _ h_step_12408 hed hP0 h_step_3918 hon.1)
    rw [h_step_15425, h_step_29010, Valuation.map_neg, aux_sym_6910, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_step_54561] at hE
    exact hE
  | true =>
    have hch : aux_sym_78 a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have aux_sym_5432 : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_634 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * aux_sym_68 D a 1 3)) < aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 7 := (h_step_21099 0).2
    rw [eq_of_derivation_lem_441] at aux_sym_5432
    have hn := lt_of_valuation_lem_100 S.aux_sym_6643 (aux_sym_4 S.aux_sym_6643 a) (aux_sym_2 D S.aux_sym_6643 a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (aux_sym_68 D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN h_step_17401 h1.2.1
      h1.1 he.1 hep (aux_sym_3246 1) (aux_sym_3246 3) (aux_sym_3246 2) (hs.ne 1) (hs.ne 3) aux_sym_5432
      (he.2 1 3 (by decide) (aux_sym_3246 1) (aux_sym_3246 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_derivation_lem_22 S a 1 1)
        (le_of_derivation_lem_22 S a 0 0)) (le_of_derivation_lem_22 S a 0 2))
    have h_step_29010 : lam D ![a 1, a 3, a 0, a 2] = aux_sym_68 D a 2 3 / (a 2 * a 3) := by
      unfold lam aux_sym_68; simp; ring
    have aux_sym_9466 : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / aux_sym_4 (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, h_step_54561]
    have h_step_15425 := eq_of_derivation_lem_803 aux_sym_9300 D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (h_step_18299 _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [h_step_29010]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [aux_sym_9466, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_3918))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [aux_sym_9466, h_step_29010, aux_sym_6910, map_mul, map_mul]
        exact aux_lt_lem_666 _ _ _ _ h_step_12408 hed hP0 h_step_3918 hon.1)
    rw [h_step_15425, h_step_29010, aux_sym_6910, map_mul, map_mul] at hE
    exact hE


theorem le_of_derivation_alg_hom_lem_32 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (1, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0)
    change S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact le_of_derivation_alg_hom_lem_36 S a z X hz hs.eq hN h_step_16059 h1 e he d s aux_sym_5944 hon
    (fun hPR => le_of_derivation_alg_hom_lem_6 aux_sym_9300 D S a z X hz hs h1 e he
      (of_derivation_alg_hom_lem_8 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830
        (eq_of_derivation_lem_731 S a d (eq_of_valuation_lem_37 (S.w d) a hs.eq hon)))
      d s hr hc aux_sym_5944 hon hPR)

theorem eq_of_valuation_lem_304 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 w a ^ 4) :
    ∀ i, w (a i) = aux_sym_4 w a := by
  have hle : ∀ i, w (a i) ≤ aux_sym_4 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ aux_sym_4 w a → w (a i ^ n) < aux_sym_4 w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = aux_sym_4 w a → w (a j) ≠ aux_sym_4 w a →
      w (a i ^ 4 - a j ^ 4) = aux_sym_4 w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = aux_sym_4 w a → w (a j) ≠ aux_sym_4 w a →
      w (a j ^ 4 - a i ^ 4) = aux_sym_4 w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨aux_sym_3145, h_step_32407, h12⟩ := hon
  have c0 : w (a 0) = aux_sym_4 w a → w (a 1) = aux_sym_4 w a ∧ w (a 2) = aux_sym_4 w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at aux_sym_3145; exact lt_irrefl _ aux_sym_3145,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at h_step_32407; exact lt_irrefl _ h_step_32407⟩
  have c1 : w (a 1) = aux_sym_4 w a → w (a 0) = aux_sym_4 w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at aux_sym_3145; exact lt_irrefl _ aux_sym_3145
  have c2 : w (a 2) = aux_sym_4 w a → w (a 0) = aux_sym_4 w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at h_step_32407; exact lt_irrefl _ h_step_32407
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = aux_sym_4 w a := hk.symm
  have hN : aux_sym_4 w a ≠ 0 := by
    intro h0
    have h4 := aux_sym_3145
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = aux_sym_4 w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = aux_sym_4 w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ aux_sym_4 w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < aux_sym_4 w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have h_step_41736 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show aux_sym_4 w a ^ 8 = aux_sym_4 w a ^ 4 * aux_sym_4 w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * aux_sym_4 w a ^ 4 := mul_le_mul' le_rfl hS
          _ < aux_sym_4 w a ^ 4 * aux_sym_4 w a ^ 4 := mul_lt_mul_of_pos_right aux_sym_3145 hpos
      have h_step_21241 := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ h_step_41736, map_pow, h2] at h_step_21241
      exact lt_irrefl _ h_step_21241
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ aux_sym_4 w a := fun h => h0 (c1 h)
    have aux_sym_6544 : w (a 2) ≠ aux_sym_4 w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = aux_sym_4 w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' aux_sym_6544
      · exact hk'
    have h_step_46815 : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = aux_sym_4 w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ h_step_46815, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < aux_sym_4 w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) aux_sym_6544)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem aux_le_lem_2943 (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem alg_hom_of_valuation_derivation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    aux_sym_6 D w (aux_sym_78 a (algebraMap K F z) (2, s)) =
      max (w (aux_sym_68 D a 0 3)) (w (aux_sym_68 D a 1 2)) / aux_sym_4 w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    eq_of_valuation_lem_100 w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (aux_sym_68 D a 2 1) = w (aux_sym_68 D a 1 2) := by
    rw [show aux_sym_68 D a 2 1 = -aux_sym_68 D a 1 2 by simp only [aux_sym_68]; ring, Valuation.map_neg]
  unfold aux_sym_6
  rw [(alg_hom_eq_of_valuation_derivation_lem_6 D w a z hz (2, s)).1]
  cases s
  · have e1 : aux_sym_68 D (aux_sym_78 a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * aux_sym_68 D a 0 3 := by
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68, Derivation.leibniz]; ring
    have e2 : aux_sym_68 D (aux_sym_78 a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * aux_sym_68 D a 2 1 := by
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : aux_sym_68 D (aux_sym_78 a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * aux_sym_68 D a 2 1 := by
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68, Derivation.leibniz]; ring
    have e2 : aux_sym_68 D (aux_sym_78 a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * aux_sym_68 D a 0 3 := by
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem le_of_derivation_alg_hom_lem_4 (h_step_24630 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have h' : S.aux_sym_6643 (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := eq_of_valuation_lem_304 (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, aux_sym_8910, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    eq_zero_of_valuation_lem_8 S.aux_sym_6643 a h_step_16059
  have h_step_17190 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_4374 : k ≠ l := by rcases aux_sym_8910 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_step_54272 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.aux_sym_6643 (a x) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a y) = aux_sym_4 S.aux_sym_6643 a →
      S.w d (aux_sym_68 D a x y) / aux_sym_4 (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, eq_of_derivation_lem_782 S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have aux_sym_6823 : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) := by
    rw [alg_hom_of_valuation_derivation_lem_7 D (S.w d) a z hz s,
      ← eq_of_derivation_lem_348 S a hs.eq hN h1.2.2 m n hmn d, ← hL m n h_step_54272 hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h_step_48778 : ∀ x y, x ≠ y → S.aux_sym_6643 (a x) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a y) = aux_sym_4 S.aux_sym_6643 a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(alg_hom_eq_of_valuation_derivation_lem_6 D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold aux_sym_2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) := by
    rw [← eq_of_derivation_lem_257 S a hs.eq hN h1.1 i j hij d]; exact h_step_48778 i j h_step_17190 hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) := by
    rw [← eq_of_derivation_lem_790 S a hs.eq hN h1.2.1 k l aux_sym_8910 d]; exact h_step_48778 k l h_step_4374 hk hl
  have aux_sym_5944 := (alg_hom_le_of_derivation_lem_19 h_step_24630 D S a z X hz hs ht d (2, s) hr).1
  have aux_sym_8036 : aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) *
      aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ aux_sym_5944)
    unfold aux_sym_2658
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := aux_le_lem_2943 _ _ _ _ _ _ X hq aux_sym_6823 hP hR aux_sym_8036
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem le_of_valuation_lem_183 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem le_of_derivation_alg_hom_lem (h_step_24630 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact le_of_derivation_alg_hom_lem_4 h_step_24630 D S a z X hz hs ht h_step_16059 h1 e he d s hr hon hq
  · exact le_of_valuation_lem_183 (S.w d) a e X hq (hH hq)

theorem alg_hom_le_of_derivation_lem_7 (h_step_24630 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1) :
    S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s))) ≤ X := by
  have aux_sym_5944 := (alg_hom_le_of_derivation_lem_19 h_step_24630 D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold aux_sym_644 at hR
  rw [if_neg hc] at hR
  have hnb : aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) <
      aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ aux_sym_5944)
  unfold aux_sym_2658
  rw [if_pos hnb]
  exact le_max_right _ _

theorem of_derivation_lem_159 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : aux_sym_49 2 S.aux_sym_6643 (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.aux_sym_1668
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.aux_sym_6643 g * S.aux_sym_6643 (S.δ d h - S.δ0 h - φ * D h) ≤ S.aux_sym_6643 g * (S.aux_sym_6643 2 * S.aux_sym_6643 h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.aux_sym_6643 2 * (S.aux_sym_6643 g * S.aux_sym_6643 h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.aux_sym_6643 h * S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 h * (S.aux_sym_6643 2 * S.aux_sym_6643 g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.aux_sym_6643 2 * (S.aux_sym_6643 g * S.aux_sym_6643 h) := by rw [mul_left_comm, mul_comm (S.aux_sym_6643 h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem eq_of_derivation_lem_309 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem lt_of_valuation_lem_162 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem lt_of_valuation_lem_33 {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have aux_sym_10234 : w ζ = 1 := by
    have h_step_21241 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    lt_of_valuation_lem_162 w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := lt_of_valuation_lem_162 w x h2 (le_of_eq hx1) hx2
  have h_step_40277 : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have h_step_10556 : w (ζ ^ 4 - 1) < 1 :=
    lt_of_valuation_lem_162 w (ζ ^ 4) h2 (by rw [map_pow, aux_sym_10234, one_pow])
      (by rw [← pow_mul]; exact h_step_40277)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    lt_of_valuation_lem_162 w (ζ ^ 2) h2 (by rw [map_pow, aux_sym_10234, one_pow])
      (by rw [← pow_mul]; exact h_step_10556)
  have h_step_45611 : w (ζ - 1) < 1 := lt_of_valuation_lem_162 w ζ h2 (le_of_eq aux_sym_10234) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h_step_45611)
  rw [map_mul, aux_sym_10234, one_mul]
  exact hxx

theorem eq_of_derivation_lem_500 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (h_step_5815 : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [h_step_5815, hL]
  field_simp
  ring

theorem eq_of_derivation_lem_703 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_step_19052 : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    aux_sym_2142 D δ (aux_sym_78 a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((aux_sym_68 D a 1 3 / (a 1 * a 3)) *
      ((aux_sym_68 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have aux_sym_4691 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have hc : aux_sym_78 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero aux_sym_4691 h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero aux_sym_4691 h2) h1
  have h_step_5815 : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [aux_sym_68, smul_eq_mul]
    field_simp
  have hs := eq_of_derivation_lem_500 D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (aux_sym_68 D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 h_step_5815 hL
  rw [← hs, hc]
  simp only [aux_sym_2142, aux_sym_246, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have aux_sym_7039 : aux_sym_68 D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * aux_sym_68 D a 1 3 := by
    simp [aux_sym_68, Derivation.leibniz, h_step_19052]
    ring
  rw [aux_sym_7039]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (aux_sym_68 D a 1 3 * S) * heq

theorem le_of_valuation_lem_432 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have aux_sym_10234 : w ζ = 1 := by
    have h_step_21241 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : aux_sym_4 w ![1, 0, 0, ζ] = 1 := by
    unfold aux_sym_4
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [aux_sym_10234]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := aux_sym_9300 K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have aux_sym_1538 : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with h_step_53689
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [h_step_53689]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, aux_sym_10234, one_mul]
    exact hT
  · rw [map_mul, map_mul, aux_sym_10234, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' h_step_18870 aux_sym_1538
      _ = w 2 := one_mul _

theorem lt_of_valuation_lem_10 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have aux_sym_10642 : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr aux_sym_10642) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem eq_of_derivation_lem_328 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    aux_sym_14 D a b 0 = b 1 * aux_sym_68 D a 2 3 - b 2 * aux_sym_68 D a 1 3 + b 3 * aux_sym_68 D a 1 2 := by
  unfold aux_sym_14 aux_sym_68
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem of_derivation_lem_292 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + aux_sym_14 D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * aux_sym_68 D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * aux_sym_68 D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [eq_of_derivation_lem_328]
  unfold symbol
  simp only [Function.comp, aux_sym_68]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem lt_of_derivation_lem_143 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.aux_sym_6643 (a i) = N) (aux_sym_6804 : N ≠ 0) (aux_sym_4786 : T ≠ 0)
    (aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ T * N ^ 2) :
    S.aux_sym_6643 (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      aux_sym_3 D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => aux_sym_6804 (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := of_derivation_lem_159 S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + aux_sym_3 D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * aux_sym_68 D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * aux_sym_68 D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * aux_sym_68 D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * aux_sym_68 D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * aux_sym_68 D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := of_derivation_lem_292 D (S.δ d) a h1 h2 h3
    rw [eq_of_derivation_lem_328] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold aux_sym_3
    rw [eq_of_derivation_lem_328, e1]
    simp only [Function.comp, aux_sym_68]
    field_simp
    ring
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.aux_sym_6643 (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self aux_sym_6804]
  have hex : ∀ i, S.aux_sym_6643 (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.aux_sym_6643 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.aux_sym_6643 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.aux_sym_6643 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.aux_sym_6643 u ≤ S.aux_sym_6643 2 * N →
      S.aux_sym_6643 (u * aux_sym_68 D a i j) ≤ S.aux_sym_6643 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (aux_sym_7039 i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.aux_sym_6643 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' aux_sym_5848.le aux_sym_5848.le
  have aux_sym_4271 : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero aux_sym_6804 aux_sym_6804) aux_sym_6804
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.aux_sym_6643 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.aux_sym_6643 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.aux_sym_6643 2 * N * (T * N ^ 2) = S.aux_sym_6643 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ aux_sym_4271]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr aux_sym_4786) aux_sym_5848

theorem lt_of_derivation_lem_137 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.aux_sym_6643 (a i) = N) (aux_sym_6804 : N ≠ 0) (hT : S.aux_sym_6643 e * N ^ 8 = T) (aux_sym_4786 : T ≠ 0)
    (aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ T * N ^ 2)
    (h13 : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.aux_sym_6643 (aux_sym_3 D S.δ0 a 0) ≤ T * N ^ 3)
    (h_step_13830 : S.aux_sym_6643 (aux_sym_3 D S.δ0 a 0 ^ 2 + a 1 * a 2 * aux_sym_68 D a 1 3 * aux_sym_68 D a 2 3) ≤
      S.aux_sym_6643 2 * T ^ 2 * N ^ 6) :
    S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr aux_sym_4786
  have h_step_16365 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  have aux_sym_8036 : ∀ i, a i ≠ 0 := fun i h0 => aux_sym_6804 (by rw [← hN i, h0, map_zero])
  have hs := lt_of_derivation_lem_143 S d a N T hN aux_sym_6804 aux_sym_4786 aux_sym_7039
  have hsub : ∀ x y : F, ∀ g : Γ, S.aux_sym_6643 x < g → S.aux_sym_6643 y < g → S.aux_sym_6643 (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.aux_sym_6643 x ≤ T → S.aux_sym_6643 y < T → S.aux_sym_6643 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.aux_sym_6643 x * S.aux_sym_6643 y ≤ T * S.aux_sym_6643 y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have h_step_37784 : ∀ x y : F, S.aux_sym_6643 x < T → S.aux_sym_6643 y ≤ T → S.aux_sym_6643 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.aux_sym_6643 (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.aux_sym_6643 (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.aux_sym_6643 (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : aux_sym_68 D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (aux_sym_68 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have h_step_23927 : S.aux_sym_6643 (aux_sym_68 D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : aux_sym_68 D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (aux_sym_68 D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have aux_sym_4271 : S.aux_sym_6643 (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have aux_sym_7333 : S.aux_sym_6643 (aux_sym_3 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, aux_sym_4271]
    exact (div_le_iff₀ (pow_pos h_step_16365 3)).mpr hm
  have hn : S.aux_sym_6643 ((aux_sym_3 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_68 D a 2 3 / (a 2 * a 3))) ≤ S.aux_sym_6643 2 * T ^ 2 := by
    have e1 : (aux_sym_3 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        aux_sym_68 D a 1 3 / (a 1 * a 3) * (aux_sym_68 D a 2 3 / (a 2 * a 3)) =
        (aux_sym_3 D S.δ0 a 0 ^ 2 + a 1 * a 2 * aux_sym_68 D a 1 3 * aux_sym_68 D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := aux_sym_8036 1; have := aux_sym_8036 2; have := aux_sym_8036 3
      field_simp
    rw [e1, map_div₀, map_pow, aux_sym_4271, ← pow_mul]
    exact (div_le_iff₀ (pow_pos h_step_16365 _)).mpr h_step_13830
  have h4 : ∀ i j, S.aux_sym_6643 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have h_step_20334 : ∀ i j, S.aux_sym_6643 (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.aux_sym_6643 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (h_step_20334 0 2)
  have aux_sym_514 : S.aux_sym_6643 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (h_step_20334 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.aux_sym_6643 ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.aux_sym_6643 2 ≤ 1 := le_of_lt h2
  have hc : S.aux_sym_6643 ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have h_step_16852 : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, h_step_16852]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, h_step_16852]; exact mul_le_mul' aux_sym_514 (hsq 0 2)
    · rw [map_mul, map_mul, h_step_16852]
      calc S.aux_sym_6643 2 * S.aux_sym_6643 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.aux_sym_6643 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) aux_sym_514
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := aux_sym_68 D a 1 3 / (a 1 * a 3) with h_step_47527
  set l23 := aux_sym_68 D a 2 3 / (a 2 * a 3) with h_step_50335
  set M0 := aux_sym_3 D S.δ0 a 0 / (a 1 * a 2 * a 3) with h_step_40210
  set aux_sym_4960 := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with h_step_47321
  have key : (L + aux_sym_4960) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (aux_sym_4960 + M0) * (2 * (L - M0) + (aux_sym_4960 + M0)) := by
    rw [h_step_47321]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.aux_sym_6643 e ^ 2 * (S.aux_sym_6643 2 * S.aux_sym_6643 c) ≤ S.aux_sym_6643 e ^ 2 * (S.aux_sym_6643 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.aux_sym_6643 2 * (S.aux_sym_6643 e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.aux_sym_6643 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact h_step_37784 _ _ h13 (Valuation.map_sub_le _ hL h_step_23927)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 L * S.aux_sym_6643 M0 ≤ S.aux_sym_6643 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) aux_sym_7333
      _ = S.aux_sym_6643 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine h_step_37784 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL aux_sym_7333)
      _ = T := one_mul _

theorem of_derivation_lem_213 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (h_step_19052 : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (aux_sym_68 D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, h_step_19052, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = aux_sym_68 D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [aux_sym_68, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem alg_hom_of_derivation_lem_21 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T aux_sym_10849 : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.aux_sym_6643 (a i) = N) (aux_sym_6804 : N ≠ 0) (hT : S.aux_sym_6643 e * N ^ 8 = T) (aux_sym_4786 : T ≠ 0)
    (aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ T * N ^ 2)
    (h13 : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.aux_sym_6643 ((aux_sym_68 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = aux_sym_10849) (h_step_29834 : S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_10849 ^ 4)
    (h_step_17269 : S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_10849 ^ 4) :
    S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have h_step_18011 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_19052 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [eq_of_derivation_lem_703 D (S.δ d) a _ h_step_18011 h_step_19052 heq aux_sym_8036 hbe htwo]
  generalize algebraMap K F z = ζ at h_step_18011 h_step_19052 ⊢
  have aux_sym_4691 : ζ ≠ 0 := by
    intro h0
    rw [h0] at h_step_18011
    norm_num at h_step_18011
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have h_step_38452 : S.w d 2 < 1 := lt_of_derivation_lem_14 S d
  have h_step_41701 : S.aux_sym_6643 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_step_6280 : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt h_step_38452)
  have h_step_16843 : S.w d ζ = 1 := eq_of_valuation_lem_100 (S.w d) h_step_18011
  have h_step_17540 : S.aux_sym_6643 ζ = 1 := eq_of_valuation_lem_100 S.aux_sym_6643 h_step_18011
  have h_step_5438 : aux_sym_10849 ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have h_step_10556 : S.aux_sym_6643 (ζ ^ 4 - 1) < 1 := by
    have h_step_40277 : S.aux_sym_6643 ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, h_step_18011, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact h_step_41701
    exact lt_of_valuation_lem_162 S.aux_sym_6643 (ζ ^ 4) h_step_41701 (by rw [map_pow, h_step_17540, one_pow]) h_step_40277
  have h_step_41466 : (0 : Γ) < T := zero_lt_iff.mpr aux_sym_4786
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact aux_sym_4786 hT.symm
  have h_step_12408 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 aux_sym_6804 hR.symm
  have h_step_17208 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 aux_sym_6804 hQ.symm
  have aux_sym_10642 : S.aux_sym_6643 (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have h_step_33717 : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 h_step_12408) h_step_17208))
  have hu : S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine eq_of_derivation_lem_612 S ?_ d
    refine lt_of_valuation_lem_10 S.aux_sym_6643 _ _ h_step_41701 ?_
    rw [aux_sym_10642]
    exact hu2
  have h_step_55636 : S.aux_sym_6643 (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have h_step_14704 : S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : aux_sym_68 D a 1 3 / (a 1 * a 3) = (aux_sym_68 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl h_step_55636
  have h_step_55136 : S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine eq_of_derivation_lem_612 S ?_ d
    have h_step_2433 : S.aux_sym_6643 (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [h_step_2433]
    have e1 : aux_sym_68 D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (aux_sym_68 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.aux_sym_6643 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.aux_sym_6643 e * (S.aux_sym_6643 2 * S.aux_sym_6643 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.aux_sym_6643 2 * (S.aux_sym_6643 e * S.aux_sym_6643 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.aux_sym_6643 2 * (S.aux_sym_6643 e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left h_step_41466 h_step_41701
  have h_step_36067 : S.w d (2 * (aux_sym_68 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine lt_of_derivation_lem_96 S ?_ d
    rw [aux_sym_10642, map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) ≤ S.aux_sym_6643 2 * T := mul_le_mul' le_rfl h_step_14704
      _ < T := mul_lt_of_lt_one_left h_step_41466 h_step_41701
  have h_step_50794 : S.w d ((ζ ^ 4 - 1) * (aux_sym_68 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine lt_of_derivation_lem_96 S ?_ d
    rw [aux_sym_10642, map_mul]
    calc S.aux_sym_6643 (ζ ^ 4 - 1) * S.aux_sym_6643 (aux_sym_68 D a 1 3 / (a 1 * a 3)) ≤ S.aux_sym_6643 (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl h_step_14704
      _ < T := mul_lt_of_lt_one_left h_step_41466 h_step_10556
  have aux_sym_4595 : ∀ g : F, S.w d g < aux_sym_10849 ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 h_step_5438))).mpr hg
  have hRs := aux_sym_4595 _ h_step_29834
  have hQs := aux_sym_4595 _ h_step_17269
  have h_step_28211 : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, h_step_16843, hd, hd, one_mul, div_self h_step_5438]
  have h_step_14786 : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right h_step_33717 ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine eq_of_derivation_lem_612 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, h_step_17540, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 aux_sym_6804)]
    exact h_step_10556
  have aux_sym_9572 : S.w d ((aux_sym_68 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_step_55136, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_step_14786 _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, h_step_16843, one_pow, one_mul]
    exact hRs
  have h_step_28230 : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have h_step_6099 : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact lt_of_valuation_lem_33 (S.w d) ζ (a 2 / a 1) h_step_38452 h_step_18011 h_step_28230
  have hE := (aux_sym_9300 K F (S.w d) (S.δ d) h_step_38452 (S.ap d)).2 (ζ * a 2 / a 1) h_step_6099
  have h_step_40633 : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine eq_of_derivation_lem_612 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, h_step_18011]
      field_simp
      ring
    have hg : S.aux_sym_6643 (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 aux_sym_6804), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) h_step_41701
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 aux_sym_6804))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, h_step_28211, one_pow]
  have hL2 : S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact h_step_36067
  have hM3 : S.w d (aux_sym_68 D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [h_step_55136, h_step_40633, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_step_14786 _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have aux_sym_10464 : S.w d ((aux_sym_68 D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_6280) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := le_of_valuation_lem_432 aux_sym_9300 (K := K) (S.w d) (S.δ d) h_step_38452 (S.ap d) ζ h_step_18011
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self h_step_5438]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, h_step_16843, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans h_step_6280 (le_of_lt h_step_38452)) A
        _ = S.w d 2 := by rw [h_step_16843, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have aux_sym_9278 : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (aux_sym_68 D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, h_step_28211, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have aux_sym_2708 : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (aux_sym_68 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, h_step_28211, one_pow, one_mul]
    exact h_step_50794
  have hdiff := of_derivation_lem_213 D (S.δ d) a ζ aux_sym_4691 h_step_19052 h1 h2 h3
  have h_step_42392 : (aux_sym_68 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (aux_sym_68 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((aux_sym_68 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (aux_sym_68 D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (aux_sym_68 D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have h_step_12352 : S.w d ((aux_sym_68 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (aux_sym_68 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (aux_sym_68 D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (aux_sym_68 D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (aux_sym_68 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, h_step_28211, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ aux_sym_9572 aux_sym_10464) aux_sym_9278) aux_sym_2708
  have h_step_48128 : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, h_step_28211, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self h_step_5438, one_pow]
  rw [h_step_42392, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_step_12352, map_mul, hu, h_step_55136, h_step_48128, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem eq_of_valuation_lem_279 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : aux_sym_4 w b = N := by
  unfold aux_sym_4
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem aux_eq_lem_15133 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem eq_of_derivation_lem_213 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (aux_sym_8036 : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a) : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
  have aux_sym_6653 : S.w d (a 0) ≠ 0 := by simpa using aux_sym_8036 0
  have aux_sym_3753 : ∀ i, S.aux_sym_6643 (a i / a 0) = 1 := fun i => by
    have aux_sym_1538 : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self aux_sym_6653
    have h0 : S.aux_sym_6643 (a i / a 0) ≠ 0 := by simpa using div_ne_zero (aux_sym_8036 i) (aux_sym_8036 0)
    refine aux_sym_5763 h0 one_ne_zero ?_ ?_
    · rw [← S.size d, aux_sym_1538]
    · rw [S.aux_sym_4058, ← map_one S.aux_sym_6643, S.aux_sym_4058]
  have hi : ∀ i, S.aux_sym_6643 (a i) = S.aux_sym_6643 (a 0) := fun i => by
    have h := aux_sym_3753 i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using aux_sym_8036 0)] at h
    exact h
  intro i
  rw [eq_of_valuation_lem_279 S.aux_sym_6643 a (S.aux_sym_6643 (a 0)) hi, hi i]

theorem le_of_valuation_derivation_lem_135 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (aux_sym_6804 : N ≠ 0) (h : aux_sym_8363 D w δ b ≤ c) :
    w (aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) ≤ c * N ^ 6 := by
  have hnA := eq_of_valuation_lem_279 w b N hb
  unfold aux_sym_8363 at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold aux_decl_519 at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) / N ^ 7) * N ^ 6 =
      w (aux_sym_3 D δ b 0 ^ 2 + b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_6804)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem eq_of_derivation_lem_297 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_648 a) 0 = aux_sym_3 D δ a 2 := by
  unfold aux_sym_3 aux_sym_14
  congr 1
  simp [Matrix.det_fin_three, aux_sym_648, Fin.succAbove]
  try ring

theorem le_of_derivation_alg_hom_lem_19 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := eq_of_valuation_lem_304 (S.w d) a hs.eq hon
  have hw0 := eq_of_derivation_lem_213 S a hs.ne d hd
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : aux_sym_4 S.aux_sym_6643 a ^ 2 ≠ 0 := pow_ne_zero _ aux_sym_6804
  have hsup : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_37502 : aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := by
    unfold aux_sym_2
    exact div_mul_cancel₀ _ hN2
  have aux_sym_7039 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := fun i j => by
    rw [h_step_37502]; exact hsup i j
  have aux_sym_4786 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have h := aux_sym_7039 0 1
    rw [h0, zero_mul] at h
    exact hs.aux_sym_8187 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have h_step_22342 : ∀ k, S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := aux_sym_6281 D S.aux_sym_6643 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold aux_sym_6281 at h
    have e : S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) / aux_sym_4 S.aux_sym_6643 a ^ 3 * aux_sym_4 S.aux_sym_6643 a ^ 3 = S.aux_sym_6643 (aux_sym_3 D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ aux_sym_6804)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have h_step_53406 := le_of_valuation_derivation_lem_135 D S.aux_sym_6643 S.δ0 a _ _ hw0 aux_sym_6804 (h_step_13830 0)
  have hu2 := lt_of_derivation_lem_137 S d a e _ _ hs.eq hw0 aux_sym_6804 he.1 aux_sym_4786 aux_sym_7039
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (h_step_22342 0) h_step_53406
  have cF := alg_hom_of_derivation_lem_21 aux_sym_9300 S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 aux_sym_6804
    he.1 aux_sym_4786 aux_sym_7039 (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have aux_sym_989 : aux_sym_648 a 0 = a 2 := rfl
  have hb1 : aux_sym_648 a 1 = a 3 := rfl
  have hb2 : aux_sym_648 a 2 = a 0 := rfl
  have h_step_52102 : aux_sym_648 a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, aux_sym_648 a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_step_40690 : aux_sym_648 a 0 ^ 8 + aux_sym_648 a 3 ^ 8 = aux_sym_648 a 1 ^ 8 + aux_sym_648 a 2 ^ 8 := by
    rw [aux_sym_989, hb1, hb2, h_step_52102]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, aux_sym_648 a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have h_step_36686 : aux_sym_648 a 0 ^ 8 + aux_sym_648 a 3 ^ 8 ≠ 0 := by
    rw [aux_sym_989, h_step_52102]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have h_step_16038 : ∀ i, S.aux_sym_6643 (aux_sym_648 a i) = aux_sym_4 S.aux_sym_6643 a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (aux_sym_648 a i) = aux_sym_4 (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have h_step_10465 : ∀ i j, S.aux_sym_6643 (aux_sym_68 D (aux_sym_648 a) i j) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold aux_sym_68
    rw [hk, hl]
    exact aux_sym_7039 k l
  have hmb : S.aux_sym_6643 (aux_sym_3 D S.δ0 (aux_sym_648 a) 0) ≤ aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 S.aux_sym_6643 a ^ 3 := by
    rw [eq_of_derivation_lem_297]; exact h_step_22342 2
  have h_step_44551 := le_of_valuation_derivation_lem_135 D S.aux_sym_6643 S.δ0 (aux_sym_648 a) _ _ h_step_16038 aux_sym_6804 (h_step_13830 2)
  have h_step_28946 := lt_of_derivation_lem_137 S d (aux_sym_648 a) e _ _ h_step_40690 h_step_16038 aux_sym_6804 he.1 aux_sym_4786 h_step_10465
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb h_step_44551
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have h_step_21208 : S.aux_sym_6643 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have aux_sym_4595 : S.aux_sym_6643 ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.aux_sym_6643 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < aux_sym_4 S.aux_sym_6643 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804)
    rw [hdiff, h_step_21208, map_mul]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (le_of_derivation_lem_22 S a 1 2)
            (le_of_derivation_lem_22 S a 3 0))
      _ < aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.aux_sym_6643 (aux_sym_648 a 1 ^ 4 - aux_sym_648 a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
    rw [hb1, hb2]
    refine aux_eq_lem_15133 ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ aux_sym_4595, h_step_21208, ← pow_mul]
  have h_step_17269 : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine aux_eq_lem_15133 ?_
    rw [← map_pow, ← map_pow]
    exact eq_of_derivation_lem_612 S aux_sym_4595 d
  have hRb : S.aux_sym_6643 (aux_sym_648 a 0 ^ 4 - aux_sym_648 a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 := by
    rw [aux_sym_989, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have h_step_52009 : S.w d (aux_sym_648 a 0 ^ 4 - aux_sym_648 a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 := by
    rw [aux_sym_989, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have h_step_334 : S.w d (aux_sym_648 a 1 ^ 4 - aux_sym_648 a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 := by
    rw [hb1, hb2, h_step_17269]; exact hon.2.2
  have aux_sym_10075 := alg_hom_of_derivation_lem_21 aux_sym_9300 S d (aux_sym_648 a) z hz e _ _ _ h_step_40690 hneb h_step_36686 h_step_16038 aux_sym_6804
    he.1 aux_sym_4786 h_step_10465 (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 h_step_28946 hRb hQb hdb h_step_52009 h_step_334
  have hch : aux_sym_78 a (algebraMap K F z) (2, true) = aux_sym_78 (aux_sym_648 a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  have hV : S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, aux_sym_10075, aux_sym_989, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), h_step_17269]
  have hE := alg_hom_le_of_derivation_lem_7 h_step_24630 D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem le_of_derivation_alg_hom_lem_12 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir)
    (s : Bool)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)))
    (hc : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (2, s)) < 1)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_step_45072 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact le_of_derivation_alg_hom_lem h_step_24630 D S a z X hz hs ht h_step_16059 h1 e he d s hr hon
    (fun hq => le_of_derivation_alg_hom_lem_19 aux_sym_9300 h_step_24630 D S a z X hz hs ht h1 e he hjm h_step_13830 d s hr hc
      hon hq)

end IntermediateFieldValuationNs50

theorem le_of_derivation_alg_hom_lem_13 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (hd : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨aux_sym_5944, h_step_45072⟩ := alg_hom_le_of_derivation_lem_19 h_step_24630 D S a z X hz hs ht d (f, s) hq
  by_cases hc : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_25 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072
    · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_15 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072
    · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_35 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < aux_sym_4 (S.w d) a ^ 4
    · fin_cases f
      · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_34 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072 hon
      · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_32 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072 hon
      · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_12 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072 hon
    · fin_cases f
      · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_21 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072 hon
      · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_8 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072 hon
      · exact IntermediateFieldValuationNs50.le_of_derivation_alg_hom_lem_10 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d s hq hc aux_sym_5944 h_step_45072 hon

theorem aux_lt_lem_1124 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) < toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem lt_of_derivation_lem_73 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have h_step_16362 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_step_16362
  have h_step_20919 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_step_5274 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (aux_lt_lem_1124 h_step_5274 h_step_20919 hc)))
    · have := aux_sym_5763 h_step_20919 h_step_5274 hc.symm (by rw [S.aux_sym_4058, S.aux_sym_4058])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply aux_lt_lem_1124 ((Valuation.ne_zero_iff _).mpr hg) h_step_16362
  rw [S.size, S.size]
  exact hl

theorem eq_of_derivation_lem_613 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g h : F} (d : S.Dir) (hg : S.aux_sym_6643 g ≤ S.aux_sym_6643 h)
    (hd : S.w d h ≤ S.w d g) : S.aux_sym_6643 g = S.aux_sym_6643 h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (lt_of_derivation_lem_73 S hlt d) (not_lt.mpr hd))

theorem alg_hom_eq_of_valuation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have h_step_21241 : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h_step_21241, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h_step_21241, one_pow])

theorem eq_of_valuation_derivation_lem_63 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ aux_sym_4 V c = aux_sym_4 V a ∧ aux_sym_2 D V c = aux_sym_2 D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (aux_sym_68 D c i j) = V (aux_sym_68 D a (σ i) (σ j)) := fun i j => by
    have e : aux_sym_68 D c i j = u i * u j * aux_sym_68 D a (σ i) (σ j) := by
      simp only [aux_sym_68, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : aux_sym_4 V c = aux_sym_4 V a := by
    unfold aux_sym_4
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold aux_sym_2
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem aux_eq_lem_16655 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, aux_sym_78 a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [aux_sym_78, aux_sym_389, aux_sym_425]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]

theorem aux_le_lem_4010 (E Q N t aux_sym_2 P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ aux_sym_2 * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * aux_sym_2) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (aux_sym_2 * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * aux_sym_2) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem aux_le_lem_959 (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem le_of_valuation_lem_325 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem le_of_derivation_lem_28 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.aux_sym_6643 (2 * y ^ 4) < S.aux_sym_6643 (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have aux_sym_1264 : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (lt_of_derivation_lem_73 S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, aux_sym_1264, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem le_of_derivation_lem_141 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.aux_sym_6643 (2 * x ^ 4 * y ^ 4) < S.aux_sym_6643 ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have aux_sym_1264 : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (lt_of_derivation_lem_73 S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, aux_sym_1264, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem le_of_derivation_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (hs : aux_sym_9970 D a)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * aux_sym_4 (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * aux_sym_4 (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ aux_sym_4 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_step_35814 : ∀ k, S.aux_sym_6643 (a k) ≤ aux_sym_4 S.aux_sym_6643 a := fun k =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ k)
  have aux_sym_6804 : 0 < aux_sym_4 S.aux_sym_6643 a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (h_step_35814 0)
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have aux_sym_4074 : ∀ y x : F, S.aux_sym_6643 y ≤ aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 x = aux_sym_4 S.aux_sym_6643 a ^ 4 →
      S.aux_sym_6643 (2 * y ^ 4) < S.aux_sym_6643 x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos aux_sym_6804 4) h2)
  have h_step_49251 : ∀ x y : F, S.aux_sym_6643 x ≤ aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 y ≤ aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (x ^ 4 - y ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 →
      S.aux_sym_6643 (2 * x ^ 4 * y ^ 4) < S.aux_sym_6643 ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos aux_sym_6804 4) (pow_pos aux_sym_6804 4)) h2)
  have h_step_39727 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_step_15640 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_step_46467 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (le_of_valuation_lem_325 _ _ _ m hi hj)
    · exact Or.inr (Or.inl (le_of_valuation_lem_325 _ _ _ m hi hj))
    · exact Or.inr (Or.inr (le_of_derivation_lem_141 S d _ _ _ _ m h_step_46467 hi hj
        (h_step_49251 _ _ (h_step_35814 1) (h_step_35814 2) h1.2.2)))
    · exact Or.inl (le_of_valuation_lem_325 _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (le_of_valuation_lem_325 _ _ _ m hi hj))
    · exact Or.inr (Or.inl (le_of_derivation_lem_28 S d _ _ _ _ m h_step_15640 hi hj
        (aux_sym_4074 _ _ (h_step_35814 2) h1.2.1)))
    · exact Or.inr (Or.inl (le_of_valuation_lem_325 _ _ _ m hj hi))
    · exact Or.inr (Or.inr (le_of_valuation_lem_325 _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (le_of_derivation_lem_28 S d _ _ _ _ m h_step_39727 hi hj (aux_sym_4074 _ _ (h_step_35814 1) h1.1))
    · exact Or.inr (Or.inr (le_of_derivation_lem_141 S d _ _ _ _ m h_step_46467 hj hi
        (h_step_49251 _ _ (h_step_35814 1) (h_step_35814 2) h1.2.2)))
    · exact Or.inr (Or.inl (le_of_derivation_lem_28 S d _ _ _ _ m h_step_15640 hj hi
        (aux_sym_4074 _ _ (h_step_35814 2) h1.2.1)))
    · exact Or.inl (le_of_derivation_lem_28 S d _ _ _ _ m h_step_39727 hj hi (aux_sym_4074 _ _ (h_step_35814 1) h1.1))
    · exact absurd rfl hij
  have := aux_le_lem_959 _ _ _ m _ (le_of_valuation_lem_325 _ _ _ _ (hle 0) (hle 1))
    (le_of_valuation_lem_325 _ _ _ _ (hle 0) (hle 2)) (le_of_valuation_lem_325 _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem le_of_derivation_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : aux_sym_9970 D a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : aux_sym_4 (S.w d) c = aux_sym_4 (S.w d) a) (hep : aux_sym_2 D (S.w d) c = aux_sym_2 D (S.w d) a)
    (hem : aux_sym (S.w d) c < 1) (hR : ¬ aux_sym_644 D (S.w d) (S.δ d) c)
    (hxi : max (aux_sym_2030 D (S.w d) c * aux_sym_2 D (S.w d) a) (aux_sym_6281 D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * aux_sym_4 (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * aux_sym_4 (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ aux_sym_4 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_step_35814 : ∀ k, S.aux_sym_6643 (a k) ≤ aux_sym_4 S.aux_sym_6643 a := fun k =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have aux_sym_6804 : 0 < aux_sym_4 (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have h_step_3203 : aux_sym (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / aux_sym_4 (S.w d) a := by
    rw [aux_sym, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < aux_sym_4 (S.w d) a := by
    rw [h_step_3203] at hem
    exact (div_lt_one₀ aux_sym_6804).mp hem
  have hX1 : max (aux_sym_2030 D (S.w d) c * aux_sym_2 D (S.w d) a) (aux_sym_6281 D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (aux_sym (S.w d) c * aux_sym_2 D (S.w d) a) ^ 2 ≤ X := by
    rw [aux_sym_644, if_pos hem, hep] at hR
    by_cases hp : aux_sym_2030 D (S.w d) c < aux_sym (S.w d) c * aux_sym_2 D (S.w d) a
    · have hq : aux_sym (S.w d) c * aux_sym_2 D (S.w d) a ≤ aux_sym_6281 D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', h_step_30180, h_step_19369⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.aux_sym_6643 (a i') = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨l', h_step_53027, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.aux_sym_6643 (a l') = aux_sym_4 S.aux_sym_6643 a := by
      rcases le_total (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (h_step_16059 i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (h_step_16059 i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [h_step_30180]
      rcases h_step_53027 with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (eq_of_derivation_lem_613 S d ((h_step_35814 i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have h_step_47642 : S.w d (a k) = aux_sym_4 (S.w d) a := hk.symm
  have aux_sym_6142 : S.aux_sym_6643 (a k) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.aux_sym_6643 (a k)
    exact (eq_of_derivation_lem_613 S d ((h_step_35814 k).trans hl.le)
      ((hle l).trans h_step_47642.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, h_step_30180] at h_step_47642
    rw [h_step_47642] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨h_step_52225, hdiff⟩ := he.2 k i' hki aux_sym_6142 hi'0
  have h_step_56106 : S.aux_sym_6643 (e * (a k ^ 8 + a i' ^ 8)) = aux_sym_2 D S.aux_sym_6643 a := by
    rw [map_mul, h_step_52225, he.1]
  have h0 : S.aux_sym_6643 (aux_sym_68 D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.aux_sym_6643 (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [h_step_56106]
    exact hdiff
  have h_step_46993 := Valuation.map_eq_of_sub_lt _ (lt_of_derivation_lem_73 S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = aux_sym_4 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, h_step_47642]
    rw [map_pow, map_pow, h_step_47642, h_step_30180]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have h_step_10498 : aux_sym (S.w d) c * aux_sym_4 (S.w d) a = S.w d (a i') := by
    rw [h_step_3203, div_mul_cancel₀ _ aux_sym_6804.ne', h_step_30180]
  have aux_sym_9449 : 0 < aux_sym (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at h_step_10498
    exact (hpos i').ne' h_step_10498.symm
  have hP : S.w d (aux_sym_68 D a k i') = S.w d e * aux_sym_4 (S.w d) a ^ 8 *
      (aux_sym_4 (S.w d) a * (aux_sym (S.w d) c * aux_sym_4 (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, h_step_47642, ← h_step_10498] at h_step_46993
    exact (div_eq_iff (mul_pos aux_sym_6804 (mul_pos aux_sym_9449 aux_sym_6804)).ne').mp h_step_46993
  have aux_sym_7039 : S.w d (aux_sym_68 D a k i') ≤ aux_sym_2 D (S.w d) a * aux_sym_4 (S.w d) a ^ 2 := by
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [h_step_30180]; exact le_max_left _ _)
    (by rw [h_step_30180]; exact le_max_right _ _)
  rw [← h_step_10498] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (aux_le_lem_4010 _ _ _ _ _ _ aux_sym_6804 aux_sym_9449 hP aux_sym_7039 hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (aux_le_lem_4010 _ _ _ _ _ _ aux_sym_6804 aux_sym_9449 hP aux_sym_7039 hQ.2).trans hXe

theorem le_of_derivation_alg_hom_lem_30 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (hd : ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (hd' : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold aux_sym_5675 at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := aux_eq_lem_16655 a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact alg_hom_eq_of_valuation_lem_5 _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨h_step_8070, hnA, hep⟩ := eq_of_valuation_derivation_lem_63 D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have aux_sym_3145 : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact le_of_derivation_lem_88 D S a _ X hs h_step_16059 e he d (σ 0) (σ 1) aux_sym_3145 (h_step_8070 0) (h_step_8070 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => le_of_derivation_lem_80 S a hs h1 d (σ 0) (σ 1) aux_sym_3145 m hi hj)

theorem lt_of_derivation_lem_36 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (g h : F) (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have h_step_3438 : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_step_3438
  have hg0 : S.aux_sym_6643 g ≠ 0 := by simpa using hg
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have h_step_20954 : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' < aux_sym_9748 γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) < toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
      conv_lhs => rw [aux_eq_lem_2280 h1, aux_eq_lem_2280 h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
    rcases (h_step_20954 hg0 aux_sym_8602).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.aux_sym_4058, S.aux_sym_4058] at h2
      exact absurd h2 (lt_irrefl _)
  exact (h_step_20954 hgd h_step_3438).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem le_of_valuation_lem_399 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ aux_sym w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ aux_sym_4 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : aux_sym_4 w c = 0
  · rw [hN]
    exact zero_le'
  simp only [aux_sym, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem eq_of_valuation_lem_39 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = aux_sym_4 w a ∨ w (a j) = aux_sym_4 w a := by
  have hm : max (w (a i)) (w (a j)) = aux_sym_4 w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem le_of_derivation_lem_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : aux_sym_4 S.aux_sym_6643 a ≠ 0) (hB : S.aux_sym_6643 B = aux_sym_4 S.aux_sym_6643 a ^ 4) (hy : S.aux_sym_6643 y ≤ aux_sym_4 S.aux_sym_6643 a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a)
    (hl : S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = aux_sym_4 (S.w d) a)
    (hj : S.w d (a j) = aux_sym_4 (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ aux_sym_2 D (S.w d) a := by
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_22137 : 0 < aux_sym_4 S.aux_sym_6643 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_45557 : S.aux_sym_6643 (B ^ 2) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have aux_sym_4173 : S.aux_sym_6643 (2 * y) < S.aux_sym_6643 (B ^ 2) := by
    rw [h_step_45557, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left h_step_22137 h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ aux_sym_4173, h_step_45557]
  have aux_sym_4289 : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (lt_of_derivation_lem_36 S _ _ aux_sym_4173 d), Valuation.map_pow]
  have aux_sym_2136 : S.aux_sym_6643 (e * (a i ^ 8 + a j ^ 8)) = aux_sym_2 D S.aux_sym_6643 a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.aux_sym_6643 (e * (a i ^ 8 + a j ^ 8)) := by
    rw [aux_sym_2136]
    exact hl
  have h_step_42921 : S.w d (aux_sym_68 D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : aux_sym_68 D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (lt_of_derivation_lem_36 S _ _ hl' d),
      Valuation.map_mul, aux_sym_4289]
  rw [← h_step_42921]
  have h_step_3918 : aux_sym_4 (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (aux_sym_68 D a i j) ≤ aux_sym_2 D (S.w d) a * aux_sym_4 (S.w d) a ^ 2 := by
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero _ h_step_3918)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (aux_sym_68 D a i j) / aux_sym_4 (S.w d) a ^ 2
      ≤ aux_sym_2 D (S.w d) a * aux_sym_4 (S.w d) a ^ 2 / aux_sym_4 (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = aux_sym_2 D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ h_step_3918)

theorem le_of_valuation_lem_411 {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have aux_sym_2708 : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (aux_sym_2708 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (aux_sym_2708 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem le_of_derivation_alg_hom_lem_9 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (hd : ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    have h0 : S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a :=
      Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : aux_sym_2 D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold aux_sym_5675 at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have aux_sym_10234 : S.w d (algebraMap K F z) = 1 := by
    have h_step_21241 : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_step_21241 (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd h_step_21241 (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (aux_sym_78 a (algebraMap K F z) q k) ≤
      max (S.w d (aux_sym_78 a (algebraMap K F z) q 0)) (S.w d (aux_sym_78 a (algebraMap K F z) q 1)) :=
    fun q k => le_of_valuation_lem_399 (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have aux_sym_3078 := eq_of_valuation_lem_39 (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (0, false) 2)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (0, false) 3)
  have h_step_53994 := eq_of_valuation_lem_39 (S.w d) a 2 3
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (0, true) 2)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have h_step_17267 := eq_of_valuation_lem_39 (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (1, false) 3)
  have h_step_11777 := eq_of_valuation_lem_39 (S.w d) a 1 3
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (1, true) 3)
    (le_max_right _ _)
  have aux_sym_1061 := eq_of_valuation_lem_39 (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (2, false) 3)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (2, false) 2)
    (le_max_right _ _)
  have aux_sym_10698 := eq_of_valuation_lem_39 (S.w d) a 2 1
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_10234] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = aux_sym_4 (S.w d) a → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    intro i hi
    by_contra h0
    obtain ⟨aux_sym_3336, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.aux_sym_6643 (a k))
    have e0 : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a aux_sym_3336) := hj0
    have hlt : S.aux_sym_6643 (a i) < S.aux_sym_6643 (a aux_sym_3336) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ i)) h0
    have h3 := lt_of_derivation_lem_36 S _ _ hlt d
    have h4 : S.w d (a aux_sym_3336) ≤ aux_sym_4 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ aux_sym_3336)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.aux_sym_6643 B = aux_sym_4 S.aux_sym_6643 a ^ 4 → S.aux_sym_6643 y ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = aux_sym_4 (S.w d) a →
      S.w d (a j) = aux_sym_4 (S.w d) a → S.w d e * S.w d B ^ 2 ≤ aux_sym_2 D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => le_of_derivation_lem_111 S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.aux_sym_6643 (a i) ≤ aux_sym_4 S.aux_sym_6643 a := fun i =>
    Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ i)
  have h_step_37049 : ∀ i j, S.aux_sym_6643 (a i ^ 4 * a j ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have aux_sym_9427 : ∀ i, S.aux_sym_6643 (a i ^ 8) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have h_step_41424 : S.aux_sym_6643 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (aux_sym_9427 1) (aux_sym_9427 0)) (h_step_37049 0 2)
  have h_step_38137 : S.aux_sym_6643 (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (aux_sym_9427 2) (aux_sym_9427 0)) (h_step_37049 0 1)
  have h_step_6830 := key 0 1 (by decide) _ _ h1.1 (h_step_37049 0 1) (by ring)
  have h_step_43414 := key 0 2 (by decide) _ _ h1.2.1 (h_step_37049 0 2) (by ring)
  have h_step_9500 := key 1 2 (by decide) _ _ h1.2.2 (h_step_37049 1 2) (by ring)
  have h_step_2715 := key 0 3 (by decide) _ _ h1.2.2 (h_step_37049 1 2) (by linear_combination hs.eq)
  have h_step_38335 := key 1 3 (by decide) _ _ h1.2.1 h_step_41424 (by linear_combination hs.eq)
  have h_step_31089 := key 2 3 (by decide) _ _ h1.1 h_step_38137 (by linear_combination hs.eq)
  have fin := le_of_valuation_lem_411 (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (aux_sym_2 D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = aux_sym_4 (S.w d) a
  · by_cases t1 : S.w d (a 1) = aux_sym_4 (S.w d) a
    · by_cases t2 : S.w d (a 2) = aux_sym_4 (S.w d) a
      · exact fin (h_step_6830 t0 t1) (h_step_43414 t0 t2) (h_step_9500 t1 t2) hT
      · have aux_sym_9222 := h_step_53994.resolve_left t2
        exact fin (h_step_6830 t0 t1) (h_step_38335 t1 aux_sym_9222) (h_step_2715 t0 aux_sym_9222) hT
    · have t2 := aux_sym_10698.resolve_right t1
      have aux_sym_9222 := h_step_11777.resolve_left t1
      exact fin (h_step_31089 t2 aux_sym_9222) (h_step_43414 t0 t2) (h_step_2715 t0 aux_sym_9222) hT
  · have t1 := aux_sym_3078.resolve_left t0
    have t2 := h_step_17267.resolve_left t0
    have aux_sym_9222 := aux_sym_1061.resolve_left t0
    exact fin (h_step_31089 t2 aux_sym_9222) (h_step_38335 t1 aux_sym_9222) (h_step_9500 t1 t2) hT

theorem lt_of_derivation_lem_101 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.aux_sym_6643 x ≠ 0 := by simpa using hx
  have h_step_2737 : S.aux_sym_6643 y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : aux_sym_6360 (S.aux_sym_6643 x) < aux_sym_6360 (S.aux_sym_6643 y) := by
    have e := h
    rw [aux_eq_lem_2280 hx0, aux_eq_lem_2280 h_step_2737, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.aux_sym_4058] at e
  rw [aux_eq_lem_2280 hxd, aux_eq_lem_2280 hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem aux_sym_3854 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {x y : F} (h : S.aux_sym_6643 (x - y) < S.aux_sym_6643 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (lt_of_derivation_lem_101 S h d)]

theorem alg_hom_eq_of_derivation_lem_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (c : K) (h : S.aux_sym_6643 (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine aux_sym_5763 (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.aux_sym_4058]

theorem le_of_derivation_alg_hom_lem_27 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (h_step_16059 : ∀ i j, i ≠ j → max (S.aux_sym_6643 (a i)) (S.aux_sym_6643 (a j)) = aux_sym_4 S.aux_sym_6643 a)
    (hX : X = aux_sym_2 D S.aux_sym_6643 a ^ 2) (hjm : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a)
    (h_step_13830 : ∀ k, aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k a) ≤ S.aux_sym_6643 2 * aux_sym_2 D S.aux_sym_6643 a ^ 2)
    (h1 : S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4)
    (e : F) (he : S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a)
    (hK : ∃ c : K, S.aux_sym_6643 (algebraMap K F c) = 1 ∧ S.aux_sym_6643 (algebraMap K F c - 1) = 1 ∧
      S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < aux_sym_4 S.aux_sym_6643 a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a →
      ∀ d, S.w d (aux_sym_68 D a i j / (a i * a j)) ≤ aux_sym_2 D S.aux_sym_6643 a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, aux_sym_514, hR, hPc⟩ := hK
  have hai : ∀ k, S.aux_sym_6643 (a k) ≤ aux_sym_4 S.aux_sym_6643 a := fun k =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ k)
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    intro h0
    have h_step_44196 := hai 0
    rw [h0] at h_step_44196
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h_step_44196 zero_le))
  have h2 : S.aux_sym_6643 (2 : F) < 1 := by simpa using S.small
  have aux_sym_9796 : 0 < aux_sym_4 S.aux_sym_6643 a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_22137 : 0 < aux_sym_4 S.aux_sym_6643 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.aux_sym_6643 (a k ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have h_step_21241 : ∀ k l, S.aux_sym_6643 (a k ^ 4 * a l ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 := fun k l =>
    calc S.aux_sym_6643 (a k ^ 4 * a l ^ 4) = S.aux_sym_6643 (a k ^ 4) * S.aux_sym_6643 (a l ^ 4) := map_mul _ _ _
      _ ≤ aux_sym_4 S.aux_sym_6643 a ^ 4 * aux_sym_4 S.aux_sym_6643 a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = aux_sym_4 S.aux_sym_6643 a ^ 8 := by rw [← pow_add]
  have h_step_6837 : S.aux_sym_6643 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < aux_sym_4 S.aux_sym_6643 a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.aux_sym_6643 (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ aux_sym_4 S.aux_sym_6643 a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact h_step_21241 _ _
    have hsq : S.aux_sym_6643 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (aux_sym_4 S.aux_sym_6643 a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_le_mul' le_rfl hu
        _ < aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_lt_of_lt_one_left h_step_22137 h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have aux_sym_4595 : ∀ t, S.aux_sym_6643 t ≤ aux_sym_4 S.aux_sym_6643 a ^ 4 →
      S.aux_sym_6643 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < aux_sym_4 S.aux_sym_6643 a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_step_6837 (by
      rw [map_mul]
      calc _ ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 4 := mul_le_mul' le_rfl ht
        _ < aux_sym_4 S.aux_sym_6643 a ^ 4 := mul_lt_of_lt_one_left aux_sym_9796 h2))
  have hwc := alg_hom_eq_of_derivation_lem_5 S c hc1
  have hc' : S.aux_sym_6643 (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, aux_sym_514]
  have h_step_28935 : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.aux_sym_6643 (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [aux_sym_3854 S h d, map_mul, hwc, one_mul]
  have h_step_17269 : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.aux_sym_6643 ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.aux_sym_6643 (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [aux_sym_3854 S h d, map_mul, alg_hom_eq_of_derivation_lem_5 S _ hc', one_mul]
  have h_step_12017 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.aux_sym_6643 ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact aux_sym_4595 _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [aux_sym_3854 S h d, h_step_17269]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.aux_sym_6643 ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact aux_sym_4595 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [aux_sym_3854 S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.aux_sym_6643 ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact aux_sym_4595 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [aux_sym_3854 S h d, h_step_28935]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact h_step_28935 d | exact rfl | exact h_step_17269 d | exact h_step_12017 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (h_step_28935 d) | exact hsym _ _ d | exact (hsym _ _ d).trans (h_step_17269 d)
      | exact (hsym _ _ d).trans (h_step_12017 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.aux_sym_6643 ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.aux_sym_6643 (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.aux_sym_6643 2 * aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_le_mul' le_rfl (h_step_21241 i j)
        _ < aux_sym_4 S.aux_sym_6643 a ^ 8 := mul_lt_of_lt_one_left h_step_22137 h2
    exact aux_sym_3854 S h d
  have hE : S.aux_sym_6643 (e * (a i ^ 8 + a j ^ 8)) = aux_sym_2 D S.aux_sym_6643 a := by rw [map_mul, hy, he.1]
  have hla : S.w d (aux_sym_68 D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [aux_sym_3854 S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, h_step_28935 d, h_step_17269 d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end IntermediateFieldValuationNs26

theorem alg_hom_lt_of_derivation_lem_15 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a) :
    (∃ c : K, S.aux_sym_6643 (algebraMap K F c) = 1 ∧ S.aux_sym_6643 (algebraMap K F c - 1) = 1 ∧
      S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < aux_sym_4 S.aux_sym_6643 a ^ 4) ∧
    (∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → ∃ κ : K,
      S.aux_sym_6643 (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a ∧
      S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - algebraMap K F κ) < aux_sym_2 D S.aux_sym_6643 a) := by
  have hN : aux_sym_4 S.aux_sym_6643 a ≠ 0 := by
    have h0 : S.aux_sym_6643 (a 0) ≤ aux_sym_4 S.aux_sym_6643 a :=
      Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨h_step_16059, hX, hjm, h_step_13830⟩ := IntermediateFieldValuationNs26.le_of_derivation_alg_hom_lem_16 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO
  have key : (S.aux_sym_6643 (a 0 ^ 4 - a 1 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧ S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 (a 1 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4) ∧ ∃ e : F, S.aux_sym_6643 e * aux_sym_4 S.aux_sym_6643 a ^ 8 = aux_sym_2 D S.aux_sym_6643 a ∧ ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a i ^ 8 + a j ^ 8) = aux_sym_4 S.aux_sym_6643 a ^ 8 ∧
        S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < aux_sym_2 D S.aux_sym_6643 a := by
    by_cases aux_sym_3246 : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a
    · have h_step_49162 := IntermediateFieldValuationNs26.of_derivation_alg_hom_lem_8 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 aux_sym_3246
      have h_step_19514 := IntermediateFieldValuationNs26.of_derivation_alg_hom_lem_11 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 aux_sym_3246
      obtain ⟨hP, hR⟩ := IntermediateFieldValuationNs26.eq_of_derivation_alg_hom_lem_18 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 aux_sym_3246 h_step_49162 h_step_19514
      have hQ := IntermediateFieldValuationNs26.eq_of_derivation_alg_hom_lem_17 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 aux_sym_3246 h_step_49162 h_step_19514
      exact ⟨⟨hP, hR, hQ⟩, IntermediateFieldValuationNs26.lt_of_derivation_alg_hom_lem_11 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 aux_sym_3246 h_step_49162 h_step_19514 ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.aux_sym_6643 (a k) < aux_sym_4 S.aux_sym_6643 a := by
        push_neg at aux_sym_3246
        obtain ⟨k, hk⟩ := aux_sym_3246
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := IntermediateFieldValuationNs26.eq_of_derivation_alg_hom_lem_11 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 hk
      exact ⟨h1, IntermediateFieldValuationNs26.lt_of_derivation_alg_hom_lem_3 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have h_step_33749 := he.2
  have hT : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have h_step_54353 : 0 < X := zero_lt_iff.mpr ht.1.1
  have aux_sym_9796 : aux_sym_4 S.aux_sym_6643 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => aux_sym_9796 (by rw [← h1.1, h, map_zero])
  have h_step_12408 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => aux_sym_9796 (by rw [← h1.2.1, h, map_zero])
  have h_step_17208 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => aux_sym_9796 (by rw [← h1.2.2, h, map_zero])
  have h_step_20478 : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have h_step_42222 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_20478) hP0) (pow_ne_zero _ h_step_12408)) h_step_17208
  have h_step_21108 : S.aux_sym_6643 (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have h_step_43943 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases h_step_26893 : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)
    · exact IntermediateFieldValuationNs26.le_of_derivation_alg_hom_lem_13 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d h_step_26893
    · by_cases h_step_38452 : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1
      · exact IntermediateFieldValuationNs26.le_of_derivation_alg_hom_lem_30 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d h_step_26893 h_step_38452
      · exact IntermediateFieldValuationNs26.le_of_derivation_alg_hom_lem_9 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he d h_step_26893 h_step_38452
  have h_step_54421 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    eq_of_derivation_lem_710 S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using h_step_42222)
      (fun d => (h_step_43943 d).2) (fun d => by rw [S.size, h_step_21108]) _ h_step_42222 (by rw [h_step_21108]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff h_step_12408 h_step_42222]
      ring
    rw [eq, map_div₀, h_step_54421 d, div_le_one₀ h_step_54353]
    exact (h_step_43943 d).1
  have hK := alg_hom_eq_of_derivation_lem_11 S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := IntermediateFieldValuationNs26.le_of_derivation_alg_hom_lem_27 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO h_step_16059 hX hjm h_step_13830 h1 e he hK h_step_54421
  refine ⟨hK, alg_hom_lt_of_derivation_lem_11 S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := h_step_33749 i j hij hi hj
  have aux_sym_6589 : S.aux_sym_6643 (e * (a i ^ 8 + a j ^ 8)) = aux_sym_2 D S.aux_sym_6643 a := by rw [map_mul, hu, he0]
  have eq : aux_sym_68 D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (aux_sym_68 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [aux_sym_6589]; exact hl), aux_sym_6589]

theorem aux_sym_2963 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ (aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' < aux_sym_9748 γ) := by
  have e : γ < γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) < toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem lt_of_derivation_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have h_step_41484 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_step_41484
  have h_step_9735 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_step_30322 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_step_33069 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
    rcases (aux_sym_2963 h_step_30322 h_step_33069).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.aux_sym_4058, S.aux_sym_4058] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (aux_sym_2963 h_step_9735 h_step_41484).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem alg_hom_eq_of_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (c : K) (hc : S.aux_sym_6643 (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine aux_sym_5763 ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [aux_sym_9748]
    rfl

theorem eq_of_valuation_lem_297 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h_step_21241 : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem of_valuation_lem {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have aux_sym_7858 : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at aux_sym_7858
  exact lt_irrefl _ aux_sym_7858

theorem eq_of_valuation_lem_242 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have aux_sym_10464 : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left aux_sym_10464 h2
  have aux_sym_4074 : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left aux_sym_10464 h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v aux_sym_4074, hsq]

theorem aux_lem_13866 (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (aux_sym_8380 : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (aux_sym_1183 : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (h_step_24976 : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (h_step_36910 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (aux_sym_5378 : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have aux_sym_7933 := hle 0
  have l1 := hle 1
  have aux_sym_1247 := hle 2
  have aux_sym_2187 := hle 3
  clear hle
  rcases aux_sym_7933.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases aux_sym_1247.lt_or_eq with h2 | h2 <;> rcases aux_sym_2187.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem of_valuation_lem_6 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have aux_sym_10327 : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have h_step_46467 : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have aux_sym_7247 : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have aux_sym_8380 : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    of_valuation_lem v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, h_step_46467]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    of_valuation_lem v (p := b 1) (q := b 0) (r := b 2) (by rw [aux_sym_10327]) hq hr
  have aux_sym_1183 : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    of_valuation_lem v (p := b 2) (q := b 0) (r := b 1) (by rw [aux_sym_7247, h1]) hq hr
  have h_step_14053 : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨aux_sym_6713, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (h_step_14053 1 3 g1) (h_step_14053 2 3 g2))
      (h_step_14053 0 3 aux_sym_6713)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have h_step_24976 : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨aux_sym_6713, g1, g2, aux_sym_8244⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [aux_sym_6713]; exact g2), aux_sym_6713]
    have := (eq_of_valuation_lem_242 v h2 hB aux_sym_6713 g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 aux_sym_8244).1)
  have h_step_36910 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨aux_sym_6713, g2, g1, aux_sym_8244⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [aux_sym_6713]; exact g1), aux_sym_6713]
    have := (eq_of_valuation_lem_242 v h2 hB aux_sym_6713 g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 aux_sym_8244).1)
  have aux_sym_5378 : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, aux_sym_6713, aux_sym_8244⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact aux_sym_6713), g1]
    have := (eq_of_valuation_lem_242 v h2 hB g2 g1 (h3.trans (aux_sym_10327.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 aux_sym_6713 aux_sym_8244).2)
  exact aux_lem_13866 (fun k => v (b k)) B hle hex aux_sym_8380 T1 aux_sym_1183 U h_step_24976 h_step_36910 aux_sym_5378 i j hij hi hj

theorem eq_of_valuation_lem_119 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    aux_sym_4 v b = aux_sym_4 v a := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)

theorem lt_of_valuation_lem_8 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : aux_sym_4 v b = aux_sym_4 v a) (ha : aux_sym_4 v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < aux_sym_4 v a → v (a j) < aux_sym_4 v a → False) : ¬ aux_sym v b < 1 := by
  intro h
  unfold aux_sym at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem alg_hom_lt_of_derivation_lem_10 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (hK : (∃ c : K, S.aux_sym_6643 (algebraMap K F c) = 1 ∧ S.aux_sym_6643 (algebraMap K F c - 1) = 1 ∧
      S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < aux_sym_4 S.aux_sym_6643 a ^ 4)) :
    ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, aux_sym_514, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := lt_of_derivation_lem_37 S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have h_step_40277 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := eq_of_valuation_lem_297 _ h_step_40277
  have h_step_8070 : S.w d (algebraMap K F c) = 1 := alg_hom_eq_of_derivation_lem_4 S d c hc1
  have h_step_5597 : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact alg_hom_eq_of_derivation_lem_4 S d _ (by rw [map_sub, map_one]; exact aux_sym_514)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := lt_of_derivation_lem_37 S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_step_8070, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have aux_sym_7858 : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_step_5597, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ aux_sym_4 (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : aux_sym_4 (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < aux_sym_4 (S.w d) a → S.w d (a j) < aux_sym_4 (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine of_valuation_lem_6 (S.w d) (fun k => a k ^ 4) (aux_sym_4 (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 aux_sym_7858 i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : aux_sym_4 (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact lt_of_valuation_lem_8 _ a _ 0 1 (by decide) (by simp [aux_sym_78, aux_sym_389, aux_sym_425])
      (by simp [aux_sym_78, aux_sym_389, aux_sym_425]) (by simp [aux_sym_78, aux_sym_389, aux_sym_425]) hnA hno
  · exact lt_of_valuation_lem_8 _ a _ 2 3 (by decide) (by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
      (by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
      (eq_of_valuation_lem_119 _ a _
        (fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, Fin.exists_fin_succ]))
      hnA hno
  · exact lt_of_valuation_lem_8 _ a _ 0 2 (by decide) (by simp [aux_sym_78, aux_sym_389, aux_sym_425])
      (by simp [aux_sym_78, aux_sym_389, aux_sym_425])
      (eq_of_valuation_lem_119 _ a _
        (fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, Fin.exists_fin_succ]))
      hnA hno
  · exact lt_of_valuation_lem_8 _ a _ 1 3 (by decide) (by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
      (by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
      (eq_of_valuation_lem_119 _ a _
        (fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, Fin.exists_fin_succ]))
      hnA hno
  · exact lt_of_valuation_lem_8 _ a _ 0 3 (by decide) (by simp [aux_sym_78, aux_sym_389, aux_sym_425])
      (by simp [aux_sym_78, aux_sym_389, aux_sym_425, hζ])
      (eq_of_valuation_lem_119 _ a _
        (fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact lt_of_valuation_lem_8 _ a _ 2 1 (by decide) (by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
      (by simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hζ])
      (eq_of_valuation_lem_119 _ a _
        (fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem aux_lt_lem_615 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem aux_lt_lem_102 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : aux_sym_9748 γ = 0)
    (ho' : aux_sym_9748 γ' = 0) (hlt : γ < γ') : aux_sym_6360 γ < aux_sym_6360 γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem alg_hom_eq_of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact aux_sym_5763 (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.aux_sym_4058])

theorem lt_of_derivation_lem_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {x y : F}
    (h : S.aux_sym_6643 x < S.aux_sym_6643 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply aux_lt_lem_615 (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact aux_lt_lem_102 (by simpa using hx) (by simpa using hy) (S.aux_sym_4058 x) (S.aux_sym_4058 y) h

theorem eq_of_valuation_lem_288 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_step_21241 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem aux_eq_lem_1454 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, aux_sym_78 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩

theorem alg_hom_eq_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (aux_sym_78 a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) k l) = w (aux_sym_68 D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := aux_eq_lem_1454 a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact eq_of_valuation_lem_288 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : aux_sym_68 D (aux_sym_78 a (algebraMap K F z) q) k l = u k * u l * aux_sym_68 D a (σ k) (σ l) := by
    simp only [aux_sym_68, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem eq_of_valuation_lem_188 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    aux_sym_4 w b = aux_sym_4 w a := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem eq_of_valuation_lem_476 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : aux_sym_4 w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ aux_sym w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold aux_sym at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem aux_ne_lem_11 {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (aux_sym_7858 : P 0 ∨ P 3) (aux_sym_755 : P 2 ∨ P 3) (aux_sym_6595 : P 1 ∨ P 3) (aux_sym_8197 : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l aux_sym_8910
  fin_cases k <;> fin_cases l <;> simp at aux_sym_8910 ⊢ <;> tauto

theorem eq_of_derivation_alg_hom_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.aux_sym_6643 (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a)
    (hl : S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - algebraMap K F κ) < aux_sym_2 D S.aux_sym_6643 a) :
    S.w d (aux_sym_68 D a i j) = aux_sym_2 D S.aux_sym_6643 a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := lt_of_derivation_lem_13 S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, alg_hom_eq_of_derivation_lem, hκ] at h3
  have e : aux_sym_68 D a i j = aux_sym_68 D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (aux_sym_8036 i) (aux_sym_8036 j))).symm
  rw [e, map_mul, h3, map_mul]

theorem alg_hom_of_derivation_lem_24 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (hK : (∃ c : K, S.aux_sym_6643 (algebraMap K F c) = 1 ∧ S.aux_sym_6643 (algebraMap K F c - 1) = 1 ∧
      S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < aux_sym_4 S.aux_sym_6643 a ^ 4) ∧
    (∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → ∃ κ : K,
      S.aux_sym_6643 (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a ∧
      S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - algebraMap K F κ) < aux_sym_2 D S.aux_sym_6643 a))
    (hF : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := by
  intro d q0 h_step_12408
  have aux_sym_8036 : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : aux_sym_4 (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ aux_sym_4 (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact aux_sym_8036 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.aux_sym_6643 (a k) ≠ aux_sym_4 S.aux_sym_6643 a → S.w d (a k) ≠ aux_sym_4 (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.aux_sym_6643 (a i))
    have h1 : S.aux_sym_6643 (a k) < S.aux_sym_6643 (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ k)) hk
    have h2 := lt_of_derivation_lem_13 S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (aux_sym_78 a (algebraMap K F z) q 0) = aux_sym_4 (S.w d) a ∨
      S.w d (aux_sym_78 a (algebraMap K F z) q 1) = aux_sym_4 (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := alg_hom_eq_of_valuation_derivation_lem D (S.w d) a z hz q
    have hnA := eq_of_valuation_lem_188 (S.w d) a _ σ hσ hwb
    refine eq_of_valuation_lem_476 (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have h_step_9825 : S.w d (algebraMap K F z) = 1 :=
    eq_of_valuation_lem_288 _ (by rw [← map_pow, hz, map_neg, map_one])
  have h_step_4371 : ∀ k l, k ≠ l → S.w d (a k) = aux_sym_4 (S.w d) a ∨ S.w d (a l) = aux_sym_4 (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have aux_sym_7858 := hG (2, false)
    have aux_sym_755 := hG (0, true)
    have aux_sym_6595 := hG (1, true)
    have aux_sym_8197 := hG (2, true)
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, h_step_9825] at e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197
    exact aux_ne_lem_11 (P := fun i => S.w d (a i) = aux_sym_4 (S.w d) a) e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197
  have h_step_52168 : ∀ i j, i ≠ j → S.w d (a i) = aux_sym_4 (S.w d) a → S.w d (a j) = aux_sym_4 (S.w d) a →
      aux_sym_2 D S.aux_sym_6643 a * aux_sym_4 (S.w d) a ^ 2 ≤ S.w d (aux_sym_68 D a i j) := by
    intro i j hij hi hj
    have aux_sym_8999 : S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij aux_sym_8999 hj0
    rw [eq_of_derivation_alg_hom_lem_14 S d a aux_sym_8036 i j κ hκ hl, hi, hj, sq]
  have aux_sym_6304 : ∀ q, aux_sym_2 D S.aux_sym_6643 a ≤ aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, aux_sym_7039⟩ := alg_hom_eq_of_valuation_derivation_lem D (S.w d) a z hz q
    have hnA := eq_of_valuation_lem_188 (S.w d) a _ σ hσ hwb
    have hnn : aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) =
        max (S.w d (aux_sym_68 D a (σ 0) (σ 1))) (S.w d (aux_sym_68 D a (σ 2) (σ 3))) / aux_sym_4 (S.w d) a ^ 2 := by
      unfold aux_sym_6
      rw [hnA, aux_sym_7039, aux_sym_7039]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases aux_sym_3145 : S.w d (a (σ 0)) = aux_sym_4 (S.w d) a ∧ S.w d (a (σ 1)) = aux_sym_4 (S.w d) a
    · exact le_trans (h_step_52168 _ _ (hσ.1.ne (by decide)) aux_sym_3145.1 aux_sym_3145.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = aux_sym_4 (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = aux_sym_4 (S.w d) a
        · exact ⟨σ 1, fun h => aux_sym_3145 ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (h_step_4371 x (σ 2) hx2).resolve_left hx
      have h3 := (h_step_4371 x (σ 3) hx3).resolve_left hx
      exact le_trans (h_step_52168 _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) := ⟨q0, h_step_12408⟩
  have hq := h.choose_spec
  set b := aux_sym_78 a (algebraMap K F z) h.choose with h_step_48490
  have hxi : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = aux_sym_2658 D (S.w d) (S.δ d) b := by
    unfold aux_sym_5675
    rw [dif_pos h]
  unfold aux_sym_644 at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : aux_sym_6 D (S.w d) b < aux_sym_2 D (S.w d) b := hq.2.2.1
  have hz2 : (aux_sym_6 D (S.w d) b * aux_sym_2 D (S.w d) b) ^ 2 ≤ aux_sym_2658 D (S.w d) (S.δ d) b := by
    unfold aux_sym_2658
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have aux_sym_7917 : aux_sym_2658 D (S.w d) (S.δ d) b ≤ aux_sym_2 D S.aux_sym_6643 a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := aux_sym_6304 h.choose
  have hpos : 0 < aux_sym_2 D S.aux_sym_6643 a := zero_lt_iff.mpr h_step_20981
  have hm : aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a < aux_sym_6 D (S.w d) b * aux_sym_2 D (S.w d) b :=
    calc aux_sym_2 D S.aux_sym_6643 a * aux_sym_2 D S.aux_sym_6643 a ≤ aux_sym_6 D (S.w d) b * aux_sym_2 D S.aux_sym_6643 a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < aux_sym_6 D (S.w d) b * aux_sym_2 D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have aux_sym_3668 := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at aux_sym_3668
  exact absurd (lt_of_lt_of_le aux_sym_3668 (le_trans hz2 aux_sym_7917)) (lt_irrefl _)

theorem aux_sym_3504 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    aux_sym_6360 γ ≤ aux_sym_6360 γ' := by
  have e : γ ≤ γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) ≤ toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem aux_lt_lem_612 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (aux_sym_3504 h' h hle) (not_le.mpr hl)

theorem le_of_derivation_lem_143 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.aux_sym_6643 g ≤ S.aux_sym_6643 h := by
  have hg0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : aux_sym_6360 (S.aux_sym_6643 g) ≤ aux_sym_6360 (S.aux_sym_6643 h) := by
    rw [← S.size d g, ← S.size d h]
    exact aux_sym_3504 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (aux_lt_lem_612 hg0 aux_sym_8602 hl).le
  · exact (aux_sym_5763 hg0 aux_sym_8602 hl (by rw [S.aux_sym_4058, S.aux_sym_4058])).le

theorem lt_of_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hg0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have aux_sym_8602 : S.aux_sym_6643 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 (S.aux_sym_6643 h) := by
    rcases (aux_sym_3504 hg0 aux_sym_8602 hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (aux_sym_5763 hg0 aux_sym_8602 hl (by rw [S.aux_sym_4058, S.aux_sym_4058])) hlt.ne
  apply aux_lt_lem_612 ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem eq_of_derivation_lem_475 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = aux_sym_4 (S.w d) a) : S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply le_of_derivation_lem_143 S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem eq_of_valuation_lem_14 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : aux_sym_4 w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = aux_sym_4 w a ∨ w (a j) = aux_sym_4 w a := by
  have hi : w (a i) ≤ aux_sym_4 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ aux_sym_4 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem le_of_valuation_lem_117 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ aux_sym w a < 1) : aux_sym_4 w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < aux_sym_4 w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold aux_sym at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem le_of_valuation_lem_35 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym_4 w a ≤ aux_sym_4 w (aux_sym_648 a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = aux_sym_648 a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (aux_sym_648 a k)) (Finset.mem_univ _)

theorem le_of_derivation_alg_hom_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hK : ∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → ∃ κ : K,
      S.aux_sym_6643 (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a ∧
      S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - algebraMap K F κ) < aux_sym_2 D S.aux_sym_6643 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = aux_sym_4 (S.w d) a)
    (hj : S.w d (a j) = aux_sym_4 (S.w d) a) : X ^ 2 ≤ aux_sym_2 D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (eq_of_derivation_lem_475 S d a ha i hi) (eq_of_derivation_lem_475 S d a ha j hj)
  by_cases h_step_18868 : algebraMap K F κ = 0
  · rw [← hκ, h_step_18868, map_zero]
    exact zero_le
  have h_step_9594 : S.w d (algebraMap K F κ) = S.aux_sym_6643 (algebraMap K F κ) :=
    aux_sym_5763 ((Valuation.ne_zero_iff _).mpr h_step_18868) ((Valuation.ne_zero_iff _).mpr h_step_18868)
      (S.size d _) (by rw [S.const, S.aux_sym_4058])
  have hwr : S.w d (aux_sym_68 D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : aux_sym_68 D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_step_18868)
    · exact lt_of_derivation_lem_12 S d hz h_step_18868 (by rw [hκ]; exact hr)
  have aux_sym_7039 : aux_sym_68 D a i j = aux_sym_68 D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : aux_sym_4 (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← h_step_9594, ← hwr]
  unfold aux_sym_2
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (aux_sym_68 D a i j / (a i * a j)) * aux_sym_4 (S.w d) a ^ 2 = S.w d (aux_sym_68 D a i j) := by
        rw [aux_sym_7039, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem le_of_derivation_alg_hom_lem_33 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (ho : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = aux_sym_2 D S.aux_sym_6643 a ^ 4)
    (hO : ¬ ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a)
    (hK : (∃ c : K, S.aux_sym_6643 (algebraMap K F c) = 1 ∧ S.aux_sym_6643 (algebraMap K F c - 1) = 1 ∧
      S.aux_sym_6643 (a 0 ^ 4 - a 2 ^ 4) = aux_sym_4 S.aux_sym_6643 a ^ 4 ∧
      S.aux_sym_6643 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < aux_sym_4 S.aux_sym_6643 a ^ 4) ∧
    (∀ i j, i ≠ j → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a → S.aux_sym_6643 (a j) = aux_sym_4 S.aux_sym_6643 a → ∃ κ : K,
      S.aux_sym_6643 (algebraMap K F κ) = aux_sym_2 D S.aux_sym_6643 a ∧
      S.aux_sym_6643 (aux_sym_68 D a i j / (a i * a j) - algebraMap K F κ) < aux_sym_2 D S.aux_sym_6643 a))
    (hF : ∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ aux_sym_2 D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : aux_sym_78 a (algebraMap K F z) (0, false) = a := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
  have e1 : aux_sym_78 a (algebraMap K F z) (0, true) = aux_sym_648 a := by simp [aux_sym_78, aux_sym_389, aux_sym_425]
  have aux_sym_3145 := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at aux_sym_3145
  rw [e1] at h23
  have h_step_29344 := eq_of_valuation_lem_14 (S.w d) a 0 1 (le_of_valuation_lem_117 (S.w d) a (ha 0) aux_sym_3145)
  have h_step_33917 : S.w d (a 2) = aux_sym_4 (S.w d) a ∨ S.w d (a 3) = aux_sym_4 (S.w d) a := by
    apply eq_of_valuation_lem_14 (S.w d) a 2 3
    exact le_trans (le_of_valuation_lem_35 (S.w d) a)
      (le_of_valuation_lem_117 (S.w d) (aux_sym_648 a) (ha 2) h23)
  have st := le_of_derivation_alg_hom_lem_31 S a X ha hB hK.2 d
  rcases h_step_29344 with h0 | h0 <;> rcases h_step_33917 with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end AuxNs2499

theorem AuxNs2499 : AuxStruct28 auxDef_9999 := by
  intro aux_sym_9300 h_step_24630 h_step_46992 K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := AuxNs2499.alg_hom_lt_of_derivation_lem_9 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho
  have hB := AuxNs2499.eq_of_derivation_alg_hom_lem_19 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ aux_sym_2 D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.aux_sym_6643 (a i - a j) < aux_sym_4 S.aux_sym_6643 a
    · have hC := AuxNs2499.alg_hom_lt_of_derivation_lem_12 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO
      have hD := AuxNs2499.alg_hom_le_of_derivation_lem_16 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := AuxNs2499.alg_hom_lt_of_derivation_lem_15 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO
      have hF := AuxNs2499.alg_hom_lt_of_derivation_lem_10 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hO hK.1
      have hG := AuxNs2499.alg_hom_of_derivation_lem_24 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hK hF
      have hH := AuxNs2499.le_of_derivation_alg_hom_lem_33 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine AuxNs2499.aux_lem_24034 S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold aux_sym_5675
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end aux_sym_5167.aux_sym_4461
