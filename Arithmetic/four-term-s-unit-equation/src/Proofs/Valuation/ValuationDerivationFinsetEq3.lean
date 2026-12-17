import Proofs.Valuation.ValuationDerivationMatrixLt3

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_eq_lem_10788 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le' hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le' hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_eq_lem_14067 (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    aux_sym_68 D (fun k => u k * a (σ k)) i j = u i * u j * aux_sym_68 D a (σ i) (σ j) := by
  simp only [aux_sym_68, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem eq_of_valuation_lem_200 (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    aux_sym_4 w (fun k => u k * a (σ k)) = aux_sym_4 w a ∧ aux_sym_2 D w (fun k => u k * a (σ k)) = aux_sym_2 D w a := by
  have aux_sym_6589 : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : aux_sym_4 w (fun k => u k * a (σ k)) = aux_sym_4 w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [aux_sym_6589]; exact aux_sym_4695 w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := aux_sym_4695 w (fun k => u k * a (σ k)) (τ i)
      simp only [aux_sym_6589] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold aux_sym_2; rw [hn]; congr 1
  have hp : ∀ i j, w (aux_sym_68 D (fun k => u k * a (σ k)) i j) = w (aux_sym_68 D a (σ i) (σ j)) := fun i j => by
    rw [aux_eq_lem_14067 a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (aux_sym_68 D a q.1 q.2) ≤ _
    calc w (aux_sym_68 D a q.1 q.2) = w (aux_sym_68 D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem aux_lem_12776 {a : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D a) : aux_sym_4461.aux_sym_9970 D (aux_sym_648 a) := by
  obtain ⟨e, n, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l aux_sym_8910 => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [aux_sym_648, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact aux_sym_9003 (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => aux_sym_6212 h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact aux_sym_2337 (by linear_combination e + h)
  · have : aux_sym_68 D (aux_sym_648 a) k l = aux_sym_68 D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> first | rfl | simp [pl, aux_sym_648]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem aux_eq_zero_lem_1628 [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [aux_eq_lem_12633 D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have h_step_18726 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have h_step_21241 : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 h_step_18726)
  exact (mul_eq_zero.1 h).resolve_left h_step_21241

theorem eq_of_valuation_lem_92 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact aux_eq_lem_10788 (by norm_num) h

theorem aux_eq_lem_16076 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ aux_sym_4461.aux_sym_78 a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [aux_sym_4461.aux_sym_78, aux_sym_4461.aux_sym_389, aux_sym_4461.aux_sym_425, aux_sym_648]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [aux_sym_4461.aux_sym_78, aux_sym_4461.aux_sym_389, aux_sym_4461.aux_sym_425, aux_sym_648]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [aux_sym_4461.aux_sym_78, aux_sym_4461.aux_sym_389, aux_sym_4461.aux_sym_425, aux_sym_648]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [aux_sym_4461.aux_sym_78, aux_sym_4461.aux_sym_389, aux_sym_4461.aux_sym_425, aux_sym_648]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [aux_sym_4461.aux_sym_78, aux_sym_4461.aux_sym_389, aux_sym_4461.aux_sym_425, aux_sym_648]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [aux_sym_4461.aux_sym_78, aux_sym_4461.aux_sym_389, aux_sym_4461.aux_sym_425, aux_sym_648]⟩

theorem ne_zero_of_valuation_lem_36 (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : aux_sym_4 w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (aux_sym_4695 w c 0))

theorem ne_zero_of_valuation_lem_29 (w : Valuation F Γ) {c : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D c) : aux_sym_2 D w c ≠ 0 := by
  unfold aux_sym_2
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (s.aux_sym_8187 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (ne_zero_of_valuation_lem_36 w s.ne)

theorem ne_zero_of_valuation_lem_19 (w : Valuation F Γ) {c : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D c) : aux_sym_4461.aux_sym_2030 D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.aux_sym_8187 0 1 (by decide))) (pow_ne_zero 2 (ne_zero_of_valuation_lem_36 w s.ne))

theorem le_of_valuation_lem_350 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : aux_sym_4461.aux_sym_9970 D a) (hO : aux_sym_4461.AuxStruct21 D w δ a ζ X) :
    (∀ q, ¬ aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ q) < 1) ∧ aux_sym_2 D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := aux_eq_zero_lem_1628 hz
  have hwz := eq_of_valuation_lem_92 w hz
  have h_step_2799 : ∀ q, aux_sym_4461.aux_sym_9970 D (aux_sym_4461.aux_sym_78 a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact aux_lem_11627 hz hDz s i
    · exact aux_lem_12776 (aux_lem_11627 hz hDz s i)
  have hep : ∀ q, aux_sym_2 D w (aux_sym_4461.aux_sym_78 a ζ q) = aux_sym_2 D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := aux_eq_lem_16076 a ζ q
    rw [e]
    refine (eq_of_valuation_lem_200 w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, aux_sym_9403⟩ := hO
  have h_step_4763 : ¬ ∃ q, aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ q) < 1 := by
    intro hq
    unfold aux_sym_4461.aux_sym_5675 at hxi
    rw [dif_neg hnR, dif_pos hq] at hxi
    unfold aux_sym_4461.aux_sym_261 at aux_sym_9403
    rw [dif_neg hnR, dif_pos hq] at aux_sym_9403
    have hem : aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ hq.choose) < 1 := hq.choose_spec
    have aux_sym_8090 := h_step_2799 hq.choose
    have h_step_7206 := hep hq.choose
    have hmax := aux_eq_lem_10788 two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (ne_zero_of_valuation_lem_19 w aux_sym_8090) (ne_zero_of_valuation_lem_29 w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le')
    have hR : ¬ aux_sym_4461.aux_sym_644 D w δ (aux_sym_4461.aux_sym_78 a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold aux_sym_4461.aux_sym_644 at hR
    rw [if_pos hem, h_step_7206] at hR
    have hsq : (aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ hq.choose) * aux_sym_2 D w a) ^ 2 ≤ X := by
      by_cases hp : aux_sym_4461.aux_sym_2030 D w (aux_sym_4461.aux_sym_78 a ζ hq.choose) < aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ hq.choose) * aux_sym_2 D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le' hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : aux_sym_4461.finsetDef_69 D w δ (aux_sym_4461.aux_sym_78 a ζ hq.choose) < X :=
      lt_of_le_of_lt aux_sym_9403 (by simpa using aux_lt_lem_579 h2 hX)
    obtain ⟨r1, r2⟩ := lt_of_valuation_lem_98 w δ aux_sym_8090 hem (by rw [h_step_7206]; exact hsq)
      (by rw [h_step_7206]; exact hmax ▸ le_max_left _ _) h3
    rw [h_step_7206] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => h_step_4763 ⟨q, h⟩, ?_⟩
  unfold aux_sym_4461.aux_sym_5675 at hxi
  rw [dif_neg hnR, dif_neg h_step_4763] at hxi
  have h4 : (max (aux_sym_2 D w a) (aux_sym_4461.aux_sym_9735 D w δ a) ^ 2) ^ 2 = X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := aux_eq_lem_10788 two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le' (le_max_left _ _) 2

theorem aux_lem_10076 : AuxNs6628.aux_sym_918 := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact le_of_valuation_lem_350 w δ h2 hz s hO

end
end aux_sym_5167.AuxNs1900
