import Proofs.Derivation.DerivationEq4

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem eq_of_valuation_lem_109 {t : F} {w : Valuation F Γ} (hw : w ∈ AuxNs417 K t) : w t = 1 := by
  have h := hw.2 Polynomial.X
  simpa using h

theorem norm_lem_5 {V : Type} (S : V → aux_sym_348 2 K F D) {t g : F} {c : K}
    (hN : ∀ x, norm_aux K (S x).aux_sym_6643) (hcov : ∀ w ∈ AuxNs417 K t, ∃ x, (S x).aux_sym_6643.IsEquiv w)
    (h : ∀ x, (∃ w ∈ AuxNs417 K t, (S x).aux_sym_6643.IsEquiv w) → (S x).aux_sym_6643 g ≤ (S x).aux_sym_6643 (ι c)) :
    Le K t g ‖c‖ := by
  intro w hw c' hc'
  obtain ⟨x, hx⟩ := hcov w hw
  have h1 := h x ⟨w, hw, hx⟩
  have h2 : (S x).aux_sym_6643 (ι c) ≤ (S x).aux_sym_6643 (ι c') := ((hN x) c c').2 hc'
  exact (hx g (ι c')).1 (h1.trans h2)

theorem aux_lem_10626 {V : Type} [Finite V] (S : V → aux_sym_348 2 K F D) {t g : F}
    (hN : ∀ x, norm_aux K (S x).aux_sym_6643) (hcov : ∀ w ∈ AuxNs417 K t, ∃ x, (S x).aux_sym_6643.IsEquiv w)
    (h : ∀ x, (∃ w ∈ AuxNs417 K t, (S x).aux_sym_6643.IsEquiv w) → (S x).aux_sym_6643 g < 1) :
    AuxStruct24 K t g 1 := by
  choose c hc using fun x => (S x).scale g
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, zero_lt_one, fun w hw => ?_⟩
    obtain ⟨x, _⟩ := hcov w hw
    exact (IsEmpty.false x).elim
  · let f : V → ℝ := fun x => if (∃ w ∈ AuxNs417 K t, (S x).aux_sym_6643.IsEquiv w) then ‖c x‖ else 0
    obtain ⟨x0, hx0⟩ := Finite.exists_max f
    refine ⟨f x0, ?_, fun w hw c' hc' => ?_⟩
    · simp only [f]
      split_ifs with hG
      · have h1 := h x0 hG
        rw [hc x0] at h1
        have h5 : ¬ ‖(1:K)‖ ≤ ‖c x0‖ := fun h2 => by
          have aux_sym_10106 := ((hN x0) 1 (c x0)).2 h2
          rw [map_one, map_one] at aux_sym_10106
          exact absurd h1 (not_lt.2 aux_sym_10106)
        simpa using not_le.1 h5
      · exact zero_lt_one
    · obtain ⟨x, hx⟩ := hcov w hw
      have hG : ∃ w ∈ AuxNs417 K t, (S x).aux_sym_6643.IsEquiv w := ⟨w, hw, hx⟩
      have h3 : ‖c x‖ ≤ ‖c'‖ := by
        have h7 := hx0 x
        simp only [f, if_pos hG] at h7
        exact h7.trans hc'
      have h4 : (S x).aux_sym_6643 g ≤ (S x).aux_sym_6643 (ι c') := by rw [hc x]; exact ((hN x) _ _).2 h3
      exact (hx g (ι c')).1 h4

end

section
variable {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)

theorem aux_sym_4695 (i : Fin 4) : v (a i) ≤ aux_sym_4 v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)

theorem aux_eq_lem_4931 : ∃ i, v (a i) = aux_sym_4 v a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  exact ⟨i, hi.symm⟩

theorem aux_eq_lem_14347 : aux_sym_4 v (aux_sym_648 a) = aux_sym_4 v a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := aux_eq_lem_4931 v (aux_sym_648 a)
    rw [← hi]
    fin_cases i <;> simp [aux_sym_648] <;> exact aux_sym_4695 v a _
  · obtain ⟨i, hi⟩ := aux_eq_lem_4931 v a
    rw [← hi]
    have e : ∀ j : Fin 4, ∃ k : Fin 4, aux_sym_648 a k = a j := fun j => by
      fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := e i
    rw [← hk]
    exact aux_sym_4695 v _ k

end

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem aux_eq_lem_1076 {x y : F} {M : Γ} (hM : M ≠ 0) (hmax : max (v x) (v y) = M)
    (hs : v (x ^ 8 - y ^ 8) < M ^ 8) : v x = M ∧ v y = M := by
  have hx : v x ≤ M := hmax ▸ le_max_left _ _
  have hy : v y ≤ M := hmax ▸ le_max_right _ _
  by_contra hc
  rcases max_choice (v x) (v y) with h | h
  · have h_step_42628 : v x = M := h.symm.trans hmax
    have h_step_9341 : v y < M := lt_of_le_of_ne hy (fun e => hc ⟨h_step_42628, e⟩)
    have h_step_21241 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow, h_step_42628]; exact pow_lt_pow_left₀ h_step_9341 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h_step_21241, map_pow, h_step_42628] at hs
    exact lt_irrefl _ hs
  · have h_step_9341 : v y = M := h.symm.trans hmax
    have h_step_42628 : v x < M := lt_of_le_of_ne hx (fun e => hc ⟨e, h_step_9341⟩)
    have h_step_21241 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, h_step_9341]; exact pow_lt_pow_left₀ h_step_42628 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_step_21241, map_pow, h_step_9341] at hs
    exact lt_irrefl _ hs

theorem aux_lt_lem_845 {x y z : F} {M : Γ} (hx : v x < M) (hy : v y < M) (hz : v z < M) :
    v (x ^ 8 + y ^ 8 - z ^ 8) < M ^ 8 := by
  have p : ∀ {g : F}, v g < M → v (g ^ 8) < M ^ 8 := fun hg => by
    rw [map_pow]; exact pow_lt_pow_left₀ hg zero_le' (by norm_num)
  exact lt_of_le_of_lt ((v.map_sub _ _).trans (max_le_max (v.map_add _ _) le_rfl))
    (max_lt (max_lt (p hx) (p hy)) (p hz))

theorem aux_lt_lem_271 {x : F} {M : Γ} (h : v (x ^ 8) < M ^ 8) : v x < M := by
  by_contra hc
  have : M ^ 8 ≤ v x ^ 8 := pow_le_pow_left₀ zero_le' (not_lt.1 hc) 8
  rw [map_pow] at h
  exact absurd h (not_lt.2 this)

theorem lt_of_derivation_lem_25 {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F}
    (aux_sym_8036 : ∀ i, a i ≠ 0) (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h13 : v (a 1) = v (a 3)) (s : Bool)
    (hR : aux_sym_4461.aux_sym_644 D v δ (aux_sym_4461.aux_sym_389 s a)) :
    (∀ i, v (a i) = aux_sym_4 v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < aux_sym_4 v a ^ 8 := by
  have hle := aux_sym_4695 v a
  have hM : aux_sym_4 v a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (aux_sym_8036 0))) (hle 0))
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  obtain ⟨i0, aux_sym_8999⟩ := aux_eq_lem_4931 v a
  have h_step_1190 : ¬ max (v (a 0)) (v (a 1)) < aux_sym_4 v a := by
    intro h
    have h0 : v (a 0) < aux_sym_4 v a := lt_of_le_of_lt (le_max_left _ _) h
    have h1 : v (a 1) < aux_sym_4 v a := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : v (a 3) < aux_sym_4 v a := h13 ▸ h1
    have h2 : v (a 2) < aux_sym_4 v a := aux_lt_lem_271 v (by
      have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]; exact aux_lt_lem_845 v h0 h3 h1)
    fin_cases i0 <;> simp at aux_sym_8999 <;> simp_all
  have h_step_45690 : ¬ max (v (a 2)) (v (a 3)) < aux_sym_4 v a := by
    intro h
    have h2 : v (a 2) < aux_sym_4 v a := lt_of_le_of_lt (le_max_left _ _) h
    have h3 : v (a 3) < aux_sym_4 v a := lt_of_le_of_lt (le_max_right _ _) h
    have h1 : v (a 1) < aux_sym_4 v a := h13 ▸ h3
    have h0 : v (a 0) < aux_sym_4 v a := aux_lt_lem_271 v (by
      have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]; exact aux_lt_lem_845 v h1 h2 h3)
    fin_cases i0 <;> simp at aux_sym_8999 <;> simp_all
  have h_step_35356 : max (v (a 0)) (v (a 1)) = aux_sym_4 v a := le_antisymm (max_le (hle 0) (hle 1)) (not_lt.1 h_step_1190)
  have h_step_2920 : max (v (a 2)) (v (a 3)) = aux_sym_4 v a := le_antisymm (max_le (hle 2) (hle 3)) (not_lt.1 h_step_45690)
  have fin : v (a 0 ^ 8 - a 1 ^ 8) < aux_sym_4 v a ^ 8 → (∀ i, v (a i) = aux_sym_4 v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < aux_sym_4 v a ^ 8 := by
    intro h3
    obtain ⟨p0, p1⟩ := aux_eq_lem_1076 v hM h_step_35356 h3
    obtain ⟨p2, aux_sym_838⟩ := aux_eq_lem_1076 v hM h_step_2920 (by rw [e2]; exact h3)
    exact ⟨fun i => by fin_cases i <;> assumption, h3⟩
  have hpos : 0 < aux_sym_4 v a := zero_lt_iff.2 hM
  have h_step_36130 : 0 < aux_sym_4 v a ^ 8 := pow_pos hpos 8
  cases s
  · have hs : aux_sym_4461.aux_sym_389 false a = a := by simp [aux_sym_4461.aux_sym_389]
    rw [hs] at hR
    unfold aux_sym_4461.aux_sym_644 at hR
    split_ifs at hR with hem
    · exact absurd ((div_lt_one₀ hpos).1 (by     simpa [aux_sym_4461.aux_sym] using hem)) h_step_1190
    · apply fin
      have := hR.2.1
      simp only [aux_sym_4461.aux_sym_5, aux_sym_4461.aux_sym_246] at this
      exact (div_lt_one₀ h_step_36130).1 this
  · have hs : aux_sym_4461.aux_sym_389 true a = aux_sym_648 a := by simp [aux_sym_4461.aux_sym_389]
    rw [hs] at hR
    unfold aux_sym_4461.aux_sym_644 at hR
    have hA := aux_eq_lem_14347 v a
    split_ifs at hR with hem
    · simp only [aux_sym_4461.aux_sym, hA] at hem
      exact absurd ((div_lt_one₀ hpos).1 (by simpa      [aux_sym_648] using hem)) h_step_45690
    · apply fin
      have := hR.2.1
      simp only [aux_sym_4461.aux_sym_5, aux_sym_4461.aux_sym_246, hA] at this
      rw [← e2]
      exact (div_lt_one₀ h_step_36130).1 (by simpa [aux_sym_648] using this)

end
end aux_sym_5167.AuxNs1900
