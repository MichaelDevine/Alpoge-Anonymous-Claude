import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart4

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem core_arithmetic_eq_lem_7106 {t : F} {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) : w t = 1 := by
  have h := hw.2 Polynomial.X
  simpa using h

theorem norm_prop_lem_6 {V : Type} (S : V → CoreArithmeticNs212 2 K F D) {t g : F} {c : K}
    (hN : ∀ x, FinPlaceDetStruct K (S x).polynomial_rings_lt_lem_158) (hcov : ∀ w ∈ PolynomialRingsNs106 K t, ∃ x, (S x).polynomial_rings_lt_lem_158.IsEquiv w)
    (h : ∀ x, (∃ w ∈ PolynomialRingsNs106 K t, (S x).polynomial_rings_lt_lem_158.IsEquiv w) → (S x).polynomial_rings_lt_lem_158 g ≤ (S x).polynomial_rings_lt_lem_158 (ι c)) :
    Le K t g ‖c‖ := by
  intro w hw c' hc'
  obtain ⟨x, hx⟩ := hcov w hw
  have h1 := h x ⟨w, hw, hx⟩
  have h2 : (S x).polynomial_rings_lt_lem_158 (ι c) ≤ (S x).polynomial_rings_lt_lem_158 (ι c') := ((hN x) c c').2 hc'
  exact (hx g (ι c')).1 (h1.trans h2)

theorem core_arithmetic_prop_lem_1254 {V : Type} [Finite V] (S : V → CoreArithmeticNs212 2 K F D) {t g : F}
    (hN : ∀ x, FinPlaceDetStruct K (S x).polynomial_rings_lt_lem_158) (hcov : ∀ w ∈ PolynomialRingsNs106 K t, ∃ x, (S x).polynomial_rings_lt_lem_158.IsEquiv w)
    (h : ∀ x, (∃ w ∈ PolynomialRingsNs106 K t, (S x).polynomial_rings_lt_lem_158.IsEquiv w) → (S x).polynomial_rings_lt_lem_158 g < 1) :
    ArtinGaloisFramesNs K t g 1 := by
  choose c hc using fun x => (S x).scale g
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, zero_lt_one, fun w hw => ?_⟩
    obtain ⟨x, _⟩ := hcov w hw
    exact (IsEmpty.false x).elim
  · let f : V → ℝ := fun x => if (∃ w ∈ PolynomialRingsNs106 K t, (S x).polynomial_rings_lt_lem_158.IsEquiv w) then ‖c x‖ else 0
    obtain ⟨x0, hx0⟩ := Finite.exists_max f
    refine ⟨f x0, ?_, fun w hw c' hc' => ?_⟩
    · simp only [f]
      split_ifs with hG
      · have h1 := h x0 hG
        rw [hc x0] at h1
        have h5 : ¬ ‖(1:K)‖ ≤ ‖c x0‖ := fun h2 => by
          have core_arithmetic_eq_lem_23628 := ((hN x0) 1 (c x0)).2 h2
          rw [map_one, map_one] at core_arithmetic_eq_lem_23628
          exact absurd h1 (not_lt.2 core_arithmetic_eq_lem_23628)
        simpa using not_le.1 h5
      · exact zero_lt_one
    · obtain ⟨x, hx⟩ := hcov w hw
      have hG : ∃ w ∈ PolynomialRingsNs106 K t, (S x).polynomial_rings_lt_lem_158.IsEquiv w := ⟨w, hw, hx⟩
      have h3 : ‖c x‖ ≤ ‖c'‖ := by
        have h7 := hx0 x
        simp only [f, if_pos hG] at h7
        exact h7.trans hc'
      have h4 : (S x).polynomial_rings_lt_lem_158 g ≤ (S x).polynomial_rings_lt_lem_158 (ι c') := by rw [hc x]; exact ((hN x) _ _).2 h3
      exact (hx g (ι c')).1 h4

end

section
variable {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)

theorem core_arithmetic_le_lem_2832 (i : Fin 4) : v (a i) ≤ norm_le_lem v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)

theorem core_arithmetic_exists_lem_402 : ∃ i, v (a i) = norm_le_lem v a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  exact ⟨i, hi.symm⟩

theorem core_arithmetic_eq_lem_22292 : norm_le_lem v (core_arithmetic_prop_lem_170 a) = norm_le_lem v a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_402 v (core_arithmetic_prop_lem_170 a)
    rw [← hi]
    fin_cases i <;> simp [core_arithmetic_prop_lem_170] <;> exact core_arithmetic_le_lem_2832 v a _
  · obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_402 v a
    rw [← hi]
    have e : ∀ j : Fin 4, ∃ k : Fin 4, core_arithmetic_prop_lem_170 a k = a j := fun j => by
      fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := e i
    rw [← hk]
    exact core_arithmetic_le_lem_2832 v _ k

end

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem core_arithmetic_eq_lem_1498 {x y : F} {M : Γ} (hM : M ≠ 0) (hmax : max (v x) (v y) = M)
    (hs : v (x ^ 8 - y ^ 8) < M ^ 8) : v x = M ∧ v y = M := by
  have hx : v x ≤ M := hmax ▸ le_max_left _ _
  have hy : v y ≤ M := hmax ▸ le_max_right _ _
  by_contra hc
  rcases max_choice (v x) (v y) with h | h
  · have h_step_hyp_48178 : v x = M := h.symm.trans hmax
    have h_step_hyp_10622 : v y < M := lt_of_le_of_ne hy (fun e => hc ⟨h_step_hyp_48178, e⟩)
    have h_dvd_hyp_98 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow, h_step_hyp_48178]; exact pow_lt_pow_left₀ h_step_hyp_10622 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h_dvd_hyp_98, map_pow, h_step_hyp_48178] at hs
    exact lt_irrefl _ hs
  · have h_step_hyp_10622 : v y = M := h.symm.trans hmax
    have h_step_hyp_48178 : v x < M := lt_of_le_of_ne hx (fun e => hc ⟨e, h_step_hyp_10622⟩)
    have h_dvd_hyp_98 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, h_step_hyp_10622]; exact pow_lt_pow_left₀ h_step_hyp_48178 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_dvd_hyp_98, map_pow, h_step_hyp_10622] at hs
    exact lt_irrefl _ hs

theorem core_arithmetic_lt_lem_572 {x y z : F} {M : Γ} (hx : v x < M) (hy : v y < M) (hz : v z < M) :
    v (x ^ 8 + y ^ 8 - z ^ 8) < M ^ 8 := by
  have p : ∀ {g : F}, v g < M → v (g ^ 8) < M ^ 8 := fun hg => by
    rw [map_pow]; exact pow_lt_pow_left₀ hg zero_le' (by norm_num)
  exact lt_of_le_of_lt ((v.map_sub _ _).trans (max_le_max (v.map_add _ _) le_rfl))
    (max_lt (max_lt (p hx) (p hy)) (p hz))

theorem core_arithmetic_le_lem_1422 {x : F} {M : Γ} (h : v (x ^ 8) < M ^ 8) : v x < M := by
  by_contra hc
  have : M ^ 8 ≤ v x ^ 8 := pow_le_pow_left₀ zero_le' (not_lt.1 hc) 8
  rw [map_pow] at h
  exact absurd h (not_lt.2 this)

theorem core_arithmetic_lt_lem_114 {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F}
    (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h13 : v (a 1) = v (a 3)) (s : Bool)
    (hR : ArtinGaloisNs1284.CombinatoricsGraphNs72 D v δ (ArtinGaloisNs1284.fourCycleEndpoints s a)) :
    (∀ i, v (a i) = norm_le_lem v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < norm_le_lem v a ^ 8 := by
  have hle := core_arithmetic_le_lem_2832 v a
  have hM : norm_le_lem v a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (coeff_ne_zero_of_val_lem 0))) (hle 0))
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := core_arithmetic_exists_lem_402 v a
  have h_not_hyp_10 : ¬ max (v (a 0)) (v (a 1)) < norm_le_lem v a := by
    intro h
    have h0 : v (a 0) < norm_le_lem v a := lt_of_le_of_lt (le_max_left _ _) h
    have h1 : v (a 1) < norm_le_lem v a := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : v (a 3) < norm_le_lem v a := h13 ▸ h1
    have h2 : v (a 2) < norm_le_lem v a := core_arithmetic_le_lem_1422 v (by
      have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]; exact core_arithmetic_lt_lem_572 v h0 h3 h1)
    fin_cases i0 <;> simp at matrix_linear_eq_zero_lem_1390 <;> simp_all
  have h_not_hyp_174 : ¬ max (v (a 2)) (v (a 3)) < norm_le_lem v a := by
    intro h
    have h2 : v (a 2) < norm_le_lem v a := lt_of_le_of_lt (le_max_left _ _) h
    have h3 : v (a 3) < norm_le_lem v a := lt_of_le_of_lt (le_max_right _ _) h
    have h1 : v (a 1) < norm_le_lem v a := h13 ▸ h3
    have h0 : v (a 0) < norm_le_lem v a := core_arithmetic_le_lem_1422 v (by
      have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]; exact core_arithmetic_lt_lem_572 v h1 h2 h3)
    fin_cases i0 <;> simp at matrix_linear_eq_zero_lem_1390 <;> simp_all
  have h_step_hyp_40066 : max (v (a 0)) (v (a 1)) = norm_le_lem v a := le_antisymm (max_le (hle 0) (hle 1)) (not_lt.1 h_not_hyp_10)
  have h_step_hyp_3360 : max (v (a 2)) (v (a 3)) = norm_le_lem v a := le_antisymm (max_le (hle 2) (hle 3)) (not_lt.1 h_not_hyp_174)
  have fin : v (a 0 ^ 8 - a 1 ^ 8) < norm_le_lem v a ^ 8 → (∀ i, v (a i) = norm_le_lem v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < norm_le_lem v a ^ 8 := by
    intro h3
    obtain ⟨p0, p1⟩ := core_arithmetic_eq_lem_1498 v hM h_step_hyp_40066 h3
    obtain ⟨p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_eq_lem_1498 v hM h_step_hyp_3360 (by rw [e2]; exact h3)
    exact ⟨fun i => by fin_cases i <;> assumption, h3⟩
  have hpos : 0 < norm_le_lem v a := zero_lt_iff.2 hM
  have h_lt_hyp_1500 : 0 < norm_le_lem v a ^ 8 := pow_pos hpos 8
  cases s
  · have hs : ArtinGaloisNs1284.fourCycleEndpoints false a = a := by simp [ArtinGaloisNs1284.fourCycleEndpoints]
    rw [hs] at hR
    unfold ArtinGaloisNs1284.CombinatoricsGraphNs72 at hR
    split_ifs at hR with hem
    · exact absurd ((div_lt_one₀ hpos).1 (by     simpa [ArtinGaloisNs1284.IsCoreArithmeticEqPred] using hem)) h_not_hyp_10
    · apply fin
      have := hR.2.1
      simp only [ArtinGaloisNs1284.absDef, ArtinGaloisNs1284.artinGaloisDef_44] at this
      exact (div_lt_one₀ h_lt_hyp_1500).1 this
  · have hs : ArtinGaloisNs1284.fourCycleEndpoints true a = core_arithmetic_prop_lem_170 a := by simp [ArtinGaloisNs1284.fourCycleEndpoints]
    rw [hs] at hR
    unfold ArtinGaloisNs1284.CombinatoricsGraphNs72 at hR
    have hA := core_arithmetic_eq_lem_22292 v a
    split_ifs at hR with hem
    · simp only [ArtinGaloisNs1284.IsCoreArithmeticEqPred, hA] at hem
      exact absurd ((div_lt_one₀ hpos).1 (by simpa      [core_arithmetic_prop_lem_170] using hem)) h_not_hyp_174
    · apply fin
      have := hR.2.1
      simp only [ArtinGaloisNs1284.absDef, ArtinGaloisNs1284.artinGaloisDef_44, hA] at this
      rw [← e2]
      exact (div_lt_one₀ h_lt_hyp_1500).1 (by simpa [core_arithmetic_prop_lem_170] using this)

end
end Arithmetic2.ArtinGaloisNs780
