import Proofs.Matrix.MatrixDetSubgroupDefs

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open Matrix Complex aux_sym_9078

variable {g r M : ℕ}

theorem aux_lem_20082 {T T' : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) (h : aux_sym_5591 (co M T) (co M T'))
    (o : aux_sym_6554 r) : aux_sym_5591 (aux_sym_347 M (aux_sym_358 T) (aux_sym_4028 T *ᵥ aux_sym_1403 o)) (aux_sym_347 M (aux_sym_358 T') (aux_sym_4028 T' *ᵥ aux_sym_1403 o)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s * ex (aux_sym_10135 (aux_sym_9323 T) o / 2) / ex (aux_sym_10135 (aux_sym_9323 T') o / 2), div_ne_zero (mul_ne_zero hs (aux_ne_zero_lem_866 _)) (aux_ne_zero_lem_866 _),
    funext fun c => ?_⟩
  have := congrFun e (o, c)
  rw [Pi.smul_apply, aux_eq_lem_12489 hT, aux_eq_lem_12489 hT', smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (aux_ne_zero_lem_866 _), this]
  ring

theorem eq_of_complex_lem_59 {T T' : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r) {s : ℂ}
    (e : co M T' = s • co M T) : aux_sym_9136 M (aux_sym_358 T') = s • aux_sym_9136 M (aux_sym_358 T) := funext fun c => by
  rw [Pi.smul_apply, ← aux_eq_lem_8891 hT.1, ← aux_eq_lem_8891 hT'.1, e]; rfl

theorem aux_lem_32567 {τ τ' : aux_sym_3628 g} (h : aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M τ')) (a : aux_sym_6975 g → ℤ) :
    aux_sym_5591 (aux_sym_347 M τ (aux_sym_3459 a)) (aux_sym_347 M τ' (aux_sym_3459 a)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, funext fun c => ?_⟩
  rw [Pi.smul_apply, ← zero_add (aux_sym_3459 a), complex_lem_3, complex_lem_3, aux_lem_23205, aux_lem_23205, e, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem aux_mem_lem_1325 (g : ℕ) : (I • 1 : aux_sym_3628 g) ∈ aux_sym_5808 g := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have : (I • 1 : aux_sym_3628 g).map im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

theorem eq_of_complex_lem_160 {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

namespace aux_sym_190
variable (X : aux_sym_190) {c₀ : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
include X

theorem aux_sym_6874 (hG : aux_sym_8606 g M c₀ 𝒯) (γ : aux_sym_5458 (g + r)) (hγ : γ ∈ aux_sym_5353 g r M) :
    (AuxNs1940 (2 * M) (aux_sym_8626 γ.1) 1 ∨ r = 0 ∧ AuxNs1940 (2 * M) (aux_sym_8626 γ.1) (-1)) ∧
      ∀ i j, (M : ℤ) ∣ γ.1 (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
  obtain ⟨h, hp⟩ := (X.aux_iff_lem_897 γ).1 hγ
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.aux_sym_1112 g r).2.2.1 γ h
  have hn : ∀ τ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M (aux_sym_47 γ₀.1 τ)) := fun τ hτ => by
    obtain ⟨t1, t2, -⟩ := (X.aux_sym_9946 g r).2.1 τ hτ 0 0 isSymm_zero
    obtain ⟨s, hs, aux_sym_4847⟩ := hp _ t1
    have := eq_of_complex_lem_59 t1 (X.aux_sym_9938 h t1) aux_sym_4847
    rw [(X.aux_eq_lem_12257 h e t1).1, t2] at this
    exact ⟨s, hs, this⟩
  have key : ∀ (j : Fin r) (a : aux_sym_6975 g → ℤ) i, (M : ℤ) ∣ (γ₀.1 *ᵥ a) i + b i j - a i := fun j a i => by
    obtain ⟨t1, t2, aux_sym_9222, -⟩ := (X.aux_sym_9946 g r).2.1 _ (aux_mem_lem_1325 g) (Matrix.of fun i _ => aux_sym_3459 a i) 0 isSymm_zero
    have h1 := aux_lem_20082 t1 (X.aux_sym_9938 h t1) (hp _ t1) (aux_sym_92 j)
    rw [(X.aux_eq_lem_12257 h e t1).1, (X.aux_eq_lem_12257 h e t1).2.1, t2, aux_sym_9222, aux_eq_lem_11963, mulVec_single_one, mulVec_single_one] at h1
    obtain ⟨l, hl⟩ := (X.hf g M hG.aux_sym_5190.1 (dvd_trans ⟨2, rfl⟩ hG.aux_sym_5190.2.1) _ (X.aux_mem_lem_1805 γ₀ (aux_mem_lem_1325 g))).2.1 _ _
      (aux_lem_29024 (aux_lem_7253 (aux_lem_32567 (hn _ (aux_mem_lem_1325 g)) a)) h1)
    have h2 : (toR (aux_sym_345 γ₀.1) *ᵥ aux_sym_3459 a) i + ((b i j : ℚ) : ℝ) = a i + M * l i := congrFun hl i
    rw [show toR (aux_sym_345 γ₀.1) *ᵥ aux_sym_3459 a = _ from (eq_of_matrix_lem_447 γ₀.1 _).symm, aux_sym_3459, Rat.cast_intCast] at h2
    have h3 : (γ₀.1 *ᵥ a) i + b i j = a i + M * l i := by exact_mod_cast h2
    exact ⟨l i, by linarith⟩
  have hb : ∀ i j, (M : ℤ) ∣ b i j := fun i j => by simpa using key j 0 i
  refine ⟨?_, fun i j => ?_⟩
  · rw [← e0]
    rcases hG.base.aux_sym_6874 γ₀ (((X.a2 g M 𝒯 hG.aux_sym_5190).1 γ₀).2 hn) with h1 | h1
    · exact .inl h1
    rcases r.eq_zero_or_pos with h0 | h0
    · exact .inr ⟨h0, h1⟩
    refine .inl fun i _ => False.elim ?_
    have h4 : (4 : ℤ) ∣ M := by exact_mod_cast hG.aux_sym_5190.2.1
    have h5 := h4.trans (key ⟨0, h0⟩ (Pi.single i 1) i)
    have aux_sym_10106 := h4.trans (hb i ⟨0, h0⟩)
    have h7 := (h4.trans (by push_cast; exact dvd_mul_left _ _)).trans (h1 i i)
    simp only [mulVec_single_one, col_apply, Pi.single_eq_same, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq]
      at h5 h7
    omega
  · have h1 : ((γ.1 (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j)) : ℤ) : ℚ) = b i j :=
      (congrFun (congrFun e _) _).trans (aux_eq_lem_14072 _ _ _ i j)
    rw [Int.cast_injective h1]
    exact hb i j

theorem aux_decl_321 (hG : aux_sym_8606 g M c₀ 𝒯) (T : aux_sym_3628 (g + r)) (hT : T ∈ aux_sym_10858 g r) (T' : aux_sym_3628 (g + r)) (hT' : T' ∈ aux_sym_10858 g r)
    (hp : aux_sym_5591 (co M T) (co M T')) : ∃ γ ∈ aux_sym_5353 g r M, T' = aux_sym_47 γ.1 T := by
  have hM := hG.aux_sym_5190.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.aux_sym_5190.2.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨κ, hκ, h_step_54949⟩ := id hp
  have en := eq_of_complex_lem_59 hT hT' h_step_54949
  obtain ⟨γ₀, hc, hn, aux_sym_4369⟩ : ∃ γ₀ : aux_sym_5458 g, AuxNs1940 (2 * M) γ₀.1 1 ∧ (∀ τ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M (aux_sym_47 γ₀.1 τ))) ∧
      aux_sym_358 T' = aux_sym_47 γ₀.1 (aux_sym_358 T) := by
    obtain ⟨γ₀, h0, aux_sym_4369⟩ := hG.base.sep (aux_sym_358 T) hT.2 (aux_sym_358 T') hT'.2 ⟨κ, hκ, en⟩
    have hn := ((X.a2 g M 𝒯 hG.aux_sym_5190).1 γ₀).1 h0
    rcases hG.base.aux_sym_6874 γ₀ h0 with h1 | h1
    · exact ⟨γ₀, h1, hn, aux_sym_4369⟩
    have ha : ∀ τ ∈ aux_sym_5808 g, aux_sym_47 (-γ₀.1) τ = aux_sym_47 γ₀.1 τ := fun τ hτ => by
      have e : aux_sym_345 (-γ₀.1) = -1 * aux_sym_345 γ₀.1 := by ext i j; simp [aux_sym_345]
      rw [(X.aux_sym_1247 g).1, (X.aux_sym_1247 g).1, e, (((X.aux_sym_1247 g).2.2.2 _ ((X.aux_sym_1247 g).2.1 γ₀).1).2 τ hτ).2.2 _
        (SymplecticGroup.neg_mem (one_mem _)), ((X.aux_sym_1247 g).2.2.1 _).2]
    refine ⟨⟨-γ₀.1, SymplecticGroup.neg_mem γ₀.2⟩, fun i j => ?_, fun τ hτ => (ha τ hτ).symm ▸ hn τ hτ,
      aux_sym_4369.trans (ha _ hT.2).symm⟩
    rw [show (-γ₀.1 - 1) i j = -((γ₀.1 - -1) i j) by simp [sub_eq_add_neg, add_comm]]
    exact (h1 i j).neg_right
  have aux_sym_6822 := eq_of_complex_lem_97 X.law X.hf hM hG.aux_sym_5190.2.1 hc (τ := aux_sym_358 T) hT.2 (aux_sym_4369 ▸ en)
  choose l hl using fun j => (X.hf g M hM h2 _ (X.aux_mem_lem_1805 γ₀ (τ := aux_sym_358 T) hT.2)).2.1 _ _
    (aux_lem_29024 (aux_lem_7253 ⟨κ, hκ, aux_sym_6822 _⟩) (aux_sym_4369 ▸ aux_lem_20082 hT hT' hp (aux_sym_92 j)))
  obtain ⟨B, hB⟩ : ∃ B : aux_sym_8656 g r ℤ, aux_sym_4028 T' = toR (aux_sym_345 γ₀.1) * aux_sym_4028 T + aux_sym_4062 (((M : ℤ) • B).map Int.cast) :=
    ⟨Matrix.of fun i j => l j i, Matrix.ext fun i j => by
      have := congrFun (hl j) i
      rw [mulVec_mulVec, aux_eq_lem_11963, mulVec_single_one, mulVec_single_one] at this
      simpa [aux_sym_4062] using this⟩
  obtain ⟨D, hD⟩ : ∃ D, D = aux_sym_9323 T' - aux_sym_9323 T -
    aux_sym_267 ((2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (((M : ℤ) • B).map Int.cast)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T)) := ⟨_, rfl⟩
  have aux_sym_9779 : D.IsSymm := hD ▸ (((X.aux_sym_9946 g r).1 T' hT').2.1.sub ((X.aux_sym_9946 g r).1 T hT).2.1).sub
    (IsSymm.map (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _) ofReal)
  obtain ⟨γ, h, c, e, hx⟩ := (X.aux_sym_1112 g r).2.2.2 γ₀ ((M : ℤ) • B) (-D.map re) (aux_sym_9779.map _).neg
  obtain ⟨k, hk⟩ := h2
  have aux_sym_8282 : ∀ S ∈ aux_sym_10858 g r, ∀ t : ℂ, aux_sym_9136 M (aux_sym_47 γ₀.1 (aux_sym_358 S)) = t • aux_sym_9136 M (aux_sym_358 S) → ∀ o i,
      co M (aux_sym_47 γ.1 S) (o, i) = ex (aux_sym_10135 (aux_sym_267 (aux_sym_4062 c)) o / 2) * (t * co M S (o, i)) := fun S hS t ht o i => by
    have e1 : aux_sym_6061 (((M : ℤ) • B) *ᵥ aux_sym_6534 o) = M * M * aux_sym_6061 (B *ᵥ aux_sym_6534 o) := by
      simp only [smul_mulVec, aux_sym_6061, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : aux_sym_5163 (((M : ℤ) • B) *ᵥ aux_sym_6534 o) (aux_sym_9982 i) = M * aux_sym_5163 (B *ᵥ aux_sym_6534 o) (aux_sym_9982 i) := by
      rw [smul_mulVec]; exact smul_dotProduct _ _ _
    have aux_sym_7858 : (((M * M * aux_sym_6061 (B *ᵥ aux_sym_6534 o) : ℤ) : ℂ) / 2 + ((M * aux_sym_5163 (B *ᵥ aux_sym_6534 o) (aux_sym_9982 i) : ℤ) : ℂ) / M) =
        ((k * M * aux_sym_6061 (B *ᵥ aux_sym_6534 o) + aux_sym_5163 (B *ᵥ aux_sym_6534 o) (aux_sym_9982 i) : ℤ) : ℂ) := by
      have : (M : ℂ) = 2 * k := by exact_mod_cast hk
      push_cast
      rw [mul_div_cancel_left₀ _ hM']
      linear_combination ((M : ℂ) * aux_sym_6061 (B *ᵥ aux_sym_6534 o) / 2) * this
    rw [X.complex_lem_305 h e hS, eq_of_complex_lem_97 X.law X.hf hM hG.aux_sym_5190.2.1 hc (τ := aux_sym_358 S) hS.2 ht, e1, e2, aux_sym_7858, aux_lem_32162, aux_lem_5761, one_mul,
      aux_eq_lem_12489 hS, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p1, p2, aux_sym_838⟩ := X.aux_eq_lem_12257 h e hT
  have aux_sym_2364 : aux_sym_9323 (aux_sym_47 γ.1 T) + D = aux_sym_267 (aux_sym_4062 c) + aux_sym_9323 T' := by
    rw [aux_sym_838, hD]
    ext i j
    simp only [aux_sym_267, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofReal_add]
    ring
  have hq : ∀ o, ex (aux_sym_10135 D o / 2) = 1 := fun o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hM ⟨k, hk⟩ (aux_sym_358 T') hT'.2).1 (aux_sym_4028 T' *ᵥ aux_sym_1403 o))
    have h1 := aux_sym_8282 T hT κ (aux_sym_4369 ▸ en) o i
    rw [show κ * co M T (o, i) = co M T' (o, i) from (congrFun h_step_54949 _).symm, aux_eq_lem_12489 (X.aux_sym_9938 h hT), aux_eq_lem_12489 hT', p1, p2,
      ← aux_sym_4369, ← hB, mul_left_comm, ← aux_lem_32162, ← add_div, ← aux_eq_lem_11177, ← aux_sym_2364, aux_eq_lem_11177, add_div, aux_lem_32162, ← mul_assoc] at h1
    exact (mul_eq_left₀ (mul_ne_zero hi (aux_ne_zero_lem_866 _))).1 h1.symm
  have h_step_36264 : aux_sym_267 (aux_sym_4062 c) = D := Matrix.ext fun i j => by
    choose n hn using fun o => eq_of_complex_lem_160 (hq o)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D i j = a := by
      rcases aux_sym_382 aux_sym_9779 i j with h1 | ⟨o, h1⟩
      · exact ⟨2 * n (aux_sym_92 i), by push_cast; linear_combination h1 + 2 * hn (aux_sym_92 i)⟩
      · exact ⟨n o - n (aux_sym_92 i) - n (aux_sym_92 j), by
          push_cast; linear_combination (1 / 2 : ℂ) * h1 + hn o - hn (aux_sym_92 i) - hn (aux_sym_92 j)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, c i j = a' := by
      have h1 : ((γ.1 (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j))) : ℤ) : ℚ) = _ :=
        (congrFun (congrFun e _) _).trans (aux_eq_lem_13202 _ _ _ i j)
      have h3 : (((M : ℤ) • B).map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * ((M : ℤ) • B).map Int.cast =
          (((M : ℤ) • B)ᵀ * J (Fin g) ℤ * ((M : ℤ) • B)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 2
        ext (i | i) (j | j) <;> simp [J, one_apply]
      replace h1 := h1.trans (congrArg (fun A : AuxNs4330 r ℚ => c i j - 2⁻¹ * A i j) h3)
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.map_apply, Matrix.smul_apply] at h1
      generalize (Bᵀ * J (Fin g) ℤ * ((M : ℤ) • B)) i j = w at h1
      have h4 : (M : ℚ) = 2 * k := by exact_mod_cast hk
      refine ⟨γ.1 (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j))) + k * w, ?_⟩
      simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_add] at h1 ⊢
      rw [h1, h4]; ring
    have h5 := abs_le.1 (hx i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, ha, ha', intCast_re, Rat.cast_intCast] at h5
    have aux_sym_10106 : a' < a + 1 := by exact_mod_cast (by linarith [h5.2] : (a' : ℝ) < a + 1)
    have h7 : a < a' + 1 := by exact_mod_cast (by linarith [h5.1] : (a : ℝ) < a' + 1)
    simp only [aux_sym_267, aux_sym_4062, Matrix.map_apply, ha, ha', Rat.cast_intCast, ofReal_intCast]
    rw [show a' = a by omega]
  rw [h_step_36264] at aux_sym_8282 aux_sym_2364
  refine ⟨γ, (X.aux_iff_lem_897 γ).2 ⟨h, fun S hS => ?_⟩, ?_⟩
  · obtain ⟨t, ht, e'⟩ := hn (aux_sym_358 S) hS.2
    exact ⟨t, ht, funext fun ⟨o, i⟩ => by rw [aux_sym_8282 S hS t e', hq, one_mul]; rfl⟩
  · rw [← ((X.aux_sym_9946 g r).1 T' hT').1, ← ((X.aux_sym_9946 g r).1 _ (X.aux_sym_9938 h hT)).1, p1, p2, ← aux_sym_4369, ← hB,
      add_right_cancel (aux_sym_2364.trans (add_comm _ _))]

theorem aux_sym_8220 (hG : aux_sym_8606 g M c₀ 𝒯) (T : aux_sym_3628 (g + r)) (hT : T ∈ aux_sym_10858 g r) (Δ : aux_sym_3628 (g + r)) (s : ℂ) (hΔ : Δ.IsSymm)
    (hd : ∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) : Δ = 0 := by
  have hF := X.hf g M hG.aux_sym_5190.1 (dvd_trans ⟨2, rfl⟩ hG.aux_sym_5190.2.1) (aux_sym_358 T) hT.2
  have hs : ∀ t : ℂ, (T + t • Δ).IsSymm := fun t => hT.1.add (hΔ.smul t)
  have t1 : ∀ t : ℂ, aux_sym_358 (T + t • Δ) = aux_sym_358 T + t • aux_sym_358 Δ := fun _ => rfl
  have t2 : ∀ t : ℂ, aux_sym_5578 (T + t • Δ) = aux_sym_5578 T + t • aux_sym_5578 Δ := fun _ => rfl
  have aux_sym_9222 : ∀ t : ℂ, (T + t • Δ).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + t • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) := fun _ => rfl
  have h0 : ∀ c, deriv (fun t : ℂ => aux_sym_9136 M (aux_sym_358 T + t • aux_sym_358 Δ) c) 0 = s * aux_sym_9136 M (aux_sym_358 T) c := fun c => by
    simpa only [aux_eq_lem_8891 (hs _), aux_eq_lem_8891 hT.1, t1] using hd (none, c)
  have h1 : aux_sym_358 Δ = 0 := hG.base.aux_sym_8220 (aux_sym_358 T) hT.2 _ s (hΔ.submatrix _) h0
  obtain rfl : s = 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.aux_sym_5190).2.2.2.1 (aux_sym_358 T) hT.2)
    have := h0 c
    simp only [h1, smul_zero, add_zero, deriv_const] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc
  have h2 : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) 0 0 := fun k => by
    have d0 : DifferentiableAt ℂ (fun (t : ℂ) i j => T i j + t * Δ i j) 0 := by fun_prop
    have d1 := DifferentiableAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => aux_sym_376 (Matrix.of T') (aux_sym_7281 k)) 0
      (by simpa only [zero_mul, add_zero] using (((X.aux_sym_8407 g r).1 T hT).2.2.1 (aux_sym_7281 k)).differentiableAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => co M (T + t • Δ) k) 0 := by
      simp only [aux_eq_lem_8960]; exact d1
    have := d2.hasDerivAt
    rwa [hd, zero_mul] at this
  generalize hW : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W at aux_sym_9222
  have h3 : ∀ (t : ℂ) o (c : aux_sym_6119 g M), co M (T + t • Δ) (o, c) = aux_sym_3879 (aux_sym_358 T) (fun i => ((c i : ℕ) : ℝ) / M)
      (aux_sym_5578 T *ᵥ aux_decl_24 (aux_sym_1403 o) + t • aux_sym_5578 Δ *ᵥ aux_decl_24 (aux_sym_1403 o)) *
        ex ((aux_sym_10135 W o + t * aux_sym_10135 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o) / 2) := fun t o c => by
    rw [aux_lem_30556 (hs t), t1, t2, aux_sym_9222, h1, smul_zero, add_zero, aux_eq_lem_14355, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul]
    rfl
  have h4 : ∀ o, aux_sym_5578 Δ *ᵥ aux_decl_24 (aux_sym_1403 o) = 0 := fun o => by
    obtain ⟨η, hη⟩ := eq_of_complex_lem_856 (τ := aux_sym_358 T) hT.2 (aux_sym_5578 Δ *ᵥ aux_decl_24 (aux_sym_1403 o))
    obtain ⟨y, hy⟩ := eq_of_complex_lem_856 (τ := aux_sym_358 T) hT.2 (aux_sym_5578 T *ᵥ aux_decl_24 (aux_sym_1403 o))
    generalize aux_sym_10135 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) = q at h3
    let G : ℂ → ℂ := fun t => ex (-((aux_decl_363 y + t • aux_decl_363 η) ⬝ᵥ (aux_sym_4636 (aux_sym_358 T) y + t • aux_sym_4636 (aux_sym_358 T) η)) / 2 -
      (aux_sym_10135 W o + t * q o) / 2)
    have aux_sym_3888 : DifferentiableAt ℂ G 0 := by unfold G ex dotProduct; fun_prop
    have e : ∀ (t : ℝ) c, aux_sym_347 M (aux_sym_358 T) (y + t • η) c = G t * co M (T + (t : ℂ) • Δ) (o, c) := fun t c => by
      rw [h3, aux_sym_347, aux_eq_lem_67 (τ := aux_sym_358 T) hT.2.1, aux_eq_lem_9407, complex_eq_lem_417, aux_eq_lem_11949, complex_eq_lem_266, ← hy, ← hη, mul_left_comm, ← aux_lem_32162,
        sub_add_cancel, mul_comm]
    have := hF.2.2.1 y η (deriv G 0 / G 0) fun c => by
      have d := (aux_sym_3888.hasDerivAt.mul (h2 (o, c))).comp_ofReal (z := 0)
      have e0 := e 0 c
      rw [zero_smul, add_zero, ofReal_zero] at e0
      simp only [e]
      rw [e0, ← mul_assoc, div_mul_cancel₀ _ (show G 0 ≠ 0 from aux_ne_zero_lem_866 _)]
      rw [mul_zero, add_zero] at d
      exact d
    rw [← hη, this, ← zero_smul ℝ (0 : aux_sym_6975 g → ℝ), complex_eq_lem_266, ofReal_zero, zero_smul]
  have h5 : ∀ o, aux_sym_10135 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = 0 := fun o => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hF.1 (aux_sym_4028 T *ᵥ aux_sym_1403 o))
    rw [aux_sym_347, aux_eq_lem_67 (τ := aux_sym_358 T) hT.2.1, aux_eq_lem_14927 hT] at hc
    have d := h2 (o, c)
    simp only [h3, h4, smul_zero, add_zero] at d
    generalize aux_sym_10135 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = q at d ⊢
    have d1 := ((((((hasDerivAt_id (0 : ℂ)).mul_const q).const_add (aux_sym_10135 W o)).div_const 2).const_mul
      (2 * Real.pi * I)).cexp).const_mul (aux_sym_3879 (aux_sym_358 T) (fun i => ((c i : ℕ) : ℝ) / M) (aux_sym_5578 T *ᵥ aux_decl_24 (aux_sym_1403 o)))
    have d2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 (d1.unique d)).resolve_left
      (right_ne_zero_of_mul hc))).resolve_left (exp_ne_zero _))).resolve_left two_pi_I_ne_zero
    linear_combination 2 * d2
  have aux_sym_10106 : ∀ i j, Δ (Fin.castAdd r i) (Fin.natAdd g j) = 0 := fun i j => by
    have := congrFun (h4 (aux_sym_92 j)) i
    rwa [aux_eq_lem_12207, mulVec_single_one] at this
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · exact congrFun (congrFun h1 i) j
  · exact aux_sym_10106 i j
  · exact (hΔ.apply _ _).trans (aux_sym_10106 j i)
  · rcases aux_sym_382 (hΔ.submatrix (Fin.natAdd g)) i j with h | ⟨o, h⟩
    · exact h.trans (h5 _)
    · rw [h5, h5, h5, sub_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero

end aux_sym_190

end aux_sym_2832.B
