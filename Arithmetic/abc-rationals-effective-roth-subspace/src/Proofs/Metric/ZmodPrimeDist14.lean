import Proofs.General.Log22

noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020 aux_sym_4249.AuxNs4096.AuxNs3623

open Classical in
def zmodPrimeDistDef_8 {A : aux_sym_279} (d : AuxNs273 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      aux_sym_1256.AuxNs1114 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      aux_sym_1256.aux_sym_231 ((Real.log J)⁻¹ ^ 2) l ≤ aux_sym_1256.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        aux_sym_1256.AuxNs1114 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').zmodDistNnrealDef_4 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        aux_sym_1256.AuxNs131 J z L →
        ∃ (y : A.M.F) (aux_sym_8494 : Finset ℕ), A.AuxNs1526 y ∧ y.aux_sym_181 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * aux_sym_1256.lo ((Real.log J)⁻¹ ^ 2) l *
            aux_sym_1256.aux_sym_197 ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (aux_sym_8494.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ aux_sym_8494 → ∀ (E : aux_sym_1797 → ZMod ((p : ℕ) ^ n)) (I : Finset aux_sym_247),
            AuxNs2909 E → aux_sym_384.aux_sym_7508 (Setoid.ker E) I → aux_sym_384.aux_sym_7508 (Setoid.ker L) I →
            aux_sym_1256.finsetDef_295 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.auxDef_6224 p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem AuxNs3457.eq_of_log_lem_4 {A : aux_sym_279} (d : AuxNs273 A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.aux_decl_646 c₀) (aux_sym_5952 : LogStruct7 n b C c₀ J (Real.log J))
    (hL : zmodPrimeDistDef_8 d (fun p _ _ _ 𝒥 => AuxNs4096.AuxNs1004 (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : AuxNs3457 d n, W.scale = J ∧ W.fld_506 = b ∧ W.fld_339 = C ∧
      W.aux_sym_9884 = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans aux_sym_5952.fld_2889.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) aux_sym_5952.fld_1177
  obtain ⟨hη, aux_sym_600⟩ := aux_lem_23256 (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have h_step_1810 : 3 * aux_sym_36 J < 1 - 1 / 2 := by
    have : aux_sym_36 J ≤ 1 / 400 := by
      rw [aux_sym_36, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := aux_sym_8493 (1 / 2) (aux_sym_36 J) (Real.log J ^ b)
  have mem := aux_le_lem_2175 le_rfl hθ hη aux_sym_600 hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, h_step_6528, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (aux_le_lem_2636 le_rfl hη aux_sym_600 hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [aux_sym_5952.fld_979]) (by norm_num)
    nlinarith [aux_sym_5952.fld_2533, aux_sym_5952.fld_979]
  choose ζ' aux_sym_5309 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_of_prime_nnreal_lem (h_step_6528 P h.1 h.2).2 hη.le (aux_nonempty_lem_72 le_rfl hθ hη aux_sym_600 hpos h_step_1810)
      (aux_mem_lem_2692 le_rfl hθ hη aux_sym_600 low (high.trans h.1)) (card_le_lem_118 le_rfl hθ hη aux_sym_600)
      (lam := aux_sym_7722 b J) fun l hl => (mem l hl).2.trans aux_le_lem_9632
  let ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then aux_sym_2084 (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have aux_sym_7346 : AuxNs4072 d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (card_le_lem_288 le_rfl hθ hη aux_sym_600).trans_eq ?_, 𝒥, fun P h h' => ⟨(h_step_6528 P h h').1, ?_⟩, lifts⟩
    · rw [aux_sym_36, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, aux_sym_5952, ζ, ξ, aux_sym_7346, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (aux_sym_5309 P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end aux_sym_4781
