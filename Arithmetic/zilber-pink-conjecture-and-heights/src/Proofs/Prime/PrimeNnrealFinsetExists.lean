import Proofs.WittVector.WittNumberFieldMatrix3

open scoped NNReal
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs3623
open aux_sym_5167.E.AuxNs5582 (aux_sym_36 aux_sym_7722 AuxNs4072)
open aux_sym_4249.AuxNs1028.AuxNs5013 (aux_sym_8493)

theorem exists_of_prime_nnreal_lem_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : aux_sym_1256.AuxNs1114 W n η Λ} (h : zmodDistNnrealDef_5 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, aux_sym_1256.aux_sym_3054 η l ⊆ AuxNs4096.aux_decl_165 p)
    (card : Λ.card * aux_sym_1256.aux_sym_197 η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, aux_sym_1256.aux_sym_231 η l ≤ lam) :
    ∃ (ζ' : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n),
      AuxNs5031 η Λ lam ζ' (aux_sym_2084 𝒥) ∧ AuxNs4129 ζ' ξ (finsetSumDef_40 η Λ) lam := by
  obtain ⟨ζ', ξ, aux_sym_9699, cont, aux_sym_3679⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨aux_sym_9699, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((aux_sym_3679 E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem AuxNs4129.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : AuxNs5297 W n} {ξ aux_sym_444 : matrixZmodNnrealDef_2 W n} (h : AuxNs4129 ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @aux_sym_444 = @ξ) : AuxNs4129 ζ' aux_sym_444 κ lam := by
  subst hζ hξ
  exact h

theorem aux_le_lem_1410 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * aux_sym_36 t < 1 - θ)
    (range : t ^ b ≤ J) (aux_sym_5952 : 2 ≤ J)
    (aux_sym_5969 : aux_sym_5167.aux_sym_2357.AuxNs2910 d (fun p _ _ _ 𝒥 => zmodDistNnrealDef_5 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, matrixZmodNnrealDef_2 (p := P) (A.res P) n),
      AuxNs4072 d b C J t (aux_sym_8493 θ (aux_sym_36 t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        AuxNs5031 (aux_sym_36 t) (aux_sym_8493 θ (aux_sym_36 t) (t ^ b)) (aux_sym_7722 b t) (ζ' P) (ζ P) ∧
        AuxNs4129 (ζ' P) (ξ P) (finsetSumDef_40 (aux_sym_36 t) (aux_sym_8493 θ (aux_sym_36 t) (t ^ b))) (aux_sym_7722 b t) := by
  set Λ := aux_sym_8493 θ (aux_sym_36 t) (t ^ b)
  obtain ⟨hη, aux_sym_600⟩ := aux_sym_5167.E.AuxNs5582.aux_lem_23256 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := AuxNs5013.aux_le_lem_2175 h0 h1 hη aux_sym_600 hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := aux_sym_5969 Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (AuxNs5013.aux_le_lem_2636 h0 hη aux_sym_600 hL)
  have aux_sym_8976 : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have h_step_30432 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let aux_sym_740 (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ h_step_50268 hcont using fun (P : Nat.Primes) (h : aux_sym_740 P) =>
    exists_of_prime_nnreal_lem_2 (hKN P h.1 h.2).2 hη.le (aux_nonempty_lem_72 h0 h1 hη aux_sym_600 hL small)
      (aux_mem_lem_2692 h0 h1 hη aux_sym_600 aux_sym_8976 (h_step_30432.trans h.1)) (card_le_lem_118 h0 h1 hη aux_sym_600)
      (lam := aux_sym_7722 b t) fun l hl => (hmem l hl).2.trans aux_sym_5167.E.AuxNs5582.aux_le_lem_9632
  refine ⟨fun P => if h : aux_sym_740 P then aux_sym_2084 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : aux_sym_740 P then ζ' P h else fun _ _ => 0,
    fun P => if h : aux_sym_740 P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (AuxNs5013.card_le_lem_288 h0 h1 hη aux_sym_600).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [aux_sym_36, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (h_step_50268 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end aux_sym_5167.aux_sym_10058
