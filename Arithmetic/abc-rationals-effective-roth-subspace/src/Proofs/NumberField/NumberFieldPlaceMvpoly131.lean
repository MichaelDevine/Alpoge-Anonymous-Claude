import Proofs.NumberField.NumberFieldMvpolyMatrixLe45

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167 MvPolynomial AuxNs3117 AuxNs4098.AuxNs3117

section Field
variable {F : Type} [Field F] [NumberField F]

def placeDef_16 {d q : ℕ} (num : InfinitePlace F → Fin d) (h_step_14247 : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  h_step_14247 (Function.invFun num ρ)

open Classical in
def placeDef_33 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem eq_of_place_lem_44 {d q : ℕ} {num : InfinitePlace F → Fin d}
    (hnum : Function.Injective num)
    (h_step_14247 : InfinitePlace F → Fin q) (w : InfinitePlace F) : placeDef_16 num h_step_14247 (num w) = h_step_14247 w := by
  unfold placeDef_16
  rw [Function.leftInverse_invFun hnum w]

theorem of_place_lem_15 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : placeDef_33 num c (num w) i =
        c w i := by
  unfold placeDef_33
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem eq_zero_of_place_lem_9 {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : placeDef_33 num c ρ i = 0 := by
  unfold placeDef_33
  rw [if_neg hρ]

theorem le_of_place_lem_44 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (aux_sym_514 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ placeDef_33 num c ρ i ∧ placeDef_33 num c ρ i ≤ 1 := by
  unfold placeDef_33
  split_ifs
  · exact ⟨aux_sym_514 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def matrixSumProdDef {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_30785 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (aux_sym_10153 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : AuxNs2444 N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_step_30785 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => aux_sym_10153 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ, (∑ ρ, ε ρ) ^ aux_sym_1682 N q d t * θ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t,
      a, cc, gg, s₀, t₀] k

theorem eval_eq_lem_120 {N q d : ℕ} (z : AuxNs2444 N q d → 𝓞 F) (j : Fin N) :
    eval z (aux_sym_10500 (𝓞 F) j) = aux_sym_3289 (fun b i => z (AuxNs2444.y b i)) j := by
  unfold aux_sym_10500 aux_sym_3289
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

theorem eval_eq_zero_of_matrix_finset_lem_2 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (h_step_30785 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (aux_sym_10153 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ aux_sym_4307 N q t * ∑ j, B g i j * y b j =
        aux_sym_10153 (g, i) ^ aux_sym_4307 N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, aux_sym_10153 (g', i) ^ aux_sym_10916 N q t = (M : 𝓞 F) ^ auxDef_7243 N q t)
    (h₁ : (M₀ : 𝓞 F) * aux_sym_3289 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (aux_sym_3289 y j₂ + (aux_sym_4775 : 𝓞 F) * aux_sym_3289 y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : auxDef_4446 N q d) :
    eval (matrixSumProdDef (t := t) B h_step_30785 y ε θ aux_sym_10153 y' A a cc gg s₀ t₀)
        (mvpolyMatrixDef_12 N q d t (𝓞 F) B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, auxDef_4939, matrixSumProdDef]
  · simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, matrixSumProdDef]
  · fin_cases k
    · simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, matrixSumProdDef]
    · simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, matrixSumProdDef, mvpolyProdDef_9, Fintype.prod_prod_type]
  · simp only [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, auxDef_4939, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, matrixSumProdDef]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, mvpolyFinsetProdDef_5, mvpolyProdDef_9, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
          map_pow, map_sum,
        map_prod, eval_C, eval_X, matrixSumProdDef]
      exact sub_eq_zero.2 hA
    · simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, matrixSumProdDef, eval_eq_lem_120, h₁]
    · simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, matrixSumProdDef, eval_eq_lem_120, h₂]
    · simp [mvpolyMatrixDef_12, mvpolyMatrixSumDef_15, matrixSumProdDef, hb]

end Field

theorem aux_le_lem_7256 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (aux_sym_1682 N q d t : ℝ)) ∧ 1 / (2 * (aux_sym_1682 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (aux_sym_1682 N q d t : ℝ)) * aux_sym_1682 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (aux_sym_1682 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ aux_sym_1682 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

theorem aux_le_lem_3158 {N q d t : ℕ} (hd : 1 ≤ d) : N * aux_decl_901 N q ≤ aux_sym_5748 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * aux_decl_901 N q ≤ 2 * d * N ^ 2 * aux_decl_901 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ aux_sym_5748 N q d t := Nat.le_succ _

theorem aux_le_lem_2280 (N q d t : ℕ) : 2 * d * N ^ 2 * aux_sym_9521 N q t ≤ aux_sym_5748 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem aux_le_lem_9483 {N q d t : ℕ} : 2 * d * N ≤ aux_sym_5748 N q d t := by
  have hs : 1 ≤ aux_sym_9521 N q t + aux_decl_901 N q := by unfold aux_decl_901; omega
  have h1 : N ≤ N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) := by ring
    _ ≤ aux_sym_5748 N q d t := Nat.le_succ _

theorem aux_le_lem_6852 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ aux_sym_10959 N q d t := by
  have hA : 2 * d * N ≤ aux_sym_5748 N q d t := aux_le_lem_9483
  unfold aux_sym_10959
  nlinarith [Nat.zero_le (aux_sym_5748 N q d t * aux_sym_1682 N q d t),
    Nat.zero_le (auxDef_7243 N q t * auxDef_528 N q t * (8 * d * N + 8))]

theorem aux_le_lem_6356 {N q t : ℕ} (hN : 1 ≤ N) : N * N + aux_sym_949 N q + N * aux_sym_4307 N q t ≤
    auxDef_7243 N q t := by
  have hs : aux_sym_949 N q + 4 ≤ aux_decl_901 N q := by unfold aux_decl_901; omega
  have hr : 0 < aux_sym_4307 N q t := by unfold aux_sym_4307; positivity
  have hs1 : 0 < aux_decl_901 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (aux_decl_901 N q * aux_sym_4307 N q t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : aux_sym_949 N q ≤ N * N * (aux_decl_901 N q * aux_sym_4307 N q t) :=
    le_trans (by omega : aux_sym_949 N q ≤ aux_decl_901 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have aux_sym_7858 : N * aux_sym_4307 N q t ≤ N * N * (aux_decl_901 N q * aux_sym_4307 N q t) :=
    calc N * aux_sym_4307 N q t ≤ N * aux_sym_4307 N q t * (N * aux_decl_901 N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (aux_decl_901 N q * aux_sym_4307 N q t) := by ring
  unfold auxDef_7243 aux_sym_9521
  calc N * N + aux_sym_949 N q + N * aux_sym_4307 N q t ≤ 3 * (N * N * (aux_decl_901 N q * aux_sym_4307 N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (aux_decl_901 N q * aux_sym_4307 N q t)) := Nat.mul_le_mul_right _          (by omega)
    _ = 16 * N * aux_decl_901 N q * (t + 1) * N * aux_sym_4307 N q t := by ring

theorem aux_le_lem_5529 (aux_sym_2016 cN aux_sym_6792 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ}
    (h_step_23650 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ aux_sym_6792 N q d t u * hh) :
    1 + (N : ℝ) * N + ((aux_sym_1682 N q d t + 1 : ℕ) : ℝ) * d +
        (((aux_sym_949 N q : ℕ) : ℝ) * 1 + (N : ℝ) * aux_sym_4307 N q t) + L +
      ((aux_sym_4307 N q t + auxDef_7243 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ auxDef_10797 aux_sym_2016 cN aux_sym_6792 N q d t u * hh := by
  have hg := aux_le_lem_6356 (q := q) (t := t) hN
  have aux_sym_1276 : N * N + (aux_sym_1682 N q d t + 1) * d + aux_sym_949 N q + N * aux_sym_4307 N q t + 1 +
      (aux_sym_4307 N q t + auxDef_7243 N q t) * cN N q d t u + aux_sym_6792 N q d t u ≤ auxDef_10797 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    unfold auxDef_10797
    nlinarith [Nat.zero_le (aux_sym_1682 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((auxDef_7243 N q t + aux_sym_4307 N q t + aux_sym_1682 N q d t * d + d) * aux_sym_6792 N q d t u),
      Nat.zero_le ((auxDef_7243 N q t + aux_sym_4307 N q t + aux_sym_1682 N q d t * d + d + 4) * aux_sym_2016 N q d t u)]
  have h_step_31322 : ((N * N + (aux_sym_1682 N q d t + 1) * d + aux_sym_949 N q + N * aux_sym_4307 N q t + 1 +
      (aux_sym_4307 N q t + auxDef_7243 N q t) * cN N q d t u + aux_sym_6792 N q d t u : ℕ) : ℝ) ≤
               auxDef_10797 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    exact_mod_cast aux_sym_1276
  push_cast at h_step_31322 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((aux_sym_1682 N q d t : ℝ) + 1) * d + aux_sym_949 N q + N * aux_sym_4307 N q t := by
    positivity
  have aux_sym_5336 := le_mul_of_one_le_right hC h_step_23650
  have aux_sym_5555 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (aux_sym_4307 N q t : ℝ) + auxDef_7243 N q t)
  have aux_sym_3657 := mul_le_mul_of_nonneg_right h_step_31322 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem exp_le_lem_278 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem aux_le_lem_3169 {N q d t : ℕ} (hN : 2 ≤ N) (aux_sym_1538 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {aux_sym_1942 : ℝ} (h_step_42370 : (N : ℝ) ≤ aux_sym_1942) (h_step_10155 : (aux_sym_5748 N q d t : ℝ) ≤ aux_sym_1942) (heR : (aux_sym_1682 N q d t : ℝ) ≤ aux_sym_1942)
    (h_step_25227 : (aux_sym_10959 N q d t : ℝ) ≤ aux_sym_1942) (h_step_46665 : 10 ≤ aux_sym_1942) (l : AuxNs2444 N q d) :
    sumDef_113 N q d t c' h' l ≤ 5 * aux_sym_1942 ^ 2 := by
  have h_step_37854 : (0 : ℝ) ≤ aux_sym_5748 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ aux_sym_1682 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := aux_le_lem_7256 N q d t
  have h_step_44819 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have aux_sym_2439 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h_step_10671 : (aux_sym_5748 N q d t : ℝ) * aux_sym_1682 N q d t ≤ aux_sym_1942 ^ 2 := by
    rw [sq]; exact mul_le_mul h_step_10155 heR he0 (by linarith)
  have h_step_22759 : aux_sym_1942 ≤ aux_sym_1942 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (aux_sym_5748 N q d t : ℝ) + 1 / (2 * aux_sym_1682 N q d t) ≤ _
    nlinarith
  · show 2 * (aux_sym_5748 N q d t : ℝ) + c' ρ i + 1 / (2 * aux_sym_1682 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (aux_sym_5748 N q d t : ℝ) - (aux_sym_9521 N q t * ∑ i, c' ρ i + N * aux_decl_901 N q) + 1 / (2 * aux_sym_1682 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ aux_sym_9521 N q t := Nat.cast_nonneg _
    have h_step_22731 : ((2 * d * N ^ 2 * aux_sym_9521 N q t : ℕ) : ℝ) ≤ aux_sym_5748 N q d t := by
      exact_mod_cast aux_le_lem_2280 N q d t
    push_cast at h_step_22731
    have aux_sym_5336 := mul_le_mul_of_nonneg_left hs hl
    have h_step_38299 : (0 : ℝ) ≤ (N : ℝ) * aux_decl_901 N q := by positivity
    nlinarith
  · show (aux_sym_10959 N q d t : ℝ) ≤ _
    nlinarith
  · show (aux_sym_10959 N q d t : ℝ) ≤ _
    nlinarith
  · show (aux_sym_10959 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (aux_sym_5748 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (aux_sym_5748 N q d t : ℝ) + 1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t ≤ _
      nlinarith
    · show (aux_sym_10959 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (aux_sym_10959 N q d t : ℝ) ≤ _
      nlinarith
    · show (aux_sym_10959 N q d t : ℝ) ≤ _
      nlinarith

theorem aux_le_lem_1359 {N q d t u : ℕ} (hN : 2 ≤ N) (aux_sym_1538 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : AuxNs2444 N q d) : sumDef_113 N q d t c' h' l ≤ aux_sym_825 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h_step_42554⟩ := aux_le_lem_3547 N q d t u
  have aux_sym_4104 : 5 * auxDef_932 N q d t u ^ 2 ≤ 20 * auxDef_932 N q d t u ^ 4 := by
    have : auxDef_932 N q d t u ^ 2 ≤ auxDef_932 N q d t u ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_step_53081 : 5 * (auxDef_932 N q d t u : ℝ) ^ 2 ≤ aux_sym_825 N q d t u := by
    exact_mod_cast aux_sym_4104.trans (aux_le_lem_2628 N q d t u)
  exact (aux_le_lem_3169 hN aux_sym_1538 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
      (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h_step_42554) l).trans h_step_53081

theorem aux_le_lem_9711 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B)
    (he : e ≤ B)
    (h_step_42554 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤
        20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_step_52102 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_step_34045 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem aux_le_lem_6049 (N q d t u : ℕ) :
    d * (2 * aux_sym_5748 N q d t * aux_sym_1682 N q d t + 1 + 2 * aux_sym_5748 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      aux_sym_825 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h_step_42554⟩ := aux_le_lem_3547 N q d t u
  exact (aux_le_lem_9711 hN hq hd hA he h_step_42554).trans (aux_le_lem_2628 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem prod_le_lem_24 {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (aux_sym_5952 : 0 ≤ J) {ψ : 𝓞 F}
    {aux_sym_10153 : Fin q × Fin N → 𝓞 F}
    (hψ : aux_sym_349.aux_sym_2211 ψ ≤ ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) * J)
    (hu : ∀ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ (8 * d * N + 8) * J) :
    aux_sym_349.aux_sym_2211 (ψ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t) ≤ (aux_sym_10959 N q d t : ℝ) * J := by
  have hsum : ∑ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g ^ aux_sym_10916 N q t) ≤
      (auxDef_528 N q t : ℝ) * auxDef_7243 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g ^ aux_sym_10916 N q t)
        ≤ ∑ _g : Fin q × Fin N, (auxDef_7243 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (aux_le_lem_2234 _ _).trans
              (mul_le_mul (by exact_mod_cast aux_le_lem_832 q t hN)
            (hu g) (AuxNs4098.AuxNs3117.aux_le_lem_8466 _) (Nat.cast_nonneg _))
      _ = (auxDef_528 N q t : ℝ) * auxDef_7243 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, auxDef_528]
          push_cast
          ring
  have hle := (aux_le_lem_1580 ψ _).trans (add_le_add hψ ((prod_le_lem_46 _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := aux_le_lem_7256 N q d t
  have hw : ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t : ℝ) +
      (auxDef_528 N q t : ℝ) * auxDef_7243 N q t * (8 * d * N + 8) ≤ aux_sym_10959 N q d t := by
    unfold aux_sym_10959
    push_cast
    have h_step_37854 : (0 : ℝ) ≤ aux_sym_5748 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ aux_sym_1682 N q d t := Nat.cast_nonneg _
    have h_step_10671 : (0 : ℝ) ≤ aux_sym_5748 N q d t * aux_sym_1682 N q d t := mul_nonneg h_step_37854 he0
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc aux_sym_349.aux_sym_2211 (ψ * ∏ g, aux_sym_10153 g ^ aux_sym_10916 N q t)
      ≤ ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t) * J +
        (auxDef_528 N q t : ℝ) * auxDef_7243 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_1682 N q d t)) * aux_sym_1682 N q d t + 2 * aux_sym_5748 N q d t : ℝ) +
        (auxDef_528 N q t : ℝ) * auxDef_7243 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (aux_sym_10959 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw aux_sym_5952

theorem le_of_place_matrix_lem_10 {N q d t u : ℕ} (hN : 2 ≤ N) (aux_sym_1538 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_step_14247 : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F}
    {θ : 𝓞 F}
    (aux_sym_5952 : 0 ≤ J) (hI : PlaceMatrixNormStruct3 N q d t B h_step_14247 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {aux_sym_10153 : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : PlaceMatrixNormStruct2 N q d t B T a y o J aux_sym_10153 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {aux_sym_4775 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : NormLogStruct N q d t u y o' J j₁ j₂ aux_sym_4775 M₀ a' cc gg s₀ t₀ h') (l : AuxNs2444 N q d) :
    aux_sym_349.aux_sym_2211 (matrixSumProdDef (t := t) B (placeDef_16 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀ l) ≤
      sumDef_113 N q d t (placeDef_33 num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_31734 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ aux_sym_10959 N q d t := by
    exact_mod_cast aux_le_lem_6852 (q := q) (t := t) (by omega)
  push_cast at h_step_31734
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show aux_sym_349.aux_sym_2211 (y b i) ≤ 2 * J
    have h_step_21241 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.fld_1445 b i]
  · exact hI.fld_1202 ρ
  · show aux_sym_349.aux_sym_2211 (ε ρ * ∑ j, B (placeDef_16 num h_step_14247 ρ) i j * y b j) ≤
      (2 * aux_sym_5748 N q d t + placeDef_33 num c ρ i + 1 / (2 * aux_sym_1682 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [eq_of_place_lem_44 hI.inj, of_place_lem_15 hI.inj]
      exact hI.sum_fld_5 w i b
    · rw [hI.zero ρ hρ, zero_mul, aux_eq_zero_lem_513, eq_zero_of_place_lem_9 c hρ, add_zero]
      exact mul_nonneg (by positivity) aux_sym_5952
  · show aux_sym_349.aux_sym_2211 (ε ρ * θ) ≤
      (3 * aux_sym_5748 N q d t - (aux_sym_9521 N q t * ∑ i, placeDef_33 num c ρ i + N * aux_decl_901 N q) +
          1 / (2 * aux_sym_1682 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [of_place_lem_15 hI.inj]
      exact hI.fld_2060 w
    · rw [hI.zero ρ hρ, zero_mul, aux_eq_zero_lem_513]
      simp only [eq_zero_of_place_lem_9 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * aux_decl_901 N q : ℕ) : ℝ) ≤ aux_sym_5748 N q d t := by
        exact_mod_cast aux_le_lem_3158 (t := t) aux_sym_1538
      push_cast at hA
      have t0 := (aux_le_lem_7256 N q d t).1
      have h_step_37854 : (0 : ℝ) ≤ aux_sym_5748 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) aux_sym_5952
  · show aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ (aux_sym_10959 N q d t : ℝ) * J
    exact (hF.fld_1924 g).trans (mul_le_mul_of_nonneg_right h_step_31734 aux_sym_5952)
  · exact hF.fld_455 x
  · exact hF.fld_2227 g
  · fin_cases k
    · exact hI.fld_2848
    · exact hI.sum_fld_3
    · exact prod_le_lem_24 (by omega) aux_sym_5952 hI.sum_fld_3 hF.fld_1924
    · exact hP.fld_1715
    · exact hP.fld_836
    · exact hP.fld_1745
    · exact hP.fld_651
    · exact hP.fld_1106

theorem det_le_of_matrix_lem_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    aux_sym_349.aux_sym_2211 (B f).det ≤ (N : ℝ) * N + N * Real.log (matrixISupDef_3 B) := by
  have h_step_8519 : 0 < matrixISupDef_3 B := lt_of_lt_of_le one_pos (le_of_matrix_lem_15 B)
  have aux_sym_5417 : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg (le_of_matrix_lem_15 B)
  refine aux_le_lem_2355 _ (by positivity) ?_
  have h := det_le_of_matrix_lem_5 (B f) (fun i j => le_of_matrix_lem_58 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (matrixISupDef_3 B)) N, Real.exp_log h_step_8519]
  exact mul_le_mul_of_nonneg_right (exp_le_lem_278 N) (pow_nonneg h_step_8519.le _)

end Field

end aux_sym_4781.AuxNs4098.AuxNs2724
