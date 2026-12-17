module
public import Proofs.NumberField.NumberFieldMvpolyMatrixLe36

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField aux_sym_5167 MvPolynomial AuxNs3117

section Field
variable {F : Type} [Field F] [NumberField F]

private def auxDef_11288 {d q : ℕ} (num : InfinitePlace F → Fin d) (h_step_14247 : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  h_step_14247 (Function.invFun num ρ)

open Classical in
private def placeDef_22 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

private theorem eq_of_place_lem_23 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (h_step_14247 : InfinitePlace F → Fin q) (w : InfinitePlace F) : auxDef_11288 num h_step_14247 (num w) = h_step_14247 w := by
  unfold auxDef_11288
  rw [Function.leftInverse_invFun hnum w]

private theorem eq_of_place_lem_72 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : placeDef_22 num c (num w) i = c w i := by
  unfold placeDef_22
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

private theorem eq_zero_of_place_lem_5 {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : placeDef_22 num c ρ i = 0 := by
  unfold placeDef_22
  rw [if_neg hρ]

private theorem le_of_place_lem_97 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (aux_sym_514 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ placeDef_22 num c ρ i ∧ placeDef_22 num c ρ i ≤ 1 := by
  unfold placeDef_22
  split_ifs
  · exact ⟨aux_sym_514 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

private def matrixSumProdDef_2 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_30785 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (aux_sym_10153 : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F)
    (y' : auxDef_1885 N q (aux_decl_916 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : AuxNs4022 N q d (aux_decl_916 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_step_30785 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => aux_sym_10153 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ, (∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g,
      a, cc, gg, s₀, t₀] k

private theorem eval_eq_lem_74 {N q d r₁ : ℕ} (z : AuxNs4022 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (mvpolyMatrixDetDef_10 (𝓞 F) j) = aux_sym_3289 (fun b i => z (AuxNs4022.y b i)) j := by
  unfold mvpolyMatrixDetDef_10 aux_sym_3289
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

private theorem eval_eq_zero_of_matrix_finset_lem {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_30785 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (aux_sym_10153 : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F)
    (y' : auxDef_1885 N q (aux_decl_916 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ aux_decl_916 N t * ∑ j, B g.1 i j * y b j = aux_sym_10153 g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, aux_sym_10153 g' ^ sumDef_151 N q t g' = (M : 𝓞 F) ^ aux_decl_847 N q t)
    (h₁ : (M₀ : 𝓞 F) * aux_sym_3289 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (aux_sym_3289 y j₂ + (aux_sym_4775 : 𝓞 F) * aux_sym_3289 y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : auxDef_11688 N q d (aux_decl_916 N t)) :
    eval (matrixSumProdDef_2 B h_step_30785 y ε θ aux_sym_10153 y' A a cc gg s₀ t₀) (mvpolyMatrixDef_10 N q d t (𝓞 F) B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, mvpolyMatrixSumDef_12, matrixSumProdDef_2]
  · simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, matrixSumProdDef_2]
  · fin_cases k
    · simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, matrixSumProdDef_2]
    · simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, matrixSumProdDef_2]
  · simp only [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, mvpolyMatrixSumDef_12, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, matrixSumProdDef_2]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, mvpolyFinsetProdDef_4, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, matrixSumProdDef_2]
      exact sub_eq_zero.2 hA
    · simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, matrixSumProdDef_2, eval_eq_lem_74, h₁]
    · simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, matrixSumProdDef_2, eval_eq_lem_74, h₂]
    · simp [mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, matrixSumProdDef_2, hb]

end Field

private theorem aux_le_lem_3390 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (aux_sym_9509 N q d t : ℝ)) ∧ 1 / (2 * (aux_sym_9509 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (aux_sym_9509 N q d t : ℝ)) * aux_sym_9509 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (aux_sym_9509 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ aux_sym_9509 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem aux_le_lem_8731 {N q d t : ℕ} (hd : 1 ≤ d) : N * aux_decl_901 N q ≤ aux_sym_5748 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * aux_decl_901 N q ≤ 2 * d * N ^ 2 * aux_decl_901 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ aux_sym_5748 N q d t := Nat.le_succ _

private theorem aux_le_lem_10201 (N q d t : ℕ) : 2 * d * N ^ 2 * aux_sym_9521 N q t ≤ aux_sym_5748 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem aux_le_lem_8377 {N q d t : ℕ} : 2 * d * N ≤ aux_sym_5748 N q d t := by
  have hs : 1 ≤ aux_sym_9521 N q t + aux_decl_901 N q := by unfold aux_decl_901; omega
  have h1 : N ≤ N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) := by ring
    _ ≤ aux_sym_5748 N q d t := Nat.le_succ _

private theorem aux_le_lem_10530 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ aux_sym_10538 N q d t := by
  have hA : 2 * d * N ≤ aux_sym_5748 N q d t := aux_le_lem_8377
  unfold aux_sym_10538
  nlinarith [Nat.zero_le (aux_sym_5748 N q d t * aux_sym_9509 N q d t),
    Nat.zero_le (aux_decl_847 N q t * aux_decl_917 N q t * (8 * d * N + 8))]

private theorem aux_le_lem_1386 {N q t : ℕ} (g : auxDef_1885 N q (aux_decl_916 N t)) : sumDef_151 N q t g ≤ aux_decl_847 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * aux_decl_916 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, aux_decl_916 N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * aux_decl_916 N t := by simp
  unfold sumDef_151 aux_decl_847
  calc aux_sym_9521 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - aux_decl_901 N q ≤ aux_sym_9521 N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ aux_sym_9521 N q t * (N * aux_decl_916 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = aux_sym_9521 N q t * N * aux_decl_916 N t := by ring

private theorem aux_le_lem_5126 {N q t : ℕ} (hN : 1 ≤ N) : N * N + aux_sym_949 N q + N * aux_decl_916 N t ≤ aux_decl_847 N q t := by
  have hs : aux_sym_949 N q + 4 ≤ aux_decl_901 N q := by unfold aux_decl_901; omega
  have hr : 0 < aux_decl_916 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < aux_decl_901 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (aux_decl_901 N q * aux_decl_916 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : aux_sym_949 N q ≤ N * N * (aux_decl_901 N q * aux_decl_916 N t) :=
    le_trans (by omega : aux_sym_949 N q ≤ aux_decl_901 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have aux_sym_7858 : N * aux_decl_916 N t ≤ N * N * (aux_decl_901 N q * aux_decl_916 N t) :=
    calc N * aux_decl_916 N t ≤ N * aux_decl_916 N t * (N * aux_decl_901 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (aux_decl_901 N q * aux_decl_916 N t) := by ring
  unfold aux_decl_847 aux_sym_9521
  calc N * N + aux_sym_949 N q + N * aux_decl_916 N t ≤ 3 * (N * N * (aux_decl_901 N q * aux_decl_916 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (aux_decl_901 N q * aux_decl_916 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * aux_decl_901 N q * (t + 1) * N * aux_decl_916 N t := by ring

private theorem aux_le_lem_7392 (aux_sym_2016 cN aux_sym_6792 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (h_step_23650 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ aux_sym_6792 N q d t u * hh) :
    1 + (N : ℝ) * N + ((aux_sym_9509 N q d t + 1 : ℕ) : ℝ) * d + (((aux_sym_949 N q : ℕ) : ℝ) * 1 + (N : ℝ) * aux_decl_916 N t) + L +
      ((aux_decl_916 N t + aux_decl_847 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ aux_decl_848 aux_sym_2016 cN aux_sym_6792 N q d t u * hh := by
  have hg := aux_le_lem_5126 (q := q) (t := t) hN
  have aux_sym_1276 : N * N + (aux_sym_9509 N q d t + 1) * d + aux_sym_949 N q + N * aux_decl_916 N t + 1 +
      (aux_decl_916 N t + aux_decl_847 N q t) * cN N q d t u + aux_sym_6792 N q d t u ≤ aux_decl_848 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    unfold aux_decl_848
    nlinarith [Nat.zero_le (aux_sym_9509 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((aux_decl_847 N q t + aux_decl_916 N t + aux_sym_9509 N q d t * d + d) * aux_sym_6792 N q d t u),
      Nat.zero_le ((aux_decl_847 N q t + aux_decl_916 N t + aux_sym_9509 N q d t * d + d + 4) * aux_sym_2016 N q d t u)]
  have h_step_31322 : ((N * N + (aux_sym_9509 N q d t + 1) * d + aux_sym_949 N q + N * aux_decl_916 N t + 1 +
      (aux_decl_916 N t + aux_decl_847 N q t) * cN N q d t u + aux_sym_6792 N q d t u : ℕ) : ℝ) ≤ aux_decl_848 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    exact_mod_cast aux_sym_1276
  push_cast at h_step_31322 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((aux_sym_9509 N q d t : ℝ) + 1) * d + aux_sym_949 N q + N * aux_decl_916 N t := by positivity
  have aux_sym_5336 := le_mul_of_one_le_right hC h_step_23650
  have aux_sym_5555 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (aux_decl_916 N t : ℝ) + aux_decl_847 N q t)
  have aux_sym_3657 := mul_le_mul_of_nonneg_right h_step_31322 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem exp_le_lem_278 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem aux_le_lem_7305 {N q d t : ℕ} (hN : 2 ≤ N) (aux_sym_1538 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {aux_sym_1942 : ℝ} (h_step_42370 : (N : ℝ) ≤ aux_sym_1942) (h_step_10155 : (aux_sym_5748 N q d t : ℝ) ≤ aux_sym_1942) (heR : (aux_sym_9509 N q d t : ℝ) ≤ aux_sym_1942)
    (h_step_25227 : (aux_sym_10538 N q d t : ℝ) ≤ aux_sym_1942) (h_step_46665 : 10 ≤ aux_sym_1942) (l : AuxNs4022 N q d (aux_decl_916 N t)) :
    sumDef_52 N q d t c' h' l ≤ 5 * aux_sym_1942 ^ 2 := by
  have h_step_37854 : (0 : ℝ) ≤ aux_sym_5748 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ aux_sym_9509 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := aux_le_lem_3390 N q d t
  have h_step_44819 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have aux_sym_2439 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h_step_10671 : (aux_sym_5748 N q d t : ℝ) * aux_sym_9509 N q d t ≤ aux_sym_1942 ^ 2 := by
    rw [sq]; exact mul_le_mul h_step_10155 heR he0 (by linarith)
  have h_step_22759 : aux_sym_1942 ≤ aux_sym_1942 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (aux_sym_5748 N q d t : ℝ) + 1 / (2 * aux_sym_9509 N q d t) ≤ _
    nlinarith
  · show 2 * (aux_sym_5748 N q d t : ℝ) + c' ρ i + 1 / (2 * aux_sym_9509 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (aux_sym_5748 N q d t : ℝ) - (aux_sym_9521 N q t * ∑ i, c' ρ i + N * aux_decl_901 N q) + 1 / (2 * aux_sym_9509 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ aux_sym_9521 N q t := Nat.cast_nonneg _
    have h_step_22731 : ((2 * d * N ^ 2 * aux_sym_9521 N q t : ℕ) : ℝ) ≤ aux_sym_5748 N q d t := by exact_mod_cast aux_le_lem_10201 N q d t
    push_cast at h_step_22731
    have aux_sym_5336 := mul_le_mul_of_nonneg_left hs hl
    have h_step_38299 : (0 : ℝ) ≤ (N : ℝ) * aux_decl_901 N q := by positivity
    nlinarith
  · show (aux_sym_10538 N q d t : ℝ) ≤ _
    nlinarith
  · show (aux_sym_10538 N q d t : ℝ) ≤ _
    nlinarith
  · show (aux_sym_10538 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (aux_sym_5748 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (aux_sym_5748 N q d t : ℝ) + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t ≤ _
      nlinarith
    · show (aux_sym_10538 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (aux_sym_10538 N q d t : ℝ) ≤ _
      nlinarith
    · show (aux_sym_10538 N q d t : ℝ) ≤ _
      nlinarith

private theorem aux_le_lem_6100 {N q d t u : ℕ} (hN : 2 ≤ N) (aux_sym_1538 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : AuxNs4022 N q d (aux_decl_916 N t)) : sumDef_52 N q d t c' h' l ≤ aux_decl_965 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h_step_42554⟩ := aux_le_lem_8867 N q d t u
  have aux_sym_4104 : 5 * auxDef_8422 N q d t u ^ 2 ≤ 20 * auxDef_8422 N q d t u ^ 4 := by
    have : auxDef_8422 N q d t u ^ 2 ≤ auxDef_8422 N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_step_53081 : 5 * (auxDef_8422 N q d t u : ℝ) ^ 2 ≤ aux_decl_965 N q d t u := by
    exact_mod_cast aux_sym_4104.trans (aux_le_lem_3876 N q d t u)
  exact (aux_le_lem_7305 hN aux_sym_1538 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h_step_42554) l).trans h_step_53081

private theorem aux_le_lem_9711 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (h_step_42554 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_step_52102 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_step_34045 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem aux_le_lem_10015 (N q d t u : ℕ) :
    d * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 1 + 2 * aux_sym_5748 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      aux_decl_965 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h_step_42554⟩ := aux_le_lem_8867 N q d t u
  exact (aux_le_lem_9711 hN hq hd hA he h_step_42554).trans (aux_le_lem_3876 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem prod_le_lem_24 {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (aux_sym_5952 : 0 ≤ J) {ψ : 𝓞 F} {aux_sym_10153 : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F}
    (hψ : aux_sym_349.aux_sym_2211 ψ ≤ ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) * J)
    (hu : ∀ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ (8 * d * N + 8) * J) :
    aux_sym_349.aux_sym_2211 (ψ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g) ≤ (aux_sym_10538 N q d t : ℝ) * J := by
  have hsum : ∑ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g ^ sumDef_151 N q t g) ≤
      (aux_decl_917 N q t : ℝ) * aux_decl_847 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g ^ sumDef_151 N q t g)
        ≤ ∑ _g : auxDef_1885 N q (aux_decl_916 N t), (aux_decl_847 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (aux_le_lem_2234 _ _).trans (mul_le_mul (by exact_mod_cast aux_le_lem_1386 g)
            (hu g) (aux_le_lem_8466 _) (Nat.cast_nonneg _))
      _ = (aux_decl_917 N q t : ℝ) * aux_decl_847 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [auxDef_1885, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, aux_decl_917]
          push_cast
          ring
  have hle := (aux_le_lem_1580 ψ _).trans (add_le_add hψ ((prod_le_lem_46 _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := aux_le_lem_3390 N q d t
  have hw : ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t : ℝ) +
      (aux_decl_917 N q t : ℝ) * aux_decl_847 N q t * (8 * d * N + 8) ≤ aux_sym_10538 N q d t := by
    unfold aux_sym_10538
    push_cast
    have h_step_37854 : (0 : ℝ) ≤ aux_sym_5748 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ aux_sym_9509 N q d t := Nat.cast_nonneg _
    have h_step_10671 : (0 : ℝ) ≤ aux_sym_5748 N q d t * aux_sym_9509 N q d t := mul_nonneg h_step_37854 he0
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc aux_sym_349.aux_sym_2211 (ψ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g)
      ≤ ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) * J +
        (aux_decl_917 N q t : ℝ) * aux_decl_847 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t : ℝ) +
        (aux_decl_917 N q t : ℝ) * aux_decl_847 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (aux_sym_10538 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw aux_sym_5952

private theorem le_of_place_matrix_lem_2 {N q d t u : ℕ} (hN : 2 ≤ N) (aux_sym_1538 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_step_14247 : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (aux_sym_5952 : 0 ≤ J) (hI : PlaceMatrixNormStruct N q d t B h_step_14247 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {aux_sym_10153 : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F}
    {y' : auxDef_1885 N q (aux_decl_916 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F} {M : ℤ}
    (hF : PlaceMatrixNormStruct4 N q d t B T a y o J aux_sym_10153 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {aux_sym_4775 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : NormLogStruct2 N q d t u y o' J j₁ j₂ aux_sym_4775 M₀ a' cc gg s₀ t₀ h') (l : AuxNs4022 N q d (aux_decl_916 N t)) :
    aux_sym_349.aux_sym_2211 (matrixSumProdDef_2 B (auxDef_11288 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀ l) ≤
      sumDef_52 N q d t (placeDef_22 num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_31734 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ aux_sym_10538 N q d t := by exact_mod_cast aux_le_lem_10530 (q := q) (t := t) (by omega)
  push_cast at h_step_31734
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show aux_sym_349.aux_sym_2211 (y b i) ≤ 2 * J
    have h_step_21241 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.fld_1445 b i]
  · exact hI.fld_1202 ρ
  · show aux_sym_349.aux_sym_2211 (ε ρ * ∑ j, B (auxDef_11288 num h_step_14247 ρ) i j * y b j) ≤
      (2 * aux_sym_5748 N q d t + placeDef_22 num c ρ i + 1 / (2 * aux_sym_9509 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [eq_of_place_lem_23 hI.inj, eq_of_place_lem_72 hI.inj]
      exact hI.sum_fld_5 w i b
    · rw [hI.zero ρ hρ, zero_mul, aux_eq_zero_lem_513, eq_zero_of_place_lem_5 c hρ, add_zero]
      exact mul_nonneg (by positivity) aux_sym_5952
  · show aux_sym_349.aux_sym_2211 (ε ρ * θ) ≤
      (3 * aux_sym_5748 N q d t - (aux_sym_9521 N q t * ∑ i, placeDef_22 num c ρ i + N * aux_decl_901 N q) + 1 / (2 * aux_sym_9509 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [eq_of_place_lem_72 hI.inj]
      exact hI.fld_2060 w
    · rw [hI.zero ρ hρ, zero_mul, aux_eq_zero_lem_513]
      simp only [eq_zero_of_place_lem_5 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * aux_decl_901 N q : ℕ) : ℝ) ≤ aux_sym_5748 N q d t := by exact_mod_cast aux_le_lem_8731 (t := t) aux_sym_1538
      push_cast at hA
      have t0 := (aux_le_lem_3390 N q d t).1
      have h_step_37854 : (0 : ℝ) ≤ aux_sym_5748 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) aux_sym_5952
  · show aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ (aux_sym_10538 N q d t : ℝ) * J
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

private theorem det_le_of_matrix_lem_3 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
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

theorem aux_lem_1385 : auxDef_12828 := by
  intro aux_sym_2016 cN aux_sym_6792 aux_sym_10283 aux_sym_7634 h_step_14264 h_step_53254 h_step_12695 h_step_3066 N q d t u hN F _ _ hd B aux_sym_6395 T h_step_14247 aux_sym_5389 y hli c a J hc1 aux_sym_514
    aux_sym_10077 aux_sym_10464 h_step_48054 h_step_26621 hinf hfin hvol aux_sym_5952 ξ hξ h_step_44324 h_step_18890
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg (le_of_matrix_lem_15 B)
  have h_step_23650 : 1 ≤ matrixLogDef_2 B := by unfold matrixLogDef_2; linarith
  have h_step_12701 : Real.log (matrixISupDef_3 B) ≤ matrixLogDef_2 B - 1 := by unfold matrixLogDef_2; linarith
  have hY : aux_sym_2016 N q d t u + cN N q d t u + aux_sym_6792 N q d t u + 1 ≤ aux_decl_848 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    unfold aux_decl_848; exact Nat.le_mul_of_pos_left _ (by positivity)
  have aux_sym_6735 : 4 ≤ aux_decl_848 aux_sym_2016 cN aux_sym_6792 N q d t u := by
    unfold aux_decl_848
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ aux_decl_848 aux_sym_2016 cN aux_sym_6792 N q d t u → (k : ℝ) * matrixLogDef_2 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) aux_sym_5952
  have aux_sym_10873 : 4 ≤ J := by
    have h_step_14080 : (4 : ℝ) ≤ aux_decl_848 aux_sym_2016 cN aux_sym_6792 N q d t u := by exact_mod_cast aux_sym_6735
    nlinarith
  have h_step_35628 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := aux_sym_10283 N q d t u hN F hd B aux_sym_6395 h_step_14247 y hli c J hc1 aux_sym_514 hinf (hcF _ (by omega))
  obtain ⟨aux_sym_10153, y', A, M, hF⟩ :=
    aux_sym_7634 N q d t u hN F hd B aux_sym_6395 T aux_sym_5389 y hli a J aux_sym_10077 aux_sym_10464 h_step_48054 h_step_26621 hfin hI.fld_1445 (hcF _ (by omega))
  obtain ⟨j₁, j₂, aux_sym_4775, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_step_14264 N q d t u hN F hd B y hli J hI.fld_1445 (hcF _ (by omega)) ξ hξ h_step_44324 h_step_18890
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_6142 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_step_13041 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos aux_sym_6142.le hneg.le
    linarith [hP.h_pos]
  have h_step_7475 : aux_sym_17 M ≤ J := hF.fld_2186.trans (hcF _ (by omega))
  have h_step_48520 : aux_sym_17 M₀ ≤ J := hP.fld_147.trans (hcF _ (by omega))
  have hsize := le_of_place_matrix_lem_2 hN aux_sym_1538 h_step_35628 hI hF hP
  refine ⟨matrixSumProdDef_2 B (auxDef_11288 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀, auxDef_11288 num h_step_14247, M, M₀, aux_sym_4775, j₁, j₂,
    placeDef_22 num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      aux_sym_3044 := le_of_place_lem_97 num hc1 aux_sym_514
      hb := h_step_13041
      aux_sym_9365 := hP.aux_sym_9365
      aux_sym_9316 := hP.aux_sym_9316
      aux_sym_734 := ?_
      ne := ?_
      small := ?_ }
  · exact eval_eq_zero_of_matrix_finset_lem B (auxDef_11288 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀ M M₀ aux_sym_4775 j₁ j₂ hF.sum_fld_7 hF.finset_sum_fld
      hP.aux_sym_9384 hP.aux_sym_8888 hP.aux_sym_4609
  · intro x m
    refine aux_le_lem_2355 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (coeff_le_of_mvpoly_lem_23 _ m).trans ((le_of_matrix_lem_56 hN B (auxDef_11288 num h_step_14247) M M₀ aux_sym_4775 hP.aux_sym_9365 j₁ j₂ x).trans
      ((exp_log_le_of_matrix_lem_6 (by omega) B M M₀).trans (Real.exp_le_exp.2
        (aux_le_lem_7392 aux_sym_2016 cN aux_sym_6792 (by omega) h_step_23650 h_step_12701 hF.fld_2186 hP.fld_147))))
  · exact aux_le_lem_6100 hN aux_sym_1538 (le_of_place_lem_97 num hc1 aux_sym_514) h_step_13041 hP.h_le
  · have h_step_53081 : ∀ n : ℕ, n ≤ aux_decl_965 N q d t u → (n : ℝ) * J ≤ aux_decl_965 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_step_35628
    obtain ⟨hNB, -, h_step_33835, -, -, hwB, h_step_42554⟩ := aux_le_lem_8867 N q d t u
    have h_step_54001 : d * aux_sym_10538 N q d t ≤ aux_decl_965 N q d t u := by
      have := aux_le_lem_3876 N q d t u
      have h2 : d * aux_sym_10538 N q d t ≤ auxDef_8422 N q d t u * auxDef_8422 N q d t u := Nat.mul_le_mul h_step_33835 hwB
      have h3 : auxDef_8422 N q d t u * auxDef_8422 N q d t u ≤ auxDef_8422 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h_step_27621 : 2 * d * N ≤ aux_decl_965 N q d t u := by
      have := aux_le_lem_3876 N q d t u
      have h2 : d * N ≤ auxDef_8422 N q d t u * auxDef_8422 N q d t u := Nat.mul_le_mul h_step_33835 hNB
      have h3 : auxDef_8422 N q d t u * auxDef_8422 N q d t u ≤ auxDef_8422 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : matrixSumProdDef_2 B (auxDef_11288 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀ (auxDef_3843 0) =
          (∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g := rfl
      rw [hz]
      have hφ : aux_sym_349.aux_sym_2211 ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g) ≤ (aux_sym_10538 N q d t : ℝ) * J :=
        hsize (AuxNs4022.aux_decl_26)
      have h_step_43690 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.aux_sym_5824
      have hu0 : ∀ g, Algebra.norm ℤ (aux_sym_10153 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.aux_sym_436 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (aux_sym_10153 g) : ℤ) : ℝ) ^ sumDef_151 N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) : ℝ)| +
          ∑ g, (sumDef_151 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (aux_sym_10153 g) : ℝ)| ≤
          aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g)) := by
        refine le_trans (le_of_eq ?_) (log_le_lem_803 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h_step_43690)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_step_53254 N q d t u _ _ _ _ _ J hN aux_sym_1538 (by linarith) hvol hI.fld_345 hF.aux_sym_5421 hsum⟩
      calc aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g))
          ≤ d * aux_sym_349.aux_sym_2211 ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g) := (h_step_3066 d F hd _).1
        _ ≤ d * ((aux_sym_10538 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * aux_sym_10538 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_step_53081 _ h_step_54001
    | succ j =>
      have hz : matrixSumProdDef_2 B (auxDef_11288 num h_step_14247) y ε θ aux_sym_10153 y' A a' cc gg s₀ t₀ (auxDef_3843 (j + 1)) = cc := rfl
      rw [hz]
      have h_step_37600 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.fld_27
      refine ⟨?_, h_step_12695 N q d t u h' _ J hN aux_sym_1538 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_le_lem_803 _)) (j + 1) (by omega) hj⟩
      have h_step_44819 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_step_35628
      calc aux_sym_17 (Algebra.norm ℤ cc) ≤ d * aux_sym_349.aux_sym_2211 cc := (h_step_3066 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.fld_836.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_step_53081 _ h_step_27621
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.fld_2721) hP.fld_1589) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.aux_sym_5824
    · exact Algebra.norm_ne_zero_iff.2 hP.fld_1928
    · exact Algebra.norm_ne_zero_iff.2 hP.fld_27
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (aux_sym_6395 f)
  · show aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ aux_decl_965 N q d t u * J
    have h1 := aux_le_lem_3195 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := aux_le_lem_3195 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := aux_le_lem_3195 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := aux_le_lem_3195 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := aux_le_lem_3195 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ)) (Algebra.norm ℤ gg)
    have aux_sym_10106 := sum_prod_le_of_finset_lem_13 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h_step_44819 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
    obtain ⟨-, -, t2⟩ := aux_le_lem_3390 N q d t
    have aux_sym_8407 : aux_sym_17 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ)) ≤
        d * ((2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 1 + 2 * aux_sym_5748 N q d t) * J) := by
      refine (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.sum_fld_3.trans ?_) aux_sym_6653)
      refine mul_le_mul_of_nonneg_right ?_ h_step_35628
      nlinarith
    have aux_sym_6691 : aux_sym_17 (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.fld_1745 aux_sym_6653)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have aux_sym_5404 : aux_sym_17 (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.fld_836.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_step_35628)) aux_sym_6653)
    have h_step_3617 : Real.log (matrixISupDef_3 B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have aux_sym_4226 : ∑ f, aux_sym_17 (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, aux_sym_17 (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (h_step_3066 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((det_le_of_matrix_lem_3 B f).trans (by
                have := mul_le_mul_of_nonneg_left h_step_3617 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) aux_sym_6653)
        _ = _ := by simp
    have h_step_11496 : (d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 1 + 2 * aux_sym_5748 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ aux_decl_965 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (aux_le_lem_10015 N q d t u)
      have e : ((d * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 1 + 2 * aux_sym_5748 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + 1 + 2 * aux_sym_5748 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right h_step_11496 h_step_35628
    linarith only [h1, h2, h3, h4, h5, aux_sym_10106, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_4226, h_step_7475, h_step_48520, e1, e2]

end aux_sym_5167.AuxNs191.AuxNs380
