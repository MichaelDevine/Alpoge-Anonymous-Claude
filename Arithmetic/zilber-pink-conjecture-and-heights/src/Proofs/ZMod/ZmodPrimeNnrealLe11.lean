module

public import Proofs.Metric.AlgHomZmodPrimeInjective2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4032
open aux_sym_10020 aux_sym_1256 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω δ => E δ ω)
include hE

theorem sum_le_of_nnreal_finset_lem_3 {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    aux_sym_10020.aux_sym_6129 h (𝒥.comb E b) + ∑ x ∈ S, aux_sym_10020.aux_sym_6129 h (𝒥.comb E (P x)) ≤
      aux_sym_10020.aux_sym_6129 h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction generalizing b with
  | empty => simp
  | cons i S hi ih =>
    have step := aux_sym_10020.aux_lem_27896 h (𝒥.comb E b) (𝒥.comb E (P i))
    rw [← 𝒥.aux_sym_10549 E _ _ hE] at step
    have := ih (b + P i)
    rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc b]
    linarith

theorem card_le_of_finset_lem_60 (aux_sym_8036 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, aux_sym_10411 α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * aux_sym_198 η b w ≤ aux_sym_10020.aux_sym_6129 (aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) w) s) (𝒥.comb (aux_sym_215 E α γ s) b) := by
  have hle : ∀ l m, aux_sym_5807 (fun j => b (α, l, j)) m ≤ aux_sym_5807 (fun j => b (γ, l, j)) m := fun l m => by
    have e := hb l m
    rw [aux_sym_10411, sub_eq_zero] at e
    exact NNReal.coe_le_coe.1 e.le
  have key : ∀ t, aux_sym_10020.aux_sym_6129 (𝒥.comb (aux_sym_215 E α γ t) w) (𝒥.comb (aux_sym_215 E α γ s) b) = aux_sym_198 η b w :=
    fun t => by
      rw [eq_of_zmod_lem_101 hE aux_sym_8036 𝒥 s hle, ← eq_of_zmod_lem_101 hE aux_sym_8036 𝒥 t hle,
        aux_sym_6209 𝒥 (aux_lem_14401 hE aux_sym_8036 t), eq_of_nnreal_lem_267]
  refine le_trans (le_of_eq ?_) (sum_le_of_zmod_finset_lem T _ s _)
  simp only [key, Finset.sum_const, nsmul_eq_mul]

theorem aux_lem_29263 (aux_sym_8036 : α ≠ γ) (hK : 𝒥.zmodDistNnrealDef_4) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, aux_sym_10411 α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) w) s
    T.card * aux_sym_198 η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * aux_sym_197 η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L) / p) ≤
      aux_sym_10020.aux_sym_6129 h (𝒥.comb (aux_sym_215 E α γ s) w) := by
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Λ × Fin n → σ × Λ × Fin n → ℝ≥0,
      P = fun x => c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2 := ⟨_, rfl⟩
  have hw' : w = b + ∑ x, P x := by rw [hw, hP]
  have part : ∀ x : Λ × Fin n,
      (T.card : ℝ) * aux_sym_198 η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * aux_sym_197 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 +
        aux_sym_10020.aux_sym_2804 (aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) w) s) * L) / p ≤
      aux_sym_10020.aux_sym_6129 (aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) w) s) (𝒥.comb (aux_sym_215 E α γ s) (P x)) := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R, R = b + ∑ y ∈ Finset.univ.erase x, P y := ⟨_, rfl⟩
    have split : c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2 + R = w := by
      rw [hw', hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hP]
      abel
    have aux_sym_533 : ∀ l m, aux_sym_10411 α γ R l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [hR, hP, aux_eq_lem_9647, sum_eq_of_nnreal_finset_lem_2, eq_of_nnreal_lem_432, aux_eq_lem_1832 aux_sym_8036, hb, zero_add]
    have pb := of_zmod_nnreal_lem_29 𝒥 hE aux_sym_8036 hK hη aux_sym_600 x.1 x.2 (hl x.1 x.1.2) (hc x.2) (R := R)
      (fun l m => by rw [aux_sym_533]; exact Finset.sum_nonneg fun y _ => by positivity)
      (by
        rw [aux_sym_533]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hc0 : ¬ (x.1 = y.1 ∧ (x.2 : ℕ) = y.2) := fun e =>
          hyx (Prod.ext e.1.symm (Fin.ext e.2.symm))
        simp only [hc0, ↓reduceIte, mul_zero]) hT s
    dsimp only at pb
    rw [split] at pb
    have hPx : P x = c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2 := by rw [hP]
    rw [hPx, eq_of_nnreal_lem_440, eq_of_nnreal_lem_440]
    rw [eq_of_nnreal_lem_440, eq_of_nnreal_lem_440] at pb
    linarith
  have parts := sum_le_of_nnreal_finset_lem_3 𝒥 (aux_lem_14401 hE aux_sym_8036 s) Finset.univ b P
    (aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) w) s)
  rw [← hw'] at parts
  have aux_sym_2745 := card_le_of_finset_lem_60 𝒥 hE aux_sym_8036 hb w T s
  have tot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => part x
  have aux_sym_7538 : aux_sym_198 η (b + ∑ x, P x) w = aux_sym_198 η b w + ∑ x, aux_sym_198 η (P x) w := by
    rw [eq_of_nnreal_lem_235, sum_eq_of_nnreal_finset_lem_18]
  rw [← hw'] at aux_sym_7538
  have cs : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * aux_sym_197 η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * aux_sym_197 η) := by
    rw [← Finset.sum_coe_sort Λ, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cs, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul] at tot
  rw [aux_sym_7538, mul_add]
  push_cast at tot ⊢
  linarith

theorem card_sum_le_of_nnreal_lem_2 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : aux_sym_10020.aux_sym_2804 (𝒥.comb E (aux_sym_10485 η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (sum_le_of_nnreal_lem_4 𝒥 hE (aux_le_lem_9053 hη aux_sym_600) (aux_le_lem_10055 hη aux_sym_600) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlo : ∀ l : Λ, ((lo η l).toNNReal : ℝ) ≤ L := fun l => by
    rw [aux_eq_lem_2104 aux_sym_600 (fun x hx => (hl x hx).1)]
    exact (aux_sym_8545 hη (hl l l.2).1).trans (hl l l.2).2
  calc ∑ q, (aux_sym_10485 η Λ a q : ℝ) ≤ ∑ q : σ × Λ × Fin n, (a (q.1, q.2.2) : ℝ) * L :=
        Finset.sum_le_sum fun q _ => by
          simp only [aux_sym_10485, NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hlo q.2.1) (a _).2
    _ = (∑ q, (a q : ℝ)) * (Λ.card * L) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

omit hE

theorem card_le_lem_135 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ L) :
    0 ≤ Λ.card * L := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((aux_sym_10720 aux_sym_600 (hl x hx).1).le.trans ((aux_sym_8545 hη (hl x hx).1).trans (hl x hx).2))

theorem aux_le_lem_2929 {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_step_49257 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : 0 ≤ L := by
    by_contra hL
    nlinarith
  have h1 : H * L ≤ k * (n * (S * (m * L))) * L := mul_le_mul_of_nonneg_right hH hL
  rw [← mul_div_assoc]
  gcongr ?_ / _
  have key : 0 ≤ (2 * n * k * L ^ 2 : ℝ) * ((2 + 2 * n) * (m ^ 2 + m + 1) + n * S * (2 * m + 1)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hS) (by positivity)))
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hmn]

end aux_sym_4249.AuxNs1028.AuxNs4032
