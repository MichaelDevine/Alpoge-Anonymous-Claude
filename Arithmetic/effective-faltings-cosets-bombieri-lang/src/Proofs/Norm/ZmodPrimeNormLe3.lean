module

public import Proofs.Metric.AlgHomZmodPrimeInjective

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
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.aux_sym_10549 E (P x) _ hE]
    linarith [aux_lem_27896 h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem card_le_of_finset_lem_60 (aux_sym_8036 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, aux_sym_10411 α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * aux_sym_198 η b w ≤ aux_sym_10020.aux_sym_6129 (aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) w) s) (𝒥.comb (aux_sym_215 E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (aux_sym_215 E α γ t) b = 𝒥.comb E b := fun t =>
    eq_of_zmod_lem_101 hE aux_sym_8036 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (sum_le_of_zmod_finset_lem T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, aux_sym_6209 𝒥 (aux_lem_14401 hE aux_sym_8036 v), eq_of_nnreal_lem_267]

theorem aux_lem_29263 (aux_sym_8036 : α ≠ γ) (hK : 𝒥.zmodDistNnrealDef_4) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, aux_sym_10411 α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := aux_decl_235 T (fun v => 𝒥.comb (aux_sym_215 E α γ v) w) s
    T.card * aux_sym_198 η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * aux_sym_197 η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L) / p) ≤
      aux_sym_10020.aux_sym_6129 h (𝒥.comb (aux_sym_215 E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2
  have parts : ∀ x, T.card * aux_sym_198 η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * aux_sym_197 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + aux_sym_10020.aux_sym_2804 h * L) / p ≤ aux_sym_10020.aux_sym_6129 h (𝒥.comb (aux_sym_215 E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have aux_sym_5108 : ∀ l m, aux_sym_10411 α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [aux_eq_lem_9647, hb, sum_eq_of_nnreal_finset_lem_2, P, eq_of_nnreal_lem_432, aux_eq_lem_1832 aux_sym_8036, zero_add]
    have := of_zmod_nnreal_lem_29 𝒥 hE aux_sym_8036 hK hη aux_sym_600 x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [aux_sym_5108]; positivity)
      (by
        rw [aux_sym_5108]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : aux_sym_198 η w w = aux_sym_198 η b w + ∑ x, aux_sym_198 η (P x) w := by
    nth_rw 1 [hw]
    rw [eq_of_nnreal_lem_235, sum_eq_of_nnreal_finset_lem_18]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * aux_sym_197 η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * aux_sym_197 η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have aux_sym_5369 := sum_le_of_nnreal_finset_lem_3 𝒥 (aux_lem_14401 hE aux_sym_8036 s) Finset.univ b P h
  rw [← hw] at aux_sym_5369
  have := card_le_of_finset_lem_60 𝒥 hE aux_sym_8036 hb w T s
  rw [norm, mul_add]
  linarith

theorem card_sum_le_of_nnreal_lem_2 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : aux_sym_10020.aux_sym_2804 (𝒥.comb E (aux_sym_10485 η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (sum_le_of_nnreal_lem_4 𝒥 hE (aux_le_lem_9053 hη aux_sym_600) (aux_le_lem_10055 hη aux_sym_600) _).trans ?_
  gcongr
  have aux_sym_8493 : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (aux_sym_8545 hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left aux_sym_8493 (by positivity))
  simp only [Fintype.sum_prod_type, aux_sym_10485, NNReal.coe_mul, aux_eq_lem_2104 aux_sym_600 fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem card_le_lem_135 (hη : 0 < η) (aux_sym_600 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ aux_sym_231 η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (aux_sym_10720 aux_sym_600 (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (aux_sym_8545 hη (hl x hx).1).trans (hl x hx).2

theorem aux_le_lem_2929 {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_step_49257 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end aux_sym_4249.AuxNs1028.AuxNs4032
