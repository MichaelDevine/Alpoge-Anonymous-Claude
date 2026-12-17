module
public import Proofs.Measure.MeasureIntegralZmodDefs
import Proofs.Measure.MeasureZmodDistLe57
import Proofs.Prime.PrimeLogFinsetLe15
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace MeasureZmodNs64

theorem log_sum_le_lem_4 {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ ∑ P ∈ finsetDef_75 x (4 * x), Real.log P := by
  classical
  have hmem : ∀ P : Nat.Primes, P ∈ finsetDef_75 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primeFinsetDef_14 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primeFinsetDef_14 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : ∑ P ∈ finsetDef_75 x (4 * x), Real.log P =
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  rw [heq]
  exact aux_sym_9833.PrimeLogNs3.prime_log_le_lem_18 hx

theorem aux_le_lem_59 {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (hP : P ∈ finsetDef_75 x y) : (P : ℝ) ≤ y := by
  have h1 : P ∈ primeFinsetDef_14 y := (Finset.mem_filter.mp hP).1
  have h2 : (P : ℕ) < ⌊y⌋₊ + 1 :=
    Finset.mem_range.mp ((Finset.mem_subtype (p := Nat.Prime) (a := P)).mp h1)
  have h3 : (P : ℕ) ≤ ⌊y⌋₊ := by omega
  have h4 : ((P : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h3
  exact h4.trans (Nat.floor_le hy)

theorem log_sum_le_of_finset_lem_9 {Ps : Finset Nat.Primes} (f : Nat.Primes → ℝ) (X Y : ℝ)
    (hL : 0 < ∑ P ∈ Ps, Real.log P)
    (h : -X - (∑ P ∈ Ps, Real.log P) * Y ≤ ∑ P ∈ Ps, Real.log P * f P) :
    ∃ P ∈ Ps, -X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y ≤ f P := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have hne' : Ps.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
    · rw [h0, Finset.sum_empty] at hL
      exact absurd hL (lt_irrefl 0)
    · exact h0
  have hlt : ∑ P ∈ Ps, Real.log P * f P <
      ∑ P ∈ Ps, Real.log P * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) :=
    Finset.sum_lt_sum_of_nonempty hne' fun P hP =>
      mul_lt_mul_of_pos_left (aux_sym_8036 P hP) (Real.log_pos (by exact_mod_cast P.2.one_lt))
  rw [← Finset.sum_mul] at hlt
  have hinv := mul_inv_cancel₀ hL.ne'
  have e : (∑ P ∈ Ps, Real.log P) * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) =
      -X - (∑ P ∈ Ps, Real.log P) * Y := by
    linear_combination (-X) * hinv
  linarith

theorem of_zmod_nnreal_lem_84 (w : AuxNs1686) {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (N : ℕ) (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1))
    (hX : AuxNs2909 fun ω k => X k ω) (g : auxDef_4947) :
    w.auxDef_10495 P (w.zmodNnrealDef_11 N J fun k => aux_decl_574 g (X k)) (w.aux_decl_8 N t Ω P A fun k => aux_decl_574 g (X k)) =
      w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N t Ω P A X) := by
  have hU : ∀ k, AuxNs2909 (X k) := ((aux_iff_lem_1763 (E := X)).mp hX).1
  have h_step_20499 : w.zmodNnrealDef_11 N J (fun k => aux_decl_574 g (X k)) = g • w.zmodNnrealDef_11 N J X := by
    unfold AuxNs1686.zmodNnrealDef_11 AuxNs1686.nnrealFinsetDef
    rw [eq_of_finset_lem_52]
    refine congrArg (aux_sym_4518 Finset.univ) (funext fun k => ?_)
    exact ((J k.1).eqv g (X k) (hU k)).symm
  have h_step_7366 : w.aux_decl_8 N t Ω P A (fun k => aux_decl_574 g (X k)) = g • w.aux_decl_8 N t Ω P A X := by
    unfold AuxNs1686.aux_decl_8
    rw [eq_of_finset_lem_52]
    refine congrArg (aux_sym_4518 _) (funext fun k => ?_)
    have hl : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) :=
      Loc.comp (hU k).1 (fun v : ZMod (q k.1) => ((v.val : ZMod (P : ℕ)), v.val / Ω k.1))
    rw [smul_comm g t.toNNReal, aux_sym_7913 g hl]
    rfl
  have e1 := w.A.aux_eq_lem_8588 P g (w.aux_decl_8 N t Ω P A X) (w.zmodNnrealDef_11 N J X) ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N t Ω P A X))
  unfold AuxNs1686.auxDef_10495
  rw [h_step_20499, h_step_7366, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, e1.1, e1.2]

end MeasureZmodNs64

theorem log_sum_le_of_finset_lem_44 {T : ℝ} (hT : 4 * 10 ^ 6 ≤ T) (E : Finset Nat.Primes)
    (hE : (E.card : ℝ) * Real.log T ≤ T / 8) :
    T / 8 ≤ ∑ P ∈ finsetDef_75 (T / 4) T \ E, Real.log P := by
  classical
  have hx : (10 : ℝ) ^ 6 ≤ T / 4 := by linarith
  have h_step_42243 := MeasureZmodNs64.log_sum_le_lem_4 hx
  rw [show 4 * (T / 4) = T by ring] at h_step_42243
  have aux_sym_4786 : 0 ≤ T := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (finsetDef_75 (T / 4) T) (fun P => P ∈ E)
    fun P : Nat.Primes => Real.log P
  have aux_sym_7472 : ∑ P ∈ (finsetDef_75 (T / 4) T).filter (fun P => P ∈ E), Real.log P ≤ (E.card : ℝ) * Real.log T := by
    calc ∑ P ∈ (finsetDef_75 (T / 4) T).filter (fun P => P ∈ E), Real.log P
        ≤ ∑ P ∈ (finsetDef_75 (T / 4) T).filter (fun P => P ∈ E), Real.log T :=
          Finset.sum_le_sum fun P hP => Real.log_le_log (by exact_mod_cast P.2.pos)
            (MeasureZmodNs64.aux_le_lem_59 aux_sym_4786 (Finset.mem_filter.mp hP).1)
      _ = (((finsetDef_75 (T / 4) T).filter (fun P => P ∈ E)).card : ℝ) * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          exact_mod_cast Finset.card_le_card fun P hP => (Finset.mem_filter.mp hP).2
  rw [Finset.sdiff_eq_filter]
  linarith

theorem zmod_log_le_lem_11 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      Ps ⊆ finsetDef_75 (sc.T / 4) sc.T → sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P →
    ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
      N * ∑ α ∈ A, integralNnrealFinsetDef_5 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
        w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) := by
  obtain ⟨c₂, c₀, h_step_21305⟩ := zmod_exp_le_lem_5 hH
  refine ⟨max c₀ (c₂ + 3), ?_⟩
  intro c' hc' w hI sc g S z hM σ hσ h_step_15412 N a q Ω hq hF J A Ps hPs h_step_42243
  have hc0 : c₀ ≤ c' := le_trans (le_max_left _ _) hc'
  have aux_sym_514 : c₂ + 3 ≤ c' := le_trans (le_max_right _ _) hc'
  have hz : (100 : ℝ) ≤ z := hM.fld_935
  have hS : (100 : ℝ) ≤ S := hz.trans hM.aux_sym_7790
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hβ : 0 < g.β := g.fld_2271
  have h_step_9285 : S ^ c₂ * S ^ 3 ≤ sc.T := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hS1 aux_sym_514).trans hM.fld_767
  have aux_sym_2979 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h3 : S ^ 3 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    have h_step_40367 : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS 3
    have e : (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
    linarith [hM.fld_767]
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_14704 : 0 < ∑ P ∈ Ps, Real.log P := by linarith
  by_cases hex : ∃ X₀ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 fun ω k => X₀ k ω
  swap
  · push_neg at hex
    obtain ⟨P, hP⟩ : Ps.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
      · rw [h0, Finset.sum_empty] at h_step_14704
        exact absurd h_step_14704 (lt_irrefl 0)
      · exact h0
    exact ⟨P, hP, fun X hX => absurd hX (hex X)⟩
  obtain ⟨X₀, h_step_36059⟩ := hex
  have hrange : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T := by
    intro P hP
    have hmem := hPs hP
    have h1 : sc.T / 4 ≤ (P : ℝ) := (Finset.mem_filter.mp hmem).2
    have h2 := MeasureZmodNs64.aux_le_lem_59 h_step_41466.le hmem
    have h3 := hM.aux_sym_4968
    constructor <;> linarith
  have hl := h_step_21305 c' hc0 w hI sc g S z hM σ N a q Ω hF J A Ps hrange X₀ h_step_36059
  obtain ⟨aux_sym_3528, hMr⟩ : ∃ aux_sym_3528 : ℝ, aux_sym_3528 = ((Fintype.card σ * N : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMr] at hl ⊢
  obtain ⟨P, hP, h_step_1237⟩ := MeasureZmodNs64.log_sum_le_of_finset_lem_9 (Ps := Ps)
    (fun P => w.auxDef_10495 P (w.zmodNnrealDef_11 N J X₀) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X₀) -
      N * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2))
    (2 * aux_sym_3528 * g.β * S ^ c₂) (aux_sym_3528 * g.β / S ^ 3) h_step_14704 (by refine le_trans (le_of_eq ?_) hl; ring)
  refine ⟨P, hP, fun X hX => ?_⟩
  obtain ⟨gg, hgg⟩ := AuxNs2909.conj h_step_36059 hX
  have h_step_29448 : X = fun k => aux_decl_574 gg (X₀ k) := by
    funext k ω
    exact (congrFun (congrFun hgg ω) k).symm
  subst h_step_29448
  rw [MeasureZmodNs64.of_zmod_nnreal_lem_84 w N J (expDef_80 sc g) Ω P A X₀ h_step_36059 gg]
  have hu : 0 ≤ aux_sym_3528 * g.β := mul_nonneg (by rw [hMr]; positivity) hβ.le
  have hA : S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ ≤ 8 / S ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_step_14704 (by positivity)]
    linarith
  have h_step_16774 : 17 / S ^ 3 ≤ 1 / z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h_step_3067 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hM.aux_sym_7790 2
    have hS2 : 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
    have e : S * S ^ 2 = S ^ 3 := by ring
    nlinarith [sq_nonneg z]
  have e1 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
  have e2 := mul_le_mul_of_nonneg_left h_step_16774 hu
  have hneg : 2 * aux_sym_3528 * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ + aux_sym_3528 * g.β / S ^ 3 ≤ aux_sym_3528 * g.β / z ^ 2 := by
    have r1 : 2 * aux_sym_3528 * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ =
        2 * (aux_sym_3528 * g.β) * (S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹) := by ring
    have r2 : 2 * (aux_sym_3528 * g.β) * (8 / S ^ 3) + aux_sym_3528 * g.β / S ^ 3 = aux_sym_3528 * g.β * (17 / S ^ 3) := by ring
    have aux_sym_1252 : aux_sym_3528 * g.β / z ^ 2 = aux_sym_3528 * g.β * (1 / z ^ 2) := by ring
    rw [r1, aux_sym_1252]
    linarith
  have hsum : (N : ℝ) * ∑ α ∈ A, (integralNnrealFinsetDef_5 sc.n (a α) - g.β / z ^ 2) =
      N * ∑ α ∈ A, integralNnrealFinsetDef_5 sc.n (a α) - N * ((A.card : ℝ) * (g.β / z ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ aux_sym_3528 * g.β / z ^ 2 := by
    have hc : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    have hqz : 0 ≤ g.β / z ^ 2 := div_nonneg hβ.le (sq_nonneg z)
    calc (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ N * ((Fintype.card σ : ℝ) * (g.β / z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hqz) (Nat.cast_nonneg N)
      _ = aux_sym_3528 * g.β / z ^ 2 := by
          rw [hMr]
          push_cast
          ring
  have aux_sym_7858 : 2 * aux_sym_3528 * g.β / z ^ 2 = 2 * (aux_sym_3528 * g.β / z ^ 2) := by ring
  rw [aux_sym_7858]
  linarith

end aux_sym_10207
