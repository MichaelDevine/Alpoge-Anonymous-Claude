import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open Function

namespace AuxNs2602

section Extend
variable {A : AuxStruct6} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem nnreal_sum_eq_lem_5 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem aux_eq_lem_11282 {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    aux_decl_156 σ' n κ (Prod.map f id p) (Prod.map f id q) = aux_decl_156 σ n κ p q := by
  simp only [aux_decl_156, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem nnreal_sum_lem_4 (S : AuxNs218 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    aux_decl_973 S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, aux_decl_156 σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold aux_decl_973
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact nnreal_sum_eq_lem_5 hF w _

theorem eq_of_nnreal_lem_491 (S : AuxNs218 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S (Function.extend (Prod.map f id) w 0) 0 = aux_sym_1573 S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [aux_sym_1573, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [nnreal_sum_lem_4 S hf]
  unfold aux_decl_973
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := nnreal_sum_eq_lem_5 hF w fun y => aux_decl_156 σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (aux_decl_156 σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [aux_eq_lem_11282 hf]
  ring

end Extend

section AuxNs6593
variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_eq_of_nnreal_lem_23 (K : aux_sym_190 A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.aux_decl_372 z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold aux_sym_190.aux_decl_372 AuxNs1028.aux_sym_127
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem aux_le_lem_2228 {K : aux_sym_190 A n} (hK : K.AuxNs2514) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (h_step_18726 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.fld_2906
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.aux_sym_10288.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.aux_lt_lem_1298.le
  exact mul_le_mul h1 hz h_step_18726 (mul_nonneg hK.aux_lt_lem_1298.le (by positivity))

theorem aux_sym_5917 {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.AuxNs2514) (R : AuxNs2081 K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : aux_sym_788 dep → ℝ≥0) (p : AuxStruct196 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * aux_decl_53 K dep (aux_sym_363 K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id p) y * (aux_decl_275 K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.fld_2906
  have aux_sym_5952 := hK.aux_lt_lem_956.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg aux_sym_5952 (hK.aux_lt_lem_883 12).le
  have h_step_14821 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left aux_sym_5952 (hK.aux_lt_lem_883 12) (hK.aux_le_lem_42 (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left aux_sym_5952 (hK.aux_lt_lem_883 13) (hK.aux_le_lem_42 (by norm_num))
  have h_step_6812 : 0 ≤ ℓ := by linarith
  have h_step_54910 : 0 ≤ ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id p) y * (aux_decl_275 K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (aux_decl_275 K dep τ y).2
    unfold aux_decl_156
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.aux_sym_788.aux_decl_404 β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have h_step_30850 : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.aux_le_lem_7795
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * aux_decl_53 K dep (aux_sym_363 K dep τ (β, b)) ≤
      ℓ * ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id ((β, b), j)) y * (aux_decl_275 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ
            (Prod.map (aux_sym_363 K dep τ) id ((β, b), j)) y * (aux_decl_275 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc h_step_30850
      _ = _ := by ring
  cases b with
  | true =>
    have h_step_37400 : aux_decl_53 K dep (aux_sym_363 K dep τ (β, true)) = K.aux_sym_10236 := rfl
    rw [h_step_37400]
    have hz : K.aux_sym_10236 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.aux_sym_9445.2.2.1
      have := hK.aux_sym_9445.2.1
      linarith
    have := aux_le_lem_2228 hK hm0 hm (zero_le_one.trans hK.aux_sym_9445.1) hz
    have := mul_nonneg h_step_6812 h_step_54910
    linarith
  | false =>
    have h_step_12771 := R.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)
    have aux_sym_2965 : aux_decl_53 K dep (aux_sym_363 K dep τ (β, false)) = K.aux_sym_1296 + (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * K.L :=
      R.fld_2521 β _ h_step_12771.2.1
    rw [aux_sym_2965]
    set r : ℝ := (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have h_step_12338 : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id ((β, false), j)) y * (aux_decl_275 K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => aux_decl_156 (aux_sym_6119 K dep) n K.S.κ
        (Prod.map (aux_sym_363 K dep τ) id ((β, false), j)) y * (aux_decl_275 K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (aux_decl_275 K dep τ y).2
          unfold aux_decl_156
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (aux_sym_363 K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.fld_22, aux_decl_156, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, aux_sym_6278, hj, hr]
      push_cast
      ring
    have h_step_2691 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id ((β, false), j)) y * (aux_decl_275 K dep τ y : ℝ) :=
      mul_le_mul hℓ h_step_12338 (mul_nonneg (mul_nonneg hm0 hκ) hr0) h_step_6812
    have h_step_18726 : 0 ≤ K.aux_sym_1296 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.aux_sym_9445.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.aux_sym_9445.2.2.2.2.2) (Nat.cast_nonneg _)
      have := hK.aux_sym_9445.1
      have := mul_nonneg hr0 (div_nonneg aux_sym_5952 (hK.aux_lt_lem_883 60).le)
      linarith
    have hz : K.aux_sym_1296 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.aux_sym_9445.2.2.2.2.1
      have aux_sym_4352 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast h_step_12771.2.1
        have := hK.aux_le_lem_73 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right aux_sym_4352 (div_nonneg aux_sym_5952 (hK.aux_lt_lem_883 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.aux_lem_21413 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.aux_le_lem_17 aux_sym_5952 (by norm_num)
      linarith
    have hc := aux_le_lem_2228 hK hm0 hm h_step_18726 hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.aux_sym_1296 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.aux_sym_1296 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end AuxNs6593

end AuxNs2602

open AuxNs2602 in
theorem aux_lem_8186 : auxDef_5493 := by
  intro _ h_step_47733 h_step_52251 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := h_step_47733 K dep τ hK hS
  have hG := (h_step_52251 K dep τ hK hS).nnreal_fld_5 N s t hst
  have hF : Injective (Prod.map (aux_sym_363 K dep τ) (id : Fin n → Fin n)) := R.aux_sym_11033.prodMap injective_id
  refine ⟨Function.extend (Prod.map (aux_sym_363 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [eq_of_nnreal_lem_491 K.S R.aux_sym_11033]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.aux_lt_lem_1298 hK.aux_sym_9855
    nlinarith
  · rw [nnreal_sum_lem_4 K.S R.aux_sym_11033]
    have hκ := K.S.fld_2906
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.aux_lt_lem_1298.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 12).le))
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.aux_decl_372 (aux_decl_53 K dep ∘ aux_sym_363 K dep τ) (G.wt dep s t) =
        ∑ p : AuxStruct196 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * aux_decl_53 K dep (aux_sym_363 K dep τ p.1))) := by
      rw [sum_eq_of_nnreal_lem_23, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : AuxStruct196 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id p) y * (aux_decl_275 K dep τ y : ℝ) =
        ∑ p : AuxStruct196 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id p) y * (aux_decl_275 K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (aux_sym_5917 hK R hℓ s t p) aux_sym_6804
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : AuxStruct196 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.aux_sym_5656 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : AuxStruct196 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg aux_sym_6804 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.aux_sym_5656 10 * K.lam * K.J) := by
            rw [hK.aux_lem_21413 K.J (a := 2) (i := 10) (j := 12) rfl, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
            ring
    rw [mul_sub, h1, h2]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
