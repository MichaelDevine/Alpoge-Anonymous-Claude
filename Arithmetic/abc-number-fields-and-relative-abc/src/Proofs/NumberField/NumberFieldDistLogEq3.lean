import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14

section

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

theorem nnreal_sum_lem_4 (S : AuxNs218 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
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

theorem aux_le_lem_2228 {K : aux_sym_190 A n} (hK : K.AuxNs2514) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (h_step_18726 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.fld_2906
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.aux_sym_10288.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.aux_lt_lem_1298.le
  exact mul_le_mul h1 hz h_step_18726 (mul_nonneg hK.aux_lt_lem_1298.le (by positivity))

theorem aux_sym_5917 {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.AuxNs2514)
    (R : AuxNs2081 K dep τ) {ℓ : ℝ}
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
  have h_step_54910 : 0 ≤ ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id p) y *
      (aux_decl_275 K dep τ y : ℝ) := by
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
      ℓ * ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id ((β, b), j)) y *
          (aux_decl_275 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ
            (Prod.map (aux_sym_363 K dep τ) id ((β, b), j)) y * (aux_decl_275 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc h_step_30850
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
        ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id ((β, false), j)) y *
            (aux_decl_275 K dep τ y : ℝ) := by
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
        ℓ * ∑ y, aux_decl_156 (aux_sym_6119 K dep) n K.S.κ (Prod.map (aux_sym_363 K dep τ) id ((β, false), j)) y *
            (aux_decl_275 K dep τ y : ℝ) :=
      mul_le_mul hℓ h_step_12338 (mul_nonneg (mul_nonneg hm0 hκ) hr0) h_step_6812
    have h_step_18726 : 0 ≤ K.aux_sym_1296 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.aux_sym_9445.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.aux_sym_9445.2.2.2.2.2)
          (Nat.cast_nonneg _)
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
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.aux_lem_21413 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.aux_le_lem_17 aux_sym_5952 (by norm_num)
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
  have hF : Injective (Prod.map (aux_sym_363 K dep τ) (id : Fin n → Fin n)) :=
      R.aux_sym_11033.prodMap injective_id
  refine ⟨Function.extend (Prod.map (aux_sym_363 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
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
        ∑ p : AuxStruct196 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * aux_decl_53 K dep (aux_sym_363 K dep τ p.1))) := by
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
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg aux_sym_6804 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.aux_sym_5656 10 * K.lam * K.J) := by
            rw [hK.aux_lem_21413 K.J (a := 2) (i := 10) (j := 12) rfl, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
            ring
    rw [mul_sub, h1, h2]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_eq_lem_1875 {L : Type*} [aux_sym_7861 L] (u w : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ w.aux_sym_2728 = (u ⊞₂ w).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433,
    aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem aux_le_lem_8190 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have aux_sym_989 : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem aux_lem_16375 : auxDef_3677 := by
  intro aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7655 aux_sym_4745 A n ι _ _ K dep τ hK hS R q m hg ω hω aux_sym_446 x hx
  have hR := aux_sym_9492 K dep τ hK hS
  have hG := aux_sym_5956 K dep τ hK hS
  have L := aux_sym_9045 K hK R.F (K.aux_sym_6674 (AuxStruct196 dep))
  have aux_sym_425 : K.S.AuxStruct302 R.F ((10 : ℕ) * K.π) :=
    ((aux_sym_7655 K hK).2 R.F (aux_decl_53 K dep ∘ aux_sym_363 K dep τ) R.fld_1525 hR.card.2.2).1
      (fun α => (hR.size (aux_sym_363 K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.aux_sym_8586 R.F (K.aux_sym_6674 (AuxStruct196 dep)) (aux_sym_5344 K dep τ ω) (R.Θ ω) (K.aux_sym_5656 60) 100 1 := R.fld_2 ω
  have h_step_14239 := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have h_step_7347 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.aux_le_lem_7539 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.aux_le_lem_971 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have h_step_43820 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.aux_le_lem_7539 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.fld_374 (Nat.le_self_pow (by norm_num) _))
  have h_step_5787 := aux_sym_4745 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ aux_sym_425 hΘ h_step_14239 (by norm_num) (by norm_num) h_step_7347
  have aux_sym_3501 := aux_sym_4745 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ aux_sym_425 hx hx (by norm_num) (by norm_num) h_step_43820
  have h_step_12166 := aux_sym_4745 K hK R.F _ _ _ _ _ _ _ 100 100 _ _ aux_sym_425 hΘ hΘ (by norm_num) (by norm_num) q0
  have h_step_39489 : ∀ β : aux_sym_788 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.aux_sym_788.aux_sym_73 β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.aux_sym_788.aux_sym_73 β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have aux_sym_10449 := (hG.nnreal_fld_5 1 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) h_step_39489).1
  simp only [Nat.cast_one, one_smul, one_mul] at aux_sym_10449
  have h_step_18247 := hG.nnreal_fld_3 ω hω
  have h_step_26528 := hG.fld_201 ω
  have hQ := hK.aux_le_lem_3416
  have aux_sym_6910 := hK.aux_le_lem_6335
  have aux_sym_5952 := hK.aux_lt_lem_956
  have h_step_14704 := hK.aux_sym_9473
  have h_step_26710 := (hK.aux_le_lem_9100 (Nat.zero_le 60)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
  have h_step_48083 := (hK.aux_le_lem_9100 (Nat.zero_le 50)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
  have h_step_4936 := (hK.aux_le_lem_9100 (Nat.zero_le 37)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
  have h_step_41741 : 0 ≤ K.lam := hK.aux_sym_9855.le
  have h_step_25408 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.aux_le_lem_2126 (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_step_41741
  have h_step_5823 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.aux_le_lem_2126 (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_step_41741
  have aux_sym_5078 : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ h_step_41741
  have aux_sym_2971 : ((K.Q ^ 13 : ℕ) : ℝ) * K.aux_sym_5656 50 = K.aux_sym_5656 37 := by
    rw [Nat.cast_pow]; exact hK.aux_eq_lem_9808 rfl
  have hnx : aux_sym_2804 x.aux_sym_2728 ≤ K.Q * K.lam := by
    have := (abs_le.1 aux_sym_3501.2.2.1).2
    linarith
  have hnt : aux_sym_2804 (R.Θ ω).aux_sym_2728 ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 h_step_12166.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 h_step_5787.1).2
    linarith
  have hdc : dist (R.Θ ω).aux_sym_2728 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).aux_sym_2728 ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (aux_sym_6440.dist_le_lem_184 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.aux_sym_127) _ _).trans hD
  have h_step_21100 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).aux_sym_2728 = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728 := aux_sym_6440.eq_of_nnreal_lem_268 _ _
  rw [h_step_21100] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have aux_sym_5417 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h_step_35218 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.aux_sym_9445.1))
  have h_step_8996 := hg.lo
  have h_step_24209 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.aux_sym_5656 11 * K.J := by
    simp only [aux_sym_190.L, aux_sym_190.AuxNs2514.aux_eq_lem_12762]; field_simp
  have h_step_9913 : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.aux_eq_lem_1769
  have h_step_10113 : K.aux_sym_5656 11 ≤ K.aux_sym_5656 10 := hK.aux_le_lem_9100 (by norm_num)
  have h_step_6468 := hK.aux_lt_lem_457 10
  have h_step_346 := hK.aux_lt_lem_457 11
  have aux_sym_9805 : aux_sym_2804 (R.Θ ω).aux_sym_2728 ≤ (K.Q : ℝ) ^ 13 * aux_sym_2804 x.aux_sym_2728 + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : aux_sym_2804 (R.Θ ω).aux_sym_2728 ≤ dist (R.Θ ω).aux_sym_2728 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) +
        aux_sym_2804 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) := dist_triangle _ _ _
    rw [aux_sym_10020.aux_eq_lem_14871, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.aux_sym_8456 q m ω) (R.aux_sym_283 q m) ≤ m * aux_sym_2804 (R.Θ ω).aux_sym_2728 := by
      unfold AuxNs62.aux_sym_8456 AuxNs62.aux_sym_283
      rw [aux_sym_10020.aux_sym_7451]
      refine ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ _).1.trans_eq ?_
      rw [← aux_eq_lem_1875, dist_comm, aux_sym_10020.dist_eq_lem_127, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd aux_sym_5417.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * aux_sym_2804 (R.Θ ω).aux_sym_2728 ≤ K.L * aux_sym_2804 (R.Θ ω).aux_sym_2728 :=
      mul_le_mul_of_nonneg_right h_step_35218 (aux_sym_6881 _)
    have h₃ := mul_le_mul_of_nonneg_left aux_sym_9805 h_step_14704.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * aux_sym_2804 x.aux_sym_2728 + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * aux_sym_2804 x.aux_sym_2728 + 8 / 10 * (K.aux_sym_5656 11 * K.J) := by
      rw [← h_step_24209, ← h_step_9913]; ring
    have h₅ : K.aux_sym_5656 11 * K.J ≤ K.aux_sym_5656 10 * K.J := mul_le_mul_of_nonneg_right h_step_10113 aux_sym_5952.le
    have h₆ : 0 ≤ K.aux_sym_5656 11 * K.J := by positivity
    linarith
  ·
    unfold AuxNs62.aux_sym_8456 AuxNs62.aux_sym_283
    rw [aux_sym_10020.aux_sym_7451]
    have g1 := K.S.aux_sym_8186.twist.aux_sym_7026 q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_natCast] at g1
    have my : K.AuxNs1457 1 R.y₀ := R.aux_sym_4390.1
    have mΘ : K.AuxNs1457 1 (R.Θ ω) := (R.fld_2 ω).1
    have g2 := K.S.aux_sym_8186.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.fld_374]) _)
    rw [NNReal.coe_natCast] at g2
    have h_step_8032 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.aux_sym_139 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      aux_sym_446.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.aux_sym_3621 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * aux_sym_2804 (R.Θ ω).aux_sym_2728 ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [h_step_8032] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * aux_sym_2804 (R.Θ ω).aux_sym_2728 ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * aux_sym_2804 (R.Θ ω).aux_sym_2728 ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := aux_le_lem_8190 hK.aux_lt_lem_1298 hm1 (aux_sym_6881 _) hcd
    have aux_sym_5822 : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [aux_sym_190.L]; field_simp
    have aux_sym_878 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.aux_sym_5656 11 * K.J) := by
      simp only [aux_sym_190.L, aux_sym_190.AuxNs2514.aux_eq_lem_12762]; field_simp
    have h_step_8870 : K.J / (K.Q : ℝ) ^ 43 ≤ K.aux_sym_5656 11 * K.J := by
      have h₁ : K.aux_sym_5656 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right aux_sym_6910 (by positivity)
      have h₃ : K.aux_sym_5656 43 * K.J ≤ K.aux_sym_5656 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.aux_le_lem_9100 (by norm_num)) aux_sym_5952.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12 := by
      have := aux_sym_6881 (R.Θ ω).aux_sym_2728
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.aux_sym_5656 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right h_step_35218 hS1
      have h₂ : aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ h_step_14704.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have h_step_48919 := aux_sym_6881 v.aux_sym_2728
    set cd := A.B.aux_sym_3621 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with h_step_47321
    have h_step_41177 : Real.log (q : ℕ) * (aux_sym_2804 v.aux_sym_2728 * √(2 * cd)) ≤
        aux_sym_2804 v.aux_sym_2728 * (28 / 10 * (K.aux_sym_5656 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg aux_sym_5417.le h_step_48919)
      have h₂ := mul_le_mul_of_nonneg_left hS2 h_step_48919
      calc Real.log (q : ℕ) * (aux_sym_2804 v.aux_sym_2728 * √(2 * cd))
          = Real.log (q : ℕ) * aux_sym_2804 v.aux_sym_2728 * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * aux_sym_2804 v.aux_sym_2728 *
            (m * (2 / (K.Q : ℝ) ^ 30 + aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12)) := h₁
        _ = aux_sym_2804 v.aux_sym_2728 * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := aux_sym_10020.dist_le_lem_5 v.aux_sym_2728 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).aux_sym_2728 (R.Θ ω).aux_sym_2728
    rw [h_step_21100, aux_sym_10020.eq_of_nnreal_lem_359, cN] at hip
    have h_step_5824 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) (R.Θ ω).aux_sym_2728 ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (aux_sym_2804 v.aux_sym_2728 * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) (R.Θ ω).aux_sym_2728) ≤
        aux_sym_2804 v.aux_sym_2728 * (8 / 10 * (K.aux_sym_5656 11 * K.J)) := by
      have h₁ := mul_le_mul h_step_35218 (mul_le_mul_of_nonneg_left h_step_5824 h_step_48919) (mul_nonneg h_step_48919 dist_nonneg)
        h_step_14704.le
      calc _ ≤ K.L * (aux_sym_2804 v.aux_sym_2728 * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = aux_sym_2804 v.aux_sym_2728 * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [h_step_24209]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← h_step_9913]; exact mul_le_mul_of_nonneg_right h_step_35218 (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right h_step_8996 (pow_pos hK.aux_lt_lem_1298 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [aux_sym_190.L]; field_simp
      linarith
    have h_step_50619 : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos aux_sym_5952 (pow_pos hK.aux_lt_lem_1298 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h_step_44339 := aux_sym_10020.aux_le_lem_2748 v.aux_sym_2728 x.aux_sym_2728
    have aux_sym_6526 : -(aux_sym_2804 v.aux_sym_2728 * (K.aux_sym_5656 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * aux_sym_6129 v.aux_sym_2728 x.aux_sym_2728 := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * aux_sym_6129 v.aux_sym_2728 x.aux_sym_2728| ≤
          K.J / (K.Q : ℝ) ^ 47 * (aux_sym_2804 v.aux_sym_2728 * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (h_step_44339.trans (mul_le_mul_of_nonneg_left hnx h_step_48919)) (abs_nonneg _)
          h_step_50619.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (aux_sym_2804 v.aux_sym_2728 * (K.Q * K.lam)) =
          aux_sym_2804 v.aux_sym_2728 * (K.aux_sym_5656 46 * K.J) := by
        rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * aux_sym_6129 v.aux_sym_2728 x.aux_sym_2728)
      linarith
    have hE : K.aux_sym_5656 46 * K.J + 36 / 10 * (K.aux_sym_5656 11 * K.J) ≤ K.aux_sym_5656 10 * K.J := by
      have h₁ : K.aux_sym_5656 46 * K.J ≤ K.aux_sym_5656 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.aux_le_lem_9100 (by norm_num)) aux_sym_5952.le
      have h₂ : 100 * K.aux_sym_5656 11 * K.J ≤ K.aux_sym_5656 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.aux_le_lem_760 (by norm_num)) aux_sym_5952.le
      have h₃ : 0 ≤ K.aux_sym_5656 11 * K.J := by positivity
      linarith
    have h_step_42058 := mul_le_mul_of_nonneg_left hE h_step_48919
    have aux_sym_5354 := mul_le_mul_of_nonneg_left g1 aux_sym_5417.le
    have h_step_21489 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
