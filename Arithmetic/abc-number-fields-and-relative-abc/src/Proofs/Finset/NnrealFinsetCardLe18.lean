import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section DistNnrealNs4
variable {A : AuxStruct6} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_le_lem_4725 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |aux_decl_156 σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold aux_decl_156
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp

theorem sum_eq_lem_641 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem sum_le_lem_118 (S : AuxNs218 A n) (v : σ × Fin n → ℝ) :
    aux_decl_973 S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.fld_2906
  calc aux_decl_973 S v v = ∑ x, ∑ y, v x * aux_decl_156 σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * aux_decl_156 σ n S.κ x y * v y ≤ |v x * aux_decl_156 σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |aux_decl_156 σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| :=
              mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (aux_le_lem_4725 hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := sum_eq_lem_641 _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem le_of_nnreal_sum_lem (S : AuxNs218 A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : aux_sym_1573 S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.fld_2906
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold aux_sym_1573
  calc √(aux_decl_973 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((sum_le_lem_118 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc

end DistNnrealNs4

section Weights
variable {n : ℕ}

theorem sum_le_lem_151 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c

theorem sum_le_lem_128 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) :=
        Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sum_le_lem_151 hc o

theorem aux_le_lem_10180 (o i : ℕ) (j : Fin n) : (aux_sym_6278 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold aux_sym_6278
  split_ifs <;> simp

theorem sum_le_lem_369 (o i : ℕ) : ∑ j : Fin n, (aux_sym_6278 o i j : ℝ) ≤ i + n :=
  sum_le_lem_128 (Nat.cast_nonneg i) o _ (aux_le_lem_10180 o i)

end Weights

section Laws
variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

theorem card_sum_eq_lem (M : ℝ) :
    ∑ x : AuxStruct196 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (aux_sym_788 dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]

theorem aux_le_lem_6909 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) :
    aux_sym_1573 K.S (aux_decl_275 K dep τ) (aux_sym_7430 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.aux_lt_lem_1298
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine le_of_nnreal_sum_lem K.S _ _ (Sum.elim (fun _ => 0) fun x : AuxStruct196 dep =>
      if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.aux_sym_9855; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [aux_decl_275, aux_sym_7430]
    · calc ∑ j, |(aux_decl_275 K dep τ (.inr (β, false), j) : ℝ) - aux_sym_7430 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by simpa [aux_decl_275, aux_sym_7430] using aux_le_lem_10180 (n := n) (G.aux_sym_788.aux_decl_404 β) 0 j
        _ = _ := by simp
    · simp [aux_decl_275, aux_sym_7430]
  · have hs : ∑ α : aux_sym_6119 K dep, (Sum.elim (fun _ : aux_sym_404 K dep => (0 : ℝ))
        (fun x : AuxStruct196 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (aux_sym_788 dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (aux_sym_788 dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) :=
          mul_le_mul hN.aux_le_lem_1047
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.aux_le_lem_7795 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem aux_le_lem_2186 (hN : K.AuxNs2514) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.aux_le_lem_2126 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.aux_le_lem_5674]

theorem aux_le_lem_909 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) :
    K.L * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.aux_lt_lem_1298
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := aux_le_lem_2186 K hN
  have aux_sym_1386 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.aux_le_lem_73 13]
  have hgd : aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_nnreal_sum_lem K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
          (by have := hN.aux_sym_9855; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
          have := Nat.lt_succ_iff.mp i.isLt
          exact_mod_cast this
        calc ∑ j, |(aux_decl_275 K dep τ (.inl (β, i), j) : ℝ) - (0 : aux_sym_6119 K dep × Fin n → ℝ≥0)
              (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) ((i : ℕ) + 1) j : ℝ) :=
                  Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [aux_decl_275, aux_sym_10625]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_le_lem_369 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [hN.aux_le_lem_7795]
      · simp [aux_decl_275]
    · have hs : ∑ α : aux_sym_6119 K dep, (Sum.elim (fun _ : aux_sym_404 K dep => (K.Q : ℝ) ^ 13 + K.Q + 1)
          (fun _ : AuxStruct196 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (aux_sym_788 dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have h_step_22870 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (aux_sym_788 dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) *
              ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.aux_le_lem_1047
                (mul_le_mul (mul_le_mul hc aux_sym_1386 (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                  pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.aux_le_lem_3416) h_step_22870]
  calc K.L * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.aux_sym_9473.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.aux_eq_lem_1769]; ring

theorem le_of_nnreal_lem_128 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) (aux_sym_1168 : AuxNs2081 K dep τ) (ω : ι → ℝ≥0) :
    aux_sym_1573 K.S (aux_sym_5344 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.aux_lt_lem_1298
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := aux_le_lem_2186 K hN
  refine le_of_nnreal_sum_lem K.S _ _ (fun x : AuxStruct196 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.aux_sym_9855; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [aux_sym_5344]
    · have hr : ((aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
      calc ∑ j, |(aux_sym_5344 K dep τ ω ((β, true), j) : ℝ) - (0 : AuxStruct196 dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) j : ℝ) :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [aux_sym_5344]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) : ℝ) + n := sum_le_lem_369 _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.aux_le_lem_7795]
  · rw [card_sum_eq_lem]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have h_step_45654 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (aux_sym_788 dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.aux_le_lem_1047 (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [h_step_45654]

theorem nnreal_le_lem_85 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) (aux_sym_1168 : AuxNs2081 K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    aux_sym_1573 K.S (aux_sym_5344 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.aux_lt_lem_1298
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine le_of_nnreal_sum_lem K.S _ _ (fun x : AuxStruct196 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.aux_sym_9855; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [aux_sym_5344, G.wt]
    · refine sum_le_lem_128 (by norm_num) (G.aux_sym_788.aux_decl_404 β) _ fun j => ?_
      simp only [aux_sym_5344, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)
      · obtain ⟨-, -, h1, h2⟩ := aux_sym_1168.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)
        by_cases hj : (j : ℕ) = G.aux_sym_788.aux_decl_404 β
        · simp only [hτ, hj, aux_sym_6278, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, aux_sym_6278, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.aux_sym_788.aux_sym_73 β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [card_sum_eq_lem]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.aux_le_lem_7795, hN.aux_le_lem_3416]
    calc n * K.S.κ * (Fintype.card (aux_sym_788 dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.aux_le_lem_1047 (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem le_of_nnreal_lem_183 {s t : aux_sym_788 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : aux_sym_788 dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.aux_sym_788.aux_decl_404 β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem nnreal_sum_le_lem_2 (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    aux_sym_1573 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.aux_lt_lem_1298
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : AuxStruct196 dep, (1 : ℝ) = 2 * Fintype.card (aux_sym_788 dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine le_of_nnreal_sum_lem K.S _ _ (fun _ : AuxStruct196 dep => (N : ℝ)) ?_
        (by have := hN.aux_sym_9855; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : AuxStruct196 dep × Fin n → ℝ≥0)
            ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.aux_sym_788.aux_decl_404 β then (N : ℝ) else 0 :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply,
                  smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤
                    N * (if (j : ℕ) = G.aux_sym_788.aux_decl_404 β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (le_of_nnreal_lem_183 dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := sum_le_lem_151 (Nat.cast_nonneg N) _
    · have hs : ∑ _x : AuxStruct196 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (aux_sym_788 dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (aux_sym_788 dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) :=
            mul_le_mul hN.aux_le_lem_1047 (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : AuxStruct196 dep, ∑ j : Fin n,
          (G.wt dep s t (α, j) : ℝ) :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _α : AuxStruct196 dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => le_of_nnreal_lem_183 dep hst α.1 α.2 j).trans
              (sum_le_lem_151 zero_le_one _)
      _ = 2 * Fintype.card (aux_sym_788 dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end Laws

theorem aux_lem_29291 : auxDef_10319 := by
  intro _ h_step_14993 A n ι _ _ K dep τ hN hS
  have aux_sym_1168 := h_step_14993 K dep τ hN hS
  exact ⟨aux_le_lem_6909 K dep τ hN hS, aux_le_lem_909 K dep τ hN hS, le_of_nnreal_lem_128 K dep τ hN hS aux_sym_1168,
    nnreal_le_lem_85 K dep τ hN hS aux_sym_1168, fun N s t hst => nnreal_sum_le_lem_2 K dep τ hN hS N s t hst⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
