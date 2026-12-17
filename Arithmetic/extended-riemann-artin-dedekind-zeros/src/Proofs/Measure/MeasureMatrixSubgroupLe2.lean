module
public import Proofs.Measure.MeasureLogSqrt7
public import Proofs.Measure.MeasureMatrixSubgroupEq
public import Proofs.General.ExpLogSqrtLe19
public import Proofs.General.Nnreal38
public import Proofs.Measure.MeasureSubgroupZmodLe7
public import Proofs.Measure.MeasureZmodPrime82
import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

theorem sqrt_card_le_lem_8 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]


open Classical in
theorem dist_finset_le_of_subgroup_lem (w : AuxNs1686) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {S t e : ℝ} {k Y N' n i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {G : Subgroup auxDef_4947} [Fintype G] {ε₁ δ' δ η ζ : ℝ}
    (F : AuxNs6371 (w.sys P h7) n h_step_36706 h_step_26997 t ((k : ℝ) * t) e S k i₀ om (finsetDef_12 Y N') G Y N'
      (AuxNs4950.aux_decl_114 Y S) ε₁ δ' δ S η (δ ^ 2 / 4) ζ)
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_55150 : AuxNs4950.aux_decl_114 Y S ≤ Y) (hk : k ≤ AuxNs4950.aux_decl_114 Y S) (ht : 0 < t)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1) [NeZero (AuxNs4950.aux_decl_114 Y S)]
    (h_step_28053 : Y ≤ (P : ℕ)) (h_step_43370 : (P : ℕ) ≤ Y + AuxNs4950.aux_decl_114 Y S) (h_step_26231 : 4 * AuxNs4950.aux_decl_114 Y S + k ≤ (P : ℕ))
    (h_step_44430 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / AuxNs4950.aux_decl_114 Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_step_1770 : (k : ℝ) * (k + 1) / AuxNs4950.aux_decl_114 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin (AuxNs4950.aux_decl_114 Y S)) × G =>
        ¬ (matrixLogSqrtDef (G := G) w.A Y N' (AuxNs4950.aux_decl_114 Y S) t (1 / 2 + e.toNNReal) hY hN h_step_55150 hk ht hθ hθ₁ x).aux_sym_8606 P).card
        : ℝ) / Fintype.card (Fin k → (Bool × Fin (AuxNs4950.aux_decl_114 Y S)) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × Fin (AuxNs4950.aux_decl_114 Y S)) × G,
        if (matrixLogSqrtDef (G := G) w.A Y N' (AuxNs4950.aux_decl_114 Y S) t (1 / 2 + e.toNNReal) hY hN h_step_55150 hk ht hθ hθ₁ x).aux_sym_8606 P
        then dist ((matrixLogSqrtDef (G := G) w.A Y N' (AuxNs4950.aux_decl_114 Y S) t (1 / 2 + e.toNNReal) hY hN h_step_55150 hk ht hθ hθ₁
            x).aux_sym_8408 P (w.A.res P) (w.aux_decl_413 P n ![om, om] ![h_step_36706, h_step_26997]))
          (w.aux_decl_413 P n ![auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, auxDef_2225 e om] ![h_step_36706, h_step_26997]) else 0) /
      Fintype.card (Fin k → (Bool × Fin (AuxNs4950.aux_decl_114 Y S)) × G) ≤ S⁻¹ ^ 8 := by
  set H' := AuxNs4950.aux_decl_114 Y S with h_step_47210
  set D := matrixLogSqrtDef (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_step_55150 hk ht hθ hθ₁ with hD
  set finrankDef_59 : (Fin k → (Bool × Fin H') × G) → Prop := fun x => auxDef_8977 (subgroupZmodPrimeDef (P : ℕ) Y H' G) (zmodPrimeDef_18 (P : ℕ) H' k) x
    with h_step_30293
  have h_step_31240 : ∀ x, finrankDef_59 x → (D x).aux_sym_8606 P := fun x hx =>
    (iff_of_nnreal_lem_6 w.A hY hN h_step_55150 hk ht hθ hθ₁ h_step_28053 h_step_43370 h_step_26231 x).2 (by rw [aux_eq_lem_4521 hk hx]; exact hx)
  have h_step_29987 := finset_card_le_lem_38 (G := G) h_step_55150 hk h_step_28053 h_step_43370 h_step_26231
  have h_step_43623 : (0 : ℝ) < Fintype.card (Fin k → (Bool × Fin H') × G) := by
    have : Nonempty (Fin k → (Bool × Fin H') × G) := ⟨auxDef_11766 hk⟩
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have aux_sym_2439 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have aux_sym_1386 : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right aux_sym_2439 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_step_1770
  have h_step_41095 : 0 ≤ S⁻¹ ^ 8 := by positivity
  have h_step_27421 : ((Finset.univ.filter fun x => ¬ (D x).aux_sym_8606 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ finrankDef_59 x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_step_31240 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (D x).aux_sym_8606 P).card : ℝ) / Fintype.card (Fin k → (Bool × Fin H') × G)
        ≤ (Finset.univ.filter fun x => ¬ finrankDef_59 x).card / Fintype.card (Fin k → (Bool × Fin H') × G) :=
          div_le_div_of_nonneg_right h_step_27421 h_step_43623.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_step_29987
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have h_step_16357 : w.aux_decl_413 P n ![auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, auxDef_2225 e om] ![h_step_36706, h_step_26997] =
        (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) n (nnrealDef_49 t ((k : ℝ) * t) e om) h_step_36706 ⊞₂
          zmodPrimeNnrealDef_6 (w.sys P h7) n (nnrealDef_77 e om) h_step_26997) := by
      simp only [AuxNs1686.aux_decl_413, finset_eq_lem_70, AuxNs1686.aux_decl_194, dif_pos h7, Core.aux_eq_lem_1073, nnrealDef_49, nnrealDef_77,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    set h_step_15497 := zmodPrimeNnrealDef_6 (w.sys P h7) n (nnrealDef_49 t ((k : ℝ) * t) e om) h_step_36706 ⊞₂ zmodPrimeNnrealDef_6 (w.sys P h7) n (nnrealDef_77 e om) h_step_26997
      with h_step_4473
    set d : (Fin k → (Bool × Fin H') × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (finsetDef_241 (P : ℕ) (subgroupZmodPrimeDef (P : ℕ) Y H' G)
          (subgroupZmodNnrealDef_2 (w.sys P h7) n om h_step_36706 h_step_26997 t e Y N' H' (finsetDef_12 Y N') G) y).aux_sym_347
            ((0 : aux_sym_7932 (P : ℕ)) : OnePoint (aux_sym_7932 (P : ℕ)))) h_step_15497 with hd
    have aux_sym_5024 : ∀ x, (D x).aux_sym_8606 P → dist ((D x).aux_sym_8408 P (w.A.res P) (w.aux_decl_413 P n ![om, om] ![h_step_36706, h_step_26997]))
        (w.aux_decl_413 P n ![auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, auxDef_2225 e om] ![h_step_36706, h_step_26997]) = d (auxDef_12044 Y H' hk x) := by
      intro x hx
      rw [of_zmod_nnreal_lem_83 w h7 ![h_step_36706, h_step_26997] hY hN h_step_55150 hk ht hθ hθ₁ x hx, h_step_16357, (w.core P).aux_lem_6748.dist_eq]
      rfl
    have h_step_19546 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => dist_le_lem_23 F y
    have aux_sym_6653 : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have h_step_14798 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have h_step_12338 : ∀ x, (if (D x).aux_sym_8606 P then dist ((D x).aux_sym_8408 P (w.A.res P) (w.aux_decl_413 P n ![om, om] ![h_step_36706, h_step_26997]))
        (w.aux_decl_413 P n ![auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, auxDef_2225 e om] ![h_step_36706, h_step_26997]) else 0) ≤
        (if finrankDef_59 x then d x else 0) + (if finrankDef_59 x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (D x).aux_sym_8606 P <;> by_cases hx : finrankDef_59 x
      · rw [if_pos hg, if_pos hx, if_pos hx, aux_sym_5024 x hg, aux_eq_lem_4521 hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, aux_sym_5024 x hg, zero_add]; exact h_step_19546 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact aux_sym_6653 x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact h_step_14798
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × Fin H') × G))) => h_step_12338 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × Fin H') × G, if finrankDef_59 x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ finrankDef_59 x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have h_step_20283 := dist_le_lem_258 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h_step_20283
    have hj := sqrt_card_le_lem_8 (fun x => if finrankDef_59 x then d x else 0)
      (fun x => by by_cases hx : finrankDef_59 x <;> simp only [hx, if_true, if_false] <;> [exact aux_sym_6653 x; exact le_rfl])
    have hsq : ∀ x, (if finrankDef_59 x then d x else 0) ^ 2 = if finrankDef_59 x then d x ^ 2 else 0 := fun x => by
      by_cases hx : finrankDef_59 x <;> simp [hx]
    simp only [hsq] at hj
    have hA : (∑ x, if finrankDef_59 x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) ≤ S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_step_44430)
      simpa only [one_div] using h_step_20283
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ finrankDef_59 x).card : ℝ) /
        Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ finrankDef_59 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_step_29987 h_step_14798
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_step_1770
    calc _ ≤ ((∑ x, if finrankDef_59 x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ finrankDef_59 x).card) /
          Fintype.card (Fin k → (Bool × Fin H') × G) := div_le_div_of_nonneg_right hsum h_step_43623.le
      _ = (∑ x, if finrankDef_59 x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ finrankDef_59 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring


theorem aux_lem_11597 : logSqrtDef_12 := by
  refine ⟨300, ?_⟩
  intro w ω S G hR t k Y B i₀ n N' _ ht hk hY h_step_12496 aux_sym_4104 hBS hn hq hlq
  have hS : (100 : ℝ) ≤ S := hR.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_step_12648 : Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have h_step_22907 : ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) := fun P hP => by
    have h1 := h_step_12496 P hP
    rwa [← inv_pow] at h1
  have num := fun P (hP : P ∈ ω.S) =>
    AuxNs4950.log_sqrt_le_lem_50 hS ht hk hY (h_step_22907 P hP).1 (h_step_22907 P hP).2 hq' h_step_12648
  obtain ⟨⟨hnS, -, aux_sym_799, aux_sym_9068, -, -, aux_sym_5417⟩, ⟨h_step_6656, -, h_step_55150, -, -, -⟩, ⟨h_step_33477, hN2, h_step_6777, h_step_13787⟩, -, -, -⟩ := num P₀ hP₀
  have hζ1 : (S ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  refine ⟨?_, aux_lem_26703 h_step_33477 hN2 hS1 h_step_13787 h_step_12496 hζ1 hq⟩
  intro om hom hle aux_sym_5024 _
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast aux_sym_4104
  have he0 : 0 < e := by positivity
  have h_step_51153 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyps : NnrealStruct4 t ((k : ℝ) * t) e S k i₀ n om :=
    { aux_sym_2130 := by linarith
      k_pos := by omega
      aux_sym_2466 := rfl
      aux_sym_1729 := he0
      aux_sym_2272 := h_step_51153
      fld_2754 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      aux_sym_3831 := hom
      aux_sym_9560 := hle
      fld_1655 := aux_sym_5024 }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_step_22907 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hex : ∀ P (hP : P ∈ ω.S), ∃ h_step_36706 h_step_26997 : aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      AuxNs1163 (AuxNs4950.aux_decl_515 P n N') ![h_step_36706, h_step_26997] (auxDef_7976 Y N') ∧
      ∀ᶠ I in Filter.atTop, ∀ [Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I)],
        Nonempty (AuxNs6371 (w.sys P (h7 P hP)) n h_step_36706 h_step_26997 t ((k : ℝ) * t) e S k i₀ om (finsetDef_12 Y N')
          (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I) Y N' (AuxNs4950.aux_decl_114 Y S) (AuxNs4950.aux_decl_880 S k) (1 / k)
          (S⁻¹ ^ 30) S (AuxNs4950.logSqrtDef_3 S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) := by
    intro P hP
    obtain ⟨⟨h_step_34982, hnp, h_step_46994, h_step_26573, aux_sym_7550, aux_sym_5173, h_step_22923⟩, ⟨h_step_45867, h_step_54500, h_step_48784, h_step_43370, h_step_26231, aux_sym_4677⟩, ⟨h_step_15963, h_step_10870, -, -⟩,
      ⟨h_step_13302, hQ, -, hτ, -, -, h_step_20004⟩, ⟨aux_sym_6897, h_step_27145, hδ1, h_step_2535⟩, -⟩ := num P hP
    exact zmod_eventually_exists_of_log_lem (w.sys P (h7 P hP)) w.aux_sym_545 hyps h_step_15963 h_step_10870 aux_sym_5173 hQ h_step_13302 hS1 h_step_34982 hnp h_step_22923 h_step_46994
      (by omega) h_step_48784 aux_sym_4677 h_step_2535 (by positivity) h_step_26231 h_step_26573 aux_sym_7550 hτ h_step_20004 aux_sym_6897 h_step_27145 hδ1 (by positivity)
  choose h_step_36706 h_step_26997 hE hI using hex
  have aux_sym_398 : ∀ᶠ I in Filter.atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I)],
        Nonempty (AuxNs6371 (w.sys P (h7 P hP)) n (h_step_36706 P hP) (h_step_26997 P hP) t ((k : ℝ) * t) e S k i₀ om
          (finsetDef_12 Y N') (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I) Y N' (AuxNs4950.aux_decl_114 Y S) (AuxNs4950.aux_decl_880 S k)
          (1 / k) (S⁻¹ ^ 30) S (AuxNs4950.logSqrtDef_3 S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) :=
    (Filter.eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ => hx
  obtain ⟨I, h_step_16481⟩ := aux_sym_398.exists
  haveI : Finite (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I) := Lift.of_finset_lem_45 _ _
  letI : Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I) := Fintype.ofFinite _
  haveI : NeZero (AuxNs4950.aux_decl_114 Y S) := ⟨by omega⟩
  have aux_sym_9449 : 0 < t := by linarith
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  refine ⟨Fin k → (Bool × Fin (AuxNs4950.aux_decl_114 Y S)) × Lift.subgroupFinsetDef_8 (aux_sym_9859 (finsetDef_12 Y N')) I, inferInstance,
    ⟨auxDef_11766 h_step_6777⟩, matrixLogSqrtDef w.A Y N' (AuxNs4950.aux_decl_114 Y S) t (1 / 2 + e.toNNReal) h_step_33477 hN2 h_step_55150 h_step_6777 aux_sym_9449 hθ hθ₁, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_step_16481 P hP hP
  obtain ⟨⟨-, -, -, -, -, h_step_28053, -⟩, ⟨-, -, -, h_step_43370, h_step_26231, -⟩, -, ⟨-, -, -, -, h_step_24743, -, -⟩, -, ⟨h_step_44430, h_step_1770⟩⟩ := num P hP
  have aux_sym_5024 := dist_finset_le_of_subgroup_lem w (h7 P hP) F h_step_33477 hN2 h_step_55150 h_step_6777 aux_sym_9449 hθ hθ₁ h_step_28053 h_step_43370 h_step_26231 h_step_44430 h_step_1770 hS1
  refine ⟨aux_sym_5024.1, ![h_step_36706 P hP, h_step_26997 P hP], ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_step_24743⟩, aux_sym_5024.2⟩

end aux_sym_9833
