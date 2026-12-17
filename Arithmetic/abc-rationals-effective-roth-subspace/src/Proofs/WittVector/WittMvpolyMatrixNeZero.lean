import Proofs.WittVector.WittMvpolyMatrixLe6

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167 AuxNs5226

private theorem aux_lem_1238 (h_step_32164 : wittMatrixPrimeDef_5) {N q : ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (aux_sym_2554 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : AuxStruct4 K fun _ : Fin N => aux_sym_4757 N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ submoduleDef_85 p _ K 1 γ ∧ γ ≤
        auxDef_9536 N q d t ∧ ∀ f i,
      ev K _ (wittMatrixRingHomDef_4 p K (aux_sym_4757 N q t) N (aux_sym_2554 f)) P₀ ∈ submoduleDef_52 p _ K (aux_sym_5845 {i})
          ((aux_sym_9521 N q t + 1) * aux_sym_8498 N q d t) := by
  have aux_sym_4786 : (0 : ℝ) ≤ aux_sym_8498 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ aux_sym_4757 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ aux_sym_4307 N q t := Nat.cast_nonneg _
  have h_step_41582 : (4 * aux_sym_4757 N q t + 4) * (aux_sym_4757 N q t + 1) * (aux_sym_4307 N q t + 1) ≤ aux_sym_8498 N q d t := by
    unfold aux_sym_8498; omega
  have hTm : ((4 * aux_sym_4757 N q t + 4) * (aux_sym_4757 N q t + 1) * (aux_sym_4307 N q t + 1) : ℝ) ≤ aux_sym_8498 N q d t := by
    exact_mod_cast h_step_41582
  have hb : 8 * (q + 1) * N ≤ 2 ^ aux_sym_949 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ auxDef_14030 N t := by unfold auxDef_14030; nlinarith
  have hm : aux_sym_4757 N q t + 1 = auxDef_14030 N t ^ 2 * (2 * aux_sym_949 N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold aux_sym_949; omega))
  have h_step_55049 : (16 : ℝ) ≤ auxDef_14030 N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / auxDef_14030 N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have h_step_17229 : (0 : ℝ) ≤ aux_sym_9521 N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (aux_sym_4757 N q t + 1) * (1 - 1 / auxDef_14030 N t) * θ =
      (aux_sym_9521 N q t + 1) * aux_sym_8498 N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have h_step_47427 : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ aux_sym_4307 N q t := by
      have : 48 * N ≤ aux_sym_4307 N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ aux_sym_4307 N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (aux_sym_4757 N q t + 1 : ℝ) * (1 - 1 / auxDef_14030 N t) by positivity)
    calc _ ≤ (aux_sym_4757 N q t + 1 : ℝ) * 1 * ((4 * aux_sym_4757 N q t + 4) * (aux_sym_4307 N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg h_step_17229 aux_sym_4786, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := h_step_32164 p K N q (aux_sym_949 N q) (auxDef_14030 N t) (aux_sym_4757 N q t) θ aux_sym_2554
      (by omega) hb hX hm h_step_47427
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ aux_decl_901 N q := by unfold aux_decl_901 aux_decl_749; omega
  have key : (aux_sym_9521 N q t + 1) * (auxDef_14030 N t + 2) + (aux_sym_9521 N q t + aux_decl_901 N q) ≤
      (aux_sym_9521 N q t + aux_decl_901 N q) * auxDef_14030 N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [aux_sym_9521, auxDef_14030, mul_assoc 64, mul_right_comm _ (aux_decl_901 N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (aux_decl_901 N q) y2, hs]
  have aux_sym_4918 : ((aux_sym_9521 N q t : ℝ) + 1) * (1 + 2 / auxDef_14030 N t) ≤
      (1 - 1 / auxDef_14030 N t) * (aux_sym_9521 N q t + aux_decl_901 N q) := by
    have : ((aux_sym_9521 N q t : ℝ) + 1) * (auxDef_14030 N t + 2) + (aux_sym_9521 N q t + aux_decl_901 N q) ≤
        (aux_sym_9521 N q t + aux_decl_901 N q) * auxDef_14030 N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < auxDef_14030 N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / auxDef_14030 N t) * ((aux_sym_4757 N q t + 1) * (1 - 1 / auxDef_14030 N t) * θ) := by ring
    _ = N * aux_sym_8498 N q d t * ((aux_sym_9521 N q t + 1) * (1 + 2 / auxDef_14030 N t)) := by rw [hθ]; ring
    _ ≤ N * aux_sym_8498 N q d t * ((1 - 1 / auxDef_14030 N t) * (aux_sym_9521 N q t + aux_decl_901 N q)) :=
        mul_le_mul_of_nonneg_left aux_sym_4918 (by positivity)
    _ = _ := by simp only [auxDef_9536]; push_cast; ring

theorem aux_lem_24478 : auxDef_13220 := by
  intro h_step_32164 aux_sym_7565 h_step_10328 h_step_29849 h_step_49886 h_step_15592 hDiv
  intro N q d t u hN hd p _ hp R _ σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ h_step_34372 hj hM h_step_7816 aux_sym_6395 c h' hc hh'
  classical
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, h_step_42186, aux_sym_10648, h_step_38114⟩ := aux_le_lem_9536 (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have aux_sym_4786 : (0 : ℝ) ≤ aux_sym_8498 N q d t := Nat.cast_nonneg _
  have h_step_41582 : (4 * aux_sym_4757 N q t + 4) * (aux_sym_4757 N q t + 1) * (aux_sym_4307 N q t + 1) ≤ aux_sym_8498 N q d t := by
    unfold aux_sym_8498; omega
  have aux_sym_2708 : (4 * aux_sym_4757 N q t + 4 : ℝ) ≤ aux_sym_8498 N q d t := by
    have h1 : 4 * aux_sym_4757 N q t + 4 ≤ (4 * aux_sym_4757 N q t + 4) * ((aux_sym_4757 N q t + 1) * (aux_sym_4307 N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h_step_41582
  choose P0 γ h_step_55961 h_step_31430 hds h_step_54362 using fun i : Fin d =>
    aux_lem_1238 h_step_32164 d t hN p (aux_sym_1256.aux_sym_7932 p) (wittMatrixRingHomDef_9 p N q d σ B i)
  have h_step_52025 : ∀ I : aux_sym_87 fun _ : Fin N => aux_sym_4757 N q t + 1, 0 ≤ aux_sym_377 p 1 I :=
    fun I => aux_le_lem_931 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : aux_sym_87 fun _ : Fin N => aux_sym_4757 N q t + 1), aux_sym_377 p 1 I ≤
      4 * (aux_sym_4757 N q t : ℝ) + 3 → ∀ j,
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_4757 N q t + 1)
          (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t) N (wittMatrixRingHomDef_9 p N q d σ B i f))
          (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i)) ∈ submoduleDef_52 p (fun _ : Fin N => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
              (aux_sym_5845 {j})
        (aux_sym_9521 N q t * aux_sym_8498 N q d t + 1) := by
    intro i f I hI j
    exact aux_mem_lem_886 (h_step_10328 p (aux_sym_1256.aux_sym_7932 p) N _ _ (P0 i) _ _ (det_coeff_ne_zero_of_witt_lem_2 σ B i f (aux_sym_6395 i f))
        (h_step_54362 i f) I hI j) (by linarith)
  have h_step_17527 : ∀ i (I : aux_sym_87 fun _ : Fin N => aux_sym_4757 N q t + 1)
      (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)),
      aux_sym_377 p 1 I ≤ 4 * (aux_sym_4757 N q t : ℝ) + 3 →
      (∃ R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1,
          R' ∈ submoduleDef_45 p _ _ 1 (auxDef_12297 N q d t) ∧
        R' ∈ submoduleDef_45 p _ _ (fun x => sumDef_113 N q d t c h' x.1) (aux_sym_4089 N q d t u h' 0 / d) ∧
        aux_sym_6866 p N q d t (aux_sym_4757 N q t + 1) i a (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i)) - R' ∈ aux_sym_8787 p
            (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) * submoduleDef_45 p _ _ 1 (auxDef_12297 N q d t)) ∧
      aux_sym_6866 p N q d t (aux_sym_4757 N q t + 1) i a (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i)) ∈
        (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_decl_26, i)) ^ aux_sym_8498 N q d t} ⊔
            aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))) * submoduleDef_45 p _ _ 1 (auxDef_12297 N q d t) ∧
      aux_sym_6866 p N q d t (aux_sym_4757 N q t + 1) i a (D p (aux_sym_1256.aux_sym_7932 p) I (P0 i)) ∈
        submoduleDef_45 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
                (aux_sym_8498 N q d t + (auxDef_9536 N q d t : ℝ)) := by
    intro i I a hI
    have h_step_12015 := aux_mem_lem_504 I (h_step_31430 i)
    have hγ' : γ i - aux_sym_377 p 1 I ≤ auxDef_9536 N q d t := by linarith [hds i, h_step_52025 I]
    exact ⟨h_step_15592 N q d t u hN hd p hp R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ aux_sym_6395 c h' hc hh' i a _ _ h_step_12015 hγ'
        (fun f j => aux_mem_lem_886 (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv aux_sym_7565 h_step_10328 N q d t u hN hd p hp R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ hM aux_sym_6395 i a _ _ h_step_12015 hγ'
        (fun f j => hframe i f I hI j),
      aux_mem_lem_966 (mem_of_witt_lem_15 i a h_step_12015) (by linarith [h_step_52025 I])⟩
  choose R' hR1 h_step_2433 h_step_49090 using fun i I a hI => (h_step_17527 i I a hI).1
  have h_step_12079 : (d : ℝ) * auxDef_12297 N q d t ≤ aux_sym_825 N q d t u := by exact_mod_cast n1
  have h_step_22335 : (d : ℝ) * (aux_sym_8498 N q d t + auxDef_12297 N q d t) ≤ aux_sym_825 N q d t u := by exact_mod_cast aux_sym_6544
  have aux_sym_5024 : ∀ ch : Fin d → (aux_sym_87 (fun _ : Fin N => aux_sym_4757 N q t + 1) ×
      (Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))),
      (∀ i, aux_sym_377 p 1 (ch i).1 ≤ 4 * (aux_sym_4757 N q t : ℝ) + 3) →
      ∏ i, aux_sym_6866 p N q d t (aux_sym_4757 N q t + 1) i (ch i).2 (D p (aux_sym_1256.aux_sym_7932 p) (ch i).1 (P0 i)) ∈
        (wittMvpolySubmoduleDef_18 p N q d σ (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u) (mvpolyMatrixDef_12 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂)
          (sumDef_113 N q d t c h') (aux_sym_4089 N q d t u h') (auxDef_1114 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p)
              (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))) * submoduleDef_45 p
          (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
              (d * (aux_sym_8498 N q d t + (auxDef_9536 N q d t : ℝ) + auxDef_12297 N q d t)) := by
    intro ch hch
    exact prod_mem_of_witt_matrix_lem_2 hd σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ c h' (Nat.cast_nonneg _) h_step_12079 h_step_22335 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => h_step_2433 _ _ _ _)
      (fun i => h_step_49090 _ _ _ _) (fun i => (h_step_17527 i _ _ (hch i)).2.1)
          (fun i => (h_step_17527 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((AuxNs2444.y x.1 x.2 : AuxNs2444 N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [AuxNs2444.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, h_step_2030⟩ := mvpoly_prod_mem_of_submodule_lem (p := p)
      (dep := (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1)) (K := (aux_sym_1256.aux_sym_7932 p))
          (wittMvpolySubmoduleDef_18 p N q d σ (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u) (mvpolyMatrixDef_12 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂)
          (sumDef_113 N q d t c h') (aux_sym_4089 N q d t u h') (auxDef_1114 N q d t u) 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p)
              (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)))
    (fun ch : aux_sym_87 (fun _ : Fin N => aux_sym_4757 N q t + 1) × (Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) =>
      aux_sym_377 p 1 ch.1 ≤ 4 * (aux_sym_4757 N q t : ℝ) + 3)
    (fun i => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t)
    (fun i ch => ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_4757 N q t + 1)
        (wittRingHomSumDef_7 p N q d (aux_sym_4757 N q t + 1) i ch.2)
      (D p (aux_sym_1256.aux_sym_7932 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ auxDef_12147 N q d t})
    (fun i h => aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
        (aeval ![aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₁,
            aux_sym_7919 (aux_sym_1256.aux_sym_7932 p) (fun b j' => ((AuxNs2444.y b j' : AuxNs2444 N q d), i)) j₂] h))
    (δ₀ := d * (aux_sym_8498 N q d t + (auxDef_9536 N q d t : ℝ) + auxDef_12297 N q d t))
        (b := auxDef_3018 N (aux_sym_4757 N q t) (auxDef_9536 N q d t))
    (fun ch hch => aux_sym_5024 ch hch)
        ⟨(0, 0), by
            simp only [aux_sym_377, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i aux_sym_8611 hNN => by
      obtain ⟨hb, h_step_21164, h_step_8747, h_step_29025, h_step_25127, aux_sym_4348⟩ :=
          h_step_29849 p (aux_sym_1256.aux_sym_7932 p) (AuxNs2444 N q d × Fin d) N (aux_sym_4757 N q t)
        (auxDef_9536 N q d t) (fun b j => ((AuxNs2444.y b j : AuxNs2444 N q d), i)) hN (hinj i)
        (lt_of_le_of_lt h_step_42186 hp) (P0 i) (γ i) (h_step_55961 i) (h_step_31430 i) (hds i) aux_sym_8611
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨h_step_8747, h_step_21164, h_step_29025, h_step_25127⟩, aux_sym_4348⟩)
  choose δ h_step_44936 h_step_36597 using fun i => (hG i).2
  refine ⟨fun i => mvpolyAevalDef_6 (aux_sym_4775 : (aux_sym_1256.aux_sym_7932 p)) (h i), δ,
    fun i => ⟨ne_zero_of_mvpoly_lem_28 _ (hG i).1, of_mvpoly_lem_167 _ (h_step_44936 i), h_step_36597 i⟩, ?_⟩
  have key := mem_of_witt_mvpoly_lem_10 hN σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ c h' h_step_49886 h_step_38114 h δ h_step_44936 h_step_36597 h_step_2030
  refine mem_of_submodule_lem_71 _ key ?_
  have hn3 : ((d * (aux_sym_8498 N q d t + auxDef_9536 N q d t + auxDef_12297 N q d t) + d * auxDef_3018 N (aux_sym_4757 N q t)
      (auxDef_9536 N q d t) +
      d * auxDef_12147 N q d t : ℕ) : ℝ) ≤ auxDef_7079 N q d t u := by exact_mod_cast aux_sym_1186
  have h_step_29335 : ((d * ((N + 1) * auxDef_12147 N q d t) + d * (aux_sym_8498 N q d t + auxDef_12147 N q d t) : ℕ) : ℝ) ≤
      auxDef_7079 N q d t u := by
    exact_mod_cast aux_sym_9071
  push_cast at hn3 h_step_29335
  exact max_le (by linarith) (by linarith)

end aux_sym_4781.AuxNs4098.AuxNs2724
