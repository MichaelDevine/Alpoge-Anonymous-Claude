import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44
import Proofs.Polynomial.PolyRingHomAlgHom8
import Proofs.IntermediateField.IntermediateFieldValuationLogEqZero

noncomputable section
namespace aux_sym_5167.aux_sym_7037
open AuxNs6291 AuxNs6088
open scoped NNReal Classical IntermediateField

theorem aux_sym_9576 : auxDef_2289 := by
  intro aux_sym_5538 aux_sym_3033 h_step_40272 L Ω _ _ _ τ hB r x h_step_21010 hlt
  have aux_sym_9774 := aux_sym_3033.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, h_step_14239, -⟩ := aux_sym_9774.level auxDef_1565 ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    h_step_14239 _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have h_step_42157 : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨h_step_25907, π, -, -, h_step_26621, h_step_47938, -⟩ := aux_sym_9774.aux_sym_7738 N
  haveI := h_step_25907
  obtain ⟨aux_sym_1581, hsN⟩ : ∃ aux_sym_1581 : Fin r → N.1, ∀ i, (aux_sym_1581 i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨aux_sym_10779, h_step_10498⟩ : ∃ aux_sym_10779 : Fin r → N.1, ∀ i, (aux_sym_10779 i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨h_step_33159, h_step_38341⟩ : ∃ h_step_33159 : N.1, (h_step_33159 : Ω) = τ := ⟨⟨τ, h_step_42157⟩, rfl⟩
  have h_step_31128 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have h_step_56166 : h_step_33159 ≠ 0 := fun h => h_step_31128 (by rw [← h_step_38341, h]; rfl)
  have hs : ∃ i, aux_sym_1581 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := h_step_21010.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, aux_sym_10779 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := h_step_21010.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := h_step_10498 ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨aux_sym_9779, hDs⟩ : ∃ D : AuxNs84 L N.1, ∀ P, D P = auxDef_4044 aux_sym_1581 hs P :=
    ⟨Finsupp.ofSupportFinite _ (aux_lem_8279 (k := L) aux_sym_5538 aux_sym_1581 hs), fun P => rfl⟩
  obtain ⟨AuxStruct54, h_step_21322⟩ : ∃ D : AuxNs84 L N.1, ∀ P, D P = auxDef_4044 aux_sym_10779 ht P :=
    ⟨Finsupp.ofSupportFinite _ (aux_lem_8279 (k := L) aux_sym_5538 aux_sym_10779 ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : aux_sym_9762 L N.1 => max 0 (-P.aux_sym_61 h_step_33159)).Finite :=
    (aux_sym_5538.fld_2726 L N.1 h_step_33159 h_step_56166).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨h_step_27508, h_step_14665⟩ : ∃ D : AuxNs84 L N.1, ∀ P, D P = max 0 (-P.aux_sym_61 h_step_33159) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : AuxNs84 L N.1), (∀ P, D P = auxDef_4044 a h P) →
      aux_decl_389 L τ (fun i => (a i : Ω)) = (D.aux_sym_377 : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := sum_eq_lem_105 D
    have e : (fun b : aux_sym_3292 L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.aux_sym_303 N :=
      funext fun b => by rw [hψ, hD]; exact log_i_sup_eq_lem aux_sym_9774 N π h_step_26621 a h b
    show aux_sym_181 (fun b : aux_sym_3292 L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (h_step_47938 ψ).2, hψs]
    rfl
  have aux_sym_4847 : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (aux_sym_1581 i : Ω) := funext fun i => (hsN i).symm
  have aux_sym_4369 : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (aux_sym_10779 i : Ω) := funext fun i => (h_step_10498 i).symm
  rw [aux_sym_4847, aux_sym_4369, hlm aux_sym_1581 hs aux_sym_9779 hDs, hlm aux_sym_10779 ht AuxStruct54 h_step_21322] at hlt
  have aux_sym_8921 : aux_sym_9779.aux_sym_377 < AuxStruct54.aux_sym_377 := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ h_step_27508.aux_sym_377 + 2 * (aux_sym_2928 L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(h_step_27508.aux_sym_377 + 2 * (aux_sym_2928 L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (h_step_27508.aux_sym_377 + 2 * (aux_sym_2928 L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : AuxNs84 L N.1, ∀ P, E P = n * AuxStruct54 P - n * aux_sym_9779 P - h_step_27508 P :=
    ⟨n • AuxStruct54 - n • aux_sym_9779 - h_step_27508, fun P => by simp⟩
  have h_step_41980 : E.aux_sym_377 = n * AuxStruct54.aux_sym_377 - n * aux_sym_9779.aux_sym_377 - h_step_27508.aux_sym_377 := by
    unfold AuxNs84.aux_sym_377
    have hsub : ∀ D ∈ [E, AuxStruct54, aux_sym_9779, h_step_27508], D.support ⊆ aux_sym_9779.support ∪ AuxStruct54.support ∪ h_step_27508.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [sum_eq_lem_934 E (hsub E (by simp)), sum_eq_lem_934 AuxStruct54 (hsub AuxStruct54 (by simp)), sum_eq_lem_934 aux_sym_9779 (hsub aux_sym_9779 (by simp)),
      sum_eq_lem_934 h_step_27508 (hsub h_step_27508 (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have h_step_1517 : 2 * (aux_sym_2928 L N.1 : ℤ) + 3 ≤ E.aux_sym_377 := by
    rw [h_step_41980]
    have h1 : aux_sym_9779.aux_sym_377 + 1 ≤ AuxStruct54.aux_sym_377 := aux_sym_8921
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have h_step_6363 := aux_sym_5538.fld_1690 L N.1 E (by linarith)
  have aux_sym_8036 : aux_sym_2217 L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h_step_6363
    push_cast at h_step_6363
    linarith
  obtain ⟨f, h_step_1990, aux_sym_706⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  have hfo := (aux_sym_5538.aux_sym_3971 L N.1 E f).1 h_step_1990
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he aux_sym_3877
    have htl' : aux_sym_10779 l ≠ 0 := fun h0 => aux_sym_3877 (by rw [← h_step_10498 l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * aux_sym_1581 i ^ n * h_step_33159 ^ e / aux_sym_10779 l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (aux_sym_1581 i : Ω) ^ n * (h_step_33159 : Ω) ^ e / (aux_sym_10779 l : Ω) ^ n = _
      rw [hsN i, h_step_10498 l, h_step_38341]
    rw [← hy]
    show algebraMap N.1 Ω (f * aux_sym_1581 i ^ n * h_step_33159 ^ e / aux_sym_10779 l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : aux_sym_9762 L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * aux_sym_1581 i ^ n * h_step_33159 ^ e / aux_sym_10779 l ^ n ∈ P.R
    rw [aux_sym_5538.aux_sym_1768 L N.1 P]
    unfold aux_sym_9762.aux_decl_218
    by_cases hsi : aux_sym_1581 i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have aux_sym_8683 : ∀ j, aux_sym_10779 j ≠ 0 → P.aux_sym_61 (aux_sym_10779 l) ≤ P.aux_sym_61 (aux_sym_10779 j) := by
      intro j hj
      have h_step_7966 : aux_sym_10779 j / aux_sym_10779 l ∈ P.R := by
        show aux_sym_10779 j / aux_sym_10779 l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (aux_sym_10779 j : Ω) / (aux_sym_10779 l : Ω) ∈ V
        rw [h_step_10498 j, h_step_10498 l]
        exact this
      have aux_sym_1561 := (aux_sym_5538.aux_sym_1768 L N.1 P _).1 h_step_7966
      unfold aux_sym_9762.aux_decl_218 at aux_sym_1561
      rcases aux_sym_1561 with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [aux_eq_lem_10546 aux_sym_5538 P hj htl'] at h0
        linarith
    have aux_sym_6822 : f * aux_sym_1581 i ^ n ≠ 0 := mul_ne_zero aux_sym_706 (pow_ne_zero _ hsi)
    have hnum : f * aux_sym_1581 i ^ n * h_step_33159 ^ e ≠ 0 := mul_ne_zero aux_sym_6822 (pow_ne_zero _ h_step_56166)
    rw [aux_eq_lem_10546 aux_sym_5538 P hnum (pow_ne_zero _ htl'), aux_lem_136 aux_sym_5538 P aux_sym_6822 (pow_ne_zero _ h_step_56166),
      aux_lem_136 aux_sym_5538 P aux_sym_706 (pow_ne_zero _ hsi), aux_lem_108 aux_sym_5538 P hsi, aux_lem_108 aux_sym_5538 P h_step_56166, aux_lem_108 aux_sym_5538 P htl']
    have h1 := hfo P
    unfold aux_sym_9762.aux_decl_218 at h1
    rcases h1 with h1 | h1
    · exact absurd h1 aux_sym_706
    rw [hE, hDs, h_step_21322, h_step_14665] at h1
    have h2 := aux_le_lem_8122 aux_sym_1581 hs P hsi
    have h3 : auxDef_4044 aux_sym_10779 ht P ≤ -P.aux_sym_61 (aux_sym_10779 l) := aux_le_lem_835 aux_sym_10779 ht P fun j hj => by
      have := aux_sym_8683 j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.aux_sym_61 h_step_33159) + (e : ℤ) * P.aux_sym_61 h_step_33159 := by
      have hm1 := le_max_left (0 : ℤ) (-P.aux_sym_61 h_step_33159)
      have aux_sym_3668 := le_max_right (0 : ℤ) (-P.aux_sym_61 h_step_33159)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (auxDef_4044 aux_sym_1581 hs P + P.aux_sym_61 (aux_sym_1581 i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have aux_sym_10106 : (0 : ℤ) ≤ n * (-P.aux_sym_61 (aux_sym_10779 l) - auxDef_4044 aux_sym_10779 ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases aux_sym_3877 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd aux_sym_3877 h⟩
    · obtain ⟨G, hG⟩ := alg_hom_subring_mem_lem_2 _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) aux_sym_3877)
      exact ⟨G, fun _ => hG⟩
  choose G h_step_28050 using hG
  obtain ⟨h_step_55752, h_step_45717⟩ : ∃ h_step_55752 : List L, ∀ T, ∀ a ∈ G T, a ∈ h_step_55752 :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have aux_sym_446 : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ h_step_55752} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_step_55752.getD i 0)) (u / 2)
        else aux_sym_23 r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, aux_sym_23, h2]
  have h_step_35614 : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      AuxNs306 M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_step_55752.getD i 0)) (u / 2)
          else aux_sym_23 r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases aux_sym_3877 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd aux_sym_3877 h⟩
    have h2 := aux_lem_391 (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (h_step_55752.getD i 0)) (u / 2) else aux_sym_23 r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, aux_sym_446 _ (alg_hom_subring_le_of_list_lem _ (h_step_45717 T) a.2)⟩, rfl⟩) (h_step_28050 T aux_sym_3877)
    obtain ⟨M, hM⟩ := (h_step_40272.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using h_step_35614
  refine ⟨n, Finset.univ.sup M, fun i => h_step_55752.getD i 0, ?_⟩
  unfold auxDef_55
  refine ⟨(f : Ω), fun h0 => aux_sym_706 (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases aux_sym_3877 : x (2 * l + 1) = 0
  · exact Or.inl aux_sym_3877
  · exact Or.inr (h_step_40272.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) aux_sym_3877))

end aux_sym_5167.aux_sym_7037
