import Proofs.General.AuxLemmas639
import Proofs.NumberField.NumberFieldPlaceMvpolyLe26
import Proofs.NumberField.NumberFieldPlaceLog
import Proofs.NumberField.NumberFieldPlaceIdealNe

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module aux_sym_5167.AuxNs5216.AuxNs5170

namespace aux_sym_5167.AuxNs5216.AuxNs5170

def auxDef_12090 {K L : Type} {n M c s : ℕ} : AuxNs306 K L n M c s → ℕ
  | .integer n => n + 2
  | _ => 1

end aux_sym_5167.AuxNs5216.AuxNs5170

namespace aux_sym_5167.AuxNs5216

theorem aux_lem_30013 : auxDef_2533 := by
  intro compactness aux_sym_6571 aux_sym_9528 aux_sym_8212 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ h_step_23817 hbase
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := compactness K (AuxNs5881 Δ P) (finsetDef_232 Δ P ι m f) (auxDef_9224 Δ P) fun O =>
    let ⟨c, _, hA, hB⟩ := aux_lem_21353 Δ P ι m f aux_sym_8212 h_step_23817 hbase O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_step_22970, -⟩ := aux_sym_8212 k K Y Δ p m τ f P ι h τ₀ f₀ h_step_23817 hbase ⊤ fun _ => trivial
  set U : Finset (Fin P.n → P.K) :=
    insert u₀ ((s.filter (AuxNs91 Δ P)).biUnion fun c => (aux_sym_288 Δ P c).toFinset) with h_step_6651
  have hU : ∀ u ∈ U, P.aux_sym_10671 u ≠ 0 := by
    intro u hu
    rw [h_step_6651, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact h_step_22970
    · exact aux_ne_zero_lem_286 Δ P (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have h_step_43743 : ∀ c ∈ s, ∀ u, AuxNs91 Δ P c → aux_sym_288 Δ P c = some u → u ∈ U := fun c hc u aux_sym_6589 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, aux_sym_6589⟩, Option.mem_toFinset.2 hu⟩)
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ auxDef_9224 Δ P c, O.valuation b < 1) → AuxNs91 Δ P c := by
    intro O c hB
    by_contra aux_sym_6589
    have := hB 1 (by simp [auxDef_9224, aux_sym_6589])
    simp at this
  set e := U.equivFin
  set aux_sym_10153 : Fin U.card → Fin P.n → P.K := fun β => (e.symm β).1 with h_step_30820
  have h_step_22072 : ∀ β, P.aux_sym_10671 (aux_sym_10153 β) ≠ 0 := fun β => hU _ (e.symm β).2
  have h_step_20027 : ∀ β i, aux_sym_10153 β i ≠ 0 := by
    intro β i h0
    apply h_step_22072 β
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [h0]
  have hcov : ∀ (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) → ∀ i,
      ∃ β, f i / (ι (P.aux_sym_10671 (aux_sym_10153 β))) ^ m ∈ O := by
    intro O hQ i
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have aux_sym_6589 := hvalid O c hB
    cases hfr : aux_sym_288 Δ P c with
    | none =>
      obtain ⟨n, rfl⟩ := aux_eq_lem_12301 Δ P hfr
      exfalso
      have h1 : O.valuation ((n + 2 : ℕ) : K) < 1 := hB _ (by simp [auxDef_9224, aux_sym_6589, finsetDef_55])
      have h2 : (((n + 2 : ℕ) : K))⁻¹ ∈ O := by simpa using hQ ((n + 2 : ℚ))⁻¹
      have h3 : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have h4 := (O.valuation_le_one_iff _).2 h2
      have h5 : O.valuation (((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K))⁻¹) < 1 := by
        rw [map_mul]
        calc O.valuation ((n + 2 : ℕ) : K) * O.valuation (((n + 2 : ℕ) : K))⁻¹
            ≤ O.valuation ((n + 2 : ℕ) : K) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [mul_inv_cancel₀ h3, map_one] at h5
      exact lt_irrefl _ h5
    | some u =>
      refine ⟨e ⟨u, h_step_43743 c hc u aux_sym_6589 hfr⟩, ?_⟩
      simp only [h_step_30820, Equiv.symm_apply_apply]
      exact aux_mem_lem_2310 Δ P ι m f aux_sym_6589 hfr hA hB i
  have hg : ∀ β, (ι (P.aux_sym_10671 (aux_sym_10153 β))) ^ m ≠ 0 := fun β => pow_ne_zero _ ((map_ne_zero ι).2 (h_step_22072 β))
  choose aux_sym_10252 aux_sym_4453 aux_sym_5273 hNB hCB using fun i => aux_sym_9528 K (Fin U.card)
    (fun β => (ι (P.aux_sym_10671 (aux_sym_10153 β))) ^ m) (f i) hg (fun O hO => hcov O hO i)
  choose h_step_8005 h_step_29827 using Δ.proper
  have aux_sym_706 : f 0 ≠ 0 := by
    intro h0
    apply h_step_23817.2.1.1
    simp [aux_decl_196, h0]
  set h_step_4671 : ℕ := ∏ i, aux_sym_4453 i with h_step_10403
  have h_step_19896 : 0 < h_step_4671 := Finset.prod_pos fun i _ => hNB i
  set aux_sym_7783 : ℝ := 1 + ∑ i, (aux_sym_5273 i : ℝ) with h_step_12434
  have h_step_24866 : ∀ i, (aux_sym_5273 i : ℝ) ≤ aux_sym_7783 := fun i => by
    have := Finset.single_le_sum (f := fun i => (aux_sym_5273 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have h_step_21237 : 1 ≤ aux_sym_7783 := by
    have : 0 ≤ ∑ i, (aux_sym_5273 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have h_step_14921 : 0 < aux_sym_7783 := by linarith
  set L : ℕ := ∏ c ∈ s, auxDef_12090 c with hL
  have h_step_6474 : 0 < L := Finset.prod_pos fun c _ => by cases c <;> simp [auxDef_12090]
  set K1 : ℝ := m + Real.log aux_sym_7783 / Real.log 2 with hK1
  have h_step_1616 : 0 ≤ K1 := by
    have := Real.log_nonneg h_step_21237
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set G : Finset K := Finset.univ.biUnion aux_sym_10252 ∪ s.biUnion (fun c => finsetDef_232 Δ P ι m f c ∪ auxDef_9224 Δ P c) ∪
    Finset.univ.image Y.x ∪ Finset.univ.image (fun i => (Y.x i)⁻¹) ∪
    Finset.univ.image (fun aux_sym_6436 : Fin Δ.count × Fin Δ.size => aevalDef_34 Δ aux_sym_6436.1 aux_sym_6436.2) ∪
    Finset.univ.image (fun j => (aevalDef_34 Δ j (h_step_8005 j))⁻¹) ∪ Finset.univ.image f ∪ {(f 0)⁻¹} ∪
    Finset.univ.biUnion (fun β => {ι (P.aux_sym_10671 (aux_sym_10153 β)), (ι (P.aux_sym_10671 (aux_sym_10153 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (aux_sym_10153 β i)) ∪ Finset.univ.image (fun i => (ι (aux_sym_10153 β i))⁻¹)) with h_step_15761
  refine ⟨U.card, aux_sym_10153, G, Real.log aux_sym_7783 + K1 * Real.log L + Real.log h_step_4671, h_step_22072, ?_⟩
  intro F _ _ _ z hG hk
  have h_step_14916 : ∀ i, ∀ a ∈ aux_sym_10252 i, a ∈ z.A := fun i a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)))))))))
  have aux_sym_7235 : ∀ c ∈ s, ∀ a ∈ finsetDef_232 Δ P ι m f c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_left _ ha⟩)))))))))
  have aux_sym_8287 : ∀ c ∈ s, ∀ a ∈ auxDef_9224 Δ P c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_right _ ha⟩)))))))))
  have aux_sym_4537 : ∀ i, Y.x i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))))))
  have h_step_22784 : ∀ i, (Y.x i)⁻¹ ∈ z.A := fun i =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (Y.x i)⁻¹) (Finset.mem_univ i))))))))
  have aux_sym_6829 : ∀ j l, aevalDef_34 Δ j l ∈ z.A := fun j l =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun aux_sym_6436 : Fin Δ.count × Fin Δ.size => aevalDef_34 Δ aux_sym_6436.1 aux_sym_6436.2) (Finset.mem_univ (j, l))))))))
  have mE' : ∀ j, (aevalDef_34 Δ j (h_step_8005 j))⁻¹ ∈ z.A := fun j =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (aevalDef_34 Δ j (h_step_8005 j))⁻¹) (Finset.mem_univ j))))))
  have aux_sym_2417 : ∀ i, f i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : (f 0)⁻¹ ∈ z.A := hG _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have aux_sym_1920 : ∀ β, ∀ a ∈ ({ι (P.aux_sym_10671 (aux_sym_10153 β)), (ι (P.aux_sym_10671 (aux_sym_10153 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (aux_sym_10153 β i)) ∪ Finset.univ.image (fun i => (ι (aux_sym_10153 β i))⁻¹) : Finset K),
      a ∈ z.A := fun β a ha => hG _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩))
  have h_step_20234 : ∀ β, ι (P.aux_sym_10671 (aux_sym_10153 β)) ∈ z.A := fun β => aux_sym_1920 β _ (by simp)
  have h_step_42823 : ∀ β, (ι (P.aux_sym_10671 (aux_sym_10153 β)))⁻¹ ∈ z.A := fun β => aux_sym_1920 β _ (by simp)
  have mu : ∀ β i, ι (aux_sym_10153 β i) ∈ z.A := fun β i => aux_sym_1920 β _ (by simp)
  have mu' : ∀ β i, (ι (aux_sym_10153 β i))⁻¹ ∈ z.A := fun β i => aux_sym_1920 β _ (by simp)
  set J : Fin U.card → F := fun β => z.val (ι (P.aux_sym_10671 (aux_sym_10153 β))) with h_step_5234
  set aux_sym_5124 : Fin U.card → Fin P.n → F := fun β i => z.val (ι (aux_sym_10153 β i)) with h_step_38628
  set aux_sym_5721 : Fin (Y.M + 1) → F := fun i => z.val (Y.x i) with h_step_42522
  have h_step_9750 : ∀ β, J β ≠ 0 := fun β => aux_lem_253 z (h_step_20234 β) (h_step_42823 β) ((map_ne_zero ι).2 (h_step_22072 β))
  have hUne : ∀ β i, aux_sym_5124 β i ≠ 0 := fun β i => aux_lem_253 z (mu β i) (mu' β i) ((map_ne_zero ι).2 (h_step_20027 β i))
  have h_step_6982 : z.val (f 0) ≠ 0 := aux_lem_253 z (aux_sym_2417 0) mf' aux_sym_706
  have h_step_48803 : ∀ i, aux_sym_5721 i ≠ 0 := fun i => aux_lem_253 z (aux_sym_4537 i) (h_step_22784 i) (Y.x_ne i)
  have h_step_34158 : ∀ j l, aeval aux_sym_5721 (Δ.eqn j l) = z.val (aevalDef_34 Δ j l) := fun j l =>
    ((aeval_eq_of_mvpoly_lem_144 z hk Y.x aux_sym_4537 (Δ.eqn j l)).2).symm
  have h_step_39519 : ∀ j, ∃ l, aeval aux_sym_5721 (Δ.eqn j l) ≠ 0 := fun j =>
    ⟨h_step_8005 j, by rw [h_step_34158]; exact aux_lem_253 z (aux_sym_6829 j (h_step_8005 j)) (mE' j) (h_step_29827 j)⟩
  have h_step_34777 : ∀ β, z.val ((ι (P.aux_sym_10671 (aux_sym_10153 β))) ^ m) = J β ^ m := fun β => aux_lem_531 z (h_step_20234 β) m
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_step_25037 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose aux_sym_3723 h_step_25709 using fun w : FinitePlace F => aux_sym_6571 K F z w.1 (hna w)
  choose aux_sym_4323 h_step_41142 h_step_39444 h_step_22268 using fun w => hs (aux_sym_3723 w)
  have h_step_10877 : ∀ w, AuxNs91 Δ P (aux_sym_4323 w) := fun w => hvalid _ _ (h_step_22268 w)
  set aux_sym_5289 : FinitePlace F → Fin U.card := fun w => if hfr : (aux_sym_288 Δ P (aux_sym_4323 w)).isSome then
    e ⟨(aux_sym_288 Δ P (aux_sym_4323 w)).get hfr, h_step_43743 _ (h_step_41142 w) _ (h_step_10877 w) (Option.some_get hfr).symm⟩ else h_step_25037 w with h_step_45751
  have h_step_12667 : ∀ w : FinitePlace F, Real.log 2 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w => by
    have h1 := ideal_lt_lem w
    have h2 : (2 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      have : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast h1
      exact_mod_cast this
    exact Real.log_le_log (by norm_num) h2
  have h_step_39324 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    le_trans (Real.log_nonneg (by norm_num)) (h_step_12667 w)
  set T : FinitePlace F → ℝ := fun w => Real.log (w (J (aux_sym_5289 w))) -
    if ∃ i, w (aux_sym_5124 (aux_sym_5289 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_step_53689
  set aux_sym_5701 : FinitePlace F → ℝ := fun w =>
    if Δ.numberFieldPlaceIdealDef_5 aux_sym_5721 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_step_14944
  set aux_sym_2678 : FinitePlace F → ℝ := fun w =>
    (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      -Real.log (w (h_step_4671 : F)) with h_step_40025
  have h_step_48686 : (h_step_4671 : F) ≠ 0 := by exact_mod_cast h_step_19896.ne'
  have h_step_35341 : ∀ w : FinitePlace F, 0 < w (h_step_4671 : F) := fun w => FinitePlace.pos_iff.2 h_step_48686
  have h_step_41043 : ∀ w, 0 ≤ aux_sym_2678 w := fun w => by
    have h1 : Real.log (w (h_step_4671 : F)) ≤ 0 := Real.log_nonpos (h_step_35341 w).le (aux_sym_10893 w _)
    have h2 : 0 ≤ (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      split_ifs
      · exact mul_nonneg h_step_1616 (h_step_39324 w)
      · exact le_rfl
    simp only [h_step_40025]
    linarith
  have h_step_35973 : ∀ (a : AbsoluteValue F ℝ) (β : Fin U.card), (∀ γ, a (J γ) ≤ a (J β)) → ∀ i,
      a (aux_sym_4453 i) * a (z.val (f i)) ≤ aux_sym_5273 i * a (J β) ^ m := by
    intro a β hβ i
    refine (hCB i F z (h_step_14916 i) a).trans ?_
    gcongr
    refine ciSup_le fun γ => ?_
    rw [h_step_34777, map_pow]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hβ γ) m
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ m * Real.log (v (J (aI v))) + Real.log aux_sym_7783 := by
    intro v
    refine (log_i_sup_le_lem v.1 (fun i => z.val (f i)) h_step_6982 one_pos h_step_14921 (v.pos_iff.2 (h_step_9750 _)) m fun i => ?_).trans
      (by simp only [Real.log_one, sub_zero]; linarith)
    have h1 := h_step_35973 v.1 (aI v) (haI v) i
    have h2 : (1 : ℝ) ≤ v.1 (aux_sym_4453 i) := by
      rw [show v.1 (aux_sym_4453 i : F) = v (aux_sym_4453 i : F) from rfl, eq_of_place_lem_76]
      exact_mod_cast hNB i
    have h3 : 0 ≤ v.1 (z.val (f i)) := AbsoluteValue.nonneg _ _
    have h4 : 0 ≤ v.1 (J (aI v)) ^ m := pow_nonneg (AbsoluteValue.nonneg _ _) m
    calc 1 * v.1 (z.val (f i)) ≤ v.1 (aux_sym_4453 i) * v.1 (z.val (f i)) := by gcongr
      _ ≤ aux_sym_5273 i * v.1 (J (aI v)) ^ m := h1
      _ ≤ aux_sym_7783 * v.1 (J (aI v)) ^ m := by gcongr; exact h_step_24866 i
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * T w + m * aux_sym_5701 w + aux_sym_2678 w := by
    intro w
    have h_step_42922 : Real.log (w (J (aux_sym_5289 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ T w := by
      simp only [h_step_53689]
      split_ifs <;> linarith [h_step_39324 w]
    have h_step_3537 : 0 ≤ aux_sym_5701 w := by
      simp only [h_step_14944]
      split_ifs
      exacts [h_step_39324 w, le_rfl]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hfr : (aux_sym_288 Δ P (aux_sym_4323 w)).isSome
    · obtain ⟨u, hu⟩ : ∃ u, aux_sym_288 Δ P (aux_sym_4323 w) = some u := Option.isSome_iff_exists.1 hfr
      have h_step_29053 : (aux_sym_288 Δ P (aux_sym_4323 w)).get hfr = u := Option.some_injective _ (by rw [Option.some_get, hu])
      have h_step_32617 : aux_sym_10153 (aux_sym_5289 w) = u := by simp [h_step_45751, hfr, h_step_30820, h_step_29053]
      have h_step_4910 : ∀ a ∈ finsetDef_232 Δ P ι m f (aux_sym_4323 w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        ⟨aux_sym_7235 _ (h_step_41142 w) a ha, (h_step_25709 w a (aux_sym_7235 _ (h_step_41142 w) a ha)).1.1 (h_step_39444 w a ha)⟩
      have h_step_32377 : ∀ b ∈ auxDef_9224 Δ P (aux_sym_4323 w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        ⟨aux_sym_8287 _ (h_step_41142 w) b hb, (h_step_25709 w b (aux_sym_8287 _ (h_step_41142 w) b hb)).2.1 (h_step_22268 w b hb)⟩
      have h_step_50648 : ι (P.aux_sym_10671 u) ∈ z.A := h_step_32617 ▸ h_step_20234 (aux_sym_5289 w)
      have h_step_18714 : (ι (P.aux_sym_10671 u))⁻¹ ∈ z.A := h_step_32617 ▸ h_step_42823 (aux_sym_5289 w)
      have key := aux_lem_5742 Δ P ι m f z w (aux_sym_4323 w) u (h_step_10877 w) hu hk h_step_4910 h_step_32377 aux_sym_2417 h_step_6982 h_step_50648 h_step_18714 aux_sym_4537 h_step_22784 aux_sym_6829
      have hT : T w = Real.log (w (z.val (ι (P.aux_sym_10671 u)))) -
          if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [h_step_53689, h_step_5234, h_step_38628, h_step_32617]
      rw [hT]
      linarith [h_step_41043 w]
    · have h_step_28823 : aux_sym_288 Δ P (aux_sym_4323 w) = none := Option.not_isSome_iff_eq_none.1 hfr
      obtain ⟨n, hn⟩ := aux_eq_lem_12301 Δ P h_step_28823
      have h_step_32617 : aux_sym_5289 w = h_step_25037 w := by simp [h_step_45751, hfr]
      have hnB : ((n + 2 : ℕ) : K) ∈ auxDef_9224 Δ P (aux_sym_4323 w) := by
        have aux_sym_6589 := h_step_10877 w
        rw [hn] at aux_sym_6589 ⊢
        simp [auxDef_9224, finsetDef_55, aux_sym_6589]
      have hnA := aux_sym_8287 _ (h_step_41142 w) _ hnB
      have hn1 : w (z.val ((n + 2 : ℕ) : K)) < 1 := (h_step_25709 w _ hnA).2.1 (h_step_22268 w _ hnB)
      have aux_sym_1515 : z.val ((n + 2 : ℕ) : K) = ((n + 2 : ℕ) : F) := by
        have := hk ((n + 2 : ℕ) : k)
        simpa only [map_natCast] using this
      rw [aux_sym_1515] at hn1
      have aux_sym_9303 : w (L : F) < 1 := by
        have hmem : aux_sym_4323 w ∈ s := h_step_41142 w
        have h2 : auxDef_12090 (aux_sym_4323 w) = n + 2 := by rw [hn]; rfl
        rw [hL, ← Finset.mul_prod_erase s _ hmem, Nat.cast_mul, map_mul, h2]
        have h1 : w ((∏ c ∈ s.erase (aux_sym_4323 w), auxDef_12090 c : ℕ) : F) ≤ 1 := aux_sym_10893 w _
        have h3 : 0 ≤ w ((n + 2 : ℕ) : F) := apply_nonneg w _
        calc w ((n + 2 : ℕ) : F) * w ((∏ c ∈ s.erase (aux_sym_4323 w), auxDef_12090 c : ℕ) : F)
            ≤ w ((n + 2 : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left h1 h3
          _ < 1 := by rwa [mul_one]
      have aux_sym_7917 : ∀ i, w (h_step_4671 : F) * w (z.val (f i)) ≤ aux_sym_7783 * w (J (h_step_25037 w)) ^ m := by
        intro i
        have h1 := h_step_35973 w.1 (h_step_25037 w) (hbmax w) i
        have h2 : w (h_step_4671 : F) ≤ w (aux_sym_4453 i : F) := by
          rw [h_step_10403, ← Finset.mul_prod_erase Finset.univ aux_sym_4453 (Finset.mem_univ i), Nat.cast_mul, map_mul]
          have h4 := aux_sym_10893 w (∏ j ∈ Finset.univ.erase i, aux_sym_4453 j)
          have h5 : 0 ≤ w (aux_sym_4453 i : F) := apply_nonneg w _
          calc w (aux_sym_4453 i : F) * w ((∏ j ∈ Finset.univ.erase i, aux_sym_4453 j : ℕ) : F) ≤ w (aux_sym_4453 i : F) * 1 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = w (aux_sym_4453 i : F) := mul_one _
        have aux_sym_10106 : 0 ≤ w (z.val (f i)) := apply_nonneg w _
        have h7 : 0 ≤ w (J (h_step_25037 w)) ^ m := pow_nonneg (apply_nonneg w _) m
        calc w (h_step_4671 : F) * w (z.val (f i)) ≤ w (aux_sym_4453 i : F) * w (z.val (f i)) :=
              mul_le_mul_of_nonneg_right h2 aux_sym_10106
          _ ≤ aux_sym_5273 i * w (J (h_step_25037 w)) ^ m := h1
          _ ≤ aux_sym_7783 * w (J (h_step_25037 w)) ^ m := mul_le_mul_of_nonneg_right (h_step_24866 i) h7
      have key := log_i_sup_le_lem w.1 (fun i => z.val (f i)) h_step_6982 (h_step_35341 w) h_step_14921 (w.pos_iff.2 (h_step_9750 _)) m aux_sym_7917
      have h_step_11344 : Real.log aux_sym_7783 ≤ Real.log aux_sym_7783 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact mul_le_mul_of_nonneg_left (h_step_12667 w) (Real.log_nonneg h_step_21237)
      have h_step_9502 : aux_sym_2678 w = K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + -Real.log (w (h_step_4671 : F)) := by
        simp only [h_step_40025, aux_sym_9303, ↓reduceIte]
      rw [h_step_32617] at h_step_42922
      have e1 : (m : ℝ) * (Real.log (w (J (h_step_25037 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ m * T w :=
        mul_le_mul_of_nonneg_left h_step_42922 hm0
      have e2 : 0 ≤ (m : ℝ) * aux_sym_5701 w := mul_nonneg hm0 h_step_3537
      have aux_sym_7858 : K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          Real.log aux_sym_7783 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [hK1]; ring
      have aux_sym_755 : (m : ℝ) * (Real.log (w (J (h_step_25037 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
          m * Real.log (w (J (h_step_25037 w))) - m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_sub _ _ _
      have aux_sym_4918 : Real.log (⨆ i, w (z.val (f i))) ≤
          Real.log aux_sym_7783 + m * Real.log (w (J (h_step_25037 w))) - Real.log (w (h_step_4671 : F)) := key
      rw [h_step_9502]
      linarith
  have aux_sym_9572 : T.support.Finite := by
    rw [h_step_53689]
    convert place_ideal_ne_of_number_field_lem J aux_sym_5124 h_step_9750 hUne aux_sym_5289
  have h_step_4617 : aux_sym_5701.support.Finite := (place_of_aeval_lem Δ aux_sym_5721 h_step_48803 h_step_39519).subset fun w hw => by
    by_contra hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hw (by simp only [h_step_14944, hb, ↓reduceIte])
  have aux_sym_4735 : (fun w : FinitePlace F => if w (L : F) < 1 then
      K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite :=
    (place_lt_lem (F := F) L h_step_6474).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc
      exact hw (by simp only [hc, ↓reduceIte])
  have aux_sym_2947 : (fun w : FinitePlace F => -Real.log (w (h_step_4671 : F))).support.Finite :=
    (FinitePlace.hasFiniteMulSupport h_step_48686).subset fun w hw => by
      by_contra hc
      apply hw
      have : w (h_step_4671 : F) = 1 := by simpa [Function.mem_mulSupport] using hc
      simp [this]
  have h_step_54766 : aux_sym_2678.support.Finite := (aux_sym_4735.union aux_sym_2947).subset (Function.support_add _ _)
  have h_step_25893 : (fun w => (m : ℝ) * T w).support.Finite := aux_sym_9572.subset (Function.support_mul_subset_right _ _)
  have h_step_9677 : (fun w => (m : ℝ) * aux_sym_5701 w).support.Finite := h_step_4617.subset (Function.support_mul_subset_right _ _)
  have h_step_33954 : (fun w => (m : ℝ) * T w + m * aux_sym_5701 w).support.Finite :=
    (h_step_25893.union h_step_9677).subset (Function.support_add _ _)
  have hsupp : (fun w => m * T w + m * aux_sym_5701 w + aux_sym_2678 w).support.Finite :=
    (h_step_33954.union h_step_54766).subset (Function.support_add _ _)
  have hx : (fun i => z.val (f i)) ≠ 0 := fun h0 => h_step_6982 (congr_fun h0 0)
  refine ⟨aI, aux_sym_5289, (sum_le_of_i_sup_lem hx _ _ hsupp hinf hfin).trans ?_⟩
  have aux_sym_6822 : aux_sym_5267 J aux_sym_5124 aI aux_sym_5289 = ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w := by
    unfold aux_sym_5267
    rw [h_step_53689]
    try congr!
  have hbc : Δ.auxDef_3628 aux_sym_5721 = ∑ᶠ w, aux_sym_5701 w := by
    simp only [AuxNs4000.auxDef_3628, h_step_14944, finsum_eq_if]
  have hsum : ∑ᶠ w, ((m : ℝ) * T w + m * aux_sym_5701 w + aux_sym_2678 w) = m * ∑ᶠ w, T w + m * ∑ᶠ w, aux_sym_5701 w + ∑ᶠ w, aux_sym_2678 w := by
    rw [finsum_add_distrib h_step_33954 h_step_54766, finsum_add_distrib h_step_25893 h_step_9677, mul_finsum, mul_finsum]
  have h_step_6095 := place_finrank_le_lem_6 (F := F) L h_step_6474
  have h_step_27560 : ∑ᶠ w, aux_sym_2678 w ≤ K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log h_step_4671 := by
    simp only [h_step_40025]
    rw [finsum_add_distrib aux_sym_4735 aux_sym_2947, place_finrank_eq_lem_5 h_step_4671 h_step_19896]
    have : ∑ᶠ w : FinitePlace F, (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
        K1 * ∑ᶠ (w : FinitePlace F) (_ : w (L : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
      rw [mul_finsum]
      refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      split_ifs <;> simp
    rw [this]
    have := mul_le_mul_of_nonneg_left h_step_6095 h_step_1616
    linarith
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_42457 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (m * Real.log (v (J (aI v))) + Real.log aux_sym_7783) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + Real.log aux_sym_7783 * finrank ℚ F := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, h_step_42457, aux_sym_6822, hbc]
  have e1 : (Real.log aux_sym_7783 + K1 * Real.log L + Real.log h_step_4671) * finrank ℚ F =
      Real.log aux_sym_7783 * finrank ℚ F + K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log h_step_4671 := by ring
  have e2 : (m : ℝ) * (∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + m * ∑ᶠ w, T w := mul_add _ _ _
  rw [e1, e2]
  linarith

end aux_sym_5167.AuxNs5216
