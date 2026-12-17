module

public import Proofs.General.Nnreal33
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Finset.ExpLogNnrealDefs
public import Proofs.Finset.ExpLogNnrealLe11
public import Proofs.ZMod.ZmodLogSqrtBijective
public import Proofs.General.ExpLogNnreal6
public import Proofs.Metric.ZmodDistLogLe3
public import Proofs.Finset.LogSqrtNnrealLe3
public import Proofs.Metric.ZmodDistLogMem
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Metric.DistNnrealEq6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

theorem log_sqrt_le_lem_60 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ aux_sym_2312 : ℝ, 0 < aux_sym_2312 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → AuxNs6111 η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ aux_sym_2312 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : AuxStruct23 w sc h η (fun α => aux_sym_2427.aux_decl_583 (g α)) (fun _ => 2 ^ side) D (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + aux_sym_7357.aux_decl_302 sc 5),
    aux_sym_7357.AuxNs6750 sc (fun α => (aux_sym_2427.aux_decl_583 (g α)).aux_sym_3831 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (2 * δ + aux_sym_7357.aux_decl_302 sc 5) →
    Nonempty (AuxStruct309 w sc h η (σ₁ × Fin N) (fun α => g (Sum.inl α.1)) (2 ^ side)
      (N * D - N * h * (∑ i : σ₀, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g (Sum.inr i))) η m 0 (logDef_54 η)) * (side * Real.log 2) +
        C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + aux_sym_7357.aux_decl_302 sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c₀ * Real.log sc.T) (C * δ + aux_sym_7357.aux_decl_302 sc 9)) := by
  obtain ⟨c₀, h_step_3064⟩ := AuxNs200.zmod_dist_le_lem_35 hH
  obtain ⟨h_step_22002, h_step_51115⟩ := AuxNs819.log_le_lem_732 c₀
  obtain ⟨h_step_29579, h_step_45809⟩ := AuxNs819.log_le_lem_40 hH c₀
  obtain ⟨h_step_31684, aux_sym_10051⟩ := AuxNs1851.zmod_dist_le_lem_24 hH
  obtain ⟨h_step_23946, h_step_10881⟩ := AuxNs1851.log_sqrt_le_lem_80 c₀
  refine ⟨h_step_22002 + h_step_29579 + h_step_31684 + h_step_23946, fun aux_sym_2312 hKc => ?_⟩
  obtain ⟨C, aux_sym_9197, aux_sym_1206⟩ := h_step_10881 aux_sym_2312 hKc
  refine ⟨C, aux_sym_9197, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := h_step_51115 ce (by omega)
  obtain ⟨c₂, aux_sym_5952⟩ := h_step_45809 ce (by omega)
  obtain ⟨c₃, h_step_12434⟩ := aux_sym_10051 ce (by omega)
  obtain ⟨c₄, hN⟩ := aux_sym_1206 ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + 20, fun c hc => ?_⟩
  intro Θ B x w sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hS hn h_step_49494 aux_sym_446 hm h_step_38639 hg hK hN1 hN2 hz hq hη
    hD h_step_22190 hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 s h_step_46904
  haveI : Nonempty (σ₁ ⊕ σ₀) := ⟨Sum.inl (Classical.arbitrary σ₁)⟩
  have hh : 0 < h := lt_of_lt_of_le (by have := sc.aux_sym_5686; positivity) hS.fld_2143
  have h_step_25833 : 0 < η := h_step_49494.aux_sym_10092
  have aux_sym_600 : η ≤ 1 / 50 := h_step_49494.aux_sym_6187.trans (by norm_num)
  have hβ : (AuxNs5409.expDef_68 hh h_step_25833 aux_sym_600 0 (logDef_54 η)).β = h := by simp [AuxNs5409.expDef_68]
  have hP : ∀ α, (aux_sym_2427.aux_decl_583 (g α)).AuxNs149 m 0 (logDef_54 η) := fun α =>
    AuxNs1851.aux_lem_24601 h_step_25833 (hg α) (fun k hk => h_step_38639 α k hk)
  have aux_sym_11007 : AuxNs819.LogCardStruct2 ce c Θ B x sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
      (fun α => aux_sym_2427.aux_decl_583 (g α)) (fun _ => side) U :=
    ⟨hS, hn, h_step_49494, inferInstance, by linarith [h_step_49494.names, h_step_49494.ge], hN1, hN2, by exact_mod_cast hm, hP,
      fun _ => le_rfl, fun _ => hq, hz, hη, aux_sym_446, aux_sym_8118⟩
  obtain ⟨h_step_50137, h_step_8966, ⟨Ω, h_step_42902⟩, h_step_42760⟩ := hR c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀)
    (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => aux_sym_2427.aux_decl_583 (g α)) (fun _ => side) U hh h_step_25833 aux_sym_600 aux_sym_11007
  obtain ⟨h_step_35628, hM1, hM2, hM3, aux_sym_9862, h_step_7959, h5, h_step_48334, h_step_29410⟩ := aux_sym_5952 c (by omega) Θ B x w sc h η n m
    (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => aux_sym_2427.aux_decl_583 (g α)) (fun _ => side) U aux_sym_11007
  obtain ⟨⟨h_step_16095, h_step_50435, h_step_23253, h_step_12125, h_step_19742, h_step_1704⟩, ⟨aux_sym_3207, aux_sym_2544, h_step_53914, h_step_6350, h_step_18260, h_step_5700, h_step_10442, h_step_14900⟩, aux_sym_1186, aux_sym_9071, aux_sym_9878, aux_sym_6223, aux_sym_9923, h_step_30105, h_step_11793,
    h_step_132, h_step_15870, h_step_46777, h_step_48573⟩ := hN c (by omega) Θ B x sc h η n m σ₁ σ₀ g side N D o ε U δ hS hn h_step_49494 aux_sym_446 hm h_step_38639 hg
    hK hN1 hN2 hz hq hη hD h_step_22190 hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777
  obtain ⟨y, hyR, h_step_27721, hyA⟩ := h_step_12434 c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
    (fun α => aux_sym_2427.aux_decl_583 (g α)) U aux_sym_11007 hD h_step_1704 (by positivity) le_rfl h_step_16095 h_step_50435 h_step_23253 h_step_12125 h_step_19742 aux_sym_3777 s h_step_46904
  let J : ∀ α : σ₁ ⊕ σ₀, w.AuxNs3805 sc (2 ^ side) ((aux_sym_2427.aux_decl_583 (g α)).aux_sym_3831 h η) := fun α => (h_step_35628 α).some
  let aux_sym_8984 : σ₁ ⊕ σ₀ → ℕ := fun _ => 2 ^ (side + 2 * sc.n)
  have h_step_47676 : ∀ α, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α : ℕ) : ℝ) *
      ((AuxNs5409.expDef_68 hh h_step_25833 aux_sym_600 0 (logDef_54 η)).β * sc.T) ^ c₀ ≤ aux_sym_8984 α := by
    intro α
    rw [hβ]
    exact hM1 α
  have h_step_33199 : ∀ α (Q : ℕ) [NeZero Q], aux_sym_8984 α ≤ Q → Q ≤ aux_sym_8984 α * (fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α →
      Nonempty (w.AuxNs3805 sc Q ((aux_sym_2427.aux_decl_583 (g α)).aux_sym_3831 h η)) := fun α Q _ h1 h2 => hM3 α Q h1 h2
  let q' : σ₀ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_step_39069 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have h_step_23821 : ∀ i, (q' i : ℝ) * ((AuxNs5409.expDef_68 hh h_step_25833 aux_sym_600 0 (logDef_54 η)).β * sc.T) ^ (2 * c₀) ≤
      (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr i) : ℕ) : ℝ) := by
    intro i
    rw [hβ]
    push_cast [q']
    exact h_step_48334 (Sum.inr i)
  let ζ' : ∀ i, ZmodDistLogStruct2 w sc (q' i) ((aux_sym_2427.aux_decl_583 (g (Sum.inr i))).aux_sym_3831 h η) := fun i =>
    (h_step_29410 (Sum.inr i)).choose
  have hζ' : ∀ i (X : aux_sym_1797 → ZMod (q' i)), AuxNs2909 X →
      |aux_sym_2804 ((ζ' i).Y X) ^ 2 - integralNnrealFinsetDef sc.n ((aux_sym_2427.aux_decl_583 (g (Sum.inr i))).aux_sym_3831 h η)
        ((aux_sym_2427.aux_decl_583 (g (Sum.inr i))).aux_sym_3831 h η)| ≤ 1 / sc.T :=
    fun i X hX => (h_step_29410 (Sum.inr i)).choose_spec.aux_sym_9005 X hX
  have hy₀ : ∀ X : aux_sym_1797 → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod ((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) k.1), AuxNs2909 X →
      w.aux_sym_49 (y.Y X) (Θ ^ 5 * Real.sqrt N) (N * D + h)
          (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧
        dist (y.Y X) (w.zmodNnrealDef_11 N J fun k ω => X ω k) ≤
          (2 * ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) :=
    fun X hX => ⟨hyR X hX, h_step_27721 J X hX⟩
  have hI : distDef_18 w.A := fun ℓ x x' hx hx' => dist_eq_lem_26 w.exact ℓ hx hx'
  obtain ⟨aux_sym_9563, h_step_45970, y', -, hnr, aux_sym_1417, -, hkp, -⟩ := h_step_3064 w hI sc (AuxNs5409.expDef_68 hh h_step_25833 aux_sym_600 0 (logDef_54 η))
    (2 * Θ) (side * Real.log 2) h_step_8966 σ₁ σ₀ N (fun α => (aux_sym_2427.aux_decl_583 (g α)).aux_sym_3831 h η) (fun _ => 2 ^ side) Ω
    h_step_42902 J aux_sym_8984 h_step_47676 hM2 h_step_33199 q' h_step_39069 h_step_23821 ζ' hζ' y _ _ _ (2 * ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) hy₀ aux_sym_3207 aux_sym_2544 h_step_53914
    (by rw [hβ]; exact h_step_6350) h_step_18260 h_step_5700 h_step_10442 h_step_14900 ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_step_42760 aux_sym_1186 (by rw [hβ]; exact aux_sym_9071)
    (by rw [hβ]; exact aux_sym_9878)
  have h_step_33191 : (20 : ℝ) ≤ ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ c₁ + c₂ + c₃ + c₄ + 20)
  have hUle : U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T ≤
      U - 20 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_step_33191 h_step_48573
    linarith
  have h_step_7730 : aux_sym_7357.AuxNs6750 sc (fun α : σ₁ × Fin N => (aux_sym_2427.aux_decl_583 (g (Sum.inl α.1))).aux_sym_3831 h η) y'
      (3 * sc.n * Real.log sc.Y) (U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T)
      (C * δ + aux_sym_7357.aux_decl_302 sc 9) := by
    intro Q _ hQ hQl J'
    have h_step_38679 : ∀ j : σ₀, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr j) : ℕ) : ℝ) * sc.T ^ 10 ≤
        (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) := fun j => (aux_sym_9862 (Sum.inr j)).1
    have h_step_36513 : ∀ j : σ₀, 3 * sc.n * Real.log sc.Y ≤ Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ∧
        Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T :=
      fun j => ⟨(aux_sym_9862 (Sum.inr j)).2.1, h_step_15870⟩
    let J₀ : ∀ j : σ₀, w.AuxNs3805 sc ((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j)
        ((aux_sym_2427.aux_decl_583 (g (Sum.inr j))).aux_sym_3831 h η) := fun j =>
      (hM3 (Sum.inr j) (2 ^ (side + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some
    have h_step_17876 : ∀ k, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U - 20 * Real.log sc.T :=
      fun k => ⟨(hQl k).1, (hQl k).2.trans hUle⟩
    have hk := AuxNs819.sqrt_card_of_zmod_lem_2 (q := fun _ : σ₁ ⊕ σ₀ => 2 ^ side)
      (p := fun α => (aux_sym_2427.aux_decl_583 (g α)).aux_sym_3831 h η) y hyA h_step_38679 h_step_36513 J₀ hQ h_step_17876 J'
    exact aux_lem_29511 (hkp _ _ hk) h_step_132
  let h_step_48389 : ∀ k : σ₁ × Fin N, ZmodDistLogStruct2 w sc (2 ^ side) ((aux_sym_2427.aux_decl_583 (g (Sum.inl k.1))).aux_sym_3831 h η) := fun k =>
    (aux_sym_7357.eq_of_log_nnreal_lem_2 h_step_50137 (h_step_7959 (Sum.inl k.1)) (J (Sum.inl k.1))).choose
  have h_step_21185 : ∀ k, (h_step_48389 k).toAuxStruct302 = (J (Sum.inl k.1)).toAuxStruct96.toAuxStruct302 ∧ aux_sym_7357.ZmodNnrealStruct (h_step_48389 k) := fun k =>
    (aux_sym_7357.eq_of_log_nnreal_lem_2 h_step_50137 (h_step_7959 (Sum.inl k.1)) (J (Sum.inl k.1))).choose_spec
  have hpi : (AuxStruct302.aux_decl_151 fun k : σ₁ × Fin N => (h_step_48389 k).toAuxStruct302) =
      AuxStruct302.aux_decl_151 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toAuxStruct96.toAuxStruct302 := by
    congr 1
    funext k
    exact (h_step_21185 k).1
  refine ⟨⟨⟨h_step_48389, fun k => (h_step_21185 k).2, y', aux_lem_32701 aux_sym_1417 aux_sym_9923 (by rw [hβ]; exact aux_sym_6223) h_step_30105, ?_⟩, h_step_7730⟩⟩
  intro X hX
  rw [hpi]
  exact (hnr X hX).trans h_step_11793

end aux_sym_10207.AuxNs259.AuxNs1388
