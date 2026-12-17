module

public import Proofs.General.ExpLogNnrealDefs5
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.ZMod.ZmodLogSqrt3
public import Proofs.Finset.ExpLogNnrealDefs
public import Proofs.Finset.ExpLogNnrealLe11
public import Proofs.Finset.LogSqrtNnrealLe5
public import Proofs.ZMod.ZmodLogSqrtBijective
public import Proofs.Metric.DistLogSqrtLe3
public import Proofs.General.LogNnreal
public import Proofs.Topology.ZmodFilterDist4
public import Proofs.Metric.ZmodDistLogMem
public import Proofs.Measure.MeasureZmodLogLe10
public import Proofs.Metric.ZmodDistNnrealLe4
public import Proofs.General.Nnreal43
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDist39
import Proofs.Metric.DistNnrealEq6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

theorem card_lem_73 {ce c : ℕ} {Θ B x : ℝ} {sc : AuxStruct286} {h η : ℝ} {n m r : ℕ} {σ : Type} [Fintype σ]
    {N' eq eq₂ q₃ : ℕ} {k₀ : ℤ} {a b : σ → aux_sym_2427} {D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ}
    (H : AuxNs327 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em) :
    LogCardStruct2 ce c Θ B x sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq (auxDef_5890 a) (auxDef_7499 σ eq eq₂) U := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_11716 : ((2 : ℝ) ^ eq₂) ≤ 2 ^ eq :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) H.fld_803
  have hle : eq₂ ≤ eq := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hc
    linarith
  refine ⟨H.aux_sym_4392, H.n_eq, H.step, ⟨Sum.inl H.nonempty.some⟩, ?_, H.aux_sym_3267, H.aux_sym_9794, H.aux_sym_2600, ?_, ?_, ?_, H.log_fld_15, H.log_fld_47, H.log_fld_9, H.aux_sym_9825⟩
  · rw [Fintype.card_sum]
    push_cast
    linarith [H.step.names]
  · rintro (α | α)
    · exact aux_sym_6797.AuxNs1891.of_nnreal_lem_169 (H.aux_sym_2448 α) _
    · exact aux_sym_6797.AuxNs1891.of_nnreal_lem_390 (H.aux_sym_2448 α) _
  · rintro (α | α)
    · exact hle
    · exact le_rfl
  · rintro (α | α)
    · exact H.fld_1653
    · exact H.fld_1653.trans h_step_11716

theorem log_sqrt_le_lem_49 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → aux_sym_2427) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ZmodSqrtNnrealStruct w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206
      em →
    Nonempty (SqrtNnrealCardStruct w sc h η (σ × Fin N') (2 ^ eq₂) q₃ (fun α => nnrealDef_143 (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, aux_sym_2427.wt (nnrealDef_27 (a α) (1 / 2)) η m 0 (logDef_54 η)) * (eq * Real.log 2)) +
        C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')))
      (C * e + aux_sym_7357.aux_decl_302 sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + aux_sym_7357.aux_decl_302 sc 9)
      (δ₁ + aux_sym_7357.aux_decl_302 sc 9) aux_sym_10453 (C * N' * (h_step_45206 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨c₀, h_step_3064⟩ := AuxNs200.zmod_dist_le_lem_35 hH
  obtain ⟨h_step_22002, h_step_51115⟩ := log_le_lem_732 c₀
  obtain ⟨h_step_29579, h_step_45809⟩ := log_le_lem_40 hH c₀
  obtain ⟨h_step_23946, C, aux_sym_2752, -, h_step_10881⟩ := log_sqrt_le_lem_80 c₀ 2
  refine ⟨h_step_22002 + h_step_29579 + h_step_23946, C, by linarith, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := h_step_51115 ce (by omega)
  obtain ⟨c₂, aux_sym_5952⟩ := h_step_45809 ce (by omega)
  obtain ⟨c₄, hN⟩ := h_step_10881 ce (by omega)
  refine ⟨c₁ + c₂ + c₄, ?_⟩
  intro Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H s
  have aux_sym_10033 := card_lem_73 H
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hh : 0 < h := lt_of_lt_of_le (by positivity) H.aux_sym_4392.fld_2143
  have hη : 0 < η := H.fld_2681
  have aux_sym_600 : η ≤ 1 / 50 := H.fld_1681.trans (by norm_num)
  have hβ : (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).β = h := by simp [AuxNs5409.expDef_68]
  obtain ⟨h_step_50137, h_step_8966, ⟨Ω, h_step_42902⟩, h_step_42760⟩ := hR _ (by omega) Θ B x w sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq
    (auxDef_5890 a) (auxDef_7499 σ eq eq₂) U hh hη aux_sym_600 aux_sym_10033
  obtain ⟨h_step_35628, hM1, hM2, hM3, aux_sym_9862, h_step_7959, h5, h_step_48334, h_step_29410⟩ := aux_sym_5952 _ (by omega) Θ B x w sc h η n m (σ ⊕ σ)
    (Fintype.card σ) N' eq (auxDef_5890 a) (auxDef_7499 σ eq eq₂) U aux_sym_10033
  have hqf : aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) = fun α => 2 ^ auxDef_7499 σ eq eq₂ α := funext (aux_eq_lem_5530 eq eq₂)
  have h_step_38823 : aux_sym_10207.Frame c₀ sc (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)) (2 * Θ) (eq * Real.log 2) N'
      (nnrealDef_12 h η a) (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂)) Ω := by
    rw [hqf]
    exact h_step_42902
  let J : ∀ α, w.AuxNs3805 sc (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) α) (nnrealDef_12 h η a α) := fun α =>
    Sum.rec (motive := fun α => w.AuxNs3805 sc (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) α) (nnrealDef_12 h η a α))
      (fun β => (h_step_35628 (Sum.inl β)).some) (fun β => (h_step_35628 (Sum.inr β)).some) α
  let M : σ ⊕ σ → ℕ := fun α => 2 ^ (auxDef_7499 σ eq eq₂ α + 2 * sc.n)
  have h_step_47676 : ∀ α, ((aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) α : ℕ) : ℝ) *
      ((AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).β * sc.T) ^ c₀ ≤ M α := by
    intro α
    rw [hβ, aux_eq_lem_5530]
    exact hM1 α
  have h_step_33199 : ∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) α →
      Nonempty (w.AuxNs3805 sc Q (nnrealDef_12 h η a α)) := by
    intro α Q _ h1 h2
    rw [aux_eq_lem_5530] at h2
    exact hM3 α Q h1 h2
  let q' : σ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_step_39069 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have h_step_23821 : ∀ i, (q' i : ℝ) * ((AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).β * sc.T) ^ (2 * c₀) ≤
      aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) := by
    intro i
    rw [hβ, aux_eq_lem_5530]
    push_cast [q']
    exact h_step_48334 (Sum.inr i)
  let ζ' : ∀ i, ZmodDistLogStruct2 w sc (q' i) (nnrealDef_12 h η a (Sum.inr i)) := fun i => (h_step_29410 (Sum.inr i)).choose
  have hζ' : ∀ i (X : aux_sym_1797 → ZMod (q' i)), AuxNs2909 X →
      |aux_sym_2804 ((ζ' i).Y X) ^ 2 - integralNnrealFinsetDef sc.n (nnrealDef_12 h η a (Sum.inr i)) (nnrealDef_12 h η a (Sum.inr i))| ≤
        1 / sc.T := fun i X hX => (h_step_29410 (Sum.inr i)).choose_spec.aux_sym_9005 X hX
  obtain ⟨h_step_49150, h_step_44586, h_step_6966, h_step_25168, h_step_42453⟩ := s.aux_sym_3679
  have hν := log_sqrt_le_lem_48 ce (c₁ + c₂ + c₄) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em ν H s
  obtain ⟨⟨h_step_16095, h_step_50435, h_step_23253, h_step_12125, h_step_19742⟩, ⟨aux_sym_3207, aux_sym_2544, h_step_53914, h_step_6350, h_step_18260, h_step_5700, h_step_10442, h_step_14900⟩, aux_sym_1186, aux_sym_9071, aux_sym_9878, aux_sym_6223, aux_sym_9923, h_step_30105, h_step_11793, h_step_132,
    h_step_15870, h_step_46777, h_step_48573, h_step_36519⟩ := hN _ (by omega) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em H q'
    (fun _ => rfl) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T)
    (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) (e + 2 / sc.T) rfl rfl rfl rfl
  have h_step_32471 := log_sqrt_lem_3 (N := N') h_step_42760 h_step_50435 h_step_23253 h_step_12125 s.rat hν h_step_19742 h_step_16095
  have aux_sym_1930 := sqrt_of_zmod_lem (fun α => (h_step_49150 α).toAuxStruct302) (fun α => (h_step_44586 α).toAuxStruct302) N' h_step_42453
  have h_step_34892 : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ auxDef_7499 σ eq eq₂ α : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.AuxNs3805 sc Q ((auxDef_5890 a α).aux_sym_3831 h η)) := fun α =>
    ⟨M α, inferInstance, (aux_sym_9862 α).1, (aux_sym_9862 α).2.2.2,
      hM3 α (M α) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hcf : ∀ k : (σ ⊕ σ) × Fin N', aux_sym_7087 (zmodDef_101 (fun α => (h_step_49150 α).toAuxStruct302) (fun α => (h_step_44586 α).toAuxStruct302) N' k)
      ((J k.1).toAuxStruct96.toAuxStruct302) (2 / sc.T) := by
    rintro ⟨α | α, i⟩
    · exact (of_log_nnreal_lem_10 (q := 2 ^ eq₂) h_step_50137 (h_step_7959 (Sum.inl α)) (h_step_34892 (Sum.inl α)) (h_step_44586 α) (J (Sum.inl α))).1
    · exact (of_log_nnreal_lem_10 (q := 2 ^ eq) h_step_50137 (h_step_7959 (Sum.inr α)) (h_step_34892 (Sum.inr α)) (h_step_49150 α) (J (Sum.inr α))).1
  have h_step_15334 := aux_sym_7087.aux_decl_151 hcf
  have hy₀ : ∀ X : aux_sym_1797 → ∀ k : (σ ⊕ σ) × Fin N', ZMod (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) k.1), AuxNs2909 X →
      w.aux_sym_49 ((auxDef_7160 N' s.y).Y X) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) *
        Real.log sc.T) (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) ∧
      dist ((auxDef_7160 N' s.y).Y X) (w.zmodNnrealDef_11 N' J fun k ω => X ω k) ≤
        (e + 2 / sc.T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) := fun X hX =>
    ⟨h_step_32471 X hX, le_trans (dist_triangle _ _ _) (le_trans (add_le_add (aux_sym_1930 X hX) (h_step_15334 X hX)) aux_sym_9923)⟩
  have hI : distDef_18 w.A := fun ℓ x x' hx hx' => dist_eq_lem_26 w.exact ℓ hx hx'
  obtain ⟨aux_sym_9563, h_step_45970, y', -, hnr, aux_sym_1417, h_step_23904, hkp, h_step_27897⟩ := h_step_3064 w hI sc (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η))
    (2 * Θ) (eq * Real.log 2) h_step_8966 σ σ N' (nnrealDef_12 h η a) (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂)) Ω h_step_38823 J M h_step_47676 hM2 h_step_33199 q'
    h_step_39069 h_step_23821 ζ' hζ' (auxDef_7160 N' s.y) _ _ _ (e + 2 / sc.T) hy₀ aux_sym_3207 aux_sym_2544 h_step_53914 (by rw [hβ]; exact h_step_6350) h_step_18260 h_step_5700 h_step_10442 h_step_14900
    ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_step_42760 aux_sym_1186 (by rw [hβ]; exact aux_sym_9071) (by rw [hβ]; exact aux_sym_9878)
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := Real.rpow_nonneg (by linarith) _
  have hmn : m ≤ sc.n := by
    have := H.aux_sym_2600
    rw [← H.n_eq] at this
    exact_mod_cast this
  have h_step_23269 : ∀ k : σ × Fin N', (nnrealDef_143 (a k.1) (1 / 2)).AuxNs149 m 0 (logDef_54 η) := fun k =>
    aux_sym_6797.AuxNs1891.of_nnreal_lem_169 (H.aux_sym_2448 k.1) _
  have h_step_27904 : ∀ k : σ × Fin N', aux_sym_7087 ((J (Sum.inl k.1)).toAuxStruct96.toAuxStruct302) ((h_step_44586 k.1).toAuxStruct302) (2 / sc.T) := fun k =>
    (of_log_nnreal_lem_10 (q := 2 ^ eq₂) h_step_50137 (h_step_7959 (Sum.inl k.1)) (h_step_34892 (Sum.inl k.1)) (h_step_44586 k.1) (J (Sum.inl k.1))).2
  have h_step_2342 : aux_sym_7087 y' (AuxStruct302.aux_decl_151 fun k : σ × Fin N' => (h_step_44586 k.1).toAuxStruct302)
      ((e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2)) := fun X hX =>
    le_trans (dist_triangle _ _ _) (add_le_add (hnr X hX) (aux_sym_7087.aux_decl_151 h_step_27904 X hX))
  have h_step_6154 : aux_sym_7357.AuxNs6750 sc (fun k : (σ ⊕ σ) × Fin N' => nnrealDef_12 h η a k.1) (auxDef_7160 N' s.y)
      (3 * sc.n * Real.log sc.Y) U δ := by
    rw [aux_eq_lem_10518]
    exact of_zmod_nnreal_lem_21 N' s.abv
  refine ⟨⟨y', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hβ] at aux_sym_1417
    exact aux_lem_32701 aux_sym_1417 h_step_11793 h_step_30105 h_step_132
  · by_cases hx : ∃ X : aux_sym_1797 → (Box fun _ : σ × Fin N' => 2 ^ eq₂), AuxNs2909 X
    · obtain ⟨X, hX⟩ := hx
      refine (le_of_eq (aux_eq_lem_14495 y' X hX)).trans ?_
      have e1 := ZmodDistNs10.dist_le_lem_360 (y'.Y X) ((AuxStruct302.aux_decl_151 fun k : σ × Fin N' => (h_step_44586 k.1).toAuxStruct302).Y X)
      have e2 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun k : σ × Fin N' => (h_step_44586 k.1).toAuxStruct302).Y X) ^ 2 ≤
          (m + 1) * Fintype.card (σ × Fin N') :=
        MeasureZmodNs34.card_le_of_zmod_lem_4 (q := 2 ^ eq₂) (a := fun k : σ × Fin N' => nnrealDef_143 (a k.1) (1 / 2))
          aux_sym_9572 hh hη aux_sym_600 hmn h_step_23269 (fun k => h_step_44586 k.1) (fun k => h_step_25168 k.1) X hX
      have aux_sym_755 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun k : σ × Fin N' => (h_step_44586 k.1).toAuxStruct302).Y X) ≤
          Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := (le_abs_self _).trans (Real.abs_le_sqrt e2)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have aux_sym_6595 : Real.sqrt (Fintype.card (σ × Fin N')) ≤ Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      have aux_sym_8197 := Real.sqrt_nonneg ((m + 1) * Fintype.card (σ × Fin N'))
      have aux_sym_7858 := (h_step_2342 X hX).trans h_step_46777
      calc aux_sym_2804 (y'.Y X) ≤ _ := e1
        _ ≤ Real.sqrt (Fintype.card (σ × Fin N')) + Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
          add_le_add aux_sym_7858 aux_sym_755
        _ ≤ C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := by
          have h7 := mul_le_mul_of_nonneg_right aux_sym_2752 aux_sym_8197
          linarith
    · unfold aux_sym_1607
      rw [dif_neg hx]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact ⟨fun k => h_step_44586 k.1, fun k => h_step_25168 k.1, fun X hX => (h_step_2342 X hX).trans h_step_15870⟩
  · intro Q _ hQ hQl aux_sym_5465
    have hU' : U - eq * Real.log 2 - ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T ≤ U := by
      have u1 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have aux_sym_8753 : 0 ≤ ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg aux_sym_9572)
      linarith only [u1, aux_sym_8753]
    have hk := sqrt_card_of_zmod_lem_2 (auxDef_7160 N' s.y) h_step_6154 (Q₀ := fun _ : σ => 2 ^ (eq + 2 * sc.n))
      (fun j => (aux_sym_9862 (Sum.inr j)).1)
      (fun j => ⟨(aux_sym_9862 (Sum.inr j)).2.1, (aux_sym_9862 (Sum.inr j)).2.2.1.trans (by
        have aux_sym_10939 := Real.log_nonneg aux_sym_9572
        linarith only [aux_sym_10939])⟩)
      (fun j => (hM3 (Sum.inr j) (2 ^ (eq + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some)
      (Q := Q) hQ (fun k => ⟨(hQl k).1, (hQl k).2.trans hU'⟩) aux_sym_5465
    refine aux_lem_29511 (hkp _ _ hk) ?_
    have aux_sym_514 : (Fintype.card ((σ ⊕ σ) × Fin N') : ℝ) = 2 * Fintype.card (σ × Fin N') := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    have aux_sym_4074 : Real.sqrt 2 ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2]
    have hδ := H.fld_2500
    have aux_sym_1427 : δ * Real.sqrt 2 ≤ C * δ + aux_sym_7357.aux_decl_302 sc 9 := by
      have aux_sym_5336 := mul_le_mul_of_nonneg_left aux_sym_4074 hδ
      have aux_sym_5555 := mul_le_mul_of_nonneg_right aux_sym_2752 hδ
      linarith only [aux_sym_5336, aux_sym_5555, h_step_1806]
    rw [aux_sym_514, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ * (Real.sqrt 2 * Real.sqrt (Fintype.card (σ × Fin N'))) =
        (δ * Real.sqrt 2) * Real.sqrt (Fintype.card (σ × Fin N')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right aux_sym_1427 (Real.sqrt_nonneg _)
  · intro ζ₁ hζ₁
    have h1 := sqrt_card_of_nnreal_lem s.upper N' ζ₁ hζ₁
    have h2 := h_step_27897 (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun k => (ζ₁ k).toAuxStruct302)) (aux_decl_548 σ q₃ N') _ h1
    have hact : (auxDef_8762 (aux_decl_548 σ q₃ N') : (∀ k : σ × Fin N', ZMod (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) (Sum.inl k.1))) →
        (Box fun _ : σ × Fin N' => q₃) → _) = zmodDef_292 := by
      funext X d k
      simp [auxDef_8762, zmodDef_292, aux_decl_548]
    rw [hact] at h2
    refine aux_lem_29511 (ZmodFilterNs4.aux_lem_3014 (fun X hX => ?_) h2) ?_
    · show _ = (0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ _
      rw [aux_sym_10020.zero_smul', aux_sym_4249.aux_sym_10020.aux_sym_3680]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h_step_1806) (Real.sqrt_nonneg _)
  · exact aux_lem_4921 (h_step_23904 aux_sym_10453 (N' * h_step_45206) (N' * em) (aux_lem_12886 N' s.mod) aux_sym_6223) h_step_48573 h_step_36519

end aux_sym_10207.AuxNs259.AuxNs819
