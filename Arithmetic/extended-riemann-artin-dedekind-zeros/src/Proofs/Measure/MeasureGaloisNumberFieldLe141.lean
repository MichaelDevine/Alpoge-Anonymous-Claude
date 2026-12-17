module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureExists
public import Proofs.Measure.MeasureGaloisNumberFieldEq76
public import Proofs.Measure.MeasureGaloisNumberField134
public import Proofs.Measure.MeasureGaloisNumberFieldLe115
public import Proofs.Measure.MeasureGaloisNumberFieldLe237
public import Proofs.Ideal.IdealRingHomDistEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs158
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_3726 {R : Type*} [MetricSpace R] [aux_sym_10020 R] [AuxNs355 R] (x y : R) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y (0 : R) 0
  have h0 : (0 : R) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem aux_decl_49 {R : Type*} [MetricSpace R] [aux_sym_10020 R] [AuxNs355 R] (A A'' U B B' h_step_5117 : R) (δ N : ℝ)
    (hU : dist U B ≤ δ) (hA : dist A A'' ≤ δ) (hK : aux_sym_6129 A'' B ≤ aux_sym_6129 A'' B' + δ) (hB' : dist h_step_5117 B' ≤ δ)
    (aux_sym_4 : aux_sym_2804 A ≤ N) (aux_sym_6050 : aux_sym_2804 B ≤ N) (h_step_21784 : aux_sym_2804 B' ≤ N) :
    aux_sym_6129 A U ≤ aux_sym_6129 A h_step_5117 + δ * (1 + 4 * N) := by
  have f1 := (abs_le.1 (aux_sym_10020.aux_le_lem_3977 A U B)).2
  have f2 := (abs_le.1 (aux_sym_10020.aux_le_lem_3977 B A A'')).2
  have aux_sym_2616 := (abs_le.1 (aux_sym_10020.aux_le_lem_3977 B' A'' A)).2
  have aux_sym_9157 := (abs_le.1 (aux_sym_10020.aux_le_lem_3977 A B' h_step_5117)).2
  rw [aux_sym_10020.aux_sym_876 B A, aux_sym_10020.aux_sym_876 B A''] at f2
  rw [aux_sym_10020.aux_sym_876 B' A'', aux_sym_10020.aux_sym_876 B' A] at aux_sym_2616
  have g1 : aux_sym_2804 A * dist U B ≤ N * δ := mul_le_mul aux_sym_4 hU dist_nonneg ((aux_sym_10020.aux_sym_6881 A).trans aux_sym_4)
  have g2 : aux_sym_2804 B * dist A A'' ≤ N * δ := mul_le_mul aux_sym_6050 hA dist_nonneg ((aux_sym_10020.aux_sym_6881 B).trans aux_sym_6050)
  have aux_sym_8244 : aux_sym_2804 B' * dist A'' A ≤ N * δ :=
    mul_le_mul h_step_21784 (by rw [dist_comm]; exact hA) dist_nonneg ((aux_sym_10020.aux_sym_6881 B').trans h_step_21784)
  have aux_sym_10718 : aux_sym_2804 A * dist B' h_step_5117 ≤ N * δ :=
    mul_le_mul aux_sym_4 (by rw [dist_comm]; exact hB') dist_nonneg ((aux_sym_10020.aux_sym_6881 A).trans aux_sym_4)
  linarith

theorem aux_sym_6813 {Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 3))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1))) ≤ (Z ^ k)⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have h1 : Z ≤ Z ^ (κ + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (κ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ Z ^ (κ + 1) := le_trans (by linarith) h1
  have hZ2 : (13 : ℝ) ≤ Z ^ 2 := by nlinarith
  have h3 : Z ^ (κ + 1) * 13 ≤ Z ^ (κ + 1) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hW : 1 + 4 * (2 * Z + Z ^ (κ + 1)) ≤ Z ^ (κ + 1) * Z ^ 2 := by linarith
  have aux_sym_5406 : Z ^ (k + κ + 3) = Z ^ k * (Z ^ (κ + 1) * Z ^ 2) := by ring
  rw [aux_sym_5406]
  have hpos : 0 < Z ^ (κ + 1) * Z ^ 2 := by positivity
  have hk : 0 < Z ^ k := by positivity
  have h_step_47541 := hpos.ne'
  have hk' := hk.ne'
  calc (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1)))
      ≤ (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (Z ^ (κ + 1) * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (Z ^ k)⁻¹ := by field_simp

theorem aux_sym_216 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : aux_sym_4209 L) (a b : ν → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (T : ν → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m a₁ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m a₀ (E.P ^ e) → E.AuxNs2627 m a₀ (E.P ^ e * E.Υ ^ 4) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.AuxNs2627 m (a z) (E.P ^ e)) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ a₁ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ a₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (a z)) →
      (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => (X ω, Y ω, fun z => T z ω)) →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₁ _ X ⊞₂ E.ℛ.aux_sym_3555 a₀ _ Y ⊞₂ E.finsetDef_88 a (fun _ => E.P ^ e) T))
               (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ Y ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₁ _ X ⊞₂ E.ℛ.aux_sym_3555 a₀ _ Y ⊞₂ E.finsetDef_88 a (fun _ => E.P ^ e) T))
          (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.ℛ.aux_sym_3555 s₁ _ Y ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hSt⟩ := star (L := L) κ (k + κ + 3)
  obtain ⟨k₂, c₂, hR⟩ := MeasureGaloisNs208.dist_card_le_lem_5 (L := L) κ (k + κ + 3)
  obtain ⟨c₃, hK⟩ := MeasureGaloisNs169.aux_decl_445 (L := L) κ (k + κ + 3)
  obtain ⟨c₄, hN1⟩ := aux_le_lem_8427 (L := L)
  obtain ⟨h_step_17870, h_step_38299⟩ := card_le_lem_311 (L := L) κ
  refine ⟨max k₁ k₂, c₁ + c₂ + c₃ + c₄ + h_step_17870, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X Y T hν hr aux_sym_8919 hs h_step_37188 h_step_30727 h_step_22499 h_step_2915 h_step_4563 fs₁ h_step_44709 h_step_17655 fa fb
    h_step_6678 h_step_45188 rs₀ rs₁ aux_sym_5026 aux_sym_8370 h_step_48933 h_step_11766 h_step_44947 hU
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (by omega)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (by omega)
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (by omega)
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (by omega)
  have h_step_39454 : E.AuxNs149 h_step_17870 := hE.mono (by omega)
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hl₁ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_1266 (le_max_left _ _))
  have hl₂ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₂)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_1266 (le_max_right _ _))
  have m₁ : ∀ s, E.AuxNs2658 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.AuxNs2658 m r (E.Z ^ k₁)⁻¹ s :=
    fun s h => AuxNs2658.mono le_rfl le_rfl hl₁ h
  have m₂ : ∀ s, E.AuxNs2658 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.AuxNs2658 m r (E.Z ^ k₂)⁻¹ s :=
    fun s h => AuxNs2658.mono le_rfl le_rfl hl₂ h
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := AuxNs1842.aux_exists_lem_9 (Θ := aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have h_step_29993 := AuxNs2857.aux_lem_32868 hH
  have h_step_16059 := MeasureGaloisNs151.aux_lem_24174 E r e X Y H T aux_sym_8919 h_step_29993
  have hUV : AuxNs2909 (fun ω => (X ω, E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) := by
    have h1 := aux_sym_1069.aux_lem_17925 h_step_16059
      ({ toFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         invFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         left_inv := fun p => by simp
         right_inv := fun p => by simp } :
        aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → aux_sym_8728 E.w.D (E.P ^ e)) ≃
          aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → aux_sym_8728 E.w.D (E.P ^ e)))
    convert h1 using 1
    funext ω
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    show _ = E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X ω j - (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    simp [AuxNs3964.aux_sym_10502]
  have h_step_15480 : AuxNs2909 X := aux_sym_1069.aux_sym_9113 (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_step_27748 := aux_sym_1069.aux_sym_10511 (E := X) (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_step_16412 : AuxNs2909 Y := aux_sym_1069.aux_sym_9113 (E' := fun ω (z : ν) => T z ω) h_step_27748
  have aux_sym_2267 : ∀ z, AuxNs2909 (T z) := (aux_iff_lem_1763.1 (aux_sym_1069.aux_sym_10511 (E := Y) (E' := fun ω (z : ν) => T z ω) h_step_27748)).1
  have h_step_20920 : AuxNs2909 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    aux_sym_1069.aux_sym_9113 (E' := fun ω (z : ν) => T z ω)
      (aux_sym_1069.aux_sym_10511 (E := X) (E' := fun ω => (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) hUV)
  have aux_sym_3191 : AuxNs2909 (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) :=
    aux_sym_1069.aux_sym_9113 (E' := fun ω (z : ν) => T z ω) (aux_sym_1069.aux_sym_10511 (E := X) h_step_16059)
  have n1 : ∀ (q : ℕ) [NeZero q] (s : aux_sym_4209 L) (W : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 m s q → AuxNs2909 W →
      aux_sym_2804 (E.ℛ.aux_sym_3555 s q W) ≤ E.Z := by
    intro q _ s W hf hw
    exact (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) h_step_1054 two_ne_zero).1 (hN1 E h_step_27359 m q s W hf hw)
  have aux_sym_1186 : ∀ x₁ x₂ x₃ : E.w.W.M.F, aux_sym_2804 x₁ ≤ E.Z → aux_sym_2804 x₂ ≤ E.Z → aux_sym_2804 x₃ ≤ E.Z ^ (κ + 1) →
      aux_sym_2804 (E.S.aux_sym_27 (x₁ ⊞₂ x₂ ⊞₂ x₃)) ≤ 2 * E.Z + E.Z ^ (κ + 1) := by
    intro x₁ x₂ x₃ h₁ h₂ h₃
    have hn : aux_sym_2804 (E.S.aux_sym_27 (x₁ ⊞₂ x₂ ⊞₂ x₃)) = aux_sym_2804 (x₁ ⊞₂ x₂ ⊞₂ x₃) := (E.S.res.aux_eq_lem_3563 _).2
    rw [hn]
    have := aux_le_lem_3726 (x₁ ⊞₂ x₂) x₃
    have := aux_le_lem_3726 x₁ x₂
    linarith
  have h_step_42895 := h_step_38299 E h_step_39454 m a (fun _ => E.P ^ e) T hν fa aux_sym_2267
  have h_step_10797 := h_step_38299 E h_step_39454 m b (fun _ => E.P ^ e) T hν fb aux_sym_2267
  have hd : dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ Y ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
      (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂
        E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ (k + κ + 3))⁻¹ :=
    (hSt E h_step_20940 m r e s₀ s₁ b X Y H T hν hr aux_sym_8919 hs h_step_2915 h_step_4563 h_step_44709 h_step_17655 fb (m₁ _ rs₀) (m₁ _ rs₁)
      (fun z => m₁ _ (aux_sym_8370 z)) h_step_48933 h_step_44947 h_step_29993).1
  have hA := hR E h_step_26162 m r e a₁ a₀ a X Y H T hν hr aux_sym_8919 h_step_37188 h_step_30727 h_step_22499 fa (m₂ _ h_step_6678) (m₂ _ h_step_45188)
    (fun z => m₂ _ (aux_sym_5026 z)) h_step_48933 h_step_11766 h_step_44947 h_step_29993
  have hB := hR E h_step_26162 m r e s₀ s₁ b X Y H T hν hr aux_sym_8919 h_step_4563 fs₁ h_step_17655 fb (m₂ _ rs₀) (m₂ _ rs₁)
    (fun z => m₂ _ (aux_sym_8370 z)) h_step_48933 h_step_11766 h_step_44947 h_step_29993
  have h_step_15930 := hK E h_step_29921 m r e a₁ a₀ s₁ s₀ a b X (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) T hν hr aux_sym_8919 h_step_37188 h_step_22499
    h_step_17655 h_step_4563 fa fb h_step_48933 h_step_11766 h_step_44947 hUV
  rw [aux_sym_7494 (E.ℛ.aux_sym_3555 s₁ _ (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4))) (E.ℛ.aux_sym_3555 s₀ _ X)] at h_step_15930
  have key := aux_decl_49 _ _ _ _ _ _ _ (2 * E.Z + E.Z ^ (κ + 1)) hd hA h_step_15930 hB
    (aux_sym_1186 _ _ _ (n1 _ _ _ h_step_37188 h_step_15480) (n1 _ _ _ h_step_30727 h_step_16412) h_step_42895)
    (aux_sym_1186 _ _ _ (n1 _ _ _ h_step_17655 aux_sym_3191) (n1 _ _ _ h_step_4563 h_step_15480) h_step_10797)
    (aux_sym_1186 _ _ _ (n1 _ _ _ h_step_4563 h_step_15480) (n1 _ _ _ h_step_17655 h_step_20920) h_step_10797)
  have := aux_sym_6813 aux_sym_5944 k κ
  linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs158

end
