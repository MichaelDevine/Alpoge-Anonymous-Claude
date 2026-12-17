module

public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureGaloisNumberField7
public import Proofs.Measure.MeasureGaloisNumberFieldLe73
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_2600 (E : AuxNs3964 L) (x y : E.w.W.M.F) : aux_sym_6129 x y ≤ aux_sym_6129 (E.S.aux_sym_27 x) (E.S.aux_sym_27 y) := by
  have h1 := AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S x
  have h2 := AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S y
  have h3 := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S x y
  have h4 : 0 ≤ dist (E.S.aux_sym_27 x) (E.S.aux_sym_27 y) := dist_nonneg
  have h5 : dist (E.S.aux_sym_27 x) (E.S.aux_sym_27 y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h4 h3 2
  show (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - dist x y ^ 2) / 2 ≤
    (aux_sym_2804 (E.S.aux_sym_27 x) ^ 2 + aux_sym_2804 (E.S.aux_sym_27 y) ^ 2 - dist (E.S.aux_sym_27 x) (E.S.aux_sym_27 y) ^ 2) / 2
  rw [h1, h2]
  linarith

theorem dist_le_lem_294 {X : Type*} [MetricSpace X] {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : dist x y ^ 2 ≤ b ^ 2) :
    dist x y ≤ b :=
  (pow_le_pow_iff_left₀ dist_nonneg hb (by norm_num)).1 h

theorem aux_le_lem_7353 {Z u eT : ℝ} (κ k : ℕ) (aux_sym_5944 : 100 ≤ Z) (hu : u = (Z ^ (k + κ + 3))⁻¹) (he : eT ≤ (Z ^ (k + 2))⁻¹) :
    eT + Z * (2 * u) + Z ^ (κ + 1) * (2 * u) + (Z ^ (κ + 1) + 2 * u) * (2 * u) ≤ (Z ^ k)⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have aux_sym_1266 : 1 ≤ Z := by linarith
  set w := (Z ^ (k + 2))⁻¹ with hw
  have hsplit : Z ^ (k + κ + 3) = Z ^ (κ + 1) * Z ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ Z ^ (κ + 1) := one_le_pow₀ aux_sym_1266
  have hP0 : 0 < Z ^ (κ + 1) := by positivity
  have hw0 : 0 ≤ w := by positivity
  have h_step_32599 : Z ^ (κ + 1) * u = w := by
    rw [hu, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huw : u ≤ w := by
    have : u = (Z ^ (κ + 1))⁻¹ * w := by rw [← h_step_32599, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [this]
    exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hP1)
  have h_step_18853 : Z * u ≤ w := by
    rw [← h_step_32599]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ aux_sym_1266 (by omega)) hu0
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
  have h_step_22072 : u * u ≤ w := by
    calc u * u ≤ w * 1 := mul_le_mul huw (huw.trans hw1) hu0 hw0
      _ = w := mul_one w
  have h_step_20801 : (Z ^ k)⁻¹ = Z ^ 2 * w := by
    rw [hw, pow_add, mul_inv, ← mul_assoc, mul_comm (Z ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hZ2 : (11 : ℝ) ≤ Z ^ 2 := by nlinarith
  rw [h_step_20801]
  nlinarith [mul_le_mul_of_nonneg_right hZ2 hw0]

theorem card_option_le_lem_6 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : Option ι → ℕ × ℕ)
      (q : Option ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)),
      (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ → AuxNs1802 E m r₁ r₂ F F' → AuxNs2209 E m r₁ r₂ t q → E.auxDef_4480 X →
      E.auxDef_846 F F' (fun z => t (some z)) (fun z => q (some z)) (fun z => X (some z)) ≤
        E.auxDef_846 F F' t q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := MeasureGaloisNs214.card_option_le_lem_13 (L := L) κ (2 * (k + κ + 3))
  obtain ⟨c₂, h₂⟩ := AuxNs3964.card_le_lem_311 (L := L) κ
  obtain ⟨c₃, h₃⟩ := AuxNs3964.aux_le_lem_8427 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + 4, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X hcard hS hP hX
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (by omega)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (by omega)
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (by omega)
  obtain ⟨hcR, hZT, -⟩ := hE
  obtain ⟨hm1, h_step_38147, hmn, -, hF, hF', -⟩ := hS
  obtain ⟨ht, -, hadm⟩ := hP
  have hU : ∀ z, AuxNs2909 (X z) := MeasureGaloisNs205.aux_lem_20924 hX
  have h_step_1971 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (fun τ j => hF.2.2 _ (ht z).1 τ j), hadm z⟩
  have h_step_25414 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F' (t z).2)) (q z) := fun z =>
    ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (fun τ j => hF'.2.2 _ (ht z).2 τ j), hadm z⟩
  have aux_sym_939 : ∀ {a : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m a qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := by
    intro a qq h
    obtain ⟨h1, h2, -, h4, -⟩ := h
    exact ⟨h1, h2, E.g, E.aux_sym_7415, E.fld_2971, h4⟩
  have aux_sym_3123 : ∀ {a : aux_sym_4209 L} (z : Option ι), E.AuxNs2627 m a (q z) → AuxNs3846 (E.ℛ.aux_sym_3555 a (q z) (X z)) := by
    intro a z h
    have ht' := aux_sym_939 h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.aux_sym_3123 (X z) ht' h5 (hU z)
  have fix : ∀ {a : aux_sym_4209 L} (z : Option ι), E.AuxNs2627 m a (q z) → aux_sym_34 (X z) (E.ℛ.aux_sym_3555 a (q z) (X z)) := by
    intro a z h
    have ht' := aux_sym_939 h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.fix (X z) ht' h5 (hU z)
  have hsA : E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X =
      E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t none).1)) (q none) (X none) ⊞₂
        E.finsetDef_88 (fun i => E.aux_sym_205 (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) :=
    MeasureGaloisNs205.finset_eq_of_option_lem hX (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t z).1)) (q z) (X z)) (fun z => aux_sym_3123 z (h_step_1971 z))
      (fun z => fix z (h_step_1971 z))
  have hsB : E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X =
      E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t none).2)) (q none) (X none) ⊞₂
        E.finsetDef_88 (fun i => E.aux_sym_205 (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) :=
    MeasureGaloisNs205.finset_eq_of_option_lem hX (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t z).2)) (q z) (X z)) (fun z => aux_sym_3123 z (h_step_25414 z))
      (fun z => fix z (h_step_25414 z))
  have aux_sym_9003 := MeasureGaloisNs205.finset_eq_zero_of_option_lem hX (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t z).1)) (q z) (X z)) (fun z => aux_sym_3123 z (h_step_1971 z)) (fun z => aux_sym_3123 z (h_step_1971 z))
    (fun z => fix z (h_step_1971 z)) (fun z => fix z (h_step_1971 z))
  have aux_sym_6212 := MeasureGaloisNs205.finset_eq_zero_of_option_lem hX (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t z).2)) (q z) (X z)) (fun z => aux_sym_3123 z (h_step_1971 z)) (fun z => aux_sym_3123 z (h_step_25414 z))
    (fun z => fix z (h_step_1971 z)) (fun z => fix z (h_step_25414 z))
  have aux_sym_2337 := MeasureGaloisNs205.finset_eq_zero_of_option_lem hX (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t z).1)) (q z) (X z)) (fun z => aux_sym_3123 z (h_step_25414 z)) (fun z => aux_sym_3123 z (h_step_1971 z))
    (fun z => fix z (h_step_25414 z)) (fun z => fix z (h_step_1971 z))
  have aux_sym_4882 := MeasureGaloisNs205.finset_eq_zero_of_option_lem hX (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t z).2)) (q z) (X z)) (fun z => aux_sym_3123 z (h_step_25414 z)) (fun z => aux_sym_3123 z (h_step_25414 z))
    (fun z => fix z (h_step_25414 z)) (fun z => fix z (h_step_25414 z))
  have h_step_54585 := h₁ E h_step_20940 m (fun z => E.aux_sym_205 (F (t z).1)) q X hcard h_step_1971 hX
  have h_step_30259 := h₁ E h_step_20940 m (fun z => E.aux_sym_205 (F' (t z).2)) q X hcard h_step_25414 hX
  have aux_sym_4 := h₃ E h_step_29921 m (q none) (E.aux_sym_205 (F (t none).1)) (X none) (h_step_1971 none) (hU none)
  have h_step_30968 := h₂ E h_step_26162 m (fun z => E.aux_sym_205 (F (t z).1)) q X hcard h_step_1971 hU
  have h_step_17238 := h₂ E h_step_26162 m (fun z => E.aux_sym_205 (F' (t z).2)) q X hcard h_step_25414 hU
  have hab := AuxNs205.aux_le_lem_4226 E.ℛ (by omega : 1 ≤ E.aux_sym_2847) (aux_sym_939 (h_step_1971 none)) (aux_sym_939 (h_step_25414 none)) (hadm none)
    (hadm none) (hU none) (hU none)
  rw [hsA] at h_step_30968
  rw [hsB] at h_step_17238
  unfold AuxNs3964.auxDef_846
  beta_reduce
  rw [hsA, hsB]
  set a := E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t none).1)) (q none) (X none) with ha
  set b := E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t none).2)) (q none) (X none) with hb
  set Y := E.finsetDef_88 (fun i => E.aux_sym_205 (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) with hY
  set V := E.finsetDef_88 (fun i => E.aux_sym_205 (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) with hV
  have h_step_48074 : aux_sym_6129 a Y = 0 := aux_sym_9003
  have h_step_44888 : aux_sym_6129 a V = 0 := aux_sym_6212
  have h_step_40252 : aux_sym_6129 b Y = 0 := aux_sym_2337
  have h_step_34 : aux_sym_6129 b V = 0 := aux_sym_4882
  set u := (E.Z ^ (k + κ + 3))⁻¹ with hu
  have aux_sym_5944 : 100 ≤ E.Z := E.aux_sym_5516
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (E.Z ^ (2 * (k + κ + 3)))⁻¹ = u ^ 2 := by rw [hu, pow_mul', inv_pow]
  have h_step_10045 : aux_sym_6129 (E.S.aux_sym_27 a) (E.S.aux_sym_27 Y) ≤ u ^ 2 := hu2 ▸ h_step_54585
  have h_step_31434 : aux_sym_6129 (E.S.aux_sym_27 b) (E.S.aux_sym_27 V) ≤ u ^ 2 := hu2 ▸ h_step_30259
  have dA : dist (E.S.aux_sym_27 (a ⊞₂ Y)) (E.S.aux_sym_27 a ⊞₂ E.S.aux_sym_27 Y) ≤ 2 * u := by
    apply dist_le_lem_294 (by positivity)
    have := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S a Y
    rw [h_step_48074] at this
    nlinarith
  have h_step_10505 : dist (E.S.aux_sym_27 (b ⊞₂ V)) (E.S.aux_sym_27 b ⊞₂ E.S.aux_sym_27 V) ≤ 2 * u := by
    apply dist_le_lem_294 (by positivity)
    have := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S b V
    rw [h_step_34] at this
    nlinarith
  have hab' : -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 a b := hab
  have h_step_1248 : aux_sym_2804 a ^ 2 ≤ E.Z ^ 2 := aux_sym_4
  have h_step_56001 : aux_sym_2804 (E.S.aux_sym_27 a) ≤ E.Z := by
    rw [AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S a]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 h_step_1248
  have h_step_51212 : aux_sym_2804 (E.S.aux_sym_27 (a ⊞₂ Y)) ≤ E.Z ^ (κ + 1) := by rw [AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]; exact h_step_30968
  have h_step_48018 : aux_sym_2804 (E.S.aux_sym_27 (b ⊞₂ V)) ≤ E.Z ^ (κ + 1) := by rw [AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S]; exact h_step_17238
  set aux_sym_4330 := E.S.aux_sym_27 a with h_step_11615
  set aux_sym_8370 := E.S.aux_sym_27 b with aux_sym_9763
  set aux_sym_10653 := E.S.aux_sym_27 Y with h_step_27499
  set h_step_51795 := E.S.aux_sym_27 V with h_step_24458
  set aux_sym_4497 := E.S.aux_sym_27 (a ⊞₂ Y) with hRA
  set aux_sym_5883 := E.S.aux_sym_27 (b ⊞₂ V) with h_step_30675
  have h_step_6439 : aux_sym_2804 (aux_sym_4330 ⊞₂ aux_sym_10653) ≤ E.Z ^ (κ + 1) + 2 * u := by
    have h1 : dist (aux_sym_4330 ⊞₂ aux_sym_10653) 0 ≤ dist (aux_sym_4330 ⊞₂ aux_sym_10653) aux_sym_4497 + dist aux_sym_4497 0 := dist_triangle _ _ _
    have h2 : dist (aux_sym_4330 ⊞₂ aux_sym_10653) aux_sym_4497 ≤ 2 * u := by rw [dist_comm]; exact dA
    have h3 : dist aux_sym_4497 0 ≤ E.Z ^ (κ + 1) := h_step_51212
    show dist (aux_sym_4330 ⊞₂ aux_sym_10653) 0 ≤ _
    linarith
  have aux_sym_7635 : aux_sym_6129 aux_sym_4330 (aux_sym_8370 ⊞₂ h_step_51795) + aux_sym_6129 aux_sym_10653 (aux_sym_8370 ⊞₂ h_step_51795) ≤ aux_sym_6129 (aux_sym_4330 ⊞₂ aux_sym_10653) (aux_sym_8370 ⊞₂ h_step_51795) := by
    have := aux_sym_10020.aux_lem_27896 (aux_sym_8370 ⊞₂ h_step_51795) aux_sym_4330 aux_sym_10653
    rwa [aux_sym_10020.aux_sym_876 (aux_sym_8370 ⊞₂ h_step_51795) aux_sym_4330, aux_sym_10020.aux_sym_876 (aux_sym_8370 ⊞₂ h_step_51795) aux_sym_10653, aux_sym_10020.aux_sym_876 (aux_sym_8370 ⊞₂ h_step_51795)] at this
  have aux_sym_4725 := aux_sym_10020.aux_lem_27896 aux_sym_10653 aux_sym_8370 h_step_51795
  have aux_sym_5959 : 0 ≤ aux_sym_6129 aux_sym_10653 aux_sym_8370 := by
    have := aux_le_lem_2600 E Y b
    rwa [aux_sym_10020.aux_sym_876 Y b, h_step_40252] at this
  have aux_sym_6145 := aux_sym_10020.dist_le_lem_5 aux_sym_4330 aux_sym_5883 (aux_sym_8370 ⊞₂ h_step_51795)
  have aux_sym_8537 : aux_sym_6129 a b ≤ aux_sym_6129 aux_sym_4330 aux_sym_5883 := by
    have h1 := aux_le_lem_2600 E a (b ⊞₂ V)
    have h2 := aux_sym_10020.aux_lem_27896 a b V
    rw [h_step_44888] at h2
    linarith
  have aux_sym_9517 := aux_sym_10020.dist_le_lem_5 aux_sym_5883 (aux_sym_4330 ⊞₂ aux_sym_10653) aux_sym_4497
  rw [aux_sym_10020.aux_sym_876 aux_sym_5883 (aux_sym_4330 ⊞₂ aux_sym_10653), aux_sym_10020.aux_sym_876 aux_sym_5883 aux_sym_4497] at aux_sym_9517
  have aux_sym_8646 := aux_sym_10020.dist_le_lem_5 (aux_sym_4330 ⊞₂ aux_sym_10653) (aux_sym_8370 ⊞₂ h_step_51795) aux_sym_5883
  have e1 : aux_sym_2804 aux_sym_4330 * dist aux_sym_5883 (aux_sym_8370 ⊞₂ h_step_51795) ≤ E.Z * (2 * u) :=
    mul_le_mul h_step_56001 h_step_10505 dist_nonneg (by linarith)
  have e2 : aux_sym_2804 aux_sym_5883 * dist (aux_sym_4330 ⊞₂ aux_sym_10653) aux_sym_4497 ≤ E.Z ^ (κ + 1) * (2 * u) :=
    mul_le_mul h_step_48018 (by rw [dist_comm]; exact dA) dist_nonneg (by positivity)
  have aux_sym_7858 : aux_sym_2804 (aux_sym_4330 ⊞₂ aux_sym_10653) * dist (aux_sym_8370 ⊞₂ h_step_51795) aux_sym_5883 ≤ (E.Z ^ (κ + 1) + 2 * u) * (2 * u) :=
    mul_le_mul h_step_6439 (by rw [dist_comm]; exact h_step_10505) dist_nonneg (by positivity)
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.aux_sym_7415
    have aux_sym_9572 : 1 ≤ E.sc.T := by linarith [E.sc.aux_sym_5686]
    have aux_sym_4786 : 0 < E.sc.T := by linarith
    have h_step_36643 : E.Z ≤ E.sc.T :=
      (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + c₃ + k + 4 ≠ 0)).trans hZT
    have aux_sym_5406 : E.sc.T ^ (k + 2) * E.sc.T ^ 2 ≤ E.sc.T ^ E.aux_sym_2847 := by
      rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (E.sc.T ^ (k + 2) * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) aux_sym_5406) (by positivity)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_step_36643 _)
  have hB := aux_le_lem_7353 κ k aux_sym_5944 hu h_step_14050
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6805

end
