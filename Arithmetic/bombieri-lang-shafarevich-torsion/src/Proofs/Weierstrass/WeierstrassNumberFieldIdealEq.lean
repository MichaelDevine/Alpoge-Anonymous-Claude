import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq3
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation2
import Proofs.Weierstrass.WeierstrassMod2
import Proofs.General.AuxLemmas218
import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq2
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace20
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs5033

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem eq_of_number_field_prime_lem {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (h_step_38512 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.numberFieldDef_19 w (m : F) = 1 := by
  obtain ⟨_, _, _, aux_sym_9466, aux_sym_1810, _⟩ := aux_sym_8266.G.aux_lem_30495 F w
  refine le_antisymm (aux_sym_9466 m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((aux_sym_1810 p hp h_step_38512).2 m).mp ((aux_sym_9466 m).2.mpr hlt)

theorem mem_of_number_field_ring_hom_lem {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (aux_sym_6643 : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.numberFieldDef_19 w (φ x) = Core.numberFieldDef_19 aux_sym_6643 x ^ c) (p : ℕ) (h_step_38512 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ aux_sym_6643.asIdeal := by
  obtain ⟨_, _, _, aux_sym_9466, _, _⟩ := aux_sym_8266.G.aux_lem_30495 F w
  obtain ⟨_, _, _, aux_sym_5852, _, _⟩ := aux_sym_8266.G.aux_lem_30495 E aux_sym_6643
  have h1 : Core.numberFieldDef_19 w (p : F) < 1 := by
    have := ((aux_sym_9466 (p : ℤ)).2).mp (by simpa using h_step_38512)
    simpa using this
  have h2 : Core.numberFieldDef_19 aux_sym_6643 (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra aux_sym_1561
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp aux_sym_1561)))
  have := ((aux_sym_5852 (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem ring_hom_log_le_of_number_field_lem (h_step_49761 : G.AuxNs632)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (aux_sym_3129 : Fin 5 → E) (lL x1 aux_sym_2778 : L) (h : (aux_sym_7379 lL).toAffine.Nonsingular x1 aux_sym_2778)
    (N : ℕ) (hN : 5 ≤ N) (h_step_26621 : addOrderOf (Point.some x1 aux_sym_2778 h) = N)
    (hy : ∀ i, ι (aux_sym_3129 i) = aux_sym_2737 lL (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)) i)
    (p : ℕ) (hp : p.Prime) (h_step_15161 : ¬ p ∣ 6 * N) (aux_sym_7954 : ℕ) (hMp : aux_sym_7954 < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (h_step_38512 : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : AuxNs1940 w lL (s lL)) (aux_sym_7472 : ∀ a : L, Core.numberFieldDef_19 w a ≤ 1 → Core.numberFieldDef_19 w (s a - a) < 1) :
    ∃ aux_sym_6643 : HeightOneSpectrum (𝓞 (AuxStruct24 ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (AuxStruct24 ι ((s : L →+* L).comp ι))) ∈ aux_sym_6643.asIdeal ∧
      Real.log p ≤ Real.log (Core.numberFieldDef_19 aux_sym_6643 (AuxStruct24.right ι ((s : L →+* L).comp ι) (aux_sym_3129 0) -
        AuxStruct24.left ι ((s : L →+* L).comp ι) (aux_sym_3129 0)))⁻¹ ∧
      ∀ k ≤ aux_sym_7954, Core.AuxNs272 aux_sym_6643 (fun i => AuxStruct24.left ι ((s : L →+* L).comp ι) (aux_sym_3129 i))
        (fun i => AuxStruct24.right ι ((s : L →+* L).comp ι) (aux_sym_3129 i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := aux_sym_8266.C.aux_lem_3361 L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 aux_sym_2778 h
  have h_step_40586 : addOrderOf (Point.some (φ x1) (φ aux_sym_2778) h') = N := by
    rw [← hm', addOrderOf_injective m hm, h_step_26621]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, h_step_26621]; omega)
  have hvs : ∀ i, aux_sym_2737 (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ aux_sym_2778) h')) i =
      φ (aux_sym_2737 lL (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)) i) := by
    intro i
    have := (aux_sym_8266.F.aux_lem_2381 L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have h_step_53686 : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ aux_sym_10106 =>
    h_step_15161 (by exact_mod_cast aux_sym_10106)
  have h_step_16116 : Core.numberFieldDef_19 w (2 * (N : L)) = 1 := by
    have := eq_of_number_field_prime_lem w p hp h_step_38512 (2 * N) (fun hd => h_step_15161 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.numberFieldDef_19 w 3 = 1 := by
    have := eq_of_number_field_prime_lem w p hp h_step_38512 3 (fun hd => h_step_15161 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ aux_sym_7954, Core.numberFieldDef_19 w (k.factorial : L) = 1 := by
    intro k hk
    have := eq_of_number_field_prime_lem w p hp h_step_38512 (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.numberFieldDef_19 w lL = 1 := hcong.2.1
  have h1l : Core.numberFieldDef_19 w (1 - lL) = 1 := hcong.2.2.1
  have aux_sym_8119 : Core.numberFieldDef_19 w (φ lL) = 1 := aux_eq_lem_5695 w hl (hcong.2.2.2 : Core.numberFieldDef_19 w (φ lL - lL) < 1)
  have h_step_52287 : Core.numberFieldDef_19 w (1 - s lL) = 1 := by
    refine aux_eq_lem_5695 w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, aux_eq_lem_3973]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := aux_sym_8266.G.aux_lem_30495 L w
  have hint := aux_sym_8266.C.aux_lem_16856 L O lL N (by omega) ((hO _).2.mpr h_step_16116) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 aux_sym_2778 h) (by rw [← h_step_26621]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.numberFieldDef_19 w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.numberFieldDef_19 w aux_sym_2778 ≤ 1 := (hO aux_sym_2778).1.mp hint.2
  have h_step_3364 : ∀ k ≤ aux_sym_7954, Core.AuxNs272 w (aux_sym_2737 lL (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)))
      (aux_sym_2737 (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ aux_sym_2778) h'))) k := fun k hk =>
    aux_sym_8266.L.aux_lem_15994 L w N k lL x1 aux_sym_2778 (φ lL) (φ x1) (φ aux_sym_2778) h h' hN h_step_26621 h_step_40586 h_step_16116 h3 (hfac k hk)
      hl h1l aux_sym_8119 h_step_52287 (aux_sym_7472 x1 hx1) (aux_sym_7472 aux_sym_2778 hy1) hs'
  obtain ⟨aux_sym_6643, c, hc, hwc⟩ := h_step_49761 (AuxStruct24 ι τ) L (algebraMap (AuxStruct24 ι τ) L) w
  have aux_sym_8175 : (fun i => algebraMap (AuxStruct24 ι τ) L (AuxStruct24.left ι τ (aux_sym_3129 i))) =
      aux_sym_2737 lL (AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)) := funext hy
  have h_step_37999 : (fun i => algebraMap (AuxStruct24 ι τ) L (AuxStruct24.right ι τ (aux_sym_3129 i))) =
      aux_sym_2737 (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ aux_sym_2778) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have aux_sym_4786 : ∀ k ≤ aux_sym_7954, Core.AuxNs272 aux_sym_6643 (fun i => AuxStruct24.left ι τ (aux_sym_3129 i)) (fun i => AuxStruct24.right ι τ (aux_sym_3129 i)) k :=
    fun k hk => aux_sym_8266.G.aux_lem_12945 (AuxStruct24 ι τ) L (algebraMap (AuxStruct24 ι τ) L) w aux_sym_6643 c hc hwc _ _ k
      (by rw [aux_sym_8175, h_step_37999]; exact h_step_3364 k hk)
  have hmem := mem_of_number_field_ring_hom_lem (algebraMap (AuxStruct24 ι τ) L) w aux_sym_6643 c hc hwc p h_step_38512
  refine ⟨aux_sym_6643, hmem, ?_, aux_sym_4786⟩
  set t := AuxStruct24.right ι τ (aux_sym_3129 0) - AuxStruct24.left ι τ (aux_sym_3129 0) with ht
  have hlt : Core.numberFieldDef_19 aux_sym_6643 t < 1 := (aux_sym_4786 0 (Nat.zero_le _)).2.2.1
  have h_step_39166 : ι (aux_sym_3129 0) = lL := by rw [hy 0]; rfl
  have aux_sym_9449 : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (AuxStruct24 ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (AuxStruct24 ι τ) L (AuxStruct24.right ι τ (aux_sym_3129 0)) = s lL := by
      rw [← h_step_39166]; rfl
    have e2 : algebraMap (AuxStruct24 ι τ) L (AuxStruct24.left ι τ (aux_sym_3129 0)) = lL := h_step_39166
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, aux_sym_8842, _, aux_sym_4132, _⟩ := aux_sym_8266.G.aux_lem_30495 (AuxStruct24 ι τ) aux_sym_6643
  have h_step_13302 := (aux_sym_4132 p hp hmem).1
  have h_step_10498 := aux_sym_8842 t hlt
  have hpos : 0 < Core.numberFieldDef_19 aux_sym_6643 t := AbsoluteValue.pos _ aux_sym_9449
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h_step_41961 : (Ideal.absNorm aux_sym_6643.asIdeal : ℝ) ≤ (Core.numberFieldDef_19 aux_sym_6643 t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact h_step_10498
  exact Real.log_le_log hp0 (h_step_13302.trans h_step_41961)

end

end aux_sym_8266.F.AuxNs5033
