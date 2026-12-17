module
public import Proofs.MvPolynomial.MvpolyMatrixComplex33
public import Proofs.MvPolynomial.MvpolyMatrixDet59
public import Proofs.MvPolynomial.MvpolyPolyMatrix88
public import Proofs.General.AuxLemmas112

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

def auxDef_12342 : Prop :=
  matrixComplexDef_192 → matrixComplexDef_55 → matrixComplexDef_5 → matrixComplexDef_188 →
    matrixComplexDef_101 →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ), mvpolyMatrixComplexDef_53 k → mvpolyMatrixComplexDef_38 m →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → matrixComplexDef_116 g M

def auxDef_7483 : Prop :=
  matrixComplexDef_55 → matrixComplexDef_144 → matrixComplexDef_63 →
    ∀ g K₁ K₂ K₃ : ℕ, (∀ M : ℕ, 0 < M → 2 * K₁ ∣ M → matrixComplexDef_116 g M) →
      matrixComplexDef_148 g 2 K₂ → matrixDetComplexDef_21 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → matrixComplexOptionDef_4 g M

def auxDef_11236 : Prop :=
  matrixComplexDef_144 → matrixComplexDef_63 →
    ∀ g K K₂ : ℕ, (∀ M : ℕ, 0 < M → 2 * K ∣ M → matrixComplexDef_116 g M) →
      matrixComplexContinuousDef g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → matrixComplexEventuallyDef_3 g M

def auxDef_8709 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (aux_sym_10258 B B' aux_sym_1091 aux_sym_9807 aux_sym_9554 h_step_21805 : ℕ → ℕ) (g : ℕ) : ℕ :=
  4 * auxDef_10351 (auxDef_1743 aux_sym_10258 B B') (auxDef_4525 k m fun _ N => 2 * N) g *
    (2 * max (B g) 1) * (2 * m g 2 (k g) * 4 * aux_sym_9807 g) *
    (4 * max (B' g) 1 * (2 * m g 2 (k g) * aux_sym_1091 g)) * auxDef_1743 aux_sym_10258 B B' g * aux_sym_9554 g * h_step_21805 g

theorem aux_lem_33432
    (h_step_15230 : auxDef_12342) (h_step_9933 : auxDef_7483)
    (h_step_37694 : auxDef_11236) (h_step_23920 : auxDef_4780)
    (h_step_52336 : auxDef_2589) (h_step_2556 : auxDef_307)
    (h_step_29866 : auxDef_7415) (h_step_26896 : auxDef_12318)
    (h_step_51955 : auxDef_10670) (h_step_42821 : auxDef_7428)
    (h_step_14506 : auxDef_1212) (h_step_26453 : auxDef_3786)
    (h_step_39538 : auxDef_4918) (h_step_26511 : auxDef_10887)
    (h_step_54850 : auxDef_631) (h_step_35012 : auxDef_944)
    (h_step_48363 : auxDef_431) (h_step_22414 : auxDef_6509)
    (h_step_32095 : auxDef_7833) (h_step_18581 : auxDef_2044)
    (h_step_53912 : auxDef_12892)
    (hBD : mvpolyMatrixLinIndepDef) (h_step_15741 : matrixComplexDef_188) (h_step_23062 : matrixComplexDef_5)
    (h_step_20144 : matrixComplexDef_55) (h_step_53567 : matrixLinIndepComplexDef)
    {k : ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : mvpolyMatrixComplexDef_38 m) {aux_sym_10258 : ℕ → ℕ}
    (h_step_34942 : ∀ g, 0 < aux_sym_10258 g ∧ ∀ M : ℕ, 0 < M → aux_sym_10258 g ∣ M → matrixComplexDef_143 g M)
    {c : ℕ → ℝ} (hc : auxDef_7165 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → matrixComplexOptionDef_6 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → matrixComplexNormDef_9 g (c g) M) {aux_sym_1091 : ℕ → ℕ}
    (aux_sym_5082 : ∀ g, 0 < aux_sym_1091 g ∧ matrixComplexContinuousDef g 2 (aux_sym_1091 g)) {aux_sym_9807 : ℕ → ℕ}
    (hKs : ∀ g, 0 < aux_sym_9807 g ∧ matrixDetComplexDef_21 g (aux_sym_9807 g)) {aux_sym_9554 : ℕ → ℕ}
    (h_step_15150 : ∀ g, 0 < aux_sym_9554 g ∧ ∀ M : ℕ, 0 < M → aux_sym_9554 g ∣ M → numberFieldMvpolyMatrixDef_7 g M)
    {h_step_21805 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_step_9096 : auxDef_3245 h_step_21805 D) :
    auxDef_6070 (auxDef_8709 k m aux_sym_10258 B B' aux_sym_1091 aux_sym_9807 aux_sym_9554 h_step_21805) D := by
  have hχ : matrixComplexFinsetDef := aux_lem_4083
  have h_step_43326 : mvpolyMatrixFinrankDef := aux_lem_11827
  have hprime : matrixRingHomComplexDef_2 := aux_lem_4365 aux_lem_15788
  have h_step_25375 : mvpolyMatrixRingHomDef_27 := aux_lem_13112 aux_lem_15788
    aux_lem_31008 h_step_53567 h_step_43326
  have h_step_35962 : matrixComplexDef_144 := aux_lem_11248 h_step_15741 h_step_20144
  have aux_sym_2752 : matrixComplexDef_63 := aux_lem_1897 h_step_20144
  have h_step_7463 : matrixComplexExpDef_14 := aux_lem_33535
    aux_lem_8825 h_step_20144 h_step_15741 aux_lem_31008
    aux_lem_20665
  have hJ2 : matrixComplexDef_101 :=
    aux_lem_6368 aux_lem_31008 h_step_20144 h_step_7463
  have hU : ∀ g : ℕ, matrixComplexNormDef_13 g :=
    aux_lem_5023 aux_lem_11914
  have h_step_13947 := h_step_42821 h_step_2556 h_step_29866 h_step_26896 (aux_lem_24670 hBD) aux_sym_10258 B B' c h_step_34942 hc hB hB'
  have hm0 : ∀ g, 0 < m g 2 (k g) := fun g => (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).1
  have h_step_44515 : auxDef_8514 (auxDef_4525 k m fun _ N => 2 * N) := fun g =>
    ⟨Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num), fun M hM hd =>
      h_step_52336 aux_lem_8064 h_step_20144 h_step_23062 h_step_15741 hJ2 aux_sym_2752 k m (fun _ N => 2 * N) hk hm
        h_step_23920 g M hM ((Nat.dvd_lcm_left _ _).trans hd) ((Nat.dvd_lcm_right _ _).trans hd)⟩
  have hconj := h_step_14506 h_step_51955 hprime h_step_25375 h_step_20144 _ _ h_step_13947 h_step_44515
  have h_step_9376 : ∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixRingHomDef_26 g M hM := fun g M hM =>
    aux_lem_10010 g M hM
      (aux_lem_24605 g M hM (aux_lem_26835 (g := g) (M := M))
        (aux_lem_30242 g M) (hU g) (aux_lem_31010 g M hM))
  intro g
  have aux_sym_989 : 0 < auxDef_1743 aux_sym_10258 B B' g := by
    unfold auxDef_1743; have := (h_step_34942 g).1; positivity
  have hs0 : 0 < auxDef_4525 k m (fun _ N => 2 * N) g :=
    Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num)
  have hc0 : 0 < auxDef_10351 (auxDef_1743 aux_sym_10258 B B') (auxDef_4525 k m fun _ N => 2 * N) g := by
    unfold auxDef_10351; exact Nat.mul_pos two_pos (Nat.lcm_pos four_pos (Nat.lcm_pos aux_sym_989 hs0))
  refine ⟨?_, fun M hM hd => ?_⟩
  · unfold auxDef_8709
    have := hm0 g; have := (aux_sym_5082 g).1; have := (hKs g).1; have := (h_step_15150 g).1; have := (h_step_9096 g).1
    positivity
  set aux_sym_9593 := auxDef_10351 (auxDef_1743 aux_sym_10258 B B') (auxDef_4525 k m fun _ N => 2 * N) g
  set aux_sym_1288 := auxDef_1743 aux_sym_10258 B B' g with h_step_17743
  set Z := 2 * max (B g) 1
  set W := 2 * m g 2 (k g) * 4 * aux_sym_9807 g
  set P := 4 * max (B' g) 1 * (2 * m g 2 (k g) * aux_sym_1091 g)
  have hd' : 4 * aux_sym_9593 * Z * W * P * aux_sym_1288 * aux_sym_9554 g * h_step_21805 g ∣ M := hd
  have h4 : 4 ∣ M := dvd_trans ⟨aux_sym_9593 * Z * W * P * aux_sym_1288 * aux_sym_9554 g * h_step_21805 g, by ring⟩ hd'
  have hLc : aux_sym_9593 ∣ M := dvd_trans ⟨4 * Z * W * P * aux_sym_1288 * aux_sym_9554 g * h_step_21805 g, by ring⟩ hd'
  have aux_sym_5944 : Z ∣ M := dvd_trans ⟨4 * aux_sym_9593 * W * P * aux_sym_1288 * aux_sym_9554 g * h_step_21805 g, by ring⟩ hd'
  have hW : W ∣ M := dvd_trans ⟨4 * aux_sym_9593 * Z * P * aux_sym_1288 * aux_sym_9554 g * h_step_21805 g, by ring⟩ hd'
  have hP : P ∣ M := dvd_trans ⟨4 * aux_sym_9593 * Z * W * aux_sym_1288 * aux_sym_9554 g * h_step_21805 g, by ring⟩ hd'
  have h_step_47151 : aux_sym_1288 ∣ M := dvd_trans ⟨4 * aux_sym_9593 * Z * W * P * aux_sym_9554 g * h_step_21805 g, by ring⟩ hd'
  have h_step_39342 : aux_sym_9554 g ∣ M := dvd_trans ⟨4 * aux_sym_9593 * Z * W * P * aux_sym_1288 * h_step_21805 g, by ring⟩ hd'
  have h_step_27527 : h_step_21805 g ∣ M := dvd_trans ⟨4 * aux_sym_9593 * Z * W * P * aux_sym_1288 * aux_sym_9554 g, by ring⟩ hd'
  have h_step_31897 : aux_sym_10258 g ∣ M :=
    dvd_trans ⟨2 * max (B g) 1 * (4 * max (B' g) 1), by rw [h_step_17743]; unfold auxDef_1743; ring⟩ h_step_47151
  have h_step_26438 : B' g ≤ M := by
    have h1 : 4 * max (B' g) 1 ∣ M := dvd_trans ⟨2 * m g 2 (k g) * aux_sym_1091 g, by ring⟩ hP
    have h2 := Nat.le_of_dvd hM h1
    have h3 := le_max_left (B' g) 1
    omega
  have h_step_30516 : ∀ M' : ℕ, 0 < M' → 2 * m g 2 (k g) ∣ M' → matrixComplexDef_116 g M' :=
    h_step_15230 aux_lem_8064 h_step_20144 h_step_23062 h_step_15741 hJ2 k m hk hm g
  have h_step_43132 : matrixComplexDef_148 g 2 4 := fun M' h0 h1 h2 =>
    (h_step_23920 g 2 le_rfl).2 M' h0 h1 h2
  have h_step_17731 : matrixComplexDef_143 g M := (h_step_34942 g).2 M hM h_step_31897
  have h_step_281 : matrixComplexOptionDef_3 g M :=
    h_step_2556 aux_lem_33507 aux_lem_11113 aux_lem_2214
      g (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM aux_sym_5944
  have h_step_54666 : complexFinsetEvalDef_4 g M := (h_step_13947 g).2 M hM h_step_47151
  have h_step_30663 : matrixComplexOptionDef_4 g M :=
    h_step_9933 h_step_20144 h_step_35962 aux_sym_2752 g (m g 2 (k g)) 4 (aux_sym_9807 g) h_step_30516 h_step_43132 (hKs g).2 M hM hW
  have h_step_25127 : matrixComplexEventuallyDef_3 g M :=
    h_step_37694 h_step_35962 aux_sym_2752 g (m g 2 (k g)) (aux_sym_1091 g) h_step_30516 (aux_sym_5082 g).2 M hM
      (dvd_trans ⟨4 * max (B' g) 1, by ring⟩ hP)
  have hbdd : matrixComplexNhdsDef_8 g M :=
    h_step_22414 aux_lem_16347 aux_lem_29428 h_step_20144 g (c g)
      (hc g).1 (hc g).2 (B' g) (fun M' h => hB' g M' h) M hM h4 h_step_26438
  have h_step_42453 : matrixComplexNhdsDef_2 g M :=
    h_step_48363 aux_lem_16347 g M hM hbdd h_step_25127
  have hwc : continuousOptionDef_2 g M :=
    h_step_18581 aux_lem_2214 g M hM h_step_30663 h_step_54666 h_step_42453
  have h_step_31414 : matrixComplexDerivDef_27 g M := h_step_54850 aux_lem_2214 g M hM h_step_17731 h_step_281
  have hcov : matrixComplexNhdsDef g M := h_step_35012 hχ g M hM h4 h_step_54666 h_step_42453
  have hgp : mvpolyMatrixComplexDef_5 g M := h_step_26511 hχ aux_lem_7997
    (aux_lem_24319 aux_lem_10541
      aux_lem_15296 aux_lem_24460 aux_lem_14736
      aux_lem_17384
      (aux_lem_21464 aux_lem_717
        (aux_lem_1719 aux_lem_20455
          aux_lem_7494))
      aux_lem_18520 aux_lem_17656) g M hM h4 h_step_31414 hcov
  obtain ⟨hD0, hden⟩ := (h_step_9096 g).2 M hM h_step_27527
  have h_step_25922 : mvpolyPolyMatrixDef_8 g M := fun I => by
    obtain ⟨q, hq, -, hrel⟩ := hden I
    exact ⟨q, hq, hrel⟩
  have h_step_33853 : mvpolyMatrixComplexDef_52 g M :=
    h_step_32095 (aux_lem_23688
        (aux_lem_9564 aux_lem_1738))
      aux_lem_6578 aux_lem_7997 aux_lem_21371
      aux_lem_15788 aux_lem_4630 hχ g M hM h4 h_step_25922 h_step_30663 hwc hgp
  have h_step_17530 : mvpolyMatrixComplexDef_10 g M :=
    h_step_26453 (fun g M => aux_lem_17858
      (aux_lem_26835 (g := g) (M := M)) (aux_lem_30242 g M) (hU g))
      g M hM h_step_33853
  have aux_sym_6672 : numberFieldMvpolyMatrixDef_42 g M hM :=
    h_step_39538 h_step_9376 (aux_lem_23907 aux_lem_33284)
      (aux_lem_9102
        (aux_lem_33512 aux_lem_15788 aux_lem_19742)
        aux_lem_26297 aux_lem_15788)
      (aux_lem_5697 h_step_25375) aux_lem_21371 aux_lem_22267
      aux_lem_15413 aux_lem_13116 hχ g M hM h4 h_step_17530 ((h_step_15150 g).2 M hM h_step_39342) h_step_281
  have h_step_42392 : numberFieldMvpolyMatrixDef_11 g M hM (D g M) :=
    aux_lem_16514 aux_lem_24139 aux_lem_28946
      aux_lem_20765 aux_lem_28845 aux_lem_19580 aux_lem_16289
      aux_lem_26002 hχ g M hM (D g M) h4 (h_step_53912 g M (D g M) hD0 hden)
  exact ⟨hD0, aux_lem_18924 aux_lem_15413 aux_lem_23465
    aux_lem_8152 aux_lem_31617 g M hM (D g M)
    (aux_lem_30760 aux_lem_15413 aux_lem_13116 g M hM
      ((hconj g).2 M hM hLc)) aux_sym_6672 h_step_42392⟩

theorem aux_lem_28752 {L : ℕ → ℕ} {N : ℕ → ℕ → ℕ}
    (h : auxDef_6070 L N) : auxDef_11304 := fun g =>
  ⟨L g, (h g).1, fun M hM hd => ⟨N g M, ((h g).2 M hM hd).1, ((h g).2 M hM hd).2⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs6654
