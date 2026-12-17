import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxDefs45

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907

open AuxNs3968.AuxNs4853
open AuxNs3968.AuxNs4853 Set Cone AuxNs3968
open scoped LaurentSeries

open Filter Topology Metric

namespace AuxNs476

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem eq_of_ring_hom_lem_424 (M : aux_sym_126 R g n) (ρ : R →+* R') : (M.map ρ).aux_sym_201 = ρ ∘ M.aux_sym_201 := by
  funext p
  cases p <;> rfl

theorem of_ring_hom_finset_lem {S₀ : Finset ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs2025 S₀) (ρ : R →+* R')
    (hV : (C.map ρ).AuxNs91) : (C.map ρ).AuxNs2025 S₀ := by
  refine ⟨hV, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
  · intro j w hw
    show ρ (C.c j w) = 0
    rw [hC.2.1 j w hw, map_zero]
  · ext n
    show ρ ((C.f (2 * g)).coeff n) = _
    rw [hC.2.2.1.1, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · intro h hh hgp
    show ρ ((C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))) = 0
    rw [hC.2.2.1.2 h hh hgp, map_zero]

end Maps

theorem aux_lem_25317 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem aux_lem_31435 {R : Type} [CommRing R] [Algebra ℚ R] (g : ℕ) :
    IsUnit (small g : R) := by
  have h := (aux_lem_25317 (K := ℚ) g).map (algebraMap ℚ R)
  rwa [map_natCast] at h

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem aux_eq_lem_201 (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem aux_lt_lem_1339 : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem aux_iff_lem_1235 (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (aux_lt_lem_1339 O s) hs

theorem aux_eq_lem_840 (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((aux_iff_lem_1235 hs b a).1 h.ge) ((aux_iff_lem_1235 hs a b).1 h.le)

theorem aux_le_lem_47 (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : auxDef_7863 O s a n) (hb : auxDef_7863 O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [aux_eq_lem_201, aux_eq_lem_201] at h1
  exact (aux_iff_lem_1235 hs n n').1 h1

theorem aux_iff_lem_1178 (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : auxDef_7863 O s a₀ n₀) (h₁ : auxDef_7863 O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have aux_sym_6589 : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, aux_eq_lem_201, ← zpow_natCast, ← zpow_mul]
  rw [← aux_iff_lem_1235 hs (j * m + n₁) n₀, zpow_add₀ (aux_lt_lem_1339 O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [aux_sym_6589, hl', aux_eq_lem_201] at hl
    exact hl.trans ((h₀.1 l).trans_eq (aux_eq_lem_201 O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [aux_sym_6589, hl, aux_eq_lem_201]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [aux_eq_lem_201] at h2
    exact mul_le_mul_right h2 _

theorem of_ring_hom_lem_212 (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : auxDef_7863 O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, aux_eq_lem_201] at hl
    exact (zpow_ne_zero n (aux_lt_lem_1339 O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, aux_eq_lem_201, aux_eq_lem_201, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← aux_eq_lem_840 hs hl]; ring⟩

theorem eq_of_ring_hom_lem_112 {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, aux_eq_lem_201, aux_eq_lem_201, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section AuxNs6470

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem aux_lem_6933 (h : complexEventuallyNhdsDef_13 σ φ a) (h' : complexEventuallyNhdsDef_13 σ φ' b) :
    complexEventuallyNhdsDef_13 σ (φ - φ') (a - b) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with s h1 h2
  have e : (φ - φ') (σ s) - (a - b) * Real.log (‖s‖ ^ 2) =
      (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (φ' (σ s) - b * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.sub_apply]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem aux_lem_20623 (k : ℝ) (h : complexEventuallyNhdsDef_13 σ φ a) : complexEventuallyNhdsDef_13 σ (k • φ) (k * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|k| * c, ?_⟩
  filter_upwards [hc] with s h1
  have e : (k • φ) (σ s) - k * a * Real.log (‖s‖ ^ 2) =
      k * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem log_lem_66 (B : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Real.log (‖s‖ ^ 2) < B := by
  have hr : 0 < min 1 (Real.exp B) := lt_min one_pos (Real.exp_pos B)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) (min 1 (Real.exp B)) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  rw [mem_ball, dist_zero_right] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 (by simpa using hs0)
  have h_step_13577 : ‖s‖ < 1 := hs.trans_le (min_le_left _ _)
  have h_step_48434 : ‖s‖ < Real.exp B := hs.trans_le (min_le_right _ _)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  nlinarith

theorem aux_eq_lem_13673 (h : complexEventuallyNhdsDef_13 σ φ a) (h' : complexEventuallyNhdsDef_13 σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := aux_lem_6933 h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, aux_sym_4074⟩ := (hc.and (log_lem_66 (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end AuxNs6470

end AuxNs476

open AuxNs476

theorem AuxNs476 : auxDef_2098 := by
  intro hG h_step_6722 aux_sym_3059 h_step_51169 h_step_8232 h_step_53199 h_step_32240 g n S₀ Q co cell hg hD R _ _ _ M len m k w X _ U ρ hM hm hR
    hU aux_sym_3024 σ hσ
  obtain ⟨G⟩ := hG.aux_sym_2676
  obtain ⟨h_step_47516, hs1, hdisc, aux_sym_5406, h_step_52181⟩ := hG.aux_sym_5543 G
  obtain ⟨aux_sym_9724, h_step_22640⟩ := h_step_52181 R (ρ ∘ σ) fun a => ((hG.aux_sym_6718 k X U hU).1 σ hσ).1 _ (aux_sym_3024 a)
  have aux_sym_4595 : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨h_step_31902, hτ1, h_step_33209⟩ := aux_sym_5406 (m * small g) aux_sym_4595
  have aux_sym_9176 : (M.map aux_sym_9724).AuxNs91 :=
    (aux_sym_3059 g n R G.K Unit aux_sym_9724 M hg (aux_lem_31435 g) hM.2).1
  obtain ⟨aux_sym_3759, aux_sym_6804, h_step_23458, r, C', h_step_31128, h_step_47832⟩ := (hG.aux_sym_7308 g hg).2 G (M.map aux_sym_9724).toAuxStruct209 aux_sym_9176.1
  have aux_sym_9197 : ((M.map aux_sym_9724).map h_step_23458).AuxNs91 :=
    (aux_sym_3059 g n G.K G.K Unit h_step_23458 (M.map aux_sym_9724) hg (aux_lem_25317 g) aux_sym_9176).1
  obtain ⟨p, hp⟩ := hG.aux_sym_3707.1 G.K (Fin r) g n ((M.map aux_sym_9724).map h_step_23458) C' hg (aux_lem_25317 g)
    aux_sym_9197 h_step_47832
  set ρ' : R →+* G.K := h_step_31902.comp (h_step_23458.comp aux_sym_9724) with h_step_39170
  have hN : 0 < m * small g * aux_sym_3759 := Nat.mul_pos aux_sym_4595 aux_sym_6804
  have h_step_38211 : G.AuxNs5559 (ρ ∘ σ) (m * small g * aux_sym_3759) ρ' := by
    intro a
    show G.ι (h_step_31902 (h_step_23458 (aux_sym_9724 a))) = _
    rw [hτ1 _ _ (h_step_31128 _ _ (h_step_22640 a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have h_step_44669 := aux_sym_3059 g n G.K G.K (Fin r) h_step_31902 ((M.map aux_sym_9724).map h_step_23458) hg (aux_lem_25317 g) aux_sym_9197
  have hV' : (M.map ρ').AuxNs91 := h_step_44669.1
  have h_step_16026 : (M.map ρ').ringHomDef_38 fun a => (⟨C' a, p a⟩ : aux_sym_126 G.K g n).map h_step_31902 := h_step_44669.2.2 _ hp
  have h_step_6425 : (M.map ρ').AuxNs2025 S₀ := ⟨of_ring_hom_finset_lem hM.1 ρ' hV'.1, hV'⟩
  have hx : (M.map ρ').aux_sym_201 ∘ co = ρ' ∘ (M.aux_sym_201 ∘ co) := by
    rw [eq_of_ring_hom_lem_424]; rfl
  obtain ⟨h_step_26073, aux_sym_8036, h_step_16706⟩ := hR G.K ρ'
  have h_step_15531 : Q.aux_decl_954 ((M.map ρ').aux_sym_201 ∘ co) := by rw [hx]; exact h_step_26073
  obtain ⟨h_step_43531, -, -, -⟩ := h_step_51169 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ h_step_6425 h_step_15531 h_step_16026
  rw [hx] at h_step_43531
  obtain ⟨e, h_step_34869, hS1, hS2⟩ := h_step_8232 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ h_step_6425 h_step_15531 h_step_16026
    G.O G.s hs1 fun a q h => by
      simp only [eq_of_ring_hom_lem_424, Function.comp_apply] at h ⊢
      exact eq_of_ring_hom_lem_112 h_step_33209 hdisc _ h
  rw [hx] at h_step_34869
  obtain ⟨n0, h_step_14704, h_step_6769⟩ := hG.aux_sym_4659 G R X ρ σ _ len ρ' (w 0) hN h_step_38211 (aux_sym_8036 0)
  obtain ⟨n1, aux_sym_9303, h_step_33471⟩ := hG.aux_sym_4659 G R X ρ σ _ len ρ' (w 1) hN h_step_38211 (aux_sym_8036 1)
  obtain ⟨aux_sym_6544, hL2, h_step_4870⟩ := hG.aux_sym_4659 G R X ρ σ _ len ρ' (w 2) hN h_step_38211 (aux_sym_8036 2)
  obtain ⟨aux_sym_1186, aux_sym_7299, h_step_28141⟩ := hG.aux_sym_4659 G R X ρ σ _ len ρ' (w 3) hN h_step_38211 (aux_sym_8036 3)
  have h_step_37899 : ∀ {k : ℤ} {i : Fin 5}, auxDef_7863 G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := of_ring_hom_lem_212 (b := fun l => h_step_23458 (aux_sym_9724 (w i l))) hs1 h_step_33209 hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have h_step_30675 := ((h_step_16706 G.O).2 h_step_43531).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (h_step_34869 j).symm.trans ((h_step_30675 _).trans (aux_iff_lem_1178 hs1 h_step_14704 aux_sym_9303 j m))
  have aux_sym_6640 := (key (-e)).1 le_rfl
  have aux_sym_969 : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := h_step_37899 h_step_14704
  obtain ⟨a1, rfl⟩ := h_step_37899 aux_sym_9303
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have t1 : a0 - a1 + e ≤ 0 := by
    by_contra hc
    have : (m : ℤ) * 1 ≤ m * (a0 - a1 + e) := mul_le_mul_of_nonneg_left (by omega) hm'.le
    nlinarith
  have t2 : 0 ≤ a0 - a1 + e := by
    by_contra hc
    have : (m : ℤ) * (a0 - a1 + e + 1) ≤ m * 0 := mul_le_mul_of_nonneg_left (by omega) hm'.le
    apply aux_sym_969
    nlinarith
  have hdiff : (m : ℤ) * a0 - m * a1 = -e * m := by
    have : a0 - a1 = -e := by omega
    linear_combination (m : ℤ) * this
  have hψ : complexEventuallyNhdsDef_13 σ ((m : ℝ)⁻¹ • (aux_sym_257 ρ (w 0) - aux_sym_257 ρ (w 1)))
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * aux_sym_3759 : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * aux_sym_3759 : ℕ) : ℝ))) :=
    aux_lem_20623 _ (aux_lem_6933 h_step_6769 h_step_33471)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, h_step_38058, h_step_30864, h_step_37681, h_step_54407, h_step_25533⟩ := h_step_53199 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      h_step_6425 h_step_15531 h_step_16026 G.O G.ev (G.s ^ e) h_step_47516 hS1 hS2
    obtain ⟨M', hMod, h0⟩ := h_step_6722 G g n _ e R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 h_step_38211 h_step_38058 h_step_30864 h_step_37681
    refine ⟨_, e, M', hMod, by rw [h0]; exact h_step_54407, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he h_step_7875
      subst he
      have h_step_43943 := h_step_25533 (zpow_zero _) (h0 ▸ h_step_7875)
      rw [hx] at h_step_43943
      obtain ⟨l', hl'⟩ := ((h_step_16706 G.O).2 h_step_43531).2.1 h_step_43943
      have h23 : aux_sym_6544 = aux_sym_1186 :=
        le_antisymm (aux_le_lem_47 hs1 aux_sym_7299 hL2 (h_step_16706 G.O).1) (aux_le_lem_47 hs1 hL2 aux_sym_7299 fun l => ⟨l', hl' l⟩)
      have h := aux_lem_6933 h_step_4870 h_step_28141
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : aux_sym_6544 = aux_sym_1186 := by
      have h := aux_eq_lem_13673 (aux_lem_6933 h_step_4870 h_step_28141) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have h_step_43943 : Q.aux_sym_8606 ((M.map ρ').aux_sym_201 ∘ co) G.O := by
      rw [hx]
      apply ((h_step_16706 G.O).2 h_step_43531).2.2
      obtain ⟨l', hl'⟩ := aux_sym_7299.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, h_step_38058, h_step_30864, h_step_37681, h_step_7875⟩ := h_step_32240 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      h_step_6425 h_step_15531 h_step_16026 G.O G.ev h_step_47516 h_step_43943
    have h_step_19836 : (M.map ρ').AuxNs199 (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact h_step_37681
    obtain ⟨M', hMod, h0⟩ := h_step_6722 G g n _ 0 R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 h_step_38211 h_step_38058 h_step_30864 h_step_19836
    exact ⟨_, M', hMod, by rw [h0]; exact h_step_7875⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
