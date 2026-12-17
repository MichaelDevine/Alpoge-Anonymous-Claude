import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule10
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395

open Module IntermediateField

theorem aux_sym_10934 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (hC : AuxNs2638)
    (P : aux_sym_9762 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k)
    (hab : ∀ c, a (algebraMap k F c) = algebraMap k F (b c)) (hz : a P.aux_sym_350 ∈ P.R) {u : F}
    (hu : u ∈ P.R) : a u ∈ P.R :=
  (hC.fld_264 k F P P.aux_sym_350 a b (P.aux_eq_lem_12895 hC.fld_1474) hab).1.2 hz u hu

theorem aux_lem_15573 : auxDef_11833 := by
  intro aux_sym_6199 k F _ _ _ _ X hV
  have hC := aux_sym_6199.aux_sym_5632
  have h_step_14264 := aux_sym_6199.pairing
  have hM := hC.aux_sym_7194
  have hK0 := hC.fld_124
  have hR := hC.aux_sym_1768
  have hP := hC.fld_1474
  have aux_sym_5944 := hC.fld_2726
  have hI := hC.aux_sym_3971
  have hE := hC.aux_sym_4124
  have hO := hC.fld_949
  have h_step_25852 := hC.fld_1197
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := by
    intro c h
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  have hx0 : X.x ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have aux_sym_6778 : Transcendental k X.x := by
    intro halg
    have : IsAlgClosed k := AuxNs699.fld_78 (F := F)
    have : FiniteDimensional k k⟮X.x⟯ := adjoin.finiteDimensional halg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮X.x⟯)).2
      ⟨X.x, mem_adjoin_simple_self k X.x⟩
    exact hnc c (congrArg Subtype.val hc).symm
  let L : AuxNs84 k F := Finsupp.mapRange (fun m : ℤ => max 0 (-m)) (by simp) (aux_decl_448 k X.x)
  have hLP : ∀ P : aux_sym_9762 k F, L P = max 0 (-P.aux_sym_61 X.x) := by
    intro P
    simp only [L, Finsupp.mapRange_apply, aux_sym_171 aux_sym_5944 hx0 P]
  have hu : ∀ P : aux_sym_9762 k F, ∃ u : F, u ∈ P.R ∧ X.D u ≠ 0 ∧
      P.aux_sym_61 (X.D u) = 2 * max 0 (-P.aux_sym_61 X.x) ∧ ∀ a : Derivation ℤ F F, a X.x = 0 → a u = 0 := by
    intro P
    by_cases aux_sym_1561 : P.aux_decl_218 0 X.x
    · refine ⟨X.x, (hR k F P _).2 aux_sym_1561, by rw [X.hD]; exact one_ne_zero, ?_, fun a ha => ha⟩
      have h0 := (P.aux_iff_lem_967 hx0).1 aux_sym_1561
      rw [X.hD, P.aux_lem_603 hM, max_eq_left (by omega : -P.aux_sym_61 X.x ≤ 0)]
      ring
    · have hlt : P.aux_sym_61 X.x < 0 := by
        by_contra h
        exact aux_sym_1561 (Or.inr (by omega))
      refine ⟨X.x⁻¹, (hR k F P _).2 (Or.inr (by rw [P.aux_eq_lem_15486 hM hx0]; omega)), ?_, ?_, ?_⟩
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0)
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, P.aux_sym_285 hM,
          P.aux_lem_108 hM (inv_ne_zero hx0), P.aux_eq_lem_15486 hM hx0,
          max_eq_right (by omega : (0 : ℤ) ≤ -P.aux_sym_61 X.x)]
        push_cast
        ring
      · intro a ha
        rw [Derivation.leibniz_inv, ha, smul_zero]
  have hKL : ∀ P : aux_sym_9762 k F, 0 ≤ X.K P + 2 * max 0 (-P.aux_sym_61 X.x) := by
    intro P
    obtain ⟨u, h_step_1129, h_step_32482, h_step_14456, -⟩ := hu P
    have aux_sym_10234 := P.aux_eq_lem_12895 hP
    obtain ⟨hDz, hKP⟩ := Frame.aux_ne_zero_lem_1183 hK0 hE hO h_step_25852 X P aux_sym_10234
    let a' : Derivation ℤ F F := ((X.D P.aux_sym_350)⁻¹ • X.D).restrictScalars ℤ
    have ha' : ∀ f, a' f = (X.D P.aux_sym_350)⁻¹ * X.D f := fun f => rfl
    have hk : a' P.aux_sym_350 ∈ P.R := by
      rw [ha', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hab : ∀ c, a' (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c
      rw [ha', Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
    have h1 := aux_sym_10934 hC P a' 0 hab hk h_step_1129
    rw [hR k F P] at h1
    have aux_sym_8036 : a' u ≠ 0 := by rw [ha']; exact mul_ne_zero (inv_ne_zero hDz) h_step_32482
    have h2 := (P.aux_iff_lem_967 aux_sym_8036).1 h1
    rw [ha', hM k F P _ _ (inv_ne_zero hDz) h_step_32482, P.aux_eq_lem_15486 hM hDz, h_step_14456] at h2
    rw [hKP]
    linarith
  have hq : ∀ h ∈ aux_sym_2217 k (X.K - (2 : ℤ) • L), h ∈ X.R 2 0 := by
    intro h hh
    rw [hI k F] at hh
    show h ∈ aux_sym_2217 k ((2 : ℤ) • X.K + 0)
    rw [hI k F]
    intro P
    have h1 := hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at h1
    simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
    exact P.aux_lem_27824 (by linarith [hKL P]) h1
  have h_step_12338 : ∀ (d : Derivation ℤ k k) (a₀ : Derivation ℤ F F), AuxNs1031 d a₀ → a₀ X.x = 0 →
      ∀ h ∈ aux_sym_2217 k (X.K - (2 : ℤ) • L), ∀ P : aux_sym_9762 k F,
        X.aux_sym_81 P (h * a₀ P.aux_sym_350 / X.D P.aux_sym_350) = 0 := by
    intro d a₀ hl ha0 h hh P
    obtain ⟨u, h_step_1129, h_step_32482, h_step_14456, hau⟩ := hu P
    have aux_sym_10234 := P.aux_eq_lem_12895 hP
    obtain ⟨hDz, hKP⟩ := Frame.aux_ne_zero_lem_1183 hK0 hE hO h_step_25852 X P aux_sym_10234
    let b₀ : Derivation ℤ F F := a₀ - ((a₀ P.aux_sym_350 * (X.D P.aux_sym_350)⁻¹) • X.D).restrictScalars ℤ
    have hb₀ : ∀ f, b₀ f = a₀ f - a₀ P.aux_sym_350 * (X.D P.aux_sym_350)⁻¹ * X.D f := fun f => rfl
    have hbz : b₀ P.aux_sym_350 ∈ P.R := by
      rw [hb₀, mul_assoc, inv_mul_cancel₀ hDz, mul_one, sub_self]
      exact P.R.zero_mem
    have hbc : ∀ c, b₀ (algebraMap k F c) = algebraMap k F (d c) := by
      intro c
      rw [hb₀, Derivation.map_algebraMap, mul_zero, sub_zero]
      exact hl c
    have hbu := aux_sym_10934 hC P b₀ d hbc hbz h_step_1129
    rw [hb₀, hau a₀ ha0, zero_sub] at hbu
    have hs : P.aux_decl_218 0 (a₀ P.aux_sym_350 * (X.D P.aux_sym_350)⁻¹ * X.D u) := by
      have h1 := P.R.neg_mem _ hbu
      rw [neg_neg] at h1
      exact (hR k F P _).1 h1
    apply hC.fld_2770 k F X P
    have hh' := (hI k F _ h).1 hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at hh'
    have hfac : P.aux_decl_218 0 (h / (X.D u * X.D P.aux_sym_350)) := by
      by_cases h0 : h = 0
      · exact Or.inl (by simp [h0])
      · refine Or.inr ?_
        rw [P.aux_eq_lem_10546 hM h0 (mul_ne_zero h_step_32482 hDz), hM k F P _ _ h_step_32482 hDz, h_step_14456]
        have h3 := (P.aux_iff_lem_967 h0).1 hh'
        linarith
    have heq : h * a₀ P.aux_sym_350 / X.D P.aux_sym_350 =
        (h / (X.D u * X.D P.aux_sym_350)) * (a₀ P.aux_sym_350 * (X.D P.aux_sym_350)⁻¹ * X.D u) * X.D P.aux_sym_350 := by
      field_simp
    rw [heq, hKP, neg_neg]
    have h4 := P.aux_sym_1014 hM (P.aux_sym_1014 hM hfac hs) ((P.aux_iff_lem_967 hDz).2 le_rfl)
    simpa using h4
  have hbot : ∀ h ∈ aux_sym_2217 k (X.K - (2 : ℤ) • L), h = 0 := by
    intro h hh
    have hqm := hq h hh
    refine hV h hqm ?_
    intro d a hla
    obtain ⟨hlift, θ, hθ, -⟩ := h_step_14264 k F X
    obtain ⟨a₀, ⟨h_step_17229, ha0⟩, -⟩ := hlift d 0
    have e1 : aux_sym_1211 X a h = θ d ⟨h, hqm⟩ := hθ d a hla ⟨h, hqm⟩
    have e0 : aux_sym_1211 X a₀ h = θ d ⟨h, hqm⟩ := hθ d a₀ h_step_17229 ⟨h, hqm⟩
    rw [e1, ← e0]
    unfold aux_sym_1211
    rw [finsum_congr (fun P => h_step_12338 d a₀ h_step_17229 ha0 h hh P)]
    exact finsum_zero
  have h_step_56140 : finrank k (aux_sym_2217 k (X.K - (2 : ℤ) • L)) = 0 := by
    have h1 : aux_sym_2217 k (X.K - (2 : ℤ) • L) = ⊥ := (Submodule.eq_bot_iff _).2 hbot
    rw [h1, finrank_bot]
  have h_step_10213 := hC.aux_sym_3234 k F X ((2 : ℤ) • L)
  have h_step_13698 : L.aux_sym_377 = (finrank k⟮X.x⟯ F : ℤ) := by
    rw [← (hC.aux_sym_5160 k F X.x hnc).2]
    unfold AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  rw [h_step_56140, AuxNs84.aux_lem_9692, h_step_13698] at h_step_10213
  have := hC.fld_1753 k F ((2 : ℤ) • L)
  have hmem : ∀ i : Fin 3, X.x ^ (i : ℕ) ∈ aux_sym_2217 k ((2 : ℤ) • L) := by
    intro i
    rw [hI k F]
    intro P
    refine Or.inr ?_
    rw [P.aux_lem_108 hM hx0]
    simp only [Finsupp.smul_apply, smul_eq_mul, hLP]
    have hi : ((i : ℕ) : ℤ) ≤ 2 := by have := i.isLt; omega
    have aux_sym_8999 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    rcases le_or_gt 0 (P.aux_sym_61 X.x) with h | h
    · rw [max_eq_left (by omega : -P.aux_sym_61 X.x ≤ 0)]
      nlinarith
    · rw [max_eq_right (by omega : (0 : ℤ) ≤ -P.aux_sym_61 X.x)]
      nlinarith
  have hli : LinearIndependent k (fun i : Fin 3 => X.x ^ (i : ℕ)) := by
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval X.x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 aux_sym_6778))
    have h2 := h1.comp (fun i : Fin 3 => (i : ℕ)) Fin.val_injective
    convert h2 using 1
    funext i
    simp [Polynomial.coe_basisMonomials]
  let v : Fin 3 → aux_sym_2217 k ((2 : ℤ) • L) := fun i => ⟨X.x ^ (i : ℕ), hmem i⟩
  have aux_sym_6589 : LinearIndependent k v := LinearIndependent.of_comp (aux_sym_2217 k ((2 : ℤ) • L)).subtype hli
  have h3 := aux_sym_6589.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3
  push_cast at h_step_10213
  omega

end aux_sym_5167.AuxNs6291.AuxNs395
