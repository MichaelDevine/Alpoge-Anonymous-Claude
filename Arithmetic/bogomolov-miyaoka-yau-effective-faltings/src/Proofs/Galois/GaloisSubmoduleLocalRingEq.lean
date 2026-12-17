import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace GaloisSubmoduleNs

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem aux_eq_lem_1796 {P P' : aux_sym_9762 k E} (h : P.R = P'.R) : P = P' := by
  cases P; cases P'; cases h; rfl

private noncomputable abbrev algHomDef_19 : MulAction (E ≃ₐ[F] E) (aux_sym_9762 k E) where
  smul σ Q := Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ)
  one_smul Q := aux_eq_lem_1796 <| by
    ext x
    exact Iff.rfl
  mul_smul σ τ Q := aux_eq_lem_1796 <| by
    ext x
    exact Iff.rfl

attribute [local instance] algHomDef_19

private theorem aux_lem_31464 [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (Q : aux_sym_9762 k E) :
    (σ • Q).aux_sym_277 F = Q.aux_sym_277 F := aux_eq_lem_1796 <| by
  ext a
  change algebraMap F E a ∈ Q.R.comap _ ↔ algebraMap F E a ∈ Q.R
  simp [AuxNs1877.ringHomAlgHomDef]

private theorem aux_eq_lem_5070 (h_step_21574 : auxDef_5780) [AuxNs699 k E] (σ : E ≃ₐ[F] E) (Q : aux_sym_9762 k E)
    (f : E) : (σ • Q).aux_sym_61 (σ f) = Q.aux_sym_61 f :=
  (h_step_21574 k E E (AuxNs1877.ringHomAlgHomDef σ) Q f).1

private theorem eq_of_alg_hom_lem_112 (h_step_21574 : auxDef_5780) [AuxNs699 k E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (Q : aux_sym_9762 k E) : (σ • Q).aux_sym_5212 F = Q.aux_sym_5212 F := by
  unfold aux_sym_9762.aux_sym_5212
  rw [aux_lem_31464]
  have h := aux_eq_lem_5070 h_step_21574 σ Q (algebraMap F E (Q.aux_sym_277 F).aux_sym_350)
  rw [AlgEquiv.commutes] at h
  rw [h]

private theorem alg_hom_card_eq_of_galois_lem_4 (h_step_13020 : galoisAlgHomDef) (hSR : finrankFinsetSumDef) (h_step_21574 : auxDef_5780)
    [FiniteDimensional F E] [IsGalois F E] [AuxNs699 k F] [AuxNs699 k E] (Q : aux_sym_9762 k E) :
    Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q) = Q.aux_sym_5212 F := by
  obtain ⟨S, hS, hsum⟩ := hSR k F E (Q.aux_sym_277 F)
  have h_step_5122 : ∀ Q' ∈ S, Q'.aux_sym_5212 F = Q.aux_sym_5212 F := by
    intro Q' hQ'
    obtain ⟨σ, rfl⟩ := h_step_13020 k F E Q Q' ((hS Q').2 hQ').symm
    exact eq_of_alg_hom_lem_112 h_step_21574 σ Q
  rw [Finset.sum_congr rfl h_step_5122, Finset.sum_const, smul_eq_mul] at hsum
  have h_step_9405 : MulAction.orbit (E ≃ₐ[F] E) Q = (S : Set (aux_sym_9762 k E)) := by
    ext Q'
    simp only [MulAction.mem_orbit_iff, Finset.mem_coe, ← hS]
    constructor
    · rintro ⟨σ, rfl⟩
      exact aux_lem_31464 σ Q
    · intro h
      exact h_step_13020 k F E Q Q' h.symm
  have hidx := MulAction.index_stabilizer (E ≃ₐ[F] E) Q
  rw [h_step_9405, Set.ncard_coe_finset] at hidx
  have hmul := (MulAction.stabilizer (E ≃ₐ[F] E) Q).card_mul_index
  rw [hidx, IsGalois.card_aut_eq_finrank, ← hsum, mul_comm (S.card)] at hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, (hS Q).1 rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem aux_sym_210 (Q : aux_sym_9762 k E) : Q.aux_sym_61 0 = 0 := by
  have h_step_10179 : {n : ℕ | ∃ h : (0 : E) ∈ Q.R, (⟨0, h⟩ : Q.R) ∈ (IsLocalRing.maximalIdeal Q.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Q.R.zero_mem, Submodule.zero_mem _⟩
  unfold aux_sym_9762.aux_sym_61 aux_sym_9762.localRingDef_6
  split_ifs with h0
  · rw [h_step_10179, Nat.sSup_of_not_bddAbove not_bddAbove_univ, Nat.cast_zero]
  · exact absurd Q.R.zero_mem h0

section AuxNs6470

variable (h_step_9791 : auxDef_6758) (h_step_50526 : auxDef_4433) (h_step_39400 : algHomDef_173) [AuxNs699 k E] (Q : aux_sym_9762 k E)
include h_step_9791 h_step_39400

omit h_step_9791 in
private theorem aux_lem_603 : Q.aux_sym_61 (1 : E) = 0 := by
  simpa using h_step_39400 k E Q 1 one_ne_zero

private theorem aux_eq_lem_15486 {a : E} (ha : a ≠ 0) : Q.aux_sym_61 a⁻¹ = -Q.aux_sym_61 a := by
  have h := h_step_9791 k E Q a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_603 h_step_39400] at h
  omega

private theorem aux_sym_7075 {n : ℤ} {a : E} (h : Q.aux_decl_218 n a) : Q.aux_decl_218 n (-a) := by
  unfold aux_sym_9762.aux_decl_218 at *
  by_cases ha : a = 0
  · left
    simp [ha]
  right
  have hm1 : Q.aux_sym_61 (-1 : E) = 0 := by simpa using h_step_39400 k E Q (-1) (by norm_num)
  rw [neg_eq_neg_one_mul, h_step_9791 k E Q _ _ (by norm_num) ha, hm1, zero_add]
  exact h.resolve_left ha

include h_step_50526 in
private theorem aux_sym_3675 {n : ℤ} {a b : E} (ha : Q.aux_decl_218 n a) (hb : Q.aux_decl_218 n b) : Q.aux_decl_218 n (a - b) := by
  rw [sub_eq_add_neg]
  exact h_step_50526 k E Q n a (-b) ha (aux_sym_7075 h_step_9791 h_step_39400 Q hb)

omit h_step_39400 in
private theorem aux_sym_1014 {m n : ℤ} {a b : E} (ha : Q.aux_decl_218 m a) (hb : Q.aux_decl_218 n b) :
    Q.aux_decl_218 (m + n) (a * b) := by
  unfold aux_sym_9762.aux_decl_218 at *
  by_cases a0 : a = 0
  · left
    simp [a0]
  by_cases aux_sym_3389 : b = 0
  · left
    simp [aux_sym_3389]
  right
  rw [h_step_9791 k E Q a b a0 aux_sym_3389]
  have := ha.resolve_left a0
  have := hb.resolve_left aux_sym_3389
  omega

omit h_step_9791 h_step_39400 [AuxNs699 k E] in
private theorem aux_lem_27824 {m n : ℤ} {a : E} (hmn : m ≤ n) (h : Q.aux_decl_218 n a) : Q.aux_decl_218 m a := by
  unfold aux_sym_9762.aux_decl_218 at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

omit h_step_9791 h_step_39400 [AuxNs699 k E] in
private theorem aux_eq_zero_lem_1509 {d : E} (h : ∀ j : ℕ, Q.aux_decl_218 j d) : d = 0 := by
  by_contra hd
  have h1 := (h ((Q.aux_sym_61 d).toNat + 1)).resolve_left hd
  have h2 := Int.self_le_toNat (Q.aux_sym_61 d)
  push_cast at h1
  omega

include h_step_50526 in
private theorem aux_ne_zero_lem_691 {a b : E} (ha : Q.aux_sym_61 a = 1) (a0 : a ≠ 0) (hb : Q.aux_decl_218 2 b) :
    a + b ≠ 0 ∧ Q.aux_sym_61 (a + b) = 1 := by
  have hnot : ¬ Q.aux_decl_218 2 (a + b) := by
    intro h
    have h' : Q.aux_decl_218 2 a := by simpa using aux_sym_3675 h_step_9791 h_step_50526 h_step_39400 Q h hb
    have := h'.resolve_left a0
    omega
  have hab : a + b ≠ 0 := fun h => hnot (Or.inl h)
  have h1 : Q.aux_decl_218 1 (a + b) :=
    h_step_50526 k E Q 1 a b (Or.inr ha.ge) (aux_lem_27824 Q (by norm_num) hb)
  refine ⟨hab, ?_⟩
  have := h1.resolve_left hab
  have : ¬ 2 ≤ Q.aux_sym_61 (a + b) := fun h => hnot (Or.inr h)
  omega

end AuxNs6470

section Fix

variable (h_step_21574 : auxDef_5780) (h_step_9791 : auxDef_6758) (h_step_50526 : auxDef_4433) (h_step_39400 : algHomDef_173) (h_step_20369 : algHomDef_121)
  [AuxNs699 k E] (Q : aux_sym_9762 k E)

include h_step_21574 in
private theorem eq_of_alg_hom_lem_37 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) (f : E) : Q.aux_sym_61 (σ f) = Q.aux_sym_61 f := by
  have h := aux_eq_lem_5070 h_step_21574 σ Q f
  rwa [hσ] at h

include h_step_21574 in
private theorem of_alg_hom_lem_169 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) {n : ℤ} {a : E} (h : Q.aux_decl_218 n a) :
    Q.aux_decl_218 n (σ a) := by
  unfold aux_sym_9762.aux_decl_218 at *
  rcases h with h | h
  · left
    simp [h]
  · right
    rwa [eq_of_alg_hom_lem_37 h_step_21574 Q hσ]

include h_step_21574 h_step_9791 h_step_50526 h_step_39400 h_step_20369 in
private theorem eq_of_alg_hom_lem_283 [FiniteDimensional F E] (z : E) (hz : Q.aux_sym_61 z = 1)
    (ρ : E ≃ₐ[F] E) (hρ : ρ • Q = Q) (h2 : Q.aux_decl_218 2 (ρ z - z)) : ρ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [aux_sym_210] at hz
    exact zero_ne_one hz
  have aux_sym_5406 : ∀ n : ℕ, (ρ ^ n) • Q = Q ∧ Q.aux_decl_218 2 ((ρ ^ n) z - z) := by
    intro n
    induction n with
    | zero => exact ⟨one_smul _ Q, Or.inl (by simp)⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ', mul_smul, ih.1, hρ], ?_⟩
      have he : (ρ ^ (n + 1)) z - z = ρ ((ρ ^ n) z - z) + (ρ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [he]
      exact h_step_50526 k E Q 2 _ _ (of_alg_hom_lem_169 h_step_21574 Q hρ ih.2) h2
  set m := orderOf ρ with hm
  have hm0 : 0 < m := orderOf_pos ρ
  set w := ∑ n ∈ Finset.range m, (ρ ^ n) z with hw
  have h_step_779 : ρ w = w := by
    have h1 := Finset.sum_range_succ' (fun n => (ρ ^ n) z) m
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h1
    rw [hw, map_sum]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    exact (add_right_cancel h1).symm
  have hwz : w = algebraMap k E (m : k) * z + ∑ n ∈ Finset.range m, ((ρ ^ n) z - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul,
      hw]
    ring
  have aux_sym_1068 : (m : k) ≠ 0 := by
    have := (inferInstance : AuxNs699 k E).fld_2218
    exact_mod_cast hm0.ne'
  have h_step_51707 : Q.aux_sym_61 (algebraMap k E (m : k) * z) = 1 := by
    rw [h_step_9791 k E Q _ _ ((map_ne_zero _).mpr aux_sym_1068) z0, h_step_39400 k E Q _ aux_sym_1068, hz, zero_add]
  have hsum : Q.aux_decl_218 2 (∑ n ∈ Finset.range m, ((ρ ^ n) z - z)) :=
    Finset.sum_induction _ (Q.aux_decl_218 2) (fun a b ha hb => h_step_50526 k E Q 2 a b ha hb) (Or.inl rfl)
      (fun n _ => (aux_sym_5406 n).2)
  obtain ⟨aux_sym_6643, hw1⟩ := aux_ne_zero_lem_691 h_step_9791 h_step_50526 h_step_39400 Q h_step_51707
    (mul_ne_zero ((map_ne_zero _).mpr aux_sym_1068) z0) hsum
  rw [← hwz] at aux_sym_6643 hw1
  have hconst : ∀ c : k, ρ (algebraMap k E c) = algebraMap k E c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]
  have aux_sym_5024 : ∀ j : ℕ, ∀ f : E, Q.aux_decl_218 0 f → Q.aux_decl_218 j (ρ f - f) := by
    intro j
    induction j with
    | zero =>
      intro f hf
      simpa using aux_sym_3675 h_step_9791 h_step_50526 h_step_39400 Q (of_alg_hom_lem_169 h_step_21574 Q hρ hf) hf
    | succ j ih =>
      intro f hf
      have hc := h_step_20369 k E Q f hf
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (f - algebraMap k E (Q.val f)) / w := ⟨_, rfl⟩
      have hfe : f = algebraMap k E (Q.val f) + w * f1 := by
        rw [hf1, mul_div_cancel₀ _ aux_sym_6643]
        ring
      have h_step_30163 : Q.aux_decl_218 0 f1 := by
        have hwi : Q.aux_decl_218 (-1) w⁻¹ := Or.inr (by rw [aux_eq_lem_15486 h_step_9791 h_step_39400 Q aux_sym_6643, hw1])
        have := aux_sym_1014 h_step_9791 Q hc hwi
        rw [hf1, div_eq_mul_inv]
        simpa using this
      have key : ρ f - f = w * (ρ f1 - f1) := by
        rw [hfe, map_add, map_mul, h_step_779, hconst]
        ring
      rw [key]
      have := aux_sym_1014 h_step_9791 Q (Or.inr hw1.ge : Q.aux_decl_218 1 w) (ih f1 h_step_30163)
      push_cast
      rwa [add_comm]
  have hfix : ∀ f : E, Q.aux_decl_218 0 f → ρ f = f := fun f hf =>
    sub_eq_zero.mp (aux_eq_zero_lem_1509 Q fun j => aux_sym_5024 j f hf)
  ext f
  rw [AlgEquiv.one_apply]
  by_cases hf : Q.aux_decl_218 0 f
  · exact hfix f hf
  have aux_sym_1305 : f ≠ 0 := fun h => hf (Or.inl h)
  have hfi : Q.aux_decl_218 0 f⁻¹ := by
    right
    have : Q.aux_sym_61 f < 0 := by
      by_contra h
      exact hf (Or.inr (not_lt.mp h))
    rw [aux_eq_lem_15486 h_step_9791 h_step_39400 Q aux_sym_1305]
    omega
  have := hfix f⁻¹ hfi
  rwa [map_inv₀, inv_inj] at this

include h_step_21574 h_step_9791 h_step_50526 h_step_39400 h_step_20369 in
private theorem eq_of_alg_hom_lem_295 [FiniteDimensional F E] (z : E) (hz : Q.aux_sym_61 z = 1)
    (σ τ : E ≃ₐ[F] E) (hσ : σ • Q = Q) (hτ : τ • Q = Q)
    (aux_sym_6589 : Q.val (σ z / z) = Q.val (τ z / z)) : σ = τ := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [aux_sym_210] at hz
    exact zero_ne_one hz
  have hτi : τ⁻¹ • Q = Q := by rw [inv_smul_eq_iff, hτ]
  have hρ : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, hσ, hτi]
  have hunit : ∀ {φ : E ≃ₐ[F] E}, φ • Q = Q → Q.aux_decl_218 0 (φ z / z) := by
    intro φ hφ
    right
    have aux_sym_5027 : φ z ≠ 0 := (map_ne_zero φ).mpr z0
    rw [div_eq_mul_inv, h_step_9791 k E Q _ _ aux_sym_5027 (inv_ne_zero z0), aux_eq_lem_15486 h_step_9791 h_step_39400 Q z0,
      eq_of_alg_hom_lem_37 h_step_21574 Q hφ, hz]
    norm_num
  have hu := h_step_20369 k E Q _ (hunit hσ)
  have hv' := h_step_20369 k E Q _ (hunit hτ)
  rw [aux_sym_6589] at hu
  have hd : Q.aux_decl_218 1 (σ z / z - τ z / z) := by
    have := aux_sym_3675 h_step_9791 h_step_50526 h_step_39400 Q hu hv'
    simpa using this
  have h2 : Q.aux_decl_218 2 (σ z - τ z) := by
    have := aux_sym_1014 h_step_9791 Q (Or.inr hz.ge : Q.aux_decl_218 1 z) hd
    have he : z * (σ z / z - τ z / z) = σ z - τ z := by
      field_simp
    rw [he] at this
    simpa using this
  have h2' : Q.aux_decl_218 2 ((τ⁻¹ * σ) z - z) := by
    have := of_alg_hom_lem_169 h_step_21574 Q hτi h2
    rwa [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at this
  have := eq_of_alg_hom_lem_283 h_step_21574 h_step_9791 h_step_50526 h_step_39400 h_step_20369 Q z hz (τ⁻¹ * σ) hρ h2'
  exact (inv_mul_eq_one.mp this).symm

end Fix

end GaloisSubmoduleNs

theorem aux_lem_4146 : auxDef_12004 := by
  intro h_step_13020 hSR _ h_step_21574 _ _ _ h_step_9791 h_step_50526 h_step_39400 _ h_step_20369 k F E _ _ _ _ _ _ _ _ _ _ _ Q z hz
  exact ⟨GaloisSubmoduleNs.alg_hom_card_eq_of_galois_lem_4 h_step_13020 hSR h_step_21574 Q, fun σ τ hσ hτ aux_sym_6589 =>
    GaloisSubmoduleNs.eq_of_alg_hom_lem_295 h_step_21574 h_step_9791 h_step_50526 h_step_39400 h_step_20369 Q z hz σ τ hσ hτ aux_sym_6589⟩

end aux_sym_5167.AuxNs6291
