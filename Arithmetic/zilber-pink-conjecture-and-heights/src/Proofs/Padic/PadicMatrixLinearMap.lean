import Proofs.Padic.PadicMatrixDetNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)
section h_step_31076
variable {Γ : Type} [Group Γ]
end h_step_31076
section h_step_34341
open Matrix
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
end h_step_34341
section h_step_54450
open Matrix
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
end h_step_54450
section h_step_8493
open Matrix
theorem prime_lem_23 [aux_sym_4729.T.Sc] (h_step_25191 : aux_sym_6671.aux_sym_6929.T.auxDef_9884) (c : ℕ) : aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 c) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun aux_sym_7491 : ℕ => ∀ (n : ℕ) (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : aux_sym_9710 n l) (d : aux_sym_5268 L l c a β B δ w t), B → aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ (2 * a + aux_sym_7491 * β)) t := by
  obtain ⟨aux_sym_7491, hG⟩ := h_step_25191 c
  refine ⟨aux_sym_7491, fun n L l _ a β B δ w t d hB => ?_⟩
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have aux_sym_514 : 2 ≤ c := by have := d.ok.1.1; omega
  have h_step_26577 := hG n L ℚ_[l] (aux_sym_10744 l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : aux_sym_9732 L 2 d.x := d.ty.1.aux_sym_1289.2.1
  have hxc : aux_sym_9732 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) d.x := d.aux_sym_2926.1 d.x (by simp)
  choose π _ h_step_24217 hπ using fun i : ℤ => h_step_26577 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ aux_sym_7491 := by positivity
  have h_step_12408 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + aux_sym_7491 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ aux_sym_7491 := by
    rw [← pow_mul, ← pow_add, mul_comm β aux_sym_7491]
  rw [d.tt.2.1 hB, e2]
  refine ⟨of_prime_norm_lem_2 L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_step_24217 h_step_12408 hB0,
    of_prime_norm_lem_2 L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_step_24217 h_step_12408 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ aux_sym_2961 (by push_cast; nlinarith)
  · intro i y hy
    exact aux_eq_lem_5600 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ aux_sym_2961 (by push_cast; nlinarith)
end h_step_8493
section h_step_8260
open Matrix
end h_step_8260
section h_step_17698
variable {Γ : Type} [Group Γ]
end h_step_17698
section h_step_5856
variable {Γ : Type} [Group Γ]
end h_step_5856
section h_step_48087
open Matrix
variable {n : ℕ} {l : ℕ} [Fact l.Prime]
end h_step_48087
section h_step_52759
open Matrix
theorem aux_lem_32977 [aux_sym_4729.T.Sc] (h_step_51559 : aux_sym_6671.aux_sym_6929.T.auxDef_650) (h_step_28437 : aux_sym_6671.aux_sym_6929.T.auxDef_10127) (h_step_34507 : aux_sym_6671.aux_sym_6929.T.auxDef_12242) (aux_sym_6489 : aux_sym_6671.aux_sym_6929.T.auxDef_4493) (h_step_2689 : subgroupDef_28) (h_step_44900 : auxDef_8984)
    (h_step_15576 : aux_sym_6671.aux_sym_6929.T.auxDef_9297) (h_step_25191 : aux_sym_6671.aux_sym_6929.T.auxDef_9884) : aux_sym_6671.aux_sym_6929.T.auxDef_9279 := by
  intro c
  obtain ⟨aux_sym_4261, hD⟩ := h_step_51559 c
  obtain ⟨aux_sym_9258, hT⟩ := h_step_28437 c
  obtain ⟨aux_sym_3590, hM⟩ := h_step_34507 c
  obtain ⟨aux_sym_2308, hS⟩ := aux_sym_6489 c
  obtain ⟨aux_sym_1549, hE⟩ := h_step_15576 c
  obtain ⟨aux_sym_7491, hG⟩ := prime_lem_23 h_step_25191 c
  refine ⟨max (max aux_sym_4261 aux_sym_9258) (max (max aux_sym_3590 aux_sym_2308) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, h_step_20556⟩, ⟨h_step_35176, hCS⟩, aux_sym_9197⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨h_step_37903, hT'⟩ := hT C h_step_20556
  obtain ⟨h_step_53009, hM'⟩ := hM C h_step_35176
  obtain ⟨h_step_56077, hS'⟩ := hS C hCS
  refine ⟨aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have aux_sym_2101 : l.Prime := Fact.out
  have h_step_21294 : 0 < l := aux_sym_2101.pos
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast aux_sym_2101.one_lt.le
  have hβ := lt_of_prime_lem_2 L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_step_38464 := aux_sym_5953 L l ⊓ aux_decl_411 {δ.1, w.1} with h_step_47115
  set aux_sym_4529 := G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1} with h_step_27944
  have h_step_22590 : t ∈ aux_sym_4529 := d.tt.1
  have h_step_25335 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_step_22590).1
  obtain ⟨h_step_43441, s, h_step_48637, hst⟩ := hT' n L l a β B δ w t d hB
  have aux_sym_2947 := (hE n L ℚ_[l] (aux_sym_10744 l) ((l : ℝ) ^ β) d.ok.1).2.1
  have aux_sym_8993 := hG n L l a β B δ w t d hB
  have h_step_22306 : h_step_38464 ≤ aux_sym_4529 := fun g hg =>
    Subgroup.mem_inf.2 ⟨(mem_of_prime_lem_21 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_step_48769 : h_step_38464 ≤ aux_sym_5953 L l := inf_le_left
  have h_step_4572 : ∀ g ∈ aux_sym_5953 L l, g ∈ aux_sym_4529 → g ∈ h_step_38464 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have h_step_13774 := aux_le_lem_6159 d C aux_sym_9197
  have h_step_16982 : d.P C ≤ aux_sym_5953 L l := h_step_13774.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (mem_of_prime_lem_21 L (h_step_16982 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ aux_decl_411 {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact aux_mem_lem_1233 (by simp) h5
  have h_step_51835 : ∀ x y z : aux_sym_9710 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ aux_sym_4529, h_step_38464.relIndex (h_step_38464.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := aux_exists_lem_166 z
    obtain ⟨s', _, hs'⟩ := finset_card_le_lem_88 h_step_44900 L (2 * N) β hβ
    refine (card_ne_zero_of_subgroup_finset_lem h_step_38464 (aux_sym_5953 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_step_515, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L (h_step_48769 hk)
      have h_step_21571 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_step_51835 _ _ _ h_step_21571 h_step_515 ((G L ℚ_[l]).inv_mem h_step_21571)) (aux_lem_30471 hN aux_sym_7635 aux_sym_4725)
    · intro g hg g' hg' h3
      have hle := le_of_subgroup_lem_5 aux_sym_4529 h_step_38464 h_step_22306 hz
      exact h_step_4572 _ h3 (aux_sym_4529.mul_mem (aux_sym_4529.inv_mem (hle hg)) (hle hg'))
  have h_step_2030 := aux_mem_lem_269 d hB C aux_sym_9197
  obtain ⟨sY, _, hsY⟩ := finset_card_le_lem_88 h_step_44900 L (2 * (2 * a + aux_sym_7491 * β)) β hβ
  have h_step_19621 : {y : aux_sym_9710 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') = y}.Finite := by
    refine (card_le_of_finset_lem_25 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ aux_sym_5953 L l then
      ((h.choose * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') else ((1 : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_step_515, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L (h_step_16982 hk)
    have hb : aux_sym_5701 (aux_sym_10744 l) ((l : ℝ) ^ (2 * (2 * a + aux_sym_7491 * β))) (t⁻¹ * k * t) := by
      have := aux_lem_30471 (aux_lem_10321 aux_sym_8993) aux_sym_7635 aux_sym_4725
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_25335) h_step_515 h_step_25335) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ aux_sym_5953 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨aux_sym_6142, h_step_38790⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_step_2030 _ ((d.P C).mul_mem ((d.P C).inv_mem aux_sym_6142) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (aux_sym_5953 L l).mul_mem ((aux_sym_5953 L l).inv_mem h_step_38790) h3
  obtain ⟨s0, h_step_9359, hs0⟩ := h_step_44900 n L l 0 (C * β)
  let aux_sym_9157 : aux_sym_9710 n l → aux_sym_9710 n l := fun a' =>
    if h : ∃ m ∈ h_step_38464, a'⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let aux_sym_9858 := (s0.filter (fun a' => ∃ m ∈ h_step_38464, a'⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹)).image aux_sym_9157
  have h_step_16827 : aux_sym_9858.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans h_step_9359
  have h_step_6837 : ∀ a' ∈ aux_sym_9858, a' ∈ h_step_38464 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [aux_sym_9157, dif_pos hb']
    exact hb'.choose_spec.1
  have h_step_12716 : ∀ m ∈ h_step_38464, ∃ a' ∈ aux_sym_9858, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨h_step_43070, aux_sym_7635, aux_sym_4725⟩ := mem_of_prime_lem_21 L (h_step_48769 hm)
    obtain ⟨b, hb, aux_sym_4348⟩ := hs0 m h_step_43070 ⟨by simpa using aux_sym_7635, by simpa using aux_sym_4725⟩
    have hex : ∃ m ∈ h_step_38464, b⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, aux_sym_4348⟩
    refine ⟨aux_sym_9157 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [aux_sym_9157, dif_pos hex]
    obtain ⟨hm0, h_step_14529⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_step_38464 := h_step_38464.mul_mem (h_step_38464.inv_mem hm0) hm
    have h_step_20869 : hex.choose⁻¹ * m ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (aux_sym_10459 L (aux_sym_10744 l) _).mul_mem ((aux_sym_10459 L (aux_sym_10744 l) _).inv_mem h_step_14529) aux_sym_4348
    exact aux_mem_lem_2078 d hB C _ (h_step_48769 hmem) (Subgroup.mem_inf.1 hmem).2 h_step_20869
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (aux_sym_9710 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l) →
        ((k * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, h_step_44845, hs1⟩ := finset_card_le_lem_88 h_step_44900 L (h_step_53009 * β) β hβ
    let F : aux_sym_9710 n l → aux_sym_9710 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ aux_sym_5953 L l then
        ((h.choose * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') else ((1 : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans h_step_44845, ?_⟩
    rintro k hk ⟨g, hg, aux_sym_1561, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have h_step_30239 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_30239) hg h_step_30239
    have h_step_40500 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : aux_sym_9710 n l) : aux_sym_5046 n ℚ_[l]), aux_sym_1561,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_step_54981 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ aux_sym_5953 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have aux_sym_7917 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' h_step_40500 h_step_54981
    have h_step_7780 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_25335) (hPG _ hq) h_step_25335
    obtain ⟨a', ha', h4⟩ := hs1 _ h_step_7780 aux_sym_7917
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ aux_sym_5953 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨aux_sym_6142, h_step_31637⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_step_2030 _ ((d.P C).mul_mem ((d.P C).inv_mem aux_sym_6142) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (aux_sym_5953 L l).mul_mem ((aux_sym_5953 L l).inv_mem h_step_31637) h4
  have h_step_35695 : ∀ u, aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (h_step_56077 * β) * (aux_sym_5953 L l).relIndex (aux_sym_4529 ⊓ MulAction.stabilizer (aux_sym_9710 n l) ((u * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) ∧
      (h_step_38464.map (MulAut.conj t).toMonoidHom).relIndex
        (aux_sym_4529 ⊓ MulAction.stabilizer (aux_sym_9710 n l) ((u * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) ≤ l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨aux_sym_1292, aux_sym_8772⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨aux_sym_1292, ?_⟩
    obtain ⟨s2, h_step_42824, aux_sym_4074⟩ := finset_card_le_lem_88 h_step_44900 L (h_step_56077 * β) β hβ
    refine ((card_ne_zero_of_subgroup_finset_lem (h_step_38464.map (MulAut.conj t).toMonoidHom) ((aux_sym_5953 L l).map (MulAut.conj t).toMonoidHom)
      (aux_sym_4529 ⊓ MulAction.stabilizer (aux_sym_9710 n l) ((u * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans h_step_42824)
    · intro g hg
      have h_step_25692 : g ∈ aux_sym_4529 := (Subgroup.mem_inf.1 hg).1
      have h_step_47354 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_step_25692).1
      obtain ⟨a', ha', h4⟩ := aux_sym_4074 _ (h_step_51835 _ _ _ ((G L ℚ_[l]).inv_mem h_step_25335) h_step_47354 h_step_25335) (aux_sym_8772 g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_step_5822⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_step_5822
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_step_5822]; group
      have h_step_42868 : k ∈ aux_sym_4529 := by
        rw [hk']
        exact aux_sym_4529.mul_mem (aux_sym_4529.mul_mem (aux_sym_4529.inv_mem h_step_22590)
          (aux_sym_4529.mul_mem (aux_sym_4529.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) h_step_22590
      refine Subgroup.mem_map.2 ⟨k, h_step_4572 k hk h_step_42868, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_step_5822
  have aux_sym_2720 : ∀ k ∈ d.P C, ∃ g ∈ aux_sym_9965 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (aux_sym_9965 L ℚ_[l]).mul_mem h_step_43441
      (aux_mem_lem_1170 L aux_sym_2947 k (aux_lem_15267 L (hPG k hk)) _ ((aux_sym_9965 L ℚ_[l]).inv_mem h_step_43441)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact h_step_13774 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ aux_sym_5953 L l := by
    rintro k _ k' _ ⟨g, hg, aux_sym_1561, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [aux_sym_1561]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (aux_sym_5953 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') = ((k' * t : aux_sym_9710 n l) : aux_sym_9710 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, aux_sym_10652, h_step_45713⟩ := finset_card_le_of_subgroup_lem_2 d.K' (aux_sym_5953 L l) aux_sym_4529 h_step_38464 (d.P C) (aux_sym_9965 L ℚ_[l]) t
    (fun u => aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l)
    (l ^ a) (l ^ (h_step_56077 * β)) (l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2))
    (pow_pos h_step_21294 a) inf_le_left h_step_13774 h_step_22590 h_step_48769 h_step_22306 h_step_4572
    (hD' n L l a β B δ w t d)
    (fun u hu => mem_of_submodule_lem_38 L (aux_sym_10744 l) hu)
    (fun m hm g hg => aux_mem_lem_1170 L aux_sym_2947 m (aux_lem_15267 L (mem_of_prime_lem_21 L (h_step_48769 hm)).1) g hg)
    h_step_35695
    (fun S' h_step_20248 h1 h2 => ne_zero_of_subgroup_lem_4 h_step_2689 aux_sym_4529 h_step_38464 S' t s h_step_22590 h_step_48637 hst h_step_22306 h_step_20248 hcomm h1 h2)
    h_step_19621.toFinset (fun y => h_step_19621.mem_toFinset)
    aux_sym_9858 h_step_16827 h_step_6837 h_step_12716
    hrefl hsymm hsep hN1 aux_sym_2720
  have h_step_48981 : aux_sym_7491 ≤ aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, h_step_16982, aux_le_lem_4365 d _ (by omega), h_step_25335,
    aux_lem_16160 aux_sym_8993 (pow_le_pow_right₀ aux_sym_2961 (Nat.add_le_add_left (Nat.mul_le_mul h_step_48981 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(aux_sym_10652 k hk).1, (aux_sym_10652 k hk).2.1,
      fun k' hk' g hg aux_sym_1561 h3 => (aux_sym_10652 k hk).2.2 k' hk' ⟨g, hg, aux_sym_1561, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (h_step_56077 * β) + β) * n ^ 2 ≤ (2 * h_step_56077 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_56077 * β) + β) * n ^ 2 = ((2 * h_step_56077 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_56077 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_56077 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_step_53009 * β) + β) * n ^ 2 ≤ (2 * h_step_53009 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_53009 * β) + β) * n ^ 2 = ((2 * h_step_53009 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_53009 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_53009 + 1) * c ^ 2 * β := by ring
  have aux_sym_4200 : h_step_56077 * β + (2 * (h_step_56077 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_step_53009 * β) + β) * n ^ 2 ≤
      (aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2) * β := by
    have e : (aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2) * β =
        aux_sym_7491 * β + (h_step_56077 * β + (2 * h_step_56077 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_step_53009 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have aux_sym_5406 : l ^ (h_step_56077 * β) * l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2) ≤
      l ^ ((aux_sym_7491 + h_step_56077 + (2 * h_step_56077 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_53009 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_step_21294 aux_sym_4200
  calc V.card * l ^ a ≤ l ^ (h_step_56077 * β) * l ^ ((2 * (h_step_56077 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_step_53009 * β) + β) * n ^ 2) * S.card := h_step_45713
    _ ≤ _ := Nat.mul_le_mul_right _ aux_sym_5406
end h_step_52759
end aux_sym_6671.aux_sym_6929
