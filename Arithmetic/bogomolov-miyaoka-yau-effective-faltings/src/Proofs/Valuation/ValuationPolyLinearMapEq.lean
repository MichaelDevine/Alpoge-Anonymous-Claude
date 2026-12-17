module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.Galois.GaloisIntermediateFieldNumberField29
public import Proofs.Polynomial.PolyLocalRingAlgHom3
public import Proofs.MvPolynomial.MvpolyLocalRingRingHom3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs4270
open Polynomial

theorem aeval_lem {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have aux_sym_5406 : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, aux_sym_5406]

theorem aux_lem_12069 : AuxNs4270 := by
  intro h_step_41530 hCE h_step_50127 h_step_13420 S O hO h_step_30331 q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, h_step_45267⟩ := h_step_50127 S O hO
  obtain ⟨law, c, hc⟩ := mvpoly_local_ring_iff_lem S O hO H H₁ hH h_step_45267
  haveI := local_ring_lem_5 O
  have h_step_11270 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have h_step_45 : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have h_step_15612 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_step_11270 a h_step_15612)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a h_step_15612
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have h_step_41736 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have h_step_52063 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d h_step_52063) h2
    rwa [sub_add_cancel] at this
  have h_step_23599 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← aux_lem_18831 O ha, aux_iff_lem_982 O (h_step_11270 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have h_step_46825 : ∀ y, S.AuxNs294 O y → S.AuxNs294 O fun l => σ (y l) := fun y hy =>
    ⟨fun l => h_step_11270 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, h_step_45 _ hy.2.choose_spec.2⟩
  have h_step_13608 : ∀ p ∈ H, S.aux_sym_47 σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, h_step_46825 y hyp⟩
  have h_step_26845 : ∀ p ∈ H₁, S.aux_sym_47 σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, h_step_46825 x hxp,
      fun l => ?_⟩
    · have := S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_step_41736 _ (hxy l)
  let h_step_23502 : H →+ H := ((S.aux_sym_47 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_step_13608 p p.2
  let Hσ : Module.End ℤ H := h_step_23502.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap h_step_23502 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_step_26845 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ h_step_23502 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x aux_sym_6589
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 aux_sym_6589
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.aux_lem_17408 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_step_46825 y hyp, ?_⟩
    funext l
    exact (h_step_23599 (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, aux_sym_1930, hn⟩ := AuxNs1802.AuxNs3413.aux_ne_zero_lem_470 S hcomp
  have aux_sym_2075 : AuxNs53 H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.AuxStruct13 S.E) := (AddCommGroup.torsion (S.G.AuxStruct13 S.E)).map (nsmulAddMonoidHom n)
  have h_step_676 : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_step_2407 : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_step_676 w).1 hw
    exact hu.nsmul
  have h_step_38099 : W ≤ H := fun w hw => (hH w).2 (h_step_30331 w (h_step_2407 w hw))
  have h_step_27321 : ∀ w ∈ W, S.aux_sym_47 σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_step_676 w).1 hw
    obtain ⟨N, hN, h_step_3933⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (h_step_676 _).2 ⟨S.aux_sym_47 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, h_step_3933, map_zero]
  let s : Module.End ℤ W :=
    (((S.aux_sym_47 σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => h_step_27321 w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion h_step_38099)
  have aux_sym_6822 : ∀ w, f (s w) = π (f w) := fun w => rfl
  have h_step_41519 : AuxNs53 (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (h_step_676 w).1 w.2
    obtain ⟨t, -, hmt⟩ := aux_sym_2075 (m * n) (mul_ne_zero hm aux_sym_1930) (n • u) (hn u (AddSubgroup.mem_top u))
    have h_step_36891 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_step_3933⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero aux_sym_1930)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [h_step_3933, smul_zero]
    refine ⟨⟨n • t, (h_step_676 _).2 ⟨t, h_step_36891, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.AuxStruct13 S.E)
    rw [smul_smul, hmt, hw]
  have h_step_44106 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, h_step_12667⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (h_step_2407 w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext h_step_12667⟩
  have h_step_42508 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((h_step_41530 S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, h_step_40030⟩ := h_step_13420 (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f aux_sym_6822 h_step_41519 h_step_44106 h_step_42508
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast aux_sym_1930) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (h_step_676 _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, h_step_38099 hw⟩
    have hsub := aeval_lem H.subtype Hσ (S.aux_sym_47 σ) (fun _ => rfl) F₀ P
    have aux_sym_1068 := aeval_lem (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [aux_sym_1068]
      exact h_step_40030 ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.aux_sym_47 σ) (C (n : ℤ) * F₀) u = aeval (S.aux_sym_47 σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end AuxNs4270
end AuxNs3019.AuxNs3294
