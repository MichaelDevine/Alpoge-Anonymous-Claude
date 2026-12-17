import Proofs.Matrix.MatrixLinearMapLocalRingEq2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10 IsLocalRing
open aux_sym_7836 (AuxNs4060)
open aux_sym_4504 (aux_sym_2464)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ Λ' : AuxStruct24 l} {ν μ : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : aux_sym_2464 p ε K F)
  {g b : aux_sym_5046 n K} {ϱ h_step_25787 : aux_sym_5046 n F}
variable (H) in
def AuxNs3045 : Prop := ∀ Λ, ∀ g ∈ G H Λ E.O.toSubring, ((List.range ε).map fun j => g.map (E.τ ^ j : F ≃+* F)).prod = 1 →
  ∃ k ∈ G H Λ E.O.toSubring, ∃ ν, k * g = H.aux_sym_9569 ν E.ζ * k.map E.τ
variable (H) in
def auxDef_2425 : Prop := ∀ Λ, ∀ g ∈ G H Λ E.W.toSubring, ∃ h ∈ G H Λ E.W.toSubring, h * g = h.map E.σ
theorem aux_sym_8799 (a) (h : a ∈ E.W.toSubring) : E.σ a ∈ E.W.toSubring := (E.int _).1 (E.aux_sym_7594.1 a ▸ (E.iso _).1.2 ((E.int a).2 h))
theorem aux_sym_8737 (g : aux_sym_5046 n K) : (g.map E.σ).map E.ι = (g.map E.ι).map E.s := Matrix.ext fun _ _ => (E.aux_sym_7594.1 _).symm
theorem aux_sym_9729 (g : aux_sym_5046 n K) : (g.map E.ι).map E.τ = g.map E.ι := Matrix.ext fun _ _ => (E.aux_sym_7594.2.2.2.2.2.2.1 _).2 ⟨_, rfl⟩
theorem aux_decl_79 : Units.map (E.s : F →+* F) E.v = 1 * E.v := Units.ext (E.aux_sym_7594.2.1.trans (one_mul _).symm)
theorem aux_sym_10534 : Units.map (E.τ : F →+* F) E.v = E.ζ * E.v := Units.ext E.aux_sym_7594.2.2.1
theorem ring_hom_eq_lem_60 : Units.map (E.σ : K →+* K) E.ϖ = E.ϖ := Units.ext (show E.σ E.ϖ.1 = _ by rw [E.aux_sym_7164.2.2.1, map_natCast])
theorem aux_eq_lem_5832 (ν) : (H.aux_sym_9569 ν E.v).map E.s = H.aux_sym_9569 ν E.v := (aux_sym_10593 (E.s : F →+* F) ν _).trans (by rw [aux_decl_79, one_mul])
theorem aux_eq_lem_9658 (ν) : (H.aux_sym_9569 ν E.v).map E.τ = H.aux_sym_9569 ν E.ζ * H.aux_sym_9569 ν E.v := (aux_sym_10593 (E.τ : F →+* F) ν _).trans (by rw [aux_sym_10534, aux_sym_611])
theorem aux_eq_lem_16576 (ν) : (H.aux_sym_9569 ν E.ϖ).map E.σ = H.aux_sym_9569 ν E.ϖ := (aux_sym_10593 (E.σ : K →+* K) ν _).trans (by rw [ring_hom_eq_lem_60])
theorem aux_eq_lem_880 : aux_sym_8248 H ν E (g.map E.σ) = (aux_sym_8248 H ν E g).map E.s := by simp only [aux_eq_lem_5002, Matrix.map_mul, aux_eq_lem_5832, aux_sym_8737]
variable (γ : aux_sym_2617 H E.W.toSubring)
include γ
theorem of_local_ring_ring_hom_lem {c} (u : IsUnit (c.factorial : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : aux_sym_5046 _ O), 2 ≤ q →
    AuxNs149 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → Lie.AuxNs120 H.L θ → (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ) : auxDef_2425 H E := fun Λ g a => by
  obtain ⟨M, m, rfl⟩ := aux_sym_10.aux_lem_1765 γ.d.two a
  have := E.aux_sym_7164.1.1
  have := E.aux_sym_7045.1
  have := E.aux_sym_7045.2.2.1
  obtain ⟨y, aux_sym_2778, y2⟩ := h Λ E.W (((E.σ : K →+* K).comp E.W.subtype).codRestrict E.W fun a => aux_sym_8799 E _ a.2) p 1
    E.aux_sym_7164.2.2.2.2.1.two_le (subring_lem u) (fun a => (aux_lem_21176 E.aux_sym_7164.1 _).2 (aux_sym_5155 E (r := ε - 1) (by
      have := ((E.iso _).2.2 ((E.int _).2 a.2)).1
      rw [E.aux_sym_7594.1, ← map_pow, ← map_sub, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← _root_.zpow_neg_one] at this
      rwa [map_mul, ← _root_.zpow_neg_one, aux_eq_lem_502, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, mul_comm,
        show (ε : ℤ) * -1 + (ε - 1) = -1 by ring]) (by omega))) ⟨isUnit_one, aux_lem_25729⟩
    (fun i j f => by rw [show i = j from by_contra fun z => f (one_apply_ne z)]) M m
  rw [mul_one, one_mul] at y2
  exact ⟨_, aux_sym_5801 γ.d.two aux_sym_2778, (map_mul _ _ _).symm.trans (congrArg E.W.toSubring.subtype.mapMatrix y2)⟩
theorem aux_sym_9921 {c} (u : IsUnit (c.factorial : E.W.toSubring)) (u' : IsUnit (ε : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ),
    AuxNs149 c (⊤ : Subring O) → IsUnit (e : O) → IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 →
    (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O), ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 →
    ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.aux_sym_9569 ν ζ * k.map τ) : AuxNs3045 H E := fun Λ g a b => by
  obtain ⟨M, m, rfl⟩ := aux_sym_10.aux_lem_1765 (aux_sym_5207 E γ).d.two a
  have := E.aux_sym_7045.2.1
  have := E.aux_sym_7045.2.2.2
  obtain ⟨τ, t1⟩ : ∃ τ : E.O →+* E.O, ∀ a, (τ a).1 = E.τ a :=
    ⟨((E.τ : F →+* F).comp E.O.subtype).codRestrict E.O fun a => (E.iso _).2.1.2 a.2, fun _ => rfl⟩
  have t2 : ∀ (j : ℕ) a, ((τ ^ j) a).1 = (E.τ ^ j : F ≃+* F) a := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ']; exact (t1 _).trans (congrArg _ ih)
  obtain ⟨ζ, aux_sym_7014⟩ : ∃ ζ : E.Oˣ, Units.map (E.O.subtype : E.O →* F) ζ = E.ζ := ⟨⟨⟨_, (aux_mem_lem_612 E).1⟩, ⟨_, (aux_mem_lem_612 E).2⟩,
    Subtype.ext E.ζ.mul_inv, Subtype.ext E.ζ.inv_mul⟩, rfl⟩
  have aux_sym_619 : ζ ^ ε = 1 := Units.map_injective (f := (E.O.subtype : E.O →* F)) Subtype.val_injective (by
    rw [map_pow, aux_sym_7014, map_one, E.aux_sym_7594.2.2.2.2.2.1])
  obtain ⟨k, aux_sym_5336, ν, aux_sym_5555⟩ := h Λ E.O τ ε ζ (subring_lem (map_natCast (aux_sym_2693 E) _ ▸ u.map (aux_sym_2693 E) :)) (map_natCast (aux_sym_2693 E) _ ▸ u'.map (aux_sym_2693 E) :)
    ⟨by rw [← map_pow, ← Units.val_pow_eq_pow_val, aux_sym_619, Units.val_one, map_one], fun i f => E.aux_sym_7594.2.2.2.2.2.2.2 i (by
      rw [← map_pow, ← sub_eq_zero, ← map_one (residue E.O), ← map_sub, residue_eq_zero_iff, aux_lem_21176 E.aux_sym_7164.2.1] at f
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← aux_sym_7014])⟩ aux_sym_619
    (RingHom.ext fun a => Subtype.ext ((t2 ε a).trans (by rw [E.aux_sym_7594.2.2.2.2.1]; rfl))) (fun a => (aux_lem_21176 E.aux_sym_7164.2.1 _).2 (by
      have := ((E.iso _).2.2 a.2).2.1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← t1] at this)) M m
    (map_injective Subtype.val_injective (show E.O.subtype.mapMatrix _ = E.O.subtype.mapMatrix _ by
      rw [map_list_prod, List.map_map, map_one, ← b]
      exact congrArg _ (List.map_congr_left fun j _ => Matrix.ext fun _ _ => t2 j _)))
  refine ⟨_, aux_sym_5801 (aux_sym_5207 E γ).d.two aux_sym_5336, ν, (map_mul _ _ _).symm.trans ((congrArg E.O.subtype.mapMatrix aux_sym_5555).trans ?_)⟩
  rw [map_mul, aux_sym_10593, aux_sym_7014]
  exact congrArg _ (Matrix.ext fun _ _ => t1 _)
theorem aux_sym_288 (ta : AuxNs3045 H E) (le : Λ' ≤ Λ) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * h_step_25787 = 1) (a : h_step_25787 * ϱ.map E.τ ∈ G H Λ' E.O.toSubring) :
    ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ ∃ k ∈ G H Λ' E.O.toSubring, ϱ = g.map E.ι * (H.aux_sym_9569 ν E.v * k) := by
  have c : ∀ N, ((List.range N).map fun j => (h_step_25787 * ϱ.map E.τ).map (E.τ ^ j : F ≃+* F)).prod = h_step_25787 * ϱ.map (E.τ ^ N : F ≃+* F) :=
    fun N => by
      induction N with
      | zero => exact (mul_eq_one_comm.1 e).symm
      | succ N ih => rw [List.prod_range_succ, ih, Matrix.map_mul, mul_assoc, aux_decl_336 (aux_eq_lem_13814 _ e), pow_succ]; rfl
  obtain ⟨k, aux_sym_5336, ν, aux_sym_5555⟩ := ta _ _ a (by rw [c, E.aux_sym_7594.2.2.2.2.1]; exact mul_eq_one_comm.1 e)
  obtain ⟨η, b⟩ := aux_lem_9534 γ.d.aux_sym_8325 (aux_sym_390 E) ν
  rw [← sub_add_cancel ν ((ε : ℤ) • η), ← aux_lem_19528, aux_eq_lem_11501, zpow_natCast, E.aux_sym_7594.2.2.2.2.2.1, aux_lem_29525, mul_one] at aux_sym_5555
  generalize ν - (ε : ℤ) • η = ν at b aux_sym_5555
  obtain ⟨aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := aux_eq_lem_10691 (aux_sym_10862 E γ).d.toAuxStruct77 aux_sym_5336
  obtain ⟨g, hg⟩ := aux_sym_9054 E (M := ϱ * (k⁻¹ * H.aux_sym_9569 (-ν) E.v)) (by
    rw [Matrix.map_mul, Matrix.map_mul, aux_eq_lem_9658, ← aux_decl_336 e (ϱ.map _), ← aux_decl_336 aux_sym_4183 (h_step_25787 * _), aux_sym_5555]
    simp only [mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.τ aux_sym_9236), aux_decl_336 (aux_eq_lem_1721 ν E.ζ)])
  exact ⟨g, aux_lem_18527 (aux_sym_8570 E γ) E.ι (hg ▸ mul_mem h (mul_mem (aux_lem_12449 le (aux_sym_5971 le_top aux_sym_3657)) (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _)))), ν, b, k, aux_sym_5336, by
    simp only [hg, mul_assoc, aux_decl_336 (aux_eq_lem_9752 ν E.v), aux_sym_4183, mul_one]⟩
theorem subring_eq_lem_4 (L : ∀ v ∈ Λ', (ε : ℤ) ∣ v ⬝ᵥ ν) (h : g ∈ G H Λ' ⊤) : ∃ j ∈ G H Λ' (⊤ : Subring K), aux_sym_8248 H ν E j = g.map E.ι := by
  obtain ⟨j, hj⟩ := aux_sym_9054 E (M := H.aux_sym_9569 ν E.v * g.map E.ι * H.aux_sym_9569 (-ν) E.v) (Matrix.ext fun a b => by
    rw [map_apply, aux_eq_lem_735, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, map_apply]
    refine (E.aux_sym_7594.2.2.2.2.2.2.1 _).2 ((eq_or_ne (g a b) 0).elim (fun z => ⟨0, by simp [z]⟩) fun z => ?_)
    obtain ⟨r, e⟩ := L _ (by_contra fun f => z (aux_mem_lem_1235 h a b f))
    exact ⟨_, by rw [e, ← aux_eq_lem_502, ← map_mul]⟩)
  exact ⟨j, aux_lem_18527 (aux_sym_8570 E γ) E.ι (hj ▸ mul_mem (mul_mem (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _)) (aux_mem_lem_2001 E γ h)) (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _))), by
    simp only [aux_eq_lem_5002, hj, mul_assoc, aux_decl_336 (aux_eq_lem_9752 ν E.v), aux_eq_lem_9752, mul_one]⟩
theorem aux_sym_9121 (la : auxDef_2425 H E) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (h : AuxStruct224 H Λ E.W.toSubring E.ϖ g 0) (c : aux_sym_8248 H ν E g ∈ aux_sym_8909 E.O.toSubring) :
    ∃ j ∈ G H Λ (⊤ : Subring K), aux_sym_8248 H ν E j ∈ G H Λ E.O.toSubring ∧ j⁻¹ * g * j.map E.σ ∈ G H Λ E.W.toSubring := by
  have h_step_28931 := (aux_sym_8570 E γ).d.toAuxStruct77
  obtain ⟨Λ', L⟩ : ∃ Λ' : AuxStruct24 l, ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν := ⟨Λ ⊓ (AddSubgroup.zmultiples (ε : ℤ)).comap
    (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν), fun v => and_congr_right' Int.mem_zmultiples_iff⟩
  have le : Λ' ≤ Λ := fun v a => ((L v).1 a).1
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_187 E γ hν L h c
  obtain ⟨y, aux_sym_2778, y2⟩ := la _ k aux_sym_5336
  obtain ⟨h_step_28263, aux_sym_9215, h_step_20990⟩ := aux_eq_lem_10691 h_step_28931 aux_sym_2778
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := subring_eq_lem_4 E γ (ν := ν) (fun v a => ((L v).1 a).2) (aux_sym_5971 le_top h_step_28263)
  replace aux_sym_7167 := aux_lem_12449 le aux_sym_7167
  obtain ⟨aux_sym_725, aux_sym_5151, h_step_51152⟩ := aux_eq_lem_10691 h_step_28931 aux_sym_7167
  refine ⟨j, aux_sym_7167, aux_sym_4350 ▸ aux_mem_lem_2546 E γ (aux_lem_12449 le h_step_28263), aux_decl_306 E γ hν (mul_mem (mul_mem aux_sym_725 h.aux_sym_208)
    (mem_of_ring_hom_subring_lem (E.σ : K →+* K) h_step_28931.two (fun _ _ => trivial) aux_sym_7167)) ?_⟩
  have := aux_sym_5555.aux_sym_4629 ((aux_iff_lem_811 E).2 (aux_mem_lem_800 γ aux_sym_2778)) ((aux_iff_lem_811 E).2 (aux_mem_lem_800 γ (mem_of_ring_hom_subring_lem (E.σ : K →+* K) h_step_28931.two (aux_sym_8799 E) h_step_28263)))
  rw [← Matrix.map_mul, ← Matrix.map_mul, y2, RingHom.coe_coe, aux_eq_lem_13814 E.σ aux_sym_9215, Matrix.map_one _ E.ι.map_zero E.ι.map_one] at this
  rwa [map_mul, map_mul, aux_eq_lem_880, aux_sym_4350, ← aux_sym_8737, left_inv_eq_right_inv (show aux_sym_8248 H ν E j⁻¹ * y⁻¹.map E.ι = 1 by
    rw [← aux_sym_4350, ← map_mul, h_step_51152, map_one]) (aux_eq_lem_13814 E.ι h_step_20990)]
theorem aux_lem_22678 (ta : AuxNs3045 H E) (la : auxDef_2425 H E) (hp : 2 * ε < p) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hb : AuxNs2424.AuxNs6111 H Λ E.W.toSubring E.ϖ μ b) (bs : b.map E.σ = b) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * h_step_25787 = 1)
    (d : h_step_25787 * b.map E.ι * ϱ ∈ T H ⊤) (a : h_step_25787 * ϱ.map E.s ∈ N H Λ E.O.toSubring) (a' : h_step_25787 * ϱ.map E.τ ∈ N H Λ E.O.toSubring) :
    ∃ (w : auxDef_3015 l) (m : ℕ → Fin l → ℤ), aux_sym_87 H w (h_step_25787 * ϱ.map E.τ) ∧ (∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) ∧ m ε = m 0 ∧
      (∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1) ∧ (∃ s ∈ G H Λ E.W.toSubring, ∃ w, aux_sym_87 H w s ∧ ∀ v, w v ⬝ᵥ m 0 = v ⬝ᵥ μ) ∧
      ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ (∃ k ∈ G H (aux_sym_1389 Λ (∑ i ∈ Finset.range ε, m i)) E.O.toSubring,
        ϱ = g.map E.ι * (H.aux_sym_9569 ν E.v * k)) ∧ ∃ y : aux_sym_5046 n K, g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring ∧
        h_step_25787 * y.map E.ι * ϱ ∈ T H E.O.toSubring ∧ h_step_25787 * y.map E.ι * ϱ * aux_sym_2003 H (aux_decl_268 E m) = h_step_25787 * b.map E.ι * ϱ := by
  have σ := γ.d.aux_sym_8325
  have h_step_28931 := (aux_sym_8570 E γ).d.toAuxStruct77
  have h_step_31654 := (aux_sym_10862 E γ).d.toAuxStruct77
  have h_step_42162 := aux_sym_5207 E γ
  have φ := aux_sym_1959 E.aux_sym_7164.2.1
  have ψ := aux_sym_1959 E.aux_sym_7164.1
  obtain ⟨w, hw⟩ := aux_exists_lem_434 h_step_42162 a'
  obtain ⟨w', hw'⟩ := aux_exists_lem_434 h_step_42162 a
  have o : aux_sym_261 w ^ ε = 1 := aux_eq_lem_14857 σ fun i => by_contra fun f => one_ne_zero ((one_apply_eq i).symm.trans
    ((aux_sym_6188 (show 1 = h_step_25787 * ϱ.map (E.τ ^ ε : F ≃+* F) by rw [E.aux_sym_7594.2.2.2.2.1]; exact (mul_eq_one_comm.1 e).symm) i i).trans
      (aux_sym_6917 E.τ e hw ε i i (Ne.symm f))))
  obtain ⟨χ, x1, aux_sym_9368⟩ := aux_sym_4076 (H := H) E.aux_sym_7164.2.2.2.2.2 o
  have lv : ∀ {M : aux_sym_5046 n F} {w η}, M ∈ N H Λ E.O.toSubring → aux_sym_87 H w M → (∀ v, w v ⬝ᵥ η = v ⬝ᵥ η) → M ∈ G H (aux_sym_1389 Λ η) E.O.toSubring :=
    fun a b c => aux_sym_3547 h_step_42162.x h_step_42162.d a.1 fun i j f => b i j fun z => f (by rw [z, c])
  obtain ⟨g, aux_sym_6713, ν, hν, k, aux_sym_5336, r⟩ := aux_sym_288 E γ ta (Λ' := aux_sym_1389 Λ χ) inf_le_left h e (lv a' hw x1)
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_10691 h_step_28931 aux_sym_6713
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = H.aux_sym_9569 ν E.v * k := ⟨_, rfl⟩
  have h_step_28617 : θ ∈ G H (aux_sym_1389 Λ χ) ⊤ := hθ ▸ mul_mem (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 _ _)) (aux_sym_5971 le_top aux_sym_5336)
  obtain ⟨h_step_41897, h_step_18029, h_step_46379⟩ := aux_eq_lem_10691 h_step_31654 h_step_28617
  rw [← hθ] at r
  obtain rfl : h_step_25787 = θ⁻¹ * g⁻¹.map E.ι := left_inv_eq_right_inv (mul_eq_one_comm.1 e) (r ▸ aux_eq_lem_16063 (aux_eq_lem_13814 E.ι g2) h_step_18029)
  have aux_sym_1305 : ∀ y : aux_sym_5046 n K, θ⁻¹ * g⁻¹.map E.ι * y.map E.ι * ϱ = θ⁻¹ * (g⁻¹ * y * g).map E.ι * θ := fun y => by
    simp only [r, Matrix.map_mul, mul_assoc]
  obtain ⟨μ', t1, t2, aux_sym_9222⟩ := aux_sym_255 γ ψ c hb aux_sym_6713 (η := χ) (aux_lem_18527 (aux_sym_8570 E γ) E.ι (by
    have := mul_mem (mul_mem h_step_28617 (aux_sym_10.aux_lem_7219 d)) h_step_41897
    rwa [aux_sym_1305, mul_assoc θ⁻¹, aux_decl_336 h_step_18029, mul_assoc _ θ, h_step_18029, mul_one] at this))
  choose D hD using aux_decl_343 w
  have m1 : ∀ i v, w v ⬝ᵥ D^[i + 1] μ' = v ⬝ᵥ D^[i] μ' := fun i v => by rw [Function.iterate_succ_apply', hD]
  have aux_sym_1112 : D^[ε] μ' = D^[0] μ' := by
    have : ∀ i v, (aux_sym_261 w ^ i) v ⬝ᵥ D^[i] μ' = v ⬝ᵥ μ' := fun i v => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]; exact m1 i _
    exact dotProduct_eq _ _ fun v => by rw [dotProduct_comm, dotProduct_comm _ v]; exact (o ▸ this ε v :)
  have aux_sym_9946 : ∀ i a, |H.wt a ⬝ᵥ D^[i] μ'| ≤ 1 := fun i => by
    induction i with
    | zero => exact t2
    | succ i ih =>
      intro j
      obtain ⟨j', f, -⟩ := (hw.aux_decl_130 (aux_eq_lem_10691 h_step_31654 a'.1).2.1).ex h_step_31654 (aux_eq_lem_10691 h_step_31654 a'.1).1 j
      rw [← w.apply_symm_apply (H.wt j), m1, ← f]
      exact ih j'
  refine ⟨w, fun i => D^[i] μ', hw, m1, aux_sym_1112, aux_sym_9946, aux_sym_9222, ?_⟩
  change AuxStruct224 _ _ _ _ _ ((fun i => D^[i] μ') 0) at t1
  change ∀ i v, _ ⬝ᵥ (fun i => D^[i] μ') (i + 1) = _ ⬝ᵥ (fun i => D^[i] μ') i at m1
  change (fun i => D^[i] μ') ε = (fun i => D^[i] μ') 0 at aux_sym_1112
  change ∀ i a, |_ ⬝ᵥ (fun i => D^[i] μ') i| ≤ 1 at aux_sym_9946
  generalize (fun i => D^[i] μ') = m at *
  have aux_sym_3185 : ∀ v, w v ⬝ᵥ ∑ i ∈ Finset.range ε, m i = v ⬝ᵥ ∑ i ∈ Finset.range ε, m i := fun v => by
    conv_lhs => rw [← h_step_24908 m aux_sym_1112]
    simp only [dotProduct_sum, m1]
  obtain ⟨t, s1, s2, k₀, aux_sym_7098, aux_sym_9858, -⟩ := aux_sym_5 E h_step_18029 (w := w) (by
    rwa [r, Matrix.map_mul, aux_sym_9729, mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_8244)] at hw) γ hν aux_sym_5336 hθ m1 aux_sym_1112 aux_sym_9946 (fun i f => aux_sym_9368 _ aux_sym_3185 i f.2) hp
  obtain ⟨aux_sym_4813, aux_sym_2697, aux_sym_6329⟩ := aux_eq_lem_10691 h_step_28931 s1
  have aux_sym_8421 : AuxStruct224 H (aux_sym_1389 Λ χ) E.W.toSubring E.ϖ (g⁻¹ * b * g * t⁻¹) 0 := add_neg_cancel (m 0) ▸ t1.mul (AuxStruct224.aux_decl_130 h_step_28931 (by
    have := ((AuxStruct224.G aux_sym_9858).aux_lem_2609 (.aux_sym_9569 (ϖ := E.ϖ) (m 0))).aux_lem_12219 (.G (aux_eq_lem_10691 h_step_28931 aux_sym_7098).1)
    rwa [mul_assoc _ (H.aux_sym_9569 (-m 0) _), aux_eq_lem_9752, mul_one, mul_assoc, (aux_eq_lem_10691 h_step_28931 aux_sym_7098).2.1, mul_one] at this) aux_sym_2697)
  have f1 : θ⁻¹ * (g⁻¹ * b * g * t⁻¹).map E.ι * θ * aux_sym_2003 H (aux_decl_268 E m) = θ⁻¹ * g⁻¹.map E.ι * b.map E.ι * ϱ := by
    rw [aux_sym_1305, mul_assoc _ θ, ← mul_one (θ * _), ← h_step_46379, ← mul_assoc (θ * _), ← s2, ← mul_assoc, mul_assoc θ⁻¹, ← Matrix.map_mul,
      mul_assoc _ t⁻¹, aux_sym_6329, mul_one]
  generalize g⁻¹ * b * g * t⁻¹ = y at aux_sym_8421 f1
  obtain ⟨η, u, u1, aux_sym_8753⟩ := aux_eq_lem_5995 φ d
  have aux_sym_7635 := aux_sym_36 h_step_42162 φ (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (aux_mem_lem_612 E) (aux_sym_10534 E) e (aux_sym_9729 E b) a'.1 hw u1 aux_sym_8753
  have aux_sym_4725 := aux_sym_36 h_step_42162 φ (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (aux_decl_79 E) e ((aux_sym_8737 E b).symm.trans (by rw [bs])) a.1 hw' u1 aux_sym_8753
  obtain ⟨u', aux_sym_10939, u4⟩ : ∃ u' ∈ T H E.O.toSubring, θ⁻¹ * y.map E.ι * θ = u' * H.aux_sym_9569 (η - ∑ i ∈ Finset.range ε, m i) E.v := by
    refine ⟨_, mul_mem u1 (aux_sym_5469.2 ⟨fun s => (∏ i ∈ Finset.range ε, (-E.ζ ^ i) ^ m i s)⁻¹, fun s => inv_mem (prod_mem fun i _ =>
      zpow_mem (show -E.ζ ^ i ∈ E.O.toSubring.toSubmonoid.units from ⟨E.O.toSubring.neg_mem (pow_mem (aux_mem_lem_612 E) i).1,
        E.O.toSubring.neg_mem (pow_mem (aux_mem_lem_612 E) i).2⟩) _), rfl⟩),
      (IsUnit.of_mul_eq_one _ (aux_eq_lem_13438 (H := H) (aux_decl_268 E m))).mul_right_cancel ?_⟩
    rw [f1, aux_sym_8753, aux_eq_lem_8453, aux_eq_lem_8453, mul_assoc, mul_assoc, aux_sym_1641, aux_sym_1641]
    refine congrArg (u * aux_sym_2003 H ·) (funext fun s => ?_)
    simp only [Pi.mul_apply, aux_decl_268, aux_sym_5578, ← neg_mul, mul_zpow, Finset.prod_mul_distrib, Pi.sub_apply, Finset.sum_apply]
    rw [mul_left_comm (E.v ^ _), inv_mul_cancel_left, show ∏ i ∈ Finset.range ε, E.v ^ m i s = E.v ^ ∑ i ∈ Finset.range ε, m i s by
      induction Finset.range ε using Finset.cons_induction <;> simp [*, _root_.zpow_add], ← _root_.zpow_add, sub_add_cancel]
  obtain rfl : η = ∑ i ∈ Finset.range ε, m i := sub_eq_zero.1 (aux_eq_zero_lem_139 (Λ := aux_sym_1389 Λ χ) σ (sub_zero (η - _) ▸ aux_mem_lem_2359 φ h_step_42162
    ((AuxStruct224.G (aux_sym_10.aux_lem_7219 aux_sym_10939)).aux_lem_2609 (.aux_sym_9569 _)) (u4 ▸ AuxStruct224.aux_sym_4629 φ h_step_31654 h_step_28617 h_step_18029 (aux_sym_8421.map E.ι h_step_28931.two fun a => (E.int a).2).aux_sym_256))
      fun i f => aux_sym_9368 _ (fun v => by rw [dotProduct_sub, dotProduct_sub]; exact congrArg₂ _ (aux_sym_7635 v) (aux_sym_3185 v)) i f.2)
  rw [sub_self, aux_sym_5286, mul_one] at u4
  have le : ∀ i, H.wt i ∈ aux_sym_1389 Λ χ → H.wt i ∈ aux_sym_1389 Λ (∑ i ∈ Finset.range ε, m i) := fun i f => aux_iff_lem_1787.2 ⟨f.1, aux_sym_9368 _ aux_sym_3185 i f.2⟩
  have n1 := lv a hw' aux_sym_4725
  have f2 : (g⁻¹ * g.map E.σ).map E.ι = θ * (θ⁻¹ * g⁻¹.map E.ι * ϱ.map E.s) * θ⁻¹.map E.s := by
    simp only [r, Matrix.map_mul, aux_sym_8737, mul_assoc, aux_decl_336 h_step_18029, aux_eq_lem_13814 E.s h_step_18029, mul_one]
  obtain ⟨aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_eq_lem_10691 h_step_31654 aux_sym_5336
  obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_9121 E γ la hν ((aux_sym_7062 γ ψ (E.σ : K →+* K) (aux_sym_8799 E) (ring_hom_eq_lem_60 E) aux_sym_6713 (aux_lem_18527 (aux_sym_8570 E γ) E.ι (f2.symm ▸
    mul_mem (mul_mem (aux_mem_lem_1132 h_step_28617 le) (aux_sym_5971 le_top n1)) (mem_of_ring_hom_subring_lem (E.s : F →+* F) h_step_31654.two (fun _ _ => trivial) (aux_mem_lem_1132 h_step_41897 le))))).aux_lem_2609
      ((aux_sym_8421.mono le).map (E.σ : K →+* K) h_step_28931.two (aux_sym_8799 E)).aux_sym_256) (by
    convert aux_mem_lem_800 h_step_42162 (mul_mem (mul_mem (aux_mem_lem_1132 aux_sym_5336 le) n1) (mem_of_ring_hom_subring_lem (E.s : F →+* F) h_step_31654.two (fun a => (E.iso a).1.2)
      (mul_mem (aux_sym_10.aux_lem_7219 aux_sym_10939) (aux_mem_lem_1132 aux_sym_5555 le)))) using 1
    rw [RingHom.coe_coe, RingHom.coe_coe, aux_eq_lem_5002, Matrix.map_mul, f2, aux_sym_8737, ← u4, mul_assoc _ θ k⁻¹,
      show θ * k⁻¹ = H.aux_sym_9569 ν E.v by rw [hθ, mul_assoc, aux_sym_3657, mul_one], show k = H.aux_sym_9569 (-ν) E.v * θ by rw [hθ, aux_decl_336 (aux_eq_lem_9752 _ _)]]
    simp only [Matrix.map_mul, aux_eq_lem_5832, mul_assoc])
  obtain ⟨aux_sym_5151, h_step_51152, h_step_48002⟩ := aux_eq_lem_10691 h_step_31654 aux_sym_4350
  have aux_sym_2616 : g⁻¹ * (g * y * g⁻¹) * g = y := by rw [mul_assoc g, aux_decl_336 aux_sym_8244, mul_assoc, aux_sym_8244, mul_one]
  refine ⟨_, mul_mem aux_sym_6713 (aux_lem_12449 inf_le_left aux_sym_7167), ν, hν, ⟨_, mul_mem aux_sym_5151 (aux_mem_lem_1132 aux_sym_5336 le), ?_⟩, g * y * g⁻¹, ?_,
    by rw [aux_sym_1305, aux_sym_2616, u4]; exact aux_sym_10939, by rw [aux_sym_1305, aux_sym_2616, f1]⟩
  · rw [r, hθ, Matrix.map_mul, mul_assoc, ← mul_assoc (j.map _), ← aux_decl_336 (aux_eq_lem_1721 ν E.v) (j.map E.ι * _), ← mul_assoc (H.aux_sym_9569 (-ν) _),
      ← aux_eq_lem_5002, mul_assoc, aux_decl_336 h_step_51152]
  · convert aux_lem_12449 inf_le_left aux_sym_725 using 1
    simp only [Matrix.mul_inv_rev, mul_assoc, aux_decl_336 aux_sym_8244, Matrix.map_mul, RingHom.coe_coe]
end aux_sym_6671.aux_sym_5566.AuxNs3190
