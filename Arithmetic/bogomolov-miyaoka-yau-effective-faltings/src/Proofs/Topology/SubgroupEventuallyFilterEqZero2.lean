import Proofs.General.AuxDefs44

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102
open aux_sym_5167.aux_sym_7962.Order

local notation "δ" => aux_sym_160 Finset.univ

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem aux_eq_zero_lem_453 (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem aux_eq_lem_6138 (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    aux_decl_989 W h g = -aux_decl_989 W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold aux_decl_989
  omega

private theorem aux_eq_zero_lem_248 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : aux_decl_989 W g g = 0 := by
  unfold aux_decl_989
  rw [inv_mul_cancel, aux_eq_zero_lem_453 hinv]
  ring

private theorem aux_eq_lem_11054 (g h k : Γ) :
    aux_decl_989 W g h + aux_decl_989 W h k - aux_decl_989 W g k = aux_decl_989 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold aux_decl_989
  rw [e]
  ring

private theorem aux_eq_lem_10671 (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    aux_decl_989 W a⁻¹ (a⁻¹ * b) = -aux_decl_989 W a b := by
  unfold aux_decl_989
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem aux_sym_7608 {e : Γ} (hC : SubgroupStruct W e) {a b : Γ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) : aux_decl_989 W a b = 1 ∨ aux_decl_989 W b a = 1 := by
  rcases hC.unit a b ha hb hab with h | h
  · exact Or.inl h
  · right
    rw [aux_eq_lem_6138 hC.inv]
    omega

private theorem aux_eq_lem_8201 {e : Γ} (hC : SubgroupStruct W e) {a b c : Γ} (ha : a ≠ 1) (hc : c ≠ 1)
    (hab : aux_decl_989 W a b = 1) (hbc : aux_decl_989 W b c = 1) : aux_decl_989 W a c = 1 := by
  have hcyc := aux_eq_lem_11054 (W := W) a b c
  have hac : a ≠ c := by
    rintro rfl
    rw [aux_eq_lem_6138 hC.inv] at hbc
    omega
  have hab' : a ≠ b := by
    rintro rfl
    rw [aux_eq_zero_lem_248 hC.inv] at hab
    omega
  have hbc' : b ≠ c := by
    rintro rfl
    rw [aux_eq_zero_lem_248 hC.inv] at hbc
    omega
  have hu := hC.unit (a⁻¹ * b) (a⁻¹ * c) (fun h => hab' (inv_mul_eq_one.mp h))
    (fun h => hac (inv_mul_eq_one.mp h)) (fun h => hbc' (mul_left_cancel h))
  have aux_sym_6589 := hC.unit a c ha hc hac
  omega

end Orientation

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}

private theorem aux_sym_8793 (hW : cardDef_3) (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem aux_sym_754 (hW : cardDef_3) (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem aux_sym_4883 (hW : cardDef_3) (v : V) : auxDef_106 ε v 1 = v := (hW d V ε v).2.1

private theorem aux_sym_2978 (hW : cardDef_3) (v : V) : aux_sym_310 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem aux_eq_lem_15783 (hW : cardDef_3) (v : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v (aux_sym_310 ε v g) = auxDef_106 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem aux_eq_lem_14584 (hW : cardDef_3) (v : V) (g : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (aux_sym_310 ε v g) = aux_sym_310 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.2.1

private theorem finset_mem_lem_28 (g : Order.aux_sym_348 (d + 2)) : g ∈ aux_sym_60 Finset.univ := by
  unfold aux_sym_60
  rw [Finset.coe_univ, Set.image_univ]
  have h : Set.range (gen : Fin (d + 2) → Order.aux_sym_348 (d + 2)) =
      Set.range (PresentedGroup.of : Fin (d + 2) → Order.aux_sym_348 (d + 2)) := rfl
  rw [h, PresentedGroup.closure_range_of]
  exact Subgroup.mem_top g

private theorem aux_eq_lem_1007 (hW : cardDef_3) (u : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε (auxDef_106 ε u g) g⁻¹ = u := by
  rw [← aux_sym_8793 hW, mul_inv_cancel, aux_sym_4883 hW]

private theorem aux_eq_lem_10608 (hW : cardDef_3) (u : V) (g : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε (auxDef_106 ε u g) g⁻¹ = (aux_sym_310 ε u g)⁻¹ := by
  have h := aux_sym_754 hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, aux_sym_2978 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem aux_eq_lem_14370 (hW : cardDef_3) (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (aux_sym_310 ε v g * h) = aux_sym_310 ε v (g * h) := by
  rw [aux_sym_754 hW, aux_sym_754 hW v g, aux_eq_lem_15783 hW, aux_eq_lem_14584 hW]

private theorem aux_eq_lem_12660 (hW : cardDef_3) {v : V} {g : Order.aux_sym_348 (d + 2)}
    (hg : auxDef_106 ε v g = v) (h : Order.aux_sym_348 (d + 2)) : aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε v h := by
  rw [aux_sym_754 hW, hg]

private theorem aux_eq_lem_9202 (hW : cardDef_3) {v : V} {x : Order.aux_sym_348 (d + 2)}
    (hx : auxDef_106 ε v x = v) (y z : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (x * aux_sym_310 ε v y * z) = aux_sym_310 ε v (x * y * z) := by
  rw [mul_assoc, mul_assoc, aux_eq_lem_12660 hW hx, aux_eq_lem_12660 hW hx, aux_eq_lem_14370 hW]

private theorem aux_eq_lem_10976 (hW : cardDef_3) {v : V} {x y g : Order.aux_sym_348 (d + 2)}
    (h : aux_sym_310 ε v (x * g) = aux_sym_310 ε v (y * g)) : aux_sym_310 ε v x = aux_sym_310 ε v y := by
  have h1 : auxDef_106 ε (auxDef_106 ε v x) g = auxDef_106 ε (auxDef_106 ε v y) g := by
    rw [← aux_sym_8793 hW, ← aux_sym_8793 hW, ← aux_eq_lem_15783 hW v (x * g), h, aux_eq_lem_15783 hW]
  have hd : auxDef_106 ε v x = auxDef_106 ε v y :=
    calc auxDef_106 ε v x = auxDef_106 ε (auxDef_106 ε (auxDef_106 ε v x) g) g⁻¹ := (aux_eq_lem_1007 hW _ g).symm
      _ = auxDef_106 ε (auxDef_106 ε (auxDef_106 ε v y) g) g⁻¹ := by rw [h1]
      _ = auxDef_106 ε v y := aux_eq_lem_1007 hW _ g
  rw [aux_sym_754 hW, aux_sym_754 hW, hd] at h
  exact mul_right_cancel h

private theorem aux_iff_lem_1825 (hW : cardDef_3) {v : V} {g : Order.aux_sym_348 (d + 2)} :
    aux_sym_10349 ε .univ v (aux_sym_310 ε v g) ↔ aux_sym_10349 ε .univ v g := by
  simp only [aux_sym_10349, aux_eq_lem_14584 hW]

private theorem aux_lem_33470 (hW : cardDef_3) {v : V} {x : Order.aux_sym_348 (d + 2)}
    (hx : aux_sym_10349 ε .univ v x) (m : ℤ) : aux_sym_10349 ε .univ v (x * δ ^ m) := by
  intro n hn
  apply hx (n - m)
  apply aux_eq_lem_10976 hW (g := δ ^ m)
  rw [hn, ← zpow_add, sub_add_cancel]

private theorem aux_lem_28476 (hW : cardDef_3) {v : V} {x : Order.aux_sym_348 (d + 2)}
    (hx : aux_sym_10349 ε .univ v x) {m : ℤ} (hm : auxDef_106 ε v (δ ^ m) = v) : aux_sym_10349 ε .univ v (δ ^ m * x) := by
  intro n hn
  apply hx (n - m)
  have e : aux_sym_310 ε v (δ ^ n) = aux_sym_310 ε v (δ ^ m) * aux_sym_310 ε v (δ ^ (n - m)) := by
    rw [← aux_eq_lem_12660 hW hm, ← zpow_add]
    congr 2
    omega
  rw [aux_eq_lem_12660 hW hm, e] at hn
  exact mul_left_cancel hn

private theorem aux_eq_lem_8778 (hW : cardDef_3) {g : Order.aux_sym_348 (d + 2)}
    (hg : ∀ u : V, auxDef_106 ε u g = u) (m : ℤ) (u : V) : auxDef_106 ε u (g ^ m) = u := by
  have h_step_30961 : auxDef_106 ε u g⁻¹ = u := by
    have h := aux_eq_lem_1007 hW (ε := ε) u g
    rwa [hg] at h
  induction m with
  | zero => rw [zpow_zero, aux_sym_4883 hW]
  | succ n ih => rw [zpow_add_one, aux_sym_8793 hW, ih, hg]
  | pred n ih => rw [zpow_sub_one, aux_sym_8793 hW, ih, h_step_30961]

private theorem card_eq_lem_38 (hW : cardDef_3) (hR : auxDef_6570 ε) (u : V) :
    auxDef_106 ε u (δ ^ Fintype.card V) = u := by
  classical
  let σ : Equiv.Perm V :=
    { toFun := fun w => auxDef_106 ε w δ
      invFun := fun w => auxDef_106 ε w δ⁻¹
      left_inv := fun w => aux_eq_lem_1007 hW w _
      right_inv := fun w => by simpa using aux_eq_lem_1007 hW (ε := ε) w δ⁻¹ }
  have aux_sym_5406 : ∀ (n : ℕ) (w : V), auxDef_106 ε w (δ ^ n) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, aux_sym_4883 hW]; rfl
    | succ n ih =>
      intro w
      rw [show (δ : Order.aux_sym_348 (d + 2)) ^ (n + 1) = δ * δ ^ n from pow_succ' _ _,
        show σ ^ (n + 1) = σ ^ n * σ from pow_succ _ _, aux_sym_8793 hW, ih, Equiv.Perm.mul_apply]
      rfl
  have h_step_9405 : MulAction.orbit (Subgroup.zpowers σ) u = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨n, hn⟩ := hR u w
    exact ⟨⟨σ ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) n⟩, by rw [← hn, aux_sym_5406]; rfl⟩
  have h_step_24334 : Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) = Fintype.card V :=
    Fintype.card_congr ((Set.equivOfEq h_step_9405).trans (Equiv.Set.univ V))
  have aux_sym_2099 : Function.minimalPeriod (σ • ·) u = Fintype.card V := by
    rw [MulAction.minimalPeriod_eq_card, h_step_24334]
  have h := (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := u)
    (n := Fintype.card V)).mpr (by rw [aux_sym_2099])
  rw [aux_sym_5406]
  exact h

private theorem aux_eq_lem_1096 (h_step_39245 : AuxNs423) {u : V} {h : Order.aux_sym_348 (d + 2)}
    (hh : aux_sym_10349 ε .univ u h) {m : ℤ} (hm : 0 < m) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε u h) (aux_sym_310 ε u (h * δ ^ m)) = 1 := by
  lift m to ℕ using hm.le
  rw [zpow_natCast]
  exact (((h_step_39245 d V ε Finset.univ u).2 h (finset_mem_lem_28 h) hh).2.2.1 m (by exact_mod_cast hm)).2

private theorem eventually_filter_eq_lem_6 (h_step_39245 : AuxNs423) {u : V} {h : Order.aux_sym_348 (d + 2)}
    (hh : aux_sym_10349 ε .univ u h) (g : Order.aux_sym_348 (d + 2)) :
    ∀ᶠ n : ℕ in Filter.atTop, aux_decl_989 aux_decl_501 (aux_sym_310 ε u (δ ^ n * g)) (aux_sym_310 ε u h) = 1 :=
  ((h_step_39245 d V ε Finset.univ u).2 h (finset_mem_lem_28 h) hh).2.2.2.1 g

private theorem aux_lem_15361 (h_step_39245 : AuxNs423) {u : V} {g h : Order.aux_sym_348 (d + 2)}
    (hg : aux_sym_10349 ε .univ u g) (hh : aux_sym_10349 ε .univ u h) (n : ℤ) {w : V} (hw : auxDef_106 ε w (δ ^ n) = u) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε w (δ ^ n * g)) (aux_sym_310 ε w (δ ^ n * h)) =
      aux_decl_989 aux_decl_501 (aux_sym_310 ε u g) (aux_sym_310 ε u h) :=
  ((h_step_39245 d V ε Finset.univ u).2 h (finset_mem_lem_28 h) hh).2.2.2.2 g (finset_mem_lem_28 g) hg n w hw

private theorem aux_eq_lem_1179 (hW : cardDef_3) (h_step_39245 : AuxNs423)
    (hinv : ∀ g : Order.aux_sym_348 (d + 2), aux_decl_501 g⁻¹ = -aux_decl_501 g) {k : ℤ}
    (hk : ∀ u : V, auxDef_106 ε u (δ ^ k) = u) {v : V} {a b : Order.aux_sym_348 (d + 2)}
    (ha : aux_sym_310 ε v a = a) (hao : aux_sym_10349 ε .univ v a) (hb : aux_sym_310 ε v b = b)
    (hab : ∀ m : ℤ, b ≠ aux_sym_310 ε v (a * δ ^ m)) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε v (a * δ ^ k)) b = aux_decl_989 aux_decl_501 a b := by
  obtain ⟨w, hw⟩ : ∃ w, auxDef_106 ε v a = w := ⟨_, rfl⟩
  have hk' : auxDef_106 ε w (δ ^ (-k)) = w := by
    have h := aux_eq_lem_1007 hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hneg : aux_sym_310 ε w (δ ^ (-k)) = (aux_sym_310 ε w (δ ^ k))⁻¹ := by
    have h := aux_eq_lem_10608 hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have h_step_25762 : aux_sym_310 ε w a⁻¹ = a⁻¹ := by rw [← hw, aux_eq_lem_10608 hW, ha]
  have h_step_54001 : auxDef_106 ε w a⁻¹ = v := by rw [← hw, aux_eq_lem_1007 hW]
  have hab' : aux_sym_310 ε w (a⁻¹ * b) = a⁻¹ * b := by rw [aux_sym_754 hW, h_step_25762, h_step_54001, hb]
  have e1 : (aux_sym_310 ε v (a * δ ^ k))⁻¹ = aux_sym_310 ε w (δ ^ (-k) * a⁻¹) := by
    rw [aux_eq_lem_12660 hW hk', hneg, h_step_25762, aux_sym_754 hW, ha, hw, mul_inv_rev]
  have e2 : (aux_sym_310 ε v (a * δ ^ k))⁻¹ * b = aux_sym_310 ε w (δ ^ (-k) * (a⁻¹ * b)) := by
    rw [e1, aux_eq_lem_12660 hW hk', aux_eq_lem_12660 hW hk', h_step_25762, hab', mul_assoc]
  have h_step_6791 : aux_sym_10349 ε .univ w a⁻¹ := by
    intro n hn
    rw [h_step_25762] at hn
    have hd : auxDef_106 ε w (δ ^ n) = v := by rw [← aux_eq_lem_15783 hW w (δ ^ n), ← hn, h_step_54001]
    have h2 := aux_eq_lem_10608 hW (ε := ε) w (δ ^ n)
    rw [hd, ← zpow_neg, ← hn, inv_inv] at h2
    exact hao (-n) (by rw [ha, h2])
  have h_step_38745 : aux_sym_10349 ε .univ w (a⁻¹ * b) := by
    intro n hn
    rw [hab'] at hn
    apply hab n
    rw [aux_sym_754 hW, ha, hw, ← hn, mul_inv_cancel_left]
  have step := aux_lem_15361 h_step_39245 h_step_6791 h_step_38745 (-k) hk'
  rw [h_step_25762, hab', aux_eq_lem_10671 hinv] at step
  have h3 := aux_eq_lem_10671 hinv (aux_sym_310 ε v (a * δ ^ k)) b
  rw [e2, e1, step] at h3
  omega

private theorem aux_eq_lem_13082 (hW : cardDef_3) (h_step_39245 : AuxNs423) {e : Order.aux_sym_348 (d + 2)}
    (hC : SubgroupStruct aux_decl_501 e) {k : ℤ} (hk : ∀ u : V, auxDef_106 ε u (δ ^ k) = u)
    {v : V} {a b : Order.aux_sym_348 (d + 2)} (ha : aux_sym_310 ε v a = a) (hao : aux_sym_10349 ε .univ v a)
    (hb : aux_sym_310 ε v b = b) (hbo : aux_sym_10349 ε .univ v b) (hab : aux_decl_989 aux_decl_501 a b = 1) :
    aux_decl_989 aux_decl_501 (aux_sym_310 ε v (a * δ ^ k)) (aux_sym_310 ε v (b * δ ^ k)) = 1 := by
  by_cases hrel : ∃ m : ℤ, b = aux_sym_310 ε v (a * δ ^ m)
  · obtain ⟨m, hm⟩ := hrel
    have hm0 : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · exfalso
        have hba : a = aux_sym_310 ε v (b * δ ^ (-m)) := by
          rw [hm, aux_eq_lem_14370 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, ha]
        have h4 := aux_eq_lem_1096 h_step_39245 hbo (neg_pos.mpr h)
        rw [hb, ← hba, aux_eq_lem_6138 hC.inv] at h4
        omega
      · subst h
        rw [zpow_zero, mul_one, ha] at hm
        subst hm
        rw [aux_eq_zero_lem_248 hC.inv] at hab
        omega
      · exact h
    have h4 := aux_eq_lem_1096 h_step_39245 (aux_lem_33470 hW hao k) hm0
    have e : aux_sym_310 ε v (a * δ ^ k * δ ^ m) = aux_sym_310 ε v (b * δ ^ k) := by
      rw [hm, aux_eq_lem_14370 hW]
      congr 1
      rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm k m]
    rwa [e] at h4
  · simp only [not_exists] at hrel
    have h1 : ∀ m : ℤ, aux_sym_310 ε v (b * δ ^ k) ≠ aux_sym_310 ε v (a * δ ^ m) := by
      intro m hm
      apply hrel (m - k)
      rw [← hb]
      apply aux_eq_lem_10976 hW (g := δ ^ k)
      rw [hm, mul_assoc, ← zpow_add, sub_add_cancel]
    have h2 : ∀ m : ℤ, a ≠ aux_sym_310 ε v (b * δ ^ m) := by
      intro m hm
      apply hrel (-m)
      rw [hm, aux_eq_lem_14370 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, hb]
    rw [aux_eq_lem_1179 hW h_step_39245 hC.inv hk ha hao (aux_eq_lem_14584 hW v _) h1,
      aux_eq_lem_6138 hC.inv, aux_eq_lem_1179 hW h_step_39245 hC.inv hk hb hbo ha h2,
      aux_eq_lem_6138 hC.inv, neg_neg, hab]

end Walks

private abbrev auxDef_4952 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin (d + 2) → Sym2 V) (v : V) :
    Type :=
  {t : Order.aux_sym_348 (d + 2) // aux_sym_310 ε v t = t ∧ aux_sym_10349 ε .univ v t}

theorem aux_lem_20627 : auxDef_10913 := by
  intro aux_sym_4681 d V _ _ ε v hR
  have h_step_12883 := aux_sym_4681.aux_sym_9706
  have h_step_9861 := aux_sym_4681.aux_sym_10608
  have hW := aux_sym_4681.aux_sym_7177
  have h_step_23589 := aux_sym_4681.aux_sym_10428
  have h_step_39245 := aux_sym_4681.chain
  classical
  have hC : SubgroupStruct (aux_decl_501 (d := d + 2)) δ := h_step_9861 d
  obtain ⟨k, h_step_4589⟩ : ∃ k : ℤ, (Fintype.card V : ℤ) = k := ⟨_, rfl⟩
  have hfix : ∀ (m : ℤ) (u : V), auxDef_106 ε u (δ ^ (k * m)) = u := by
    intro m u
    rw [← h_step_4589, zpow_mul, zpow_natCast]
    exact aux_eq_lem_8778 hW (card_eq_lem_38 hW hR) m u
  have hk : ∀ u : V, auxDef_106 ε u (δ ^ k) = u := fun u => by simpa using hfix 1 u
  have hk' : ∀ u : V, auxDef_106 ε u (δ ^ (-k)) = u := fun u => by simpa using hfix (-1) u
  have h_step_17142 : 0 < k := by
    rw [← h_step_4589]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have aux_sym_8036 : ∀ t : auxDef_4952 ε v, t.1 ≠ 1 := fun t h => t.2.2 0 (by rw [h, zpow_zero])
  have h_step_38047 : IsStrictTotalOrder (auxDef_4952 ε v) (fun a b => aux_decl_989 aux_decl_501 a.1 b.1 = 1) :=
    { trichotomous := fun a b hab hba => by
        by_contra hab'
        rcases aux_sym_7608 hC (aux_sym_8036 a) (aux_sym_8036 b) (fun h => hab' (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h
      irrefl := fun a h => by
        rw [aux_eq_zero_lem_248 hC.inv] at h
        omega
      trans := fun a b c hab hbc => aux_eq_lem_8201 hC (aux_sym_8036 a) (aux_sym_8036 c) hab hbc }
  let _ : LinearOrder (auxDef_4952 ε v) :=
    linearOrderOfSTO (fun a b : auxDef_4952 ε v => aux_decl_989 aux_decl_501 a.1 b.1 = 1)
  have hlt : ∀ a b : auxDef_4952 ε v, a < b ↔ aux_decl_989 aux_decl_501 a.1 b.1 = 1 := fun _ _ => Iff.rfl
  have h_step_12762 : ∀ t : auxDef_4952 ε v, aux_sym_10349 ε .univ v (δ ^ (-k) * t.1 * δ ^ k) := fun t => by
    rw [mul_assoc]
    exact aux_lem_28476 hW (aux_lem_33470 hW t.2.2 k) (hk' v)
  let aux_sym_8275 : auxDef_4952 ε v → auxDef_4952 ε v := fun t =>
    ⟨aux_sym_310 ε v (δ ^ (-k) * t.1 * δ ^ k), aux_eq_lem_14584 hW _ _, (aux_iff_lem_1825 hW).mpr (h_step_12762 t)⟩
  have h_step_50295 : ∀ t, (aux_sym_8275 t).1 = aux_sym_310 ε v (δ ^ (-k) * t.1 * δ ^ k) := fun _ => rfl
  have hsplit : ∀ t : auxDef_4952 ε v,
      aux_sym_310 ε v (δ ^ (-k) * t.1 * δ ^ k) = aux_sym_310 ε v (δ ^ (-k) * aux_sym_310 ε v (t.1 * δ ^ k)) := fun t => by
    rw [mul_assoc, aux_eq_lem_12660 hW (hk' v), aux_eq_lem_12660 hW (hk' v), aux_eq_lem_14584 hW]
  have h_step_17193 : StrictMono aux_sym_8275 := by
    intro a b hab
    rw [hlt] at hab ⊢
    rw [h_step_50295, h_step_50295, hsplit, hsplit, aux_lem_15361 h_step_39245 ((aux_iff_lem_1825 hW).mpr (aux_lem_33470 hW a.2.2 k))
      ((aux_iff_lem_1825 hW).mpr (aux_lem_33470 hW b.2.2 k)) (-k) (hk' v), aux_eq_lem_14584 hW, aux_eq_lem_14584 hW]
    exact aux_eq_lem_13082 hW h_step_39245 hC hk a.2.1 a.2.2 b.2.1 b.2.2 hab
  have h_step_19937 : Function.Surjective aux_sym_8275 := by
    intro t
    have hoff : aux_sym_10349 ε .univ v (δ ^ k * t.1 * δ ^ (-k)) := by
      rw [mul_assoc]
      exact aux_lem_28476 hW (aux_lem_33470 hW t.2.2 (-k)) (hk v)
    refine ⟨⟨aux_sym_310 ε v (δ ^ k * t.1 * δ ^ (-k)), aux_eq_lem_14584 hW _ _, (aux_iff_lem_1825 hW).mpr hoff⟩,
      Subtype.ext ?_⟩
    show aux_sym_310 ε v (δ ^ (-k) * aux_sym_310 ε v (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k) = t.1
    rw [aux_eq_lem_9202 hW (hk' v)]
    have e : (δ : Order.aux_sym_348 (d + 2)) ^ (-k) * (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k = t.1 := by group
    rw [e, t.2.1]
  have h_step_25556 : ∀ (n : ℕ) (t : auxDef_4952 ε v),
      (aux_sym_8275^[n] t).1 = aux_sym_310 ε v (δ ^ (k * -(n : ℤ)) * t.1 * δ ^ (k * n)) := by
    intro n
    induction n with
    | zero => intro t; simp [t.2.1]
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_step_50295, ih, aux_eq_lem_9202 hW (hk' v)]
      congr 1
      push_cast
      group
  have h_step_26664 : ∀ s t : auxDef_4952 ε v, ∃ n : ℕ, t < aux_sym_8275^[n] s := by
    intro s t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventually_filter_eq_lem_6 h_step_39245 s.2.2 t.1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    have hp : auxDef_106 ε v (δ ^ (k * (n : ℤ))) = v := hfix _ v
    have hq : auxDef_106 ε v (δ ^ (k * -(n : ℤ))) = v := hfix _ v
    have h_step_11467 : aux_sym_10349 ε .univ v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) := by
      rw [mul_assoc]
      exact aux_lem_28476 hW (aux_lem_33470 hW t.2.2 _) hp
    let t₀ : auxDef_4952 ε v := ⟨aux_sym_310 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))),
      aux_eq_lem_14584 hW _ _, (aux_iff_lem_1825 hW).mpr h_step_11467⟩
    let a : auxDef_4952 ε v := ⟨aux_sym_310 ε v (δ ^ (k * (n : ℤ)) * t.1), aux_eq_lem_14584 hW _ _,
      (aux_iff_lem_1825 hW).mpr (aux_lem_28476 hW t.2.2 hp)⟩
    have hpos : 0 < k * (n : ℤ) := mul_pos h_step_17142 (by omega)
    have h1 : t₀ < a := by
      rw [hlt]
      have h4 := aux_eq_lem_1096 h_step_39245 ((aux_iff_lem_1825 hW).mpr h_step_11467) hpos
      rw [aux_eq_lem_14584 hW, aux_eq_lem_14370 hW] at h4
      have e : aux_sym_310 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ)) * δ ^ (k * (n : ℤ))) =
          aux_sym_310 ε v (δ ^ (k * (n : ℤ)) * t.1) := by
        congr 1
        group
      rw [e] at h4
      exact h4
    have h2 : a < s := by
      rw [hlt]
      have hle : K ≤ Fintype.card V * n := by
        have := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [hn]
        nlinarith
      have h4 := hK _ hle
      have e : (δ : Order.aux_sym_348 (d + 2)) ^ (k * (n : ℤ)) = δ ^ (Fintype.card V * n) := by
        rw [← h_step_4589, ← Nat.cast_mul, zpow_natCast]
      rw [s.2.1] at h4
      show aux_decl_989 aux_decl_501 (aux_sym_310 ε v (δ ^ (k * (n : ℤ)) * t.1)) s.1 = 1
      rw [e]
      exact h4
    have h3 : aux_sym_8275^[n] t₀ = t := by
      apply Subtype.ext
      rw [h_step_25556]
      show aux_sym_310 ε v (δ ^ (k * -(n : ℤ)) * aux_sym_310 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) *
        δ ^ (k * (n : ℤ))) = t.1
      rw [aux_eq_lem_9202 hW hq]
      have e : (δ : Order.aux_sym_348 (d + 2)) ^ (k * -(n : ℤ)) *
          (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) * δ ^ (k * (n : ℤ)) = t.1 := by
        group
      rw [e, t.2.1]
    rw [← h3]
    exact (h_step_17193.iterate n) (h1.trans h2)
  let h_step_55069 : auxDef_4952 ε v ≃o auxDef_4952 ε v := StrictMono.orderIsoOfSurjective aux_sym_8275 h_step_17193 h_step_19937
  obtain ⟨c, hc, hcz, hcg⟩ := h_step_12883 (auxDef_4952 ε v) h_step_55069 h_step_26664
  refine ⟨c, hc, fun s t t' ht => ?_, fun φ hφ s t s' t' hs ht => ?_⟩
  · have e : t' = h_step_55069 t := by
      apply Subtype.ext
      rw [ht]
      show _ = aux_sym_310 ε v (δ ^ (-k) * t.1 * δ ^ k)
      rw [← h_step_4589, zpow_neg, zpow_natCast]
    rw [e, hcz]
  · have aux_sym_446 := (h_step_23589 d V ε).2.1 φ ε hφ
    have h_step_45323 : ∀ u : auxDef_4952 ε v, aux_sym_10349 ε .univ v (aux_sym_310 ε v (φ u.1)) := fun u =>
      (aux_iff_lem_1825 hW).mpr ((aux_sym_446.2.2 v u.1).2.mpr u.2.2)
    let f : auxDef_4952 ε v → auxDef_4952 ε v := fun u => ⟨aux_sym_310 ε v (φ u.1), aux_eq_lem_14584 hW _ _, h_step_45323 u⟩
    have hf : StrictMono f := by
      intro a b hab
      rw [hlt] at hab ⊢
      show aux_decl_989 aux_decl_501 (aux_sym_310 ε v (φ a.1)) (aux_sym_310 ε v (φ b.1)) = 1
      rw [(hφ.2 v a.1).2.2 b.1, a.2.1, b.2.1]
      exact hab
    have h_step_44662 : ∀ m : ℤ, φ (δ ^ m) = δ ^ m := fun m => by rw [map_zpow, hφ.1]
    have hfz : ∀ u, f (h_step_55069 u) = h_step_55069 (f u) := by
      intro u
      apply Subtype.ext
      show aux_sym_310 ε v (φ (aux_sym_310 ε v (δ ^ (-k) * u.1 * δ ^ k))) =
        aux_sym_310 ε v (δ ^ (-k) * aux_sym_310 ε v (φ u.1) * δ ^ k)
      rw [aux_eq_lem_9202 hW (hk' v),
        ((aux_sym_446.2.2 v (aux_sym_310 ε v (δ ^ (-k) * u.1 * δ ^ k))).1 (δ ^ (-k) * u.1 * δ ^ k)).mpr
          (aux_eq_lem_14584 hW _ _), map_mul, map_mul, h_step_44662, h_step_44662]
    have aux_sym_4847 : s' = f s := Subtype.ext hs
    have aux_sym_4369 : t' = f t := Subtype.ext ht
    rw [aux_sym_4847, aux_sym_4369]
    exact hcg f hf hfz s t

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
