import Proofs.General.AuxDefs44

noncomputable section

open Filter Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : cardDef_3) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem aux_sym_4883 (v : V) : auxDef_106 ε v 1 = v := (hw d V ε v).2.1

private theorem aux_sym_8793 (v : V) (g h : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem aux_sym_754 (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem aux_eq_lem_15783 (v : V) (g : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (aux_sym_310 ε v g) = auxDef_106 ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem aux_eq_lem_14584 (v : V) (g : Order.aux_sym_348 (d + 2)) : aux_sym_310 ε v (aux_sym_310 ε v g) = aux_sym_310 ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem aux_eq_lem_8487 {v : V} {A : Order.aux_sym_348 (d + 2)} (hA : auxDef_106 ε v A = v) : auxDef_106 ε v A⁻¹ = v := by
  have h := aux_sym_8793 hw ε v A A⁻¹
  rwa [mul_inv_cancel, aux_sym_4883 hw, hA, eq_comm] at h

private theorem aux_eq_lem_6753 {v : V} {B : Order.aux_sym_348 (d + 2)} (hB : auxDef_106 ε v B = v) (n : ℤ) :
    auxDef_106 ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using aux_sym_4883 hw ε v
  | succ n ih => rw [zpow_add_one, aux_sym_8793 hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, aux_sym_8793 hw, ih, aux_eq_lem_8487 hw ε hB]

private theorem aux_eq_lem_10621 {v : V} {A : Order.aux_sym_348 (d + 2)} (hA : auxDef_106 ε v A = v) (x : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (A⁻¹ * aux_sym_310 ε v x * A) = aux_sym_310 ε v (A⁻¹ * x * A) := by
  have hA' := aux_eq_lem_8487 hw ε hA
  rw [aux_sym_754 hw, aux_sym_754 hw, aux_sym_8793 hw, hA', aux_eq_lem_14584 hw, aux_eq_lem_15783 hw,
    aux_sym_754 hw, aux_sym_754 hw, aux_sym_8793 hw, hA']

end Walk

private theorem aux_eq_lem_4325 (hw : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    auxDef_106 ε w (aux_sym_160 .univ ^ n) = (fun u => auxDef_106 ε u (aux_sym_160 .univ))^[n] w := by
  induction n with
  | zero => simpa using aux_sym_4883 hw ε w
  | succ n ih => rw [pow_succ, aux_sym_8793 hw, ih, Function.iterate_succ_apply']

private theorem card_eq_lem_20 (hw : cardDef_3) {ε : Fin (d + 2) → Sym2 V} (hε : auxDef_6570 ε) (w : V) :
    auxDef_106 ε w (aux_sym_160 .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => auxDef_106 ε u (aux_sym_160 .univ)
  have aux_sym_6565 : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε a b
    exact ⟨n, (aux_eq_lem_4325 hw ε a n).symm.trans hn⟩
  have hper : w ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := aux_sym_6565 (f w) w
    exact Function.mk_mem_periodicPts n.succ_pos (by
      show f^[n + 1] w = w
      rwa [Function.iterate_succ_apply])
  have hbij : Function.Bijective fun k : Fin (Function.minimalPeriod f w) => f^[k] w := by
    refine ⟨fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab), fun b => ?_⟩
    obtain ⟨n, hn⟩ := aux_sym_6565 w b
    exact ⟨⟨n % Function.minimalPeriod f w,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩,
      Function.iterate_mod_minimalPeriod_eq.trans hn⟩
  have hcard : Fintype.card V = Function.minimalPeriod f w := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [aux_eq_lem_4325 hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem card_eq_lem_158 (hw : cardDef_3) {ε : Fin (d + 2) → Sym2 V} (hε : auxDef_6570 ε) (w : V) (n : ℤ) :
    auxDef_106 ε w ((aux_sym_160 .univ ^ Fintype.card V) ^ n) = w :=
  aux_eq_lem_6753 hw ε (card_eq_lem_20 hw hε w) n

private theorem aux_lem_9826 (hw : cardDef_3) {ε : Fin (d + 2) → Sym2 V} (hε : auxDef_6570 ε) {v : V}
    {y : Order.aux_sym_348 (d + 2)} (hy : aux_sym_10349 ε .univ v y) (n : ℤ) :
    aux_sym_10349 ε .univ v (((aux_sym_160 .univ ^ Fintype.card V) ^ n)⁻¹ * y * (aux_sym_160 .univ ^ Fintype.card V) ^ n) := by
  set A := (aux_sym_160 (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : auxDef_106 ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact card_eq_lem_158 hw hε v (-n)
  have hc : Commute A (aux_sym_160 .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := aux_eq_lem_10621 hw ε hA' (A⁻¹ * y * A)
  have e2 := aux_eq_lem_10621 hw ε hA' (aux_sym_160 .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section h_step_40742
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem aux_eq_lem_6138 (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : aux_decl_989 W y x = -aux_decl_989 W x y := by
  unfold aux_decl_989
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem aux_eq_zero_lem_248 (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : aux_decl_989 W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold aux_decl_989; rw [inv_mul_cancel, h1]; ring

private theorem aux_eq_lem_11054 (x y z : Γ) :
    aux_decl_989 W x z = aux_decl_989 W x y + aux_decl_989 W y z - aux_decl_989 W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold aux_decl_989
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem aux_eq_lem_8201 {δ : Γ} (hW : SubgroupStruct W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : aux_decl_989 W x y = 1) (hyz : aux_decl_989 W y z = 1) : aux_decl_989 W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [aux_eq_zero_lem_248 hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | h_step_21101
  · rw [aux_eq_zero_lem_248 hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [aux_eq_lem_6138 hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => h_step_21101 (mul_left_cancel e))
    have := aux_eq_lem_11054 (W := W) x y z
    omega

end h_step_40742

omit [Fintype V] in
private theorem aux_lem_852 (h_step_36366 : finsetDef_7) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.aux_sym_348 (d + 2))} (hφ : aux_sym_9908 φ ε ε) {n : ℕ} (hn : 0 < n) (h : AuxNs5938 (φ ^ n) ε) :
    AuxNs5938 φ ε := by
  intro w g
  have hW := h_step_36366 d
  let x : ℕ → Order.aux_sym_348 (d + 2) := fun k => aux_sym_310 ε w ((φ ^ k) g)
  have hsucc : ∀ k, (φ ^ (k + 1)) g = φ ((φ ^ k) g) := fun k => by rw [pow_succ', MulAut.mul_apply]
  have aux_sym_3753 : ∀ k, x k = 1 ↔ x 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show aux_sym_310 ε w ((φ ^ (k + 1)) g) = 1 ↔ _; rw [hsucc, (hφ.2 w _).2.1]; exact ih
  have aux_sym_5024 : ∀ k, aux_decl_989 aux_decl_501 (x (k + 1)) (x (k + 2)) = aux_decl_989 aux_decl_501 (x k) (x (k + 1)) := by
    intro k
    show aux_decl_989 aux_decl_501 (aux_sym_310 ε w ((φ ^ (k + 1)) g)) (aux_sym_310 ε w ((φ ^ (k + 1 + 1)) g)) =
      aux_decl_989 aux_decl_501 (aux_sym_310 ε w ((φ ^ k) g)) (aux_sym_310 ε w ((φ ^ (k + 1)) g))
    rw [hsucc (k + 1), hsucc k]
    exact (hφ.2 w _).2.2 _
  have hper : x n = x 0 := by
    show aux_sym_310 ε w ((φ ^ n) g) = aux_sym_310 ε w ((φ ^ 0) g)
    rw [pow_zero]; exact h w g
  by_contra aux_sym_8036
  have h1 : x 1 ≠ x 0 := by
    show aux_sym_310 ε w ((φ ^ 1) g) ≠ aux_sym_310 ε w ((φ ^ 0) g)
    rwa [pow_one, pow_zero]
  by_cases h0 : x 0 = 1
  · exact h1 (((aux_sym_3753 1).2 h0).trans h0.symm)
  have hne1 : ∀ k, x k ≠ 1 := fun k hk => h0 ((aux_sym_3753 k).1 hk)
  have hconst : ∀ k, aux_decl_989 aux_decl_501 (x k) (x (k + 1)) = aux_decl_989 aux_decl_501 (x 0) (x 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [aux_sym_5024, ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hW.unit (x 0) (x 1) (hne1 0) (hne1 1) h1.symm with hs | hs
  · have key : ∀ k, aux_decl_989 aux_decl_501 (x 0) (x (k + 1)) = 1 := by
      intro k
      induction k with
      | zero => exact hs
      | succ k ih => exact aux_eq_lem_8201 hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, aux_eq_zero_lem_248 hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, aux_decl_989 aux_decl_501 (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [aux_eq_lem_6138 hW.inv, hs]; rfl
      | succ k ih =>
        exact aux_eq_lem_8201 hW (hne1 _) (hne1 _) (hne1 0) (by rw [aux_eq_lem_6138 hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, aux_eq_zero_lem_248 hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : auxDef_1842) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.aux_sym_348 (d + 2))}
include hc

private theorem aux_lem_795 (h : aux_sym_9908 φ ε ε') : aux_sym_9908 φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem aux_lem_3749 (h : aux_sym_9908 φ ε ε') (h' : aux_sym_9908 ψ ε' ε'') : aux_sym_9908 (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem aux_iff_lem_1850 (h : aux_sym_9908 φ ε ε') (w : V) (a b : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε' w (φ a) = aux_sym_310 ε' w (φ b) ↔ aux_sym_310 ε w a = aux_sym_310 ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem aux_iff_lem_528 (h : aux_sym_9908 φ ε ε') (w : V) (g : Order.aux_sym_348 (d + 2)) :
    aux_sym_10349 ε' .univ w (φ g) ↔ aux_sym_10349 ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem aux_iff_lem_1355 (hβ : aux_sym_9908 ψ ε' ε) : AuxNs5938 (ψ * (φ * ψ⁻¹)) ε ↔ AuxNs5938 φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (aux_iff_lem_1850 hc hβ w _ _).1 this
  · intro h w x
    have := (aux_iff_lem_1850 hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def subgroupDef_31 (hc : auxDef_1842) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.aux_sym_348 (d + 2))) where
  carrier := {φ | aux_sym_9908 φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := aux_lem_3749 hc hb ha
  inv_mem' ha := aux_lem_795 hc ha

open Classical in
private def auxDef_74 (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.aux_sym_348 (d + 2)) :=
  if h : ∃ β, aux_sym_9908 β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem aux_lem_29752 {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, aux_sym_9908 β ε ε₀) :
    aux_sym_9908 (auxDef_74 ε₀ ε) ε ε₀ := by
  unfold auxDef_74
  split_ifs
  exact h.choose_spec

private theorem aux_lem_24121 (hc : auxDef_1842) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.aux_sym_348 (d + 2))}
    (h : ∃ β, aux_sym_9908 β ε ε₀) (hφ : aux_sym_9908 φ ε ε') :
    auxDef_74 ε₀ ε' * (φ * (auxDef_74 ε₀ ε)⁻¹) ∈ subgroupDef_31 hc ε₀ :=
  aux_lem_3749 hc (aux_lem_3749 hc (aux_lem_795 hc (aux_lem_29752 h)) hφ)
    (aux_lem_29752 ⟨_, aux_lem_3749 hc (aux_lem_795 hc hφ) (aux_lem_29752 h)⟩)

private abbrev auxDef_4952 (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.aux_sym_348 (d + 2) // aux_sym_310 ε v t = t ∧ aux_sym_10349 ε .univ v t}

private def auxDef_3235 (hw : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.aux_sym_348 (d + 2))
    (hg : aux_sym_10349 ε .univ v g) : auxDef_4952 ε v :=
  ⟨aux_sym_310 ε v g, aux_eq_lem_14584 hw ε v g, fun n => by rw [aux_eq_lem_14584 hw]; exact hg n⟩

private def auxDef_9596 (hw : cardDef_3) (hc : auxDef_1842) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : subgroupDef_31 hc ε) (t : auxDef_4952 ε v) : auxDef_4952 ε v :=
  auxDef_3235 hw ε v (φ.1 t.1) ((aux_iff_lem_528 hc φ.2 v t.1).2 t.2.2)

private theorem aux_eq_lem_8519 (hw : cardDef_3) (hc : auxDef_1842) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : subgroupDef_31 hc ε) (t : auxDef_4952 ε v) :
    auxDef_9596 hw hc ε v (φ * ψ) t = auxDef_9596 hw hc ε v φ (auxDef_9596 hw hc ε v ψ t) := by
  apply Subtype.ext
  show aux_sym_310 ε v ((φ.1 * ψ.1) t.1) = aux_sym_310 ε v (φ.1 (aux_sym_310 ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (aux_iff_lem_1850 hc φ.2 v _ _).2 (aux_eq_lem_14584 hw ε v _).symm

private theorem aux_eq_lem_4149 (hw : cardDef_3) (hc : auxDef_1842) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : auxDef_4952 ε v) : auxDef_9596 hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def auxDef_12321 (hw : cardDef_3) (hc : auxDef_1842) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    subgroupDef_31 hc ε →* Perm (auxDef_4952 ε v) where
  toFun φ :=
    { toFun := auxDef_9596 hw hc ε v φ
      invFun := auxDef_9596 hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← aux_eq_lem_8519, inv_mul_cancel, aux_eq_lem_4149]
      right_inv := fun t => by rw [← aux_eq_lem_8519, mul_inv_cancel, aux_eq_lem_4149] }
  map_one' := Equiv.ext fun t => aux_eq_lem_4149 hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => aux_eq_lem_8519 hw hc ε v φ ψ t

private theorem eq_of_card_lem_16 (hw : cardDef_3) {ε : Fin (d + 2) → Sym2 V} (hε : auxDef_6570 ε) {v : V}
    {c : auxDef_4952 ε v → auxDef_4952 ε v → ℝ}
    (hshift : ∀ s t t' : auxDef_4952 ε v, t'.1 = aux_sym_310 ε v ((aux_sym_160 .univ ^ Fintype.card V)⁻¹ * t.1 *
      aux_sym_160 .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : auxDef_4952 ε v) (n : ℤ) (t : auxDef_4952 ε v)
    (ht : t.1 = aux_sym_310 ε v (((aux_sym_160 .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (aux_sym_160 .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := aux_sym_160 (d := d + 2) .univ ^ Fintype.card V
  have hB : auxDef_106 ε v B = v := card_eq_lem_20 hw hε v
  let u : ℤ → auxDef_4952 ε v := fun k => auxDef_3235 hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (aux_lem_9826 hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, aux_sym_310 ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = aux_sym_310 ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = aux_sym_310 ε v (B⁻¹ * aux_sym_310 ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [aux_eq_lem_10621 hw ε hB]
    congr 1; rw [zpow_add_one]; group
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t = t₁ := Subtype.ext (by simpa [t₁.2.1] using ht)
    simp [this]
  | succ k ih =>
    have h1 := ih (u k) rfl
    have h2 := hshift s (u k) t (ht.trans (hu k))
    rw [h2, h1]; push_cast; ring
  | pred k ih =>
    have h1 := ih (u (-k)) rfl
    have h2 := hshift s t (u (-k)) (by
      have := hu (-k - 1)
      rw [sub_add_cancel] at this
      show aux_sym_310 ε v ((B ^ (-(k : ℤ)))⁻¹ * t₁.1 * B ^ (-(k : ℤ))) = _
      rw [this, ht]; rfl)
    have : c s t = c s (u (-k)) - 1 := by linarith
    rw [this, h1]; push_cast; ring

theorem aux_lem_33214 : auxDef_5030 := by
  intro aux_sym_4681 hoff h_step_38512 d V _ _ ε v h_step_8993 hopen
  have h_step_36366 := aux_sym_4681.aux_sym_10608
  have hw := aux_sym_4681.aux_sym_7177
  have hc := aux_sym_4681.aux_sym_10428
  have hres := aux_sym_4681.aux_sym_4481
  classical
  set H := subgroupDef_31 hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, h_step_11964, hshift, hinv⟩ := h_step_38512 d V ε v h_step_8993
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ AuxNs5938 φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have aux_sym_5181 : K ≤ (auxDef_12321 hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (auxDef_12321 hw hc ε v) aux_sym_5181
  let t₀ : auxDef_4952 ε v := auxDef_3235 hw ε v g₀ hg₀
  have hmem : ∀ (φ : H) j, (φ : H ⧸ K) ∈ (N j).map (QuotientGroup.mk' K) ↔ φ ∈ N j := by
    intro φ j
    refine ⟨fun ⟨ψ, hψ, he⟩ => ?_, fun h => ⟨φ, h, rfl⟩⟩
    have h1 : ψ⁻¹ * φ ∈ N j := hKN j (QuotientGroup.eq.1 he)
    simpa using (N j).mul_mem hψ h1
  refine ⟨{
    G := H ⧸ K
    N := fun j => (N j).map (QuotientGroup.mk' K)
    residual := ⟨fun j => ⟨(hN j).1.map _ (QuotientGroup.mk'_surjective K), ?_⟩, ?_⟩
    anti := fun i j hij => Subgroup.map_mono (hanti hij)
    free := ?_
    T := auxDef_4952 ε v
    act := MulAction.compHom _ ρ
    c := c
    fld_912 := h_step_11964
    aux_sym_5559 := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, aux_sym_9908 β ε₁ ε) ∧ aux_sym_9908 φ ε₁ ε₂ then
      ((⟨_, aux_lem_24121 hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, aux_sym_9908 β ε₁ ε) ∧ aux_sym_10349 ε₁ .univ v g then
      auxDef_3235 hw ε v (auxDef_74 ε ε₁ g) ((aux_iff_lem_528 hc (aux_lem_29752 h.1) v g).2 h.2) else t₀
    aux_sym_8186 := ?_ }⟩
  · have := (hN j).2
    exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  · intro g hg
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    have hφ : ¬AuxNs5938 φ.1 ε := fun hf => hg ((QuotientGroup.eq_one_iff φ).2 ((hK φ).2 hf))
    rw [hfix] at hφ
    push Not at hφ
    obtain ⟨j₀, aux_sym_1391⟩ := hφ
    exact eventually_atTop.2 ⟨j₀, fun j hj hm => aux_sym_1391 (hanti hj ((hmem φ j).1 hm))⟩
  · intro g n hn hgn
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hK] at hgn
    rw [QuotientGroup.eq_one_iff, hK]
    exact aux_lem_852 h_step_36366 φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, aux_sym_9908 β ε₂ ε := ⟨_, aux_lem_3749 hc (aux_lem_795 hc hφ) (aux_lem_29752 h₁)⟩
      have h₃ : aux_sym_9908 (ψ * φ) ε₁ ε₃ := aux_lem_3749 hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, aux_sym_9908 β ε₂ ε := ⟨_, aux_lem_3749 hc (aux_lem_795 hc hφ) (aux_lem_29752 h₁)⟩
      have hg₂ : aux_sym_10349 ε₂ .univ v (φ g) := (aux_iff_lem_528 hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show aux_sym_310 ε v ((auxDef_74 ε ε₂ * (φ * (auxDef_74 ε ε₁)⁻¹)) (aux_sym_310 ε v (auxDef_74 ε ε₁ g))) =
        aux_sym_310 ε v (auxDef_74 ε ε₂ (φ g))
      rw [(aux_iff_lem_1850 hc (aux_lem_24121 hc h₁ hφ) v _ _).2 (aux_eq_lem_14584 hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact aux_iff_lem_1355 hc (aux_lem_29752 h₁)
    · have hβ := aux_lem_29752 h₁
      set β := auxDef_74 ε ε₁
      set B := aux_sym_160 (d := d + 2) .univ ^ Fintype.card V
      have aux_sym_5406 : aux_sym_160 (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : aux_sym_10349 ε .univ v (β g) := (aux_iff_lem_528 hc hβ v g).2 hg
      have h_step_54648 : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have h_step_32469 : aux_sym_10349 ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (aux_iff_lem_528 hc hβ v _).1 (by rw [h_step_54648]; exact aux_lem_9826 hw h_step_8993 hy n)
      rw [aux_sym_5406]
      simp only [h₁, hg, h_step_32469, and_self, ↓reduceDIte]
      refine eq_of_card_lem_16 hw h_step_8993 hshift s _ n _ ?_
      show aux_sym_310 ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [h_step_54648, ← aux_eq_lem_10621 hw ε (card_eq_lem_158 hw h_step_8993 v n)]
      rfl

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
