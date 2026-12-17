module
public import Proofs.General.AuxLemmas259
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs3784
variable {E H : Type} [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H] (Θ : AuxNs3784 E H)

private theorem aux_eq_lem_1415 {l m : H} (hm : m ∈ Θ.H₀) : Θ.t l (Θ.r m) = Θ.r m := by
  obtain ⟨a, ha⟩ := Θ.const m hm
  rw [← ha, AlgEquiv.commutes]

private theorem aux_lem_12883 (l m : H) :
    ∃ c : aux_sym_7787ˣ, l ∈ Θ.H₀ → Θ.t l (Θ.r m) = algebraMap aux_sym_7787 E c * Θ.r m := by
  by_cases hl : l ∈ Θ.H₀
  · obtain ⟨a, ha⟩ := Θ.const l hl
    obtain ⟨c, hc⟩ := Θ.fld_2334 m l
    obtain ⟨c', hc'⟩ := Θ.fld_2334 l m
    have ha0 : a ≠ 0 := by rintro rfl; exact Θ.aux_sym_3787 l (by simp [← ha])
    have hc0 : c ≠ 0 := by rintro rfl; exact Θ.aux_sym_3787 (m + l) (by simp [hc])
    have h_step_51377 : c' ≠ 0 := by rintro rfl; exact Θ.aux_sym_3787 (l + m) (by simp [hc'])
    refine ⟨Units.mk0 (c' / c) (div_ne_zero h_step_51377 hc0), fun _ => ?_⟩
    rw [add_comm, hc', ← ha, AlgEquiv.commutes] at hc
    simp only [Algebra.smul_def] at hc
    have hA : algebraMap aux_sym_7787 E a ≠ 0 := (map_ne_zero _).2 ha0
    have hC : algebraMap aux_sym_7787 E c ≠ 0 := (map_ne_zero _).2 hc0
    rw [Units.val_mk0, map_div₀, div_mul_eq_mul_div, eq_div_iff hC]
    apply mul_left_cancel₀ hA
    linear_combination -hc
  · exact ⟨1, fun h => absurd h hl⟩

private def aux_sym_71 (l m : H) : aux_sym_7787ˣ := (Θ.aux_lem_12883 l m).choose

private theorem aux_sym_3009 {l : H} (hl : l ∈ Θ.H₀) (m : H) :
    Θ.t l (Θ.r m) = algebraMap aux_sym_7787 E (Θ.aux_sym_71 l m) * Θ.r m :=
  (Θ.aux_lem_12883 l m).choose_spec hl

private theorem aux_sym_9777 {l m : H} (hl : l ∈ Θ.H₀) {c : aux_sym_7787}
    (h : Θ.t l (Θ.r m) = algebraMap aux_sym_7787 E c * Θ.r m) : (Θ.aux_sym_71 l m : aux_sym_7787) = c := by
  rw [Θ.aux_sym_3009 hl] at h
  exact (algebraMap aux_sym_7787 E).injective (mul_right_cancel₀ (Θ.aux_sym_3787 m) h)

private theorem aux_iff_lem_1963 {l m : H} (hl : l ∈ Θ.H₀) :
    Θ.aux_sym_71 l m = 1 ↔ Θ.t l (Θ.r m) = Θ.r m := by
  constructor
  · intro h; rw [Θ.aux_sym_3009 hl, h, Units.val_one, map_one, one_mul]
  · intro h; exact Units.val_eq_one.1 (Θ.aux_sym_9777 hl (by rw [map_one, one_mul, h]))

private theorem aux_eq_lem_10004 {l l' : H} (hl : l ∈ Θ.H₀) (hl' : l' ∈ Θ.H₀) (m : H) :
    Θ.aux_sym_71 (l + l') m = Θ.aux_sym_71 l m * Θ.aux_sym_71 l' m := by
  refine Units.ext (Θ.aux_sym_9777 (add_mem hl hl') ?_)
  rw [Θ.aux_sym_5575, Θ.aux_sym_3009 hl', map_mul, AlgEquiv.commutes, Θ.aux_sym_3009 hl]
  simp only [Units.val_mul, map_mul]
  ring

private theorem aux_eq_lem_13876 {l : H} (hl : l ∈ Θ.H₀) (m m' : H) :
    Θ.aux_sym_71 l (m + m') = Θ.aux_sym_71 l m * Θ.aux_sym_71 l m' := by
  obtain ⟨c, hc⟩ := Θ.fld_2334 m m'
  refine Units.ext (Θ.aux_sym_9777 hl ?_)
  have hcomm : Θ.t l (Θ.t m' (Θ.r m)) = Θ.t m' (Θ.t l (Θ.r m)) := by
    rw [← Θ.aux_sym_5575, ← Θ.aux_sym_5575, add_comm]
  rw [hc, Algebra.smul_def, map_mul, map_mul, AlgEquiv.commutes, hcomm, Θ.aux_sym_3009 hl m, Θ.aux_sym_3009 hl m',
    map_mul, AlgEquiv.commutes]
  simp only [Units.val_mul, map_mul]
  ring

private theorem aux_eq_lem_4600 {l : H} (hl : l ∈ Θ.H₀) (m : H) (n : ℕ) :
    Θ.aux_sym_71 (n • l) m = Θ.aux_sym_71 l m ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Θ.aux_iff_lem_1963 Θ.H₀.zero_mem]
    have h0 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.aux_sym_5575, add_zero])
    exact h0 _
  | succ n ih => rw [succ_nsmul, Θ.aux_eq_lem_10004 (nsmul_mem hl n) hl, ih, pow_succ]

private def auxDef_160 (G : AddSubgroup H) (hG : G ≤ Θ.H₀) : AddSubgroup H where
  carrier := {m | ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m}
  zero_mem' := fun _ _ => Θ.aux_eq_lem_1415 Θ.H₀.zero_mem
  add_mem' := fun {m m'} hm hm' l hl => by
    have h1 := (Θ.aux_iff_lem_1963 (hG hl)).2 (hm l hl)
    have h2 := (Θ.aux_iff_lem_1963 (hG hl)).2 (hm' l hl)
    exact (Θ.aux_iff_lem_1963 (hG hl)).1 (by rw [Θ.aux_eq_lem_13876 (hG hl), h1, h2, one_mul])
  neg_mem' := fun {m} hm l hl => by
    have h1 := (Θ.aux_iff_lem_1963 (hG hl)).2 (hm l hl)
    have h0 : Θ.aux_sym_71 l (-m) * Θ.aux_sym_71 l m = 1 := by
      rw [← Θ.aux_eq_lem_13876 (hG hl), neg_add_cancel, Θ.aux_iff_lem_1963 (hG hl)]
      exact Θ.aux_eq_lem_1415 Θ.H₀.zero_mem
    exact (Θ.aux_iff_lem_1963 (hG hl)).1 (by rwa [h1, mul_one] at h0)

private def auxDef_253 (m : H) : Multiplicative Θ.H₀ →* aux_sym_7787ˣ :=
  MonoidHom.mk' (fun l : Multiplicative Θ.H₀ => Θ.aux_sym_71 ((Multiplicative.toAdd l : Θ.H₀) : H) m)
    (fun a b => Θ.aux_eq_lem_10004 (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 m)

private def auxDef_6266 : H →+ Additive (Multiplicative Θ.H₀ →* aux_sym_7787ˣ) :=
  AddMonoidHom.mk' (fun m => Additive.ofMul (Θ.auxDef_253 m)) fun m m' =>
    congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      Θ.aux_eq_lem_13876 (Multiplicative.toAdd l).2 m m')

private def auxDef_8568 (l : Θ.H₀) : Multiplicative H →* aux_sym_7787ˣ :=
  MonoidHom.mk' (fun m => Θ.aux_sym_71 l (Multiplicative.toAdd m)) (fun a b => Θ.aux_eq_lem_13876 l.2 _ _)

private theorem aux_iff_lem_2004 (m : H) : m ∈ Θ.auxDef_6266.ker ↔ m ∈ Θ.H₀ := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    refine Θ.right m fun l hl => (Θ.aux_iff_lem_1963 hl).1 ?_
    exact congrArg (fun f : Additive (Multiplicative Θ.H₀ →* aux_sym_7787ˣ) =>
      (Additive.toMul f) (Multiplicative.ofAdd (⟨l, hl⟩ : Θ.H₀))) h
  · intro hm
    exact congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      (Θ.aux_iff_lem_1963 (Multiplicative.toAdd l).2).2 (Θ.aux_eq_lem_1415 hm))

private theorem card_eq_lem_44 (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* aux_sym_7787ˣ) = Nat.card A := by
  haveI : NeZero (Monoid.exponent A : aux_sym_7787) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A aux_sym_7787

private theorem card_eq_lem_53 [Finite H] :
    Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ ∧ Function.Surjective Θ.auxDef_6266 := by
  have hD : Nat.card (Additive (Multiplicative Θ.H₀ →* aux_sym_7787ˣ)) = Nat.card Θ.H₀ := by
    rw [Nat.card_congr Additive.toMul, card_eq_lem_44, Nat.card_congr Multiplicative.toAdd]
  have h_step_39571 : 0 < Nat.card Θ.H₀ := Nat.card_pos
  haveI : Finite (Additive (Multiplicative Θ.H₀ →* aux_sym_7787ˣ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact h_step_39571.ne')
  have aux_sym_5181 : Θ.auxDef_6266.ker = Θ.H₀ := AddSubgroup.ext Θ.aux_iff_lem_2004
  have hH : Nat.card Θ.H₀ * Θ.H₀.index = Nat.card H := Θ.H₀.card_mul_index
  have aux_sym_10764 : Θ.H₀.index ≤ Nat.card Θ.H₀ := by
    have hk := AddSubgroup.index_ker Θ.auxDef_6266
    rw [aux_sym_5181] at hk
    rw [hk, ← hD]
    exact Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have aux_sym_8976 : Nat.card Θ.H₀ ≤ Θ.H₀.index := by
    let K : Subgroup (Multiplicative H) := AddSubgroup.toSubgroup Θ.H₀
    haveI : NeZero (Monoid.exponent (Multiplicative H) : aux_sym_7787) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    haveI : Finite (Multiplicative H →* aux_sym_7787ˣ) := Nat.finite_of_card_ne_zero (by
      rw [card_eq_lem_44]; exact Nat.card_pos.ne')
    have hK : Nat.card (MonoidHom.domRestrictHom K aux_sym_7787ˣ).ker = Θ.H₀.index := by
      rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    have hmem : ∀ l : Θ.H₀, Θ.auxDef_8568 l ∈ (MonoidHom.domRestrictHom K aux_sym_7787ˣ).ker := fun l =>
      MonoidHom.mem_ker.2 (MonoidHom.ext fun x =>
        (Θ.aux_iff_lem_1963 l.2).2 (Θ.aux_eq_lem_1415 x.2))
    have hinj : Function.Injective fun l : Θ.H₀ =>
        (⟨Θ.auxDef_8568 l, hmem l⟩ : (MonoidHom.domRestrictHom K aux_sym_7787ˣ).ker) := by
      intro l l' h
      have h' : ∀ m, Θ.aux_sym_71 l m = Θ.aux_sym_71 l' m := fun m =>
        DFunLike.congr_fun (congrArg Subtype.val h) (Multiplicative.ofAdd m)
      have hd : (l : H) - l' ∈ Θ.H₀ := sub_mem l.2 l'.2
      refine Subtype.ext (sub_eq_zero.1 (Θ.left _ hd fun m => (Θ.aux_iff_lem_1963 hd).1 ?_))
      have := Θ.aux_eq_lem_10004 hd l'.2 m
      rw [sub_add_cancel, h' m] at this
      exact mul_eq_right.1 this.symm
    rw [← hK]
    exact Nat.card_le_card_of_injective _ hinj
  have hidx : Θ.H₀.index = Nat.card Θ.H₀ := le_antisymm aux_sym_10764 aux_sym_8976
  have hcard : Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by rw [← hH, hidx]
  refine ⟨hcard, AddMonoidHom.surjective_of_card_ker_le_div _ ?_⟩
  rw [aux_sym_5181, hcard, hD, Nat.mul_div_cancel _ h_step_39571]

private theorem card_eq_lem_112 {G K : AddSubgroup H} (h : G ≤ K) :
    Nat.card G * G.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
  exact (G.addSubgroupOf K).card_mul_index

private theorem card_eq_lem_200 [Finite H] {G G' : AddSubgroup H} (h : Θ.auxDef_5329 G G') :
    Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G := by
  obtain ⟨hsq, hsurj⟩ := Θ.card_eq_lem_53
  let aux_sym_2902 : Subgroup (Multiplicative Θ.H₀) := AddSubgroup.toSubgroup (G.addSubgroupOf Θ.H₀)
  haveI : NeZero (Monoid.exponent (Multiplicative Θ.H₀) : aux_sym_7787) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Multiplicative Θ.H₀ →* aux_sym_7787ˣ) := Nat.finite_of_card_ne_zero (by
    rw [card_eq_lem_44]; exact Nat.card_pos.ne')
  let S := (MonoidHom.domRestrictHom aux_sym_2902 aux_sym_7787ˣ).ker
  have hG' : G' = (Subgroup.toAddSubgroup S).comap Θ.auxDef_6266 := by
    ext m
    rw [h.2 m, AddSubgroup.mem_comap, Additive.mem_toAddSubgroup, MonoidHom.mem_ker]
    constructor
    · intro hm
      exact MonoidHom.ext fun x => (Θ.aux_iff_lem_1963 (Multiplicative.toAdd (x : Multiplicative Θ.H₀)).2).2
        (hm _ x.2)
    · intro hm l hl
      exact (Θ.aux_iff_lem_1963 (h.1 hl)).1
        (DFunLike.congr_fun hm ⟨Multiplicative.ofAdd ⟨l, h.1 hl⟩, hl⟩)
  have hS : Nat.card S = G.relIndex Θ.H₀ := by
    rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    rfl
  have e₁ : G.relIndex Θ.H₀ * S.index = Nat.card Θ.H₀ := by
    rw [← hS, S.card_mul_index, card_eq_lem_44, Nat.card_congr Multiplicative.toAdd]
  have e₂ : Nat.card G' * S.index = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by
    rw [← hsq, ← G'.card_mul_index, hG', AddSubgroup.index_comap_of_surjective _ hsurj,
      Subgroup.index_toAddSubgroup]
  have e₃ := card_eq_lem_112 h.1
  have hj : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at e₁; exact Nat.card_pos.ne' e₁.symm
  apply Nat.eq_of_mul_eq_mul_right hj
  rw [e₂]
  nth_rw 1 [← e₃]
  rw [← e₁]
  ring

public theorem aux_lem_19768 : auxDef_11986 := by
  intro E H _ _ _ _ Θ
  refine ⟨fun G hG => ⟨Θ.auxDef_160 G hG, hG, fun m => Iff.rfl⟩,
    ⟨le_rfl, fun m => ⟨fun hm l _ => Θ.aux_eq_lem_1415 hm, Θ.right m⟩⟩,
    fun G G' h => ⟨fun m hm => (h.2 m).2 fun l _ => Θ.aux_eq_lem_1415 hm, Θ.card_eq_lem_200 h⟩, ?_⟩
  intro G₀ G₁ G₀' aux_sym_3778 l hG₀ hG₁ hle hl hidx
  have hsub : aux_sym_3778 ≤ G₀' := fun m hm => (hG₀.2 m).2 fun a ha => (hG₁.2 m).1 hm a (hle ha)
  have h_step_3316 : aux_sym_3778.relIndex G₀' = l := by
    have c₀ := Θ.card_eq_lem_200 hG₀
    have c₁ := Θ.card_eq_lem_200 hG₁
    have e₁ := AddSubgroup.relIndex_mul_relIndex G₀ G₁ Θ.H₀ hle hG₁.1
    have e₂ := card_eq_lem_112 hle
    have e₃ := card_eq_lem_112 hsub
    have hpos : 0 < Nat.card aux_sym_3778 := Nat.card_pos
    rw [hidx] at e₁ e₂
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e₃, c₀, c₁, ← e₁, ← e₂]
    ring
  refine ⟨hsub, h_step_3316, ?_⟩
  have hnle : ¬ G₀' ≤ aux_sym_3778 := fun h' =>
    hl.one_lt.ne' (by rw [← h_step_3316]; exact AddSubgroup.relIndex_eq_one.2 h')
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.not_le_iff_exists.1 hnle
  have aux_sym_8036 : ¬ ∀ a ∈ G₁, Θ.t a (Θ.r b) = Θ.r b := fun h' => hb₁ ((hG₁.2 b).2 h')
  push_neg at aux_sym_8036
  obtain ⟨a, ha, hab⟩ := aux_sym_8036
  have h_step_52633 : a ∈ Θ.H₀ := hG₁.1 ha
  refine ⟨a, ha, b, hb₀, Θ.aux_sym_71 a b, ?_, by rw [Algebra.smul_def]; exact Θ.aux_sym_3009 h_step_52633 b⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  haveI := Fact.mk hl
  refine orderOf_eq_prime ?_ fun h1 => hab ((Θ.aux_iff_lem_1963 h_step_52633).1 h1)
  have hmem : l • a ∈ G₀ := by
    have hi : (G₀.addSubgroupOf G₁).index = l := hidx
    have := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf G₁) ⟨a, ha⟩
    rw [hi] at this
    simpa using AddSubgroup.mem_addSubgroupOf.1 this
  rw [← Θ.aux_eq_lem_4600 h_step_52633]
  exact (Θ.aux_iff_lem_1963 (nsmul_mem h_step_52633 l)).2 ((hG₀.2 b).1 hb₀ _ hmem)

end AuxNs3784
end aux_sym_5167.aux_sym_6953.Dual
