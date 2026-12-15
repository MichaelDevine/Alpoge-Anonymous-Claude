module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace CoreArithmeticNs2220
variable {E H : Type} [Field E] [Algebra ArtinGaloisStruct462 E] [AddCommGroup H] (Θ : CoreArithmeticNs2220 E H)

private theorem core_arithmetic_eq_lem_2008 {l m : H} (hm : m ∈ Θ.H₀) : Θ.t l (Θ.r m) = Θ.r m := by
  obtain ⟨a, ha⟩ := Θ.const m hm
  rw [← ha, AlgEquiv.commutes]

private theorem core_arithmetic_iff_of_inj_lem_6 (l m : H) :
    ∃ c : ArtinGaloisStruct462ˣ, l ∈ Θ.H₀ → Θ.t l (Θ.r m) = algebraMap ArtinGaloisStruct462 E c * Θ.r m := by
  by_cases hl : l ∈ Θ.H₀
  · obtain ⟨a, ha⟩ := Θ.const l hl
    obtain ⟨c, hc⟩ := Θ.prop_fld_1844 m l
    obtain ⟨c', hc'⟩ := Θ.prop_fld_1844 l m
    have ha0 : a ≠ 0 := by rintro rfl; exact Θ.artin_galois_exists_lem_342 l (by simp [← ha])
    have hc0 : c ≠ 0 := by rintro rfl; exact Θ.artin_galois_exists_lem_342 (m + l) (by simp [hc])
    have h_poly_hyp_90 : c' ≠ 0 := by rintro rfl; exact Θ.artin_galois_exists_lem_342 (l + m) (by simp [hc'])
    refine ⟨Units.mk0 (c' / c) (div_ne_zero h_poly_hyp_90 hc0), fun _ => ?_⟩
    rw [add_comm, hc', ← ha, AlgEquiv.commutes] at hc
    simp only [Algebra.smul_def] at hc
    have hA : algebraMap ArtinGaloisStruct462 E a ≠ 0 := (map_ne_zero _).2 ha0
    have hC : algebraMap ArtinGaloisStruct462 E c ≠ 0 := (map_ne_zero _).2 hc0
    rw [Units.val_mk0, map_div₀, div_mul_eq_mul_div, eq_div_iff hC]
    apply mul_left_cancel₀ hA
    linear_combination -hc
  · exact ⟨1, fun h => absurd h hl⟩

private def derivDef_2 (l m : H) : ArtinGaloisStruct462ˣ := (Θ.core_arithmetic_iff_of_inj_lem_6 l m).choose

private theorem core_arithmetic_eq_lem_6702 {l : H} (hl : l ∈ Θ.H₀) (m : H) :
    Θ.t l (Θ.r m) = algebraMap ArtinGaloisStruct462 E (Θ.derivDef_2 l m) * Θ.r m :=
  (Θ.core_arithmetic_iff_of_inj_lem_6 l m).choose_spec hl

private theorem core_arithmetic_eq_lem_22800 {l m : H} (hl : l ∈ Θ.H₀) {c : ArtinGaloisStruct462}
    (h : Θ.t l (Θ.r m) = algebraMap ArtinGaloisStruct462 E c * Θ.r m) : (Θ.derivDef_2 l m : ArtinGaloisStruct462) = c := by
  rw [Θ.core_arithmetic_eq_lem_6702 hl] at h
  exact (algebraMap ArtinGaloisStruct462 E).injective (mul_right_cancel₀ (Θ.artin_galois_exists_lem_342 m) h)

private theorem core_arithmetic_iff_lem_980 {l m : H} (hl : l ∈ Θ.H₀) :
    Θ.derivDef_2 l m = 1 ↔ Θ.t l (Θ.r m) = Θ.r m := by
  constructor
  · intro h; rw [Θ.core_arithmetic_eq_lem_6702 hl, h, Units.val_one, map_one, one_mul]
  · intro h; exact Units.val_eq_one.1 (Θ.core_arithmetic_eq_lem_22800 hl (by rw [map_one, one_mul, h]))

private theorem core_arithmetic_eq_lem_15488 {l l' : H} (hl : l ∈ Θ.H₀) (hl' : l' ∈ Θ.H₀) (m : H) :
    Θ.derivDef_2 (l + l') m = Θ.derivDef_2 l m * Θ.derivDef_2 l' m := by
  refine Units.ext (Θ.core_arithmetic_eq_lem_22800 (add_mem hl hl') ?_)
  rw [Θ.combinatorics_graph_eq_lem_3012, Θ.core_arithmetic_eq_lem_6702 hl', map_mul, AlgEquiv.commutes, Θ.core_arithmetic_eq_lem_6702 hl]
  simp only [Units.val_mul, map_mul]
  ring

private theorem core_arithmetic_eq_lem_21564 {l : H} (hl : l ∈ Θ.H₀) (m m' : H) :
    Θ.derivDef_2 l (m + m') = Θ.derivDef_2 l m * Θ.derivDef_2 l m' := by
  obtain ⟨c, hc⟩ := Θ.prop_fld_1844 m m'
  refine Units.ext (Θ.core_arithmetic_eq_lem_22800 hl ?_)
  have hcomm : Θ.t l (Θ.t m' (Θ.r m)) = Θ.t m' (Θ.t l (Θ.r m)) := by
    rw [← Θ.combinatorics_graph_eq_lem_3012, ← Θ.combinatorics_graph_eq_lem_3012, add_comm]
  rw [hc, Algebra.smul_def, map_mul, map_mul, AlgEquiv.commutes, hcomm, Θ.core_arithmetic_eq_lem_6702 hl m, Θ.core_arithmetic_eq_lem_6702 hl m',
    map_mul, AlgEquiv.commutes]
  simp only [Units.val_mul, map_mul]
  ring

private theorem core_arithmetic_eq_lem_7060 {l : H} (hl : l ∈ Θ.H₀) (m : H) (n : ℕ) :
    Θ.derivDef_2 (n • l) m = Θ.derivDef_2 l m ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Θ.core_arithmetic_iff_lem_980 Θ.H₀.zero_mem]
    have h0 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.combinatorics_graph_eq_lem_3012, add_zero])
    exact h0 _
  | succ n ih => rw [succ_nsmul, Θ.core_arithmetic_eq_lem_15488 (nsmul_mem hl n) hl, ih, pow_succ]

private def coreArithmeticDef_54 (G : AddSubgroup H) (hG : G ≤ Θ.H₀) : AddSubgroup H where
  carrier := {m | ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m}
  zero_mem' := fun _ _ => Θ.core_arithmetic_eq_lem_2008 Θ.H₀.zero_mem
  add_mem' := fun {m m'} hm hm' l hl => by
    have h1 := (Θ.core_arithmetic_iff_lem_980 (hG hl)).2 (hm l hl)
    have h2 := (Θ.core_arithmetic_iff_lem_980 (hG hl)).2 (hm' l hl)
    exact (Θ.core_arithmetic_iff_lem_980 (hG hl)).1 (by rw [Θ.core_arithmetic_eq_lem_21564 (hG hl), h1, h2, one_mul])
  neg_mem' := fun {m} hm l hl => by
    have h1 := (Θ.core_arithmetic_iff_lem_980 (hG hl)).2 (hm l hl)
    have h0 : Θ.derivDef_2 l (-m) * Θ.derivDef_2 l m = 1 := by
      rw [← Θ.core_arithmetic_eq_lem_21564 (hG hl), neg_add_cancel, Θ.core_arithmetic_iff_lem_980 (hG hl)]
      exact Θ.core_arithmetic_eq_lem_2008 Θ.H₀.zero_mem
    exact (Θ.core_arithmetic_iff_lem_980 (hG hl)).1 (by rwa [h1, mul_one] at h0)

private def wittProdDef (m : H) : Multiplicative Θ.H₀ →* ArtinGaloisStruct462ˣ :=
  MonoidHom.mk' (fun l : Multiplicative Θ.H₀ => Θ.derivDef_2 ((Multiplicative.toAdd l : Θ.H₀) : H) m)
    (fun a b => Θ.core_arithmetic_eq_lem_15488 (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 m)

private def coreArithmeticDef_1320 : H →+ Additive (Multiplicative Θ.H₀ →* ArtinGaloisStruct462ˣ) :=
  AddMonoidHom.mk' (fun m => Additive.ofMul (Θ.wittProdDef m)) fun m m' =>
    congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      Θ.core_arithmetic_eq_lem_21564 (Multiplicative.toAdd l).2 m m')

private def IsCoreArithmeticIffPred64 (l : Θ.H₀) : Multiplicative H →* ArtinGaloisStruct462ˣ :=
  MonoidHom.mk' (fun m => Θ.derivDef_2 l (Multiplicative.toAdd m)) (fun a b => Θ.core_arithmetic_eq_lem_21564 l.2 _ _)

private theorem core_arithmetic_iff_lem_1012 (m : H) : m ∈ Θ.coreArithmeticDef_1320.ker ↔ m ∈ Θ.H₀ := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    refine Θ.right m fun l hl => (Θ.core_arithmetic_iff_lem_980 hl).1 ?_
    exact congrArg (fun f : Additive (Multiplicative Θ.H₀ →* ArtinGaloisStruct462ˣ) =>
      (Additive.toMul f) (Multiplicative.ofAdd (⟨l, hl⟩ : Θ.H₀))) h
  · intro hm
    exact congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      (Θ.core_arithmetic_iff_lem_980 (Multiplicative.toAdd l).2).2 (Θ.core_arithmetic_eq_lem_2008 hm))

private theorem card_eq_lem_170 (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* ArtinGaloisStruct462ˣ) = Nat.card A := by
  haveI : NeZero (Monoid.exponent A : ArtinGaloisStruct462) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ArtinGaloisStruct462

private theorem surj_card_eq_lem [Finite H] :
    Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ ∧ Function.Surjective Θ.coreArithmeticDef_1320 := by
  have hD : Nat.card (Additive (Multiplicative Θ.H₀ →* ArtinGaloisStruct462ˣ)) = Nat.card Θ.H₀ := by
    rw [Nat.card_congr Additive.toMul, card_eq_lem_170, Nat.card_congr Multiplicative.toAdd]
  have h_card_lt_hyp_24 : 0 < Nat.card Θ.H₀ := Nat.card_pos
  haveI : Finite (Additive (Multiplicative Θ.H₀ →* ArtinGaloisStruct462ˣ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact h_card_lt_hyp_24.ne')
  have det_exists_lem_30 : Θ.coreArithmeticDef_1320.ker = Θ.H₀ := AddSubgroup.ext Θ.core_arithmetic_iff_lem_1012
  have hH : Nat.card Θ.H₀ * Θ.H₀.index = Nat.card H := Θ.H₀.card_mul_index
  have mvpoly_poly_ideal_exists_lem_42 : Θ.H₀.index ≤ Nat.card Θ.H₀ := by
    have hk := AddSubgroup.index_ker Θ.coreArithmeticDef_1320
    rw [det_exists_lem_30] at hk
    rw [hk, ← hD]
    exact Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Nat.card Θ.H₀ ≤ Θ.H₀.index := by
    let K : Subgroup (Multiplicative H) := AddSubgroup.toSubgroup Θ.H₀
    haveI : NeZero (Monoid.exponent (Multiplicative H) : ArtinGaloisStruct462) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    haveI : Finite (Multiplicative H →* ArtinGaloisStruct462ˣ) := Nat.finite_of_card_ne_zero (by
      rw [card_eq_lem_170]; exact Nat.card_pos.ne')
    have hK : Nat.card (MonoidHom.domRestrictHom K ArtinGaloisStruct462ˣ).ker = Θ.H₀.index := by
      rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    have hmem : ∀ l : Θ.H₀, Θ.IsCoreArithmeticIffPred64 l ∈ (MonoidHom.domRestrictHom K ArtinGaloisStruct462ˣ).ker := fun l =>
      MonoidHom.mem_ker.2 (MonoidHom.ext fun x =>
        (Θ.core_arithmetic_iff_lem_980 l.2).2 (Θ.core_arithmetic_eq_lem_2008 x.2))
    have hinj : Function.Injective fun l : Θ.H₀ =>
        (⟨Θ.IsCoreArithmeticIffPred64 l, hmem l⟩ : (MonoidHom.domRestrictHom K ArtinGaloisStruct462ˣ).ker) := by
      intro l l' h
      have h' : ∀ m, Θ.derivDef_2 l m = Θ.derivDef_2 l' m := fun m =>
        DFunLike.congr_fun (congrArg Subtype.val h) (Multiplicative.ofAdd m)
      have hd : (l : H) - l' ∈ Θ.H₀ := sub_mem l.2 l'.2
      refine Subtype.ext (sub_eq_zero.1 (Θ.left _ hd fun m => (Θ.core_arithmetic_iff_lem_980 hd).1 ?_))
      have := Θ.core_arithmetic_eq_lem_15488 hd l'.2 m
      rw [sub_add_cancel, h' m] at this
      exact mul_eq_right.1 this.symm
    rw [← hK]
    exact Nat.card_le_card_of_injective _ hinj
  have hidx : Θ.H₀.index = Nat.card Θ.H₀ := le_antisymm mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
  have hcard : Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by rw [← hH, hidx]
  refine ⟨hcard, AddMonoidHom.surjective_of_card_ker_le_div _ ?_⟩
  rw [det_exists_lem_30, hcard, hD, Nat.mul_div_cancel _ h_card_lt_hyp_24]

private theorem card_eq_lem_388 {G K : AddSubgroup H} (h : G ≤ K) :
    Nat.card G * G.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
  exact (G.addSubgroupOf K).card_mul_index

private theorem card_eq_lem_642 [Finite H] {G G' : AddSubgroup H} (h : Θ.IsArtinGaloisIffPred54 G G') :
    Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G := by
  obtain ⟨hsq, hsurj⟩ := Θ.surj_card_eq_lem
  let MatrixLinearNs806 : Subgroup (Multiplicative Θ.H₀) := AddSubgroup.toSubgroup (G.addSubgroupOf Θ.H₀)
  haveI : NeZero (Monoid.exponent (Multiplicative Θ.H₀) : ArtinGaloisStruct462) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Multiplicative Θ.H₀ →* ArtinGaloisStruct462ˣ) := Nat.finite_of_card_ne_zero (by
    rw [card_eq_lem_170]; exact Nat.card_pos.ne')
  let S := (MonoidHom.domRestrictHom MatrixLinearNs806 ArtinGaloisStruct462ˣ).ker
  have hG' : G' = (Subgroup.toAddSubgroup S).comap Θ.coreArithmeticDef_1320 := by
    ext m
    rw [h.2 m, AddSubgroup.mem_comap, Additive.mem_toAddSubgroup, MonoidHom.mem_ker]
    constructor
    · intro hm
      exact MonoidHom.ext fun x => (Θ.core_arithmetic_iff_lem_980 (Multiplicative.toAdd (x : Multiplicative Θ.H₀)).2).2
        (hm _ x.2)
    · intro hm l hl
      exact (Θ.core_arithmetic_iff_lem_980 (h.1 hl)).1
        (DFunLike.congr_fun hm ⟨Multiplicative.ofAdd ⟨l, h.1 hl⟩, hl⟩)
  have hS : Nat.card S = G.relIndex Θ.H₀ := by
    rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    rfl
  have e₁ : G.relIndex Θ.H₀ * S.index = Nat.card Θ.H₀ := by
    rw [← hS, S.card_mul_index, card_eq_lem_170, Nat.card_congr Multiplicative.toAdd]
  have e₂ : Nat.card G' * S.index = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by
    rw [← hsq, ← G'.card_mul_index, hG', AddSubgroup.index_comap_of_surjective _ hsurj,
      Subgroup.index_toAddSubgroup]
  have e₃ := card_eq_lem_388 h.1
  have hj : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at e₁; exact Nat.card_pos.ne' e₁.symm
  apply Nat.eq_of_mul_eq_mul_right hj
  rw [e₂]
  nth_rw 1 [← e₃]
  rw [← e₁]
  ring

public theorem core_arithmetic_le_lem_4098 : IsCoreArithmeticEqPred2544 := by
  intro E H _ _ _ _ Θ
  refine ⟨fun G hG => ⟨Θ.coreArithmeticDef_54 G hG, hG, fun m => Iff.rfl⟩,
    ⟨le_rfl, fun m => ⟨fun hm l _ => Θ.core_arithmetic_eq_lem_2008 hm, Θ.right m⟩⟩,
    fun G G' h => ⟨fun m hm => (h.2 m).2 fun l _ => Θ.core_arithmetic_eq_lem_2008 hm, Θ.card_eq_lem_642 h⟩, ?_⟩
  intro G₀ G₁ G₀' val_fld_2232 l hG₀ hG₁ hle hl hidx
  have hsub : val_fld_2232 ≤ G₀' := fun m hm => (hG₀.2 m).2 fun a ha => (hG₁.2 m).1 hm a (hle ha)
  have h_step_hyp_3770 : val_fld_2232.relIndex G₀' = l := by
    have c₀ := Θ.card_eq_lem_642 hG₀
    have c₁ := Θ.card_eq_lem_642 hG₁
    have e₁ := AddSubgroup.relIndex_mul_relIndex G₀ G₁ Θ.H₀ hle hG₁.1
    have e₂ := card_eq_lem_388 hle
    have e₃ := card_eq_lem_388 hsub
    have hpos : 0 < Nat.card val_fld_2232 := Nat.card_pos
    rw [hidx] at e₁ e₂
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e₃, c₀, c₁, ← e₁, ← e₂]
    ring
  refine ⟨hsub, h_step_hyp_3770, ?_⟩
  have hnle : ¬ G₀' ≤ val_fld_2232 := fun h' =>
    hl.one_lt.ne' (by rw [← h_step_hyp_3770]; exact AddSubgroup.relIndex_eq_one.2 h')
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.not_le_iff_exists.1 hnle
  have coeff_ne_zero_of_val_lem : ¬ ∀ a ∈ G₁, Θ.t a (Θ.r b) = Θ.r b := fun h' => hb₁ ((hG₁.2 b).2 h')
  push_neg at coeff_ne_zero_of_val_lem
  obtain ⟨a, ha, hab⟩ := coeff_ne_zero_of_val_lem
  have h_mem_hyp_4096 : a ∈ Θ.H₀ := hG₁.1 ha
  refine ⟨a, ha, b, hb₀, Θ.derivDef_2 a b, ?_, by rw [Algebra.smul_def]; exact Θ.core_arithmetic_eq_lem_6702 h_mem_hyp_4096 b⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  haveI := Fact.mk hl
  refine orderOf_eq_prime ?_ fun h1 => hab ((Θ.core_arithmetic_iff_lem_980 h_mem_hyp_4096).1 h1)
  have hmem : l • a ∈ G₀ := by
    have hi : (G₀.addSubgroupOf G₁).index = l := hidx
    have := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf G₁) ⟨a, ha⟩
    rw [hi] at this
    simpa using AddSubgroup.mem_addSubgroupOf.1 this
  rw [← Θ.core_arithmetic_eq_lem_7060 h_mem_hyp_4096]
  exact (Θ.core_arithmetic_iff_lem_980 (nsmul_mem h_mem_hyp_4096 l)).2 ((hG₀.2 b).1 hb₀ _ hmem)

end CoreArithmeticNs2220
end Arithmetic2.AbelianHeights.Dual
