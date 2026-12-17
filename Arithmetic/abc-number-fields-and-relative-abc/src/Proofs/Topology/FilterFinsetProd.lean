module

public import Proofs.Topology.FilterLogFinsetEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def aux_sym_6542 (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem aux_eq_lem_5811 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : aux_sym_6542 p₀ y v = p := by
  rw [aux_sym_6542, h]; rfl

open Classical in
theorem prod_eq_lem_61 (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumProdDef_15 y φ S = aux_decl_539 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem aux_lem_15893 (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : auxDef_4831 y φ)
    (S : (∀ v, X v) → ℚ) :
    aux_sym_7606 (AuxStruct302.auxDef_12120 B (sumProdDef_15 y φ S)) (Sum.inl ∘ aux_sym_6542 p₀ y) (AuxStruct302.auxDef_12120 B S) y := by
  classical
  rw [prod_eq_lem_61]
  refine aux_sym_7606.aux_lem_10534 (T := AuxStruct302.auxDef_12120 B S) (Loc.mul (Loc.aux_decl_100 _ fun v _ => AuxNs3781.aux_decl_367 (p := y v) ?_)
    (Loc.aux_decl_100 _ fun j _ => AuxNs3781.aux_decl_367 (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine aux_lem_8135 (imp_congr_right fun aux_sym_6589 => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 aux_sym_6589
  rw [hb v rfl, ha v (by rw [Function.comp, aux_eq_lem_5811 p₀ hp, hp])]

theorem aux_eq_lem_15822 (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', auxDef_4831 y φ ∧ Loc y' (aux_sym_6542 p₀ y) K' ∧ ∀ S, aux_decl_539 K S = aux_decl_539 K' (sumProdDef_15 y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.finset_prod_eq_lem (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.aux_decl_100 _ fun p _ => AuxNs3781.aux_decl_367 (p := p) fun a a' b b' ha hb => ?_)
      (Loc.aux_decl_100 _ fun v _ => AuxNs3781.aux_decl_367 (p := aux_sym_6542 p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v aux_sym_6589 => ha v (Sum.inl_injective aux_sym_6589)) fun v aux_sym_6589 => hb v (aux_eq_lem_5811 p₀ aux_sym_6589)
  simp only [aux_decl_539, sumProdDef_15, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v aux_sym_6589 => (ite_eq_left aux_sym_6589).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun aux_sym_6589 => ite_eq_right aux_sym_6589, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v aux_sym_6589 => by simp [aux_sym_6589]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v aux_sym_6589 => absurd aux_sym_6589 Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => aux_sym_6589 (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => aux_sym_6589 (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem aux_ne_zero_lem_997 (F : AuxStruct18 P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : AuxStruct302 B Z W V X}
    {y : V → P₀ ⊕ J} (h : aux_sym_7606 (AuxStruct302.auxDef_12120 B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, auxDef_4831 y φ ∧ sumProdDef_15 y φ (T.aux_decl_17 u θ) ≠ 0 ∧
      F.val (aux_sym_2072 R y') ≤ F.val (aux_sym_2072 (sumProdDef_15 y φ (T.aux_decl_17 u θ)) (aux_sym_6542 p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := aux_iff_lem_484.1 (h.aux_sym_356 (aux_iff_lem_1009.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (aux_iff_lem_1009.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := aux_eq_lem_15822 p₀ hK a₀ x₀
  rw [aux_eq_lem_11944] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (aux_sym_2072 R y')) hR).trans_le (aux_le_lem_177 F hK' _)⟩
  rw [hR]
  exact (congrArg (aux_decl_539 K') hz).trans (aux_eq_zero_lem_1984 _)

theorem aux_lem_759 {aux_sym_4131 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, aux_sym_10363 X' X p) → ℚ}
    (hφ : auxDef_4831 (Sum.elim (Sum.inl ∘ aux_sym_4131) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumProdDef_15 (Sum.elim (Sum.inl ∘ aux_sym_4131) y) φ (aux_decl_828 U S) = aux_decl_828 U (sumProdDef_15 y (fun j x => φ j (aux_sym_229 a₀ x)) S) := by
  classical
  funext x
  simp only [sumProdDef_15, aux_decl_828, sum_eq_lem_844, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (aux_sym_229 (fun v => x (.inl v)) b) = φ j (aux_sym_229 a₀ b) := fun j => hφ j _ _ fun v aux_sym_6589 => by
      rcases v with v | v
      exacts [absurd aux_sym_6589 Sum.inl_ne_inr, rfl]
    simp only [e, aux_eq_lem_3366, aux_eq_lem_7849, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem aux_eq_lem_3941 (F : AuxStruct18 P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (aux_sym_2072 (aux_decl_828 S T) (Sum.elim y y')) = F.val (aux_sym_2072 S y) + F.val (aux_sym_2072 T y') :=
  F.aux_lem_333 (W := aux_sym_10363 X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem aux_ne_zero_lem_942 (F : AuxStruct18 P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {aux_sym_4131 : V' → P₀}
    {T : AuxStruct302 B Z W V X} {y : V → P₀ ⊕ J}
    (h : aux_sym_7606 (AuxStruct302.auxDef_12120 B R) (Sum.inl ∘ yR) (auxDef_9584 (AuxStruct302.auxDef_12120 B U) T) (Sum.elim (Sum.inl ∘ aux_sym_4131) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ aux_sym_7606 (AuxStruct302.auxDef_12120 B R') (Sum.inl ∘ aux_sym_6542 p₀ y) T y ∧
      F.val (aux_sym_2072 R yR) ≤ F.val (aux_sym_2072 U aux_sym_4131) + F.val (aux_sym_2072 R' (aux_sym_6542 p₀ y)) := by
  have h' : aux_sym_7606 (auxDef_9584 (AuxStruct302.auxDef_12120 B U) T) (Sum.elim (Sum.inl ∘ aux_sym_4131) y)
      (fun z w => aux_decl_828 U (T z w) : AuxStruct302 B Z W _ _) (Sum.elim (Sum.inl ∘ aux_sym_4131) y) :=
    aux_sym_7606.aux_sym_724 (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, aux_sym_8036, hle⟩ := aux_ne_zero_lem_997 F p₀ (h.trans h') h0
  have hc : AuxStruct302.aux_decl_17 (fun z w => aux_decl_828 U (T z w) : AuxStruct302 B Z W _ _) u θ = aux_decl_828 U (T.aux_decl_17 u θ) := by
    funext x
    simp only [AuxStruct302.aux_decl_17, aux_decl_828, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 aux_sym_8036
  rw [hc, aux_lem_759 hφ fun v => x₀ (.inl v)] at aux_sym_8036 hle
  have hU : U ≠ 0 := fun hz => aux_sym_8036 (by funext x; simp [aux_decl_828, hz])
  have hR' : sumProdDef_15 y (fun j x => φ j (aux_sym_229 (fun v => x₀ (.inl v)) x)) (T.aux_decl_17 u θ) ≠ 0 :=
    fun hz => aux_sym_8036 (by funext x; simp [aux_decl_828, hz])
  refine ⟨_, hR', (aux_lem_15893 p₀ (fun j x x' H => hφ j _ _ fun v aux_sym_6589 => ?_) _).trans (aux_sym_7606.aux_decl_17 u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v aux_sym_6589]
  · rw [← aux_eq_lem_3941 F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (aux_sym_2072 _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end aux_sym_4249.AuxNs65.AuxNs6390
