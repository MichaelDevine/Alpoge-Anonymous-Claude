module

public import Proofs.Topology.FilterLogFinsetEq4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def aux_sym_6542 (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem aux_eq_lem_5811 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) :
    aux_sym_6542 p₀ y v = p := by
  simp [aux_sym_6542, h]

open Classical in
theorem prod_eq_lem_61 (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumProdDef_15 y φ S =
      aux_decl_539 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  simp only [sumProdDef_15, aux_decl_539, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs <;> simp

theorem aux_lem_15893 (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : auxDef_4831 y φ)
    (S : (∀ v, X v) → ℚ) :
    aux_sym_7606 (AuxStruct302.auxDef_12120 B (sumProdDef_15 y φ S)) (Sum.inl ∘ aux_sym_6542 p₀ y) (AuxStruct302.auxDef_12120 B S) y := by
  classical
  rw [prod_eq_lem_61]
  refine aux_sym_7606.aux_lem_10534 (T := AuxStruct302.auxDef_12120 B S) (Loc.mul (Loc.aux_decl_100 univ fun v _ =>
    AuxNs3781.aux_decl_367 (p := y v) fun a a' b b' ha hb => ?_) (Loc.aux_decl_100 univ fun j _ =>
    AuxNs3781.aux_decl_367 (p := .inr j) fun _ _ b b' _ => hφ j b b'))
  rcases aux_sym_6589 : y v with p | j
  · simp [aux_sym_6589, ha v (by simp [aux_sym_6542, aux_sym_6589]), hb v rfl]
  · simp [aux_sym_6589]

theorem aux_eq_lem_15822 (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', auxDef_4831 y φ ∧ Loc y' (aux_sym_6542 p₀ y) K' ∧ ∀ S, aux_decl_539 K S = aux_decl_539 K' (sumProdDef_15 y φ S) := by
  classical
  obtain ⟨s, k, aux_sym_1270, hk, hK'⟩ := hK.finset_prod_eq_lem (univ.image Sum.inr)
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    if ∀ v, (y v).isRight → b v = x₀ v then 1 else 0, fun j b b' => hk _ a₀ a₀ b b' fun _ _ => rfl,
    Loc.mul (Loc.aux_decl_100 _ fun p _ => AuxNs3781.aux_decl_367 (p := p) fun a a' b b' ha hb =>
      hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v aux_sym_6589 => hb v (aux_eq_lem_5811 p₀ aux_sym_6589))
    (AuxNs3781.aux_decl_367 (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
      imp_congr_right fun aux_sym_6589 => by
        obtain ⟨j, hj⟩ := Sum.isRight_iff.1 aux_sym_6589; rw [hb v (by simp [aux_sym_6542, hj])]) rfl rfl),
    fun S => funext fun a => ?_⟩
  simp only [aux_decl_539, sumProdDef_15, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ∀ v, X v, ∀ v, b₀ v = if (y v).isLeft then x' v else x₀ v :=
    ⟨_, fun _ => rfl⟩
  rw [Fintype.sum_eq_single b₀ fun b hb => ?_]
  · have hc : ∀ v, (y v).isLeft → x' v = b₀ v := fun v aux_sym_6589 => by simp [hb₀, aux_sym_6589]
    have hx : ∀ v, (y v).isRight → b₀ v = x₀ v := fun v aux_sym_6589 => by
      simp [hb₀, Sum.not_isLeft.2 aux_sym_6589]
    rw [if_pos hc, if_pos hx, hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
      eq_univ_of_forall fun j => mem_toRight.2 (aux_sym_1270 (by simp))]
    simp only [fun p => hk (.inl p) a a b₀ x' (fun _ _ => rfl) fun v aux_sym_6589 => by simp [hb₀, aux_sym_6589],
      fun j => hk (.inr j) a₀ a x' x' (fun u hu => by simp at hu) fun _ _ => rfl]
    ring
  beta_reduce
  split_ifs with h₁ h₂ <;> try simp only [mul_zero, zero_mul]
  refine absurd (funext fun v => ?_) hb
  rw [hb₀]; split_ifs with hl
  exacts [(h₂ v hl).symm, h₁ v (by simpa using hl)]

theorem aux_ne_zero_lem_997 (F : AuxStruct18 P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : AuxStruct302 B Z W V X}
    {y : V → P₀ ⊕ J} (h : aux_sym_7606 (AuxStruct302.auxDef_12120 B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, auxDef_4831 y φ ∧ sumProdDef_15 y φ (T.aux_decl_17 u θ) ≠ 0 ∧
      F.val (aux_sym_2072 R y') ≤ F.val (aux_sym_2072 (sumProdDef_15 y φ (T.aux_decl_17 u θ)) (aux_sym_6542 p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (aux_iff_lem_1009.2 h0)
  have hR' := congrFun (congrFun hR 1) 1
  simp only [AuxStruct302.auxDef_12120, aux_decl_667, aux_eq_lem_11944] at hR'
  subst hR'
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x₀, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', hφ, hK', h_step_48209⟩ := aux_eq_lem_15822 p₀ hK a₀ x₀
  rw [h_step_48209] at h0 ⊢
  exact ⟨_, _, φ, hφ, fun h => h0 (by rw [h, aux_eq_zero_lem_1984]), aux_le_lem_177 F hK' _⟩

theorem aux_lem_759 {aux_sym_4131 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, aux_sym_10363 X' X p) → ℚ}
    (hφ : auxDef_4831 (Sum.elim (Sum.inl ∘ aux_sym_4131) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : sumProdDef_15 (Sum.elim (Sum.inl ∘ aux_sym_4131) y) φ (aux_decl_828 U S) =
      aux_decl_828 U (sumProdDef_15 y (fun j x => φ j (aux_sym_229 a₀ x)) S) := by
  funext x
  simp only [sumProdDef_15, aux_decl_828]
  rw [sum_eq_lem_844, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have hφ' : ∀ j, φ j (aux_sym_229 (fun v => x (.inl v)) b) = φ j (aux_sym_229 a₀ b) := fun j =>
      hφ j _ _ fun | .inl _, hp => by simp at hp | .inr _, _ => rfl
    split_ifs with h₁ h₂ h₂
    · simp only [aux_eq_lem_3366, aux_eq_lem_7849, hφ']; ring
    · exact (h₂ fun v => h₁ (.inr v)).elim
    · exact (h₁ fun | .inl _, _ => rfl | .inr v, hp => h₂ v hp).elim
    · simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem aux_eq_lem_3941 (F : AuxStruct18 P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (aux_sym_2072 (aux_decl_828 S T) (Sum.elim y y')) = F.val (aux_sym_2072 S y) + F.val (aux_sym_2072 T y') := by
  exact F.aux_lem_333 (W := aux_sym_10363 X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem aux_ne_zero_lem_942 (F : AuxStruct18 P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {aux_sym_4131 : V' → P₀}
    {T : AuxStruct302 B Z W V X} {y : V → P₀ ⊕ J}
    (h : aux_sym_7606 (AuxStruct302.auxDef_12120 B R) (Sum.inl ∘ yR) (auxDef_9584 (AuxStruct302.auxDef_12120 B U) T) (Sum.elim (Sum.inl ∘ aux_sym_4131) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ aux_sym_7606 (AuxStruct302.auxDef_12120 B R') (Sum.inl ∘ aux_sym_6542 p₀ y) T y ∧
      F.val (aux_sym_2072 R yR) ≤ F.val (aux_sym_2072 U aux_sym_4131) + F.val (aux_sym_2072 R' (aux_sym_6542 p₀ y)) := by
  have h1 := h.trans (aux_sym_7606.aux_sym_724 (T := fun z w => aux_decl_828 U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 (h1.aux_sym_356 (aux_iff_lem_1009.2 h0))
  have hU : U ≠ 0 := fun hU => hx (by simp [aux_decl_828, hU])
  obtain ⟨u, θ, φ, hφ, hE, hle⟩ := aux_ne_zero_lem_997 F p₀ h1 h0
  have hc : AuxStruct302.aux_decl_17 (fun z w => aux_decl_828 U (T z w)) u θ = aux_decl_828 U (T.aux_decl_17 u θ) := by
    funext x; simp only [AuxStruct302.aux_decl_17, aux_decl_828, mul_sum, mul_left_comm]
  rw [hc, aux_lem_759 hφ (fun v => x (.inl v))] at hE hle
  have hR : sumProdDef_15 y (fun j x' => φ j (aux_sym_229 (fun v => x (.inl v)) x')) (T.aux_decl_17 u θ) ≠ 0 :=
    fun h => hE (by rw [h]; funext; simp [aux_decl_828])
  refine ⟨_, hR, (aux_lem_15893 p₀ (fun j a b hab => hφ j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (aux_sym_7606.aux_decl_17 u θ), ?_⟩
  rw [← aux_eq_lem_3941 F hU hR]
  convert hle using 3
  ext (_ | _) <;> rfl

end aux_sym_4249.AuxNs65.AuxNs6390
