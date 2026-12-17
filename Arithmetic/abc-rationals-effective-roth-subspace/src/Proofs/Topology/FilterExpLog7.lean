module

public import Proofs.Topology.FilterExpLogDefs
public import Proofs.Topology.FilterFinsetProd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def aux_sym_240 (B J : Type) (R : AuxNs835 P₀) : AuxNs12 (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, AuxStruct302.auxDef_12120 B R.T, Sum.inl ∘ R.y⟩

structure AuxNs377 (F : AuxStruct18 P₀) (𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : AuxNs835 P₀, R.T ≠ 0 → (aux_sym_240 B J R).Le w.1 → F.val R ≤ w.2

def aux_sym_5600 (F : AuxStruct18 P₀) (G : ℝ) (𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)) (U : AuxNs12 (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : AuxNs835 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (aux_sym_240 B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def aux_decl_134 (F : AuxStruct18 P₀) (G : ℝ) (𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)) (U : AuxNs12 (P₀ ⊕ J) B) : ℝ := sSup (aux_sym_5600 F G 𝒲 U)

theorem aux_eq_lem_1583 {V : Type} {X : V → Type} (T : AuxStruct302 B Unit Unit V X) : T = AuxStruct302.auxDef_12120 B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem sum_eq_of_finset_lem_131 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → AuxStruct302 B Z W V X) (U : AuxStruct302 B Z' W' V' X') : auxDef_9584 (∑ i ∈ s, T i) U = ∑ i ∈ s, auxDef_9584 (T i) U := by
  funext z w x; simp only [auxDef_9584, aux_decl_828, Finset.sum_apply, sum_mul]

theorem aux_eq_lem_1970 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : AuxStruct302 B Z W V X)
    (U : AuxStruct302 B Z' W' V' X') : auxDef_9584 (S + T) U = auxDef_9584 S U + auxDef_9584 T U := by
  funext z w x; simp only [auxDef_9584, aux_decl_828, Pi.add_apply, add_mul]

variable {F : AuxStruct18 P₀} {𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (h_step_41509 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h_step_12458 : AuxNs377 F 𝒲)

theorem aux_le_lem_916 (U : AuxNs12 (P₀ ⊕ J) B) : 0 ≤ aux_decl_134 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem aux_sym_10469 {U : AuxNs12 (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : AuxNs835 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (aux_sym_240 B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : aux_decl_134 F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ h_step_41509 hG h_step_12458

theorem aux_lem_16270 (U : AuxNs12 (P₀ ⊕ J) B) : BddAbove (aux_sym_5600 F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : aux_sym_7606 (AuxStruct302.auxDef_12120 B R.T) (Sum.inl ∘ R.y) (auxDef_9584 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [sum_eq_lem_445 U.T, sum_eq_of_finset_lem_131] at H'
  obtain ⟨S, hS, H'⟩ := H'.sum_lem_226
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.aux_lem_504 (fun i => S i default default) R.y (s := w.2) (fun i hi => h_step_12458.bound w hw
    (aux_sym_2072 (S i default default) R.y) hi (AuxNs12.Le.trans (T := U.aux_sym_152 (aux_sym_201 i _) * w.1) (by
      have := H' i
      rwa [aux_eq_lem_1583 (S i)] at this) (((U.aux_lem_27075 i _).aux_lem_129 _).trans w.1.aux_lem_18351))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ h_step_41509]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem exp_le_lem_217 {U : AuxNs12 (P₀ ⊕ J) B} (R : AuxNs835 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (aux_sym_240 B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ aux_decl_134 F G 𝒲 U :=
  le_csSup (aux_lem_16270 p₀ h_step_41509 hG h_step_12458 U) ⟨R, w, hw, h0, H, rfl⟩

theorem aux_lem_22568 : AuxNs407 (aux_decl_134 F G 𝒲) where
  nonneg := aux_le_lem_916
  mono S T h := aux_sym_10469 (aux_le_lem_916 T) fun R w hw h0 H => exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 R hw h0 (H.trans (h.aux_lem_129 _))
  add S T T' := by
    refine aux_sym_10469 (add_nonneg (aux_le_lem_916 _) (aux_le_lem_916 _)) fun R w hw h0 H => ?_
    have H' : aux_sym_7606 (AuxStruct302.auxDef_12120 B R.T) (Sum.inl ∘ R.y) (auxDef_9584 (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [aux_eq_lem_1970] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.aux_eq_lem_9589
    rw [aux_eq_lem_1583 R₁] at H₁
    rw [aux_eq_lem_1583 R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := S.aux_sym_152 T) (aux_sym_2072 (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := S.aux_sym_152 T') (aux_sym_2072 (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (aux_sym_2072 (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (aux_sym_2072 T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (aux_le_lem_916 _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (aux_le_lem_916 _)
    have := mul_le_mul_of_nonneg_right (F.exp_le_lem_257 _ _ R.y (hG _ _) h_step_41509 h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem aux_eq_lem_7712 : aux_decl_134 F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (aux_sym_10469 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h_step_12458.bound w hw R h0 (H.trans w.1.aux_lem_18351)]) h_step_41509.le
  · obtain ⟨w, hw, h0, hs⟩ := h_step_12458.one
    have H := (AuxNs12.aux_sym_95 h0).trans w.1.aux_lem_11023
    refine le_trans ?_ (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (aux_sym_2072 (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (aux_sym_7606.trans
        (aux_sym_7606.aux_sym_724 (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.aux_sym_189 _) h_step_41509.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) h_step_41509.le))

theorem exp_le_lem_229 (A : AuxNs835 P₀) (U : AuxNs12 (P₀ ⊕ J) B) :
    aux_decl_134 F G 𝒲 (aux_sym_240 B J A * U) ≤ Real.exp (F.val A / G) * aux_decl_134 F G 𝒲 U := by
  refine aux_sym_10469 (mul_nonneg (Real.exp_pos _).le (aux_le_lem_916 _)) fun R w hw h0 H => ?_
  obtain ⟨R', h_step_51736, H', hle⟩ := aux_ne_zero_lem_942 F p₀ (H.trans (AuxNs12.aux_lem_7331 ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (aux_sym_2072 R' _) hw h_step_51736 H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle h_step_41509.le)) (Real.exp_pos _).le

theorem exp_le_lem_159 (A : AuxNs835 P₀) (hA : A.T ≠ 0) (U : AuxNs12 (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * aux_decl_134 F G 𝒲 U ≤ aux_decl_134 F G 𝒲 (aux_sym_240 B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine aux_sym_10469 (div_nonneg (aux_le_lem_916 _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (aux_sym_240 B J (aux_sym_2072 (aux_decl_828 A.T R.T) (Sum.elim A.y R.y))).Le (aux_sym_240 B J A * aux_sym_240 B J R) :=
    aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 _ hw (aux_ne_zero_lem_78 hA h0) (H'.trans ((H.aux_lem_454 _).trans (AuxNs12.aux_lem_21252 ..)))
  rwa [aux_eq_lem_3941 F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem exp_le_lem_43 {w} (hw : w ∈ 𝒲) (U : AuxNs12 (P₀ ⊕ J) B) :
    aux_decl_134 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * aux_decl_134 F G 𝒲 U := by
  refine aux_sym_10469 (mul_nonneg (Real.exp_pos _).le (aux_le_lem_916 _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := h_step_12458.mul w hw w' hw'
  have := exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 R hw'' h0
    (H.trans ((AuxNs12.aux_lem_7331 ..).trans ((AuxNs12.aux_lem_11669 ..).trans (H'.aux_lem_454 U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) h_step_41509.le))
    (Real.exp_pos _).le

theorem aux_lem_20466 : ∃ ψ : AuxNs5882 (P₀ ⊕ J) B G, ψ.AuxNs652 F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := aux_lem_22568 p₀ h_step_41509 hG h_step_12458
  have h1 : ∀ U, aux_decl_134 F G 𝒲 (1 * U) = aux_decl_134 F G 𝒲 U := fun U => hm.congr U.aux_lem_18351 U.aux_lem_11023
  let R : Set (ℝ × AuxNs12 (P₀ ⊕ J) B × ℝ × AuxNs12 (P₀ ⊕ J) B) := {r |
    (∃ A : AuxNs835 P₀, r = (1, aux_sym_240 B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : AuxNs835 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, aux_sym_240 B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, aux_sym_7426⟩ := (aux_lem_27741.aux_sym_23 R).aux_sym_199 (f := aux_decl_134 F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [exp_le_lem_229 p₀ h_step_41509 hG h_step_12458 A U, exp_le_lem_159 p₀ h_step_41509 hG h_step_12458 A hA U, exp_le_lem_43 p₀ h_step_41509 hG h_step_12458 hw U]⟩
    (aux_eq_lem_7712 p₀ h_step_41509 hG h_step_12458)
  obtain ⟨ψ, hψ⟩ := log_ne_zero_lem h_step_41509 hg g1 aux_sym_7426
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, aux_eq_zero_lem_967, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨aux_sym_2072 T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨aux_sym_2072 T y, h0, rfl⟩)) 1
    simp only [aux_sym_7426, g1, one_mul, mul_one] at a b
    refine (hψ (aux_sym_240 B J (aux_sym_2072 T y)) (aux_iff_lem_1009.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ h_step_41509.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [aux_sym_7426, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ AuxNs407.mono hg _ _ (AuxNs12.aux_sym_95 h0))
    rw [hψ _ h0, ← le_div_iff₀' h_step_41509, Real.log_le_iff_le_exp hp]
    exact a

end aux_sym_4249.AuxNs65.AuxNs6390
