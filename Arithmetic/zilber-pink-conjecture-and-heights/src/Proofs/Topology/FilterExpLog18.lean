module

public import Proofs.Topology.FilterExpLogDefs2
public import Proofs.Topology.FilterFinsetProd2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def aux_sym_240 (B J : Type) (R : AuxNs835 P₀) : AuxNs12 (P₀ ⊕ J) B :=
  ⟨Unit, Unit, R.V, R.X, AuxStruct302.auxDef_12120 B R.T, Sum.inl ∘ R.y⟩

structure AuxNs377 (F : AuxStruct18 P₀) (𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : AuxNs835 P₀, R.T ≠ 0 → (aux_sym_240 B J R).Le w.1 → F.val R ≤ w.2

def aux_sym_5600 (F : AuxStruct18 P₀) (G : ℝ) (𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)) (U : AuxNs12 (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : AuxNs835 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (aux_sym_240 B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def aux_decl_134 (F : AuxStruct18 P₀) (G : ℝ) (𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)) (U : AuxNs12 (P₀ ⊕ J) B) : ℝ :=
  sSup (aux_sym_5600 F G 𝒲 U)

theorem aux_eq_lem_1583 {V : Type} {X : V → Type} (T : AuxStruct302 B Unit Unit V X) :
    T = AuxStruct302.auxDef_12120 B (T default default) := by
  funext z w
  rw [Subsingleton.elim z default, Subsingleton.elim w default]
  rfl

theorem sum_eq_of_finset_lem_131 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → AuxStruct302 B Z W V X) (U : AuxStruct302 B Z' W' V' X') :
    auxDef_9584 (∑ i ∈ s, T i) U = ∑ i ∈ s, auxDef_9584 (T i) U := by
  funext z w x; simp only [auxDef_9584, aux_decl_828, Finset.sum_apply, sum_mul]

theorem aux_eq_lem_1970 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : AuxStruct302 B Z W V X)
    (U : AuxStruct302 B Z' W' V' X') : auxDef_9584 (S + T) U = auxDef_9584 S U + auxDef_9584 T U := by
  funext z w x; simp only [auxDef_9584, aux_decl_828, Pi.add_apply, add_mul]

variable {F : AuxStruct18 P₀} {𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (h_step_41509 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h_step_12458 : AuxNs377 F 𝒲)

theorem aux_le_lem_916 (U : AuxNs12 (P₀ ⊕ J) B) : 0 ≤ aux_decl_134 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem aux_sym_10469 {U : AuxNs12 (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : AuxNs835 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (aux_sym_240 B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) :
    aux_decl_134 F G 𝒲 U ≤ a :=
  Real.sSup_le (by rintro _ ⟨R, w, hw, h0, H, rfl⟩; exact h R w hw h0 H) ha

include p₀ h_step_41509 hG h_step_12458

theorem aux_lem_16270 (U : AuxNs12 (P₀ ⊕ J) B) : BddAbove (aux_sym_5600 F G 𝒲 U) := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : aux_sym_7606 (AuxStruct302.auxDef_12120 B R.T) (Sum.inl ∘ R.y) (auxDef_9584 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [sum_eq_lem_445 U.T, sum_eq_of_finset_lem_131] at H'
  obtain ⟨R', hR, hR'⟩ := aux_sym_7606.sum_lem_226 _ H'
  have hs : R.T = ∑ i, R' i default default := by
    simpa only [AuxStruct302.auxDef_12120, Finset.sum_apply] using congrFun (congrFun hR default) default
  have key := F.aux_lem_504 (fun i => R' i default default) R.y (s := w.2) (fun i hi => by
      have h := hR' i
      rw [aux_eq_lem_1583 (R' i)] at h
      exact h_step_12458.bound w hw _ hi
        ((show (aux_sym_240 B J (aux_sym_2072 _ R.y)).Le (U.aux_sym_152 (aux_sym_201 i _) * w.1) from h).trans
        (((U.aux_lem_27075 i _).aux_lem_129 _).trans (AuxNs12.aux_lem_18351 _)))) (hs ▸ h0)
  rw [← hs] at key
  have hl := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ h_step_41509]
  change F.val R ≤ w.2 + F.g R.y * Real.log U.size at key
  linarith

theorem exp_le_lem_217 {U : AuxNs12 (P₀ ⊕ J) B} (R : AuxNs835 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0)
    (H : (aux_sym_240 B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ aux_decl_134 F G 𝒲 U :=
  le_csSup (aux_lem_16270 p₀ h_step_41509 hG h_step_12458 U) ⟨R, w, hw, h0, H, rfl⟩

theorem aux_lem_22568 : AuxNs407 (aux_decl_134 F G 𝒲) where
  nonneg := aux_le_lem_916
  mono S T h := aux_sym_10469 (aux_le_lem_916 _) fun R w hw h0 H =>
    exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 R hw h0 (H.trans (h.aux_lem_129 w.1))
  add S T T' := aux_sym_10469 (add_nonneg (aux_le_lem_916 _) (aux_le_lem_916 _)) fun R w hw h0 H => by
    have H' : aux_sym_7606 (AuxStruct302.auxDef_12120 B R.T) (Sum.inl ∘ R.y) (auxDef_9584 T w.1.T + auxDef_9584 T' w.1.T)
        (Sum.elim S.y w.1.y) := by rw [← aux_eq_lem_1970]; exact H
    obtain ⟨R₁, R₂, hR, h₁, h₂⟩ := aux_sym_7606.aux_eq_lem_9589 H'
    rw [aux_eq_lem_1583 R₁] at h₁; rw [aux_eq_lem_1583 R₂] at h₂
    have hs : R.T = R₁ default default + R₂ default default :=
      congrFun (congrFun hR default) default
    rcases eq_or_ne (R₁ default default) 0 with e₁ | e₁
    · rw [e₁, zero_add] at hs; rw [← hs] at h₂
      exact (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := S.aux_sym_152 T') R hw h0 h₂).trans
        (le_add_of_nonneg_left (aux_le_lem_916 _))
    rcases eq_or_ne (R₂ default default) 0 with e₂ | e₂
    · rw [e₂, add_zero] at hs; rw [← hs] at h₁
      exact (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := S.aux_sym_152 T) R hw h0 h₁).trans
        (le_add_of_nonneg_right (aux_le_lem_916 _))
    have h := F.exp_le_lem_257 _ _ R.y (hG _ R.y) h_step_41509 e₁ e₂
    rw [← hs] at h
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-w.2 / G))).trans
      ((add_mul ..).le.trans (add_le_add (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := S.aux_sym_152 T) (aux_sym_2072 _ R.y) hw e₁ h₁)
      (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := S.aux_sym_152 T') (aux_sym_2072 _ R.y) hw e₂ h₂)))

theorem aux_eq_lem_7712 : aux_decl_134 F G 𝒲 1 = 1 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (aux_sym_10469 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div, div_le_iff₀ h_step_41509, zero_mul]
    linarith [h_step_12458.bound w hw R h0 (H.trans (AuxNs12.aux_lem_18351 _))]
  obtain ⟨w, hw, h0, h2⟩ := h_step_12458.one
  let R := aux_sym_2072 (fun _ : (∀ _ : Empty, Unit) => (1 : ℚ)) (Empty.elim : Empty → P₀)
  have H : (aux_sym_240 B J R).Le (1 * w.1) :=
    (show (aux_sym_240 B J R).Le 1 from aux_lem_19014 (aux_sym_5205 B 1) Empty.elim _ default default
      fun e => e.elim).trans ((AuxNs12.aux_sym_95 h0).trans (AuxNs12.aux_lem_11023 w.1))
  refine le_trans ?_
    (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 R hw (fun h => one_ne_zero (congrFun h fun e => e.elim)) H)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.aux_sym_189 _) h_step_41509.le))
    (Real.one_le_exp (div_nonneg (by linarith) h_step_41509.le))

theorem exp_le_lem_229 (A : AuxNs835 P₀) (U : AuxNs12 (P₀ ⊕ J) B) :
    aux_decl_134 F G 𝒲 (aux_sym_240 B J A * U) ≤ Real.exp (F.val A / G) * aux_decl_134 F G 𝒲 U :=
  aux_sym_10469 (mul_nonneg (Real.exp_nonneg _) (aux_le_lem_916 _)) fun R w hw h0 H => by
    obtain ⟨R', h_step_51736, hR', hle⟩ := aux_ne_zero_lem_942 F p₀ (H.trans (AuxNs12.aux_lem_7331 _ _ _)) h0
    have e := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle h_step_41509.le)
    rw [add_div, Real.exp_add] at e
    exact (mul_le_mul_of_nonneg_right e (Real.exp_nonneg _)).trans ((mul_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := U) _ hw h_step_51736 hR') (Real.exp_nonneg _)))

theorem exp_le_lem_159 (A : AuxNs835 P₀) (hA : A.T ≠ 0) (U : AuxNs12 (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * aux_decl_134 F G 𝒲 U ≤ aux_decl_134 F G 𝒲 (aux_sym_240 B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine aux_sym_10469 (div_nonneg (aux_le_lem_916 _) (Real.exp_nonneg _)) fun R w hw h0 H => ?_
  rw [le_div_iff₀' (Real.exp_pos _)]
  have h_step_39401 : (aux_sym_240 B J (aux_sym_2072 (aux_decl_828 A.T R.T) (Sum.elim A.y R.y))).Le (aux_sym_240 B J A * aux_sym_240 B J R) :=
    aux_sym_7606.aux_sym_724 (Equiv.punitProd _).symm (fun _ => ((), ())) (g := id)
      (fun v _ _ h => h v (by cases v <;> rfl)) fun _ _ _ => rfl
  have h := exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 (U := aux_sym_240 B J A * U) _ hw (aux_ne_zero_lem_78 hA h0)
    (h_step_39401.trans ((H.aux_lem_454 _).trans (AuxNs12.aux_lem_21252 _ _ _)))
  rwa [aux_eq_lem_3941 F hA h0, add_div, Real.exp_add, mul_assoc] at h

theorem exp_le_lem_43 {w} (hw : w ∈ 𝒲) (U : AuxNs12 (P₀ ⊕ J) B) :
    aux_decl_134 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * aux_decl_134 F G 𝒲 U :=
  aux_sym_10469 (mul_nonneg (Real.exp_nonneg _) (aux_le_lem_916 _)) fun R w' hw' h0 H => by
    obtain ⟨w'', hw'', hle, h2⟩ := h_step_12458.mul w hw w' hw'
    have h := exp_le_lem_217 p₀ h_step_41509 hG h_step_12458 R hw'' h0
      (((H.trans (AuxNs12.aux_lem_7331 _ _ _)).trans (AuxNs12.aux_lem_11669 _ _ _)).trans (hle.aux_lem_454 U))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := div_le_div_of_nonneg_right (show -w'.2 ≤ w.2 + -w''.2 by linarith) h_step_41509.le
    rw [add_div] at this
    linarith

theorem aux_lem_20466 : ∃ ψ : AuxNs5882 (P₀ ⊕ J) B G, ψ.AuxNs652 F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := aux_lem_22568 p₀ h_step_41509 hG h_step_12458
  obtain ⟨g, ⟨hg, hR⟩, g1, aux_sym_7426⟩ := (aux_lem_27741.aux_sym_23 {r |
      (∃ A : AuxNs835 P₀, r = (1, aux_sym_240 B J A, Real.exp (F.val A / G), 1)) ∨
      (∃ A : AuxNs835 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, aux_sym_240 B J A)) ∨
      ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}).aux_sym_199 (f := aux_decl_134 F G 𝒲) ⟨hm, by
    rintro r (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;>
      simp only [one_mul, hm.congr (AuxNs12.aux_lem_18351 _) (AuxNs12.aux_lem_11023 _)]
    exacts [exp_le_lem_229 p₀ h_step_41509 hG h_step_12458 A U, exp_le_lem_159 p₀ h_step_41509 hG h_step_12458 A hA U,
      exp_le_lem_43 p₀ h_step_41509 hG h_step_12458 hw U]⟩ (aux_eq_lem_7712 p₀ h_step_41509 hG h_step_12458)
  obtain ⟨ψ, hψ⟩ := log_ne_zero_lem h_step_41509 hg g1 aux_sym_7426
  refine ⟨ψ, fun T y => ?_, fun w hw hT => ?_⟩
  · rcases eq_or_ne T 0 with rfl | hT
    · rw [aux_eq_zero_lem_967, ψ.zero, F.zero]
    have aux_sym_10764 := hR _ (Or.inl ⟨aux_sym_2072 T y, rfl⟩) 1
    have hlo := hR _ (Or.inr (Or.inl ⟨aux_sym_2072 T y, hT, rfl⟩)) 1
    simp only [aux_sym_7426, g1, one_mul, mul_one] at aux_sym_10764 hlo
    refine (hψ (aux_sym_240 B J (aux_sym_2072 T y)) (aux_iff_lem_1009.2 hT)).trans ?_
    rw [le_antisymm aux_sym_10764 hlo, Real.log_exp, mul_div_cancel₀ _ h_step_41509.ne']
    rfl
  · have h := hR _ (Or.inr (Or.inr ⟨w, hw, rfl⟩)) 1
    simp only [aux_sym_7426, g1, one_mul, mul_one] at h
    rw [hψ w.1 hT, ← le_div_iff₀' h_step_41509, Real.log_le_iff_le_exp
      (zero_lt_one.trans_le (g1 ▸ hg.mono _ _ (AuxNs12.aux_sym_95 hT)))]
    exact h

end aux_sym_4249.AuxNs65.AuxNs6390
