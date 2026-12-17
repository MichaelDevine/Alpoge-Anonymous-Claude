module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist52
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

section Flat

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : Set X}

theorem mem_of_list_lem_28 (hK : AuxNs938 K) {l : List X} (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons a l ih =>
    exact hK.box _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem eq_of_list_lem_25 (hK : AuxNs938 K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    simp only [List.foldr_cons]
    have hf : l.foldr (· ⊞₂ ·) 0 ∈ K := mem_of_list_lem_28 hK fun x hx => hl x (by simp [hx])
    rw [← hK.aux_lem_58 (hl b (by simp)) (hl a (by simp)) hf, ← hK.aux_lem_58 (hl a (by simp)) (hl b (by simp)) hf,
      aux_sym_7494 a b]
  | trans e₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

theorem eq_of_list_lem_20 (hK : AuxNs938 K) {l l' : List X} (hl : ∀ x ∈ l, x ∈ K)
    (hl' : ∀ x ∈ l', x ∈ K) :
    (l ++ l').foldr (· ⊞₂ ·) 0 = l.foldr (· ⊞₂ ·) 0 ⊞₂ l'.foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx]), hK.aux_lem_58 (hl a (by simp))
      (mem_of_list_lem_28 hK fun x hx => hl x (by simp [hx])) (mem_of_list_lem_28 hK hl')]

theorem finset_lem_32 {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] (hK : AuxNs938 K)
    (d : σ' ⊕ σ'' ≃ σ) {u : σ → X} (hu : ∀ α, u α ∈ K) :
    aux_sym_4518 Finset.univ u =
      aux_sym_4518 Finset.univ (fun a => u (d (Sum.inl a))) ⊞₂ aux_sym_4518 Finset.univ (fun b => u (d (Sum.inr b))) := by
  unfold aux_sym_4518
  have e₁ : (Finset.univ : Finset σ').toList.map (fun a => u (d (Sum.inl a))) =
      ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).map u := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (Finset.univ : Finset σ'').toList.map (fun b => u (d (Sum.inr b))) =
      ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).map u := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂, ← eq_of_list_lem_20 hK (by simp [hu]) (by simp [hu]), ← List.map_append]
  refine eq_of_list_lem_25 hK (List.Perm.map u ?_) (by simp [hu])
  have hn₁ : ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inl_injective)
  have hn₂ : ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inr_injective)
  have hn : (((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))) ++
      (Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup := by
    refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn]
  intro α
  simp only [Finset.mem_toList, Finset.mem_univ, true_iff, List.mem_append, List.mem_map]
  rcases hα : d.symm α with a | b
  · exact Or.inl ⟨a, by simp, by rw [← hα]; simp⟩
  · exact Or.inr ⟨b, by simp, by rw [← hα]; simp⟩

end Flat

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_eq_lem_2218 {Γ : Type} {Z : aux_sym_1797 → Γ} {u : w.A.M.F} (hu : aux_sym_1256.aux_sym_34 Z u) : aux_decl_921 Z u = u := by
  unfold aux_decl_921
  exact AuxNs355.aux_eq_lem_16652 (AuxNs5943.aux_sym_571 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2) hu

section Drop

variable {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ'']
  [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem aux_eq_lem_8441 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (a : σ') : aux_sym_9653 d V (d (Sum.inl a)) = V.1 a := by
  simp [aux_sym_9653]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem aux_eq_lem_2198 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (b : σ'') : aux_sym_9653 d V (d (Sum.inr b)) = V.2 b := by
  simp [aux_sym_9653]

theorem eq_of_zmod_lem_100 (F : ∀ α, AuxStruct302 w (ZMod (q α))) (X : aux_sym_1797 → Box fun a : σ' => q (d (Sum.inl a)))
    (hX : AuxNs2909 X) : (auxDef_7435 d (AuxStruct302.aux_decl_151 F)).Y X = (AuxStruct302.aux_decl_151 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU, hUX⟩ := aux_lem_9289 (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hUX.symm⟩
  have hV : AuxNs2909 fun o => aux_sym_9653 d (aux_sym_352 X U o) := aux_lem_24513 (aux_lem_8170 d) _ h_step_36681
  have aux_sym_5944 := aux_iff_lem_1763 (E := fun α o => aux_sym_9653 d (aux_sym_352 X U o) α) |>.1 hV
  have h_step_14239 : ∀ α, AuxNs3846 ((F α).Y fun o => aux_sym_9653 d (aux_sym_352 X U o) α) ∧
      aux_sym_1256.aux_sym_34 (fun o => aux_sym_9653 d (aux_sym_352 X U o) α) ((F α).Y fun o => aux_sym_9653 d (aux_sym_352 X U o) α) :=
    fun α => ⟨aux_lem_17726 ((F α).mean _ (aux_sym_5944.1 α)), (F α).fix _ (aux_sym_5944.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := aux_mem_lem_1470 aux_sym_5944.2 h_step_14239
  have h_step_1592 : (fun a => (F (d (Sum.inl a))).Y fun o => aux_sym_9653 d (aux_sym_352 X U o) (d (Sum.inl a))) =
      fun a => (F (d (Sum.inl a))).Y fun o => X o a := by
    funext a
    congr 1
    funext o
    exact aux_eq_lem_8441 d _ a
  have h_step_31071 : (fun b => (F (d (Sum.inr b))).Y fun o => aux_sym_9653 d (aux_sym_352 X U o) (d (Sum.inr b))) =
      fun b => (F (d (Sum.inr b))).Y fun o => U o b := by
    funext b
    congr 1
    funext o
    exact aux_eq_lem_2198 d _ b
  have hfix : aux_sym_1256.aux_sym_34 X ((AuxStruct302.aux_decl_151 fun a => F (d (Sum.inl a))).Y X) :=
    (AuxStruct302.aux_decl_151 fun a => F (d (Sum.inl a))).fix X hX
  have h_step_10251 : aux_sym_1256.aux_sym_34 U ((AuxStruct302.aux_decl_151 fun b => F (d (Sum.inr b))).Y U) :=
    (AuxStruct302.aux_decl_151 fun b => F (d (Sum.inr b))).fix U hU
  have h_step_38269 : AuxNs3846 ((AuxStruct302.aux_decl_151 fun b => F (d (Sum.inr b))).Y U) :=
    aux_lem_17726 ((AuxStruct302.aux_decl_151 fun b => F (d (Sum.inr b))).mean U hU)
  rw [auxDef_7435, aux_eq_lem_14559 _ X U h_step_36681]
  change aux_decl_921 X (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => aux_sym_9653 d (aux_sym_352 X U o) α) = _
  rw [finset_lem_32 hK d hxK, h_step_1592, h_step_31071, aux_sym_7494]
  change aux_decl_921 X ((AuxStruct302.aux_decl_151 fun b => F (d (Sum.inr b))).Y U ⊞₂ (AuxStruct302.aux_decl_151 fun a => F (d (Sum.inl a))).Y X) = _
  rw [aux_eq_lem_2134 hUX (fun _ _ e => e) h_step_38269 h_step_10251 hfix, aux_eq_lem_2218 hfix]

theorem aux_eq_lem_11970 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f g : Γ' → Γ} (hfg : f = g)
    (hf : aux_sym_1256.AuxNs234 f) (hg : aux_sym_1256.AuxNs234 g) (y : AuxStruct302 w Γ) : aux_sym_254 f hf y = aux_sym_254 g hg y := by
  subst hfg
  rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem aux_eq_lem_3539 : (aux_sym_9653 d (q := q)) = fun V => (aux_sym_7357.zmodDef_107 d.symm q).symm V := by
  funext V α
  obtain ⟨s, rfl⟩ := d.surjective α
  rcases s with a | b
  · rw [aux_eq_lem_8441]
    show V.1 a = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inl a))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [aux_eq_lem_2198]
    show V.2 b = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inr b))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

theorem aux_eq_lem_15971 (y : AuxStruct302 w (Box q)) : auxDef_7435 d y = aux_sym_7357.zmodDef_248 d.symm y := by
  unfold auxDef_7435 aux_sym_7357.zmodDef_248
  congr 1
  exact aux_eq_lem_11970 (aux_eq_lem_3539 d) _ _ _

end Drop

theorem of_zmod_nnreal_lem_64 {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {y : AuxStruct302 w (∀ α, ZMod (q α))} {lo U U' δ δ' : ℝ} (hy : aux_sym_7357.AuxNs6750 sc p y lo U δ)
    (hU : U' ≤ U) (hδ : δ ≤ δ') : aux_sym_7357.AuxNs6750 sc p y lo U' δ' := by
  intro Q _ hQ hQl J
  obtain ⟨hb, hd⟩ := hy Q hQ (fun α => ⟨(hQl α).1, (hQl α).2.trans hU⟩) J
  exact ⟨hb, fun A X h_step_34477 => (hd A X h_step_34477).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

theorem log_le_lem_127 {q : ℕ} (hq : 1 ≤ q) {T lo U : ℝ} (hT : 100 ≤ T)
    (h_step_51167 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h_step_17555 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ aux_sym_9572
  have ha : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set M := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM1 : 1 ≤ M := ha.trans (le_max_left _ _)
  have h_step_4686 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_step_10494 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    linarith
  have h_step_18664 : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast h_step_18664, (le_max_left _ _).trans h_step_4686, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos lo) ((le_max_right _ _).trans h_step_4686)
  · have h_step_8625 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have h_step_31917 : 0 ≤ Real.log T := Real.log_nonneg aux_sym_9572
    have h_step_14570 : Real.log M ≤ max (Real.log q + 10 * Real.log T) lo := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp lo) with hle | hle
      · rw [hM, max_eq_right hle, Real.log_exp]
        exact le_max_right _ _
      · rw [hM, max_eq_left hle, Real.log_mul (by linarith : (0 : ℝ) < q).ne'
          (pow_pos (by linarith : (0 : ℝ) < T) 10).ne', Real.log_pow]
        push_cast
        exact le_max_left _ _
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log h_step_18664 h_step_10494
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ U := by
        rcases le_total (Real.log q + 10 * Real.log T) lo with hle | hle
        · rw [max_eq_right hle] at h_step_14570
          linarith
        · rw [max_eq_left hle] at h_step_14570
          linarith

end aux_sym_10207.aux_sym_5838
