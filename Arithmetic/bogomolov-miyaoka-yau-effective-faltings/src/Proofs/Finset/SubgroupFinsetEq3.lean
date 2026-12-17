import Proofs.General.AuxDefs44

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open _root_.aux_sym_5167.aux_sym_7962.Order _root_.aux_sym_5167.aux_sym_7962.AuxNs102 Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma aux_eq_lem_5709 (hW : cardDef_3) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.aux_sym_348 (d + 2)))
    (h : ∀ v i, auxDef_106 ε v (φ (gen i)) = auxDef_106 ε' v (φ (gen i))) (v : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v g = auxDef_106 ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.aux_sym_348 (d + 2)),
      auxDef_106 η w (x * y) = auxDef_106 η (auxDef_106 η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have aux_sym_3753 : ∀ (η : Fin (d + 2) → Sym2 V) w, auxDef_106 η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, aux_sym_3753, aux_sym_3753]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc auxDef_106 ε v (φ x)⁻¹ = auxDef_106 ε' (auxDef_106 ε' (auxDef_106 ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, aux_sym_3753]
      _ = auxDef_106 ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, aux_sym_3753]

omit [Fintype V] in
private lemma aux_eq_lem_1107 {e : Sym2 V} {x : V} (hx : x ∉ e) : aux_sym_159 e x = x := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.mem_iff, not_or] at hx
    change swap p q x = x
    exact swap_apply_of_ne_of_ne hx.1 hx.2

omit [Fintype V] in
private lemma aux_eq_lem_1136 {e : Sym2 V} (h : e.IsDiag) : aux_sym_159 e = 1 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    change swap p p = 1
    rw [swap_self]
    rfl

omit [Fintype V] in
private lemma aux_lem_1357 {e : Sym2 V} (h : aux_sym_159 e = 1) : e.IsDiag := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff]
    have hp : swap p q p = p := by
      have := congrArg (fun σ : Perm V => σ p) h
      exact this
    rw [swap_apply_left] at hp
    exact hp.symm

omit [DecidableEq V] [Fintype V] in
private lemma aux_eq_lem_11584 {e : Sym2 V} {x : V} (h : e.IsDiag) (hx : x ∈ e) : e = s(x, x) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    rw [Sym2.mem_iff, or_self] at hx
    rw [hx]

private lemma aux_eq_lem_6010 (hC : auxDef_1842) {e e' : Sym2 V} (he : ¬e.IsDiag)
    (h : aux_sym_159 e' = aux_sym_159 e) : e' = e :=
  congrFun ((hC 0 V fun _ => e).2.2 (fun _ => e') (fun _ => he) fun _ => h) 0

private lemma aux_eq_lem_2544 (hW : cardDef_3) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.aux_sym_348 (d + 2)) (k : Fin (d + 2)) (hx : aux_sym_159 (η k) (auxDef_106 η v c⁻¹) = auxDef_106 η v c⁻¹) :
    auxDef_106 η v (c⁻¹ * gen k * c) = v := by
  have hmul : ∀ w (x y : Order.aux_sym_348 (d + 2)), auxDef_106 η w (x * y) = auxDef_106 η (auxDef_106 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, ((hW d V η _).2.2.2.1 k).1, hx, ← hmul,
    inv_mul_cancel, (hW d V η v).2.1]

private lemma aux_eq_lem_9177 (hW : cardDef_3) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.aux_sym_348 (d + 2)) (k : Fin (d + 2)) (hx : auxDef_106 η v c⁻¹ ∉ η k) :
    aux_sym_310 η v (c⁻¹ * gen k * c) = 1 := by
  have hmul : ∀ w (x y : Order.aux_sym_348 (d + 2)),
      aux_sym_310 η w (x * y) = aux_sym_310 η w x * aux_sym_310 η (auxDef_106 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).2
  have h_step_29316 : ∀ w (x y : Order.aux_sym_348 (d + 2)), auxDef_106 η w (x * y) = auxDef_106 η (auxDef_106 η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hk := (hW d V η (auxDef_106 η v c⁻¹)).2.2.2.1 k
  have h1 : aux_sym_310 η (auxDef_106 η v c⁻¹) (gen k) = 1 := by simp [hk.2, hx]
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, h1, one_mul, hk.1,
    aux_eq_lem_1107 hx, ← hmul, inv_mul_cancel, (hW d V η v).2.2.1]

theorem aux_lem_12627 : auxDef_1905 := by
  intro aux_sym_4681 d V _ _ ε π φ ε' hφ h_step_29316 h_step_7790
  have hW := aux_sym_4681.aux_sym_7177
  have hC := aux_sym_4681.aux_sym_10428
  have h_step_37475 := aux_sym_4681.aux_sym_1356
  have hSC := aux_sym_4681.aux_sym_9046
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', AuxNs1031 π ψ ∧ aux_sym_9908 ψ ε ε'' := by
    refine aux_sym_4681.aux_sym_4349 (d + 2) _ ⟨1, ε, ?_, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [aux_sym_160, aux_sym_133]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, h_step_6688⟩
      obtain ⟨σ, hσ⟩ := (h_step_37475 (d + 2) a b).1 hab
      have aux_sym_8036 : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (aux_sym_159 (ε'' a))),
        ((h_step_37475 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_⟩
      refine ((hC d V ε).2.1 ψ ε'' h_step_6688).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
      · rw [Function.update_of_ne aux_sym_8036.symm, Function.update_self]
      · rw [Function.update_self]
      · intro i hia hib
        rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, h_step_6688⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have h_step_13132 : ∀ v g, auxDef_106 ε' v g = auxDef_106 ε'' v g := by
    refine aux_eq_lem_5709 hW φ fun v i => ?_
    rw [h_step_29316 v i, (h_step_6688.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have h_step_39582 : ∀ i, aux_sym_159 (ε' i) = aux_sym_159 (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, h_step_13132]
  suffices h_step_5968 : ∀ i, ε' (π i) = ε'' (π i) by
    have : ε' = ε'' := funext fun k => by simpa using h_step_5968 (π⁻¹ k)
    rw [this]
    exact h_step_6688
  intro i
  by_cases hnd : (ε'' (π i)).IsDiag
  swap
  · exact aux_eq_lem_6010 hC hnd (h_step_39582 _)
  have h_step_320 : (ε' (π i)).IsDiag := by
    by_contra h
    rw [aux_eq_lem_6010 hC h (h_step_39582 _).symm] at hnd
    exact h hnd
  obtain ⟨c, h_step_5317⟩ : ∃ c, φ (gen i) = c⁻¹ * gen (π i) * c := ⟨_, hφ i⟩
  have hdi : (ε i).IsDiag := by
    apply aux_lem_1357
    ext v
    rw [Perm.coe_one, id_eq, ← ((hW d V ε v).2.2.2.1 i).1, ← (h_step_6688.2 v (gen i)).1, h_step_5317]
    refine aux_eq_lem_2544 hW ε'' v c (π i) ?_
    rw [aux_eq_lem_1136 hnd, Perm.coe_one, id_eq]
  obtain ⟨w, hwi⟩ : ∃ w, w ∈ ε i := by
    induction h : ε i using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have h' := h_step_7790 i hdi w hwi
  have hgen : gen i ≠ (1 : Order.aux_sym_348 (d + 2)) := by
    intro h
    rw [h, map_one, (hW d V ε' w).2.2.1] at h'
    exact h' rfl
  have h'' : aux_sym_310 ε'' w (φ (gen i)) ≠ 1 := by
    intro h
    have := ((h_step_6688.2 w (gen i)).2.1).1 h
    simp only [((hW d V ε w).2.2.2.1 i).2, hwi, ↓reduceIte] at this
    exact hgen this
  have hx'' : auxDef_106 ε'' w c⁻¹ ∈ ε'' (π i) := by
    by_contra hx
    exact h'' (h_step_5317 ▸ aux_eq_lem_9177 hW ε'' w c (π i) hx)
  have hx' : auxDef_106 ε'' w c⁻¹ ∈ ε' (π i) := by
    rw [← h_step_13132]
    by_contra hx
    exact h' (h_step_5317 ▸ aux_eq_lem_9177 hW ε' w c (π i) hx)
  rw [aux_eq_lem_11584 hnd hx'', aux_eq_lem_11584 h_step_320 hx']

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
