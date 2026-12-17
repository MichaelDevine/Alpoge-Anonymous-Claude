import Proofs.NumberField.NumberFieldFinrankRingHom10

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial Module AuxNs6291 AuxNs5946 AuxNs6225 NumberFieldFinrankNs8 AuxNs5782 Encodable V.aux_sym_956
open scoped Classical

namespace MvpolyFinrankNs2

theorem of_complex_lem_845 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : AuxNs680 b R) (le : b ≤ b') : AuxNs680 b' R :=
  let ⟨E, v, l, h⟩ := h; ⟨E, v, l.trans le, h⟩

theorem aux_le_lem_6851 {V : Type} (q : Prop) (u : V) : aux_sym_5460 (if q then 0 else X u : MvPolynomial V ℤ) ≤ 2 := by
  split_ifs
  · simp [aux_sym_5460]
  · simp [aux_sym_5460, support_X]

theorem i_sup_eq_lem_42 {k I ι : Type} [Zero k] [Finite I] [Finite ι] (g : k → ℝ) (h0 : g 0 = 0) (hg : ∀ c, 0 ≤ g c)
    (a : ι → k) (e : I → ι) (h : ∀ i ∉ Set.range e, a i = 0) : ⨆ i, g (a i) = ⨆ i, g (a (e i)) := by
  refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => hg _))
    (Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun i => g (a i)) (e i)) (Real.iSup_nonneg fun _ => hg _))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    exact le_ciSup (Finite.bddAbove_range fun i => g (a (e i))) i
  · rw [h i hi, h0]
    exact Real.iSup_nonneg fun _ => hg _

theorem aux_eq_lem_2977 {L Ω I ι : Type} [Field L] [Field Ω] [Algebra L Ω] [Finite I] [Finite ι] (τ : Ω) (a : ι → Ω) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) : aux_decl_389 L τ a = aux_decl_389 L τ fun i => a (e i) :=
  congrArg aux_sym_181 (funext fun b => congrArg Real.log
    (i_sup_eq_lem_42 (fun c => (b.1 c : ℝ)) (by simp) (fun _ => NNReal.coe_nonneg _) a e h))

theorem aux_eq_lem_14044 (hP : AuxNs9.AuxNs1230) {I ι : Type} [Finite I] [Finite ι] (a : ι → aux_sym_7787) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) {s : I → aux_sym_7787} (hs : ∀ i, a (e i) = s i) (h0 : s ≠ 0) : aux_decl_136 a = aux_decl_136 s := by
  obtain rfl : (fun i => a (e i)) = s := funext hs
  obtain ⟨E, _, _, _, T, hE⟩ := aux_lem_23551 hP ι a
  have h1 := ((hP.sum E T ι a hE).1 fun z => h0 (by rw [z]; rfl)).2
  have h2 := ((hP.sum E T I _ fun i => hE (e i)).1 h0).2
  rw [show (fun v : AbsoluteValue aux_sym_7787 ℝ => Real.log (⨆ i, v (a i))) = fun v => Real.log (⨆ i, v (a (e i))) from
    funext fun v => congrArg Real.log (i_sup_eq_lem_42 v v.map_zero v.nonneg a e h), h2] at h1
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem aux_ne_zero_lem_114 {k I : Type} [Zero k] {r : ℕ} (a : ℕ → k) (e : I → Fin r) (h : ∀ i ∉ Set.range e, a i = 0)
    (h0 : ∃ i < r, a i ≠ 0) : (fun i => a (e i)) ≠ 0 := by
  obtain ⟨i, hi, h0⟩ := h0
  intro z
  refine h0 (by_cases (p := ⟨i, hi⟩ ∈ Set.range e) (fun ⟨j, hj⟩ => ?_) (h ⟨i, hi⟩))
  have := congrFun z j
  rwa [hj] at this

variable {I J : Type} {r : ℕ} (aux_sym_8859 : I → Fin r) (h_step_38518 : J → Fin r)

def aux_sym_373 : I ⊕ J → ℕ := Sum.elim (fun i => 2 * aux_sym_8859 i) fun j => 2 * h_step_38518 j + 1

theorem aux_lt_lem_259 : ∀ v, aux_sym_373 aux_sym_8859 h_step_38518 v < 2 * r
  | .inl i => by have := (aux_sym_8859 i).2; simp only [aux_sym_373, Sum.elim_inl]; omega
  | .inr i => by have := (h_step_38518 i).2; simp only [aux_sym_373, Sum.elim_inr]; omega

theorem aux_injective_lem_155 (hI : aux_sym_8859.Injective) (aux_sym_5952 : h_step_38518.Injective) : (aux_sym_373 aux_sym_8859 h_step_38518).Injective := by
  rintro (i | i) (j | j) h <;> simp only [aux_sym_373, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hI (Fin.ext (by omega) : aux_sym_8859 i = aux_sym_8859 j)]
  · omega
  · omega
  · rw [aux_sym_5952 (Fin.ext (by omega) : h_step_38518 i = h_step_38518 j)]

theorem aux_sym_287 {k : Type} [Zero k] {x : ℕ → k} (h : ∀ u < 2 * r, u ∉ Set.range (aux_sym_373 aux_sym_8859 h_step_38518) → x u = 0) :
    (∀ i ∉ Set.range aux_sym_8859, x (2 * i) = 0) ∧ ∀ i ∉ Set.range h_step_38518, x (2 * i + 1) = 0 := by
  refine ⟨fun i hi => h _ (by omega) ?_, fun i hi => h _ (by omega) ?_⟩ <;> rintro ⟨j | j, hj⟩ <;>
    simp only [aux_sym_373, Sum.elim_inl, Sum.elim_inr] at hj
  · exact hi ⟨j, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact hi ⟨j, Fin.ext (by omega)⟩

theorem aux_sym_293 {G : ℕ → ℕ} (hG : MvpolyComplexCardStruct G) {R : (I ⊕ J → ℂ) → Prop} {c : ℕ} (h : AuxNs680 c R) : ∃ E : List AuxNs44,
    encode E ≤ G (G (c + G 2 + (2 * r + 1)) + 2 * r) ∧ ∀ x, Proj E r x ↔ R (x ∘ aux_sym_373 aux_sym_8859 h_step_38518) ∧
      ∀ u < 2 * r, u ∉ Set.range (aux_sym_373 aux_sym_8859 h_step_38518) → x u = 0 := by
  let e : I ⊕ J → Fin (2 * r) := fun v => ⟨_, aux_lt_lem_259 aux_sym_8859 h_step_38518 v⟩
  have h1 := hG.all (Fin (2 * r)) (Option (Fin (2 * r))) (fun o y => o.elim (R (y ∘ e)) fun u =>
    aeval y (if u.1 ∈ Set.range (aux_sym_373 aux_sym_8859 h_step_38518) then 0 else X u : MvPolynomial _ ℤ) = 0) (c + G 2 + (2 * r + 1))
    (by simp) fun o => by
      cases o with
      | none => exact of_complex_lem_845 (h.aux_sym_9758 e) (by omega)
      | some u => exact of_complex_lem_845 (hG.zero _ _ 2 (by convert aux_le_lem_6851 _ u)) (by omega)
  obtain ⟨E, le, hE⟩ := hG.order _ _ Fin.val _ (of_complex_lem_845 h1 (Nat.le_add_right _ (2 * r))) fun v => by omega
  refine ⟨E, le, fun x => ?_⟩
  have e1 (y : ℕ → ℂ) : (fun i => if i < 2 * r then x i else y i) ∘ (Fin.val : Fin (2 * r) → ℕ) = x ∘ Fin.val :=
    funext fun i => ite_eq_left i.2
  simp only [Proj, ← hE, e1, exists_const, Option.forall, Option.elim]
  refine and_congr Iff.rfl ⟨fun h u hu hr => ?_, fun h u => ?_⟩
  · have := h ⟨u, hu⟩
    rwa [ite_eq_right hr, aeval_X] at this
  · split_ifs with hr
    · exact map_zero _
    · rw [aeval_X]
      exact h u u.2 hr

theorem aux_sym_268 (I : Type) [Finite I] {r : ℕ} (h : Nat.card I ≤ r) : ∃ e : I → Fin r, e.Injective :=
  ⟨Fin.castLE h ∘ Finite.equivFin I, (Fin.castLE_injective h).comp (Finite.equivFin I).injective⟩

end MvpolyFinrankNs2

open MvpolyFinrankNs2 in
theorem aux_sym_10483 : auxDef_1275 := by
  rintro hP ⟨G, aux_sym_987, hG⟩ - - ⟨W, ⟨B, aux_sym_519, aux_sym_8287, hB⟩, hW⟩ - hS P _ I J _ _ R m h_step_14247 h_step_35111 ⟨c, aux_sym_6077, hc⟩ tm
  have aux_sym_1948 := AuxNs5212.of_computable_lem_20 aux_sym_519
  obtain ⟨r, tr, hr⟩ : ∃ r : P → ℕ, AuxNs5212 r ∧ ∀ π, r π = Nat.card (I π) + Nat.card (J π) :=
    ⟨_, h_step_14247.2.add h_step_35111.2, fun _ => rfl⟩
  replace aux_sym_6077 : AuxNs5212 (α := P) c := aux_sym_6077
  have t2 := (AuxNs5212.const 2).mul tr
  refine ⟨fun π => (B (G (G (c π + G 2 + (2 * r π + 1)) + 2 * r π) + r π + (m π + 1)) + 2).factorial,
    ((aux_sym_1948.comp (((aux_sym_987.comp ((aux_sym_987.comp ((aux_sym_6077.add (.const _)).add (t2.add (.const 1)))).add t2)).add tr).add
      (tm.add (.const 1)))).add (.const 2)).aux_decl_18.aux_decl_221, fun π hb σ s hs t ht' hR => ?_⟩
  obtain ⟨R', d, hR'⟩ := hc π
  have d' : AuxNs680 (c π) (R π) := by
    rcases isEmpty_or_nonempty (I π) with h | h
    · exact absurd (Subsingleton.elim _ _) hs
    have := d.aux_sym_9758 (Sum.elim Empty.elim id : Empty ⊕ (I π ⊕ J π) → I π ⊕ J π)
    convert this using 2 with y
    exact hR' (⟨⟩, y) _ ⟨trivial, rfl⟩
  obtain ⟨aux_sym_8859, hI⟩ := aux_sym_268 (I π) (r := r π) (by rw [hr]; omega)
  obtain ⟨h_step_38518, aux_sym_5952⟩ := aux_sym_268 (J π) (r := r π) (by rw [hr]; omega)
  obtain ⟨E, le, hE⟩ := aux_sym_293 aux_sym_8859 h_step_38518 hG d'
  let y : ℕ → aux_sym_7787 := Function.extend (aux_sym_373 aux_sym_8859 h_step_38518) (Sum.elim s t) 0
  have aux_sym_2778 (v) : y (aux_sym_373 aux_sym_8859 h_step_38518 v) = Sum.elim s t v := (aux_injective_lem_155 aux_sym_8859 h_step_38518 hI aux_sym_5952).extend_apply _ _ v
  have aux_sym_3129 (u) (h : u ∉ Set.range (aux_sym_373 aux_sym_8859 h_step_38518)) : y u = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨p1, p2⟩ := aux_sym_287 aux_sym_8859 h_step_38518 fun u _ => aux_sym_3129 u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨j₀, aux_sym_1391⟩ := Function.ne_iff.1 ht'
  have l1 : y (2 * aux_sym_8859 i₀) ≠ 0 := fun h => hi₀ ((aux_sym_2778 (.inl i₀)).symm.trans h)
  have aux_sym_1247 : y (2 * h_step_38518 j₀ + 1) ≠ 0 := fun h => aux_sym_1391 ((aux_sym_2778 (.inr j₀)).symm.trans h)
  obtain ⟨n, hn⟩ := hW E (r π) (m π + 1) (fun L τ b x aux_sym_3843 lx => by
      obtain ⟨hx, aux_sym_6799⟩ := (hE x).1 aux_sym_3843
      obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_287 aux_sym_8859 h_step_38518 aux_sym_6799
      rw [aux_eq_lem_2977 τ _ aux_sym_8859 aux_sym_1323, aux_eq_lem_2977 τ _ h_step_38518 aux_sym_1492]
      refine hb L τ b _ (aux_ne_zero_lem_114 (fun i => x (2 * i)) aux_sym_8859 aux_sym_1323 lx.1) _ (aux_ne_zero_lem_114 (fun i => x (2 * i + 1)) h_step_38518 aux_sym_1492 lx.2) ?_
      convert hx using 1
      funext v
      cases v <;> rfl) (σ ∘ y)
    ((hE _).2 ⟨by rwa [Function.comp_assoc, show y ∘ aux_sym_373 aux_sym_8859 h_step_38518 = _ from funext aux_sym_2778],
      fun u _ h => by rw [Function.comp, aux_sym_3129 u h, map_zero]⟩)
    ⟨⟨_, (aux_sym_8859 i₀).2, (map_ne_zero σ).2 l1⟩, _, (h_step_38518 j₀).2, (map_ne_zero σ).2 aux_sym_1247⟩
  have key := hS σ _ _ _ _ y ⟨⟨_, (aux_sym_8859 i₀).2, l1⟩, _, (h_step_38518 j₀).2, aux_sym_1247⟩ hn
  rw [aux_eq_lem_14044 hP _ aux_sym_8859 p1 (fun i => aux_sym_2778 (.inl i)) hs, aux_eq_lem_14044 hP _ h_step_38518 p2 (fun i => aux_sym_2778 (.inr i)) ht'] at key
  have h1 := (hP.part.1 _ _ (Sum.elim s t) (fun i : Fin (2 * r π) => y i) fun u => by
    by_cases h : u.1 ∈ Set.range (aux_sym_373 aux_sym_8859 h_step_38518)
    · obtain ⟨v, aux_sym_6589⟩ := h
      exact .inr (.inr ⟨v, by rw [← aux_sym_6589, aux_sym_2778]⟩)
    · exact .inl (aux_sym_3129 u h)).2
  refine key.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) ?_)
  exact Nat.cast_le.2 (Nat.factorial_le (Nat.add_le_add_right ((hB _).trans (aux_sym_8287 (by rw [aux_lem_7592]; omega))) 2))

end aux_sym_5167.aux_sym_7037
