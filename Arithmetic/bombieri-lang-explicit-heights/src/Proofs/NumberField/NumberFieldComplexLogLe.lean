import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly131

noncomputable section

namespace aux_sym_5167.AuxNs5782

open NumberField Module Height V.aux_sym_956

namespace AuxNs6086

theorem log_le_lem_338 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem le_of_number_field_lem_20 {F : Type} [Field F] [NumberField F] {N : ℕ} (y : Fin N → F) (t : F) {b : Fin N}
    (hb : y b ≠ 0) : logHeight y ≤ logHeight (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) := by
  rw [← logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have e : (y b)⁻¹ • y = (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) ∘ fun j => j.succ.succ := by
    funext j
    simp
  rw [e]
  exact logHeight_comp_le _ _

end AuxNs6086

open AuxNs6086 in
theorem aux_lem_5706 : AuxNs6086 := by
  intro _ h_step_54773 hDL h_step_43054 hS h_step_52494 hPG
  obtain ⟨E, hE, h_step_46745⟩ := aux_lem_23198 hDL h_step_43054
  obtain ⟨c, hc, P, hP, hPs⟩ := hS
  let Q : ((ℕ × AuxNs44 × List AuxNs44 × List AuxNs44) × ℕ) × (List ℕ × ℕ) → Prop := fun q =>
    ∀ b < q.1.1.1, P ((q.1.1.1 + 1, E (q.1.1, b)), q.2.1.getD b 0) ∧ c (q.2.1.getD b 0) q.1.2 ≤ q.2.2
  have hgd : Computable fun r : (((ℕ × AuxNs44 × List AuxNs44 × List AuxNs44) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      r.1.2.1.getD r.2 0 :=
    (Primrec.list_getD 0).to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have h_step_21392 : Computable fun r : (((ℕ × AuxNs44 × List AuxNs44 × List AuxNs44) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) :=
    ((Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
      (hE.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))).pair hgd
  have hQ : REPred Q :=
    h_step_54773.computable_fld (P := fun r : (((ℕ × AuxNs44 × List AuxNs44 × List AuxNs44) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      P ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) ∧ c (r.1.2.1.getD r.2 0) r.1.1.2 ≤ r.1.2.2)
      (n := fun q => q.1.1.1) (h_step_54773.and (h_step_54773.comp hP h_step_21392) (ComputablePred.to_re (le_of_computable_lem_5
        (hc.comp hgd (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  obtain ⟨g, hg, h_step_16691⟩ := h_step_54773.choice hQ
  refine ⟨fun a => (g a).map Prod.snd, hg.map (Computable.snd.comp Computable.snd), ?_⟩
  intro N w G H θ hw hθ hG hH hyp d
  have hgen : ∀ b < N, ∃ s, P ((N + 1, E ((N, w, G, H), b)), s) := fun b hb =>
    (hPs (N + 1) (E ((N, w, G, H), b))).2 fun x hx =>
      of_poly_complex_lem_11 h_step_52494 hPG hDL h_step_43054 hw hθ hG hH hyp hb ((h_step_46745 _ x).mpr hx)
  choose s hs using fun b : Fin N => hgen b b.2
  have hex : Q (((N, w, G, H), d), (List.ofFn s, ∑ b : Fin N, c (s b) d)) := by
    intro b hb
    dsimp only
    have e : (List.ofFn s).getD b 0 = s ⟨b, hb⟩ := by simp [List.getD_eq_getElem?_getD, hb]
    rw [e]
    exact ⟨hs ⟨b, hb⟩, Finset.single_le_sum (f := fun b => c (s b) d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)⟩
  have hdom : (g ((N, w, G, H), d)).Dom := (h_step_16691 _).2 ⟨_, hex⟩
  have hp := Part.get_mem hdom
  set p := (g ((N, w, G, H), d)).get hdom
  have hQp := (h_step_16691 _).1 p hp
  refine ⟨p.2, Part.mem_map Prod.snd hp, ?_⟩
  intro F _ _ t hd ht y hy
  obtain ⟨h_step_55440, h_step_8828⟩ := hy
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (log_le_lem_338 F)
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨hPb, hcb⟩ := hQp b b.2
  obtain ⟨σ, hσ⟩ := aux_eq_lem_4518 (F := F) (t := t) (θ := θ) hw (by rw [aeval_eq_lem_17]; exact ht) (by rw [aeval_eq_lem_17]; exact hθ)
  set y' : Fin (N + 1) → F := Fin.cons t ((y b)⁻¹ • y) with hy'
  set zc : Fin N → ℂ := (σ (y b))⁻¹ • (σ ∘ y) with aux_sym_1439
  let x : ℕ → ℂ := fun i => if h : i < N + 1 then σ (y' ⟨i, h⟩) else 0
  have hx0 : x 0 = σ t := by simp [x, y']
  have hxs : ∀ j : Fin N, x (j + 1) = zc j := fun j => by
    have hj : (j : ℕ) + 1 < N + 1 := by omega
    simp only [x, hj, ↓reduceDIte]
    show σ (y' j.succ) = _
    simp [y', zc, map_inv₀]
  have aux_sym_6778 : trunc N x = aux_sym_283 θ zc := by
    rw [eq_of_complex_lem_378, hx0, hσ]
    congr 1
    funext j
    exact hxs j
  have aux_sym_5060 : ∀ e : AuxNs44, e.val (aux_sym_283 θ (σ ∘ y)) = σ (e.val (aux_sym_283 t y)) := fun e => by
    rw [aux_eq_lem_13763]
    congr 1
    funext i
    rw [Function.comp_apply, aux_eq_lem_221 _ (map_zero σ), hσ]
  have h_step_20271 : σ (y b) ≠ 0 := (map_ne_zero σ).mpr hb
  have h_step_1650 : σ ∘ y = σ (y b) • zc := by
    funext j
    simp only [aux_sym_1439, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ h_step_20271, one_mul]
  have h_step_21571 : zc ∈ zerosOf_2 θ N G := hG _ _ fun e he => by
    show e.val (aux_sym_283 θ (σ ∘ y)) = 0
    rw [aux_sym_5060, show e.val (aux_sym_283 t y) = 0 from h_step_55440 e he, map_zero]
  have h_step_44395 : ∃ e ∈ H, e.val (aux_sym_283 θ zc) ≠ 0 := by
    by_contra h
    push Not at h
    have h' := hH (σ (y b)) zc h
    rw [← h_step_1650] at h'
    exact h_step_8828 fun e he => (map_eq_zero σ).mp ((aux_sym_5060 e).symm.trans (h' e he))
  have hx : AuxStruct121 ((N, w, G, H), b) x := by
    show (w.val fun _ => x 0) = 0 ∧ (∀ e ∈ G, e.val (trunc N x) = 0) ∧ (∃ e ∈ H, e.val (trunc N x) ≠ 0) ∧
      x (b + 1) = 1
    rw [aux_sym_6778, hx0, hσ, hxs b]
    exact ⟨hθ, h_step_21571, h_step_44395, by simp [zc, h_step_20271]⟩
  have aux_sym_8976 := (hPs (N + 1) (E ((N, w, G, H), b))).1 _ hPb x ((h_step_46745 _ x).mp hx) F σ y'
    fun j => by simp only [x, j.2, ↓reduceDIte, Fin.eta]
  rw [hd] at aux_sym_8976
  calc logHeight y ≤ logHeight (Fin.cons 1 y' : Fin (N + 1 + 1) → F) := le_of_number_field_lem_20 y t hb
    _ ≤ _ := aux_sym_8976
    _ ≤ p.2 * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (log_le_lem_338 F)

end aux_sym_5167.AuxNs5782
