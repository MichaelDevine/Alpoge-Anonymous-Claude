module
public import Proofs.NumberField.NumberFieldMvpolyFinrank48
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open aux_sym_4157 NumberField MvPolynomial Module

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : aux_sym_388 e P) :
    aux_sym_388 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem of_number_field_lem_19 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : numberFieldDef_210 g x v) : numberFieldDef_210 g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hlt⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun l _ => Height.zero_le_logHeight₁ (x l))
  gcongr

private def finsetDef_182 (σ : Type) [Fintype σ] : AuxNs343 σ where
  γ := Empty
  U := ∅
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem aux_lem_24496 (σ : Type) [Fintype σ] (g : ℕ) : (finsetDef_182 σ).AuxNs32 g :=
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim, fun _ => ⟨by simp [finsetDef_182], by simp [finsetDef_182]⟩⟩

private theorem aux_lem_26428 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (finsetDef_182 σ).aux_sym_6738 (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_univ l)⟩⟩

private theorem aux_le_lem_2474 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g d k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g] g + d) ≤ aux_sym_1727 G (g + d) := by
  have h1 : G^[g] g + d ≤ G^[g + 1] (g + d) :=
    hG.aux_sym_266 (hG.aux_sym_3857 le_rfl (Nat.le_add_right g d)) ((Nat.le_add_left d g).trans (hG.aux_sym_582 g _))
  refine (hG.aux_le_lem_9759 (k + 1) h1).trans (hG.aux_le_lem_5661 ?_)
  have h2 : (g + d + 1) + (g + d + 1) ≤ G^[2] (g + d) :=
    hG.aux_sym_266 (by rw [Function.iterate_one]; exact hG.aux_sym_117 (g + d))
      (by rw [Function.iterate_one]; exact hG.aux_sym_117 (g + d))
  have h3 : G^[2] (g + d) ≤ G^[99] (g + d) := hG.aux_sym_3857 (by norm_num) le_rfl
  omega

private theorem aux_le_lem_7230 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ aux_sym_1727 G g :=
  hG.aux_le_lem_5661 (by have := hG.aux_le_lem_9459 99 g; omega)

theorem aux_lem_24406 : auxDef_3368 := by
  intro G G' aux_sym_5952 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := aux_sym_5952.1
  have h_step_33590 : ∀ b, aux_sym_1727 G b ≤ G' b := fun b => by simpa using aux_sym_5952.2 b
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h1
    linarith
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g] g + finrank ℚ F := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, (G (G^[k] E) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hD) hH
    have : G (G^[k] E) ≤ G' (g + finrank ℚ F) := by
      rw [← Function.iterate_succ_apply' G k E, hE]; exact (aux_le_lem_2474 hG hk).trans (h_step_33590 _)
    exact_mod_cast this
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.aux_sym_582 k E
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : AuxNs343 σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.AuxNs32 (G^[i] g) →
      S.aux_sym_6738 c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      aux_sym_6190 (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G^[i + 1] g) ∧
        S'.aux_sym_6738 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.aux_sym_582 i g
    have hd' : G^[i] g + finrank ℚ F ≤ G^[k] E :=
      hE ▸ (Nat.add_le_add_right (hG.aux_sym_3857 (by omega) le_rfl) _).trans (hG.aux_sym_582 k _)
    have hr : (1 : ℝ) ≤ (G^[k] E : ℕ) * (1 / (G^[k] E : ℝ)) := by rw [mul_one_div_cancel (hpos k).ne']
    rw [Function.iterate_succ_apply']
    exact level (G^[i] g) σ ν ρ S (hcard.trans hgi) (fun l => aux_sym_6714 hgi (hρ l)) hS F (G^[k] E) _ hd' hr
      x v c hT hc (of_number_field_lem_19 hgi hV) (hm k hk) hcj
  have key : ∀ (k i : ℕ) (S : AuxNs343 σ) (c : S.γ → F), k ≤ g → S.T.card ≤ k → i + S.T.card ≤ g →
      S.AuxNs32 (G^[i] g) → S.aux_sym_6738 c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      aux_sym_6190 (G^[g + 1] g) (x ∘ .inl) := by
    intro k
    induction k with
    | zero =>
      intro i S c hk aux_sym_4786 hi hS hc hcj
      rcases step 0 i S c hk hi hS hc hcj with h | ⟨S', c', -, -, -, hlt⟩
      · exact aux_lem_7501 (hG.aux_sym_3857 (by omega) le_rfl) h
      · omega
    | succ k ih =>
      intro i S c hk h_step_35489 hi hS hc hcj
      rcases step (k + 1) i S c hk hi hS hc hcj with h | ⟨S', c', hS', hc', h_step_47603, hlt⟩
      · exact aux_lem_7501 (hG.aux_sym_3857 (by omega) le_rfl) h
      refine ih (i + 1) S' c' (by omega) (by omega) (by omega) hS' hc' fun j => ?_
      have aux_sym_8036 := (hpos (k + 1)).ne'
      rw [← Function.iterate_succ_apply' G k E]
      calc (G^[k + 1] E : ℝ) * ht (c' j) ≤ (G^[k + 1] E : ℝ) * (1 / (G^[k + 1] E : ℝ) * ∑ l, ht (x l)) :=
            mul_le_mul_of_nonneg_left (h_step_47603 j) (hpos _).le
        _ = ∑ l, ht (x l) := by field_simp
  have h0 := key (Fintype.card σ) 0 (finsetDef_182 σ) (fun j => j.elim) hσ (by simp [finsetDef_182])
    (by simpa [finsetDef_182] using hσ) (aux_lem_24496 σ _) (aux_lem_26428 _) (fun j => j.elim)
  exact aux_lem_7501 ((aux_le_lem_7230 hG le_rfl).trans (h_step_33590 g)) h0

end aux_sym_5167.V.aux_sym_7037.AuxNs279
