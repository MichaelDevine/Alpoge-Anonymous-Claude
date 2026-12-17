module
public import Proofs.NumberField.NumberFieldMvpolyFinrank48
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open aux_sym_4157 NumberField MvPolynomial Module

private theorem aux_sym_6714 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_7553 {σ : Type} {S : AuxNs343 σ} {g g' : ℕ} (h : g ≤ g') (hS : S.AuxNs32 g) : S.AuxNs32 g' :=
  ⟨hS.1.trans h, fun j => aux_sym_6714 h (hS.2.1 j), fun i => aux_sym_6714 h (hS.2.2 i)⟩

private theorem of_number_field_lem_19 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (aux_sym_6589 : numberFieldDef_210 g x v) : numberFieldDef_210 g' x v := by
  obtain ⟨a, b, ha, hb, hs⟩ := aux_sym_6589
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hs⟩
  have h0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => by positivity
  have hg : ((g : ℝ) + 1) ≤ (g' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hg) h0

private def aux_decl_373 (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[2])^[i] g

private theorem aux_mono_lem_8 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : Monotone (aux_decl_373 G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [aux_decl_373, Function.iterate_succ_apply']
    exact hG.aux_sym_582 2 _

private theorem aux_le_lem_9560 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g i : ℕ} (hi : i ≤ g + 1) :
    G^[99] (aux_decl_373 G g i) ≤ aux_sym_1727 G g := by
  have hrec : G^[99] (aux_decl_373 G g (g + 1)) ≤ aux_sym_1727 G g := by
    refine hG.aux_sym_2861 ?_ (hG.aux_sym_582 99 g) fun j _ => ?_
    · have := hG.aux_le_lem_9459 97 g
      omega
    · simp only [aux_decl_373, Function.iterate_succ_apply']
      exact hG.aux_sym_3857 (i := 2) (j := 99) (by norm_num) le_rfl
  exact (hG.aux_sym_3857 le_rfl (aux_mono_lem_8 hG g hi)).trans hrec

private theorem aux_le_lem_2055 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g + 1) :
    G^[99] (aux_decl_373 G g i + d) ≤ aux_sym_1727 G (g + d) := by
  have hrec : G^[99] (aux_decl_373 G g (g + 1) + d) ≤ aux_sym_1727 G (g + d) := by
    refine hG.aux_sym_2861 (x := fun j => aux_decl_373 G g j + d) ?_ (hG.aux_sym_582 99 (g + d)) fun j _ => ?_
    · have := hG.aux_le_lem_9459 97 (g + d)
      omega
    · simp only [aux_decl_373, Function.iterate_succ_apply']
      have h₁ : (G^[2]) ((G^[2])^[j] g) ≤ G^[2] ((G^[2])^[j] g + d) :=
        hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)
      have h₂ : d ≤ G^[2] ((G^[2])^[j] g + d) :=
        (Nat.le_add_left _ _).trans (hG.aux_sym_582 2 _)
      exact hG.up (j := 99) (hG.aux_sym_266 h₁ h₂) (by norm_num)
  exact (hG.aux_sym_3857 le_rfl (Nat.add_le_add_right (aux_mono_lem_8 hG g hi) d)).trans hrec

theorem aux_decl_928 : auxDef_9135 := by
  intro G G' aux_sym_5952 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c htan h_step_31185 h_step_38176 hdisc hc
  have hG := aux_sym_5952.1
  have hJ' : ∀ b, aux_sym_1727 G b ≤ G' b := fun b => by simpa using aux_sym_5952.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hd : finrank ℚ F ≤ d := by omega
  have hr0 : 0 ≤ r := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (g + d) : (0 : ℝ) ≤ _) (le_of_lt (not_le.mp hneg))
    linarith
  have h_step_43670 : ∀ y : F, 0 ≤ ht y := fun y => by unfold ht; positivity
  have h_step_1239 : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => h_step_43670 _
  have h_step_804 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have aux_sym_2965 : ∀ i ≤ g + 1, G^[99] (aux_decl_373 G g i) ≤ G' g := fun i hi => (aux_le_lem_9560 hG hi).trans (hJ' g)
  have h_step_16030 : ∀ i ≤ g + 1, G (aux_decl_373 G g i + d) ≤ G' (g + d) := fun i hi =>
    (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl).trans ((aux_le_lem_2055 hG d hi).trans (hJ' _))
  have hgd : g + d ≤ G' (g + d) :=
    (hG.aux_sym_117 (g + d)).le.trans ((hG.aux_sym_5424 _).trans (hJ' _))
  have aux_sym_6193 : ∀ j, ht (c j) ≤ r * ∑ l, ht (x l) := fun j => by
    have hN : ((g + d : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hgd
    calc ht (c j) = 1 * ht (c j) := (one_mul _).symm
      _ ≤ ((g + d : ℕ) * r) * ht (c j) := mul_le_mul_of_nonneg_right hr (h_step_43670 _)
      _ ≤ (G' (g + d) * r) * ht (c j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hr0) (h_step_43670 _)
      _ = r * (G' (g + d) * ht (c j)) := by ring
      _ ≤ r * ∑ l, ht (x l) := mul_le_mul_of_nonneg_left (hc j) hr0
  suffices key : ∀ m i (S₁ : AuxNs343 σ) (c₁ : S₁.γ → F), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.AuxNs32 (aux_decl_373 G g i) → S₁.aux_sym_6738 c₁ (x ∘ .inl) → S₁.T.card ≤ S.T.card → (∀ j', ∃ j, c₁ j' = c j) →
      aux_sym_6190 (G' g) (x ∘ .inl) ∨ ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G' g) ∧ S'.aux_sym_6738 c' (x ∘ .inl) ∧
        (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by have := Finset.card_le_univ S.U; have := hS.1; omega) hS h_step_31185 le_rfl fun j => ⟨j, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ h_step_43744 hT₁ hc₁
  have hgi : g ≤ aux_decl_373 G g i := aux_mono_lem_8 hG g (Nat.zero_le i)
  have hi1 : i + 1 ≤ g + 1 := by omega
  have hnext : aux_decl_373 G g (i + 1) = G (G (aux_decl_373 G g i)) := by
    simp only [aux_decl_373, Function.iterate_succ_apply']
    rfl
  have h_step_37324 : aux_decl_373 G g (i + 1) ≤ G' g :=
    (hG.aux_sym_582 99 _).trans (aux_sym_2965 _ hi1)
  have h_step_28050 : G (aux_decl_373 G g i) ≤ G' g :=
    (hG.aux_sym_117 (G (aux_decl_373 G g i))).le.trans (hnext ▸ h_step_37324)
  have hσ : Fintype.card σ ≤ G (aux_decl_373 G g i) := by
    have := Fintype.card_sum (α := σ) (β := ν)
    have := (hG.aux_sym_117 (aux_decl_373 G g i)).le
    omega
  have h_step_53500 : ((G (aux_decl_373 G g i + d) : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast h_step_16030 i (by omega)
  have aux_sym_5024 := step (aux_decl_373 G g i) σ ν ρ S₁ (hcard.trans hgi) (fun k => aux_sym_6714 hgi (hρ k)) hS₁ F
    (aux_decl_373 G g i + d) r (by omega)
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hgi d) hr0))
    x v c₁ htan h_step_43744 (of_number_field_lem_19 hgi h_step_38176)
    ((mul_le_mul_of_nonneg_right h_step_53500 h_step_804).trans hdisc)
    (fun j => by
      obtain ⟨j₀, aux_sym_1391⟩ := hc₁ j
      rw [aux_sym_1391]
      exact (mul_le_mul_of_nonneg_right h_step_53500 (h_step_43670 _)).trans (hc j₀))
  have h_step_41736 : ∀ (S' : AuxNs343 σ) (c' : S'.γ → F), (∀ j', ∃ j, c' j' = c₁ j) →
      ∀ j, ht (c' j) ≤ r * ∑ l, ht (x l) := fun S' c' hc' j => by
    obtain ⟨j₁, hj₁⟩ := hc' j
    obtain ⟨j₀, aux_sym_1391⟩ := hc₁ j₁
    rw [hj₁, aux_sym_1391]
    exact aux_sym_6193 j₀
  have hsize' : ∀ (S' : AuxNs343 σ), S'.AuxNs32 (G (G (aux_decl_373 G g i))) → S'.AuxNs32 (G' g) := fun S' h =>
    aux_sym_7553 (hnext ▸ h_step_37324) h
  rcases aux_sym_5024 with hE | hE | hR
  · exact Or.inl (aux_lem_7501 h_step_28050 hE)
  · obtain ⟨S', c', hS', h_step_18863, hc', hT'⟩ := (next (G (aux_decl_373 G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (aux_sym_7553 (hG.aux_sym_117 _).le hS₁) h_step_43744).1 hE
    rcases hT' with hlt | ⟨h_step_54640, h_step_26936⟩
    · exact Or.inr ⟨S', c', hsize' S' hS', h_step_18863, h_step_41736 S' c' hc', lt_of_lt_of_le hlt hT₁⟩
    · refine ih S'.U.card (hm ▸ h_step_26936) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') h_step_18863 (h_step_54640 ▸ hT₁) ?_
      intro j'
      obtain ⟨j₁, hj₁⟩ := hc' j'
      obtain ⟨j₀, aux_sym_1391⟩ := hc₁ j₁
      exact ⟨j₀, hj₁.trans aux_sym_1391⟩
  · obtain ⟨S', c', hS', h_step_18863, hc', hlt⟩ := (next (G (aux_decl_373 G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (aux_sym_7553 (hG.aux_sym_117 _).le hS₁) h_step_43744).2 (r * ∑ l, ht (x l)) hR
    refine Or.inr ⟨S', c', hsize' S' hS', h_step_18863, fun j' => ?_, lt_of_lt_of_le hlt hT₁⟩
    rcases hc' j' with ⟨j₁, hj₁⟩ | h
    · obtain ⟨j₀, aux_sym_1391⟩ := hc₁ j₁
      rw [hj₁, aux_sym_1391]
      exact aux_sym_6193 j₀
    · exact h

end aux_sym_5167.V.aux_sym_7037.AuxNs279
