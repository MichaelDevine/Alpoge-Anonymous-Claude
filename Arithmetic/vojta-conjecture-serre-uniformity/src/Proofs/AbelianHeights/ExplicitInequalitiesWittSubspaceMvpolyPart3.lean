import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open NumberField MvPolynomial Module Arithmetic2.V
open AbcStatement (ht)
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 jump CoreArithmeticNs78 Bounded2 Exceptional MatrixLinearStateNs IsCardExistsPred100)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem polynomial_rings_le_lem_1326 {σ : Type} {S : MatrixLinearStateNs σ} {g g' : ℕ} (h : g ≤ g') (hS : S.PolynomialRingsNs10 g) : S.PolynomialRingsNs10 g' :=
  ⟨hS.1.trans h, fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.2.1 j), fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.2.2 i)⟩

private theorem artin_galois_prop_lem_690 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (core_arithmetic_eq_lem_15176 : EffectiveForm.IsMvpolyPolyLogHeightExistsPred58 g x v) : EffectiveForm.IsMvpolyPolyLogHeightExistsPred58 g' x v := by
  obtain ⟨a, b, ha, hb, hs⟩ := core_arithmetic_eq_lem_15176
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hs⟩
  have h0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => by positivity
  have hg : ((g : ℝ) + 1) ≤ (g' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hg) h0

private def core_arithmetic_le_lem_104 (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[2])^[i] g

private theorem mono_le_lem_12 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : Monotone (core_arithmetic_le_lem_104 G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [core_arithmetic_le_lem_104, Function.iterate_succ_apply']
    exact hG.core_arithmetic_le_lem_262 2 _

private theorem abelian_heights_le_lem_1068 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g i : ℕ} (hi : i ≤ g + 1) :
    G^[99] (core_arithmetic_le_lem_104 G g i) ≤ jump G g := by
  have hrec : G^[99] (core_arithmetic_le_lem_104 G g (g + 1)) ≤ jump G g := by
    refine hG.core_arithmetic_le_lem_1724 ?_ (hG.core_arithmetic_le_lem_262 99 g) fun j _ => ?_
    · have := hG.artin_galois_le_lem_3310 97 g
      omega
    · simp only [core_arithmetic_le_lem_104, Function.iterate_succ_apply']
      exact hG.core_arithmetic_le_lem_2330 (i := 2) (j := 99) (by norm_num) le_rfl
  exact (hG.core_arithmetic_le_lem_2330 le_rfl (mono_le_lem_12 hG g hi)).trans hrec

private theorem polynomial_rings_le_lem_386 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g i : ℕ} (d : ℕ) (hi : i ≤ g + 1) :
    G^[99] (core_arithmetic_le_lem_104 G g i + d) ≤ jump G (g + d) := by
  have hrec : G^[99] (core_arithmetic_le_lem_104 G g (g + 1) + d) ≤ jump G (g + d) := by
    refine hG.core_arithmetic_le_lem_1724 (x := fun j => core_arithmetic_le_lem_104 G g j + d) ?_ (hG.core_arithmetic_le_lem_262 99 (g + d)) fun j _ => ?_
    · have := hG.artin_galois_le_lem_3310 97 (g + d)
      omega
    · simp only [core_arithmetic_le_lem_104, Function.iterate_succ_apply']
      have h₁ : (G^[2]) ((G^[2])^[j] g) ≤ G^[2] ((G^[2])^[j] g + d) :=
        hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)
      have h₂ : d ≤ G^[2] ((G^[2])^[j] g + d) :=
        (Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 2 _)
      exact hG.up (j := 99) (hG.log_le_lem_14 h₁ h₂) (by norm_num)
  exact (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.add_le_add_right (mono_le_lem_12 hG g hi) d)).trans hrec

theorem coreArithmeticDef_2498 : IsCoreArithmeticEqPred1928 := by
  intro h_eq_hyp_9320 G G' matrix_eq_zero_lem_168 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c htan h_le_hyp_8720 h_step_hyp_43232 h_ne_zero_hyp_102 hc
  have hG := matrix_eq_zero_lem_168.1
  have hJ' : ∀ b, jump G b ≤ G' b := fun b => by simpa using matrix_eq_zero_lem_168.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hr0 : 0 ≤ r := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (g + d) : (0 : ℝ) ≤ _) (le_of_lt (not_le.mp hneg))
    linarith
  have h_eq_hyp_7622 : ∀ y : F, 0 ≤ ht y := fun y => by unfold ht; positivity
  have log_height_finrank_log_le_lem_8 : ∀ i ≤ g + 1, G^[99] (core_arithmetic_le_lem_104 G g i) ≤ G' g := fun i hi => (abelian_heights_le_lem_1068 hG hi).trans (hJ' g)
  have h_finrank_le_hyp_52 : ∀ i ≤ g + 1, G (core_arithmetic_le_lem_104 G g i + d) ≤ G' (g + d) := fun i hi =>
    (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl).trans ((polynomial_rings_le_lem_386 hG d hi).trans (hJ' _))
  have hgd : g + d ≤ G' (g + d) :=
    (hG.core_arithmetic_le_lem_36 (g + d)).le.trans ((hG.core_arithmetic_le_lem_3312 _).trans (hJ' _))
  have tensorLiouvilleDef_128 : ∀ j, ht (c j) ≤ r * ∑ l, ht (x l) := fun j => by
    have hN : ((g + d : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hgd
    calc ht (c j) = 1 * ht (c j) := (one_mul _).symm
      _ ≤ ((g + d : ℕ) * r) * ht (c j) := mul_le_mul_of_nonneg_right hr (h_eq_hyp_7622 _)
      _ ≤ (G' (g + d) * r) * ht (c j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hr0) (h_eq_hyp_7622 _)
      _ = r * (G' (g + d) * ht (c j)) := by ring
      _ ≤ r * ∑ l, ht (x l) := mul_le_mul_of_nonneg_left (hc j) hr0
  suffices key : ∀ m i (S₁ : MatrixLinearStateNs σ) (c₁ : S₁.γ → F), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.PolynomialRingsNs10 (core_arithmetic_le_lem_104 G g i) → S₁.ArtinGaloisNs1958 c₁ (x ∘ .inl) → S₁.T.card ≤ S.T.card → (∀ j', ∃ j, c₁ j' = c j) →
      Exceptional (G' g) (x ∘ .inl) ∨ ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G' g) ∧ S'.ArtinGaloisNs1958 c' (x ∘ .inl) ∧
        (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by have := Finset.card_le_univ S.U; have := hS.1; omega) hS h_le_hyp_8720 le_rfl fun j => ⟨j, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ h_step_hyp_49412 hT₁ hc₁
  have hgi : g ≤ core_arithmetic_le_lem_104 G g i := mono_le_lem_12 hG g (Nat.zero_le i)
  have hi1 : i + 1 ≤ g + 1 := by omega
  have hnext : core_arithmetic_le_lem_104 G g (i + 1) = G (G (core_arithmetic_le_lem_104 G g i)) := by
    simp only [core_arithmetic_le_lem_104, Function.iterate_succ_apply']
    rfl
  have h_step_hyp_42304 : core_arithmetic_le_lem_104 G g (i + 1) ≤ G' g :=
    (hG.core_arithmetic_le_lem_262 99 _).trans (log_height_finrank_log_le_lem_8 _ hi1)
  have h_step_hyp_31806 : G (core_arithmetic_le_lem_104 G g i) ≤ G' g :=
    (hG.core_arithmetic_le_lem_36 (G (core_arithmetic_le_lem_104 G g i))).le.trans (hnext ▸ h_step_hyp_42304)
  have hσ : Fintype.card σ ≤ G (core_arithmetic_le_lem_104 G g i) := by
    have := Fintype.card_sum (α := σ) (β := ν)
    have := (hG.core_arithmetic_le_lem_36 (core_arithmetic_le_lem_104 G g i)).le
    omega
  have h_step_hyp_58950 : artinGaloisDef_10 (G (core_arithmetic_le_lem_104 G g i + d)) F ≤ artinGaloisDef_10 (G' (g + d)) F :=
    ((h_eq_hyp_9320 F).2.1 _ _ (h_finrank_le_hyp_52 i (by omega)))
  have h_log_hyp_560 : ((G (core_arithmetic_le_lem_104 G g i + d) : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast h_finrank_le_hyp_52 i (by omega)
  have core_arithmetic_exists_lem_630 := step (core_arithmetic_le_lem_104 G g i) σ ν ρ S₁ (hcard.trans hgi) (fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 hgi (hρ k)) hS₁ F
    (core_arithmetic_le_lem_104 G g i + d) r (by omega)
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hgi d) hr0))
    x v c₁ htan h_step_hyp_49412 (artin_galois_prop_lem_690 hgi h_step_hyp_43232) (h_step_hyp_58950.trans h_ne_zero_hyp_102)
    (fun j => by
      obtain ⟨j₀, prop_fld_236⟩ := hc₁ j
      rw [prop_fld_236]
      exact (mul_le_mul_of_nonneg_right h_log_hyp_560 (h_eq_hyp_7622 _)).trans (hc j₀))
  have h_step_hyp_47216 : ∀ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), (∀ j', ∃ j, c' j' = c₁ j) →
      ∀ j, ht (c' j) ≤ r * ∑ l, ht (x l) := fun S' c' hc' j => by
    obtain ⟨j₁, hj₁⟩ := hc' j
    obtain ⟨j₀, prop_fld_236⟩ := hc₁ j₁
    rw [hj₁, prop_fld_236]
    exact tensorLiouvilleDef_128 j₀
  have hsize' : ∀ (S' : MatrixLinearStateNs σ), S'.PolynomialRingsNs10 (G (G (core_arithmetic_le_lem_104 G g i))) → S'.PolynomialRingsNs10 (G' g) := fun S' h =>
    polynomial_rings_le_lem_1326 (hnext ▸ h_step_hyp_42304) h
  rcases core_arithmetic_exists_lem_630 with hE | hE | hR
  · exact Or.inl (abelian_heights_prop_lem_178 h_step_hyp_31806 hE)
  · obtain ⟨S', c', hS', h_step_hyp_21344, hc', hT'⟩ := (next (G (core_arithmetic_le_lem_104 G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (polynomial_rings_le_lem_1326 (hG.core_arithmetic_le_lem_36 _).le hS₁) h_step_hyp_49412).1 hE
    rcases hT' with hlt | ⟨h_step_hyp_61742, h_lt_hyp_1092⟩
    · exact Or.inr ⟨S', c', hsize' S' hS', h_step_hyp_21344, h_step_hyp_47216 S' c' hc', lt_of_lt_of_le hlt hT₁⟩
    · refine ih S'.U.card (hm ▸ h_lt_hyp_1092) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') h_step_hyp_21344 (h_step_hyp_61742 ▸ hT₁) ?_
      intro j'
      obtain ⟨j₁, hj₁⟩ := hc' j'
      obtain ⟨j₀, prop_fld_236⟩ := hc₁ j₁
      exact ⟨j₀, hj₁.trans prop_fld_236⟩
  · obtain ⟨S', c', hS', h_step_hyp_21344, hc', hlt⟩ := (next (G (core_arithmetic_le_lem_104 G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (polynomial_rings_le_lem_1326 (hG.core_arithmetic_le_lem_36 _).le hS₁) h_step_hyp_49412).2 (r * ∑ l, ht (x l)) hR
    refine Or.inr ⟨S', c', hsize' S' hS', h_step_hyp_21344, fun j' => ?_, lt_of_lt_of_le hlt hT₁⟩
    rcases hc' j' with ⟨j₁, hj₁⟩ | h
    · obtain ⟨j₀, prop_fld_236⟩ := hc₁ j₁
      rw [hj₁, prop_fld_236]
      exact tensorLiouvilleDef_128 j₀
    · exact h

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
