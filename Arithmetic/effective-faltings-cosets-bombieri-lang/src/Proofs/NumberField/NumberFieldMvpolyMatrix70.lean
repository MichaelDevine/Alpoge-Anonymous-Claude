import Proofs.MvPolynomial.MvpolyMatrixLinearMap8
import Proofs.NumberField.NumberFieldMvpolyMatrixLe27

namespace AuxNs6749

open AuxNs2565 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem of_mvpoly_finset_lem_14 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : AuxNs46 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    AuxNs46 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, eq_of_mvpoly_lem_58, AuxNs336, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have h_step_22731 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => h_step_22731 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [h_step_22731])

private theorem mvpoly_finrank_le_lem_5 (h : AuxNs2475 e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, AuxNs46 f (fun b => aux_sym_124 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, AuxNs146 f (fun b => aux_sym_124 z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (aux_decl_650 v))
    {T : ℕ} (hd : AuxNs235 r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, aux_sym_270 Sum.isLeft n (R b)) → (∀ i ∉ A, aux_sym_270 (fun _ => ()) n (G i)) →
      AuxNs46 (Subtype.val : A → Z) G z → (aux_sym_302 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : aux_sym_302 e n ≤ T := (aux_le_lem_4631 e t _).trans hT
  have hs : n ≤ aux_sym_302 e n := aux_le_lem_4631 e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ aux_sym_270 aux_sym_55 (e n) H ∧
    aux_sym_124 (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, h_step_18726⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := mvpoly_aeval_ne_zero_lem_6 h0
      (by simpa using of_mvpoly_lem_327 (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) h_step_18726
    obtain ⟨G', h4, h5, s, aux_sym_10106⟩ := mvpoly_aeval_ne_zero_lem_30 h1 h2 h3
    refine ih (aux_sym_302 e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => aux_lem_30828 (hR b hb) hs) (fun i hi => ?_) (of_mvpoly_finset_lem_14 hz h5 aux_sym_10106) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact of_mvpoly_lem_327 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (aux_lem_30828 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact aux_lem_30828 (hG i (by simpa [his] using hi)) hs
  have h_step_7981 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := mvpoly_finset_le_lem_8 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_step_7981 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, aux_sym_8036⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ aux_sym_270 aux_sym_55 (e n) H).image (aux_sym_124 (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (mvpoly_le_lem_204 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, AuxNs558.aux_sym_124 _ this.2.1⟩)
  obtain ⟨H, h0, hH, h_step_18726⟩ | ⟨v, aux_sym_6589, hI⟩ := mvpoly_card_ne_zero_lem_5 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd h_step_18726 (aux_sym_8036 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (aux_decl_650 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (aux_sym_6589 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have aux_sym_10106 : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold aux_sym_302; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 aux_sym_10106) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_step_7981) h3]

theorem finrank_log_le_lem_3 (h : AuxNs2475 e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, aux_sym_270 Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, AuxNs46 f (fun b => aux_sym_124 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, AuxNs146 f (fun b => aux_sym_124 z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (aux_decl_650 v))
    (hd : AuxNs235 r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  mvpoly_finrank_le_lem_5 h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end AuxNs6749

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (auxDef_12653 (Fin g)))

def AuxNs3529 (q : ℕ) (F : auxDef_5114 (Fin g) → ℂ) : Prop :=
  AuxNs4011 Ω q F ∧ ∀ l ∈ L, aux_decl_655 q (aux_sym_10426 l) F = F

noncomputable def aux_sym_167 (r : ℕ) (t : auxDef_12653 (Fin g)) (a : auxDef_5114 (Fin g)) : ℂ :=
  aux_decl_655 1 (aux_sym_10426 t) (matrixComplexDef_110 Ω) ((r : ℝ) • a)

variable {L}

def AuxNs3684 (u : AddMonoid.End (auxDef_12653 (Fin g) ⧸ L)) (n : ℕ) (a a' : auxDef_12653 (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : auxDef_12653 (Fin g)) = ((n : ℚ)⁻¹ • a' : auxDef_12653 (Fin g))

def AuxNs2310 (σ : RingAut ℂ) (u : AddMonoid.End (auxDef_12653 (Fin g) ⧸ L))
    (F F' : auxDef_5114 (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', AuxNs3684 u n a a' → σ (F (aux_sym_10426 a)) = F' (aux_sym_10426 a')

end

structure AuxNs3983 (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (auxDef_12653 (Fin g))
  action : Γ →* AddMonoid.End (auxDef_12653 (Fin g) ⧸ lattice)
  aux_sym_5808 : AuxNs628 Ω
  ne_zero : k ≠ 0
  le : lattice ≤ auxDef_6338 _
  exponent : ∀ l ∈ auxDef_6338 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', AuxNs3684 (action σ) n a a' → AuxNs3684 (action σ) n b b' →
    σ.1 (complexExpDef_7 (auxDef_2073 a b : ℚ)) = complexExpDef_7 (auxDef_2073 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', AuxNs3529 Ω lattice (r ^ 2) F ∧
    AuxNs3529 Ω lattice (r ^ 2) F' ∧
    AuxNs2310 σ.1 (action σ) F F'

namespace AuxNs3983

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ)

def aux_decl_66 : Set (auxDef_12653 (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def AuxNs6579 (r : ℕ) : Prop := ∀ F, AuxNs3529 X.Ω X.lattice (r ^ 2) F →
  (∀ a : auxDef_12653 (Fin g), (a : auxDef_12653 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66 →
    F (aux_sym_10426 a) = 0) → F = 0

structure MatrixLinearMapComplexStruct2 (p : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    matrixComplexDef_131 X.Ω (aux_sym_10426 (p a)) = N *ᵥ matrixComplexDef_131 X.Ω (aux_sym_10426 a)
  adjoint : ∀ a b, auxDef_2073 (p a) b = auxDef_2073 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  aux_sym_940 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end AuxNs3983

def numberFieldFinrankComputableDef_8 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K),
  auxDef_10826 A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : AuxNs3983 (8 * auxDef_10826 A) 1 Γ),
    Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : algHomDef_172 A | IsOfFinAddOrder P ∧ ∀ s : auxDef_1946 K,
      s • P = P}.encard ≤ X.aux_decl_66.encard

def auxDef_7100 : Prop := ∀ g Γ (X : AuxNs3983 g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : AuxNs3983 (g * Γ.index) 1 ⊤, X.aux_decl_66.encard ≤ Y.aux_decl_66.encard

def auxDef_6928 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : AuxNs3983 g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.AuxNs6579 r → ∃ p, X.MatrixLinearMapComplexStruct2 p (H t).factorial ∧
    ∀ y ∈ X.aux_decl_66, ∃ a, (H t).factorial • y = (p a : auxDef_12653 (Fin g))

def auxDef_6425 : Prop := ∀ g k c Γ (X : AuxNs3983 g k Γ) p, c ≠ 0 → X.MatrixLinearMapComplexStruct2 p c →
  ∃ g' < g, ∃ Y : AuxNs3983 g' (k * k * c) Γ,
    {y ∈ X.aux_decl_66 | ∃ a, y = (p a : auxDef_12653 (Fin g))}.encard ≤ Y.aux_decl_66.encard

end AuxNs4304

end
