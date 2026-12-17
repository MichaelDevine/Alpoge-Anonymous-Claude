import Proofs.Matrix.MatrixDetSubmoduleNeZero20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs5875.aux_sym_8996
open Matrix aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.AuxNs30 Set Filter MvPolynomial
open aux_sym_2832 (aux_sym_267)
open aux_sym_3620 (AuxNs781)
theorem of_mvpoly_lem_79 {ι κ : Type} [Finite κ] (P : ι → MvPolynomial κ ℂ) :
    ∃ T : Finset ι, ∀ x i, eval x (P i) ≠ 0 → ∃ j ∈ T, eval x (P j) ≠ 0 := by
  classical
  obtain ⟨T, t, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (range P)))
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 (t.trans_eq image_univ.symm)
  exact ⟨T, fun x i n => by_contra fun u => n ((e.le.trans (Ideal.span_le (I := RingHom.ker (eval x)).2 fun f w =>
    let ⟨j, a, b⟩ := Finset.mem_image.1 w; b ▸ not_not.1 fun z => u ⟨j, a, z⟩)) (Ideal.subset_span ⟨i, rfl⟩))⟩
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)} {k c : ℕ} {F : aux_sym_2504 D μ₀ → ℂ}
  {H : ℕ → aux_sym_3583 n ℚ → Prop}
variable (D μ₀ Γ H) in
def aux_sym_3875 (k c : ℕ) : Submodule ℂ (aux_sym_2504 D μ₀ → ℂ) := .span ℂ {F | ∃ χ, H c χ ∧ AuxNs2025 D μ₀ Γ k χ F}
variable (D μ₀ Γ H) in
def aux_sym_3413 (δ : ℕ) : Set (aux_sym_3583 n ℂ → ℂ) := {F | ∃ k ≤ δ, ∃ (s : Finset (aux_sym_3583 n ℚ)) (f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ),
  (∀ χ ∈ s, H δ χ ∧ AuxNs2025 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, AuxNs564 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
theorem eventually_filter_mem_lem_7 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) {χ} (h : F ∈ AuxNs54 D μ₀ Γ k χ) : ∀ᶠ c in atTop, F ∈ aux_sym_3875 D μ₀ Γ H k c := by
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ u => (ht χ).mono fun _ v => Submodule.subset_span ⟨χ, v, u.1⟩
  | zero => exact .of_forall fun _ => zero_mem _
  | add _ _ _ _ h h' => exact (h.and h').mono fun _ u => add_mem u.1 u.2
  | smul z _ _ h => exact h.mono fun _ => Submodule.smul_mem _ z
theorem aux_iff_lem_1956 (x : AuxStruct232 D μ₀) (h : F ∈ aux_sym_3875 D μ₀ Γ H k c) (l : k ≤ c) :
    ∃ Φ ∈ aux_sym_3413 D.aux_decl_417 μ₀ Γ H c, ∀ μ B, AuxNs564 D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (aux_sym_3583 n ℚ)) (f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ), (∀ χ ∈ s, H c χ ∧ AuxNs2025 D μ₀ Γ k χ (f χ)) ∧
      F = ∑ χ ∈ s, f χ := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ u => ⟨{χ}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨(p χ u).1, by simpa using of_complex_lem_735 (p χ u).2 (p χ u).2 z 0⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      exacts [⟨(p χ v).1, by simpa using of_complex_lem_735 (p χ v).2 (p' χ v').2 1 1⟩, p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
  have q : ∀ μ B, AuxNs564 D μ₀ μ B → ((if ∀ B, AuxNs564 D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := x.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).2.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, l, s, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1, (p χ o).2.2, (p χ o).2.3, (p χ o).2.4, (p χ o).2.5⟩, fun _ _ y v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
variable {κ : Type} [Fintype κ] {G : κ → aux_sym_2504 D μ₀ → ℂ}
theorem card_prod_mem_of_multiset_lem (h : ∀ i, ∃ χ, G i ∈ AuxNs54 D μ₀ Γ k χ) (i₀) (α : Multiset κ) : ∃ χ, G i₀ * (α.map G).prod ∈ AuxNs54 D μ₀ Γ (k * (α.card + 1)) χ := by
  induction α using Multiset.induction with
  | empty => simpa using h i₀
  | cons i α ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm (G i), Multiset.card_cons, mul_add_one]
    exact ih.elim fun _ u => (h i).elim fun _ v => ⟨_, aux_mem_lem_962 u v⟩
theorem mvpoly_complex_mem_lem (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (h : ∀ i, ∃ χ, G i ∈ AuxNs54 D μ₀ Γ k χ) (i₀) (d : ℕ) : ∀ᶠ c in atTop, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous d →
    (fun B => G i₀ B * eval (G · B) P) ∈ aux_sym_3875 D μ₀ Γ H (k * (d + 1)) c := by
  classical
  refine ((eventually_all_finite (Finsupp.finite_of_degree_eq d)).2 fun α _ => (card_prod_mem_of_multiset_lem h i₀ α.toMultiset).elim fun _ => eventually_filter_mem_lem_7 ht).mono
    fun c u P p => ?_
  have d' : ∀ α ∈ P.support, α.degree = d := fun α v => by_contra fun z => mem_support_iff.1 v (p.coeff_eq_zero z)
  convert sum_mem fun α v => Submodule.smul_mem _ (P.coeff α) (show _ ∈ aux_sym_3875 D μ₀ Γ H (k * (d + 1)) c by
    have := u α (d' α v); rwa [Finsupp.card_toMultiset, show α.sum (fun _ => id) = d from d' α v] at this) using 1
  ext B
  simp [eval_eq, Finset.mul_sum, Finset.prod_multiset_map_count, mul_left_comm]
variable {B₀ : aux_sym_2504 D μ₀} {k₀ χ₀ E} (K : AuxNs411 B₀ k₀ χ₀ E) (A : AuxNs326 D μ₀ Γ) {Θ : aux_sym_3583 n ℂ → κ → ℂ}
  (aux_sym_5355 : ∀ i, ∃ χ f, MatrixDetComplexStruct D μ₀ 0 χ f ∧ ∀ μ B, AuxNs564 D μ₀ μ B → f B = Θ μ i) (ne : ∀ μ ∈ aux_sym_94 D μ₀, Θ μ ≠ 0)
  (pa : ∀ γ ∈ Γ, ∀ μ ∈ aux_sym_94 D μ₀, aux_sym_9078.aux_sym_5591 (Θ μ) (Θ (aux_sym_7426 ℂ γ *ᵥ μ)))
include K A aux_sym_5355 ne pa
theorem aux_sym_138 {μ B} (y : AuxNs564 D μ₀ μ B) : ∃ (k : ℕ) (i₀ : κ) (G : κ → aux_sym_2504 D μ₀ → ℂ), (∀ i, ∃ χ, G i ∈ AuxNs54 D μ₀ Γ k χ) ∧ G i₀ B ≠ 0 ∧
    ∀ μ B, AuxNs564 D μ₀ μ B → G i₀ B ≠ 0 → aux_sym_9078.aux_sym_5591 (Θ μ) (G · B) := by
  choose χ f p q using aux_sym_5355
  obtain ⟨i₀, aux_sym_6691⟩ := Function.ne_iff.1 (ne μ y.1)
  obtain ⟨c, S⟩ := K.aux_sym_10448 A ((finite_range χ).insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := (eventually_all.2 fun i => K.eventually_filter_mem_lem_9 (Γ := Γ) (𝒳 := insert χ₀ (range χ)) ⟨aux_lem_11445 (p i), (p i).aux_sym_6938 μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) fun _ _ => rfl).exists
  have G := fun i => K.aux_sym_3303 (c := c) (m := 2 * c + m) (mem_insert _ _) (g i) (by omega) 0
  simp only [zero_add, pow_one] at G
  choose Φ a1 a2 using fun j i => K.aux_sym_5695 A (S _ K.fr) (K.aux_lem_9216 (K.aux_sym_6825 (K.aux_mem_lem_1621 (G i₀) j) (G i)) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨j, n⟩ : ∃ j, Φ j i₀ B ≠ 0 := by_contra fun c => by
    have := aux_sym_3398 (z' := fun i : Empty => i.elim) (by simpa only [pow_zero, one_mul] using (a2 0 i₀ B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j i₀ B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.aux_decl_576 (G i₀) K.fr).1.aux_decl_176 A ⟨μ, y⟩ 1
    rw [this, Subgroup.coe_one, aux_eq_lem_9070, aux_eq_lem_3313, aux_sym_1759, Pi.mul_apply, q _ _ _ y] at i
    exact mul_ne_zero aux_sym_6691 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  refine ⟨_, i₀, Φ j, fun i => ⟨_, a1 j i⟩, n, fun μ B y n => ?_⟩
  have e : ∀ i, Φ j i B * Θ μ i₀ = Φ j i₀ B * Θ μ i := fun i => ((a2 j i B ⟨μ, y⟩).mul_right _).unique (by
    convert (a2 j i₀ B ⟨μ, y⟩).mul_right _ using 2 with t
    obtain ⟨μ', v, rfl, -⟩ := complex_eq_lem_753 A y t
    obtain ⟨s, -, w⟩ := pa _ t.out.2 _ v.1
    simp only [w, Pi.mul_apply, q _ _ _ v, Pi.smul_apply, smul_eq_mul]
    ring)
  have z : Θ μ i₀ ≠ 0 := fun z => ne μ y.1 (funext fun i => (mul_eq_zero.1 ((e i).symm.trans (mul_eq_zero_of_right _ z))).resolve_left n)
  exact ⟨_, div_ne_zero n z, funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ z]⟩
theorem aux_sym_2698 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (aux_sym_10622 : ∀ c, ∀ Φ ∈ aux_sym_3413 D.aux_decl_417 μ₀ Γ H c, ∀ p ∈ aux_sym_94 D μ₀, Φ p ≠ 0 → ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧
    ∀ μ ∈ aux_sym_94 D μ₀, Φ μ = 0 → eval (Θ μ) P = 0) (δ : ℕ) : ∀ᶠ c in atTop, ∀ P, AuxNs781 univ δ P → ∀ p ∈ aux_sym_94 D μ₀, eval (Θ p) P ≠ 0 →
      ∃ Φ ∈ aux_sym_3413 D.aux_decl_417 μ₀ Γ H c, Φ p ≠ 0 ∧ ∀ μ ∈ aux_sym_94 D μ₀, eval (Θ μ) P = 0 → Φ μ = 0 := by
  choose! β y using K.ex
  choose k i₀ G g1 g2 aux_sym_8244 using fun p : aux_sym_94 D μ₀ => aux_sym_138 K A aux_sym_5355 ne pa (y p p.2)
  choose Q aux_sym_1323 aux_sym_1492 using fun p : aux_sym_94 D μ₀ => show ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧ ∀ μ ∈ aux_sym_94 D μ₀, G p (i₀ p) (β μ) = 0 →
      eval (Θ μ) P = 0 by
    obtain ⟨c, u, l⟩ := (((g1 p (i₀ p)).elim fun _ => eventually_filter_mem_lem_7 ht).and (eventually_ge_atTop (k p))).exists
    obtain ⟨Φ, v, w⟩ := aux_iff_lem_1956 K.toAuxStruct232 u l
    exact (aux_sym_10622 c Φ v p p.2 (mt (w _ _ (y p p.2)).1 (g2 p))).imp fun P t => ⟨t.1, fun μ m z => t.2 μ m ((w _ _ (y μ m)).2 z)⟩
  obtain ⟨T, t⟩ := of_mvpoly_lem_79 Q
  refine (T.eventually_all.2 fun j _ => (eventually_all_finite (finite_le_nat δ)).2 fun d _ => (mvpoly_complex_mem_lem ht (g1 j) (i₀ j) d).and
    (eventually_ge_atTop (k j * (d + 1)))).mono fun c u P ⟨⟨d, l, h⟩, _⟩ p m z => ?_
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := t _ ⟨p, m⟩ (aux_sym_1323 _)
  obtain ⟨Φ, v, w⟩ := aux_iff_lem_1956 K.toAuxStruct232 ((u j aux_sym_7167 d l).1 P h) (u j aux_sym_7167 d l).2
  have e : ∀ μ ∈ aux_sym_94 D μ₀, Φ μ = 0 ↔ G j (i₀ j) (β μ) ≠ 0 → eval (Θ μ) P = 0 := fun μ m => by
    rw [w _ _ (y μ m), mul_eq_zero, or_iff_not_imp_left]
    refine imp_congr_right fun z => ?_
    obtain ⟨s, s0, e⟩ := aux_sym_8244 j _ _ (y μ m) z
    rw [e, aux_sym_2832.aux_lem_5346 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
  exact ⟨Φ, v, fun w => z ((e p m).1 w (mt (aux_sym_1492 j p m) aux_sym_4350)), fun μ m z => (e μ m).2 fun _ => z⟩
end AuxNs5875.aux_sym_8996
