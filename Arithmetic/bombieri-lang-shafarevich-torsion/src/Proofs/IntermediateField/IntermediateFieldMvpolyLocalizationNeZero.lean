import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly50
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace aux_sym_10004.AuxNs3998
open MvPolynomial hiding funext
open IntermediateField AuxNs
open aux_sym_10583 (aux_sym_138 aux_sym_79 le_of_intermediate_field_lem_6 aux_le_lem_7841)
open aux_sym_10004.AuxNs6173 (Lift aux_sym_7939 AuxNs5301 opt aux_sym_9845)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

theorem aeval_eval_ne_zero_of_mvpoly_lem_2 (hx : AlgebraicIndependent κ x) (a b : τ → aux_sym_7951 κ 2) (m : τ → ℕ)
    (h : ∀ i, (a i).IsHomogeneous (m i) ∧ (b i).IsHomogeneous (m i) ∧ b i ≠ 0) (P : MvPolynomial τ κ) :
    ∃ (N D : aux_sym_7951 κ 2) (n : ℕ), N.IsHomogeneous n ∧ D.IsHomogeneous n ∧ D ≠ 0 ∧
      aeval (fun i => aeval x (a i) / aeval x (b i)) P * aeval x D = aeval x N ∧
      ∀ y, eval y D ≠ 0 → eval (fun i => eval y (a i) / eval y (b i)) P * eval y D = eval y N := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, one_ne_zero, by simp, by simp⟩
  | add P Q p q =>
    obtain ⟨N, D, n, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := p
    obtain ⟨N', D', n', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := q
    refine ⟨N * D' + D * N', D * D', n + n', (a1.mul aux_sym_6691).add (a2.mul aux_sym_8407), a2.mul aux_sym_6691, mul_ne_zero a3 aux_sym_5404, ?_, fun y z => ?_⟩
    · simp only [map_add, map_mul, ← aux_sym_6438, ← aux_sym_9087]; ring
    · rw [map_mul] at z
      simp only [map_add, map_mul, ← aux_sym_6135 y (left_ne_zero_of_mul z), ← aux_sym_7089 y (right_ne_zero_of_mul z)]; ring
  | mul_X P i p =>
    obtain ⟨N, D, n, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := p
    refine ⟨N * a i, D * b i, n + m i, a1.mul (h i).1, a2.mul (h i).2.1, mul_ne_zero a3 (h i).2.2, ?_, fun y z => ?_⟩
    · rw [map_mul, map_mul, map_mul, aeval_X, mul_mul_mul_comm, aux_sym_6438, div_mul_cancel₀ _ ((map_ne_zero_iff _ hx).2 (h i).2.2)]
    · rw [map_mul] at z
      rw [map_mul, map_mul, map_mul, eval_X, mul_mul_mul_comm, aux_sym_6135 y (left_ne_zero_of_mul z),
        div_mul_cancel₀ _ (right_ne_zero_of_mul z)]
theorem le_of_alg_hom_prime_lem (hx : AlgebraicIndependent κ x) (a b E : Fin 3 → aux_sym_7951 κ 2) (h0 : ∀ i, a i ≠ 0 ∧ Prime (E i) ∧ E i ∣ a i)
    (h : ∀ i j, (E i ∣ a j → i = j) ∧ ¬ E i ∣ b j) (n : Fin 3 → ℤ) (c : κ)
    (e : ∏ i, (aeval x (a i) / aeval x (b i)) ^ n i = algebraMap κ Ω c) (i) : n i ≤ 0 := not_lt.1 fun p => by
  have a0 : ∀ i, aeval x (a i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 (h0 i).1
  have aux_sym_3389 : ∀ i, aeval x (b i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 fun z => (h i i).2 (z ▸ dvd_zero _)
  have c0 : c ≠ 0 := (map_ne_zero (algebraMap κ Ω)).1
    (e ▸ Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (div_ne_zero (a0 j) (aux_sym_3389 j)))
  have : ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat = C c * ∏ j, a j ^ (-n j).toNat * b j ^ (n j).toNat := hx (by
    rw [map_mul, aeval_C, ← e, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := a0 j
    have := aux_sym_3389 j
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (n j), zpow_sub₀ (div_ne_zero (a0 j) (aux_sym_3389 j)), Int.toNat_sub_toNat_neg]
    simp only [map_mul, map_pow, zpow_natCast, div_pow]
    field_simp)
  have d1 : E i ∣ ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat :=
    ((dvd_pow (h0 i).2.2 (by omega : (n i).toNat ≠ 0)).mul_right _).trans
      (Finset.dvd_prod_of_mem (fun j => a j ^ (n j).toNat * b j ^ (-n j).toNat) (Finset.mem_univ i))
  rw [this] at d1
  obtain ⟨j, -, hj⟩ := ((h0 i).2.1.dvd_finsetProd_iff _).1 ((c0.isUnit.map C).dvd_mul_left.1 d1)
  have hj := ((h0 i).2.1.dvd_or_dvd hj).resolve_right fun z => (h i j).2 ((h0 i).2.1.dvd_of_dvd_pow z)
  obtain rfl := (h i j).1 ((h0 i).2.1.dvd_of_dvd_pow hj)
  rw [show (-n i).toNat = 0 by omega, pow_zero] at hj
  exact (h0 i).2.1.not_dvd_one hj
theorem prime_eq_lem_4 {p : aux_sym_7951 κ 2 → Prop} (h : ∀ G, G ≠ 0 → ∃ E, Prime E ∧ p E ∧ ¬ E ∣ G) :
    ∃ E : ℕ → aux_sym_7951 κ 2, (∀ i, Prime (E i) ∧ p (E i)) ∧ ∀ i j, E i ∣ E j → i = j := by
  choose! aux_sym_8270 hn using h
  let G : ℕ → aux_sym_7951 κ 2 := fun n => (fun g => g * aux_sym_8270 g)^[n] 1
  have s : ∀ n, G (n + 1) = G n * aux_sym_8270 (G n) := fun n => Function.iterate_succ_apply' _ n _
  have aux_sym_6713 : ∀ n, G n ≠ 0 := fun n => by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => rw [s]; exact mul_ne_zero ih (hn _ ih).1.ne_zero
  have d : ∀ i j, i < j → ¬ aux_sym_8270 (G j) ∣ aux_sym_8270 (G i) := fun i j aux_sym_9412 z => (hn _ (aux_sym_6713 j)).2.2 (z.trans (by
    clear z
    induction j, aux_sym_9412 using Nat.le_induction with
    | base => rw [s]; exact dvd_mul_left _ _
    | succ j _ ih => rw [s]; exact ih.mul_right _))
  exact ⟨fun n => aux_sym_8270 (G n), fun i => ⟨(hn _ (aux_sym_6713 i)).1, (hn _ (aux_sym_6713 i)).2.1⟩, fun i j z => le_antisymm (not_lt.1 fun c => d _ _ c z)
    (not_lt.1 fun c => d _ _ c ((hn _ (aux_sym_6713 i)).1.associated_of_dvd (hn _ (aux_sym_6713 j)).1 z).symm.dvd)⟩
theorem aux_exists_lem_522 (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (x : Fin 3 → Ω),
    AlgebraicIndependent κ x ∧ ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := by
  haveI : Algebra.IsAlgebraic (aux_sym_7951 κ 2) (aux_sym_2504 κ) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have := ((IsTranscendenceBasis.mvPolynomial (Fin 3) κ).algebraMap_comp (A := aux_sym_2504 κ)).algebraMap_comp
    (A := AlgebraicClosure (aux_sym_2504 κ))
  exact ⟨AlgebraicClosure (aux_sym_2504 κ), inferInstance, inferInstance, inferInstance, _, this.1, this.isAlgebraic_field.1⟩
theorem aux_lem_22472 [IsAlgClosed κ] (aux_sym_1175 : algHomPrimeDef_11) {f : aux_sym_328 κ 2} {A : aux_sym_7951 κ 2} (p : AuxNs3358 f A) : AuxNs3358 f (f.pull A) :=
  ⟨(f.mvpoly_eq_lem_14 p.1).1, fun E e1 e2 => by
    obtain ⟨E', c1, -, c2⟩ := (aux_sym_1175.1 κ 2 f).1 E e1
    obtain ⟨q, m, aux_sym_1323, aux_sym_1492⟩ := p.2 E' c1 ((c2 A).1 e2)
    refine ⟨q, 0 + 1 + m, aux_sym_1323, ?_⟩
    rw [aux_sym_328.aux_eq_lem_181, aux_sym_328.aux_eq_lem_10283, aux_sym_328.aux_eq_lem_8236, aux_sym_328.aux_eq_lem_10283, aux_sym_328.aux_eq_lem_5227, aux_sym_328.aux_sym_3247]
    exact (c2 _).2 aux_sym_1492⟩
theorem of_intermediate_field_card_lem_2 {T : Type} [Fintype T] (W : IntermediateField κ Ω) (h : Algebra.trdeg κ W ≤ 2) (y : T → Ω)
    (a : Fintype.card T = 3) (b : ∀ t, y t ∈ W) : ¬ AlgebraicIndependent κ y := fun z => by
  have := (le_of_intermediate_field_lem_6 W y z fun t => isAlgebraic_algebraMap (⟨_, b t⟩ : W)).trans h
  rw [Cardinal.mk_fintype, a] at this
  norm_cast at this
theorem intermediate_field_aeval_le_lem (x0 : x 0 ≠ 0) : ∃ W : IntermediateField κ Ω, W ≤ adjoin κ (aux_sym_138 x) ∧ Algebra.trdeg κ W ≤ 2 ∧
    ∀ (a b : aux_sym_7951 κ 2) n, a.IsHomogeneous n → b.IsHomogeneous n → aeval x a / aeval x b ∈ W := by
  obtain ⟨W, hW⟩ : ∃ W, W = adjoin κ (Set.range fun i : Fin 2 => x i.succ / x 0) := ⟨_, rfl⟩
  have aux_sym_3055 : ∀ i, ((x 0)⁻¹ • x) i ∈ W := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show (x 0)⁻¹ * x 0 ∈ W
      rw [inv_mul_cancel₀ x0]
      exact W.one_mem
    · rw [hW]
      exact subset_adjoin _ _ ⟨i, div_eq_inv_mul _ _⟩
  have aux_sym_2416 : ∀ a : aux_sym_7951 κ 2, aeval ((x 0)⁻¹ • x) a ∈ W := fun a =>
    aux_sym_10583.aeval_mem_of_mvpoly_alg_hom_lem_2 W.toSubfield.toSubring aux_sym_3055 fun _ => W.algebraMap_mem _
  refine ⟨W, ?_, ?_, fun a b n p q => ?_⟩
  · rw [hW]
    exact adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, rfl⟩)
  · rw [hW]
    exact (aux_le_lem_7841 _).trans (Cardinal.mk_range_le.trans_eq (by simp))
  · rw [← mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero x0)), ← AuxNs.aeval_eq_lem_68 p, ← AuxNs.aeval_eq_lem_68 q]
    exact div_mem (aux_sym_2416 a) (aux_sym_2416 b)

end
end aux_sym_10004.AuxNs3998
