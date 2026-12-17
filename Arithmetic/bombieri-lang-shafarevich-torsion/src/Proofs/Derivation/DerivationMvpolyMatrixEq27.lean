import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.NumberField.NumberFieldPlaceMvpoly27

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs2438
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

theorem aeval_eq_of_derivation_lem_3 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
    (d : Derivation ℚ L L) (x : ι → L) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem mvpoly_aeval_eq_of_derivation_lem_22 {K F ι : Type} [Field K] [CharZero K] [Field F] [Fintype ι]
    [DecidableEq ι] (z : aux_sym_5167.V.AuxStruct13 K F) (D : Derivation ℚ K K) (c : ι → K) (hc : ∀ l, c l ∈ z.A)
    (hD : ∀ l, D (c l) ∈ z.A) (q : MvPolynomial ι ℤ) :
    z.val (D (aeval c q)) = ∑ l, z.val (D (c l)) * aeval (z.val ∘ c) (pderiv l q) := by
  have hp : ∀ l, aeval c (pderiv l q) ∈ z.A := fun l => (aux_sym_10227 z c hc _).1
  rw [aeval_eq_of_derivation_lem_3, (sum_lem_4 z _ _ fun l _ => z.A.mul_mem (hp l) (hD l)).2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [aux_lem_585 z (hp l) (hD l), (aux_sym_10227 z c hc _).2, mul_comm]

theorem eq_of_mvpoly_aeval_lem_4 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : AuxNs332 ρ x v) (s : σ) (w : σ ⊕ ν → F) (hw : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (hρ : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) : w = v s := by
  obtain ⟨-, aux_sym_6395, aux_sym_6589, h_step_25268⟩ := h
  have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))
      (fun j => w (.inr j) - v s (.inr j)) = 0 := by
    funext i
    have e1 := hρ i
    have e2 := h_step_25268 s i
    rw [Fintype.sum_sum_type] at e1 e2
    have aux_sym_7858 : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ i)) =
        ∑ t, v s (.inl t) * aeval x (pderiv (.inl t) (ρ i)) :=
      Finset.sum_congr rfl fun t _ => by rw [hw, aux_sym_6589]
    have aux_sym_755 : ∑ j, aeval x (pderiv (.inr j) (ρ i)) * (w (.inr j) - v s (.inr j)) =
        ∑ j, w (.inr j) * aeval x (pderiv (.inr j) (ρ i)) -
          ∑ j, v s (.inr j) * aeval x (pderiv (.inr j) (ρ i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [aux_sym_755]
    linear_combination e1 - e2 - aux_sym_7858
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 hu
  funext l
  cases l with
  | inl t => rw [hw, aux_sym_6589]
  | inr j => exact sub_eq_zero.mp (congrFun h0 j)

def equations {π σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (i : σ ⊕ ν) :
    MvPolynomial (π ⊕ (σ ⊕ ν)) ℤ :=
  i.elim (fun _ => 0) fun l => rename Sum.inr (ρ l)

theorem alg_hom_eq_of_mvpoly_lem_23 {π ι F : Type} [CommRing F] (p : π → F) (q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr q) = map (algebraMap ℤ F) q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem finset_of_mvpoly_lem_2 {π σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : AuxNs332 ρ x v) (p : π → F) :
    mvpolyFinsetAevalDef_14 (Finset.univ.image Sum.inl) (fun i => subst p (equations ρ i)) x := by
  obtain ⟨hz, aux_sym_6395, -, -⟩ := h
  have hmem : ∀ t : σ, (Sum.inl t : σ ⊕ ν) ∈ Finset.univ.image Sum.inl := fun t =>
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hU : ∀ i, i ∉ Finset.univ.image (Sum.inl : σ → σ ⊕ ν) → ∃ l, i = .inr l := by
    rintro (t | l) hi
    · exact absurd (hmem t) hi
    · exact ⟨l, rfl⟩
  have he : ∀ l, subst p (equations (π := π) ρ (.inr l)) = map (algebraMap ℤ F) (ρ l) := fun l =>
    alg_hom_eq_of_mvpoly_lem_23 p (ρ l)
  refine ⟨fun i hi => ?_, fun w hw h_step_23058 => ?_⟩
  · obtain ⟨l, rfl⟩ := hU i hi
    show aeval x (subst p (equations ρ (.inr l))) = 0
    rw [he, aeval_map_algebraMap]
    exact hz l
  · have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) (fun j => w (.inr j)) = 0 := by
      funext l
      have e1 := h_step_23058 (.inr l) (by simp)
      simp only [he, pderiv_map, aeval_map_algebraMap] at e1
      rw [Fintype.sum_sum_type] at e1
      have e2 : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ l)) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hw _ (hmem t), zero_mul]
      rw [e2, zero_add] at e1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← e1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 hu
    funext k
    cases k with
    | inl t => exact hw _ (hmem t)
    | inr j => exact congrFun h0 j

theorem option_injective_lem {σ ν : Type} (l : ν) :
    Function.Injective fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl := by
  rintro (_ | a) (_ | b) h <;> simp_all

theorem mvpoly_option_eq_lem_3 {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) :
    pderiv (.inr l) (aux_sym_100 R l) = rename (fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) :=
  pderiv_rename (option_injective_lem l) none (R l)

theorem mvpoly_eq_zero_of_option_lem_5 {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) {l k : ν} (h : k ≠ l) : pderiv (.inr k) (aux_sym_100 R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hk
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hk)
  cases o <;> simp_all

theorem of_mvpoly_option_lem_11 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hz : ∀ l, aeval x (aux_sym_100 R l) = 0)
    (h_step_32982 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0)
    (aux_sym_6589 : ∀ s t, v s (.inl t) = if s = t then 1 else 0)
    (h_step_51284 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (aux_sym_100 R l)) = 0) : AuxNs332 (aux_sym_100 R) x v := by
  refine ⟨hz, ?_, aux_sym_6589, h_step_51284⟩
  have hM : (Matrix.of fun l k => aeval x (pderiv (.inr k) (aux_sym_100 R l))) =
      Matrix.diagonal fun l => aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) := by
    ext l k
    rw [Matrix.of_apply]
    by_cases h : l = k
    · subst h
      rw [Matrix.diagonal_apply_eq, mvpoly_option_eq_lem_3, aeval_rename]
    · rw [Matrix.diagonal_apply_ne _ h, mvpoly_eq_zero_of_option_lem_5 R (Ne.symm h), map_zero]
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun l _ => h_step_32982 l

end aux_sym_5167.V.AuxNs1303.AuxNs2438
