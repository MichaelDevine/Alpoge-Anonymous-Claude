module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.aux_sym_7037.IntermediateFieldMvpolyNs6
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem mvpoly_card_mem_of_finset_lem {σ ι : Type} (s : Finset ι) (a b : ι → σ) :
    aux_sym_388 (s.card + 2) (∑ i ∈ s, X (a i) * X (b i) : MvPolynomial σ ℤ) := by
  exact (aux_sym_388.aux_sym_39 s _ fun i _ => (mvpoly_lem_226 (a i)).mul (mvpoly_lem_226 (b i))).mono (by omega)

private theorem coeff_eq_of_mvpoly_option_lem {σ : Type} (H : MvPolynomial (Option σ) ℤ)
    (β : σ →₀ ℕ) (k : ℕ) :
    ((optionEquivRight ℤ σ H).coeff β).coeff k = H.coeff (β.optionElim k) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm' : optionEquivRight ℤ σ (monomial m c) =
        monomial m.some (Polynomial.monomial (m none) c) := by
      rw [optionEquivRight_apply, aeval_monomial,
        Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [mul_assoc]
    rw [hm', coeff_monomial, coeff_monomial]
    by_cases hm : m = β.optionElim k
    · subst hm
      simp [Finsupp.some_optionElim]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
      split_ifs with hsome
      · rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr fun hk => absurd hk ?_]
        intro hk
        exact hm (by rw [← hsome, ← hk, Finsupp.optionElim_some])
      · rfl
  | add p q hp hq =>
    rw [show (p + q).coeff (β.optionElim k) = p.coeff (β.optionElim k) + q.coeff (β.optionElim k)
      by simp, ← hp, ← hq]
    simp

private theorem poly_option_of_intermediate_field_lem {K τ : Type} [Field K] [CharZero K]
    (L : IntermediateField ℚ K) (a : L) (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    aeval y (map (Polynomial.aeval a).toRingHom (optionEquivRight ℤ τ H)) =
      aeval (fun o : Option τ => o.elim (a : K) y) H := by
  induction H using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul]
    congr 1
    cases o <;> simp

theorem mvpoly_aeval_ne_zero_lem_5 {K τ : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K} (ha : aux_sym_9536 g y a)
    (halg : IsAlgebraic ℚ a) :
    ∃ p : MvPolynomial Unit ℤ, p ≠ 0 ∧ aux_sym_388 g p ∧ aeval (fun _ => a) p = 0 := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := ha
  set L := algebraicClosure ℚ K
  have h_step_4123 : a ∈ L := mem_algebraicClosure_iff.mpr halg
  have hyL : AlgebraicIndependent L y := hy.extendScalars L
  set H' := optionEquivRight ℤ τ H
  have hQ : map (Polynomial.aeval (⟨a, h_step_4123⟩ : L)).toRingHom H' = 0 := by
    refine (injective_iff_map_eq_zero (aeval (R := L) y)).mp hyL _ ?_
    rw [poly_option_of_intermediate_field_lem]
    exact hH
  obtain ⟨β, hβ⟩ := ne_zero_iff.mp ((map_ne_zero_iff _ (optionEquivRight ℤ τ).injective).mpr h_step_8519)
  set h := H'.coeff β
  have hh : Polynomial.aeval (⟨a, h_step_4123⟩ : L) h = 0 := by
    have := congrArg (fun P => P.coeff β) hQ
    rw [coeff_map] at this
    simpa using this
  set p := (uniqueAlgEquiv ℤ Unit).symm h
  have hp : ∀ d, p.coeff d = H.coeff (β.optionElim (d ())) := fun d => by
    rw [coeff_uniqueAlgEquiv_symm, coeff_eq_of_mvpoly_option_lem]
  have hsupp : ∀ d ∈ p.support, β.optionElim (d ()) ∈ H.support := fun d hd => by
    rw [MvPolynomial.mem_support_iff, ← hp]
    exact MvPolynomial.mem_support_iff.mp hd
  refine ⟨p, (map_ne_zero_iff _ (uniqueAlgEquiv ℤ Unit).symm.injective).mpr hβ, ⟨?_, ?_⟩, ?_⟩
  · refine Finset.sup_le fun d hd => ?_
    refine le_trans ?_ ((le_totalDegree (hsupp d hd)).trans h_step_53716.1)
    have aux_sym_8921 := Finsupp.le_degree none (β.optionElim (d ()))
    rw [Finsupp.optionElim_apply_none] at aux_sym_8921
    refine le_trans (le_of_eq ?_) aux_sym_8921
    simp [Finsupp.sum_fintype]
  · have hinj : Set.InjOn (fun d : Unit →₀ ℕ => β.optionElim (d ())) p.support :=
      fun d _ d' _ h_step_12493 => by
        have hnone := congrArg (fun f => f none) h_step_12493
        simp only [Finsupp.optionElim_apply_none] at hnone
        ext
        exact hnone
    calc ∑ d ∈ p.support, (p.coeff d).natAbs
        = ∑ d ∈ p.support, (H.coeff (β.optionElim (d ()))).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [hp]
      _ = ∑ x ∈ p.support.image fun d : Unit →₀ ℕ => β.optionElim (d ()), (H.coeff x).natAbs :=
          (Finset.sum_image (f := fun x => (H.coeff x).natAbs) hinj).symm
      _ ≤ ∑ x ∈ H.support, (H.coeff x).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hsupp)
      _ ≤ 2 ^ g := h_step_53716.2
  · have key : (Polynomial.aeval a).comp (uniqueAlgEquiv ℤ Unit).toAlgHom =
        aeval fun _ : Unit => a :=
      MvPolynomial.algHom_ext fun _ => by simp
    rw [← key]
    simp only [AlgHom.coe_comp, Function.comp_apply]
    rw [show ((uniqueAlgEquiv ℤ Unit : MvPolynomial Unit ℤ →ₐ[ℤ] Polynomial ℤ))
        ((uniqueAlgEquiv ℤ Unit).symm h) = h
      from (uniqueAlgEquiv ℤ Unit).apply_symm_apply h]
    have := Polynomial.aeval_algebraMap_apply K (⟨a, h_step_4123⟩ : L) h
    rw [hh, map_zero] at this
    exact this

theorem aux_lem_20994 {τ K : Type} [Field K] (y : τ → K) {x : K}
    (hx : x = 0 ∨ x = 1) : aux_sym_9536 2 y x := by
  refine ⟨X none * X none - X none, fun h => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h2 := congrArg (eval fun _ => (2 : ℤ)) h
    norm_num at h2
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;> simp
  · change mvpolyCoeffSumDef_18 _ ≤ _
    rw [sub_eq_add_neg]
    refine (le_of_mvpoly_lem_32 _ _).trans ?_
    rw [eq_of_mvpoly_lem_133, X, monomial_mul_monomial, aux_lem_10125, aux_lem_10125]
    norm_num
  · rcases hx with rfl | rfl <;> simp

theorem aux_lem_29283 {G : ℕ → ℕ} (h_step_53332 : AuxNs32.AuxNs263 G) (E : AuxNs1828) {g : ℕ} (hg : 1 ≤ g) {u v : E.K}
    (hu : aux_sym_9536 g E.y u) (aux_sym_6589 : aux_sym_9536 g E.y v) (aux_sym_10642 : v ≠ 0) :
    aux_sym_9536 (G g) E.y (u / v) := by
  refine (h_step_53332.2.1 E g (Fin 2)).1 ![u, v] _ (fun j => by fin_cases j <;> assumption)
    ⟨X 0, X 1, aux_sym_388.mono hg (mvpoly_lem_226 _), aux_sym_388.mono hg (mvpoly_lem_226 _), by simpa using aux_sym_10642, ?_⟩
  simp [mul_div_cancel₀ _ aux_sym_10642]

theorem aux_lem_9547 {E : AuxNs1828} {g g' : ℕ} {κ : Type} [Fintype κ] {w : κ → E.K} (hg : g ≤ g')
    (h : E.AuxStruct302 g w) : E.AuxStruct302 g' w :=
  ⟨h.1.trans hg, h.2.1.trans hg, fun l => aux_sym_9536.mono hg (h.2.2 l)⟩

theorem log_le_lem_488 {X Y σ ζ ρ' Q : ℝ} {e N : ℕ} (hX : 0 < X) (hY : 0 < Y) (hσ : 0 < σ)
    (hζ : 0 < ζ) (hrel : ρ' * (σ / ζ ^ e) * Y ^ N = X ^ N) (hρ : ρ' ≤ Q) :
    e * Real.log ζ + N * Real.log X - Real.log σ ≤ N * Real.log Y + Real.log Q := by
  have h_step_22640 : 0 < ρ' := by
    by_contra h
    have hle : ρ' * (σ / ζ ^ e) * Y ^ N ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)) (by positivity)
    rw [hrel] at hle
    exact absurd hle (not_le.mpr (pow_pos hX N))
  have hQ : 0 < Q := h_step_22640.trans_le hρ
  have key : X ^ N * ζ ^ e ≤ Q * Y ^ N * σ := by
    have heq : X ^ N * ζ ^ e = ρ' * Y ^ N * σ := by
      rw [← hrel]
      field_simp
    rw [heq]
    gcongr
  have aux_sym_5417 := Real.log_le_log (by positivity) key
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at aux_sym_5417
  simp only [Real.log_pow] at aux_sym_5417
  linarith

end AuxNs3019.AuxNs4389.aux_sym_7037.IntermediateFieldMvpolyNs6
