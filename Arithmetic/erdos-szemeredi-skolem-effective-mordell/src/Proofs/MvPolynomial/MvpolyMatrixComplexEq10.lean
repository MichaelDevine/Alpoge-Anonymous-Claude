module
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq15
public import Proofs.Derivation.DerivationMatrixAlgHom2
public import Proofs.Derivation.DerivationMatrixDet18
public import Proofs.MvPolynomial.MvpolyMatrixComplex59

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_eq_lem_81 (g : ℕ) : Fintype.card (auxDef_8359 g) = auxDef_13695 g := by
  rw [auxDef_13695, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def mvpolyCoeffOptionDef_5 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem coeff_eq_of_mvpoly_option_lem_3 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (mvpolyCoeffOptionDef_5 c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [mvpolyCoeffOptionDef_5, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem complex_option_eq_of_mvpoly_lem {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (mvpolyCoeffOptionDef_5 c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [mvpolyCoeffOptionDef_5, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem mvpoly_le_lem_126 {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem of_matrix_complex_lem_41 (hM : 0 < M) {k H E C δ : ℕ} (h_step_17180 : AuxNs5418 g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : aux_sym_765 g)
    (V : zmodDef_301 g M → aux_sym_765 g) (hU : U ∈ aux_sym_7552 g M)
    (h_step_13986 : ∀ x : aux_sym_1936 g, U.1 x = x.1 none ^ k * u (matrixDef_67 x.1))
    (hV : ∀ Γ : AuxStruct158 g M, Γ.aux_decl_258 (V Γ.zmodDef_276) = (δ : ℂ) • U)
    (h_step_39695 : ∀ κ, AuxNs3100 M k H E (V κ)) : AuxNs4882 (auxDef_2130 g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (auxDef_8359 g)) → aux_sym_765 g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => aux_sym_3115 M (f i)
  let Y : zmodDef_301 g M → Option (Option (auxDef_8359 g)) → aux_sym_765 g :=
    fun κ o => Option.elim o (V κ) fun i => auxDef_6925 κ (f i)
  let w : Option (Option (auxDef_8359 g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (auxDef_8359 g))) = auxDef_13695 g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, card_eq_lem_81]
  have hX : ∀ o, X o ∈ aux_sym_7552 g M ∧ AuxNs6355 (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, AuxNs6355.smul ⟨u, h_step_13986⟩ _⟩
      change (δ : ℂ) • U ∈ aux_sym_7552 g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨aux_sym_4061 M (f i), aux_lem_8698 M (f i)⟩
  have hY : ∀ (Γ : AuxStruct158 g M) o, Γ.aux_decl_258 (Y Γ.zmodDef_276 o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact aux_eq_lem_7631 hM Γ (f i)
  have h_step_46198 : ∀ κ o, AuxNs3100 M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact h_step_39695 κ
    · exact ((aux_lem_7867 hM (κ.1 (f i))).mono hH (Nat.zero_le E)).aux_lem_27949 hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, h_step_4334, h_step_43411⟩ := mvpoly_card_ne_zero_lem hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY h_step_46198 h_step_17180
  rw [hcard] at hPdeg h_step_4334
  have h_step_1962 : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (mvpolyCoeffOptionDef_5 (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, coeff_eq_of_mvpoly_option_lem_3] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨mvpolyCoeffOptionDef_5 (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [coeff_eq_of_mvpoly_option_lem_3] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ h_step_1962))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (mvpolyCoeffOptionDef_5 (δ : ℤ) P).support, ((mvpolyCoeffOptionDef_5 (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((mvpolyCoeffOptionDef_5 (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [coeff_eq_of_mvpoly_option_lem_3, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ auxDef_3127 g M (auxDef_13695 g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((mvpoly_le_lem_126 ha none).trans hPdeg))
      _ = δ ^ auxDef_3127 g M (auxDef_13695 g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ auxDef_3127 g M (auxDef_13695 g + 2) k C * aux_decl_846 g M (auxDef_13695 g + 2) k H E C :=
          Nat.mul_le_mul_left _ h_step_4334
      _ ≤ auxDef_2130 g M k H E C δ := by
          rw [auxDef_2130, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, h_step_54702, h_step_25373⟩ := eq_of_matrix_complex_lem_290 hτ μ
    have aux_sym_1515 : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x).restrictScalars ℤ) P
      rw [h_step_43411, map_zero] at h
      exact h.symm
    rw [complex_option_eq_of_mvpoly_lem]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans aux_sym_1515
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [h_step_13986, h_step_54702, h_step_25373, Int.cast_natCast]
    · change μ * matrixComplexDef_138 M τ (f i) = (aux_sym_3115 M (f i)).1 x
      rw [aux_eq_lem_710, h_step_54702, h_step_25373]

end aux_sym_5167.aux_sym_6953.AuxNs110
