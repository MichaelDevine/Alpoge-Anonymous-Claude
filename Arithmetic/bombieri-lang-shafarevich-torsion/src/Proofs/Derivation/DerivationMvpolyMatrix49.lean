module
public import Proofs.MvPolynomial.MvpolyMatrixDetEq32

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
open MvPolynomial Matrix aux_sym_5167.AuxStruct51 Complex

private theorem aux_lem_10000 {g M : ℕ} (p : aux_sym_1936 g) (c : aux_sym_10374 g M) (t : optionDef_95 g) :
    AuxNs6910.aux_sym_42 p (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M c)) =
      t.elim (matrixComplexDef_138 M (matrixDef_67 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * matrixComplexMultisetDef_6 {q.1.1, q.1.2} M (matrixDef_67 p.1) 0 c := by
  rw [aux_sym_3115, Derivation.leibniz, aux_eq_lem_4599]
  cases t with
  | none =>
    rw [eq_zero_of_multiset_lem_3, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show matrixComplexMultisetDef_6 0 M (matrixDef_67 p.1) 0 c = matrixComplexDef_138 M (matrixDef_67 p.1) c
    rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196]
  | some q =>
    rw [complex_of_multiset_lem, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * matrixComplexMultisetDef_6 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_67 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * matrixComplexMultisetDef_6 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_67 p.1) 0 c
    ring

private theorem det_sum_eq_of_matrix_lem_13 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (w w' : Fin g → ℂ) (j k : Fin g) :
    N.det * (w j * w' k + w k * w' j) = ∑ i, (N.updateRow i w).det * (N i j * w' k + N i k * w' j) := by
  have h₁ := det_sum_eq_of_matrix_lem_25 N w j
  have h₂ := det_sum_eq_of_matrix_lem_25 N w k
  calc N.det * (w j * w' k + w k * w' j) = (N.det * w j) * w' k + (N.det * w k) * w' j := by ring
    _ = (∑ i, (N.updateRow i w).det * N i j) * w' k + (∑ i, (N.updateRow i w).det * N i k) * w' j := by
      rw [h₁, h₂]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

public theorem aux_lem_4649 : auxDef_5614 := by
  intro g M s T R U _ _ hR _ t
  obtain ⟨h_step_53478, h_step_36284⟩ : ∃ h_step_53478 : aux_sym_10374 g M → aux_sym_765 g,
      ∀ c, h_step_53478 c = AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M c) := ⟨_, fun _ => rfl⟩
  have hu : ∀ c, derivationComplexDef_8 g t (T.ρ (X (.inl c))) =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (h_step_53478 (T.aux_sym_7857 c)) := fun c => by
    rw [T.alg_hom_fld_23, h_step_36284]
    exact aux_sym_5167.AuxStruct51.Derivation.derivation_alg_hom_eq_lem_6 _ _
  obtain ⟨PB, h_step_55255⟩ : ∃ PB : aux_sym_10374 g M → (mvpolyOptionAevalDef_4 T R U).E → (mvpolyOptionAevalDef_4 T R U).E → aux_sym_765 g,
      ∀ a e e', PB a e e' = ∑ c, mvpolyAlgHomComplexDef_4 R a e e' c * h_step_53478 c := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ (a : T.cone.θ) (e e' : (mvpolyOptionAevalDef_4 T R U).E), (mvpolyOptionAevalDef_4 T R U).aux_sym_71 (fun l => T.ρ (X l)) a
      (fun l => derivationComplexDef_8 g t (T.ρ (X l))) e e' =
        algebraMap (aux_sym_765 g) (aux_sym_10545 g) (PB (T.aux_sym_7857 a) e e') := by
    intro a e e'
    rw [h_step_55255, map_sum, ← Equiv.sum_comp T.aux_sym_7857]
    unfold aux_sym_3661.aux_sym_71
    exact Finset.sum_congr rfl fun c _ => by
      rw [← aeval_eq_of_mvpoly_lem_127, alg_hom_of_mvpoly_lem T U a e e' c]
      dsimp only
      rw [hu, map_mul]
  have h_step_45865 : ∀ (p : aux_sym_1936 g) (a : aux_sym_10374 g M) (e e' : (mvpolyOptionAevalDef_4 T R U).E),
      AuxNs6910.aux_sym_42 p (PB a e e') = t.elim 0 fun q => p.1 none ^ 4 * (2 * Real.pi * I) *
        (2 ^ g * matrixComplexDef_138 M (matrixDef_67 p.1) a ^ 2 *
          (matrixComplexDef (matrixDef_67 p.1) e q.1.1 * matrixComplexDef (matrixDef_67 p.1) e' q.1.2 +
            matrixComplexDef (matrixDef_67 p.1) e q.1.2 * matrixComplexDef (matrixDef_67 p.1) e' q.1.1)) := by
    intro p a e e'
    have hτ : AuxNs1421 (matrixDef_67 p.1) := p.2
    have h_step_26370 := (hR a e e').2 _ hτ
    have h₁ : ∑ c, aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M)
        (matrixComplexDef_138 M (matrixDef_67 p.1))) (R a e e' c) * matrixComplexDef_138 M (matrixDef_67 p.1) c = 0 := h_step_26370.1
    have h₂ : ∀ j k, 2 ^ g * matrixComplexDef_138 M (matrixDef_67 p.1) a ^ 2 *
        (matrixComplexDef (matrixDef_67 p.1) e j * matrixComplexDef (matrixDef_67 p.1) e' k +
          matrixComplexDef (matrixDef_67 p.1) e k * matrixComplexDef (matrixDef_67 p.1) e' j) =
        ∑ c, aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M)
          (matrixComplexDef_138 M (matrixDef_67 p.1))) (R a e e' c) * matrixComplexMultisetDef_6 {j, k} M (matrixDef_67 p.1) 0 c := h_step_26370.2
    rw [h_step_55255, map_sum]
    have h_step_12338 : ∀ c, AuxNs6910.aux_sym_42 p (mvpolyAlgHomComplexDef_4 R a e e' c * h_step_53478 c) = p.1 none ^ 3 *
        (aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M) (matrixComplexDef_138 M (matrixDef_67 p.1)))
          (R a e e' c) * AuxNs6910.aux_sym_42 p (h_step_53478 c)) := fun c => by
      rw [map_mul, option_aeval_eq_lem_2 hR p a e e' c, mul_assoc]
    simp only [h_step_12338]
    simp only [h_step_36284, aux_lem_10000, ← Finset.mul_sum]
    cases t with
    | none =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₁, mul_zero]
    | some q =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₂ q.1.1 q.1.2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  intro a e e'
  refine ⟨?_, fun b => ?_, fun E₀ => ?_⟩
  ·
    rw [hP, hP]
    congr 1
    apply aux_eq_lem_6342
    intro p
    rw [h_step_45865, h_step_45865]
    cases t with
    | none => rfl
    | some q => simp only [Option.elim_none, Option.elim_some]; ring
  ·
    have hB : aux_sym_3115 M (T.aux_sym_7857 b) ^ 2 * PB (T.aux_sym_7857 a) e e' = aux_sym_3115 M (T.aux_sym_7857 a) ^ 2 * PB (T.aux_sym_7857 b) e e' := by
      apply aux_eq_lem_6342
      intro p
      simp only [map_mul, map_pow, aux_eq_lem_2550]
      rw [h_step_45865, h_step_45865]
      cases t with
      | none => simp
      | some q => simp only [Option.elim_none, Option.elim_some]; ring
    have h := congrArg (algebraMap (aux_sym_765 g) (aux_sym_10545 g)) hB
    simp only [map_mul, map_pow] at h
    rw [hP, hP]
    show T.ρ (X (.inl b)) ^ 2 * _ = T.ρ (X (.inl a)) ^ 2 * _
    rw [T.alg_hom_fld_23, T.alg_hom_fld_23]
    exact h
  ·
    let h_step_35649 : aux_sym_1936 g → Matrix (Fin g) (Fin g) ℂ := fun p =>
      Matrix.of fun i j => matrixComplexDef (matrixDef_67 p.1) (E₀ i) j
    have h_step_28212 : ∀ (p : aux_sym_1936 g) j, matrixDetComplexDef_47 M (matrixDef_67 p.1) (Subtype.val ∘ Function.update E₀ j e) =
        ((h_step_35649 p).updateRow j fun k => matrixComplexDef (matrixDef_67 p.1) e k).det := by
      intro p j
      unfold matrixDetComplexDef_47
      congr 1
      ext i k
      simp only [of_apply, updateRow_apply, Function.comp_apply]
      split_ifs with h
      · subst h
        show matrixComplexMultisetDef_6 {k} M (matrixDef_67 p.1) 0 (Function.update E₀ i e i).1 =
          matrixComplexMultisetDef_6 {k} M (matrixDef_67 p.1) 0 e.1
        simp
      · show matrixComplexMultisetDef_6 {k} M (matrixDef_67 p.1) 0 (Function.update E₀ j e i).1 =
          matrixComplexMultisetDef_6 {k} M (matrixDef_67 p.1) 0 (E₀ i).1
        simp [h]
    have hB : matrixDetDef_33 M (Subtype.val ∘ E₀) * PB (T.aux_sym_7857 a) e e' =
        ∑ j, matrixDetDef_33 M (Subtype.val ∘ Function.update E₀ j e) * PB (T.aux_sym_7857 a) (E₀ j) e' := by
      apply aux_eq_lem_6342
      intro p
      rw [map_mul, map_sum]
      simp only [map_mul, aux_eq_lem_2167, h_step_28212, h_step_45865]
      have hA : matrixDetComplexDef_47 M (matrixDef_67 p.1) (Subtype.val ∘ E₀) = (h_step_35649 p).det := rfl
      rw [hA]
      cases t with
      | none => simp
      | some q =>
        simp only [Option.elim_none, Option.elim_some]
        have hc := det_sum_eq_of_matrix_lem_13 (h_step_35649 p) (fun k => matrixComplexDef (matrixDef_67 p.1) e k)
          (fun k => matrixComplexDef (matrixDef_67 p.1) e' k) q.1.1 q.1.2
        calc p.1 none ^ (g + 2) * (h_step_35649 p).det * (p.1 none ^ 4 * (2 * Real.pi * I) *
              (2 ^ g * matrixComplexDef_138 M (matrixDef_67 p.1) (T.aux_sym_7857 a) ^ 2 *
                (matrixComplexDef (matrixDef_67 p.1) e q.1.1 * matrixComplexDef (matrixDef_67 p.1) e' q.1.2 +
                  matrixComplexDef (matrixDef_67 p.1) e q.1.2 * matrixComplexDef (matrixDef_67 p.1) e' q.1.1)))
            = (p.1 none ^ (g + 2) * (p.1 none ^ 4 * (2 * Real.pi * I) *
                (2 ^ g * matrixComplexDef_138 M (matrixDef_67 p.1) (T.aux_sym_7857 a) ^ 2))) *
              ((h_step_35649 p).det * (matrixComplexDef (matrixDef_67 p.1) e q.1.1 * matrixComplexDef (matrixDef_67 p.1) e' q.1.2 +
                matrixComplexDef (matrixDef_67 p.1) e q.1.2 * matrixComplexDef (matrixDef_67 p.1) e' q.1.1)) := by ring
          _ = _ := by
            rw [hc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [h_step_35649, of_apply]; ring
    have h := congrArg (fun z => (T.c : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) z) hB
    simp only [map_mul, map_sum, Finset.mul_sum] at h
    have hD : ∀ E : Fin g → (mvpolyOptionAevalDef_4 T R U).E, aeval (fun l => T.ρ (X l)) ((mvpolyOptionAevalDef_4 T R U).D E) =
        T.c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M (Subtype.val ∘ E)) := fun E => by
      rw [← aeval_eq_of_mvpoly_lem_127]
      exact T.alg_hom_fld_6 _
    simp only [aux_sym_3661.aux_sym_167, hD, hP]
    rw [mul_assoc, h]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
