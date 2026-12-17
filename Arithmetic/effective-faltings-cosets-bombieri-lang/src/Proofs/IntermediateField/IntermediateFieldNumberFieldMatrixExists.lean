import Proofs.NumberField.NumberFieldMatrixFinrank35
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly23
import Proofs.NumberField.NumberFieldMatrixDet29
import Proofs.Scheme.SchemeNumberFieldValuation2
import Proofs.Matrix.MatrixDetTraceEq16
import Proofs.NumberField.NumberFieldPadicMatrixEq2

open aux_sym_4781 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92
namespace AuxNs4304

open Matrix Module NumberField IntermediateField

private theorem exists_of_matrix_lem_11 {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (E : Matrix κ κ ℤ) :
    ∃ t, AuxNs4926 j E t := by
  obtain ⟨s, hs⟩ : (matrixSubringComapDef j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (matrixTraceDef E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (matrixTraceDef E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem aux_lem_29781 {K : intermediateFieldDef_13} [NumberField K] (A : SchemeStruct7 K) : auxDef_10164 A :=
    fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (aux_sym_1929 K A).1
  obtain ⟨Ω, fac, -⟩ :=
    number_field_matrix_ne_zero_lem_6 (finrank ℚ K + auxDef_10826 A) (n + finrank ℚ K + (discr K).natAbs) K A _ _
    _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.exp_fld_19
  obtain ⟨j, aux_sym_5201, pr⟩ := exists_of_matrix_complex_lem_16 fac.1
  obtain ⟨t, span⟩ := exists_of_matrix_lem_11 j (-J _ ℤ)
  replace span :=
    span.mono (le_self_add
    (b := Fintype.card (Fin (8 * auxDef_10826 A) ⊕ Fin (8 * auxDef_10826 A))))
  obtain ⟨H, -, f⟩ := aux_decl_115
  obtain ⟨I, -, i⟩ := aux_lem_27443 aux_lem_15402
  obtain ⟨χ, hχ⟩ := (aux_lem_23764 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ AuxNs1000 F.complex d := ⟨_, Nat.factorial_pos _,
    AuxNs6634.aux_decl_978 fac F.fld_501 F.kernel aux_sym_5201 (AuxNs186.aux_decl_978 pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, AuxNs1974 F.complex E k := ⟨_, by positivity,
    AuxNs5040.exists_of_matrix_complex_lem (fac.of_matrix_complex_lem_43 aux_sym_5201 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.fld_501 F.kernel⟩
  obtain ⟨E', h_step_42058, inv⟩ :=
    i _ _ F.complex F.law χ E (d + k + Fintype.card (AuxNs257 (auxDef_10826 A))) le_add_self
    (dual.aux_sym_339 (Nat.dvd_factorial d₀ (by omega))) (hE.aux_sym_339 (Nat.dvd_factorial k₀ (by omega)))
    (aux_lem_27006 K A e _ F χ hχ E _ hE) fun s a ha => (aux_lem_28313 K A A e _ F F a ha).1 s
  exact ⟨_, F.aux_lem_19667 hχ h_step_42058 (Nat.factorial_ne_zero _) inv⟩

private theorem computable_sum_mem_lem_3 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ →
    ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (ComputableListNs.computable_sum_of_list_lem (ComputableListNs.computable_lem_200
    (ComputableListNs.computable_list_lem_19 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_lem_417 {M : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (sumDef_214 M C) := by
  have p : Computable auxDef_5965 := by
    unfold auxDef_5965
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable AuxNs5712.auxDef_743 := by
    unfold AuxNs5712.auxDef_743
    fun_prop
  have D := d.comp (ComputableListNs.computable_lem_674 p (computable_sum_mem_lem_3 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 :=
    ComputableListNs.computable_lem_321 (hM.comp .snd) .snd
  exact ComputableListNs.computable_lem_674 D (computable_sum_mem_lem_3 n (ComputableListNs.computable_lem_674
    (ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_804 q q)
    (ComputableListNs.computable_lem_804 q q))
    (computable_sum_mem_lem_3 (ComputableListNs.computable_lem_674 (D.comp .fst) (.const 1))
      (hC.comp (ComputableListNs.computable_lem_32 .fst) .snd).to₂)).to₂)

end AuxNs4304
