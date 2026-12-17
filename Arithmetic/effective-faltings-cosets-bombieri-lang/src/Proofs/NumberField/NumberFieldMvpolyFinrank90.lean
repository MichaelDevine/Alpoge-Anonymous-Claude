module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe37

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435 aux_sym_5167.AuxNs890
  aux_sym_5167.AuxNs890.AuxNs552

namespace AuxNs4406

theorem aux_lem_21077 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : AuxNs5666.numberFieldMvpolyFinrankDef_101 G)
    (hV : auxDef_5776 G) : auxDef_13057 G' := by
  intro g P T m f h_step_43326 h_step_34781 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := aux_decl_58 hS h_step_43326 hind
  obtain ⟨g', hg', hgg', h_step_50999⟩ := aux_lem_14694 hL.1 g
  have aux_sym_6613 : m ≤ g := by have := h_step_43326.2.1; omega
  obtain ⟨e1, e2, -, -, aux_sym_6595, aux_sym_8197⟩ := aux_decl_373 (d := finrank ℚ F) hL aux_sym_6613 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (aux_lem_7501 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (aux_sym_8916 hgg' h_step_43326) h_step_34781
      (fun i => aux_sym_6714 h_step_50999 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (aux_lem_7501 e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := aux_sym_10095 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (aux_le_lem_4151 (G' g) hA (le_of_number_field_lem_43 P y) hX hY (by exact_mod_cast aux_sym_6595)).trans ?_
  have h_step_14704 := log_le_lem_509 F
  have h_step_23907 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast aux_sym_8197
  have h7 := mul_le_mul_of_nonneg_right h_step_23907 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h_step_21241 : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le h_step_14704
  nlinarith

theorem aux_lem_27263 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : AuxNs5666.numberFieldMvpolyFinrankDef_101 G)
    (hV : auxDef_9033 G) : auxDef_9059 G' := by
  intro g P T m f h_step_43326 h_step_34781 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := aux_decl_58 hS h_step_43326 hind
  obtain ⟨g', hg', hgg', h_step_50999⟩ := aux_lem_14694 hL.1 g
  have aux_sym_6613 : m ≤ g := by have := h_step_43326.2.1; omega
  obtain ⟨-, -, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := aux_decl_373 (d := finrank ℚ F) hL aux_sym_6613 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (aux_lem_7501 (show G (2 * g) ≤ auxDef_4561 G' g (finrank ℚ F) from aux_sym_7858) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (aux_sym_8916 hgg' h_step_43326) h_step_34781
      (fun i => aux_sym_6714 h_step_50999 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (aux_lem_7501 (show auxDef_4561 G g' (finrank ℚ F) ≤ auxDef_4561 G' g (finrank ℚ F) from aux_sym_755) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := aux_sym_10095 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (aux_le_lem_4151 (G' g) hA (le_of_number_field_lem_43 P y) hX hY (by exact_mod_cast aux_sym_6595)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (log_le_lem_509 F) (Nat.cast_nonneg _)
  have h_step_2574 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast aux_sym_6595
  have h_step_23907 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast aux_sym_8197
  have h7 := mul_le_mul_of_nonneg_right h_step_2574 hd
  nlinarith

end AuxNs4406

theorem aux_lem_32363 : AuxNs4406 := fun _ _ hL hS => ⟨AuxNs4406.aux_lem_21077 hL hS, AuxNs4406.aux_lem_27263 hL hS⟩

end aux_sym_5167.aux_sym_6159
