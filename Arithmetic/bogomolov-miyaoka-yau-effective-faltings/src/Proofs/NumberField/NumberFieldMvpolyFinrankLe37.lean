module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly90
public import Proofs.MvPolynomial.MvpolyAeval5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890
open aux_sym_4157 NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435

namespace AuxNs552

theorem aux_le_lem_4151 {X Y A t m R : ℝ} (E : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (h1 : X ≤ A * (1 + Y))
    (h2 : Y ≤ m * t + 1 / (2 * A) * X + R) (hE : 2 * A * m ≤ E) : X ≤ E * t + 2 * A * (1 + R) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * R := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + R) = A * (m * t) + X / 2 + A * R := by field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem le_of_number_field_lem_43 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.logSumDef_13 y := by
  unfold Pair.logSumDef_13
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem aux_decl_58 {G : ℕ → ℕ} (hS : AuxNs5666.numberFieldMvpolyFinrankDef_101 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m : ℕ} {f : Fin (P.n + 1) → P.K} (hf : auxDef_12992 g P T m 0 f)
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) :
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, aux_sym_388 (G (2 * g)) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
        aux_sym_6190 (G (2 * g)) (y ∘ T) ∨
          logHeight y / finrank ℚ F ≤
            G (2 * g) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) := by
  obtain ⟨p, q, hpq, hy⟩ := hS (2 * g) P T f (aux_sym_9639 (by omega) hf.1) hind
    (fun i => aux_lem_26012 (aux_ne_zero_lem_286 hf.1) hf.2.2 i 0)
  refine ⟨p, q, hpq, ?_⟩
  intro F _ _ y hy'
  refine (hy F y hy').imp id fun h => ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc logHeight y ≤ (G (2 * g) : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := h
    _ = (G (2 * g) : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
      field_simp

theorem aux_lem_14694 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    ∃ g', g' + 1 = 2 * G (2 * g) ∧ g ≤ g' ∧ G (2 * g) ≤ g' := by
  have h1 := aux_sym_10095 hG (2 * g)
  have h2 := aux_le_lem_5468 hG (2 * g)
  exact ⟨2 * G (2 * g) - 1, by omega, by omega, by omega⟩

theorem aux_lem_21077 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : AuxNs5666.numberFieldMvpolyFinrankDef_101 G)
    (hV : auxDef_5776 G) : auxDef_13057 G' := by
  intro g P T m f h_step_43326 h_step_34781 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := aux_decl_58 hS h_step_43326 hind
  obtain ⟨g', hg', hgg', h_step_50999⟩ := aux_lem_14694 hL.1 g
  have aux_sym_6613 : m ≤ g := by have := h_step_43326.2.1; omega
  obtain ⟨e1, e2, -, -, aux_sym_6595, aux_sym_8197⟩ := aux_decl_373 (d := finrank ℚ F) hL aux_sym_6613 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (aux_lem_7501 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (aux_sym_8916 hgg' h_step_43326) (aux_sym_5828 hgg' h_step_34781)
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
  rcases hV g' P T m 0 (P.n + 1) f p q (aux_sym_8916 hgg' h_step_43326) (aux_sym_5828 hgg' h_step_34781)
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

end AuxNs552

open AuxNs552

theorem aux_sym_9745 : AuxNs4406 := fun _ _ hL hS => ⟨aux_lem_21077 hL hS, aux_lem_27263 hL hS⟩

end aux_sym_5167.AuxNs890
