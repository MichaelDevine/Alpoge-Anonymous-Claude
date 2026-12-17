module

public import Proofs.Measure.MeasureMatrixSubmoduleDefs5
public import Proofs.Measure.MeasureMatrixFilterLe7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs1252
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} {σ : AuxNs4239} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : AuxNs273 A)
  {a : ℝ} {X X' : aux_sym_5458 A σ} {t : X.AuxNs196 ρ} {t' : X'.AuxNs196 ρ}

def aux_sym_10069 (X : aux_sym_5458 A σ) (t : X.AuxNs196 ρ) (J : ℕ) : ℝ := d.matrixLogDef_4 (X.S J) (t J)

def aux_sym_142 (X : aux_sym_5458 A σ) (t : X.AuxNs196 ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem aux_sym_2512.aux_sym_21 (h : aux_sym_2512 a X' t' X t) (full : aux_sym_142 X' t') : aux_sym_142 X t := by
  obtain ⟨g, -, hg⟩ := h
  filter_upwards [hg, full] with J hg aux_sym_5952
  rw [eq_top_iff, ← aux_sym_5952]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (hg x hx).1, (hg x hx).2.symm⟩
theorem aux_eq_lem_930 (A : aux_sym_279) (ρ : Type) [Fintype ρ] : aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [aux_sym_3844.aux_eq_lem_930, A.mass, mul_one]
theorem aux_sym_2512.aux_sym_4803 (h : aux_sym_2512 a X' t' X t) (full : aux_sym_142 X' t') :
    AuxNs3748 σ (aux_sym_10069 d X' t') fun J => aux_sym_10069 d X t J + Fintype.card ρ * a * σ.u J := by
  obtain ⟨g, hg, hS⟩ := id h
  refine AuxNs3748.aux_lem_43 (K := Fintype.card ρ + 1) (by positivity) fun ε hε => ?_
  filter_upwards [hS, full, h.aux_sym_21 full, hg ε hε, (aux_sym_5458.card_lem_92 X X').aux_le_lem_5963 (div_pos hε three_pos)]
    with J hS hJ' aux_sym_5952 h_step_31856 aux_sym_6613
  have := d.aux_sym_176 (X.word J) (X'.word J) (Real.exp_pos _) h_step_31856
    (iff_of_matrix_lem_2.2 fun x hx => (hS x hx).1)
    (fun x hx => by simp [eq_of_matrix_lem_242, aux_sym_10662, (hS x hx).2]) (hJ'.trans aux_sym_5952.symm)
  rw [aux_sym_5952, aux_eq_lem_930, Real.log_exp] at this
  simp only [aux_sym_10069, Fintype.card_sum] at *
  nlinarith
theorem aux_sym_2512.of_tendsto_nhds_lem (h : aux_sym_2512 a X' t' X t) (full : aux_sym_142 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => aux_sym_10069 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => aux_sym_10069 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.aux_sym_4803 d full).of_tendsto_nhds_lem h' <|
    (h''.add (tendsto_nhds_lem_174 σ _)).congr fun _ => (add_div _ _ _).symm
theorem aux_sym_2512.aux_lem_25552 (h : aux_sym_2512 0 X' t' X t) (full : aux_sym_142 X' t') :
    AuxNs3748 σ (aux_sym_10069 d X' t') (aux_sym_10069 d X t) := by
  simpa using h.aux_sym_4803 d full
theorem aux_lem_14478 {s : X'.AuxNs196 ρ'} (w : X'.AuxNs196 ρ) (full : aux_sym_142 X t) (aux_sym_4144 : aux_sym_142 X' s) :
    AuxNs3748 σ (fun J => aux_sym_10069 d X t J + aux_sym_10069 d X' s J)
      (aux_sym_10069 d (X.aux_decl_306 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, aux_sym_4144, (aux_sym_5458.card_lem_92 X X').aux_le_lem_5963 hε] with J aux_sym_5952 hJ' aux_sym_6613
  have := d.aux_sym_9805 (X.word J) (X'.word J) (w J) aux_sym_5952 hJ'
  simp only [aux_sym_10069, Fintype.card_sum] at *
  linarith
theorem eq_of_matrix_lem_34 {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.AuxNs457 S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.matrixLogDef_4 S' t' = d.matrixLogDef_4 S t := by
  classical
  have ha : aux_sym_2775 ℚ e = aux_sym_10991 ℚ e.symm := by ext; simp [aux_sym_2775, aux_sym_10991, Equiv.eq_symm_apply]
  obtain rfl : t' = t.submatrix id e.symm := by ext k i; simpa using ht k (e.symm i)
  rw [show S' = aux_decl_290 e S from AuxStruct26.Sub.ext fun x => by
    simp [hm, ha, -linear_map_eq_lem_49, aux_eq_lem_8387, Equiv.comp_symm_eq]]
  exact d.eq_of_matrix_lem_158 e (.refl ρ) hS t

theorem aux_lem_25325 (φ : ℝ) : aux_sym_142 (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) := by
  classical
  exact .of_forall fun J => AuxStruct26.Sub.eq_of_matrix_lem_8 (s := (expDef_84 (σ.u J) (-φ))⁻¹ • 1)
    (by simp [matrixDef_326, (aux_lt_lem_458 _ _).ne'])
theorem tendsto_nhds_lem_133 (φ : ℝ) :
    Tendsto (fun J => aux_sym_10069 d (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) J / σ.u J) σ.𝒰
      (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_nhds_lem_105 σ (-φ)).const_mul (Fintype.card ρ : ℝ)).congr fun J => ?_
  rw [aux_sym_10069, matrixDef_326, d.log_eq_of_matrix_lem_2 aux_sym_5968 _ (aux_lt_lem_458 _ _).ne', d.matrix_eq_zero_lem_4 aux_sym_5968, AuxStruct26.Sub.aux_lem_78,
    aux_eq_lem_930, abs_of_pos (by exact_mod_cast aux_lt_lem_458 _ _), zero_add, mul_div_assoc]
omit [Fintype ρ] in
theorem aux_sym_2512.aux_lem_612 (t : X.AuxNs196 ρ) (ϑ h_step_43419 : ℝ) :
    aux_sym_2512 (h_step_43419 - ϑ) X (fun J => expDef_84 (σ.u J) h_step_43419 • t J) X fun J => expDef_84 (σ.u J) ϑ • t J := by
  refine .aux_lem_287 (c := fun J => expDef_84 (σ.u J) h_step_43419 * (expDef_84 (σ.u J) ϑ)⁻¹)
    (sub_eq_add_neg h_step_43419 ϑ ▸ (aux_lem_24711 σ h_step_43419).mul (aux_lem_5584 σ ϑ)) fun J => ?_
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (aux_lt_lem_458 _ _).ne', mul_one]
theorem aux_lem_3534 (φ φ' : ℝ) :
    aux_sym_2512 (φ - φ') (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ') (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) := by
  classical
  exact (aux_sym_2512.aux_lem_612 (X := aux_sym_5458.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem AuxNs5455.aux_lem_23372 {c : ℝ} (h : AuxNs5455 σ c t) : aux_sym_2512 0 X t (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ (-c)) := by
  classical
  refine ⟨fun J => (expDef_84 (σ.u J) c)⁻¹ • t J, by simpa using AuxNs5455.smul (aux_lem_5584 σ c) h, ?_⟩
  exact .of_forall fun J x _ => ⟨aux_lem_554 _, by
    rw [aux_eq_lem_13572, neg_neg, aux_eq_lem_12521, smul_smul, mul_inv_cancel₀ (aux_lt_lem_458 _ _).ne', one_smul]⟩
theorem tendsto_nhds_lem_305 {φ φ' : ℝ} (h : aux_sym_2512 0 (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) X t)
    (h' : aux_sym_2512 0 X t (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ')) :
    Tendsto (fun J => aux_sym_10069 d X t J / σ.u J) σ.𝒰 (𝓝 (aux_sym_10758 σ.𝒰 fun J => aux_sym_10069 d X t J / σ.u J)) :=
  tendsto_nhds_lem_190 (h.aux_lem_25552 d (aux_lem_25325 φ)) (h'.aux_lem_25552 d (h.aux_sym_21 (aux_lem_25325 φ)))
    (tendsto_nhds_lem_133 d φ) (tendsto_nhds_lem_133 d φ')
end AuxNs1252
end aux_sym_4249
