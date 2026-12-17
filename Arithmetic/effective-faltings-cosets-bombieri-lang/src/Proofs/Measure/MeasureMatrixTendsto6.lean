module

public import Proofs.Measure.MeasureMatrixEventuallyDefs
public import Proofs.Measure.MeasureMatrixFilterLe2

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
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem aux_eq_lem_930 (A : aux_sym_279) (ρ : Type) [Fintype ρ] : aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [aux_sym_3844.aux_eq_lem_930, A.mass, mul_one]

theorem aux_sym_2512.aux_sym_4803 (h : aux_sym_2512 a X' t' X t) (full : aux_sym_142 X' t') :
    AuxNs3748 σ (aux_sym_10069 d X' t') fun J => aux_sym_10069 d X t J + Fintype.card ρ * a * σ.u J := by
  have aux_sym_4144 := h.aux_sym_21 full
  obtain ⟨g, n, h⟩ := h
  refine .aux_lem_43 (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, aux_sym_4144, n ε hε, (X.aux_sym_5339.add X'.aux_sym_5339).aux_le_lem_5963 hε] with J h full aux_sym_4144 n aux_sym_9945
  have := d.aux_sym_176 (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (iff_of_matrix_lem_2.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, eq_of_matrix_lem_242, aux_sym_10662, (h x hx).2, sub_self])
    (full.trans aux_sym_4144.symm)
  rw [aux_sym_4144, aux_eq_lem_930, Real.log_exp] at this
  unfold aux_sym_10069
  linarith

theorem aux_sym_2512.of_tendsto_nhds_lem (h : aux_sym_2512 a X' t' X t) (full : aux_sym_142 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => aux_sym_10069 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => aux_sym_10069 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.aux_sym_4803 d full).of_tendsto_nhds_lem h' (by simpa only [add_div] using h''.add (tendsto_nhds_lem_174 σ _))

theorem aux_sym_2512.aux_lem_25552 (h : aux_sym_2512 0 X' t' X t) (full : aux_sym_142 X' t') : AuxNs3748 σ (aux_sym_10069 d X' t') (aux_sym_10069 d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.aux_sym_4803 d full

theorem aux_lem_14478 {s : X'.AuxNs196 ρ'} (w : X'.AuxNs196 ρ) (full : aux_sym_142 X t) (aux_sym_4144 : aux_sym_142 X' s) :
    AuxNs3748 σ (fun J => aux_sym_10069 d X t J + aux_sym_10069 d X' s J) (aux_sym_10069 d (X.aux_decl_306 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, aux_sym_4144, (X.aux_sym_5339.add X'.aux_sym_5339).aux_le_lem_5963 hε] with J full aux_sym_4144 aux_sym_9945
  have := d.aux_sym_9805 (X.word J) (X'.word J) (w J) full aux_sym_4144
  unfold aux_sym_10069
  linarith

theorem eq_of_matrix_lem_34 {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.AuxNs457 S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.matrixLogDef_4 S' t' = d.matrixLogDef_4 S t := by
  have key : ∀ z : ι → A.M.W, aux_sym_47 A.M.W (aux_sym_2775 ℚ e) z = fun k => z (e.symm k) :=
    eq_of_matrix_lem_220 e.symm _ (fun k => by simp [aux_sym_2775]) fun k i h => by simp [aux_sym_2775, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = aux_decl_290 e S := aux_eq_lem_16641 fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.eq_of_matrix_lem_158 e (Equiv.refl ρ) hS]

theorem aux_lem_25325 (φ : ℝ) : aux_sym_142 (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) := .of_forall fun J => by
  classical
  rw [matrixDef_326, eq_of_matrix_lem_555 (aux_lt_lem_458 _ _).ne'.isUnit, AuxStruct26.Sub.aux_lem_78]

theorem tendsto_nhds_lem_133 (φ : ℝ) :
    Tendsto (fun J => aux_sym_10069 d (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_nhds_lem_105 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := aux_lt_lem_458 (σ.u J) (-φ)
  rw [aux_sym_10069, matrixDef_326, d.log_eq_of_matrix_lem_2 aux_sym_5968 _ pos.ne', d.matrix_eq_zero_lem_4 aux_sym_5968, AuxStruct26.Sub.aux_lem_78, aux_eq_lem_930, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem aux_sym_2512.aux_lem_612 (t : X.AuxNs196 ρ) (ϑ h_step_43419 : ℝ) :
    aux_sym_2512 (h_step_43419 - ϑ) X (fun J => expDef_84 (σ.u J) h_step_43419 • t J) X fun J => expDef_84 (σ.u J) ϑ • t J :=
  .aux_lem_287 ((aux_lem_24711 σ h_step_43419).mul (aux_lem_5584 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (aux_lt_lem_458 _ _).ne']

theorem aux_lem_3534 (φ φ' : ℝ) : aux_sym_2512 (φ - φ') (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ') (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) := by
  classical
  exact (aux_sym_2512.aux_lem_612 (X := aux_sym_5458.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem AuxNs5455.aux_lem_23372 {c : ℝ} (h : AuxNs5455 σ c t) : aux_sym_2512 0 X t (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ (-c)) := by
  refine ⟨_, (h.smul (aux_lem_5584 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨aux_lem_554 _, ?_⟩⟩
  rw [aux_eq_lem_13572, aux_eq_lem_12521, smul_smul, mul_inv_cancel₀ (aux_lt_lem_458 _ _).ne', one_smul]

theorem tendsto_nhds_lem_305 {φ φ' : ℝ} (h : aux_sym_2512 0 (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) X t)
    (h' : aux_sym_2512 0 X t (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ')) :
    Tendsto (fun J => aux_sym_10069 d X t J / σ.u J) σ.𝒰 (𝓝 (aux_sym_10758 σ.𝒰 fun J => aux_sym_10069 d X t J / σ.u J)) :=
  tendsto_nhds_lem_190 (h.aux_lem_25552 d (aux_lem_25325 φ)) (h'.aux_lem_25552 d (h.aux_sym_21 (aux_lem_25325 φ)))
    (tendsto_nhds_lem_133 d φ) (tendsto_nhds_lem_133 d φ')

end AuxNs1252
end aux_sym_4249
