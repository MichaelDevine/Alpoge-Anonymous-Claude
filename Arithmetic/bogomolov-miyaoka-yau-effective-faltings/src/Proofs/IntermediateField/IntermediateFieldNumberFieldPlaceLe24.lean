module
public import Proofs.NumberField.NumberFieldPlaceFinrankLe44
public import Proofs.NumberField.NumberFieldPlaceFinrankEq21
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq29
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe29

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

theorem AuxNs5542.aux_le_lem_3858 (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hs : s.AuxNs670) {V : AuxNs1083 hT s d Ω}
    {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ} {c δ : ℝ} (hδ : 0 < δ) {Λ : Set (aux_sym_6423 s)}
    (h : ∀ o, AuxNs5542 V pivot A c δ o) (hΛ : ∀ o, (h o).aux_sym_4169 = Λ) :
    ∃ ρ > (0 : ℝ), ∀ o, ¬(V.X o).size ≤ ρ * V.J o := by
  obtain ⟨D, hD⟩ := AuxNs5542.aux_exists_lem_36 hs h hΛ
  obtain ⟨c', h_step_51377, hc'⟩ := AuxNs5542.place_exp_le_lem s c
  obtain ⟨ρ₀, h_step_8417, hρ⟩ := AuxNs1784.place_exp_le_of_finrank_lem_2 h_step_50015 (fun o => (V.X o).finrank_eq) V.aux_sym_95
    (aux_sym_6423.aux_sym_16 Λ A pivot) D (fun o => (hD o).1) (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  refine ⟨min ρ₀ (ρ₀ / c'), lt_min h_step_8417 (div_pos h_step_8417 h_step_51377), fun o hsize => ?_⟩
  have aux_sym_5952 := V.aux_sym_95 o
  have h_step_735 : ∀ l, (h o).fld_2796 l ∈ Λ := fun l => hΛ o ▸ Or.inl ⟨l, rfl⟩
  have h_step_39648 : ∀ v, (h o).place_fld_2 v ∈ Λ := fun v => hΛ o ▸ Or.inr ⟨v, rfl⟩
  have h_step_15537 : (V.X o).size ≤ ρ₀ * V.J o :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have h_step_28481 : c' * (V.X o).size ≤ ρ₀ * V.J o := by
    have := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ h_step_51377] at this
    linarith
  have hlt := hρ o (fun v => ⟨_, h_step_39648 v⟩) (fun w => ⟨_, h_step_735 w.maximalIdeal⟩)
    ((aux_sym_2482.aux_le_lem_6340 _).trans h_step_15537)
    (fun w z hz => by
      have := ((hD o).2.aux_lem_29128 (h_step_735 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => ((hc' (hD o).2 (h_step_39648 v)).1 z hz).trans (Real.exp_le_exp.2 h_step_28481))
  have hU := (h o).fld_698
  have hq := (h o).q_pos
  rw [finrank_log_eq_of_number_field_lem_6 hU (r := (((h o).U * (h o).q : ℕ) : ℚ)⁻¹) (by positivity)
    (fun w => ((hD o).2.aux_lem_29128 (h_step_735 w.maximalIdeal)).2)
    (fun v => (hc' (hD o).2 (h_step_39648 v)).2)] at hlt
  have aux_sym_5417 : Real.log (((((h o).U * (h o).q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) + Real.log (h o).U = -Real.log (h o).q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [aux_sym_5417] at hlt
  have hd : (1 : ℝ) ≤ finrank ℚ (V.X o).F := by exact_mod_cast Module.finrank_pos
  have hq' := (h o).log_fld_58
  have hlq : 0 ≤ Real.log (h o).q := le_trans (by positivity) hq'
  nlinarith [mul_le_mul_of_nonneg_right hd hlq]

private def AuxNs5542.aux_decl_105 {V : AuxNs1083 hT s d Ω} {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ}
    {c δ : ℝ} {p : Ω → Prop} {o : Subtype p} (h : AuxNs5542 V pivot A c δ o.1) :
    AuxNs5542 (V.aux_sym_254 Subtype.val) pivot A c δ o where
  q := h.q
  U := h.U
  t := h.t
  fld_2796 := h.fld_2796
  place_fld_2 := h.place_fld_2
  q_pos := h.q_pos
  fld_698 := h.fld_698
  aux_sym_8935 := h.aux_sym_8935
  aux_sym_1894 := h.aux_sym_1894
  aux_sym_4943 := h.aux_sym_4943
  fld_2064 := h.fld_2064
  log_fld_58 := h.log_fld_58
  aux_sym_5092 := h.aux_sym_5092
  fld_1287 := h.fld_1287
  fld_1580 := h.fld_1580

theorem AuxNs1083.exp_le_lem_76 (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hs : s.AuxNs670) (V : AuxNs1083 hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (δ * V.J o) := by
  classical
  obtain ⟨A, c, -, hch⟩ := V.exp_le_lem_104 hδ
  obtain ⟨ρ, hρ, hP⟩ := aux_exists_lem_439 (S := Fin (auxDef_6044 s.σ.g 4) × Set (aux_sym_6423 s)) id
    (P := fun ρ pl => ∀ o : {o : Ω // ∃ h : AuxNs5542 V pl.1 A c δ o, h.aux_sym_4169 = pl.2},
      ¬(V.X o.1).size ≤ ρ * V.J o.1)
    (fun ρ ρ' pl _ h_step_2917 hP o hle => hP o
      (hle.trans (mul_le_mul_of_nonneg_right h_step_2917 (by linarith [V.aux_sym_95 o.1]))))
    (fun pl => by
      obtain ⟨ρ, hρ, hP⟩ := AuxNs5542.aux_le_lem_3858 h_step_50015 hs (V := V.aux_sym_254 Subtype.val) hδ
        (Λ := pl.2)
        (fun (o : {o : Ω // ∃ h : AuxNs5542 V pl.1 A c δ o, h.aux_sym_4169 = pl.2}) =>
          AuxNs5542.aux_decl_105 (Classical.choose o.2))
        (fun o => Classical.choose_spec o.2)
      exact ⟨ρ, hρ, fun aux_sym_671 aux_sym_7039 => by obtain rfl : aux_sym_671 = pl := aux_sym_7039; exact hP⟩)
  refine ⟨ρ, hρ, fun o hsize a => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ := Finite.exists_max fun b => V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, b⟩
  obtain ⟨hc⟩ := hch o pivot hmax (hlt.le.trans (hmax a))
  exact hP (pivot, hc.aux_sym_4169) ⟨o, hc, rfl⟩ hsize

end aux_sym_5167.aux_sym_3096
