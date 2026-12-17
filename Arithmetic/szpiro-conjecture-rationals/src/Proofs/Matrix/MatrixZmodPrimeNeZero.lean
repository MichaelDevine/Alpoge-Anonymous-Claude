module

public import Proofs.Measure.MeasureMatrixDet7

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5458
variable {p : ℕ} [Fact p.Prime]

theorem aux_ne_zero_lem_459 : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
theorem aux_eq_lem_10565 : zmodFinsuppDef_2 (e p 0 + e p 1) = finsuppDef_53 p 0 + finsuppDef_53 p 1 := by rw [aux_eq_lem_5412, aux_eq_lem_14017, aux_eq_lem_14017]
theorem aux_lem_10369 : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := by
  rw [← aux_eq_lem_10565]; exact aux_lem_29642 aux_ne_zero_lem_459
theorem aux_eq_lem_549 : auxDef_8764 (finsuppDef_53 p 0 + finsuppDef_53 p 1) = e p 0 + e p 1 := by
  rw [← aux_eq_lem_10565, aux_eq_lem_6922 aux_ne_zero_lem_459]
theorem iff_of_zmod_lem_3 {c : ZMod p} (hc : c ≠ 0) {φ : AuxNs781 p} : AuxNs5229 p (c • φ) ↔ AuxNs5229 p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem eq_of_zmod_lem_131 {c : ZMod p} (hc : c ≠ 0) {φ : AuxNs781 p} (h : AuxNs5229 p φ) : auxDef_8764 (c • φ) = c • auxDef_8764 φ := by
  conv_lhs => rw [← aux_eq_lem_8875 h, ← eq_of_zmod_lem_305]
  exact aux_eq_lem_6922 (smul_ne_zero hc (aux_ne_zero_lem_516 h))
theorem eq_of_zmod_lem_255 (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : AuxNs781 p) : aux_decl_995 ι (c • φ) = c • aux_decl_995 ι φ := rfl

theorem aux_ne_zero_lem_246 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : ∃ i, finsuppDef_53 p i v ≠ 0 := Finsupp.ne_iff.1 aux_sym_6589
theorem aux_ne_zero_lem_1120 {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem aux_lem_25785 {v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (h : φ v ≠ 0) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = v ∧ aux_decl_593 g (finsuppDef_53 p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem aux_lem_4759 (ι : ℕ ↪ ℕ) : ∃ g : AuxNs6406 p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = aux_sym_2184 ι v) ∧
    ∀ φ ∈ [finsuppDef_53 p 0, finsuppDef_53 p 1, finsuppDef_53 p 0 + finsuppDef_53 p 1], aux_decl_593 g φ = aux_decl_995 ι φ := by
  obtain ⟨c, aux_sym_6589, hφ, -⟩ := aux_lem_14989 (p := p) ι
  obtain ⟨n, h⟩ := (((aux_sym_6589 (e p 0)).and ((aux_sym_6589 (e p 1)).and (aux_sym_6589 (e p 0 + e p 1)))).and
    ((hφ _ (aux_lem_23404 0)).and ((hφ _ (aux_lem_23404 1)).and (hφ _ aux_lem_10369)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def aux_sym_159 (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem aux_eq_lem_5055 : aux_sym_159 p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [aux_sym_159]
theorem zmod_eq_lem_62 : aux_sym_159 p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [aux_sym_159]
theorem aux_lem_19431 {s : ZMod p} (hs : s ≠ 0) : aux_sym_159 p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [aux_sym_159, hs, div_eq_mul_inv]

theorem zmod_ne_zero_lem_18 (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ zmodFinsuppDef_2 (zmodDef_275 s) = c • auxDef_13650 (aux_sym_159 p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ auxDef_13650 s = zmodFinsuppDef_2 (c • zmodDef_275 (aux_sym_159 p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [aux_eq_lem_5055]
    exact ⟨⟨-1, by simp, by simp [zmodDef_275, auxDef_13650]⟩, 1, one_ne_zero, by simp [zmodDef_275, auxDef_13650]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [zmod_eq_lem_62]
      exact ⟨⟨1, one_ne_zero, by simp [zmodDef_275, auxDef_13650]⟩, -1, by simp,
        by rw [eq_of_zmod_lem_305]; simp [zmodDef_275, auxDef_13650]⟩
    · rw [aux_lem_19431 hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [zmodDef_275, auxDef_13650, aux_eq_lem_5412, eq_of_zmod_lem_305, smul_sub, smul_smul, hs]
      · rw [eq_of_zmod_lem_305]
        simp only [zmodDef_275, auxDef_13650, aux_eq_lem_5412, eq_of_zmod_lem_305, aux_eq_lem_14017, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end aux_sym_4249.aux_sym_1256.AuxNs5458
