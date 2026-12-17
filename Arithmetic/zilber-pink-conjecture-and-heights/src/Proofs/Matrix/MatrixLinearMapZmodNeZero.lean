module

public import Proofs.Measure.MeasureMatrixDet27

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5458
variable {p : ℕ} [Fact p.Prime]

theorem aux_ne_zero_lem_459 : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
theorem aux_eq_lem_10565 : zmodFinsuppDef_2 (e p 0 + e p 1) = finsuppDef_53 p 0 + finsuppDef_53 p 1 := by
  rw [aux_eq_lem_5412, aux_eq_lem_14017, aux_eq_lem_14017]
theorem aux_lem_10369 : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) :=
  aux_eq_lem_10565 (p := p) ▸ aux_lem_29642 aux_ne_zero_lem_459
theorem aux_eq_lem_549 : auxDef_8764 (finsuppDef_53 p 0 + finsuppDef_53 p 1) = e p 0 + e p 1 :=
  aux_eq_lem_10565 (p := p) ▸ aux_eq_lem_6922 aux_ne_zero_lem_459
theorem iff_of_zmod_lem_3 {c : ZMod p} (hc : c ≠ 0) {φ : AuxNs781 p} : AuxNs5229 p (c • φ) ↔ AuxNs5229 p φ :=
  ⟨fun h => inv_smul_smul₀ hc φ ▸ h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem eq_of_zmod_lem_131 {c : ZMod p} (hc : c ≠ 0) {φ : AuxNs781 p} (h : AuxNs5229 p φ) :
    auxDef_8764 (c • φ) = c • auxDef_8764 φ := by
  rw [← aux_eq_lem_6922 (smul_ne_zero hc (aux_ne_zero_lem_516 h)), eq_of_zmod_lem_305, aux_eq_lem_8875 h]
theorem eq_of_zmod_lem_255 (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : AuxNs781 p) : aux_decl_995 ι (c • φ) = c • aux_decl_995 ι φ := rfl

theorem aux_ne_zero_lem_246 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : ∃ i, finsuppDef_53 p i v ≠ 0 :=
  not_forall.1 fun h => aux_sym_6589 (Finsupp.ext h)

theorem aux_ne_zero_lem_1120 {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : ∃ v, φ v ≠ 0 :=
  not_forall.1 fun h => hφ.1 (LinearMap.ext h)

theorem aux_lem_25785 {v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (h : φ v ≠ 0) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = v ∧ aux_decl_593 g (finsuppDef_53 p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) (fun i j => by simp [Subsingleton.elim i j, h])
  exact ⟨g, hg 0⟩

theorem aux_lem_4759 (ι : ℕ ↪ ℕ) : ∃ g : AuxNs6406 p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = aux_sym_2184 ι v) ∧
    ∀ φ ∈ [finsuppDef_53 p 0, finsuppDef_53 p 1, finsuppDef_53 p 0 + finsuppDef_53 p 1], aux_decl_593 g φ = aux_decl_995 ι φ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (n := 2) (fun i => e p (ι i)) (fun i => finsuppDef_53 p (ι i))
    (fun _ => aux_lem_23404 _) (fun i j => by simp [Fin.val_inj])
  have h0 := hg 0
  have h1 := hg 1
  simp at h0 h1
  have a := h0.2.trans (aux_eq_lem_6930 ι 0).symm
  have b := h1.2.trans (aux_eq_lem_6930 ι 1).symm
  refine ⟨g, by simp [h0, h1], by simp [a, b]; exact congrArg₂ (· + ·) a b⟩

def aux_sym_159 (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)
theorem aux_eq_lem_5055 : aux_sym_159 p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  simp [OnePoint.smul_infty_eq_ite, aux_sym_159]
theorem zmod_eq_lem_62 : aux_sym_159 p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [OnePoint.smul_some_eq_ite, aux_sym_159]
theorem aux_lem_19431 {s : ZMod p} (hs : s ≠ 0) :
    aux_sym_159 p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  simp [OnePoint.smul_some_eq_ite, aux_sym_159, hs, neg_div]

theorem zmod_ne_zero_lem_18 (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ zmodFinsuppDef_2 (zmodDef_275 s) = c • auxDef_13650 (aux_sym_159 p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ auxDef_13650 s = zmodFinsuppDef_2 (c • zmodDef_275 (aux_sym_159 p • s)) := by
  induction s using OnePoint.rec with
  | infty => exact ⟨⟨-1, by simp, by simp [aux_eq_lem_5055, zmodDef_275, auxDef_13650]⟩, 1, one_ne_zero, by
      simp [aux_eq_lem_5055, zmodDef_275, auxDef_13650]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨⟨1, one_ne_zero, by simp [zmod_eq_lem_62, zmodDef_275, auxDef_13650]⟩, -1, by simp,
        by simpa [zmod_eq_lem_62, zmodDef_275, auxDef_13650] using (eq_of_zmod_lem_305 (-1) (e p 1)).symm⟩
    · refine ⟨⟨-s, neg_ne_zero.2 hs, ?_⟩, s, hs, ?_⟩ <;>
        simp only [aux_lem_19431 hs, zmodDef_275, auxDef_13650, aux_eq_lem_5412, eq_of_zmod_lem_305, aux_eq_lem_14017, smul_add,
          smul_sub, smul_smul] <;> field_simp <;> module

end aux_sym_4249.aux_sym_1256.AuxNs5458
