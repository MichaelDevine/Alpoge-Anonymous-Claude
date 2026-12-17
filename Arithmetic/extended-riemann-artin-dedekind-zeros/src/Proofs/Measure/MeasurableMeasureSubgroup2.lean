module
public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasurableMeasureIntegrable85

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1062
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}

omit [Fact p.Prime] in
private theorem of_measurable_nnreal_lem_29 {f γ : ℝ → ℝ≥0} (hf : Measurable f) (hγ : aux_sym_5666 p γ) (hle : ∀ μ, f μ ≤ γ μ) :
    aux_sym_5666 p f := by
  refine ⟨hf, ?_⟩
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem of_nnreal_lem_141 {f γ : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (f + γ) := by
  refine ⟨hf.1.add hγ.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨B + C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hB ⟨μ, hμ, rfl⟩) (hC ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem of_nnreal_lem_142 (k : ℕ) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) : aux_sym_5666 p (k • f) := by
  have hm : Measurable (k • f) := by
    have : k • f = fun μ => (k : ℝ≥0) * f μ := by
      funext μ
      simp [nsmul_eq_mul]
    rw [this]
    exact measurable_const.mul hf.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨k • B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nsmul_le_nsmul_right (hB ⟨μ, hμ, rfl⟩) k

private theorem of_nnreal_lem_383 {ω c : ℝ → ℝ≥0} (hω : aux_sym_5666 p ω) (hc : aux_sym_5666 p c) (i : Fin (r + 1)) (m : ℕ) :
    aux_sym_8188 p (aux_sym_9833.Cone.aux_sym_8429 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 ω) (aux_sym_9833.Cone.auxDef_5939 1 c) i) p m) := by
  have hγ : aux_sym_5666 p ((r - (i : ℕ)) • ω + c) := of_nnreal_lem_141 (of_nnreal_lem_142 _ hω) hc
  have aux_sym_10077 : ∀ k μ, aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 ω) (aux_sym_9833.Cone.auxDef_5939 1 c) i k μ ≤
      ((r - (i : ℕ)) • ω + c) μ := by
    intro k μ
    simp only [aux_sym_709, aux_sym_9833.Cone.auxDef_5939, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hmeas : ∀ k, Measurable (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 ω) (aux_sym_9833.Cone.auxDef_5939 1 c) i k) := by
    intro k
    have h1 := (of_nnreal_lem_142 (r - (i : ℕ)) hω).1
    simp only [aux_sym_709, aux_sym_9833.Cone.auxDef_5939]
    split_ifs
    · exact h1.add hc.1
    · simp only [_root_.smul_zero, add_zero]
      exact measurable_const
  refine ⟨of_measurable_nnreal_lem_29 ?_ hγ fun μ => ?_, fun μ hμ => ?_⟩
  · exact ((hmeas m).sub (hmeas (m + 1))).indicator aux_sym_9833.Cone.measurable_lem_43
  · simp only [aux_sym_9833.Cone.aux_sym_8429, aux_sym_9833.aux_sym_23]
    exact (Set.indicator_le_self _ _ μ).trans (tsub_le_self.trans (aux_sym_10077 m μ))
  · simp only [aux_sym_9833.Cone.aux_sym_8429, aux_sym_9833.aux_sym_23]
    exact Set.indicator_of_notMem hμ _

private theorem eq_of_zmod_nnreal_lem_64 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, aux_sym_8188 p (aux_sym_9833.Cone.aux_sym_8429 a p m)) (g : auxDef_4947)
    {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : g • aux_sym_9833.zmodPrimeNnrealDef_6 S n a E = aux_sym_9833.zmodPrimeNnrealDef_6 S n a (aux_decl_574 g E) := by
  rw [aux_sym_9833.Cone.finset_eq_lem_57, aux_sym_9833.Cone.finset_eq_lem_57, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun m hm => (S.aux_sym_10068 (ha m) (Finset.mem_range.1 hm)).eqv g E hE

private theorem eq_of_zmod_nnreal_lem_47 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α m, aux_sym_8188 p (aux_sym_9833.Cone.aux_sym_8429 (A α) p m)) (g : auxDef_4947) {F : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    g • aux_sym_9833.Cone.aux_decl_413 S n A F = aux_sym_9833.Cone.aux_decl_413 S n A (aux_decl_574 g F) := by
  simp only [aux_sym_9833.Cone.aux_decl_413, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun α _ => eq_of_zmod_nnreal_lem_64 S (hA α) g (((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α)

theorem eq_of_zmod_lem_229 {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 1)} (aux_sym_5944 : AuxNs2909 Z) {Δ : Type} {Z' : aux_sym_1797 → Δ}
    (h_step_29191 : Indep Z Z') :
    ∃ (ι : ℕ ↪ ℕ) (g : auxDef_4947), aux_decl_574 g Z = zmodDef_278 ι r ∧
      (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).auxDef_7216 (aux_decl_574 g Z') := by
  classical
  obtain ⟨B, hB, hoff⟩ := AuxNs2909.aux_lem_17258 aux_sym_5944 h_step_29191
  have hq : 2 ≤ p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).two_le
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg, hcov⟩ := aux_sym_788.aux_lem_4483 (q := p ^ 1) (E := fun (α : Fin (r + 1)) ω => Z ω α) hq hB aux_sym_5944
    (Fin.valEmbedding.trans (Function.Embedding.refl ℕ))
  refine ⟨Function.Embedding.refl ℕ, g⁻¹, ?_, ?_⟩
  · funext ω l
    have h1 := congrFun (hg l) (g.1 ω)
    simp only [aux_decl_574, Function.comp_apply, Equiv.symm_apply_apply] at h1
    show Z ((g⁻¹ : auxDef_4947).1.symm ω) l = aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0) ω
    have h2 : (g⁻¹ : auxDef_4947).1.symm ω = g.1 ω := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [h2, ← h1, aux_sym_4243, finsupp_eq_lem_8]
    rfl
  · have h2 : (aux_sym_788.mk g (Finset.univ.image fun α : Fin (r + 1) =>
        aux_sym_225 (p ^ 1) ((Fin.valEmbedding.trans (Function.Embedding.refl ℕ)) α))).auxDef_7216 Z' :=
      ⟨hoff.1, hcov ▸ hoff.2⟩
    have h3 := aux_sym_1069.aux_lem_32473 h2 g⁻¹
    convert h3 using 1
    simp only [aux_sym_788.move, aux_sym_788.aux_decl_51, inv_mul_cancel]
    congr 1
    ext x
    simp [finsetDef_233, Fin.exists_iff]


theorem of_zmod_nnreal_lem_72 {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 1)} (aux_sym_5944 : AuxNs2909 Z) {ω c : ℝ → ℝ≥0}
    (hω : aux_sym_5666 p ω) (hc : aux_sym_5666 p c) (g : auxDef_4947) (w : AuxNs269) :
    g • zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 ω) (aux_sym_9833.Cone.auxDef_5939 1 c)) Z w =
      zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 ω) (aux_sym_9833.Cone.auxDef_5939 1 c)) (aux_decl_574 g Z) w := by
  have hA : ∀ (i : Fin (r + 1)) m,
      aux_sym_8188 p (aux_sym_9833.Cone.aux_sym_8429 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 ω) (aux_sym_9833.Cone.auxDef_5939 1 c) i) p m) :=
    of_nnreal_lem_383 hω hc
  cases w with
  | none =>
    exact eq_of_zmod_nnreal_lem_47 S (fun α m => hA (Fin.rev α) m) g aux_sym_5944
  | some v =>
    exact eq_of_zmod_nnreal_lem_47 S hA g (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _)


end aux_sym_10207.AuxNs829.AuxNs1062
