module

public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Matrix.MatrixDefs3
public import Proofs.Matrix.MatrixSubmoduleLinearMap39
public import Proofs.Matrix.MatrixSubmoduleEnnrealDefs2

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4180

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : AuxNs6349 R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def AuxNs2430.aux_sym_272 (w : AuxNs2430 R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem AuxNs2430.aux_le_lem_2785 {w w' : AuxNs2430 R T ι} (h : w.val (submoduleDef_94 R) ≤ w'.val (submoduleDef_94 R)) :
    w.aux_sym_272 r ≤ w'.aux_sym_272 r := by
  obtain ⟨y, hy⟩ := aux_lem_9777 (R := R) w.a w.k
  have hmem : aux_sym_47 (AuxStruct27 R T) w.p y ∈ w'.val (submoduleDef_94 R) :=
    h (iff_of_matrix_lem_24.2 ⟨y, hy.mem, hy.ker, rfl⟩)
  obtain ⟨z, hz, h_step_49685, hpz⟩ := iff_of_matrix_lem_24.1 hmem
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by rw [h_step_49685, aux_sym_2933])
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.aux_sym_3775 hθ (l := l) (l' := l') (by rw [hl, zero_add]) hl'

variable (R T) in
@[reducible] def aux_sym_376 : AuxStruct26.{0} R :=
  AuxStruct26.aux_decl_157 (AuxStruct27 R T) (fun ι => Set.range (AuxNs2430.val (submoduleDef_94 R) : AuxNs2430 R T ι → _)) (aux_lem_2001 aux_eq_lem_3131)

def aux_sym_272 (A : (aux_sym_376 R T).Sub ι) : ℝ := A.2.choose.aux_sym_272 r

theorem aux_sym_8592 (A : (aux_sym_376 R T).Sub ι) (w : AuxNs2430 R T ι) (h : w.val (submoduleDef_94 R) = A.1) :
    aux_sym_272 r A = w.aux_sym_272 r :=
  le_antisymm (AuxNs2430.aux_le_lem_2785 r (A.2.choose_spec.trans h.symm).le)
    (AuxNs2430.aux_le_lem_2785 r (h.trans A.2.choose_spec.symm).le)

theorem aux_lem_21292 : AuxNs124 (M := aux_sym_376 R T) (aux_sym_272 r) where
  mono {ι} _ A B hAB := AuxNs2430.aux_le_lem_2785 r (by rwa [A.2.choose_spec, B.2.choose_spec])
  matrix_fld_27 {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [aux_sym_8592 r A w hw, aux_sym_8592 r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [AuxStruct26.Sub.eq_of_matrix_lem_4, ← hw]; exact (aux_lem_4806 _ _ _ _).symm),
      aux_sym_8592 r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [AuxStruct26.Sub.aux_eq_lem_33, AuxStruct26.Sub.comap_eq_of_matrix_lem_3, AuxStruct26.Sub.aux_eq_lem_65, ← hw]
        exact (submodule_comap_eq_of_matrix_lem _ _ _ _).symm)]
    simp only [AuxNs2430.aux_sym_272, r.eq_of_matrix_lem_248]
    ring

variable (R) in
def aux_sym_40 (t : T) : (aux_sym_376 R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem aux_iff_lem_1490 {t : T} {x : Unit → AuxStruct27 R T} : x ∈ (aux_sym_40 R t).1 ↔ x () ∈ submoduleDef_94 R t := by
  change x ∈ aux_sym_3958 _ _ _ _ ↔ _
  simpa [iff_of_matrix_lem_24] using ⟨fun h => h (), fun h _ => h⟩

theorem aux_mono_lem_103 : Monotone (aux_sym_40 R : T → _) := fun _ _ h =>
  AuxStruct26.Sub.aux_iff_lem_16.2 fun _ hx => aux_iff_lem_1490.2 (submodule_mono_lem h (aux_iff_lem_1490.1 hx))

theorem aux_eq_lem_2316 : aux_sym_40 R (⊤ : T) = ⊤ :=
  AuxStruct26.Sub.ext fun x => by simp [aux_iff_lem_1490, aux_eq_lem_3131]

theorem finset_eq_of_matrix_lem (a : ι → T) (t : Matrix κ ι R) :
    aux_sym_272 r (Finset.univ.sup fun i => AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (aux_sym_40 R (a i))) = r.N a t := by
  rw [aux_sym_8592 r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp only [AuxNs2430.aux_sym_272, r.matrix_eq_lem_3, r.zero, sub_zero]
  · change aux_sym_3958 _ _ _ _ = _
    rw [matrix_linear_map_lem_2, AuxStruct26.Sub.eq_of_finset_lem_355, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [AuxStruct26.Sub.aux_sym_139, aux_iff_lem_1490, funext_iff, aux_sym_9294]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩

theorem i_sup_lem_8 {M : aux_sym_3844.{0} R} (A : ι → M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [aux_sym_3844.aux_sym_6360, Finset.sup_univ_eq_iSup]

theorem AuxNs6349.aux_lem_6750 : ∃ (M : aux_sym_3844.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      aux_sym_3844.aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := aux_lem_21292 r
  obtain ⟨N, φ, hφ⟩ := AuxStruct318.aux_lem_5432 (AuxStruct318.aux_decl_157 (aux_sym_376 R T) _ hx.aux_lem_2791)
  have key : ∀ {ι : Type} [Fintype ι] (A : (aux_sym_376 R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (aux_sym_272 r A) := fun A => by
    rw [← φ.aux_sym_7875, hφ]
    change ENNReal.ofReal (_ - aux_sym_272 r (A ⊓ ⊥)) = _
    simp [hx.aux_decl_417]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (aux_sym_40 R s), fun _ _ h => φ.mono (aux_mono_lem_103 h),
    by simp only [aux_eq_lem_2316, φ.aux_eq_lem_15408], ?_⟩
  · rw [← φ.aux_eq_lem_15408, key]; exact ENNReal.ofReal_ne_top
  intro ι κ _ _ a t
  rw [i_sup_lem_8]
  change (N.rel _ ⊥).toReal = _
  simp only [← AuxStruct26.Hom.aux_eq_lem_5192, ← AuxStruct26.Hom.eq_of_finset_lem_314]
  rw [key, ENNReal.toReal_ofReal (hx.aux_decl_417.symm.le.trans (hx.mono bot_le)), finset_eq_of_matrix_lem]

end aux_sym_4249.AuxNs4180
