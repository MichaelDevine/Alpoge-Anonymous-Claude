module

public import Proofs.Measure.MeasureMatrixTendsto9
public import Proofs.Matrix.MatrixDefs2
public import Proofs.Matrix.MatrixSubmoduleLinearMap
public import Proofs.Matrix.MatrixSubmoduleEnnrealDefs

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4180

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : AuxNs6349 R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def AuxNs2430.aux_sym_272 (w : AuxNs2430 R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem AuxNs2430.aux_le_lem_2785 {w w' : AuxNs2430 R T ι} (h : w.val (submoduleDef_94 R) ≤ w'.val (submoduleDef_94 R)) : w.aux_sym_272 r ≤ w'.aux_sym_272 r := by
  obtain ⟨y, hy⟩ := aux_lem_9777 w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := iff_of_matrix_lem_24.1 (h (iff_of_matrix_lem_24.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (aux_sym_2933 y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.aux_sym_3775 hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def aux_sym_376 : AuxStruct26.{0} R :=
  AuxStruct26.aux_decl_157 (AuxStruct27 R T) (fun ι => Set.range (AuxNs2430.val (submoduleDef_94 R) : AuxNs2430 R T ι → _)) (aux_lem_2001 aux_eq_lem_3131)

def aux_sym_272 (A : (aux_sym_376 R T).Sub ι) : ℝ := A.2.choose.aux_sym_272 r

theorem aux_sym_8592 (A : (aux_sym_376 R T).Sub ι) (w : AuxNs2430 R T ι) (h : w.val (submoduleDef_94 R) = A.1) : aux_sym_272 r A = w.aux_sym_272 r :=
  le_antisymm (AuxNs2430.aux_le_lem_2785 r (A.2.choose_spec.trans h.symm).le) (AuxNs2430.aux_le_lem_2785 r (A.2.choose_spec.trans h.symm).ge)

theorem aux_lem_21292 : AuxNs124 (M := aux_sym_376 R T) (aux_sym_272 r) where
  mono {_ _ A B} h := AuxNs2430.aux_le_lem_2785 r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  matrix_fld_27 t A := by
    obtain ⟨w, hw⟩ := A.2
    have aux_sym_5181 : AuxNs2430.val (submoduleDef_94 R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥).1 := by
      rw [AuxStruct26.Sub.aux_eq_lem_33, AuxStruct26.Sub.comap_eq_of_matrix_lem_3, AuxStruct26.Sub.aux_eq_lem_65, ← hw]
      exact (submodule_comap_eq_of_matrix_lem w.a w.k w.p t).symm
    have aux_sym_6739 : AuxNs2430.val (submoduleDef_94 R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [AuxStruct26.Sub.eq_of_matrix_lem_4, ← hw]
      exact (aux_lem_4806 w.a w.k w.p t).symm
    rw [aux_sym_8592 r A w hw, aux_sym_8592 r _ _ aux_sym_5181, aux_sym_8592 r _ _ aux_sym_6739]
    simp only [AuxNs2430.aux_sym_272, r.eq_of_matrix_lem_248]
    ring

variable (R) in
def aux_sym_40 (t : T) : (aux_sym_376 R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem aux_iff_lem_1490 {t : T} {x : Unit → AuxStruct27 R T} : x ∈ (aux_sym_40 R t).1 ↔ x () ∈ submoduleDef_94 R t := by
  refine iff_of_matrix_lem_24.trans ⟨?_, fun h => ⟨x, fun _ => h, aux_sym_2933 _, aux_sym_324 _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [aux_sym_324]
  exact hy ()

theorem aux_mono_lem_103 : Monotone (aux_sym_40 R : T → _) := fun _ _ h _ hx => aux_iff_lem_1490.2 (submodule_mono_lem h (aux_iff_lem_1490.1 hx))

theorem aux_eq_lem_2316 : aux_sym_40 R (⊤ : T) = ⊤ := top_unique fun _ _ => aux_iff_lem_1490.2 (aux_eq_lem_3131 (R := R) (T := T) ▸ trivial)

theorem finset_eq_of_matrix_lem (a : ι → T) (t : Matrix κ ι R) :
    aux_sym_272 r (Finset.univ.sup fun i => AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (aux_sym_40 R (a i))) = r.N a t := by
  rw [aux_sym_8592 r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [AuxNs2430.aux_sym_272, r.matrix_eq_lem_3, r.zero, sub_zero]
  · rw [AuxStruct26.Sub.eq_of_finset_lem_355, Finset.sup_univ_eq_iSup]
    refine (matrix_linear_map_lem_2 a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [AuxStruct26.Sub.aux_iff_lem_2056, aux_iff_lem_1490, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem i_sup_lem_8 {M : aux_sym_3844.{0} R} (A : ι → M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem AuxNs6349.aux_lem_6750 : ∃ (M : aux_sym_3844.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      aux_sym_3844.aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (U (a i))) = r.N a t := by
  have h := aux_lem_21292 r
  obtain ⟨N, φ, hφ⟩ := (AuxStruct318.aux_decl_157 (aux_sym_376 R T) _ h.aux_lem_2791).aux_lem_5432
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (aux_sym_376 R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (aux_sym_272 r A) := by
    intro ι _ A
    rw [← φ.aux_sym_7875, hφ]
    simp only [inf_bot_eq, h.aux_decl_417, sub_zero]
  have hfin : N.rel (⊤ : N.toAuxStruct26.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.aux_eq_lem_15408, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (aux_sym_40 R t), fun _ _ e => φ.mono (aux_mono_lem_103 e), ?_, fun a t => ?_⟩
  · simp only [aux_eq_lem_2316, φ.aux_eq_lem_15408]
  · rw [i_sup_lem_8, ← finset_eq_of_matrix_lem, ← ENNReal.toReal_ofReal (r := aux_sym_272 r _) (h.aux_decl_417.ge.trans (h.mono bot_le)), ← hlen,
      φ.eq_of_finset_lem_314]
    simp only [φ.aux_eq_lem_5192]

end aux_sym_4249.AuxNs4180
