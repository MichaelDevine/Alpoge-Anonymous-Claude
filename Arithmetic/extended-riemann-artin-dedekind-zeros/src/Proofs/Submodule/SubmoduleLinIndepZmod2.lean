module
public import Proofs.Measure.MeasureLinearMapPrimeDefs2
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4995
open aux_sym_10020 AuxNs355

section State
variable {K : Type} [Field K] {M N P : aux_sym_3844.{0} K}
def auxDef_12673 (M : aux_sym_3844.{0} K) : aux_sym_3844.AuxStruct334 M M where
  aux_sym_8744 _ _ := OrderHom.id
  aux_sym_6370 _ _ _ := rfl
  aux_sym_6579 _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  aux_sym_8088 _ _ := rfl
def auxDef_606 (d : aux_sym_3844.AuxStruct334 M N) (d' : aux_sym_3844.AuxStruct334 N P) : aux_sym_3844.AuxStruct334 M P where
  aux_sym_8744 ι _ := (d'.aux_sym_8744 ι).comp (d.aux_sym_8744 ι)
  aux_sym_6370 ι _ A := (d'.aux_sym_6370 ι _).trans (d.aux_sym_6370 ι A)
  aux_sym_6579 ι _ := by simp [d.aux_sym_6579, d'.aux_sym_6579]
  map_le t A := (d'.map_le t _).trans ((d'.aux_sym_8744 _).mono (d.map_le t A))
  le_comap t B := ((d'.aux_sym_8744 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  aux_sym_8088 A B := by simp [d.aux_sym_8088, d'.aux_sym_8088]
theorem aux_eq_lem_15453 (d : aux_sym_3844.AuxStruct334 M N) (d' : aux_sym_3844.AuxStruct334 N P) (x) :
    (auxDef_606 d d').aux_sym_4638 x = d'.aux_sym_4638 (d.aux_sym_4638 x) := rfl
structure AuxNs343 (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : aux_sym_3844.{0} K
  d : aux_sym_3844.AuxStruct334 M N
  aux_sym_2786 : ∀ g ∈ 𝒢, aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 g.1) (d.aux_sym_4638 g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def AuxNs343.init (h : ∀ g ∈ 𝒢, aux_sym_6440.aux_sym_9799 g.1 g.2) : AuxNs343 𝒢 := ⟨M, auxDef_12673 M, h⟩
theorem AuxNs343.aux_eq_lem_5065 (h : ∀ g ∈ 𝒢, aux_sym_6440.aux_sym_9799 g.1 g.2) (x) : (AuxNs343.init h).d.aux_sym_4638 x = x := rfl
theorem AuxNs343.aux_eq_lem_15705 (σ : AuxNs343 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : aux_sym_6440.AuxNs5301 n n' x) :
    σ.d.aux_sym_4638 (x ⊞₂ n) = σ.d.aux_sym_4638 x ⊞₂ σ.d.aux_sym_4638 n ∧ σ.d.aux_sym_4638 (x ⊞₂ n') = σ.d.aux_sym_4638 x ⊞₂ σ.d.aux_sym_4638 n' := by
  have o : aux_sym_6440.aux_sym_9799 (σ.d.aux_sym_4638 n) (σ.d.aux_sym_4638 n') := σ.aux_sym_2786 (n, n') h
  have := ((aux_lem_12181 σ.d o).aux_sym_6701 x).1 hx
  have := o.aux_le_lem_6218 (σ.d.aux_sym_4638 x)
  constructor <;> apply σ.d.aux_eq_lem_15705 <;> linarith [σ.d.aux_le_lem_6218 x n, σ.d.aux_le_lem_6218 x n']
theorem AuxNs343.aux_le_lem_3891 (σ : AuxNs343 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, aux_sym_6440.AuxNs5301 g.1 g.2 V) :
    ∃ τ : AuxNs343 𝒢, (∀ x y, aux_sym_6129 (σ.d.aux_sym_4638 x) (σ.d.aux_sym_4638 y) ≤ aux_sym_6129 (τ.d.aux_sym_4638 x) (τ.d.aux_sym_4638 y)) ∧
      (∀ z, aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 V) = aux_sym_6129 (σ.d.aux_sym_4638 z) (σ.d.aux_sym_4638 V)) ∧
      ∀ z x, aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 x ⊞₂ τ.d.aux_sym_4638 V) =
        aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 x) + aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 V) := by
  obtain ⟨N', d', V', -, hg, -, -, h_step_19063, -⟩ :=
    aux_sym_3844.aux_eq_lem_1427 σ.N (σ.d.aux_sym_4638 V) (aux_sym_3844.AuxStruct247.triv Unit σ.N) fun _ => rfl
  refine ⟨⟨N', auxDef_606 σ.d d', fun g hg' => ?_⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;>
    simp only [aux_eq_lem_15453]
  · have o := σ.aux_sym_2786 g hg'
    refine h_step_19063 _ _ o ((o.aux_sym_6701 _).2 (le_antisymm (o.aux_le_lem_6218 _) ?_))
    linarith [σ.d.aux_le_lem_6218 V g.1, σ.d.aux_le_lem_6218 V g.2, ((aux_lem_12181 σ.d o).aux_sym_6701 V).1 (hV g hg')]
  exacts [d'.aux_le_lem_6218 _ _, hg.aux_sym_4277 _, hg.aux_sym_2786.aux_lem_27896 (hg.aux_sym_10934 _) (hg.aux_sym_10934 _)]
theorem aux_lem_29127 {L : Type*} [aux_sym_7861 L] {n n' x y : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 n n')
    (hx : aux_sym_6440.AuxNs5301 n n' x) (hy : aux_sym_6440.AuxNs5301 n n' y) : aux_sym_6440.AuxNs5301 n n' (x ⊞₂ y) := h.aux_lem_29127 hx hy

end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def aux_decl_796 : OnePoint (ZMod p) → auxDef_270 p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def zmodDef_59 : OnePoint (ZMod p) → AuxNs781 p
  | OnePoint.infty => finsuppDef_53 p 1
  | (_ : ZMod p) => finsuppDef_53 p 0
theorem eq_of_zmod_lem_291 (s : OnePoint (ZMod p)) : auxDef_13650 s (aux_decl_796 s) = 1 := by
  induction s using OnePoint.rec <;> simp [auxDef_13650, aux_decl_796]
theorem ne_zero_of_zmod_lem_4 (s : OnePoint (ZMod p)) : auxDef_13650 s (aux_decl_796 s) ≠ 0 := by
  simp [eq_of_zmod_lem_291]
theorem ne_zero_of_zmod_lem_15 (s : OnePoint (ZMod p)) : aux_decl_796 s ≠ 0 := fun h =>
  ne_zero_of_zmod_lem_4 s (by rw [h, map_zero])
theorem eq_zero_of_zmod_lem_12 (s : OnePoint (ZMod p)) : auxDef_13650 s (zmodDef_275 s) = 0 := iff_of_zmod_lem_13.2 rfl
theorem zmod_eq_lem_25 : zmodDef_275 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [zmodDef_275]
theorem eq_of_zmod_lem_77 (s : OnePoint (ZMod p)) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = zmodDef_275 s ∧ g.1 (e p 1) = aux_decl_796 s ∧
      aux_decl_593 g (finsuppDef_53 p 1) = auxDef_13650 s := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![zmodDef_275 s, aux_decl_796 s] ![zmodDef_59 s, auxDef_13650 s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, zmodDef_59, aux_lem_23404, of_zmod_lem_49])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, zmodDef_59, zmodDef_275, aux_decl_796, auxDef_13650])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def zmodDef_63 (s : OnePoint (ZMod p)) : AuxNs6406 p := (eq_of_zmod_lem_77 s).choose
theorem eq_of_zmod_lem_379 (s : OnePoint (ZMod p)) : (zmodDef_63 s).1 (e p 0) = zmodDef_275 s :=
  (eq_of_zmod_lem_77 s).choose_spec.1
theorem eq_of_zmod_lem_15 (s : OnePoint (ZMod p)) : (zmodDef_63 s).1 (e p 1) = aux_decl_796 s :=
  (eq_of_zmod_lem_77 s).choose_spec.2.1
theorem eq_of_zmod_lem_119 (s : OnePoint (ZMod p)) : aux_decl_593 (zmodDef_63 s) (finsuppDef_53 p 1) = auxDef_13650 s :=
  (eq_of_zmod_lem_77 s).choose_spec.2.2
theorem submodule_zmod_lem_6 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {zmodDef_275 s, aux_decl_796 s} := by
  induction s using OnePoint.rec with
  | infty => simp only [zmodDef_275, aux_decl_796]; rw [Set.pair_comm]
  | coe s =>
    simp only [zmodDef_275, aux_decl_796]
    apply le_antisymm <;>
      simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem lin_indep_zmod_lem_5 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg (finsuppDef_53 p 0) h, by simpa using congrArg (finsuppDef_53 p 1) h⟩

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
theorem aux_eq_lem_8122 (X : AuxNs112 a) (s : OnePoint (ZMod p)) : X.V = X.F (zmodDef_275 s) ⊞₂ X.F (aux_decl_796 s) :=
  X.eq_of_submodule_lin_indep_lem_7 lin_indep_zmod_lem_5 (submodule_zmod_lem_6 s)
theorem aux_eq_lem_12405 {X Y : AuxNs112 a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (aux_ne_zero_lem_5 1))
theorem eq_of_nnreal_lem_465 (t : ℝ≥0) (X : AuxNs112 a) : (t • X).V = t • X.V := (aux_sym_7451 t _ _).symm
theorem aux_eq_lem_10649 {X Y Z : AuxNs112 a} (h : AuxNs3724 X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : AuxNs112 a) (i : ℕ) : aux_sym_6440.aux_sym_9799 (U.f i) (U.h i) := U.aux_sym_1109 (aux_lem_23404 i) (by simp)
  have k {U W : AuxNs112 a} (hc : AuxNs415 U W) (i j : ℕ) : W.auxDef_9106 j (U.f i) :=
    hc.of_zmod_lem_89 (aux_lem_23404 j) (by simp) (aux_ne_zero_lem_5 i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (aux_ne_zero_lem_5 0), h.F (aux_ne_zero_lem_5 1),
    ← (o Y 1).aux_eq_lem_3409 ((o Y 1).aux_lem_29127 (k h.1 0 1) (k Y.aux_sym_9629 0 1)) (k h.1 1 1),
    (o X 1).aux_eq_lem_3409 (k X.aux_sym_9629 0 1) (k h.1.symm 0 1), aux_sym_7494 (Y.f 0) (X.f 1),
    ← (o Y 0).aux_eq_lem_3409 (k h.1 0 0) (k h.1 1 0),
    (o Y 1).aux_eq_lem_3409 ((o Y 1).aux_lem_29127 (k h.1 0 1) (k h.1 1 1)) (k Y.aux_sym_9629 0 1)]
theorem dist_le_lem_86 {X Y : AuxNs112 a} (h : AuxNs415 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_lem, dist_lem, X.aux_sym_2657 (aux_ne_zero_lem_5 1), Y.aux_sym_2657 (aux_ne_zero_lem_5 1), h.aux_eq_lem_7142 (aux_ne_zero_lem_5 1)]
  exact (dist_lem_19 _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem aux_eq_lem_3986 (X : AuxNs112 a) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (X.aux_sym_9018 s) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 / 2 := by
  rw [← aux_sym_2604, ← aux_sym_2604, X.aux_sym_9629.aux_eq_lem_5563 s s]; simp [aux_sym_1324]

end Frames

end aux_sym_4249.aux_sym_1256.AuxNs4995
