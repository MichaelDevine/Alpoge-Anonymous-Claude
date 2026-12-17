module

public import Proofs.Measure.MeasureLinearMapPrimeDefs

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
    σ.d.aux_sym_4638 (x ⊞₂ n) = σ.d.aux_sym_4638 x ⊞₂ σ.d.aux_sym_4638 n ∧ σ.d.aux_sym_4638 (x ⊞₂ n') = σ.d.aux_sym_4638 x ⊞₂ σ.d.aux_sym_4638 n' :=
  have h₁ := aux_eq_lem_854 σ.d (σ.aux_sym_2786 _ h) hx
  ⟨aux_eq_lem_12456 σ.d h₁.2.1.le, aux_eq_lem_12456 σ.d h₁.2.2.le⟩

theorem AuxNs343.aux_le_lem_3891 (σ : AuxNs343 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, aux_sym_6440.AuxNs5301 g.1 g.2 V) :
    ∃ τ : AuxNs343 𝒢, (∀ x y, aux_sym_6129 (σ.d.aux_sym_4638 x) (σ.d.aux_sym_4638 y) ≤ aux_sym_6129 (τ.d.aux_sym_4638 x) (τ.d.aux_sym_4638 y)) ∧
      (∀ z, aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 V) = aux_sym_6129 (σ.d.aux_sym_4638 z) (σ.d.aux_sym_4638 V)) ∧
      ∀ z x, aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 x ⊞₂ τ.d.aux_sym_4638 V) =
        aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 x) + aux_sym_6129 (τ.d.aux_sym_4638 z) (τ.d.aux_sym_4638 V) := by
  obtain ⟨N, c, V', hc⟩ := aux_sym_3844.aux_exists_lem_313 σ.N (σ.d.aux_sym_4638 V)
  have aux_sym_2786 : ∀ g ∈ 𝒢, aux_sym_6440.aux_sym_9799 ((auxDef_606 σ.d c).aux_sym_4638 g.1) ((auxDef_606 σ.d c).aux_sym_4638 g.2) := fun g hg => by
    rw [aux_eq_lem_15453, aux_eq_lem_15453]
    exact (aux_lem_29265 hc (σ.aux_sym_2786 g hg) (aux_eq_lem_854 σ.d (σ.aux_sym_2786 g hg) (hV g hg)).1).1
  refine ⟨⟨N, auxDef_606 σ.d c, aux_sym_2786⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [aux_eq_lem_15453]
  · exact aux_le_lem_5466 c _ _
  · exact hc.aux_sym_4277 _
  · exact aux_sym_5591.aux_lem_27896 hc.aux_sym_2786 ((hc.aux_sym_2786.aux_sym_6701 _).1 (hc.aux_sym_10934 (σ.d.aux_sym_4638 x)))
      ((hc.aux_sym_2786.aux_sym_6701 _).1 (hc.aux_sym_10934 (σ.d.aux_sym_4638 z)))

theorem aux_lem_29127 {L : Type*} [aux_sym_7861 L] {n n' x y : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 n n') (hx : aux_sym_6440.AuxNs5301 n n' x)
    (hy : aux_sym_6440.AuxNs5301 n n' y) : aux_sym_6440.AuxNs5301 n n' (x ⊞₂ y) :=
  (h.aux_sym_6701 _).2 (aux_sym_5591.box h ((h.aux_sym_6701 _).1 hx) ((h.aux_sym_6701 _).1 hy))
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
  rw [eq_of_zmod_lem_291]; exact one_ne_zero
theorem ne_zero_of_zmod_lem_15 (s : OnePoint (ZMod p)) : aux_decl_796 s ≠ 0 := fun h => ne_zero_of_zmod_lem_4 s (by rw [h, map_zero])
theorem eq_zero_of_zmod_lem_12 (s : OnePoint (ZMod p)) : auxDef_13650 s (zmodDef_275 s) = 0 := iff_of_zmod_lem_13.2 rfl
theorem zmod_eq_lem_25 : zmodDef_275 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [zmodDef_275]

theorem eq_of_zmod_lem_77 (s : OnePoint (ZMod p)) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = zmodDef_275 s ∧ g.1 (e p 1) = aux_decl_796 s ∧ aux_decl_593 g (finsuppDef_53 p 1) = auxDef_13650 s := by
  have hf : AuxNs5229 p (zmodDef_59 s) := by induction s using OnePoint.rec <;> exact aux_lem_23404 _
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![zmodDef_275 s, aux_decl_796 s] ![zmodDef_59 s, auxDef_13650 s]
    (fun i => by fin_cases i; exacts [hf, of_zmod_lem_49 s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [zmodDef_59, auxDef_13650, zmodDef_275, aux_decl_796])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def zmodDef_63 (s : OnePoint (ZMod p)) : AuxNs6406 p := (eq_of_zmod_lem_77 s).choose
theorem eq_of_zmod_lem_379 (s : OnePoint (ZMod p)) : (zmodDef_63 s).1 (e p 0) = zmodDef_275 s := (eq_of_zmod_lem_77 s).choose_spec.1
theorem eq_of_zmod_lem_15 (s : OnePoint (ZMod p)) : (zmodDef_63 s).1 (e p 1) = aux_decl_796 s := (eq_of_zmod_lem_77 s).choose_spec.2.1
theorem eq_of_zmod_lem_119 (s : OnePoint (ZMod p)) : aux_decl_593 (zmodDef_63 s) (finsuppDef_53 p 1) = auxDef_13650 s :=
  (eq_of_zmod_lem_77 s).choose_spec.2.2

theorem submodule_zmod_lem_6 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {zmodDef_275 s, aux_decl_796 s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem lin_indep_zmod_lem_5 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (finsuppDef_53 p 0) h, by simpa using congrArg (finsuppDef_53 p 1) h⟩

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
theorem aux_eq_lem_8122 (X : AuxNs112 a) (s : OnePoint (ZMod p)) : X.V = X.F (zmodDef_275 s) ⊞₂ X.F (aux_decl_796 s) :=
  X.eq_of_submodule_lin_indep_lem_7 lin_indep_zmod_lem_5 (submodule_zmod_lem_6 s)
theorem aux_eq_lem_12405 {X Y : AuxNs112 a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (aux_ne_zero_lem_5 0), h.F (aux_ne_zero_lem_5 1)]
theorem eq_of_nnreal_lem_465 (t : ℝ≥0) (X : AuxNs112 a) : (t • X).V = t • X.V := (aux_sym_7451 t _ _).symm
theorem aux_eq_lem_10649 {X Y Z : AuxNs112 a} (h : AuxNs3724 X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have aux_sym_2786 : ∀ i, aux_sym_6440.aux_sym_9799 (Y.f i) (Y.h i) := fun i => Y.aux_sym_1109 (aux_lem_23404 i) (by simp)
  have par : ∀ {W : AuxNs112 a}, AuxNs415 W Y → ∀ i j, aux_sym_5591 (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((aux_sym_2786 i).aux_sym_6701 _).1 (hW.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have h_step_5023 : ∀ i, aux_sym_5591 (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => aux_sym_5591.box (aux_sym_2786 i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (aux_ne_zero_lem_5 0), h.F (aux_ne_zero_lem_5 1),
    ← aux_sym_5591.aux_lem_58 (aux_sym_2786 1) (aux_sym_5591.box (aux_sym_2786 1) (par h.1 1 0) (par Y.aux_sym_9629 1 0)) (par h.1 1 1),
    ← aux_sym_5591.aux_lem_58 (aux_sym_2786 1) (h_step_5023 1) (par Y.aux_sym_9629 1 0), aux_sym_7494 (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← aux_sym_5591.aux_lem_58 (aux_sym_2786 0) (par h.1 0 1) (par h.1 0 0), aux_sym_7494 (X.f 1)]
theorem dist_le_lem_86 {X Y : AuxNs112 a} (h : AuxNs415 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, X.aux_sym_2657 (aux_ne_zero_lem_5 1), Y.aux_sym_2657 (aux_ne_zero_lem_5 1),
      h.aux_eq_lem_7142 (aux_ne_zero_lem_5 1)]
  rw [V, V]
  linarith [dist_lem_19 (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem aux_eq_lem_3986 (X : AuxNs112 a) (s : OnePoint (ZMod p)) : aux_sym_2804 (X.aux_sym_9018 s) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 / 2 := by
  rw [← aux_sym_2604, X.aux_sym_9629.aux_eq_lem_5563, ite_eq_left rfl, aux_sym_1324, aux_sym_2604]
end Frames

end aux_sym_4249.aux_sym_1256.AuxNs4995
