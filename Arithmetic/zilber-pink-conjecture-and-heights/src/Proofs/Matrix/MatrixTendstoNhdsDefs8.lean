module
public import Proofs.Matrix.MatrixIdealPrimeExists
public import Proofs.Matrix.MatrixTendstoNhdsEq8

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure AuxNs5163 (T : aux_sym_223) (ω : Module.Basis D ℤ O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : aux_sym_223
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  fld_1459 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ auxDef_13445 T ω S
  ennreal_nnreal_fld : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  fld_102 : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  aux_sym_10279 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.aux_sym_9569 (-φ) (u κ))) atTop (𝓝 0)
  aux_sym_8449 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.aux_sym_9569 r S) = T.aux_sym_9569 r (J κ S)
  aux_sym_6333 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = matrixDef_296 T ω (toAuxStruct4 t) (J κ S)
  matrix_fld_25 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.aux_sym_254 t) = matrixDef_54 T ω (toAuxStruct4 t) (J κ' S)

namespace AuxNs5163
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ}
  (aux_sym_10803 : AuxNs5163 T ω u f)

open Classical in
def aux_decl_130 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : aux_sym_10803.T'.Sub κ :=
  if h : ∃ A, aux_sym_10803.J κ A = S then h.choose else ⊥

theorem aux_lem_155 {κ : Type} [Fintype κ] {S : T.Sub (κ × D)} (h : ∃ A, aux_sym_10803.J κ A = S) : aux_sym_10803.J κ (aux_sym_10803.aux_decl_130 S) = S := by
  simp only [aux_decl_130, h, ↓reduceDIte]
  exact h.choose_spec

theorem aux_lem_19302 {κ : Type} [Fintype κ] [DecidableEq κ] (A : aux_sym_10803.T'.Sub κ) : auxDef_13445 T ω (aux_sym_10803.J κ A) :=
  (aux_sym_10803.fld_1459 _).1 ⟨A, rfl⟩

theorem aux_lem_14624 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : auxDef_13445 T ω S)
    (h' : auxDef_13445 T ω S') : auxDef_13445 T ω (S ⊔ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [matrixDef_268, matrixDef_296] at h1 h2 ⊢
  rw [AuxStruct26.Sub.of_matrix_lem_4]
  exact sup_le_sup h1 h2

theorem aux_lem_29446 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : auxDef_13445 T ω S)
    (h' : auxDef_13445 T ω S') : auxDef_13445 T ω (S ⊓ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [matrixDef_268, matrixDef_296] at h1 h2 ⊢
  exact le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans h1) ((AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans h2)

theorem aux_eq_lem_515 {κ : Type} [Fintype κ] (A B : aux_sym_10803.T'.Sub κ) : aux_sym_10803.J κ (A ⊔ B) = aux_sym_10803.J κ A ⊔ aux_sym_10803.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (aux_sym_10803.fld_1459 (aux_sym_10803.J κ A ⊔ aux_sym_10803.J κ B)).2 (aux_lem_14624 (aux_sym_10803.aux_lem_19302 A) (aux_sym_10803.aux_lem_19302 B))
  have hA : A ≤ W := (aux_sym_10803.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_left)
  have hB : B ≤ W := (aux_sym_10803.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_right)
  refine le_antisymm ?_ (sup_le ((aux_sym_10803.J κ).monotone le_sup_left) ((aux_sym_10803.J κ).monotone le_sup_right))
  rw [← hW]
  exact (aux_sym_10803.J κ).monotone (sup_le hA hB)

theorem aux_eq_lem_11115 {κ : Type} [Fintype κ] (A B : aux_sym_10803.T'.Sub κ) : aux_sym_10803.J κ (A ⊓ B) = aux_sym_10803.J κ A ⊓ aux_sym_10803.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (aux_sym_10803.fld_1459 (aux_sym_10803.J κ A ⊓ aux_sym_10803.J κ B)).2 (aux_lem_29446 (aux_sym_10803.aux_lem_19302 A) (aux_sym_10803.aux_lem_19302 B))
  have hA : W ≤ A := (aux_sym_10803.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_left)
  have hB : W ≤ B := (aux_sym_10803.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_right)
  refine le_antisymm (le_inf ((aux_sym_10803.J κ).monotone inf_le_left) ((aux_sym_10803.J κ).monotone inf_le_right)) ?_
  rw [← hW]
  exact (aux_sym_10803.J κ).monotone (le_inf hA hB)

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

theorem aux_eq_lem_7833 (hT : T.AuxNs4 P) (hε : idealDef_36 P ε) (hu : auxDef_8472 T ω ε u) (a : T.AuxStruct247 Γ) (g : Γ)
    {κ : Type} [Fintype κ] {S : aux_sym_10803.T'.Sub κ} (hS : S ∈ aux_sym_10803.T'.C κ) :
    aux_sym_10803.J κ (aux_sym_10803.aux_decl_130 (a.app g (aux_sym_10803.J κ S))) = a.app g (aux_sym_10803.J κ S) ∧ aux_sym_10803.aux_decl_130 (a.app g (aux_sym_10803.J κ S)) ∈ aux_sym_10803.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := (aux_sym_10803.aux_sym_10279 S).1 hS
  have hst : auxDef_13445 T ω (a.app g (aux_sym_10803.J κ S)) := fun c => by
    have h1 := aux_sym_10803.aux_lem_19302 S c
    simp only [matrixDef_268, matrixDef_296] at h1 ⊢
    have hm : (aux_sym_10803.J κ S).map (aux_decl_305 ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.matrix_fld_28 _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.aux_sym_85 g hm hC).2 h1
  have aux_sym_5952 : aux_sym_10803.J κ (aux_sym_10803.aux_decl_130 (a.app g (aux_sym_10803.J κ S))) = a.app g (aux_sym_10803.J κ S) := aux_sym_10803.aux_lem_155 ((aux_sym_10803.fld_1459 _).2 hst)
  refine ⟨aux_sym_5952, (aux_sym_10803.aux_sym_10279 _).2 ⟨?_, ?_⟩⟩
  · rw [aux_sym_5952]
    exact a.mem g _ hC
  · rw [aux_sym_5952]
    have h_step_28086 : u κ ∈ T.C (κ × D) := (hu κ).1
    have h_step_55675 : (fun φ : ℝ => T.rel (a.app g (aux_sym_10803.J κ S)) (T.aux_sym_9569 (-φ) (u κ))) =
        fun φ : ℝ => T.rel (aux_sym_10803.J κ S) (T.aux_sym_9569 (-φ) (u κ)) := by
      funext φ
      have h1 : a.app g (T.aux_sym_9569 (-φ) (u κ)) = T.aux_sym_9569 (-φ) (u κ) := by
        rw [a.aux_sym_9569 g (-φ) _ h_step_28086, aux_eq_lem_6164 T ω hT hε hu a g]
      calc T.rel (a.app g (aux_sym_10803.J κ S)) (T.aux_sym_9569 (-φ) (u κ))
          = T.rel (a.app g (aux_sym_10803.J κ S)) (a.app g (T.aux_sym_9569 (-φ) (u κ))) := by rw [h1]
        _ = T.rel (aux_sym_10803.J κ S) (T.aux_sym_9569 (-φ) (u κ)) := a.rel g _ hC _ (T.aux_sym_7336 (-φ) _ h_step_28086)
    rw [h_step_55675]
    exact hlim

open Classical in
def auxDef_1096 (a : T.AuxStruct247 Γ) (g : Γ) {κ : Type} [Fintype κ] (S : aux_sym_10803.T'.Sub κ) : aux_sym_10803.T'.Sub κ :=
  if S ∈ aux_sym_10803.T'.C κ then aux_sym_10803.aux_decl_130 (a.app g (aux_sym_10803.J κ S)) else S

theorem aux_eq_lem_9716 (a : T.AuxStruct247 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : aux_sym_10803.T'.Sub κ} (hS : S ∈ aux_sym_10803.T'.C κ) :
    aux_sym_10803.auxDef_1096 a g S = aux_sym_10803.aux_decl_130 (a.app g (aux_sym_10803.J κ S)) := by
  unfold auxDef_1096
  split_ifs
  rfl

theorem aux_eq_lem_6687 (a : T.AuxStruct247 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : aux_sym_10803.T'.Sub κ}
    (hS : S ∉ aux_sym_10803.T'.C κ) : aux_sym_10803.auxDef_1096 a g S = S := by
  unfold auxDef_1096
  split_ifs
  rfl

variable (hT : T.AuxNs4 P) (hε : idealDef_36 P ε) (hu : auxDef_8472 T ω ε u) (a : T.AuxStruct247 Γ)
include hT hε hu

theorem aux_eq_lem_1520 (g : Γ) {κ : Type} [Fintype κ] {S : aux_sym_10803.T'.Sub κ} (hS : S ∈ aux_sym_10803.T'.C κ) :
    aux_sym_10803.J κ (aux_sym_10803.auxDef_1096 a g S) = a.app g (aux_sym_10803.J κ S) := by
  rw [aux_sym_10803.aux_eq_lem_9716 a g hS]
  exact (aux_sym_10803.aux_eq_lem_7833 hT hε hu a g hS).1

theorem aux_mem_lem_2062 (g : Γ) {κ : Type} [Fintype κ] {S : aux_sym_10803.T'.Sub κ} (hS : S ∈ aux_sym_10803.T'.C κ) :
    aux_sym_10803.auxDef_1096 a g S ∈ aux_sym_10803.T'.C κ := by
  rw [aux_sym_10803.aux_eq_lem_9716 a g hS]
  exact (aux_sym_10803.aux_eq_lem_7833 hT hε hu a g hS).2

theorem aux_eq_lem_8779 (g : Γ) {κ : Type} [Fintype κ] {S S' : aux_sym_10803.T'.Sub κ} (hS : S ∈ aux_sym_10803.T'.C κ)
    (hS' : S' ∈ aux_sym_10803.T'.C κ) : aux_sym_10803.auxDef_1096 a g (S ⊔ S') = aux_sym_10803.auxDef_1096 a g S ⊔ aux_sym_10803.auxDef_1096 a g S' := by
  apply (aux_sym_10803.J κ).injective
  rw [aux_sym_10803.aux_eq_lem_1520 hT hε hu a g (Sublattice.sup_mem hS hS'), aux_sym_10803.aux_eq_lem_515, aux_sym_10803.aux_eq_lem_515,
    aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS, aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS']
  exact a.sup g _ ((aux_sym_10803.aux_sym_10279 S).1 hS).1 _ ((aux_sym_10803.aux_sym_10279 S').1 hS').1

theorem eq_of_matrix_lem_732 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : aux_sym_10803.T'.Sub ι}
    (hS : S ∈ aux_sym_10803.T'.C ι) : aux_sym_10803.auxDef_1096 a g (S.map t) = (aux_sym_10803.auxDef_1096 a g S).map t := by
  apply (aux_sym_10803.J κ).injective
  rw [aux_sym_10803.aux_eq_lem_1520 hT hε hu a g (aux_sym_10803.T'.matrix_fld_28 t S hS), aux_sym_10803.aux_sym_6333, aux_sym_10803.aux_sym_6333, aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS]
  simp only [matrixDef_296]
  exact a.map g _ _ ((aux_sym_10803.aux_sym_10279 S).1 hS).1

theorem eq_of_matrix_lem_41 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : aux_sym_10803.T'.Sub ι}
    (hS : S ∈ aux_sym_10803.T'.C ι) {B : aux_sym_10803.T'.Sub κ} (hB : B ∈ aux_sym_10803.T'.C κ) :
    aux_sym_10803.auxDef_1096 a g (S ⊓ B.aux_sym_254 t) = aux_sym_10803.auxDef_1096 a g S ⊓ (aux_sym_10803.auxDef_1096 a g B).aux_sym_254 t := by
  apply (aux_sym_10803.J ι).injective
  rw [aux_sym_10803.aux_eq_lem_1520 hT hε hu a g (aux_sym_10803.T'.aux_sym_1331 t S hS B hB), aux_sym_10803.aux_eq_lem_11115, aux_sym_10803.aux_eq_lem_11115, aux_sym_10803.matrix_fld_25, aux_sym_10803.matrix_fld_25,
    aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS, aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hB]
  simp only [matrixDef_54]
  exact a.aux_sym_1331 g _ _ ((aux_sym_10803.aux_sym_10279 S).1 hS).1 _ ((aux_sym_10803.aux_sym_10279 B).1 hB).1

theorem aux_eq_lem_15739 (g : Γ) (r : ℝ) {κ : Type} [Fintype κ] {S : aux_sym_10803.T'.Sub κ} (hS : S ∈ aux_sym_10803.T'.C κ) :
    aux_sym_10803.auxDef_1096 a g (aux_sym_10803.T'.aux_sym_9569 r S) = aux_sym_10803.T'.aux_sym_9569 r (aux_sym_10803.auxDef_1096 a g S) := by
  apply (aux_sym_10803.J κ).injective
  rw [aux_sym_10803.aux_eq_lem_1520 hT hε hu a g (aux_sym_10803.T'.aux_sym_7336 r S hS), aux_sym_10803.aux_sym_8449 r S hS,
    aux_sym_10803.aux_sym_8449 r _ (aux_sym_10803.aux_mem_lem_2062 hT hε hu a g hS), aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS]
  exact a.aux_sym_9569 g r _ ((aux_sym_10803.aux_sym_10279 S).1 hS).1

theorem aux_eq_lem_9707 (g : Γ) {κ : Type} [Fintype κ] {S S' : aux_sym_10803.T'.Sub κ} (hS : S ∈ aux_sym_10803.T'.C κ)
    (hS' : S' ∈ aux_sym_10803.T'.C κ) : aux_sym_10803.T'.rel (aux_sym_10803.auxDef_1096 a g S) (aux_sym_10803.auxDef_1096 a g S') = aux_sym_10803.T'.rel S S' := by
  have key : (f : ℝ≥0∞) * aux_sym_10803.T'.rel (aux_sym_10803.auxDef_1096 a g S) (aux_sym_10803.auxDef_1096 a g S') = (f : ℝ≥0∞) * aux_sym_10803.T'.rel S S' := by
    rw [← aux_sym_10803.ennreal_nnreal_fld, ← aux_sym_10803.ennreal_nnreal_fld, aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS, aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS']
    exact a.rel g _ ((aux_sym_10803.aux_sym_10279 S).1 hS).1 _ ((aux_sym_10803.aux_sym_10279 S').1 hS').1
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hsub : ∀ A B : aux_sym_10803.T'.Sub κ, A = B := fun A B => by
      apply (aux_sym_10803.J κ).injective
      apply le_antisymm
      · exact T.strict (by rw [aux_sym_10803.ennreal_nnreal_fld]; simp)
      · exact T.strict (by rw [aux_sym_10803.ennreal_nnreal_fld]; simp)
    rw [hsub (aux_sym_10803.auxDef_1096 a g S) S, hsub (aux_sym_10803.auxDef_1096 a g S') S']
  · have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    have htop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
    have := congrArg (fun z => (f : ℝ≥0∞)⁻¹ * z) key
    simpa [← mul_assoc, ENNReal.inv_mul_cancel h0 htop] using this

def aux_sym_47 : aux_sym_10803.T'.AuxStruct247 Γ where
  app g := aux_sym_10803.auxDef_1096 a g
  mem := by
    intro g ι _ S hS
    exact aux_sym_10803.aux_mem_lem_2062 hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (aux_sym_10803.J ι).injective
    rw [aux_sym_10803.aux_eq_lem_1520 hT hε hu a 1 hS]
    exact a.one _ ((aux_sym_10803.aux_sym_10279 S).1 hS).1
  mul := by
    intro g h ι _ S hS
    apply (aux_sym_10803.J ι).injective
    rw [aux_sym_10803.aux_eq_lem_1520 hT hε hu a (g * h) hS, aux_sym_10803.aux_eq_lem_1520 hT hε hu a g (aux_sym_10803.aux_mem_lem_2062 hT hε hu a h hS),
      aux_sym_10803.aux_eq_lem_1520 hT hε hu a h hS]
    exact a.mul g h _ ((aux_sym_10803.aux_sym_10279 S).1 hS).1
  rel := by
    intro g ι _ S hS S' hS'
    exact aux_sym_10803.aux_eq_lem_9707 hT hε hu a g hS hS'
  o := by
    intro g ι _
    by_cases h : aux_sym_10803.T'.o.pow ι ∈ aux_sym_10803.T'.C ι
    · apply (aux_sym_10803.J ι).injective
      rw [aux_sym_10803.aux_eq_lem_1520 hT hε hu a g h, aux_sym_10803.fld_102]
      classical
      exact aux_eq_lem_6164 T ω hT hε hu a g
    · exact aux_sym_10803.aux_eq_lem_6687 a g h
  sup := by
    intro g ι _ S hS S' hS'
    exact aux_sym_10803.aux_eq_lem_8779 hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact aux_sym_10803.eq_of_matrix_lem_732 hT hε hu a g t hS
  aux_sym_1331 := by
    intro g ι κ _ _ t S hS B hB
    exact aux_sym_10803.eq_of_matrix_lem_41 hT hε hu a g t hS hB
  aux_sym_6126 := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ aux_sym_10803.T'.C (ι ⊕ κ) :=
      aux_sym_10803.T'.matrix_fld_28 _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ aux_sym_10803.T'.C (ι ⊕ κ) :=
      aux_sym_10803.T'.matrix_fld_28 _ B hB
    rw [AuxNs1472.matrix_eq_lem_157, AuxNs1472.matrix_eq_lem_157, aux_sym_10803.aux_eq_lem_8779 hT hε hu a g h1 h2, aux_sym_10803.eq_of_matrix_lem_732 hT hε hu a g _ hS,
      aux_sym_10803.eq_of_matrix_lem_732 hT hε hu a g _ hB]
  aux_sym_9569 := by
    intro g r ι _ S hS
    exact aux_sym_10803.aux_eq_lem_15739 hT hε hu a g r hS

end AuxNs5163

theorem aux_eq_lem_6790 {T : aux_sym_223} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.AuxNs4 P)
    {ε : ℕ → O} (hε : idealDef_36 P ε) {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : auxDef_8472 T ω ε u) {f : ℕ} (aux_sym_10803 : AuxNs5163 T ω u f) {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) :
    ∃ a' : aux_sym_10803.T'.AuxStruct247 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ aux_sym_10803.T'.C κ, aux_sym_10803.J κ (a'.app g S) = a.app g (aux_sym_10803.J κ S) :=
  ⟨aux_sym_10803.aux_sym_47 hT hε hu a, fun g _ _ _ hS => aux_sym_10803.aux_eq_lem_1520 hT hε hu a g hS⟩

end aux_sym_9833.Field
