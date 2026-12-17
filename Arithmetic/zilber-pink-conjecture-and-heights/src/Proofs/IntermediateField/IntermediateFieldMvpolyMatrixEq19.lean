import Mathlib
import Proofs.IntermediateField.IntermediateFieldMatrixComplex

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U.AuxStruct4
open aux_sym_6671 Matrix

section
variable {n : ℕ}

theorem trace_eq_of_matrix_lem_7 (A : Matrix (Fin n) (Fin n) ℝ) (h : A ^ 3 = -A) : (A.rank : ℝ) = -(A ^ 2).trace := by
  set E : Matrix (Fin n) (Fin n) ℝ := -(A ^ 2) with hE
  have h_step_7257 : E * A = A := by
    rw [hE, neg_mul, ← pow_succ, h, neg_neg]
  have h_step_41257 : A * -A = E := by rw [hE, mul_neg, ← sq]
  have aux_sym_8526 : E * E = E := by
    calc E * E = -(A ^ 2) * E := rfl
      _ = -(A * (A * E)) := by rw [sq, neg_mul, mul_assoc]
      _ = -(A * A) := by
        rw [show A * E = -(A ^ 3) by rw [hE, mul_neg, ← pow_succ']]
        rw [h, neg_neg]
      _ = E := by rw [hE, sq]
  have hr : A.rank = E.rank := by
    apply le_antisymm
    · calc A.rank = (E * A).rank := by rw [h_step_7257]
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
    · calc E.rank = (A * -A).rank := by rw [h_step_41257]
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
  have hi : IsIdempotentElem E.mulVecLin := by
    show E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, aux_sym_8526]
  have ht : LinearMap.trace ℝ _ E.mulVecLin = (E.rank : ℝ) := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have aux_sym_4050 : LinearMap.trace ℝ _ E.mulVecLin = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [hr, ← ht, aux_sym_4050, hE, Matrix.trace_neg]

variable (L : MatrixSumStruct n)

theorem trace_continuous_lem : Continuous fun J : Fin n → ℝ => -((ad L ℝ J) ^ 2).trace := by
  unfold ad
  fun_prop

theorem aux_eq_lem_2490 {J J' : Fin n → ℝ} (h : J' ∈ aux_sym_94 L J) : aux_sym_94 L J' = aux_sym_94 L J :=
  (connectedComponentIn_eq h).symm

theorem aux_eq_lem_1704 {J J' : Fin n → ℝ} (h : J' ∈ aux_sym_94 L J) : aux_sym_3558 L J' = aux_sym_3558 L J := by
  have hs : IsPreconnected (aux_sym_94 L J) := isPreconnected_connectedComponentIn
  have aux_sym_5952 : J ∈ aux_sym_94 L J := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨J', h⟩)
  have key : ∀ a ∈ aux_sym_94 L J, ∀ b ∈ aux_sym_94 L J, (ad L ℝ a).rank ≤ (ad L ℝ b).rank := by
    intro a ha b hb
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hf := (trace_continuous_lem L).continuousOn (s := aux_sym_94 L J)
    have aux_sym_6589 : ∀ p ∈ aux_sym_94 L J, -((ad L ℝ p) ^ 2).trace = ((ad L ℝ p).rank : ℝ) := fun p hp =>
      (trace_eq_of_matrix_lem_7 _ (connectedComponentIn_subset _ _ hp).1).symm
    have hmem : ((ad L ℝ b).rank : ℝ) + 1 / 2 ∈ Set.Icc (-((ad L ℝ b) ^ 2).trace) (-((ad L ℝ a) ^ 2).trace) := by
      rw [aux_sym_6589 b hb, aux_sym_6589 a ha]
      constructor
      · linarith
      · have : ((ad L ℝ b).rank : ℝ) + 1 ≤ (ad L ℝ a).rank := by exact_mod_cast hlt
        linarith
    obtain ⟨p, hp, h_step_40064⟩ := hs.intermediate_value hb ha hf hmem
    dsimp only at h_step_40064
    rw [aux_sym_6589 p hp] at h_step_40064
    have h2 : ((2 * (ad L ℝ p).rank : ℕ) : ℝ) = ((2 * (ad L ℝ b).rank + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := Nat.cast_injective h2
    omega
  unfold aux_sym_3558
  rw [le_antisymm (key J' h J aux_sym_5952) (key J aux_sym_5952 J' h)]

end

section
variable {n : ℕ} (L : MatrixSumStruct n)

def matrixComplexDef_205 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ aux_sym_9049 ∧ (ad L ℝ J).map Complex.ofReal * Matrix.of B = Complex.I • Matrix.of B ∧ (Matrix.of B).rank = d

def matrixDetSubgroupDef_2 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOn ℂ f {B | ∃ J, matrixComplexDef_205 L aux_sym_9049 d J B} ∧
  (∀ J B, matrixComplexDef_205 L aux_sym_9049 d J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B) ∧
  (∀ γ ∈ Γ, ∀ J B, matrixComplexDef_205 L aux_sym_9049 d J B → f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B) ∧
  ∃ C : ℝ, ∀ J B, matrixComplexDef_205 L aux_sym_9049 d J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * aux_sym_9261 L ℂ * Matrix.of B).det‖ ^ k ≤ C

theorem iff_of_subgroup_complex_lem_3 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : aux_sym_2504 L J₀ → ℂ} :
    AuxNs2025 L J₀ Γ k f ↔ matrixDetSubgroupDef_2 L (aux_sym_94 L J₀) (aux_sym_3558 L J₀) Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

def subgroupComplexDef_10 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k, matrixDetSubgroupDef_2 L aux_sym_9049 d Γ k f) ∧
    W = {J ∈ aux_sym_9049 | ∀ f ∈ T, ∀ B, matrixComplexDef_205 L aux_sym_9049 d J B → f B = 0}

theorem iff_of_subgroup_lem_10 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} :
    aux_sym_223 L J₀ Γ W ↔ subgroupComplexDef_10 L (aux_sym_94 L J₀) (aux_sym_3558 L J₀) Γ W :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (iff_of_subgroup_complex_lem_3 L).1 hk⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (iff_of_subgroup_complex_lem_3 L).2 hk⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : aux_sym_94 L J' = aux_sym_94 L J) (h2 : aux_sym_3558 L J' = aux_sym_3558 L J)
include h1 h2

theorem aux_eq_lem_12987 : aux_sym_223 L J' = aux_sym_223 L J := by
  funext Γ W
  apply propext
  rw [iff_of_subgroup_lem_10, iff_of_subgroup_lem_10, h1, h2]

theorem aux_eq_lem_11683 : auxDef_14139 L J' = auxDef_14139 L J := by
  funext Γ W
  unfold auxDef_14139
  rw [aux_eq_lem_12987 h1 h2]

theorem aux_eq_lem_5038 : aux_decl_20 L J' = aux_decl_20 L J := by
  funext Γ W
  unfold aux_decl_20
  rw [aux_eq_lem_11683 h1 h2]

theorem aux_eq_lem_5609 : aux_sym_6671.dim L J' = aux_sym_6671.dim L J := by
  funext Γ W
  unfold aux_sym_6671.dim
  rw [aux_eq_lem_5038 h1 h2]

omit h2 in
theorem aux_eq_lem_14143 : aux_sym_108 L J' = aux_sym_108 L J := by
  funext U
  unfold aux_sym_108
  rw [h1]

omit h2 in
theorem aux_eq_lem_11447 : AuxNs5216 L J' = AuxNs5216 L J := by
  funext Γ S
  unfold AuxNs5216
  rw [aux_eq_lem_14143 h1]

theorem aux_eq_lem_15040 : aux_sym_3781 L J' = aux_sym_3781 L J := by
  funext Γ W
  unfold aux_sym_3781
  rw [aux_eq_lem_11447 h1, aux_eq_lem_5609 h1 h2]

theorem aux_eq_lem_7677 : auxDef_1201 L J' = auxDef_1201 L J := by
  funext Γ V W
  unfold auxDef_1201
  rw [aux_eq_lem_11683 h1 h2, aux_eq_lem_15040 h1 h2]

omit h2 in
theorem aux_eq_lem_16285 : auxDef_4889 L J' = auxDef_4889 L J := by
  funext γ
  unfold auxDef_4889
  rw [h1]

end

section
variable {n : ℕ} (L : MatrixSumStruct n)
open MvPolynomial

def complexDef_326 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (W : Set (Fin n → ℝ)) :
    Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, matrixComplexDef_205 L aux_sym_9049 d J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def mvpolySubgroupComplexDef_9 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ)) {r : ℕ}
    (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M R : ℕ) (ζ : ℂ) : Prop :=
  r ≤ R ∧
  (∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, matrixDetSubgroupDef_2 L aux_sym_9049 d (lv M) k (θ i)) ∧
    ∀ j f, matrixDetSubgroupDef_2 L aux_sym_9049 d (lv M) (k * j) f → ∀ x ∈ complexDef_326 L aux_sym_9049 d θ aux_sym_9049, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, matrixComplexDef_205 L aux_sym_9049 d J B → f B * eval (θ · B) Q = eval (θ · B) P) ∧
  0 ∉ complexDef_326 L aux_sym_9049 d θ aux_sym_9049 ∧
  (∀ J ∈ aux_sym_9049, ∀ J' ∈ aux_sym_9049, complexDef_326 L aux_sym_9049 d θ {J} = complexDef_326 L aux_sym_9049 d θ {J'} → ∃ γ ∈ lv M, J' = aux_sym_47 γ J) ∧
  (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aux_sym_4729.aux_sym_1601 R P ∧ aeval (fun _ => ζ) P = 0) ∧
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, aux_sym_4729.aux_sym_1601 R P) ∧ complexDef_326 L aux_sym_9049 d θ aux_sym_9049 =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

theorem iff_of_complex_lem_59 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → aux_sym_2504 L J₀ → ℂ} {M R : ℕ} {ζ : ℂ} :
    aux_sym_4729.AuxNs400 L J₀ θ M R ζ ↔ mvpolySubgroupComplexDef_9 L (aux_sym_94 L J₀) (aux_sym_3558 L J₀) (aux_sym_4729.aux_sym_5807 L J₀) θ M R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (iff_of_subgroup_complex_lem_3 L).1 (c i), fun j f hf => e j f ((iff_of_subgroup_complex_lem_3 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
     ⟨a, ⟨k, b, c, fun i => (iff_of_subgroup_complex_lem_3 L).2 (e i), fun j f hf => g j f ((iff_of_subgroup_complex_lem_3 L).1 hf)⟩, p, q, s, t⟩⟩

def mvpolyComplexCoeffDef_3 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ aux_sym_9049 | ∀ P ∈ 𝒢, ∀ x ∈ complexDef_326 L aux_sym_9049 d θ {J}, eval x P = 0}

def complexDef_153 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) (aux_sym_4123 aux_sym_5586 : Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (aux_sym_1043 : Set (Fin n → ℝ) → Prop) (aux_sym_4776 : ℝ → Set (Fin n → ℝ) → Prop) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ)
    (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | aux_sym_4123 V W}.Finite ∧ ({W | aux_sym_4123 V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, aux_sym_4123 V W → (∃ Z, mvpolyComplexCoeffDef_3 L aux_sym_9049 d θ K ω Z ∧ aux_sym_5586 W Z) ∧
      ∃ S, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S ∧ aux_sym_4776 ω' S

def intermediateFieldSubgroupComplexDef (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ))
    (aux_sym_995 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop)
    (aux_sym_4123 aux_sym_5586 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (aux_sym_1043 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop) (aux_sym_4776 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop)
    {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lv M ≤ Γ → Γ ≤ lv 1 → ∀ V, aux_sym_995 Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), aux_sym_4729.AuxNs317 D K ∧ ζ ∈ K ∧ mvpolyComplexCoeffDef_3 L aux_sym_9049 d θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → aux_sym_4729.AuxNs317 D K → ζ ∈ K → mvpolyComplexCoeffDef_3 L aux_sym_9049 d θ K δ V →
      complexDef_153 L aux_sym_9049 d (aux_sym_4123 Γ) (aux_sym_5586 Γ) (aux_sym_1043 Γ) (aux_sym_4776 Γ) θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

theorem iff_of_complex_lem_67 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → aux_sym_2504 L J₀ → ℂ} {M : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ} :
    aux_sym_4729.AuxNs203 L J₀ θ M ζ C κ ↔ intermediateFieldSubgroupComplexDef L (aux_sym_94 L J₀) (aux_sym_3558 L J₀) (aux_sym_4729.aux_sym_5807 L J₀) (aux_sym_223 L J₀) (auxDef_1201 L J₀)
      (aux_sym_4729.AuxNs5 L J₀) (AuxNs5216 L J₀) (aux_sym_4729.submoduleDef_86 L J₀) θ M ζ C κ := Iff.rfl

theorem complex_exists_of_subgroup_lem {aux_sym_9049 h_step_274 : Set (Fin n → ℝ)} {d d' : ℕ} {lv aux_sym_5988 : ℕ → Subgroup (GL (Fin n) ℤ)}
    {aux_sym_995 h_step_21961 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {aux_sym_4123 h_step_1654 aux_sym_5586 h_step_2405 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop}
    {aux_sym_1043 h_step_11405 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {aux_sym_4776 h_step_39987 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop}
    (e1 : h_step_274 = aux_sym_9049) (e2 : d' = d) (aux_sym_7858 : aux_sym_5988 = lv) (aux_sym_755 : h_step_21961 = aux_sym_995) (aux_sym_6595 : h_step_1654 = aux_sym_4123) (aux_sym_8197 : h_step_2405 = aux_sym_5586)
    (h_step_33036 : h_step_11405 = aux_sym_1043) (aux_sym_8291 : h_step_39987 = aux_sym_4776) {r M R : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (θ' : Fin r → (Fin n → Fin d' → ℂ) → ℂ) (hm : mvpolySubgroupComplexDef_9 L h_step_274 d' aux_sym_5988 θ' M R ζ)
    (hb : intermediateFieldSubgroupComplexDef L h_step_274 d' aux_sym_5988 h_step_21961 h_step_1654 h_step_2405 h_step_11405 h_step_39987 θ' M ζ C κ) :
    ∃ θ : Fin r → (Fin n → Fin d → ℂ) → ℂ, mvpolySubgroupComplexDef_9 L aux_sym_9049 d lv θ M R ζ ∧ intermediateFieldSubgroupComplexDef L aux_sym_9049 d lv aux_sym_995 aux_sym_4123 aux_sym_5586 aux_sym_1043 aux_sym_4776 θ M ζ C κ := by
  subst e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 h_step_33036 aux_sym_8291
  exact ⟨θ', hm, hb⟩

def subgroupComplexDef_2 (aux_sym_9049 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k ≤ δ, matrixDetSubgroupDef_2 L aux_sym_9049 d Γ k f) ∧
    V = {J ∈ aux_sym_9049 | ∀ f ∈ T, ∀ B, matrixComplexDef_205 L aux_sym_9049 d J B → f B = 0}

theorem iff_of_subgroup_lem_6 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {δ : ℕ} {V : Set (Fin n → ℝ)} :
    aux_sym_4729.AuxNs200 L J₀ Γ δ V ↔ subgroupComplexDef_2 L (aux_sym_94 L J₀) (aux_sym_3558 L J₀) Γ δ V :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (iff_of_subgroup_complex_lem_3 L).1 hk'⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (iff_of_subgroup_complex_lem_3 L).2 hk'⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : aux_sym_94 L J' = aux_sym_94 L J) (h2 : aux_sym_3558 L J' = aux_sym_3558 L J)
include h1 h2

theorem aux_eq_lem_14923 : aux_sym_4729.AuxNs200 L J' = aux_sym_4729.AuxNs200 L J := by
  funext Γ δ V
  apply propext
  rw [iff_of_subgroup_lem_6, iff_of_subgroup_lem_6, h1, h2]

theorem aux_eq_lem_8114 : aux_sym_4729.AuxNs5 L J' = aux_sym_4729.AuxNs5 L J := by
  funext Γ W Z
  unfold aux_sym_4729.AuxNs5
  rw [aux_eq_lem_11683 h1 h2]

omit h2 in
theorem aux_eq_lem_14548 : aux_sym_4729.submoduleDef_86 L J' = aux_sym_4729.submoduleDef_86 L J := by
  funext Γ ω S
  unfold aux_sym_4729.submoduleDef_86
  rw [aux_eq_lem_14143 h1]

omit h2 in
theorem aux_eq_lem_1778 : aux_sym_4729.aux_sym_5807 L J' = aux_sym_4729.aux_sym_5807 L J := by
  funext M
  unfold aux_sym_4729.aux_sym_5807
  rw [aux_eq_lem_16285 h1]

end

theorem aux_lem_22671 : auxDef_5913 := by
  intro n L J aux_sym_5952 J' hJ'
  have h1 := aux_eq_lem_2490 L hJ'
  have h2 := aux_eq_lem_1704 L hJ'
  refine ⟨fun Γ s c => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold aux_sym_4729.AuxNs73 at h ⊢
    rw [aux_eq_lem_16285 h1]
    exact h
  · unfold aux_sym_4729.AuxNs6479 at h ⊢
    rw [aux_eq_lem_12987 h1 h2, aux_eq_lem_14923 h1 h2, aux_eq_lem_7677 h1 h2, aux_eq_lem_8114 h1 h2] at h
    exact h
  · intro M R r θ' ζ c k hm hb
    obtain ⟨θ, a, b⟩ := complex_exists_of_subgroup_lem L h1 h2 (aux_eq_lem_1778 h1) (aux_eq_lem_12987 h1 h2) (aux_eq_lem_7677 h1 h2)
      (aux_eq_lem_8114 h1 h2) (aux_eq_lem_11447 h1) (aux_eq_lem_14548 h1) θ' ((iff_of_complex_lem_59 L).1 hm) hb
    exact ⟨θ, (iff_of_complex_lem_59 L).2 a, b⟩

end aux_sym_4729.U.AuxStruct4
