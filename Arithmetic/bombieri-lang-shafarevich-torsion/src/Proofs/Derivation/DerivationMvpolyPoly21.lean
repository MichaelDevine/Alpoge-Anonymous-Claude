import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation
import Proofs.General.AuxDefs10

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_7646.BirationalCaseInternal aux_sym_7646.FieldCaseInternal aux_sym_7646.GeneralTypeCaseInternal AuxNs5267.aux_sym_2504.J

namespace aux_sym_7646.G

def AuxNs4074 {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) (O : ValuationSubring R) : Prop :=
  ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)

def AuxNs3464 : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (x : Fin N → R) (O : ValuationSubring R),
  x ≠ 0 → Over K O → ∃ B : Subalgebra K R, (B : Set R) = aux_sym_141 K x O ∧ AuxNs4074 B O ∧
    (∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O) ∧ ∀ l, x l ≠ 0 → ((∀ j, x j / x l ∈ O) → ∀ j, x j / x l ∈ B) ∧
      ∀ B' : Subalgebra K R, AuxNs4074 B' O → (∀ j, x j / x l ∈ B') → B ≤ B'

def auxDef_6963 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (n : ℕ) (x : Fin N → R) : Prop :=
  ∃ (d : ℕ) (I : Ideal (aux_sym_123 N K)), SmoothCaseInternal.aux_decl_873 n I ∧ (∀ f, f ∈ I ↔ aux_sym_305 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    auxDef_3164 I x

def AuxStruct170 {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (x : Fin N → R) (D : Fin n → Derivation K R R)
    (O : ValuationSubring R) (u : Fin n → R) : Prop := (∀ j, u j ∈ aux_sym_141 K x O) ∧ aux_sym_7980 D u ≠ 0 ∧
  ∀ u' : Fin n → R, (∀ j, u' j ∈ aux_sym_141 K x O) → O.valuation (aux_sym_7980 D u') ≤ O.valuation (aux_sym_7980 D u)

def derivationDef_67 (Q : ∀ (N n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (_ : Fin N → R) (_ : Fin n → Derivation K R R)
    (_ : ValuationSubring R), Prop) : Prop := ∀ (N n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R]
  (x : Fin N → R) (z : Fin n → R) D (O : ValuationSubring R), auxDef_6963 (K := K) n x → aux_sym_9017.AuxStruct153 z D → Over K O → Q N n K R x D O

def auxDef_8023 : Prop := derivationDef_67 fun _ _ K R _ _ _ x D O => (∃ u, AuxStruct170 x D O u ∧
  ∀ m g, GT.AuxNs315 D m g → g / aux_sym_7980 D u ^ m ∈ aux_sym_141 K x O) ∧
    ∀ a : R, (∀ O' : ValuationSubring R, aux_sym_141 K x O ⊆ O' → a ∈ O') → a ∈ aux_sym_141 K x O

def auxDef_3096 : Prop := derivationDef_67 fun _ n K R _ _ _ x D O => ∀ (N' r : ℕ) (x' : Fin N' → R) (ψ : Fin r → R) u u',
  auxDef_5462 K n x' ψ → AuxStruct170 x D O u → (∀ j, u' j ∈ aux_sym_141 K x' O) → O.valuation (aux_sym_7980 D u') ≤ O.valuation (aux_sym_7980 D u)

def auxDef_9492 : Prop := ∀ (N n r r' : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ : Fin r → R) (ψ' : Fin r' → R), auxDef_6963 (K := K) n x → auxDef_6963 (K := K) n x' → auxDef_5462 K n x ψ → auxDef_5462 K n x' ψ' →
  SameModelInternal K x' ψ' → ∀ O, Over K O → aux_sym_141 K x' O ⊆ aux_sym_141 K x O

def derivationPolyAevalDef_2 : Prop := ∀ (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring R)
  (z w u : Fin 2 → R) (D : Fin 2 → Derivation K R R), aux_sym_9017.AuxStruct153 z D → aux_sym_9017.aux_sym_2744 K O w 0 → aux_sym_9017.AuxNs2909 O (w 0) →
  (∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) →
    O.valuation (aux_sym_7980 D u) < O.valuation (aux_sym_7980 D w)

def polySubalgebraAevalDef_2 : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) [IsFractionRing B R]
  (O : ValuationSubring R) (y : Fin N → R), AuxNs4074 B O → (∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') →
    a ∈ B) → (∀ j, y j ∈ O) → (∀ O' : ValuationSubring R, AuxNs4074 B O' → (∀ j, y j ∈ O') → ∀ j, ∃ P : Polynomial B,
      P.Monic ∧ O'.valuation (Polynomial.aeval (y j) P) < 1) → ∀ j, y j ∈ B

def auxDef_12549 : Prop := ∀ (N r : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ' : Fin r → R), auxDef_6963 (K := K) 2 x → auxDef_6963 (K := K) 2 x' → auxDef_5462 K 2 x' ψ' →
    ∀ O, Over K O → aux_sym_141 K x' O ⊆ aux_sym_141 K x O

def auxDef_4669 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (aux_sym_123 N K)),
  IsCanonicallyPolarisedInternal n d I → IsGeneralInternal n d I

def AuxNs1492 : Prop := ∀ (N : ℕ) (K : Type) [Field K] (𝓘 : Set (Ideal (aux_sym_123 N K))) (T : Finset (Ideal (aux_sym_123 N K))),
  (∀ I ∈ 𝓘, ∃ J ∈ T, AuxNs164 K I J) → ∃ T' : Finset (Ideal (aux_sym_123 N K)), T'.card ≤ T.card ∧ ∀ I ∈ 𝓘, ∃ J ∈ T', J ∈ 𝓘 ∧
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R), auxDef_3164 I x ∧ auxDef_3164 J x'

structure AuxStruct148 : Prop extends D.AuxStruct94 where
  aux_sym_2457 : derivationMatrixDetDef_2
  fld_2162 : aevalDef_27

structure AuxStruct82 : Prop where
  fld_142 : AuxStruct148 → AuxNs3464
  chartAt : AuxStruct148 → AuxNs3464 → auxDef_8023
  fld_1859 : AuxStruct148 → AuxNs3464 → auxDef_8023 → auxDef_3096
  fld_1036 : AuxStruct148 → AuxNs3464 → auxDef_8023 → auxDef_3096 → auxDef_9492
  aux_sym_2661 : AuxStruct148 → derivationPolyAevalDef_2
  fld_1239 : AuxStruct148 → polySubalgebraAevalDef_2
  fld_2327 : AuxStruct148 → AuxNs3464 → auxDef_8023 → auxDef_3096 → derivationPolyAevalDef_2 → polySubalgebraAevalDef_2 → auxDef_12549
  fld_1140 : AuxStruct148 → AuxNs3464 → auxDef_4669
  pick : AuxStruct148 → AuxNs1492
  inst : AuxStruct148 → AuxNs3464 → auxDef_8023 → GeneralTypeCaseInternal.mvpolyIdealDef

theorem aux_lem_12688 (a : auxDef_9492) (s : auxDef_12549) (g : auxDef_4669) {N n d : ℕ} {K : Type} [Field K] [CharZero K] :
    (∀ I : Ideal (aux_sym_123 N K), auxDef_12003 n d I → IsGeneralInternal n d I) ∧ ∀ (I J : Ideal (aux_sym_123 N K)) (R : Type) [Field R] [Algebra K R]
      (x x' : Fin N → R), auxDef_12003 n d I → auxDef_12003 n d J → auxDef_3164 I x → auxDef_3164 J x' → SameModelInternal K x x' := by
  have gen : ∀ I : Ideal (aux_sym_123 N K), auxDef_12003 n d I → IsGeneralInternal n d I := fun I h => h.elim (g N n d K I) fun h => h.1 ▸ h.2.1
  have fr : ∀ (I : Ideal (aux_sym_123 N K)) (R : Type) [Field R] [Algebra K R] (x : Fin N → R), auxDef_12003 n d I → auxDef_3164 I x →
      ∃ (r : ℕ) (ψ : Fin r → R), auxDef_5462 K n x ψ := fun I R _ _ x h f =>
    h.elim (fun h => (h.2.2 R x f).imp fun _ => Exists.imp fun _ k => k.1) fun h => h.1 ▸ h.2.2 R x f
  have le : ∀ (I J : Ideal (aux_sym_123 N K)) (R : Type) [Field R] [Algebra K R] (x x' : Fin N → R), auxDef_12003 n d I → auxDef_12003 n d J →
      auxDef_3164 I x → auxDef_3164 J x' → ∀ O, Over K O → aux_sym_141 K x' O ⊆ aux_sym_141 K x O := by
    intro I J R _ _ x x' h h' f f'
    have v : auxDef_6963 (K := K) n x := ⟨d, I, (gen I h).1, (gen I h).2.1, f⟩
    have v' : auxDef_6963 (K := K) n x' := ⟨d, J, (gen J h').1, (gen J h').2.1, f'⟩
    obtain ⟨r, ψ, k⟩ := fr I R x h f
    rcases h' with h' | ⟨rfl, h'⟩
    · obtain ⟨r', ψ', k', e⟩ := h'.2.2 R x' f'
      exact a N n r r' K R x x' ψ ψ' v v' k k' e
    · obtain ⟨r', ψ', k'⟩ := h'.2 R x' f'
      exact s N r' K R x x' ψ' v v' k'
  exact ⟨gen, fun I J R _ _ x x' h h' f f' O o => (le J I R x' x h' h f' f O o).antisymm (le I J R x x' h h' f f' O o)⟩

theorem aux_lem_28438 (o : AuxStruct148) (q : AuxStruct82) : (FieldCaseInternal.AuxNs1889 → AuxNs20) ∧ (AuxNs6701.AuxNs1889 → AuxNs5196) := by
  have h_step_15929 := q.fld_142 o
  have h_step_20415 := q.chartAt o h_step_15929
  have h_step_24818 := q.fld_1859 o h_step_15929 h_step_20415
  have h_step_51871 := q.fld_1036 o h_step_15929 h_step_20415 h_step_24818
  have h_step_10261 := q.aux_sym_2661 o
  have h_step_14913 := q.fld_1239 o
  have h_step_3392 := q.fld_2327 o h_step_15929 h_step_20415 h_step_24818 h_step_10261 h_step_14913
  have h_step_8186 := q.fld_1140 o h_step_15929
  have h_step_53140 := q.pick o
  refine ⟨Exists.imp fun G t => ⟨t.1, fun N n d K _ _ S => ?_⟩, fun t N n d K _ _ T fg => ?_⟩
  all_goals obtain ⟨gen, iso⟩ := aux_lem_12688 h_step_51871 h_step_3392 h_step_8186 (N := N) (n := n) (d := d) (K := K)
  · obtain ⟨T, c, h⟩ := (t.2 N n d K S _ rfl).2
    obtain ⟨T', c', h'⟩ := h_step_53140 N K {I | auxDef_12003 n d I ∧ GoodOutsideInternal n S I} T fun I k => h I (gen I k.1) k.2
    refine ⟨T', (Nat.cast_le.2 c').trans c, fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩
  · obtain ⟨s, h⟩ := t N n d K T fg
    obtain ⟨T', -, h'⟩ := h_step_53140 N K {I | auxDef_12003 n d I ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      SmoothCaseInternal.mvpolyIdealComapDef n O I} s fun I k => h I ⟨(gen I k.1).1, (gen I k.1).2.1, (gen I k.1).2.2, k.2⟩
    refine ⟨T', fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩

end aux_sym_7646.G
