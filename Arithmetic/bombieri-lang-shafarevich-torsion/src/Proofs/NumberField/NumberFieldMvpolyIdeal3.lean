import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly31
import Proofs.General.AuxDefs10

noncomputable section

open MvPolynomial NumberField aux_sym_4033 aux_sym_7646.SmoothCaseInternal aux_sym_7646.FieldCaseInternal

namespace aux_sym_7646.F

def Hom {N : ℕ} {A : Type} [CommRing A] (I : Ideal (aux_sym_123 N A)) : Prop := ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I

def AuxNs3371 {N : ℕ} {A : Type} [CommRing A] (I P : Ideal (aux_sym_123 N A)) : Prop := P.IsPrime ∧ Hom P ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
  ∃ (e : ℕ) (a : Fin N → aux_sym_123 N A), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, aux_sym_305 I (a l * f)

def idealComapDef_5 (Q : ∀ (N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : O) (_ : Ideal (aux_sym_123 N K))
    (_ : Ideal (aux_sym_123 N O)), Prop) : Prop := ∀ (N n : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (π : O)
  (I : Ideal (aux_sym_123 N K)), IsDiscreteValuationRing O → Irreducible π → aux_decl_873 n I → aux_decl_279 I = I → Hom I →
    FieldCaseInternal.auxDef_101 n (I.comap (map O.subtype)) → Q N n K O π I (I.comap (map O.subtype))

def idealDef_88 : Prop := ∀ (N : ℕ) (k : Type) [Field k] (I : Ideal (aux_sym_123 N k)), Hom I → ∃ e, idealDef_101 e I

def auxDef_14181 : Prop := idealComapDef_5 fun N n _ _ O _ _ J => ∀ (q : ℕ) (G : Fin q → aux_sym_123 N O), gen G = J →
  ringHomEvalDef_3 (N - (n + 1)) G

def AuxStruct11 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [IsAlgClosed k] [Fintype J] (G : J → aux_sym_123 N k) (x : Fin N → k),
  Hom (gen G) → ringHomEvalDef_3 c G → aux_sym_7508 (gen G) (RingHom.id k) x → ∃ P, AuxNs3371 (gen G) P

def mvpolyIdealDef_43 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → aux_sym_123 N k) (κ : Fin c → Fin N) (P : Ideal (aux_sym_123 N k)),
  P.IsPrime → gen G ≤ P → aux_sym_14 G id κ ∉ P → (∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) →
    ∀ f : MvPolynomial {i // i ∉ Set.range κ} k, rename Subtype.val f ∈ P → f = 0

def idealDef_107 : Prop := idealComapDef_5 fun N _ _ _ O π _ J => ∀ P, AuxNs3371 (J ⊔ Ideal.span {C π}) P → ∀ m, ∃ j₀, ∀ (f h : aux_sym_123 N O) (j : ℕ),
  f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀

def AuxNs1036 : Prop := idealComapDef_5 fun _ _ _ _ _ π _ J => ∀ P, AuxNs3371 (J ⊔ Ideal.span {C π}) P → P = aux_decl_279 (J ⊔ Ideal.span {C π})

def idealRingHomDef_14 : Prop := ∀ (N : ℕ) (k k₀ k₁ : Type) [Field k] [Field k₀] [IsAlgClosed k₀] [Field k₁] (φ₀ : k →+* k₀)
  (φ₁ : k →+* k₁) (I : Ideal (aux_sym_123 N k)), (I.map (map φ₀)).IsPrime → (I.map (map φ₁)).IsPrime

def auxDef_107 : Prop := idealComapDef_5 fun _ _ K _ O _ _ J => ∀ [NumberField K] (k : Type) [Field k] (φ : O →+* k),
  (aux_decl_279 (J.map (map φ))).IsPrime

def idealSumDef {N : ℕ} {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (aux_sym_123 N K)) (g : GL (Fin N) K) : Prop :=
  (∀ i j, g.val i j ∈ O) ∧ ∀ i l, ∃ (e : ℕ) (f : aux_sym_123 N O), f.IsHomogeneous (e + 1) ∧
    X l ^ e * ∑ j, C ((g⁻¹).val i j) * X j - map O.subtype f ∈ I

def AuxNs228 : Prop := idealComapDef_5 fun _ n _ _ O _ I _ => ∀ g, idealSumDef O I g → FieldCaseInternal.auxDef_101 n ((move g I).comap (map O.subtype))

def auxDef_50 : Prop := idealComapDef_5 fun N _ _ _ O π I J => (aux_decl_279 (J ⊔ Ideal.span {C π})).IsPrime → ∃ g, idealSumDef O I g ∧
  ∀ l : Fin N → O, aux_sym_305 ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i

def AuxNs5742 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S) (I : Ideal (aux_sym_123 N K)), aux_decl_873 n I →
  (∀ f, f ∈ I ↔ aux_sym_305 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) → GoodOutsideInternal n S I →
    ∀ v ∉ S, mvpolyIdealComapDef n (v.valuation K).valuationSubring I

structure AuxStruct136 : Prop extends AuxStruct3 where
  aux_sym_8186 : W.AuxNs263
  fld_946 : W.idealDef_31
  proper : D.auxDef_210
  summand : D.submoduleIdealCardDef

structure AuxStruct339 : Prop where
  fld_1403 : AuxStruct136 → idealDef_88
  fld_1054 : AuxStruct136 → auxDef_14181
  split : AuxStruct136 → AuxStruct11
  fld_2149 : AuxStruct136 → mvpolyIdealDef_43
  fld_1167 : AuxStruct136 → auxDef_14181 → mvpolyIdealDef_43 → idealDef_107
  aux_sym_9406 : AuxStruct136 → idealDef_88 → idealDef_107 → AuxNs1036
  fld_422 : AuxStruct136 → idealRingHomDef_14
  connected : AuxStruct136 → auxDef_14181 → AuxStruct11 → AuxNs1036 → idealRingHomDef_14 → auxDef_107
  transfer : AuxStruct136 → AuxNs228
  maximal : AuxStruct136 → idealDef_107 → auxDef_50
  natural : AuxStruct136 → auxDef_107 → AuxNs228 → auxDef_50 → AuxNs5742

theorem aux_lem_9452 (o : AuxStruct136) (q : AuxStruct339) : AuxNs5742 :=
  have h_step_3609 := q.fld_1403 o
  have h_step_38955 := q.fld_1054 o
  have h_step_1523 := q.split o
  have h_step_7298 := q.fld_2149 o
  have h_step_38041 := q.fld_1167 o h_step_38955 h_step_7298
  have h_step_3354 := q.aux_sym_9406 o h_step_3609 h_step_38041
  have h_step_34232 := q.fld_422 o
  have h_step_16628 := q.connected o h_step_38955 h_step_1523 h_step_3354 h_step_34232
  have h_step_31192 := q.transfer o
  have h_step_35324 := q.maximal o h_step_38041
  have h_step_43241 := q.natural o h_step_16628 h_step_31192 h_step_35324
  h_step_43241

theorem aux_lem_31102 (l : W.AuxNs263) (h : AuxNs5742) {a b : ℕ} {c : ℕ → ℕ → ℕ → ℕ} (w : SmoothCaseInternal.AuxNs381 a b c) :
    FieldCaseInternal.AuxNs381 a b c := fun N n d K _ _ S =>
  (w N n d K S).imp fun _ t => ⟨t.1, t.2.1, fun I m ln g => t.2.2 I m ln (h N n d K S I ((l N n K I).1 d a b m).1 m.cut g)⟩

theorem aux_lem_28438 (l : W.AuxNs263) (h : AuxNs5742) : (SmoothCaseInternal.AuxNs219 → FieldCaseInternal.AuxNs219) ∧ (SmoothCaseInternal.auxDef_10070 → FieldCaseInternal.auxDef_10070) ∧
    (AuxNs6685.AuxNs2938 → FieldCaseInternal.AuxNs1889) :=
  ⟨Exists.imp fun _ t => ⟨t.1, fun a ha => aux_lem_31102 l h (t.2 a ha)⟩,
    Exists.imp fun _ t => ⟨t.1, fun a b ha hb => aux_lem_31102 l h (t.2 a b ha hb)⟩,
    Exists.imp fun _ t => ⟨t.1, fun N n d K _ _ S κ e =>
      ⟨fun I i g => (t.2 N n d K S κ e).1 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩, (t.2 N n d K S κ e).2.imp
        fun _ u => ⟨u.1, fun I i g => u.2 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩⟩⟩⟩⟩

end aux_sym_7646.F
