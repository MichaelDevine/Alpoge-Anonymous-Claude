import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace9
import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7

noncomputable section

open MvPolynomial NumberField IsDedekindDomain aux_sym_4033 IntermediateField

namespace aux_sym_7646.B

def auxDef_7618 : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)), AuxNs193 K → T.Finite →
  Finite (R ≃ₐ[Ω] R) → (∀ W ∈ 𝓕, aux_sym_9017.AuxNs15 K W ∧ aux_sym_9017.AuxNs360 K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    auxDef_11916 O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.Finite

def AuxNs4021 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (π : O) (J : Ideal (aux_sym_123 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := IsDiscreteValuationRing V ∧ aux_sym_9017.AuxNs2909 V (algebraMap K R π) ∧
  (∀ (f : aux_sym_123 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ aux_decl_279 (J ⊔ Ideal.span {C π}))) ∧
  ∀ w ∈ V, ∃ (f g : aux_sym_123 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ aux_decl_279 (J ⊔ Ideal.span {C π}) ∧
    w = aeval x (map O.subtype f) / aeval x (map O.subtype g)

def idealComapDef (Q : ∀ (N _n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (_ : O)
    (_ : Ideal (aux_sym_123 N O)) (_ : Fin N → R), Prop) : Prop := ∀ (N n d : ℕ) (K R : Type) [Field K] [CharZero K] [Field R]
  [Algebra K R] (O : ValuationSubring K) (π : O) (I : Ideal (aux_sym_123 N K)) (x : Fin N → R), IsDiscreteValuationRing O →
    Irreducible π → AuxNs6188 n d 0 0 I → SmoothCaseInternal.aux_decl_873 n (I.comap (map O.subtype)) → BirationalCaseInternal.auxDef_3164 I x →
      Q N n K R O π (I.comap (map O.subtype)) x

def AuxNs4333 : Prop := idealComapDef fun _ _ _ _ _ _ _ _ π J x => ∃ V, AuxNs4021 π J x V

def auxDef_11617 {n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (V : ValuationSubring R)
    (D : Fin n → Derivation K R R) : Prop := ∃ ρ : R, ρ ≠ 0 ∧
  (∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (AuxNs5267.aux_sym_2504.J.aux_sym_7980 D u) ≤ V.valuation ρ) ∧ ∀ m g, aux_sym_9017.AuxStruct77 D m (fun _ => 1) g →
    V.valuation g ≤ V.valuation ρ ^ m → ∀ V' : ValuationSubring R, (∀ c ∈ O, algebraMap K R c ∈ V') → aux_sym_9017.aux_sym_6738 D V' m g 1

def derivationDef_43 : Prop := idealComapDef fun _ n K R _ _ _ O π J x => ∀ V (y : Fin n → R) (D : Fin n → Derivation K R R),
  AuxNs4021 π J x V → aux_sym_9017.AuxStruct153 y D → auxDef_11617 O V D

def idealComapDef_6 : Prop := idealComapDef fun N n K R _ _ _ O π J x => ∀ (d' : ℕ) (I' : Ideal (aux_sym_123 N K)) (x' : Fin N → R) V V',
  AuxNs6188 n d' 0 0 I' → SmoothCaseInternal.aux_decl_873 n (I'.comap (map O.subtype)) → BirationalCaseInternal.auxDef_3164 I' x' →
  Algebra.trdeg K R = n → GT.auxDef_13048 K R → AuxNs4021 π J x V → AuxNs4021 π (I'.comap (map O.subtype)) x' V' → V = V'

def ringHomDef_183 : Prop := ∀ (R : Type) [Field R] (V : ValuationSubring R) (π : R) (γ : R ≃+* R) (e : ℕ),
  IsDiscreteValuationRing V → aux_sym_9017.AuxNs2909 V π → γ π = π → auxDef_11916 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def numberFieldIdealRingHomDef_2 : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (S : Finset (HeightOneSpectrum (𝓞 K))) (I I' : Ideal (aux_sym_123 N K))
  (x x' : Fin N → R) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), BirationalCaseInternal.AuxNs168 n d S I →
  BirationalCaseInternal.AuxNs168 n d S I' → BirationalCaseInternal.auxDef_3164 (I.map (map (algebraMap K Ω))) x →
  BirationalCaseInternal.auxDef_3164 (I'.map (map (algebraMap K Ω))) x' →
  O.valuation ((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : Ω) = 1 → auxDef_11916 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

structure AlgHomStruct : Prop extends AuxStruct3, AuxStruct32 where
  aux_sym_5811 : aux_sym_8435
  rings : AuxNs934
  product : AuxNs468
  root : AuxNs153
  fld_2570 : auxDef_8173
  fld_2549 : auxDef_4847
  fld_2260 : localRingRingHomEvalDef
  resolve : intermediateFieldDef_32
  aux_sym_597 : AuxNs5088
  fld_191 : AuxNs6670
  fld_2842 : auxDef_8798
  aux_sym_4492 : mvpolyComplexDerivDef_4
  aux_sym_811 : auxDef_10510
  bounded : aux_sym_388
  fld_2293 : AuxNs2660
  fld_1985 : derivationMatrixRingHomDef_2
  fld_2479 : sum_aux_2
  fld_1463 : auxDef_8913
  aux_sym_3749 : AuxNs6310
  aux_sym_871 : auxDef_8291
  fld_1748 : auxDef_13400
  fld_2946 : derivationDef_26
  fld_2023 : algHomComapDef_7
  aux_sym_2012 : auxDef_7615
  fld_2736 : algHomDef_259
  glue : aux_sym_4033.AuxNs1830
  fld_736 : aux_sym_4033.intermediateFieldDef_67
  aux_sym_8186 : W.AuxNs263
  cut : W.AuxNs200
  fld_1881 : W.submoduleRingHomDef_4
  order : W.Order
  fld_2042 : W.idealDef_22
  eta : aux_sym_9017.auxDef_8522
  aux_sym_4978 : aux_sym_9017.auxDef_7272
  aux_sym_1508 : aux_sym_9017.auxDef_13631
  aux_sym_4855 : aux_sym_9017.algHomComapDef_14
  sub : aux_sym_9017.auxDef_6731
  down : aux_sym_9017.AuxNs5791
  aux_sym_10796 : aux_sym_9017.AuxStruct27.AuxNs125
  fld_488 : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], GT.auxDef_13048 k K →
    Finite (K ≃ₐ[k] K)

structure AuxStruct243 : Prop where
  fld_2723 : AlgHomStruct → intermediateFieldDerivationRingHomDef_7
  fld_1862 : AlgHomStruct → intermediateFieldDerivationRingHomDef_7 → derivationAlgHomSubalgebraDef
  fld_2847 : AlgHomStruct → auxDef_12908
  fld_611 : AlgHomStruct → auxDef_10511
  fld_781 : AlgHomStruct → auxDef_10515
  fld_175 : AlgHomStruct → auxDef_11024
  dom : AlgHomStruct → AuxNs188
  aux_sym_678 : AlgHomStruct → AuxNs188 → auxDef_2917
  fld_1576 : AlgHomStruct → auxDef_6631
  fld_2717 : AlgHomStruct → algHomComplexNormDef_4
  fld_2891 : AlgHomStruct → algHomComplexNormDef_4 → matrixSubringCoeffDef
  fld_2621 : AlgHomStruct → complexDef_233 → derivationAlgHomSubalgebraDef → auxDef_12908 → auxDef_10511 → auxDef_10515 → auxDef_11024 → auxDef_2917 → auxDef_6631 → algHomComplexNormDef_4 → derivationRingHomAlgHomDef_18
  fld_549 : AlgHomStruct → auxDef_6631 → matrixSubringCoeffDef → derivationRingHomAlgHomDef_18 → derivationMatrixCoeffDef_3
  spec : AlgHomStruct → Spec
  drop : AlgHomStruct → Spec → AuxNs319
  descend : AlgHomStruct → AuxNs2800
  aux_sym_3255 : AlgHomStruct → AuxNs319 → AuxNs2800 → auxDef_7971
  fld_1109 : AlgHomStruct → AuxNs319 → ringHomAlgHomDef_23
  fld_2231 : AlgHomStruct → auxDef_6631 → derivationMatrixCoeffDef_3 → ringHomAlgHomDef_23 → derivationMatrixAlgHomDef_5
  adapt : AlgHomStruct → auxDef_2763
  aux_sym_4787 : AlgHomStruct → auxDef_2763 → AuxNs60
  aux_sym_4582 : AlgHomStruct → AuxNs60 → AuxNs227
  aux_sym_7232 : AlgHomStruct → auxDef_12201
  scheme_fld_20 : AlgHomStruct → auxDef_6631 → Spec → AuxNs319 → AuxNs2800 → auxDef_7971 → derivationMatrixAlgHomDef_5 → AuxNs227 → derivationSubalgebraDef_5 → auxDef_12201 → ringHomAlgHomDef_46
  aux_sym_8902 : AlgHomStruct → derivationSumDef_4 → derivationSumDef_14
  fld_2104 : AlgHomStruct → numberFieldPlaceMvpolyDef_28
  fld_2073 : AlgHomStruct → auxDef_10629
  fld_577 : AlgHomStruct → algHomDef_204
  fld_2735 : AlgHomStruct → auxDef_10629 → algHomDef_204 → algHomDef_28
  fld_1765 : AlgHomStruct → auxDef_10629 → algHomDef_28 → mvpolyAevalDef_40
  aux_sym_3110 : AlgHomStruct → AuxNs1254
  fld_11 : AlgHomStruct → ringHomSubringAevalDef
  fld_2870 : AlgHomStruct → auxDef_10629 → AuxNs1254 → ringHomSubringAevalDef → numberFieldMvpolyFinrankDef_116
  fld_1357 : AlgHomStruct → auxDef_6631 → ringHomAlgHomDef_46 → numberFieldMvpolyFinrankDef_20 → auxDef_10629 → mvpolyAevalDef_40 → numberFieldMvpolyFinrankDef_116 → numberFieldFinrankDef_83
  fld_687 : AlgHomStruct → numberFieldFinrankSubmoduleDef_3
  fld_2022 : AlgHomStruct → auxDef_10629 → algHomDef_204 → numberFieldFinrankSubmoduleDef_3 → numberFieldFinrankIdealDef_40
  aux_sym_4823 : AlgHomStruct → numberFieldFinrankDef_83 → numberFieldFinrankIdealDef_40 → BirationalCaseInternal.auxDef_4835
  aux_sym_4581 : AlgHomStruct → auxDef_10629 → algHomDef_204 → BirationalCaseInternal.auxDef_4835 → BirationalCaseInternal.AuxNs360
  fld_685 : AlgHomStruct → auxDef_7618
  aux_sym_7485 : AlgHomStruct → AuxNs4333
  fld_2552 : AlgHomStruct → intermediateFieldDerivationRingHomDef_7 → derivationDef_43
  fld_731 : AlgHomStruct → derivationDef_43 → idealComapDef_6
  fld_1861 : AlgHomStruct → ringHomDef_183
  fld_275 : AlgHomStruct → auxDef_10629 → algHomDef_204 → AuxNs4333 → idealComapDef_6 → ringHomDef_183 → numberFieldIdealRingHomDef_2
  aux_sym_5641 : AlgHomStruct → auxDef_10629 → algHomDef_204 → auxDef_7618 → numberFieldIdealRingHomDef_2 → BirationalCaseInternal.AuxNs360 → BirationalCaseInternal.AuxNs3857

theorem aux_lem_17677 (o : AlgHomStruct) (q : AuxStruct243) (h_step_10604 : complexDef_233) (h_step_31120 : derivationSubalgebraDef_5) : ringHomAlgHomDef_46 :=
  have h_step_26147 := q.fld_2723 o
  have h_step_5804 := q.fld_1862 o h_step_26147
  have h_step_27466 := q.fld_2847 o
  have h_step_13834 := q.fld_611 o
  have h_step_48335 := q.fld_781 o
  have h_step_5820 := q.fld_175 o
  have h_step_6291 := q.dom o
  have h_step_19528 := q.aux_sym_678 o h_step_6291
  have h_step_22410 := q.fld_1576 o
  have h_step_19047 := q.fld_2717 o
  have h_step_36521 := q.fld_2891 o h_step_19047
  have h_step_48001 := q.fld_2621 o h_step_10604 h_step_5804 h_step_27466 h_step_13834 h_step_48335 h_step_5820 h_step_19528 h_step_22410 h_step_19047
  have h_step_7368 := q.fld_549 o h_step_22410 h_step_36521 h_step_48001
  have h_step_28924 := q.spec o
  have h_step_1240 := q.drop o h_step_28924
  have h_step_25836 := q.descend o
  have h_step_16528 := q.aux_sym_3255 o h_step_1240 h_step_25836
  have h_step_8989 := q.fld_1109 o h_step_1240
  have h_step_4255 := q.fld_2231 o h_step_22410 h_step_7368 h_step_8989
  have h_step_48509 := q.adapt o
  have h_step_22749 := q.aux_sym_4787 o h_step_48509
  have h_step_29583 := q.aux_sym_4582 o h_step_22749
  have h_step_9577 := q.aux_sym_7232 o
  have h_step_10624 := q.scheme_fld_20 o h_step_22410 h_step_28924 h_step_1240 h_step_25836 h_step_16528 h_step_4255 h_step_29583 h_step_31120 h_step_9577
  h_step_10624

theorem aux_lem_28438 (o : AlgHomStruct) (q : AuxStruct243) (h_step_10624 : ringHomAlgHomDef_46) (h_step_55491 : numberFieldMvpolyFinrankDef_20) :
    BirationalCaseInternal.auxDef_4835 ∧ BirationalCaseInternal.AuxNs360 ∧ BirationalCaseInternal.AuxNs3857 :=
  have h_step_26147 := q.fld_2723 o
  have h_step_22410 := q.fld_1576 o
  have h_step_53474 := q.fld_2073 o
  have h_step_41415 := q.fld_577 o
  have h_step_41107 := q.fld_2735 o h_step_53474 h_step_41415
  have h_step_12734 := q.fld_1765 o h_step_53474 h_step_41107
  have h_step_28150 := q.aux_sym_3110 o
  have h_step_54546 := q.fld_11 o
  have h_step_3015 := q.fld_2870 o h_step_53474 h_step_28150 h_step_54546
  have h_step_51320 := q.fld_1357 o h_step_22410 h_step_10624 h_step_55491 h_step_53474 h_step_12734 h_step_3015
  have h_step_43919 := q.fld_687 o
  have h_step_8294 := q.fld_2022 o h_step_53474 h_step_41415 h_step_43919
  have h_step_1808 := q.aux_sym_4823 o h_step_51320 h_step_8294
  have h_step_29687 := q.aux_sym_4581 o h_step_53474 h_step_41415
  have h_step_11453 := q.fld_685 o
  have h_step_42694 := q.aux_sym_7485 o
  have h_step_28325 := q.fld_2552 o h_step_26147
  have h_step_31316 := q.fld_731 o h_step_28325
  have h_step_21391 := q.fld_1861 o
  have h_step_41634 := q.fld_275 o h_step_53474 h_step_41415 h_step_42694 h_step_31316 h_step_21391
  have h_step_43968 := q.aux_sym_5641 o h_step_53474 h_step_41415 h_step_11453 h_step_41634
  ⟨h_step_1808, h_step_29687 h_step_1808, h_step_43968 (h_step_29687 h_step_1808)⟩

end aux_sym_7646.B
