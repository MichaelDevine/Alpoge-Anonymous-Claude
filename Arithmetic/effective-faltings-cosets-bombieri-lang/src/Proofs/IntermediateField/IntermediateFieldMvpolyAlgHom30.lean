module
public import Proofs.MvPolynomial.MvpolyPolyRingHomIff3
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomLe4
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly67

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2887
open MvPolynomial AuxNs3590
variable (S : AuxNs1802)

def intermediateFieldDef_65 (A : Set (S.G.AuxStruct13 S.E)) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (W : S.G.AuxStruct13 L),
    S.mvpolyAevalDef_87 A W → ∀ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), W.AuxNs346 y → S.ω.auxDef_5983 b y →
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ≤ d

theorem intermediate_field_le_lem_3 (A : Set (S.G.AuxStruct13 S.E)) (hA : (0 : S.G.AuxStruct13 S.E) ∈ A) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L) (_ : IsScalarTower S.k S.E L)
      (W : S.G.AuxStruct13 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), S.ω.auxDef_5983 b y ∧ W.AuxNs346 y ∧ S.mvpolyAevalDef_87 A W ∧
      (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ∧ intermediateFieldDef_65 S A d := by
  classical
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (W : S.G.AuxStruct13 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L),
      S.ω.auxDef_5983 b y ∧ W.AuxNs346 y ∧ S.mvpolyAevalDef_87 A W ∧ (n : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))
  have hP0 : P 0 := by
    obtain ⟨b, y, hy, hW⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous (0 : S.G.AuxStruct13 S.E)
    exact ⟨S.E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW,
      fun q e hq h => h 0 hA, by simp⟩
  have h_step_39703 : ∀ n, P n → n ≤ S.r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, -, hn⟩
    exact_mod_cast hn.trans (AuxNs5230.intermediate_field_le_lem_5 S.E y)
  have h_step_28935 : P (Nat.findGreatest P (S.r + 1)) := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, h_step_40153, hd⟩ := h_step_28935
  refine ⟨Nat.findGreatest P (S.r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy,
    hW, h_step_40153, hd, ?_⟩
  intro L' _ _ _ _ W' h_step_35399 b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((AuxNs5230.intermediate_field_le_lem_5 S.E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest P (S.r + 1) < m := by exact_mod_cast hlt
  have hP1 : P (Nat.findGreatest P (S.r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', h_step_35399, by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_step_39703 _ hP1) hP1

theorem aux_mem_lem_1322 {A : Set (S.G.AuxStruct13 S.E)} (hA : ∀ p : S.G.AuxStruct13 S.E, S.mvpolyAevalDef_87 A p → p ∈ A) {K : Type}
    [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.AuxStruct13 K} (hP : S.mvpolyAevalDef_87 A P)
    {p : S.G.AuxStruct13 S.E} (hp : p ∈ S.aux_sym_2671 P) : p ∈ A :=
  hA p fun q e hq h0 => hp q e hq (hP q e hq h0)

theorem aux_lem_22330 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (p : S.G.AuxStruct13 S.E) : p.AuxNs3351 S.E (S.const L p) :=
  AuxStruct13.aux_sym_1130 (AlgHom.id S.E S.E) Function.injective_id (Algebra.ofId S.E L) p.1.rep
    (AuxStruct13.aux_lem_21389 p) (S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 p))

theorem mem_of_intermediate_field_lem_2 (H : AddSubgroup (S.G.AuxStruct13 S.E))
    (hH : ∀ p : S.G.AuxStruct13 S.E, S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) p → p ∈ H) {d : ℕ}
    (hd : intermediateFieldDef_65 S (H : Set (S.G.AuxStruct13 S.E)) d) {K K' : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K']
    {Z : S.G.AuxStruct13 K} (aux_sym_5944 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.AuxNs346 y) (hb : S.ω.auxDef_5983 b y) (h_step_29461 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))) {η : S.G.AuxStruct13 K'}
    (hη : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) η) {z w c : S.G.AuxStruct13 S.E} (hz : z ∈ S.aux_sym_2671 Z)
    (hw : w ∈ S.aux_sym_2671 η) (hc : c ∈ S.aux_sym_2671 η) : z + w - c ∈ S.aux_sym_2671 Z := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hwH : w ∈ H := aux_mem_lem_1322 S hH hη hw
  have aux_sym_5060 : ∀ t : S.G.AuxStruct13 S.E, S.const S.E t = t := fun t => S.G.aux_eq_lem_282 S.homogeneous t
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E K K'
  have hZ' : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (Z + S.const K w) := aux_lem_31185 S H aux_sym_5944 hwH
  have hX := of_alg_hom_lem_17 S H i i' hi hZ' hη
  have hXZ : (S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
      S.G.map S.homogeneous (i'.restrictScalars S.k) η).AuxNs3351 S.E Z := by
    have h1 : (Z + S.const K w).AuxNs3351 S.E (Z + S.const K w) := fun _ _ _ h => h
    have h2 : η.AuxNs3351 S.E (S.const K w) := AuxStruct13.AuxNs3351.trans hw (aux_lem_22330 S w)
    have := S.G.of_alg_hom_lem_202 S.homogeneous i i' hi h1 h2
    rwa [add_sub_cancel_right] at this
  set X := S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
    S.G.map S.homogeneous (i'.restrictScalars S.k) η with h_step_47152
  have aux_sym_8036 : X.1.rep b ≠ 0 := hXZ.aux_sym_356 (AuxStruct13.aux_lem_21389 X) hy (by rw [hb.2.1]; exact one_ne_zero)
  have h_step_50294 : X.AuxNs346 ((X.1.rep b)⁻¹ • X.1.rep) := (AuxStruct13.aux_lem_21389 X).smul (inv_ne_zero aux_sym_8036)
  have h_step_29888 : ((X.1.rep b)⁻¹ • X.1.rep) b = 1 := by simp [inv_mul_cancel₀ aux_sym_8036]
  have h_step_31287 : S.ω.auxDef_5983 b ((X.1.rep b)⁻¹ • X.1.rep) :=
    ⟨hb.1, h_step_29888, fun j => h_step_50294.aeval_lem_2 S.homogeneous j⟩
  have h_step_24688 : Z.AuxNs3351 S.E X :=
    hXZ.of_intermediate_field_lem_3 h_step_50294 hy h_step_29888 hb.2.1 ((hd K₂ X hX b _ h_step_50294 h_step_31287).trans h_step_29461)
  have h3 : (Z + S.const K w).AuxNs3351 S.E (z + w) := by
    have := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_4870 S hz w
    rwa [aux_sym_5060] at this
  have h4 := S.G.of_alg_hom_lem_202 S.homogeneous i i' hi h3 hc
  exact h_step_24688.trans h4

end AuxNs3019.AuxNs3294.AuxNs2887
