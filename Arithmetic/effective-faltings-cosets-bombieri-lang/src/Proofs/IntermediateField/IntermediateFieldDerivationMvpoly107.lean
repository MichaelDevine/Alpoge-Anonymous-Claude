module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial

namespace AuxNs1822

section Linear
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ)
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)

def derivationLinearMapFinsetDef_2 : Derivation E K K →ₗ[K] (Fin ω.g → K) where
  toFun D a := ω.aux_sym_42 a o ξ D
  map_add' D D' := by
    funext a
    simp [AuxNs3590.aux_sym_42, mul_add, Finset.sum_add_distrib]
  map_smul' f D := by
    funext a
    simp [AuxNs3590.aux_sym_42, Finset.mul_sum, mul_left_comm]

theorem eq_of_derivation_lem_365 (D : Derivation E K K) (a : Fin ω.g) : derivationLinearMapFinsetDef_2 ω o ξ D a = ω.aux_sym_42 a o ξ D := rfl

variable {ω o ξ}

theorem aux_lem_11405 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.aux_sym_42 a o ξ ⇑(D - D') = ω.aux_sym_42 a o ξ D - ω.aux_sym_42 a o ξ D' :=
  congrFun (map_sub (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D D') a

theorem aux_lem_4782 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.aux_sym_42 a o ξ ⇑(D + D') = ω.aux_sym_42 a o ξ D + ω.aux_sym_42 a o ξ D' :=
  congrFun (map_add (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D D') a

theorem derivation_eq_lem_4 (hC : ω.aux_sym_223) (h : ω.auxDef_5983 o ξ) (t u : Derivation E K K) (a : Fin ω.g) :
    t (ω.aux_sym_42 a o ξ u) - u (ω.aux_sym_42 a o ξ t) = ω.aux_sym_42 a o ξ (⁅t, u⁆ : Derivation E K K) := by
  have hb : (⇑(⁅t.restrictScalars k, u.restrictScalars k⁆ : Derivation k K K)) = ⇑(⁅t, u⁆ : Derivation E K K) := by
    funext x
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have := hC K o ξ h a (t.restrictScalars k) (u.restrictScalars k)
  rw [hb] at this
  exact this

theorem derivation_eq_lem_6 (hC : ω.aux_sym_223) (h : ω.auxDef_5983 o ξ) {D u : Derivation E K K}
    (hs : ∃ s : Derivation E K K, (fun a => D (derivationLinearMapFinsetDef_2 ω o ξ u a)) = derivationLinearMapFinsetDef_2 ω o ξ s) :
    ∃ s : Derivation E K K, (fun a => u (derivationLinearMapFinsetDef_2 ω o ξ D a)) = derivationLinearMapFinsetDef_2 ω o ξ s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun a => ?_⟩
  have h1 := derivation_eq_lem_4 hC h D u a
  have h2 := congrFun hs a
  simp only [eq_of_derivation_lem_365] at h1 h2 ⊢
  rw [aux_lem_11405, ← h1, ← h2]
  ring

theorem derivation_iff_lem (hC : ω.aux_sym_223) (h : ω.auxDef_5983 o ξ) {D : Derivation E K K} :
    AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ↔ ∀ t : Derivation E K K, ∃ s : Derivation E K K, (fun a => t (derivationLinearMapFinsetDef_2 ω o ξ D a)) = derivationLinearMapFinsetDef_2 ω o ξ s :=
  ⟨fun hD t => derivation_eq_lem_6 hC h (hD t), fun hD u => derivation_eq_lem_6 hC h (hD u)⟩

theorem of_derivation_lem_230 (hC : ω.aux_sym_223) (h : ω.auxDef_5983 o ξ) {D u s : Derivation E K K}
    (hD : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D) (hu : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) u)
    (hs : (fun a => D (derivationLinearMapFinsetDef_2 ω o ξ u a)) = derivationLinearMapFinsetDef_2 ω o ξ s) : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) s := by
  rw [derivation_iff_lem hC h] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨aux_sym_7098, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + aux_sym_7098, funext fun a => ?_⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have aux_sym_7858 := congrFun h3 a
  have aux_sym_4847 := congrFun hs a
  simp only [eq_of_derivation_lem_365] at e1 e2 aux_sym_7858 aux_sym_4847 ⊢
  rw [aux_lem_4782, ← aux_sym_4847, ← e2, ← e1, ← aux_sym_7858, Derivation.commutator_apply]
  ring

def derivationSubmoduleDef_2 (hC : ω.aux_sym_223) (h : ω.auxDef_5983 o ξ) : Submodule K (Derivation E K K) where
  carrier := {D | AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun a => by simp [← congrFun hs a, ← congrFun hs' a]⟩
  zero_mem' u := ⟨0, funext fun a => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun a => by simp [← congrFun hs a]⟩

end Linear

section Echelon
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g m : ℕ} {V : Submodule K (Fin g → K)}
  {e : Fin m → Fin g → K} {σ : Fin m → Fin g}

theorem mem_of_derivation_sum_lem (he : ∀ s, e s ∈ V) (h_step_26873 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s)
    (D : Derivation E K K) (hD : ∀ s a, D (e s a) = 0) {x : Fin g → K} (hx : x ∈ V) :
    (fun a => D (x a)) ∈ V := by
  have : (fun a => D (x a)) = ∑ s, D (x (σ s)) • e s := by
    funext a
    conv_lhs => rw [h_step_26873 x hx]
    simp [Finset.sum_apply, Derivation.leibniz, hD, mul_comm]
  rw [this]
  exact V.sum_mem fun s _ => V.smul_mem _ (he s)

theorem eq_zero_of_derivation_sum_lem_2 (he : ∀ s, e s ∈ V) (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_step_26873 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s) (D : Derivation E K K)
    (hD : ∀ x ∈ V, (fun a => D (x a)) ∈ V) (s : Fin m) (a : Fin g) : D (e s a) = 0 := by
  have h0 : (fun a => D (e s a)) = 0 := by
    rw [h_step_26873 _ (hD _ (he s))]
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp only [hδ]
    split_ifs <;> simp
  exact congrFun h0 a

end Echelon

section Main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem alg_hom_eq_lem_324 [IsAlgClosed E] {C : Type} [Field C] [Algebra E C] {x : C}
    (hx : IsAlgebraic E x) : ∃ c : E, algebraMap E C c = x := by
  have hi := hx.isIntegral
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  have hx0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)),
    (minpoly.monic hi).leadingCoeff, Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx0
  rw [map_neg]
  exact hx0.symm

theorem intermediate_field_lem_22 [CharZero E] (hC : ω.aux_sym_223) (h : ω.auxDef_5983 o ξ) :
    ∃ C : IntermediateField E K, (∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0) ∧
      ∀ f, (∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D → D f = 0) → f ∈ C := by
  classical
  obtain ⟨m, e, σ, he, hδ, h_step_26873⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range (derivationLinearMapFinsetDef_2 (E := E) ω o ξ))
  obtain ⟨S, hS⟩ : ∃ S : Set K, S = Set.range fun p : Fin m × Fin ω.g => e p.1 p.2 := ⟨_, rfl⟩
  have hmem : ∀ s a, e s a ∈ IntermediateField.adjoin E S := fun s a =>
    IntermediateField.subset_adjoin E S (hS ▸ ⟨(s, a), rfl⟩)
  have hst : ∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ↔ ∀ s a, D (e s a) = 0 := by
    intro D
    constructor
    · intro hD
      refine eq_zero_of_derivation_sum_lem_2 he hδ h_step_26873 D ?_
      rintro x ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := hD u
      exact ⟨s, hs.symm⟩
    · intro hD u
      obtain ⟨s, hs⟩ := mem_of_derivation_sum_lem he h_step_26873 D hD (LinearMap.mem_range_self _ u)
      exact ⟨s, hs.symm⟩
  haveI : CharZero (IntermediateField.adjoin E S) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E S)).injective
  refine ⟨(algebraicClosure (IntermediateField.adjoin E S) K).restrictScalars E, fun D => ?_, fun f hf => ?_⟩
  · rw [hst]
    constructor
    · intro hD f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
      refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := S) ?_ hf
      rw [hS]
      rintro _ ⟨p, rfl⟩
      exact hD p.1 p.2
    · intro hD s a
      apply hD
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨e s a, hmem s a⟩ : IntermediateField.adjoin E S)
  · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine IntermediateFieldDerivationNs38.of_derivation_lem_247 fun D => ?_
    exact hf (D.restrictScalars E) ((hst _).2 fun s a => D.map_algebraMap ⟨e s a, hmem s a⟩)

theorem intermediate_field_eq_lem_37 (C : IntermediateField E K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntermediateField.adjoin (↥C) (Set.range ξ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin E (Set.range ξ) ≤
      (IntermediateField.adjoin (↥C) (Set.range ξ)).restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun y hy =>
      (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars _).1 (hle hx)

theorem of_intermediate_field_derivation_lem_2 [CharZero k] (h_step_55487 : AuxNs1345) (hρ : AuxNs70 ρ) (hC : ω.aux_sym_223) [IsAlgClosed E]
    (h : ω.auxDef_5983 o ξ) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (C : IntermediateField E K)
    (hN : ∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
    (h_step_20122 : ∀ f, (∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D → D f = 0) → f ∈ C) :
    derivationSubmoduleAlgHomDef (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) (AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ)) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin ω.g → K), W = (derivationSubmoduleDef_2 hC h).map (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) := ⟨_, rfl⟩
  have h_step_23287 : ∀ x, x ∈ W ↔ ∃ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ∧ derivationLinearMapFinsetDef_2 ω o ξ D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D → ∀ x ∈ W, (fun a => D (x a)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (h_step_23287 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (h_step_23287 _).2 ⟨s, of_derivation_lem_230 hC h hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, h_step_26873⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    h_step_20122 _ fun D hD => eq_zero_of_derivation_sum_lem_2 he hδ h_step_26873 D (hstab D hD) s a
  have h_step_12634 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin ω.g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨AuxStruct54, h_step_21322⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := K) D'
    obtain ⟨aux_sym_10697, h_step_42100⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have h_step_27173 : ∀ a, D' (aux_sym_10697 a) = -μ a := by
      intro a
      rw [h_step_42100, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have h_step_35436 : ∀ x ∈ W, ∑ a, algebraMap C K (aux_sym_10697 a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (h_step_26873 x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [h_step_42100, map_sub, map_sum, apply_ite (algebraMap C K), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : K, s0 = ∑ a, algebraMap C K (aux_sym_10697 a) * ω.aux_sym_42 a o ξ AuxStruct54 := ⟨_, rfl⟩
    have key : ∀ v : Derivation C K K, v s0 = ∑ a, μ a • ω.aux_sym_42 a o ξ v := by
      intro v
      obtain ⟨aux_sym_7866, h_step_20144⟩ : ∃ aux_sym_7866 : Derivation E K K, ⇑aux_sym_7866 = ⇑v := ⟨v.restrictScalars E, rfl⟩
      have h_step_22665 : ∀ f ∈ C, aux_sym_7866 f = 0 := fun f hf => by
        rw [h_step_20144]
        exact v.map_algebraMap ⟨f, hf⟩
      have h_step_54789 : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) aux_sym_7866 := (hN aux_sym_7866).2 h_step_22665
      have h_step_42392 : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) ⁅aux_sym_7866, AuxStruct54⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, h_step_22665 f hf, map_zero, sub_zero]
        have : AuxStruct54 f = algebraMap C K (D' ⟨f, hf⟩) := h_step_21322 ⟨f, hf⟩
        rw [this]
        exact h_step_22665 _ (SetLike.coe_mem _)
      have hw1 := h_step_35436 _ ((h_step_23287 _).2 ⟨aux_sym_7866, h_step_54789, rfl⟩)
      have aux_sym_5848 := h_step_35436 _ ((h_step_23287 _).2 ⟨_, h_step_42392, rfl⟩)
      simp only [eq_of_derivation_lem_365] at hw1 aux_sym_5848
      have aux_sym_2202 : ∀ a, v (algebraMap C K (aux_sym_10697 a) * ω.aux_sym_42 a o ξ AuxStruct54) =
          AuxStruct54 (algebraMap C K (aux_sym_10697 a) * ω.aux_sym_42 a o ξ aux_sym_7866) + μ a • ω.aux_sym_42 a o ξ aux_sym_7866 +
            algebraMap C K (aux_sym_10697 a) * ω.aux_sym_42 a o ξ ⇑(⁅aux_sym_7866, AuxStruct54⁆ : Derivation E K K) := by
        intro a
        have hc := derivation_eq_lem_4 hC h aux_sym_7866 AuxStruct54 a
        have hl : AuxStruct54 (algebraMap C K (aux_sym_10697 a)) = -algebraMap C K (μ a) := by rw [h_step_21322, h_step_27173, map_neg]
        rw [h_step_20144] at hc ⊢
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      have aux_sym_1515 : ∀ a, ω.aux_sym_42 a o ξ aux_sym_7866 = ω.aux_sym_42 a o ξ v := fun a => by rw [h_step_20144]
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => aux_sym_2202 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, aux_sym_5848, map_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [aux_sym_1515]
    haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := h_step_55487 k r ι ρ hρ ω C K o ξ h (intermediate_field_eq_lem_37 C hξ) s0 μ key
    obtain ⟨D, hD, h_step_41706⟩ := (h_step_23287 _).1 (he t)
    obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hv' : ⇑v = ⇑D := funext aux_sym_6589
    have h1 := h0 v
    rw [key, hv'] at h1
    have hsum : ∑ a, μ a • ω.aux_sym_42 a o ξ D = algebraMap C K (D' ⟨e t j, heC t j⟩) := by
      have aux_sym_7719 : ∀ a, ω.aux_sym_42 a o ξ D = e t a := fun a => congrFun h_step_41706 a
      simp only [aux_sym_7719, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C K).injective (h1.trans (map_zero _).symm)
  choose e' aux_sym_7719 using fun s a => alg_hom_eq_lem_324 (C := C)
    (IntermediateFieldDerivationNs38.of_derivation_lem_247 (K := C) fun D' => h_step_12634 D' s a)
  have hee : ∀ s, (fun a => algebraMap E K (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C K, aux_sym_7719]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := h_step_26873 _ ((h_step_23287 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E K (e' s a)) ∈ (W : Set (Fin ω.g → K))
      rw [hee s]
      exact he s
    exact (h_step_23287 t).1 (hle ht)

end Main

end AuxNs1822

theorem aux_lem_21198 : AuxNs1822 := by
  intro h_step_55487 k _ _ r ι ρ hρ ω _ hC E K _ _ _ _ _ _ _ o ξ h hξ
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨C, hN, h_step_20122⟩ := AuxNs1822.intermediate_field_lem_22 (E := E) hC h
  exact ⟨AuxNs1822.of_intermediate_field_derivation_lem_2 h_step_55487 hρ hC h hξ C hN h_step_20122, C, hN, h_step_20122⟩

end AuxNs3019.AuxNs3294
