module

public import Proofs.NumberField.NumberFieldLinearMapAlgHom
public import Proofs.Galois.GaloisIntermediateFieldNumberField45
public import Proofs.Galois.GaloisNumberFieldPlaceLe11
public import Proofs.Galois.GaloisNumberFieldFinrankEq2
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldExists
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace aux_sym_10207.AuxNs5906.GaloisIntermediateFieldNs17

open scoped Classical

noncomputable section

theorem complex_card_eq_of_subgroup_lem {D : Type} [Group D] [Fintype D] (S : Subgroup D) (f : S → ℂ) (z : D) :
    subgroup_complex_aux S f z = (Nat.card S : ℂ)⁻¹ * ∑ x : D, if h : x⁻¹ * z * x ∈ S then f ⟨_, h⟩ else 0 :=
  rfl

theorem complex_card_eq_of_subgroup_lem_6 {D : Type} [Group D] [Fintype D] (S : Subgroup D) (z : D) :
    subgroup_complex_aux S (fun _ => 1) z = (Nat.card S : ℂ)⁻¹ * ∑ x : D, if x⁻¹ * z * x ∈ S then 1 else 0 := by
  rw [complex_card_eq_of_subgroup_lem]
  simp only [dite_eq_ite]

theorem complex_card_eq_lem_8 {T : Type} [Fintype T] (p : T → Prop) :
    (Nat.card {t // p t} : ℂ) = ∑ t, if p t then 1 else 0 := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem complex_card_eq_lem {A X T : Type} [Fintype A] [Fintype X] [Finite T] (q : A → X)
    (e : ∀ x, {a // q a = x} ≃ T) (F : X → ℂ) :
    ∑ a, F (q a) = (Nat.card T : ℂ) * ∑ x, F x := by
  rw [← (Equiv.sigmaFiberEquiv q).sum_comp, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ a : {a // q a = x}, F (q ((Equiv.sigmaFiberEquiv q) ⟨x, a⟩))
        = ∑ _a : {a // q a = x}, F x := Finset.sum_congr rfl fun a _ => congrArg F a.2
    _ = (Nat.card T : ℂ) * F x := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_congr (e x)]

def auxDef_7231 {A G : Type} [Group A] [Group G] (π : A →* G) (hπ : Function.Surjective π) (z : G) :
    {a // π a = z} ≃ π.ker :=
  (Equiv.subtypeEquivRight (q := fun a => π a = π (hπ z).choose) fun a => by
    rw [(hπ z).choose_spec]).trans
    { toFun := fun a => ⟨(hπ z).choose⁻¹ * a.1, by simp [MonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨(hπ z).choose * (k : A), by simp [(MonoidHom.mem_ker).1 k.2]⟩
      left_inv := fun a => by ext; simp
      right_inv := fun k => by ext; simp }

def subgroupDef_23 {G : Type} [Group G] (H : Subgroup G) (c : G ⧸ H) :
    {y : G // (y : G ⧸ H) = c} ≃ H :=
  (Equiv.subtypeEquivRight
    (q := fun y : G => (y : G ⧸ H) = ((QuotientGroup.mk_surjective c).choose : G ⧸ H)) fun y => by
      rw [(QuotientGroup.mk_surjective c).choose_spec]).trans
    { toFun := fun y => ⟨(QuotientGroup.mk_surjective c).choose⁻¹ * y.1,
        QuotientGroup.eq.1 y.2.symm⟩
      invFun := fun h => ⟨(QuotientGroup.mk_surjective c).choose * (h : G), QuotientGroup.eq.2 (by
        rw [mul_inv_rev, inv_mul_cancel_right]
        exact H.inv_mem h.2)⟩
      left_inv := fun y => by ext; simp
      right_inv := fun h => by ext; simp }

theorem eq_of_subgroup_lem_5 {Γ G : Type} [Group Γ] [Fintype Γ] [Group G] [Fintype G]
    {A B : Subgroup Γ} (H : Subgroup G) (π : A →* G) (hπ : Function.Surjective π)
    (hBA : B ≤ A) (hB : ∀ a : A, (a : Γ) ∈ B ↔ π a ∈ H) (g : Γ) :
    subgroup_complex_aux A (fun a => subgroup_complex_aux H (fun _ => 1) (π a)) g = subgroup_complex_aux B (fun _ => 1) g := by
  have hK : ∀ F : G → ℂ, ∑ a : A, F (π a) = (Nat.card π.ker : ℂ) * ∑ z, F z :=
    fun F => complex_card_eq_lem π (auxDef_7231 π hπ) F
  have h_step_37854 : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hB0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hK0 : (Nat.card π.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_step_8519 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_step_21567 : (Nat.card B : ℂ) = Nat.card π.ker * Nat.card H := by
    let e : B ≃ {a : A // π a ∈ H} :=
      { toFun := fun b => ⟨⟨b, hBA b.2⟩, (hB _).1 b.2⟩
        invFun := fun a => ⟨a.1, (hB a.1).2 a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have cH : (Nat.card H : ℂ) = ∑ z : G, if z ∈ H then 1 else 0 := complex_card_eq_lem_8 (· ∈ H)
    rw [Nat.card_congr e, complex_card_eq_lem_8, cH]
    exact hK (fun z => if z ∈ H then 1 else 0)
  have aux_sym_7472 : ∀ a : A, subgroup_complex_aux H (fun _ => 1) (π a) =
      (Nat.card B : ℂ)⁻¹ * ∑ y : A, if (y : Γ)⁻¹ * a * y ∈ B then 1 else 0 := by
    intro a
    have h1 : ∑ y : A, (if (π y)⁻¹ * π a * π y ∈ H then (1 : ℂ) else 0) =
        (Nat.card π.ker : ℂ) * ∑ z, if z⁻¹ * π a * z ∈ H then 1 else 0 :=
      hK (fun z => if z⁻¹ * π a * z ∈ H then 1 else 0)
    have h2 : ∀ y : A, ((y : Γ)⁻¹ * a * y ∈ B) ↔ (π y)⁻¹ * π a * π y ∈ H := by
      intro y
      have := hB (y⁻¹ * a * y)
      simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] using this
    simp only [h2]
    rw [h1, complex_card_eq_of_subgroup_lem_6, h_step_21567]
    field_simp
  have hx : ∀ x : Γ, (if h : x⁻¹ * g * x ∈ A then subgroup_complex_aux H (fun _ => 1) (π ⟨_, h⟩) else 0) =
      (Nat.card B : ℂ)⁻¹ * ∑ y : A, if (x * y)⁻¹ * g * (x * y) ∈ B then 1 else 0 := by
    intro x
    split_ifs with h
    · rw [aux_sym_7472]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have e : (x * y)⁻¹ * g * (x * y) = (y : Γ)⁻¹ * (x⁻¹ * g * x) * y := by group
      rw [e]
    · symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 fun hy => absurd ?_ h)
      have e : x⁻¹ * g * x = (y : Γ) * ((x * y)⁻¹ * g * (x * y)) * (y : Γ)⁻¹ := by group
      rw [e]
      exact A.mul_mem (A.mul_mem y.2 (hBA hy)) (A.inv_mem y.2)
  have hy : ∀ y : A, ∑ x : Γ, (if (x * y)⁻¹ * g * (x * y) ∈ B then (1 : ℂ) else 0) =
      ∑ x : Γ, if x⁻¹ * g * x ∈ B then 1 else 0 :=
    fun y => Equiv.sum_comp (Equiv.mulRight (y : Γ)) (fun x => if x⁻¹ * g * x ∈ B then (1 : ℂ) else 0)
  rw [complex_card_eq_of_subgroup_lem A, complex_card_eq_of_subgroup_lem_6 B]
  calc (Nat.card A : ℂ)⁻¹ *
        ∑ x : Γ, (if h : x⁻¹ * g * x ∈ A then subgroup_complex_aux H (fun _ => 1) (π ⟨_, h⟩) else 0)
      = (Nat.card A : ℂ)⁻¹ * ((Nat.card B : ℂ)⁻¹ *
          ∑ y : A, ∑ x : Γ, if (x * y)⁻¹ * g * (x * y) ∈ B then 1 else 0) := by
        rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, Finset.sum_comm]
    _ = (Nat.card B : ℂ)⁻¹ * ∑ x : Γ, if x⁻¹ * g * x ∈ B then 1 else 0 := by
        rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card]
        field_simp

theorem trace_linear_map_eq_lem_11 {G X : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    (g : G) : LinearMap.trace ℂ (MonoidAlgebra ℂ X) (Representation.ofMulAction ℂ G X g) =
      ∑ x : X, if g • x = x then 1 else 0 := by
  have h : Representation.ofMulAction ℂ G X g =
      (MonoidAlgebra.coeffLinearEquiv ℂ : MonoidAlgebra ℂ X ≃ₗ[ℂ] (X →₀ ℂ)).symm.conj
        (Finsupp.lmapDomain ℂ ℂ (g • ·)) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm]
    rfl
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℂ Finsupp.basisSingleOne,
    Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [LinearMap.toMatrix_apply, Finsupp.single_apply]

theorem trace_linear_map_eq_of_subgroup_lem {G : Type} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    LinearMap.trace ℂ _ (Representation.ofMulAction ℂ G (G ⧸ H) g) = subgroup_complex_aux H (fun _ => 1) g := by
  have h_step_8519 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have key : ∀ y : G, (g • (y : G ⧸ H) = y) ↔ y⁻¹ * g * y ∈ H := by
    intro y
    rw [show g • (y : G ⧸ H) = ((g * y : G) : G ⧸ H) from rfl, QuotientGroup.eq, ← H.inv_mem_iff]
    have e : ((g * y)⁻¹ * y)⁻¹ = y⁻¹ * g * y := by group
    rw [e]
  have h1 : ∑ y : G, (if g • (y : G ⧸ H) = y then (1 : ℂ) else 0) =
      (Nat.card H : ℂ) * ∑ c : G ⧸ H, if g • c = c then 1 else 0 :=
    complex_card_eq_lem (fun y : G => (y : G ⧸ H)) (subgroupDef_23 H) (fun c => if g • c = c then 1 else 0)
  simp only [key] at h1
  rw [trace_linear_map_eq_lem_11, complex_card_eq_of_subgroup_lem_6, h1, inv_mul_cancel_left₀ h_step_8519]

theorem finrank_complex_eq_of_subgroup_lem {G : Type} [Group G] [Fintype G] (H : Subgroup G) :
    Module.finrank ℂ (Representation.ofMulAction ℂ G (G ⧸ H)).invariants = 1 := by
  obtain ⟨v0, hc⟩ : ∃ v0 : MonoidAlgebra ℂ (G ⧸ H), ∀ c, v0.coeff c = 1 :=
    ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun _ => 1), fun c => by
      simp⟩
  have h_step_26873 : (Representation.ofMulAction ℂ G (G ⧸ H)).invariants = ℂ ∙ v0 := by
    ext f
    rw [Representation.mem_invariants, Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨f.coeff ((1 : G) : G ⧸ H), MonoidAlgebra.coeff_injective ?_⟩
      ext c
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
      have h := congrArg (fun v => MonoidAlgebra.coeff v ((1 : G) : G ⧸ H)) (hf y⁻¹)
      have e : y • ((1 : G) : G ⧸ H) = (y : G ⧸ H) := by
        rw [show y • ((1 : G) : G ⧸ H) = ((y * 1 : G) : G ⧸ H) from rfl, mul_one]
      simp only [Representation.coeff_ofMulAction, inv_inv, e] at h
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hc, smul_eq_mul, mul_one, ← h]
    · rintro ⟨a, rfl⟩ g
      rw [map_smul]
      congr 1
      apply MonoidAlgebra.coeff_injective
      ext c
      rw [Representation.coeff_ofMulAction, hc, hc]
  rw [h_step_26873]
  refine finrank_span_singleton fun h => ?_
  have := hc ((1 : G) : G ⧸ H)
  simp [h] at this

section Restrict

variable {K L N : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field N]
  [NumberField N] [Algebra K L] [Algebra K N] [Algebra L N] [IsScalarTower K L N] [IsGalois K L]
  [IsGalois K N]

variable (L N) in
def algHomDef_86 : algHomSubgroupDef_2 K N →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp auxDef_8459

omit [NumberField K] [IsGalois K N] in
theorem aux_surjective_lem_9 : Function.Surjective (auxDef_8459 (K := K) (L := N)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ N) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

omit [NumberField L] in
theorem aux_surjective_lem_38 : Function.Surjective (algHomDef_86 (K := K) L N) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) N g
  obtain ⟨h, rfl⟩ := aux_surjective_lem_9 (K := K) (N := N) σ
  exact ⟨h, rfl⟩

end Restrict

end

end aux_sym_10207.AuxNs5906.GaloisIntermediateFieldNs17

namespace aux_sym_10207.AuxNs5906

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem galois_finrank_of_intermediate_field_lem [IsGalois K L] (M : IntermediateField K L) (Z : ℂ → ℂ)
    (aux_sym_5944 : Differentiable ℂ Z) (h_step_8169 : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta M s) :
    algHomComplexDerivDef (complexDef_448 (Representation.ofMulAction ℂ (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)))
      (Module.finrank ℂ (Representation.ofMulAction ℂ (L ≃ₐ[K] L)
        ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)).invariants) Z := by
  classical
  rw [GaloisIntermediateFieldNs17.finrank_complex_eq_of_subgroup_lem]
  refine ⟨aux_sym_5944, fun s hs => ?_⟩
  obtain ⟨N, _, _, _, _, _, _, _⟩ := AuxNs1394.aux_lem_2917 K L
  haveI : IsScalarTower ℚ M N := by
    first
    | infer_instance
    | exact IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : IsGalois M N := IsGalois.tower_top_of_isGalois ℚ M N
  have hBA : algHomSubgroupDef_2 M N ≤ algHomSubgroupDef_2 K N := by
    intro σ hσ
    show ∀ k : K, σ (algebraMap K N k) = algebraMap K N k
    intro k
    have h : σ (algebraMap M N ⟨algebraMap K L k, M.algebraMap_mem k⟩) =
        algebraMap M N ⟨algebraMap K L k, M.algebraMap_mem k⟩ := hσ _
    rw [IsScalarTower.algebraMap_apply K L N]
    exact h
  have hB : ∀ a : algHomSubgroupDef_2 K N, (a : Gal(N/ℚ)) ∈ algHomSubgroupDef_2 M N ↔
      GaloisIntermediateFieldNs17.algHomDef_86 L N a ∈ M.fixingSubgroup := by
    intro a
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      apply (algebraMap L N).injective
      have h' : (a : Gal(N/ℚ)) (algebraMap M N ⟨x, hx⟩) = algebraMap M N ⟨x, hx⟩ := h _
      exact (AlgEquiv.restrictNormal_commutes (algHomDef_183 a) L x).trans h'
    · intro h
      show ∀ x : M, (a : Gal(N/ℚ)) (algebraMap M N x) = algebraMap M N x
      intro x
      have := congrArg (algebraMap L N) (h x x.2)
      exact (AlgEquiv.restrictNormal_commutes (algHomDef_183 a) L x).symm.trans this
  have hchar : algHomComplexDef_18 N (Representation.ofMulAction ℂ (L ≃ₐ[K] L)
      ((L ≃ₐ[K] L) ⧸ M.fixingSubgroup)) = subgroup_complex_aux (algHomSubgroupDef_2 M N) (fun _ => 1) := by
    funext g
    unfold algHomComplexDef_18
    refine Eq.trans ?_ (GaloisIntermediateFieldNs17.eq_of_subgroup_lem_5 M.fixingSubgroup
      (GaloisIntermediateFieldNs17.algHomDef_86 L N) GaloisIntermediateFieldNs17.aux_surjective_lem_38 hBA hB g)
    congr 1
    funext a
    exact GaloisIntermediateFieldNs17.trace_linear_map_eq_of_subgroup_lem _ _
  rw [h_step_8169 s hs, eq_of_galois_number_field_lem_8 (M := N) _ hs, hchar, pow_one, mul_comm (s - 1)]
  congr 1
  rw [← AuxNs135.complex_exp_eq_of_galois_lem (K := M) (L := N) hs,
    ← AuxNs135.eq_of_galois_complex_lem (M := N) (K := M) (fun _ => (1 : ℂ)) hs]
  rfl

end

end aux_sym_10207.AuxNs5906
