module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs6
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802.IntermediateFieldNumberFieldNs20
open NumberField MvPolynomial
variable (S : AuxNs1802) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem of_alg_hom_lem_196 {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra S.k L₁] [Algebra S.k L₂]
    (f : L₁ →ₐ[S.k] L₂) {o x} (ho : S.ω.auxDef_5983 o x) : S.ω.auxDef_5983 o fun l => f (x l) :=
  ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [← MvPolynomial.comp_aeval_apply, ho.2.2 i, map_zero]⟩

private theorem eq_of_derivation_lem_296 (D : Derivation S.E K K) {P : S.G.AuxStruct13 K} {o x} (hx : P.AuxNs346 x)
    (ho : S.ω.auxDef_5983 o x) (a : Fin S.ω.g) : S.derivationDef_128 D P a = ∑ l, aeval x (S.ω.c a o l) * D (x l) := by
  rw [AuxNs1802.derivationDef_128, AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ hx ho]
  rfl

private def derivationLinearMapRingHomDef_11 (P : S.G.AuxStruct13 K) : Derivation S.E K K →ₗ[K] (Fin S.ω.g → K) where
  toFun D := S.derivationDef_128 D P
  map_add' D D' := by
    funext a
    have h := P.aux_lem_15570 S.homogeneous
    simp only [Pi.add_apply, eq_of_derivation_lem_296 S _ h.2 h.1, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by
    funext a
    have h := P.aux_lem_15570 S.homogeneous
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, eq_of_derivation_lem_296 S _ h.2 h.1, Derivation.smul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

private theorem eq_of_derivation_lem_164 (P : S.G.AuxStruct13 K) (D : Derivation S.E K K) :
    derivationLinearMapRingHomDef_11 S P D = S.derivationDef_128 D P := rfl

theorem eq_zero_of_derivation_lem_93 (D : Derivation S.E K K) (c : S.G.AuxStruct13 S.E) : S.derivationDef_128 D (S.const K c) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous c
  have hx' := AuxNs3590.AuxNs4382.aux_lem_17408 S.G S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  funext a
  rw [show S.const K c = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c from rfl,
    eq_of_derivation_lem_296 S D (AuxNs3590.AuxNs4382.aux_lem_17408 S.G S.homogeneous _ hx) (of_alg_hom_lem_196 S _ ho)]
  simp

private theorem derivation_eq_of_alg_hom_lem_3 (f : K →ₐ[S.E] L) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E L L, ∀ t, D' (f t) = f (D t) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  letI : Algebra K L := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨D', hD'⟩ := IntermediateFieldDerivationNs38.aux_lem_544 (C := K) (K := L) ((Algebra.linearMap K L).compDer D)
  exact ⟨D', fun t => hD' t⟩

private theorem eq_of_derivation_alg_hom_lem_16 (f : K →ₐ[S.E] L) (D : Derivation S.E K K) (D' : Derivation S.E L L)
    (h : ∀ t, D' (f t) = f (D t)) (P : S.G.AuxStruct13 K) (a : Fin S.ω.g) :
    S.derivationDef_128 D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) a = f (S.derivationDef_128 D P a) :=
  AuxNs3590.AuxNs4382.aux_lem_3786 S.G S.homogeneous (f.restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) h P

theorem derivation_submodule_iff_of_alg_hom_lem (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.AuxStruct13 K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.derivationDef_128 D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.derivationDef_128 D (P i) a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose o x ho hx using fun i => AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (P i)
  have h_step_51977 : ∀ (D' : Derivation S.E L L) i a,
      S.derivationDef_128 D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) a =
        ∑ l, f (aeval (x i) (S.ω.c a (o i) l)) * D' (f (x i l)) := by
    intro D' i a
    rw [eq_of_derivation_lem_296 S D' (AuxNs3590.AuxNs4382.aux_lem_17408 S.G S.homogeneous _ (hx i))
      (of_alg_hom_lem_196 S (f.restrictScalars S.k) (ho i))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← MvPolynomial.comp_aeval_apply]
    rfl
  have h_step_48668 : ∀ (D : Derivation S.E K K) i a,
      f (S.derivationDef_128 D (P i) a) = ∑ l, f (aeval (x i) (S.ω.c a (o i) l)) * f (D (x i l)) := by
    intro D i a
    rw [eq_of_derivation_lem_296 S D (hx i) (ho i), map_sum]
    simp only [map_mul]
  constructor
  · rintro ⟨D', hD'⟩
    obtain rfl : v = fun i => S.derivationDef_128 D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) :=
      funext fun i => (hD' i).symm
    haveI : FaithfulSMul S.E K := (faithfulSMul_iff_algebraMap_injective S.E K).2 (algebraMap S.E K).injective
    letI : Algebra K L := f.toRingHom.toAlgebra
    haveI : IsScalarTower S.E K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    set ξ : n × Fin (S.r + 1) → K := fun q => x q.1 q.2 with hξ
    obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid S.E K).exists_isBasis (Set.range ξ)
      (by rw [AlgebraicIndependent.matroid_e]; exact Set.subset_univ _)
    obtain ⟨hind, hBt, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hB
    haveI : Fintype B := ((Set.finite_range ξ).subset hBt).fintype
    choose aux_sym_4528 h_step_46571 using fun b : B => IntermediateFieldDerivationNs38.derivation_eq_lem (C := K) (K := K) hind
      (fun b' : B => if b' = b then (1 : K) else 0)
    have h_step_2030 : ∀ i l, D' (f (x i l)) = ∑ b : B, D' (f b) * f (aux_sym_4528 b (x i l)) := by
      let Δ : Derivation S.E K L :=
        D'.compAlgebraMap K - ∑ b : B, D' (f b) • (Algebra.linearMap K L).compDer (aux_sym_4528 b)
      intro i l
      have h0 : Δ (x i l) = 0 := by
        refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 Δ (S := B) (fun s hs => ?_)
          ((IntermediateField.isAlgebraic_adjoin_iff).2 (halg _ ⟨(i, l), rfl⟩))
        have hs' : ∀ b : B, aux_sym_4528 b s = if (⟨s, hs⟩ : B) = b then 1 else 0 := fun b => h_step_46571 b ⟨s, hs⟩
        simp [Δ, Derivation.compAlgebraMap_apply, hs', RingHom.algebraMap_toAlgebra]
      simpa [Δ, Derivation.compAlgebraMap_apply, sub_eq_zero, RingHom.algebraMap_toAlgebra] using h0
    have hsum : (fun i => S.derivationDef_128 D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i))) =
        ∑ b : B, D' (f b) • fun i a => f (S.derivationDef_128 (aux_sym_4528 b) (P i) a) := by
      funext i a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_51977, h_step_48668, h_step_2030, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨aux_sym_4528 b, rfl⟩)
  · intro aux_sym_6589
    induction aux_sym_6589 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨D, rfl⟩ := hw
      obtain ⟨D', hD'⟩ := derivation_eq_of_alg_hom_lem_3 S f D
      exact ⟨D', fun i => funext fun a => eq_of_derivation_alg_hom_lem_16 S f D D' hD' (P i) a⟩
    | zero =>
      refine ⟨0, fun i => funext fun a => ?_⟩
      simp [h_step_51977]
    | add w w' _ _ hw hw' =>
      obtain ⟨D₁, h₁⟩ := hw
      obtain ⟨D₂, h₂⟩ := hw'
      refine ⟨D₁ + D₂, fun i => funext fun a => ?_⟩
      rw [Pi.add_apply, Pi.add_apply, ← h₁, ← h₂]
      simp only [h_step_51977, Pi.add_apply, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
    | smul c w _ hw =>
      obtain ⟨D₁, h₁⟩ := hw
      refine ⟨c • D₁, fun i => funext fun a => ?_⟩
      rw [Pi.smul_apply, Pi.smul_apply, ← h₁]
      simp only [h_step_51977, Pi.smul_apply, smul_eq_mul, Derivation.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring

theorem derivation_alg_hom_iff_lem_2 (f : K →ₐ[S.E] L) (P : S.G.AuxStruct13 K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.derivationDef_128 D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a) := by
  classical
  constructor
  · rintro ⟨D', hD'⟩
    have hmem := (derivation_submodule_iff_of_alg_hom_lem S f (n := Unit) (fun _ => P) (fun _ a => algebraMap S.E L (v a))).1
      ⟨D', fun _ => hD'⟩
    obtain ⟨m, e, σ, he, -, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range (derivationLinearMapRingHomDef_11 S P))
    have aux_sym_8526 : ∀ z ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) (_ : Unit) a => f (S.derivationDef_128 D P a)),
        z () = ∑ s, z () (σ s) • fun a => f (e s a) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨D, rfl⟩ := hz
        funext a
        have ha := congrFun (aux_sym_2720 _ (LinearMap.mem_range_self (derivationLinearMapRingHomDef_11 S P) D)) a
        simp only [eq_of_derivation_lem_164, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha, map_sum]
        simp only [map_mul]
      | zero => simp
      | add z z' _ _ hz hz' =>
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hz hz'
      | smul c z _ hz =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        exact congrArg (c • ·) hz
    obtain ⟨D, hD⟩ : (∑ s, algebraMap S.E K (v (σ s)) • e s) ∈ LinearMap.range (derivationLinearMapRingHomDef_11 S P) :=
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (he s)
    refine ⟨D, ?_⟩
    rw [← eq_of_derivation_lem_164, hD]
    funext a
    refine f.toRingHom.injective ?_
    have ha := congrFun (aux_sym_8526 _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
    change f _ = f _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, AlgHom.commutes]
    exact ha.symm
  · rintro ⟨D, hD⟩
    obtain ⟨D', hD'⟩ := derivation_eq_of_alg_hom_lem_3 S f D
    refine ⟨D', funext fun a => ?_⟩
    rw [eq_of_derivation_alg_hom_lem_16 S f D D' hD' P a, hD]
    exact f.commutes (v a)

theorem submodule_lin_indep_iff_lem (P : S.G.AuxStruct13 K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  classical
  let N : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [← eq_of_derivation_lem_164, map_add, eq_of_derivation_lem_164, eq_of_derivation_lem_164, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by
        rw [← eq_of_derivation_lem_164, map_zero]
        funext a
        simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E K c • D, ?_⟩
        rw [← eq_of_derivation_lem_164, map_smul, eq_of_derivation_lem_164, hD]
        funext a
        simp }
  obtain ⟨m, e, σ, he, hδ, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 N
  let lam : Fin S.ω.g → Fin S.ω.g → S.E := fun i a =>
    (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0
  have hframe : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
    intro M _ _ v
    have aux_sym_6910 : ∀ i, ∑ a, lam i a • v a = v i - ∑ s, e s i • v (σ s) := by
      intro i
      simp only [lam, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [aux_sym_6910, sub_eq_zero]
    constructor
    · intro h
      have aux_sym_6589 : v = ∑ s, v (σ s) • fun a => algebraMap S.E M (e s a) := by
        funext a
        rw [h a]
        simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
      rw [aux_sym_6589]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro aux_sym_6589
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 aux_sym_6589
      have hc : ∀ s', (∑ s, c s • fun a => algebraMap S.E M (e s a)) (σ s') = c s' := by
        intro s'
        simp [Finset.sum_apply, hδ]
      intro a
      simp only [hc]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
  refine ⟨m, S.ω.g, e, lam, ?_, fun v => ?_, hframe⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, hδ] using this
  · change v ∈ N ↔ _
    constructor
    · intro aux_sym_6589
      rw [aux_sym_2720 v aux_sym_6589]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro aux_sym_6589
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact he s)) aux_sym_6589

end AuxNs3019.AuxNs3294.AuxNs1802.IntermediateFieldNumberFieldNs20
