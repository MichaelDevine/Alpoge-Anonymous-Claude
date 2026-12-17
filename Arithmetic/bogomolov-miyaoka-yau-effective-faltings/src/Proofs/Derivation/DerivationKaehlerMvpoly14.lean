module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly72
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe15

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802)

private theorem of_alg_hom_lem_105 {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

private theorem sum_eq_lem_424 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_step_53604 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_step_53604 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_step_53604 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_step_53604 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_step_53604 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v aux_sym_6589 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at aux_sym_6589
    rw [LinearMap.mem_ker, hK]
    exact h v aux_sym_6589
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem eq_of_derivation_lem_124 (D : Derivation S.E K K) (A B : S.G.AuxStruct13 K) :
    S.derivationDef_128 D (A - B) = S.derivationDef_128 D A - S.derivationDef_128 D B := by
  funext a
  simp [AuxNs1802.derivationDef_128, map_sub]

private theorem of_derivation_alg_hom_lem_2 {p : ℕ} {P : S.G.AuxStruct13 K} {δ : S.G.AuxStruct13 L} (lam : Fin p → Fin S.ω.g → S.E)
    (hc : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.derivationDef_128 D P = fun b => algebraMap S.E K (v b))
    (h : ∀ (D : Derivation S.E L L) i, ∑ b, lam i b • S.derivationDef_128 D δ b = 0) : S.AuxNs5559 P δ := by
  intro h_step_53604 h_step_4369 D
  obtain ⟨c, hcb⟩ := sum_eq_lem_424 lam h_step_53604 fun v aux_sym_6589 => h_step_4369 v ((hc v).1 aux_sym_6589)
  calc ∑ b, h_step_53604 b • S.derivationDef_128 D δ b = ∑ b, ∑ i, c i • (lam i b • S.derivationDef_128 D δ b) := by
        simp [hcb, Finset.sum_smul, mul_smul]
    _ = ∑ i, c i • ∑ b, lam i b • S.derivationDef_128 D δ b := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum]
    _ = 0 := by simp [h D]

private theorem iff_of_alg_hom_lem_12 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.AuxStruct13 K₀) (δ : S.G.AuxStruct13 L) :
    S.AuxNs5559 (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) δ ↔ S.AuxNs5559 P₀ δ := by
  simp only [AuxNs1802.AuxNs5559, S.derivation_alg_hom_iff_lem_2]

private theorem eq_of_alg_hom_lem_203 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.AuxStruct13 K₀) :
    S.aux_sym_9847 (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) = S.aux_sym_9847 P₀ := by
  rw [AuxNs1802.aux_sym_9847, AuxNs1802.aux_sym_9847, S.eq_of_alg_hom_lem_17]

private theorem aux_lem_6022 {C : Type} [Field C] [Algebra S.E C] [Algebra C K] [Algebra C L]
    [IsScalarTower S.E C K] [IsScalarTower S.E C L] {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 L} (h : P.AuxNs3351 C p) :
    P.AuxNs3351 S.E p := by
  intro q e hq h0
  have := h (map (algebraMap S.E C) q) e (hq.map _) (by rw [aeval_map_algebraMap]; exact h0)
  rwa [aeval_map_algebraMap] at this

private theorem aux_mem_lem_439 {P : S.G.AuxStruct13 K} (h : P.AuxNs3351 S.E (0 : S.G.AuxStruct13 L)) :
    (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 P := by
  have h0 : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 (0 : S.G.AuxStruct13 L) := by
    have := S.eq_of_alg_hom_lem_17 (Algebra.ofId S.E L) (0 : S.G.AuxStruct13 S.E)
    rw [map_zero] at this
    rw [this]
    exact fun _ _ _ h => h
  exact AuxNs3590.AuxStruct13.AuxNs3351.trans h h0

private theorem sum_eq_of_derivation_alg_hom_lem_4 {K₂ : Type} [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]
    (f : K →ₐ[S.E] K₂) (P : S.G.AuxStruct13 K) (c : Fin S.ω.g → S.E) {n : ℕ} (a y : Fin n → K)
    (h : ∀ D : Derivation S.E K K, ∑ b, c b • S.derivationDef_128 D P b = ∑ j, a j * D (y j)) (D' : Derivation S.E K₂ K₂) :
    ∑ b, c b • S.derivationDef_128 D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b = ∑ j, f (a j) * D' (f (y j)) := by
  obtain ⟨o, x, ho, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous P
  have hfo : S.ω.auxDef_5983 o fun l => (f.restrictScalars S.k) (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, ho.2.2 j, map_zero]⟩
  have aux_sym_6589 : ∀ (D : Derivation S.E K K) b, S.derivationDef_128 D P b = ∑ l, aeval x (S.ω.c b o l) * D (x l) := by
    intro D b
    rw [AuxNs1802.derivationDef_128, S.G.aux_lem_11449 S.homogeneous b _ hx ho]
    simp [AuxNs3590.aux_sym_42]
  have hv' : ∀ b, S.derivationDef_128 D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b =
      ∑ l, f (aeval x (S.ω.c b o l)) * D' (f (x l)) := by
    intro b
    rw [AuxNs1802.derivationDef_128, S.G.aux_lem_11449 S.homogeneous b _ (S.G.aux_lem_17408 S.homogeneous _ hx) hfo]
    simp only [AuxNs3590.aux_sym_42, Derivation.restrictScalars_apply, AlgHom.restrictScalars_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (aeval fun l => f (x l)) (S.ω.c b o l) = f (aeval x (S.ω.c b o l)) from
      AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (f.restrictScalars S.k) x _]
  let d := KaehlerDifferential.D S.E K
  let w : KaehlerDifferential S.E K :=
    ∑ b, algebraMap S.E K (c b) • ∑ l, aeval x (S.ω.c b o l) • d (x l) - ∑ j, a j • d (y j)
  have hw : w = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun φ => ?_
    have hφ : ∀ z, (φ.compDer d) z = φ (d z) := fun z => rfl
    have := h (φ.compDer d)
    simp only [aux_sym_6589, hφ, Algebra.smul_def] at this
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    linear_combination this
  letI : Algebra K K₂ := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K K₂ := .of_algebraMap_eq fun z => (f.commutes z).symm
  let D'' : Derivation S.E K K₂ := D'.compAlgebraMap K
  have h_step_24322 : ∀ z, D'' z = D' (f z) := fun z => rfl
  have h0 := congrArg D''.liftKaehlerDifferential hw
  simp only [w, d, map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Algebra.smul_def, h_step_24322, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] at h0
  simp only [hv', Algebra.smul_def]
  linear_combination h0

theorem AuxNs5504.le_of_derivation_alg_hom_lem_22 (hsub : AuxNs4813) (aux_sym_8854 : AuxNs4208) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.AuxNs5504 g θ P o ξ C) (t : Fin Γ.p → Fin Γ.a → C)
    (ht : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivationDef_128 D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)))
    {Q : S.G.AuxStruct13 C} {η : Fin (S.r + 1) → C} (hη : S.ω.auxDef_5983 o η) (hQ : Q.AuxNs346 η)
    (hspec : AuxNs2546 C ξ η) :
    ∃ H : AddSubgroup (S.G.AuxStruct13 S.E),
      S.aux_sym_2671 (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) = H ∧ H ≤ S.aux_sym_9847 P := by
  classical
  set h_step_24671 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q
  set δ := P - h_step_24671 with hδ
  haveI : IsAlgClosed C := of_alg_hom_lem_105 _ Γ.closure
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.aux_lem_2460 P
  have hstab : S.aux_sym_9847 P = S.aux_sym_9847 P₀ := by rw [← hP₀]; exact S.eq_of_alg_hom_lem_203 _ _
  have h_step_14026 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (δ' : S.G.AuxStruct13 L), S.AuxNs5559 P δ' ↔ S.AuxNs5559 P₀ δ' := fun δ' => by
    rw [← hP₀]; exact S.iff_of_alg_hom_lem_12 _ _ _
  have hPQ : P.AuxNs3351 C h_step_24671 := by
    refine (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 Γ.aux_sym_10975 (S.G.aux_lem_17408 S.homogeneous _ hQ) Γ.aux_sym_9201.2.1
      (show algebraMap C Ω (η o) = 1 by rw [hη.2.1, map_one])).2 fun q hq => ?_
    change aeval (algebraMap C Ω ∘ η) q = 0
    rw [MvPolynomial.aeval_algebraMap_apply, hspec q hq, map_zero]
  have h_step_40482 : P.AuxNs3351 C P := fun _ _ _ h => h
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.E C Ω Ω
  letI : Algebra S.k K₂ := ((algebraMap S.E K₂).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₂ := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k C K₂ := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E C x, ← IsScalarTower.algebraMap_apply S.E C K₂]
    rfl
  set δ' := S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P
    with aux_sym_5513
  have h_step_7822 : S.AuxNs5559 P δ' := by
    refine S.of_derivation_alg_hom_lem_2 Γ.lam (fun v => Γ.constant v) fun D j => ?_
    have e1 := S.sum_eq_of_derivation_alg_hom_lem_4 (i.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    have e2 := S.sum_eq_of_derivation_alg_hom_lem_4 (i'.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    simp only [AlgHom.restrictScalars_apply, AlgHom.commutes] at e1 e2
    rw [aux_sym_5513, eq_of_derivation_lem_124]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    erw [e1, e2]
    exact sub_self _
  have aux_sym_6898 : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 δ' := by
    have := S.G.of_alg_hom_lem_202 S.homogeneous i i' hi h_step_40482 h_step_40482
    rw [sub_self] at this
    exact S.aux_mem_lem_439 (S.aux_lem_6022 this)
  have h_step_49836 : δ'.AuxNs3351 S.E δ := S.aux_lem_6022 (S.G.of_alg_hom_lem_202 S.homogeneous i i' hi h_step_40482 hPQ)
  have h_step_28353 : S.aux_sym_2671 δ' ⊆ S.aux_sym_9847 P := fun c hc => by
    have := hsub S K₀ K₂ P₀ δ' hgen ((h_step_14026 δ').1 h_step_7822) c hc 0 aux_sym_6898
    rwa [sub_zero, ← hstab] at this
  have aux_sym_446 : S.mvpolyAevalDef_87 (S.aux_sym_9847 P) δ := by
    have := (S.aux_iff_lem_537 δ' δ).2 h_step_49836
    exact fun q e hq h0 => this q e hq fun p hp => h0 p (h_step_28353 hp)
  have h_step_30425 : S.AuxNs5559 P δ := (h_step_14026 δ).2 (aux_sym_8854 S K₀ Ω P₀ δ hgen (hstab ▸ aux_sym_446))
  have h_step_26127 : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 δ := by
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω)) := by
      have : Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω) =
          (Algebra.TensorProduct.rid C C Ω).toAlgHom :=
        Algebra.TensorProduct.ext' fun a b => by simp [Algebra.smul_def, mul_comm]
      rw [this]
      exact (Algebra.TensorProduct.rid C C Ω).injective
    have h_step_2166 : Q.AuxNs3351 C h_step_24671 := AuxNs4813.aux_lem_19632 S.G S.homogeneous (fun _ _ _ h => h)
    have := S.G.of_alg_hom_lem_202 S.homogeneous (AlgHom.id C Ω) (Algebra.ofId C Ω) hinj hPQ h_step_2166
    have e1 : S.G.map S.homogeneous ((AlgHom.id C Ω).restrictScalars S.k) P = P :=
      AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 P)) (AuxNs3590.AuxStruct13.aux_lem_21389 P)
    have e2 : S.G.map S.homogeneous ((Algebra.ofId C Ω).restrictScalars S.k) Q = h_step_24671 := rfl
    rw [e1, e2, sub_self] at this
    exact S.aux_mem_lem_439 (S.aux_lem_6022 this)
  have h_step_28416 : S.aux_sym_2671 δ ⊆ S.aux_sym_9847 P := fun c hc => by
    have := hsub S K₀ Ω P₀ δ hgen ((h_step_14026 δ).1 h_step_30425) c hc 0 h_step_26127
    rwa [sub_zero, ← hstab] at this
  have h_step_18251 : S.AuxNs5559 δ δ := by
    intro h_step_53604 h_step_4369 D
    refine h_step_30425 h_step_53604 (fun v aux_sym_6589 => h_step_4369 v ?_) D
    obtain ⟨D₀, h_step_19176⟩ := aux_sym_6589
    have hu : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := (Γ.kernel D₀).2 fun i => by
      rw [h_step_19176]
      have := ((Γ.constant v).2 ⟨D₀, h_step_19176⟩) i
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, this, map_zero]
    have hC : ∀ x : C, D₀ (algebraMap C Ω x) = 0 := fun x =>
      IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D₀.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure _).1 ⟨x, rfl⟩)
    have h_step_17208 : S.derivationDef_128 D₀ h_step_24671 = 0 := by
      funext a
      have := S.G.aux_lem_3786 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a
        (((0 : Derivation S.E C C)).restrictScalars S.k) (D₀.restrictScalars S.k) (fun x => by simpa using hC x) Q
      simp only [AuxNs1802.derivationDef_128, Pi.zero_apply]
      rw [this]
      have h_step_44196 := congrFun (AuxNs4208.aux_eq_zero_lem_1737 S Q) a
      simp only [AuxNs1802.derivationDef_128, Pi.zero_apply] at h_step_44196
      rw [h_step_44196, map_zero]
    refine ⟨D₀, ?_⟩
    rw [hδ, eq_of_derivation_lem_124, h_step_19176, h_step_17208, sub_zero]
  obtain ⟨K₁, δ₀, h_step_6172, hδ₀⟩ := S.aux_lem_2460 δ
  have h_step_28982 : ∀ c ∈ S.aux_sym_2671 δ, c ∈ S.aux_sym_9847 δ := fun c hc => by
    have hA : S.AuxNs5559 δ₀ δ := (S.iff_of_alg_hom_lem_12 K₁.val δ₀ δ).1 (by rw [hδ₀]; exact h_step_18251)
    have := hsub S K₁ Ω δ₀ δ h_step_6172 hA c hc 0 h_step_26127
    rwa [sub_zero, ← S.eq_of_alg_hom_lem_203 K₁.val δ₀, hδ₀] at this
  have hmem : ∀ c, c ∈ S.aux_sym_9847 δ → c ∈ S.aux_sym_2671 δ := fun c hc => by
    have := (S.aux_iff_lem_1318 δ c).1 hc 0 h_step_26127
    rwa [zero_add] at this
  exact ⟨S.aux_sym_9847 δ, Set.ext fun c => ⟨h_step_28982 c, hmem c⟩, fun c hc => h_step_28416 (hmem c hc)⟩

end AuxNs3019.AuxNs3294.AuxNs1802
