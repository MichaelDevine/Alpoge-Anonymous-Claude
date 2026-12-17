module
public import Proofs.Measure.MeasureIntegralIntermediateField
public import Proofs.IntermediateField.IntermediateFieldKaehler
public import Proofs.Kaehler.KaehlerLinearMapAlgHom
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyEq2
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1508

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential TensorProduct

theorem aux_mem_lem_2585 {K : Type} [Field K] (O : ValuationSubring K) (S : Set K)
    (hS : S ⊆ O) (z : K) (h : IsIntegral (Algebra.adjoin ℤ S) z) : z ∈ O := by
  have hle : (Algebra.adjoin ℤ S).toSubring ≤ O.toSubring := by
    have : Algebra.adjoin ℤ S ≤ subalgebraOfSubring O.toSubring := Algebra.adjoin_le hS
    intro t ht
    exact this ht
  let φ : Algebra.adjoin ℤ S →+* O := Subring.inclusion hle
  obtain ⟨p, hp, hpz⟩ := h
  have hO : IsIntegral O z := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hO
  rw [← hy]
  exact y.2

theorem intermediate_field_alg_hom_lem_8 {L' L'' K K' K'' : Type} [Field L'] [Field L''] [Field K]
    [Field K'] [Field K''] [Algebra L' L''] [Algebra L' K'] [Algebra K K'] [Algebra L'' K'']
    [Algebra K' K''] [Algebra L' K''] [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']
    (h₁ : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤)
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap K' K'')) = ⊤) :
    IntermediateField.adjoin L'' (Set.range fun k : K => algebraMap K' K'' (algebraMap K K' k)) =
      ⊤ := by
  set T := IntermediateField.adjoin L'' (Set.range fun k : K => algebraMap K' K'' (algebraMap K K' k))
  have hle : IntermediateField.adjoin L' (Set.range (algebraMap K K')) ≤
      (T.restrictScalars L').comap (IsScalarTower.toAlgHom L' K' K'') := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact IntermediateField.subset_adjoin L'' _ ⟨k, rfl⟩
  rw [h₁] at hle
  rw [eq_top_iff, ← h₂, IntermediateField.adjoin_le_iff]
  rintro _ ⟨k', rfl⟩
  exact hle (IntermediateField.mem_top (x := k'))

theorem of_intermediate_field_lem_49 {L L'' K K'' : Type} [Field L] [Field L''] [Field K]
    [Field K''] [Algebra L K] [Algebra L L''] [Algebra L K''] [Algebra L'' K''] [Algebra K K'']
    [IsScalarTower L L'' K''] [IsScalarTower L K K''] {n : ℕ} (x : Fin n → K)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range x)) K)
    (htop : IntermediateField.adjoin L'' (Set.range (algebraMap K K'')) = ⊤) :
    Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range fun j => algebraMap K K'' (x j)))
      K'' := by
  set E := IntermediateField.adjoin L (Set.range x)
  set E'' := IntermediateField.adjoin L'' (Set.range fun j => algebraMap K K'' (x j))
  let ι : K →ₐ[L] K'' := IsScalarTower.toAlgHom L K K''
  have hE : E ≤ (E''.restrictScalars L).comap ι := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin L'' _ ⟨j, rfl⟩
  let φ : E →+* E'' :=
    { toFun := fun e => ⟨ι e, hE e.2⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hφ : ∀ e : E, algebraMap E'' K'' (φ e) = algebraMap K K'' (algebraMap E K e) := fun e => rfl
  have h_step_39219 : ∀ k : K, IsAlgebraic E'' (algebraMap K K'' k) := by
    intro k
    obtain ⟨p, hp0, hpk⟩ := hK.isAlgebraic k
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap E'' K'').comp φ = (algebraMap K K'').comp (algebraMap E K) :=
      RingHom.ext hφ
    rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpk, map_zero]
  let A : IntermediateField L'' K'' := (algebraicClosure E'' K'').restrictScalars L''
  have hA : IntermediateField.adjoin L'' (Set.range (algebraMap K K'')) ≤ A := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact (mem_algebraicClosure_iff).mpr (h_step_39219 k)
  rw [htop] at hA
  exact ⟨fun z => (mem_algebraicClosure_iff).mp (hA (IntermediateField.mem_top (x := z)))⟩

theorem intermediate_field_eq_of_mvpoly_alg_hom_lem_2 {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (auxDef_13540 hM ρ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem intermediate_field_eq_of_mvpoly_alg_hom_lem_3 {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) {L' K' : Type}
    [Field L'] [Field K'] [Algebra L' K'] [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'] [Algebra L L']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K']
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K')) = ⊤) :
    IntermediateField.adjoin L' (Set.range fun c =>
      algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c)) = ⊤ := by
  set T := IntermediateField.adjoin L' (Set.range fun c =>
      algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c))
  let ψ : intermediateFieldMvpolyAlgHomDef_5 hM ρ →ₐ[L] K' := IsScalarTower.toAlgHom L _ K'
  have hle : IntermediateField.adjoin L (Set.range (auxDef_13540 hM ρ)) ≤
      (T.restrictScalars L).comap ψ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
  rw [intermediate_field_eq_of_mvpoly_alg_hom_lem_2] at hle
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨k, rfl⟩
  exact hle (IntermediateField.mem_top (x := k))

theorem aux_eq_lem_744 {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (h : ρ (X (aux_sym_5276 hM)) ≠ 0) : auxDef_13540 hM ρ (aux_sym_5276 hM) = 1 :=
  Subtype.ext (div_self h)

theorem alg_hom_of_intermediate_field_lem {L K L' K' : Type} [Field L] [Field K]
    [Field L'] [Field K'] [Algebra L K] [Algebra L L'] [Algebra L K'] [Algebra L' K']
    [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K'] {g : ℕ} (x : Fin g → K)
    (hx : IsTranscendenceBasis L x)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) :
    IsTranscendenceBasis L' fun j => algebraMap K K' (x j) := by
  classical
  set x' : Fin g → K' := fun j => algebraMap K K' (x j) with hx'
  have hind : AlgebraicIndependent L' x' := by
    rw [algebraicIndependent_iff_injective_aeval]
    let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin g) L L'
    have h_step_2030 : ∀ z : L' ⊗[L] MvPolynomial (Fin g) L,
        MvPolynomial.aeval x' (e z) =
          Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
            (IsScalarTower.toAlgHom L L' K')
            (Algebra.TensorProduct.comm L L' K (LinearMap.lTensor L'
              (MvPolynomial.aeval x : MvPolynomial (Fin g) L →ₐ[L] K).toLinearMap z)) := by
      intro z
      induction z with
      | tmul l p =>
        simp only [e, MvPolynomial.algebraTensorAlgEquiv_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.productMap_apply_tmul,
          IsScalarTower.coe_toAlgHom', Algebra.smul_def]
        rw [map_mul, MvPolynomial.aeval_map_algebraMap, AlgHom.commutes, mul_comm]
        congr 1
        exact (MvPolynomial.comp_aeval_apply (f := x) (φ := IsScalarTower.toAlgHom L K K') p).symm
      | add a b ha hb => simp only [map_add, ha, hb]
    have h_step_36169 : Function.Injective (LinearMap.lTensor L'
        (MvPolynomial.aeval x : MvPolynomial (Fin g) L →ₐ[L] K).toLinearMap) :=
      Module.Flat.lTensor_preserves_injective_linearMap _
        (algebraicIndependent_iff_injective_aeval.mp hx.1)
    intro p q hpq
    apply e.symm.injective
    apply h_step_36169
    apply (Algebra.TensorProduct.comm L L' K).injective
    apply hinj
    rw [← h_step_2030, ← h_step_2030]
    simpa using hpq
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  set E' := IntermediateField.adjoin L' (Set.range x')
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  have h_step_10291 := hx.isAlgebraic
  set R₀ := Algebra.adjoin L (Set.range x)
  have hmem : ∀ r : R₀, algebraMap K K' (r : K) ∈ E' := by
    rintro ⟨r, hr⟩
    have h1 : (IsScalarTower.toAlgHom L K K') r ∈ R₀.map (IsScalarTower.toAlgHom L K K') :=
      Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    have h2 : Algebra.adjoin L (Set.range (⇑(IsScalarTower.toAlgHom L K K') ∘ x)) ≤
        (E'.restrictScalars L).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
    exact h2 h1
  let φ : R₀ →+* E' := RingHom.codRestrict
    ((algebraMap K K').comp (algebraMap R₀ K)) E' hmem
  have hφ : Function.Injective φ := by
    intro a b hab
    have := congrArg (fun t : E' => (t : K')) hab
    simp only [φ] at this
    exact Subtype.ext ((algebraMap K K').injective this)
  have h_step_39219 : ∀ k : K, IsAlgebraic E' (algebraMap K K' k) := by
    intro k
    obtain ⟨p, hp0, hpk⟩ := h_step_10291.isAlgebraic k
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap E' K').comp φ = (algebraMap K K').comp (algebraMap R₀ K) := by
      ext r; rfl
    rw [hc, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpk, map_zero]
  constructor
  intro z
  have hz : z ∈ (algebraicClosure E' K').restrictScalars L' := by
    have hle : IntermediateField.adjoin L' (Set.range (algebraMap K K')) ≤
        (algebraicClosure E' K').restrictScalars L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact mem_algebraicClosure_iff.mpr (h_step_39219 k)
    rw [htop] at hle
    exact hle IntermediateField.mem_top
  exact mem_algebraicClosure_iff.mp hz

theorem aux_eq_lem_11632 {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k]
    {n : ℕ} (u : Fin n → K) (hu : AlgebraicIndependent k u)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range u)) K) :
    ∃ b : Module.Basis (Fin n) K Ω[K⁄k], ∀ j, b j = D k K (u j) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (IntermediateField.adjoin k (Set.range u)) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k (Set.range u))).injective
  have hT : IsTranscendenceBasis k u :=
    hu.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp halg)
  have hS : intermediateFieldDef_77 k u := ⟨hT, inferInstance⟩
  obtain ⟨hli, aux_sym_2720⟩ := aux_lem_10977 aux_lem_1769
    aux_lem_26021 k K n u hS
  exact ⟨Module.Basis.mk hli (by rw [aux_sym_2720]), fun j => Module.Basis.mk_apply _ _ j⟩

theorem submodule_eq_lem_6 {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k]
    {n : ℕ} (x : Fin n → K)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) K) :
    Submodule.span K (Set.range fun j => D k K (x j)) = ⊤ := by
  set V := Submodule.span K (Set.range fun j => D k K (x j))
  set E := IntermediateField.adjoin k (Set.range x)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  let S : IntermediateField k K :=
    { carrier := {z | D k K z ∈ V}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
        exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact V.add_mem ha hb
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, Derivation.map_algebraMap]
        exact V.zero_mem
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv] at *
        exact V.smul_mem _ ha }
  have h_step_39188 : E ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  have key : ∀ e : E, D k K (algebraMap E K e) ∈ V := fun e => h_step_39188 e.2
  let φ := tensorKaehlerEquivOfFormallyEtale k E K
  have aux_sym_3753 : ∀ m : Ω[E⁄k], φ (1 ⊗ₜ m) ∈ V := by
    intro m
    have hm : m ∈ Submodule.span E (Set.range (D k E)) := by
      rw [span_range_derivation]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨e, rfl⟩ := hm
      rw [← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k E K e,
        LinearEquiv.apply_symm_apply]
      exact key e
    | zero => simp
    | add m m' _ _ h h' => rw [TensorProduct.tmul_add, map_add]; exact V.add_mem h h'
    | smul c m _ h =>
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        show algebraMap E K c ⊗ₜ[E] m = algebraMap E K c • ((1 : K) ⊗ₜ[E] m) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
      exact V.smul_mem _ h
  have aux_sym_3246 : ∀ t : K ⊗[E] Ω[E⁄k], φ t ∈ V := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      have : a ⊗ₜ[E] m = a • ((1 : K) ⊗ₜ[E] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul]
      exact V.smul_mem _ (aux_sym_3753 m)
    | add t t' h h' => rw [map_add]; exact V.add_mem h h'
  rw [eq_top_iff]
  intro ω _
  simpa using aux_sym_3246 (φ.symm ω)

theorem det_eq_lem_70 {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (b : Module.Basis (Fin n) K M) (v : Fin n → M) :
    exteriorPower.ιMulti K n v = b.det v • exteriorPower.ιMulti K n b := by
  have key : exteriorPower.ιMulti K n =
      (b.det).smulRight (exteriorPower.ιMulti K n b) := by
    refine Module.Basis.ext_alternating b fun i h => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change exteriorPower.ιMulti K n (b ∘ σ) = (b.det.smulRight _) (b ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  exact DFunLike.congr_fun key v

theorem aux_ne_zero_lem_671 {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (b : Module.Basis (Fin n) K M) : exteriorPower.ιMulti K n b ≠ 0 := by
  intro h
  have := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det b
  rw [h, map_zero, Module.Basis.det_self] at this
  exact zero_ne_one this

theorem det_ne_zero_of_submodule_lem {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (b : Module.Basis (Fin n) K M) (v : Fin n → M) (h : Submodule.span K (Set.range v) = ⊤) :
    b.det v ≠ 0 := by
  have hli : LinearIndependent K v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h.ge
      (by rw [Module.finrank_eq_card_basis b])
  exact ((b.is_basis_iff_det).1 ⟨hli, h⟩).ne_zero

theorem prod_lem_40 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (f : K) (x : Fin n → Kˣ) :
    f • exteriorPower.ιMulti K n (fun j => D k K (x j : K)) =
      (f * ∏ j, (x j : K)) • exteriorPower.ιMulti K n
        (fun j => ((x j : K)⁻¹) • D k K (x j : K)) := by
  rw [AlternatingMap.map_smul_univ (exteriorPower.ιMulti K n), smul_smul, mul_assoc,
    ← Finset.prod_mul_distrib]
  simp

theorem aux_mem_lem_1938 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (O : ValuationSubring K) (u : Fin n → K) (b : Module.Basis (Fin n) K Ω[K⁄k])
    (hb : ∀ j, b j = D k K (u j)) (Ω Ω₀ : ⋀[K]^n Ω[K⁄k]) (A β Y C lam N : K)
    (h_step_54887 : Ω = A • Ω₀) (hβ : exteriorPower.ιMulti K n (fun j => D k K (u j)) = β • (Y • Ω₀))
    (h_step_11470 : N * β ∈ O)
    (aux_sym_5417 : ∀ (v : Fin n → Kˣ) (e : K),
      exteriorPower.ιMulti K n (fun j => ((v j : K)⁻¹) • D k K (v j : K)) =
        e • exteriorPower.ιMulti K n (fun j => D k K (u j)) → lam * e ∈ O)
    (hC : C ≠ 0) (hY : Y ≠ 0) (aux_sym_7472 : InLogLatticeInternal O C Ω) :
    lam * N * A / (C * Y) ∈ O := by
  obtain ⟨m, a, v, ha, h_step_16197⟩ := aux_sym_7472
  have hbu : (⇑b : Fin n → Ω[K⁄k]) = fun j => D k K (u j) := funext hb
  set W := exteriorPower.ιMulti K n (fun j => D k K (u j)) with hW
  have h_step_30850 : W ≠ 0 := by
    have := aux_ne_zero_lem_671 b
    rwa [hbu] at this
  have aux_sym_6395 : ∀ j, exteriorPower.ιMulti K n (fun i => ((v j i : K)⁻¹) • D k K (v j i : K)) =
      b.det (fun i => ((v j i : K)⁻¹) • D k K (v j i : K)) • W := by
    intro j
    rw [det_eq_lem_70 b, hbu]
  set e : Fin m → K := fun j => b.det (fun i => ((v j i : K)⁻¹) • D k K (v j i : K)) with he
  have hle : ∀ j, lam * e j ∈ O := fun j => aux_sym_5417 (v j) (e j) (aux_sym_6395 j)
  have h_step_24889 : Ω = (C * ∑ j, a j * e j) • W := by
    rw [h_step_16197]
    simp_rw [aux_sym_6395, smul_smul, ← Finset.sum_smul, smul_smul]
    rfl
  have h_step_38646 : Ω₀ ≠ 0 := by
    intro h0
    apply h_step_30850
    rw [hβ, h0, smul_zero, smul_zero]
  have hA : A = C * (∑ j, a j * e j) * (β * Y) := by
    have h1 : A • Ω₀ = (C * (∑ j, a j * e j) * (β * Y)) • Ω₀ := by
      rw [← h_step_54887, h_step_24889, hβ, smul_smul, smul_smul, mul_assoc (C * _)]
    exact smul_left_injective K h_step_38646 h1
  have hsum : lam * ∑ j, a j * e j = ∑ j, a j * (lam * e j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h_step_2030 : lam * N * A / (C * Y) = (N * β) * ∑ j, a j * (lam * e j) := by
    rw [← hsum, hA]
    field_simp
  rw [h_step_2030]
  exact O.mul_mem _ _ h_step_11470 (O.sum_mem fun j _ => O.mul_mem _ _ (ha j) (hle j))

end aux_sym_5167.aux_sym_6953.AuxNs1508
