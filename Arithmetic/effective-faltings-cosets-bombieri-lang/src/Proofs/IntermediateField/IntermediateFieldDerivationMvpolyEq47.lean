module
public import Proofs.Derivation.DerivationMvpolyAlgHom12
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule8
public import Proofs.Ideal.IdealAlgHomSubalgebraNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs828
open MvPolynomial TensorProduct

namespace AuxNs440

theorem alg_hom_eq_lem_14 (k E K₀ K : Type) [Field k] [Field E] [IsAlgClosed E] [Field K₀] [Field K]
    [Algebra k E] [Algebra E K₀] [Algebra E K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (i' : K →ₐ[E] K₂), ∀ (g₀ : K₀ ≃ₐ[E] K₀) (g : K ≃ₐ[E] K),
        ∃ σ : K₂ →ₐ[E] K₂, (∀ x, σ (i x) = i (g₀ x)) ∧ ∀ y, σ (i' y) = i' (g y) := by
  haveI := AuxNs6160.aux_lem_22137 (E := E) (A := K₀) (B := K)
  letI : Algebra k (FractionRing (K₀ ⊗[E] K)) :=
    ((algebraMap E (FractionRing (K₀ ⊗[E] K))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K₀ ⊗[E] K), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K₀ →ₐ[E] K₀ ⊗[E] K),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K →ₐ[E] K₀ ⊗[E] K),
    fun g₀ g => ?_⟩
  let e : K₀ ⊗[E] K ≃ₐ[E] K₀ ⊗[E] K := Algebra.TensorProduct.congr g₀ g
  let σ : FractionRing (K₀ ⊗[E] K) ≃+* FractionRing (K₀ ⊗[E] K) :=
    IsFractionRing.ringEquivOfRingEquiv (e : K₀ ⊗[E] K ≃+* K₀ ⊗[E] K)
  have hσ : ∀ t, σ (algebraMap (K₀ ⊗[E] K) _ t) = algebraMap _ (FractionRing (K₀ ⊗[E] K)) (e t) := fun t =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ t
  refine ⟨{ (σ : FractionRing (K₀ ⊗[E] K) →+* FractionRing (K₀ ⊗[E] K)) with
    commutes' := fun c => ?_ }, fun x => ?_, fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_apply E (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K))]
    show σ _ = _
    rw [hσ, e.commutes]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (x ⊗ₜ[E] (1 : K))) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (g₀ x ⊗ₜ[E] (1 : K))
    rw [hσ]
    simp [e]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] y)) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] g y)
    rw [hσ]
    simp [e]

theorem aux_lem_8368 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : κ → ι → F) (u : ι → F) (h : ∀ β : ι → F, (∀ k, ∑ j, β j * A k j = 0) → ∑ j, β j * u j = 0) :
    ∃ ℓ : κ → F, ∀ j, u j = ∑ k, ℓ k * A k j := by
  let f : (ι → F) →ₗ[F] (κ → F) := LinearMap.pi fun k => ∑ j, A k j • LinearMap.proj j
  let g : Module.Dual F (ι → F) := ∑ j, u j • LinearMap.proj j
  have hf : ∀ β k, f β k = ∑ j, β j * A k j := fun β k => by
    simp [f, LinearMap.sum_apply, mul_comm]
  have hg : ∀ β, g β = ∑ j, β j * u j := fun β => by
    simp [g, LinearMap.sum_apply, mul_comm]
  have hmem : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro β hβ
    rw [hg]
    exact h β fun k => by rw [← hf]; exact congrFun (LinearMap.mem_ker.1 hβ) k
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨fun k => φ (Pi.single k 1), fun j => ?_⟩
  have h1 : g (Pi.single j 1) = φ (f (Pi.single j 1)) := by rw [← hφ]; rfl
  have h2 : f (Pi.single j 1) = ∑ k, A k j • Pi.single k 1 := by
    funext k'
    rw [hf]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hg, h2, map_sum] at h1
  simpa [Pi.single_apply, mul_comm] using h1

theorem sum_eq_of_derivation_alg_hom_lem_2 {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] (i : L →ₐ[E] M) {n : ℕ} {t : Fin n → L} (ht : IsTranscendenceBasis E t)
    (v : Fin n → Derivation E L L) (aux_sym_6589 : ∀ a b, v a (t b) = if a = b then 1 else 0) (D : Derivation E M M)
    (f : L) : D (i f) = ∑ a, D (i (t a)) * i (v a f) := by
  letI : Algebra L M := i.toRingHom.toAlgebra
  haveI : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  exact AuxNs6160.alg_hom_sum_eq_of_derivation_lem_3 ht v aux_sym_6589 D f

end AuxNs440

namespace AuxNs440

theorem sum_eq_lem_245 {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ} (β : Fin n → L)
    (v : Fin n → Derivation E L L) (x : L) : (∑ m, β m • v m) x = ∑ m, β m * v m x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := L) (M := L)) (fun m => β m • v m)
    Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem sum_eq_zero_of_submodule_lem {E M ι : Type} [Field E] [Field M] [Algebra E M] {g : ℕ} (lam : Fin g → E)
    (w : ι → Fin g → M) (hw : ∀ j, ∑ a, lam a • w j a = 0) {x : Fin g → M}
    (hx : x ∈ Submodule.span M (Set.range w)) : ∑ a, lam a • x a = 0 := by
  let φ : (Fin g → M) →ₗ[M] M := ∑ a, algebraMap E M (lam a) • LinearMap.proj a
  have hφ : ∀ z, φ z = ∑ a, lam a • z a := fun z => by
    simp [φ, LinearMap.sum_apply, Algebra.smul_def]
  have hle : Submodule.span M (Set.range w) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.2 ((hφ _).trans (hw j)))
  exact (hφ x).symm.trans (LinearMap.mem_ker.1 (hle hx))

end AuxNs440

variable (S : AuxNs1802) {K K₀ K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

namespace AuxNs440

theorem sum_of_derivation_alg_hom_lem (i : K₀ →ₐ[S.E] K₂) {n : ℕ} {t : Fin n → K₀} (ht : IsTranscendenceBasis S.E t)
    (v : Fin n → Derivation S.E K₀ K₀) (aux_sym_6589 : ∀ a b, v a (t b) = if a = b then 1 else 0)
    (D : Derivation S.E K₂ K₂) (P : S.G.AuxStruct13 K₀) (a : Fin S.ω.g) :
    S.derivationDef_128 D (S.G.map S.homogeneous (i.restrictScalars S.k) P) a =
      ∑ m, D (i (t m)) * i (S.derivationDef_128 (v m) P a) := by
  obtain ⟨o, x, ho, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous P
  have h_step_8510 : S.ω.auxDef_5983 o fun l => (i.restrictScalars S.k) (x l) :=
    ⟨ho.1, show i (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, ho.2.2 j, map_zero]⟩
  simp only [AuxNs1802.derivationDef_128]
  rw [S.G.aux_lem_11449 S.homogeneous a _ (S.G.aux_lem_17408 S.homogeneous _ hx) h_step_8510]
  have hv' : ∀ m, S.G.aux_sym_198 S.homogeneous a ((v m).restrictScalars S.k) P =
      S.ω.aux_sym_42 a o x ((v m).restrictScalars S.k) := fun m => S.G.aux_lem_11449 S.homogeneous a _ hx ho
  simp only [hv', AuxNs3590.aux_sym_42, Derivation.restrictScalars_apply, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5,
    AlgHom.restrictScalars_apply]
  have hD : ∀ l, D (i (x l)) = ∑ m, D (i (t m)) * i (v m (x l)) := fun l =>
    sum_eq_of_derivation_alg_hom_lem_2 i ht v aux_sym_6589 D (x l)
  simp only [hD, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (aeval fun l => i (x l)) (S.ω.c a o l) = i (aeval x (S.ω.c a o l)) from
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (i.restrictScalars S.k) x _]
  ring

end AuxNs440

namespace AuxNs440

theorem eq_of_alg_hom_lem_32 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (f : K₀ →ₐ[S.E] L) (c : S.G.AuxStruct13 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K₀ c) = S.const L c := by
  unfold AuxNs1802.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.aux_eq_lem_195, e]

theorem aux_lem_399 (Y : S.G.AuxStruct13 K) (h_step_16517 : S.AuxNs5559 Y Y) (Z : S.G.AuxStruct13 K₀) (aux_sym_5944 : S.AuxNs48 Z) {c : K₀}
    (hc : ∀ D : Derivation S.E K₀ K₀, AuxNs2172 S Y D Z → D c = 0) (i : K₀ →ₐ[S.E] K₂) (i' : K →ₐ[S.E] K₂)
    (D : Derivation S.E K₂ K₂)
    (hD : S.derivationDef_128 D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) =
      S.derivationDef_128 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)) : D (i c) = 0 := by
  classical
  obtain ⟨o, ζ, ho, hζ, htop⟩ := aux_sym_5944
  obtain ⟨n, t, ht⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (E := S.E) (C := K₀) (K := K₀) htop
  obtain ⟨bv, hbv⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := S.E) (C := K₀) (K := K₀) ht
  obtain ⟨aux_sym_1412, p, e, lam, -, hNe, aux_sym_6910⟩ := S.submodule_lin_indep_iff_lem Y
  have he : ∀ j, ∃ D' : Derivation S.E K K, S.derivationDef_128 D' Y = fun a => algebraMap S.E K (e j a) :=
    fun j => (hNe (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have h_step_18254 : ∀ k (w : Fin S.ω.g → S.E),
      (∃ D' : Derivation S.E K K, S.derivationDef_128 D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, lam k a * w a = 0 := by
    intro k w hw
    have h1 := (aux_sym_6910 S.E w).2 (by simpa using (hNe w).1 hw) k
    simpa [smul_eq_mul] using h1
  have hY' : ∀ h_step_53604 : Fin S.ω.g → S.E, (∀ w : Fin S.ω.g → S.E,
      (∃ D' : Derivation S.E K K, S.derivationDef_128 D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, h_step_53604 a * w a = 0) →
      ∑ a, h_step_53604 a • S.derivationDef_128 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y) a = 0 := by
    intro h_step_53604 h_step_4369
    have hmem := (S.derivation_submodule_iff_of_alg_hom_lem i' (fun _ : Unit => Y)
      (fun _ => S.derivationDef_128 D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y))).1 ⟨D, fun _ => rfl⟩
    have h_step_25680 := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := K₂) (φ := fun _ : Unit => Fin S.ω.g → K₂) ()) hmem
    rw [Submodule.map_span, ← Set.range_comp] at h_step_25680
    refine sum_eq_zero_of_submodule_lem h_step_53604 _ (fun D' => ?_) h_step_25680
    simp only [Function.comp_apply, LinearMap.proj_apply]
    rw [show ∑ a, h_step_53604 a • i' (S.derivationDef_128 D' Y a) = i' (∑ a, h_step_53604 a • S.derivationDef_128 D' Y a) by
      simp [map_sum, map_smul], h_step_16517 h_step_53604 h_step_4369 D', map_zero]
  have hZ' : ∀ k, ∑ a, lam k a • S.derivationDef_128 D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) a = 0 :=
    fun k => by rw [hD]; exact hY' (lam k) (h_step_18254 k)
  have h_step_48668 : ∀ (β : Fin n → K₀) a, S.derivationDef_128 (∑ m, β m • bv m) Z a = ∑ m, β m * S.derivationDef_128 (bv m) Z a := by
    intro β a
    simp only [AuxNs1802.derivationDef_128]
    rw [S.G.aux_lem_11449 S.homogeneous a _ hζ ho]
    have hv' : ∀ m, S.G.aux_sym_198 S.homogeneous a ((bv m).restrictScalars S.k) Z =
        S.ω.aux_sym_42 a o ζ ((bv m).restrictScalars S.k) := fun m => S.G.aux_lem_11449 S.homogeneous a _ hζ ho
    simp only [hv', AuxNs3590.aux_sym_42, Derivation.restrictScalars_apply, sum_eq_lem_245, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  set A : Fin p → Fin n → K₀ := fun k m => ∑ a, lam k a • S.derivationDef_128 (bv m) Z a
  have aux_sym_10077 : ∀ β : Fin n → K₀, (∀ k, ∑ m, β m * A k m = 0) → ∑ m, β m * bv m c = 0 := by
    intro β hβ
    have h_step_27897 : AuxNs2172 S Y (∑ m, β m • bv m) Z := by
      intro h_step_53604 h_step_4369
      have aux_sym_2720 : S.derivationDef_128 (∑ m, β m • bv m) Z ∈
          Submodule.span K₀ (Set.range fun j a => algebraMap S.E K₀ (e j a)) := by
        refine (aux_sym_6910 K₀ _).1 fun k => ?_
        rw [← hβ k]
        simp only [h_step_48668, A, Finset.smul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm]
      refine sum_eq_zero_of_submodule_lem h_step_53604 _ (fun j => ?_) aux_sym_2720
      rw [show ∑ a, h_step_53604 a • algebraMap S.E K₀ (e j a) = algebraMap S.E K₀ (∑ a, h_step_53604 a * e j a) by
        simp [map_sum, Algebra.smul_def], h_step_4369 (e j) (he j), map_zero]
    have h1 := hc _ h_step_27897
    rwa [sum_eq_lem_245] at h1
  obtain ⟨ℓ, hℓ⟩ := aux_lem_8368 A (fun m => bv m c) aux_sym_10077
  have hk : ∀ k, ∑ m, D (i (t m)) * i (A k m) = 0 := by
    intro k
    rw [← hZ' k]
    simp only [sum_of_derivation_alg_hom_lem S i ht (fun m => bv m) hbv D Z, A, map_sum, map_smul, Finset.smul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm]
  rw [sum_eq_of_derivation_alg_hom_lem_2 i ht (fun m => bv m) hbv D c]
  calc ∑ m, D (i (t m)) * i (bv m c) = ∑ m, D (i (t m)) * i (∑ k, ℓ k * A k m) :=
        Finset.sum_congr rfl fun m _ => by rw [← hℓ m]
    _ = ∑ k, i (ℓ k) * ∑ m, D (i (t m)) * i (A k m) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    _ = 0 := by simp [hk]

end AuxNs440

variable (S : AuxNs1802) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem alg_hom_eq_of_derivation_lem_9 (Y : S.G.AuxStruct13 K) (hY : S.AuxNs48 Y) (h_step_16517 : S.AuxNs5559 Y Y) (S₀ : AddSubgroup (S.G.AuxStruct13 S.E))
    (h_step_2905 : S.aux_sym_2671 Y = S₀) (h_step_11691 : AuxNs53 S₀) (Z : S.G.AuxStruct13 K₀) (aux_sym_5944 : S.AuxNs48 Z)
    (h_step_3359 : S₀ ≤ S.aux_sym_9847 Z) (Ψ : S.G.AuxStruct13 K₀) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K₀} (hy : Ψ.AuxNs346 y)
    (hb : y b = 1) (h_step_27721 : ∀ D : Derivation S.E K₀ K₀, AuxNs2172 S Y D Z → ∀ l, D (y l) = 0)
    {s : S.G.AuxStruct13 S.E} (hs : s ∈ S₀) (f : K₀ ≃ₐ[S.E] K₀)
    (hf : S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ := by
  classical
  have hsY : ∀ s' ∈ S₀, s' ∈ S.aux_sym_9847 Y := fun s' hs' => by
    rw [S.aux_iff_lem_1318]
    intro p hp
    rw [h_step_2905] at hp ⊢
    exact S₀.add_mem hp hs'
  obtain ⟨h_step_181, h_step_27368⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S aux_sym_5944
  obtain ⟨h_step_16139, h_step_6416⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S hY
  obtain ⟨K₂, _, _, _, _, i, i', hσ⟩ := AuxNs440.alg_hom_eq_lem_14 S.k S.E K₀ K
  set W := S.G.map S.homogeneous (i.restrictScalars S.k) Z - S.G.map S.homogeneous (i'.restrictScalars S.k) Y
    with hW
  obtain ⟨o', w, hwo, hw⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous W
  set F := IntermediateField.adjoin S.E (Set.range w)
  haveI : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap S.E F).injective
  have h_step_34880 : ∀ s' (hs' : s' ∈ S₀), ∃ σ : K₂ →ₐ[S.E] K₂,
      (∀ x, σ (i x) = i (h_step_181 (.ofAdd ⟨s', h_step_3359 hs'⟩) x)) ∧ ∀ a ∈ F, σ a = a := by
    intro s' hs'
    obtain ⟨σ, hσi, h_step_34007⟩ := hσ (h_step_181 (.ofAdd ⟨s', h_step_3359 hs'⟩)) (h_step_16139 (.ofAdd ⟨s', hsY s' hs'⟩))
    refine ⟨σ, hσi, ?_⟩
    have h_step_27321 : S.G.map S.homogeneous (σ.restrictScalars S.k) W = W := by
      have e1 : (σ.restrictScalars S.k).comp (i.restrictScalars S.k) = (i.restrictScalars S.k).comp
          (((h_step_181 (.ofAdd ⟨s', h_step_3359 hs'⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
        AlgHom.ext hσi
      have e2 : (σ.restrictScalars S.k).comp (i'.restrictScalars S.k) = (i'.restrictScalars S.k).comp
          (((h_step_16139 (.ofAdd ⟨s', hsY s' hs'⟩) : K ≃ₐ[S.E] K) : K →ₐ[S.E] K).restrictScalars S.k) :=
        AlgHom.ext h_step_34007
      rw [hW, map_sub, S.G.aux_eq_lem_195, S.G.aux_eq_lem_195, e1, e2, ← S.G.aux_eq_lem_195, ← S.G.aux_eq_lem_195, h_step_27368, h_step_6416, map_add, map_add,
        AuxNs440.eq_of_alg_hom_lem_32, AuxNs440.eq_of_alg_hom_lem_32]
      abel
    have hfix : ∀ l, σ (w l) = w l := by
      have h1 := S.G.aux_lem_17408 S.homogeneous (σ.restrictScalars S.k) hw
      rw [h_step_27321] at h1
      obtain ⟨u, -, he⟩ := hw.aux_lem_11091 h1
      have hu : u = 1 := by
        have := congrFun he o'
        simp only [hwo.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one, AlgHom.restrictScalars_apply] at this
        exact this.symm
      intro l
      have := congrFun he l
      simpa [hu] using this
    intro a ha
    have hle : Algebra.adjoin S.E (Set.range w) ≤ AlgHom.equalizer σ (AlgHom.id S.E K₂) :=
      Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hfix l
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have h₁ : σ a₁ = a₁ := hle ha₁
    have h₂ : σ a₂ = a₂ := hle ha₂
    rw [map_div₀, h₁, h₂]
  have hderiv : ∀ l, ∀ D : Derivation S.E K₂ K₂, (∀ a ∈ F, D a = 0) → D (i (y l)) = 0 := by
    intro l D hDF
    refine AuxNs440.aux_lem_399 S Y h_step_16517 Z aux_sym_5944 (fun D' hD' => h_step_27721 D' hD' l) i i' D ?_
    have h_step_30850 : S.derivationDef_128 D W = 0 := by
      funext a
      simp only [AuxNs1802.derivationDef_128, Pi.zero_apply]
      rw [S.G.aux_lem_11449 S.homogeneous a _ hw hwo]
      simp only [AuxNs3590.aux_sym_42, Derivation.restrictScalars_apply]
      exact Finset.sum_eq_zero fun l _ => by
        rw [hDF _ (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩), mul_zero]
    have hWY : W + S.G.map S.homogeneous (i'.restrictScalars S.k) Y = S.G.map S.homogeneous (i.restrictScalars S.k) Z :=
      by rw [hW]; exact sub_add_cancel _ _
    have h1 := eq_of_derivation_lem_697 S D W (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)
    rwa [hWY, h_step_30850, zero_add] at h1
  have h_step_54704 : ∀ l s' (hs' : s' ∈ S₀), h_step_181 (.ofAdd ⟨s', h_step_3359 hs'⟩) (y l) = y l := by
    intro l
    obtain ⟨μ, hμ, h_step_33360⟩ : IsAlgebraic F (i (y l)) :=
      IntermediateFieldDerivationNs38.of_derivation_lem_247 (E := F) (K := K₂) fun D =>
        hderiv l (D.restrictScalars S.E) fun a ha => D.map_algebraMap ⟨a, ha⟩
    let τ' : Multiplicative S₀ →* (K₀ ≃ₐ[S.E] K₀) :=
      h_step_181.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h_step_3359))
    have hroots : {θ : K₂ | Polynomial.aeval θ μ = 0}.Finite := by
      have hm : μ.map (algebraMap F K₂) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F K₂).injective).2 hμ
      refine ((μ.map (algebraMap F K₂)).roots.toFinset.finite_toSet).subset fun θ hθ => ?_
      simp only [Set.mem_setOf_eq] at hθ
      simp [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hθ]
    have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • y l).Finite := by
      refine (hroots.preimage i.injective.injOn).subset ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨σ, hσi, h_step_119⟩ := h_step_34880 _ (Multiplicative.toAdd b).2
      show Polynomial.aeval (i (τ' b • y l)) μ = 0
      have hb : τ' b • y l = h_step_181 (.ofAdd ⟨_, h_step_3359 (Multiplicative.toAdd b).2⟩) (y l) := rfl
      let h_step_32232 : K₂ →ₐ[F] K₂ := { σ.toRingHom with commutes' := fun a => h_step_119 a a.2 }
      have h_step_26281 : σ (i (y l)) = h_step_32232 (i (y l)) := rfl
      rw [hb, ← hσi, h_step_26281, Polynomial.aeval_algHom_apply, h_step_33360, map_zero]
    intro s' hs'
    exact AuxNs53.aux_lem_584 h_step_11691 τ' hfin (.ofAdd ⟨s', hs'⟩)
  have hfτ : (f : K₀ →ₐ[S.E] K₀) = (h_step_181 (.ofAdd ⟨s, h_step_3359 hs⟩) : K₀ →ₐ[S.E] K₀) :=
    AuxNs1802.IntermediateFieldNumberFieldNs17.AuxNs48.eq_of_alg_hom_lem_3 S aux_sym_5944 (by rw [hf, h_step_27368])
  have hfy : (fun l => ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (y l)) = y := by
    funext l
    rw [AlgHom.restrictScalars_apply, hfτ]
    exact h_step_54704 l s hs
  have h1 := S.G.aux_lem_17408 S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) hy
  rw [hfy] at h1
  exact AuxNs3590.AuxStruct13.AuxNs346.ext h1 hy

end AuxNs3019.AuxNs3294.AuxNs828
