module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.MvPolynomial.MvpolyAlgHomEventuallyEq
public import Proofs.Matrix.MatrixSubmoduleRingHomEq7
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomNeZero2
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq16
public import Proofs.Polynomial.PolyMatrixLinearMapNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2606
open MvPolynomial

section
variable (S : AuxNs1802) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def conj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) : Derivation S.E L L where
  toFun x := s (D (s.symm x))
  map_add' x y := by simp
  map_smul' c x := by
    have hc : s.symm (algebraMap S.E L c) = algebraMap S.E L (σ.symm c) := by
      apply s.injective
      rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, hs, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.apply_symm_apply]

theorem aux_eq_lem_202 (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) (x : L) : conj S s σ hs D x = s (D (s.symm x)) := rfl

theorem surjective_of_ring_hom_alg_hom_lem (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) :
    Function.Surjective (conj S s σ hs) := by
  have hs' : ∀ a, s.symm (algebraMap S.E L a) = algebraMap S.E L (σ.symm a) := fun a => by
    apply s.injective
    rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  intro D
  refine ⟨conj S s.symm σ.symm hs' D, ?_⟩
  ext x
  simp [aux_eq_lem_202]

theorem eq_of_derivation_lem_296 (D : Derivation S.E L L) (P : S.G.AuxStruct13 L) (a : Fin S.ω.g) :
    S.derivationDef_128 D P a = ∑ l, aeval (P.auxDef_942 S.homogeneous) (S.ω.c a (P.aux_sym_7565 S.homogeneous) l) *
      D (P.auxDef_942 S.homogeneous l) := by
  simp only [AuxNs1802.derivationDef_128]
  rw [S.G.aux_lem_11449 S.homogeneous a _ (P.aux_lem_15570 S.homogeneous).2 (P.aux_lem_15570 S.homogeneous).1]
  rfl

theorem eq_of_derivation_lem_697 (D D' : Derivation S.E L L) (P : S.G.AuxStruct13 L) :
    S.derivationDef_128 (D + D') P = S.derivationDef_128 D P + S.derivationDef_128 D' P := by
  funext a
  simp only [eq_of_derivation_lem_296, Pi.add_apply, Derivation.coe_add, mul_add, Finset.sum_add_distrib]

theorem eq_of_derivation_lem_734 (c : L) (D : Derivation S.E L L) (P : S.G.AuxStruct13 L) :
    S.derivationDef_128 (c • D) P = c • S.derivationDef_128 D P := by
  funext a
  simp only [eq_of_derivation_lem_296, Pi.smul_apply, Derivation.coe_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def derivationLinearMapDef_9 (P : S.G.AuxStruct13 L) : Derivation S.E L L →ₗ[L] (Fin S.ω.g → L) where
  toFun D := S.derivationDef_128 D P
  map_add' D D' := eq_of_derivation_lem_697 S D D' P
  map_smul' c D := eq_of_derivation_lem_734 S c D P

theorem alg_hom_of_derivation_lem_25 (s : L ≃ₐ[S.k] L) (σ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) (D : Derivation S.E L L) (Q : S.G.AuxStruct13 L)
    (a : Fin S.ω.g) :
    S.derivationDef_128 (conj S s.toRingEquiv σ hs D) (S.G.map S.homogeneous (s : L →ₐ[S.k] L) Q) a =
      s (S.derivationDef_128 D Q a) := by
  simp only [AuxNs1802.derivationDef_128]
  exact S.G.aux_lem_3786 S.homogeneous (s : L →ₐ[S.k] L) a _ _ (fun t => by
    simp [aux_eq_lem_202]) Q

end

theorem eq_of_ring_hom_lem_256 {E : Type} [Field E] (σ : E ≃+* E) (j : ℕ) (a : E) : (σ ^ j) a = σ^[j] a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem iff_of_alg_hom_subgroup_lem (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (P : S.G.AuxStruct13 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E))
    (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.aux_sym_2671 P ↔ S.aux_sym_47 τ p ∈ S.aux_sym_2671 P) {σ : S.E ≃ₐ[S.k] S.E} (hσ : σ ∈ Γ)
    (b : S.G.AuxStruct13 S.E) : b ∈ S.aux_sym_9847 P ↔ S.aux_sym_47 σ b ∈ S.aux_sym_9847 P := by
  have hinv : ∀ τ ∈ Γ, ∀ b, b ∈ S.aux_sym_9847 P → S.aux_sym_47 τ b ∈ S.aux_sym_9847 P := by
    intro τ hτ b hb
    rw [S.aux_iff_lem_1318] at hb ⊢
    intro p hp
    have h1 : S.aux_sym_47 τ (S.aux_sym_47 τ⁻¹ p) = p := by
      rw [← Module.End.mul_apply, ← S.aux_sym_10662, mul_inv_cancel, S.aux_sym_324, Module.End.one_apply]
    have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
    rw [← h1, ← map_add]
    exact (hΓ τ hτ _).1 h2
  refine ⟨hinv σ hσ b, fun h => ?_⟩
  have := hinv σ⁻¹ (inv_mem hσ) _ h
  rwa [← Module.End.mul_apply, ← S.aux_sym_10662, inv_mul_cancel, S.aux_sym_324, Module.End.one_apply] at this

theorem aux_lem_23344 : AuxNs2606 := by
  intro h_step_5478 hSub h_step_38211 h_step_50854 h_step_37764 h_step_8240 S K _ _ _ _ P hP
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₀, hF₀, h_step_6330, -⟩ := h_step_5478 S K P
  obtain ⟨m, p, e, lam, -, hN, aux_sym_6910⟩ := S.submodule_lin_indep_iff_lem P
  set C : Set S.E := Set.range fun aux_sym_10261 : Fin p × Fin S.ω.g => lam aux_sym_10261.1 aux_sym_10261.2 with hC
  haveI : Finite C := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F₀ ⊔ IntermediateField.adjoin S.k C, inferInstance, ?_⟩
  intro σ hσ Φ hΦ A hA h_step_25662
  have h_step_119 : ∀ x ∈ F₀ ⊔ IntermediateField.adjoin S.k C, σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have h_step_41279 : σ ∈ F₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h_step_119 x (le_sup_left (a := F₀) hx)
  have h_step_50445 : ∀ b a, σ (lam b a) = lam b a := fun b a =>
    h_step_119 _ (le_sup_right (a := F₀) (IntermediateField.subset_adjoin S.k C ⟨(b, a), rfl⟩))
  have hstab := iff_of_alg_hom_subgroup_lem S P _ h_step_6330 h_step_41279
  obtain ⟨Ψ, hn, h0, hΨ⟩ := aux_lem_4896 (S.aux_sym_47 σ) (S.aux_sym_9847 P) hstab hΦ
  obtain ⟨𝒰, h_step_6094, h_step_17502⟩ := mvpoly_aeval_ne_zero_lem_46 S P hA.2
  obtain ⟨L, _, _, _, _, g, γ, hgs, hg, hγ, hloc, h_step_34880⟩ := h_step_37764 S (S.G.AuxStruct13 S.E) 𝒰
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  obtain ⟨s, hsg, h_step_3559⟩ := h_step_34880 σ
  have h_step_2048 : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a) := by
    intro a
    have := hsg (algebraMap S.E _ a)
    rw [AlgHom.commutes] at this
    have h2 : (fun i => σ ((algebraMap S.E (S.G.AuxStruct13 S.E → S.E)) a i)) = algebraMap S.E _ (σ a) := by
      funext i
      simp
    rw [this, h2, AlgHom.commutes]
  have hz := fun t {q} {e} (hq : MvPolynomial.IsHomogeneous q e) => eventually_filter_iff_of_mvpoly_lem S 𝒰 g hg γ hγ t hq
  set ξ := γ id with hξ
  have h_step_39708 : P.AuxNs3351 S.E ξ := by
    intro q e hq h0
    rw [hz id hq]
    filter_upwards [h_step_6094] with t ht
    exact hA.1 ht q e hq h0
  have h_step_11376 : ξ.AuxNs3351 S.E P := by
    intro q e hq h0
    by_contra aux_sym_8036
    rw [hz id hq] at h0
    obtain ⟨t, h1, h2⟩ := (h0.and (h_step_17502 q e hq aux_sym_8036)).exists
    exact h2 h1
  have h_step_39047 : ∀ B ∈ 𝒰, S.mvpolyAevalDef_87 (A ∩ B) P := by
    intro B hB q e hq h0
    refine h_step_11376 q e hq ((hz id hq).2 ?_)
    filter_upwards [Filter.inter_mem h_step_6094 hB] with t ht
    exact h0 t ht
  have aux_sym_446 : ∀ (u : S.G.AuxStruct13 S.E → S.G.AuxStruct13 S.E) (X : Set (S.G.AuxStruct13 S.E)), (∀ᶠ t in (𝒰 : Filter _), u t ∈ X) →
      S.mvpolyAevalDef_87 X (γ u) := by
    intro u X hu q e hq h0
    rw [hz u hq]
    filter_upwards [hu] with t ht using h0 _ ht
  obtain ⟨f, h_step_27256⟩ := AuxNs1802.AuxNs48.alg_hom_eq_lem_17 S hP h_step_39708 h_step_11376
  let h_step_3650 : ℕ → S.G.AuxStruct13 L := fun i => γ fun t => (S.aux_sym_47 σ ^ i) t
  have h_step_25833 : h_step_3650 0 = ξ := by
    simp only [h_step_3650, pow_zero, Module.End.one_apply]
    rfl
  have h_step_50033 : ∀ i, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (h_step_3650 i) = h_step_3650 (i + 1) := by
    intro i
    simp only [h_step_3650]
    rw [h_step_3559]
    congr 1
    funext t
    rw [pow_succ', Module.End.mul_apply]
  have h_step_12634 : ∀ b (v : Fin S.ω.g → S.E), (∃ D, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)) →
      ∑ a, lam b a * v a = 0 := by
    intro b v aux_sym_6589
    have h1 := (hN v).1 aux_sym_6589
    have := (aux_sym_6910 S.E v).2 (by simpa using h1) b
    simpa [smul_eq_mul] using this
  have hrel : ∀ (D : Derivation S.E L L) b, ∑ i ∈ Finset.range (Ψ.natDegree + 1),
      (Ψ.coeff i : L) * ∑ a, lam b a • S.derivationDef_128 D (h_step_3650 i) a = 0 := by
    intro D b
    have h_step_42591 : S.mvpolyAevalDef_87 (S.aux_sym_9847 P : Set _) (γ fun t => Polynomial.aeval (S.aux_sym_47 σ) Ψ t) :=
      aux_sym_446 _ _ (by filter_upwards [h_step_6094] with t ht using hΨ t (h_step_25662 t ht))
    have aux_sym_8854 := h_step_38211 S K L P _ hP h_step_42591 (lam b) (h_step_12634 b) D
    have hsum : (γ fun t => Polynomial.aeval (S.aux_sym_47 σ) Ψ t) =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • h_step_3650 i := by
      have : (fun t => Polynomial.aeval (S.aux_sym_47 σ) Ψ t) =
          ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • fun t => (S.aux_sym_47 σ ^ i) t := by
        funext t
        simp [Polynomial.aeval_eq_sum_range, Finset.sum_apply, LinearMap.sum_apply]
      rw [this, map_sum]
      simp only [map_zsmul, h_step_3650]
    rw [hsum] at aux_sym_8854
    have aux_sym_6589 : ∀ a, S.derivationDef_128 D (∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • h_step_3650 i) a =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), (Ψ.coeff i : L) * S.derivationDef_128 D (h_step_3650 i) a := by
      intro a
      simp only [AuxNs1802.derivationDef_128, map_sum, map_zsmul, zsmul_eq_mul]
    simp only [aux_sym_6589, Finset.smul_sum, Finset.mul_sum] at aux_sym_8854 ⊢
    rw [Finset.sum_comm] at aux_sym_8854
    rw [← aux_sym_8854]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Algebra.smul_def]
    ring
  let W : Derivation S.E L L →ₗ[L] (Fin Ψ.natDegree × Fin p → L) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.derivationDef_128 D (h_step_3650 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [eq_of_derivation_lem_697, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [eq_of_derivation_lem_734, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  set aux_sym_10836 : L ≃+* L := s.toRingEquiv with h_step_2664
  set σR : S.E ≃+* S.E := σ.toRingEquiv with h_step_16227
  have h_step_24985 : ∀ a, aux_sym_10836 (algebraMap S.E L a) = algebraMap S.E L (σR a) := h_step_2048
  have h_step_1700 : ∀ b a (x : L), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, h_step_2048, h_step_50445, ← Algebra.smul_def]
  have hvs : ∀ D i a, s (S.derivationDef_128 D (h_step_3650 i) a) = S.derivationDef_128 (conj S aux_sym_10836 σR h_step_24985 D) (h_step_3650 (i + 1)) a := by
    intro D i a
    rw [← h_step_50033, alg_hom_of_derivation_lem_25 S s σR h_step_2048]
  have aux_sym_5024 : ∀ D, (fun ib => s (W D ib)) =
      ((aux_decl_775 Ψ p).map (algebraMap ℚ L)).mulVec (W (conj S aux_sym_10836 σR h_step_24985 D)) := by
    intro D
    funext ib
    rw [aux_lem_1462]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, h_step_1700, hvs]
    split_ifs with h
    · rfl
    · have hi : (ib.1 : ℕ) + 1 = Ψ.natDegree := by omega
      have hr := hrel (conj S aux_sym_10836 σR h_step_24985 D) ib.2
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (Ψ.coeff i : L) *
        ∑ a, lam ib.2 a • S.derivationDef_128 (conj S aux_sym_10836 σR h_step_24985 D) (h_step_3650 i) a), Polynomial.coeff_natDegree] at hr
      have hlead : (Ψ.leadingCoeff : L) ≠ 0 := by
        have : Ψ ≠ 0 := by
          rintro rfl
          simp at hn
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
      rw [hi, eq_div_iff hlead]
      linear_combination hr
  have hT : ∀ v ∈ LinearMap.range W, ∃ u ∈ LinearMap.range W,
      (fun i => aux_sym_10836 (v i)) = ((aux_decl_775 Ψ p).map (algebraMap ℚ L)).mulVec u := by
    rintro v ⟨D, rfl⟩
    exact ⟨W (conj S aux_sym_10836 σR h_step_24985 D), ⟨_, rfl⟩, aux_sym_5024 D⟩
  have h_step_50237 : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σR^[j] a = a := fun a => ne_zero_of_alg_hom_lem_2 σ a
  have hE := h_step_8240 S.E σR (fun a => by
    obtain ⟨j, hj, h⟩ := h_step_50237 a
    exact ⟨j, hj, by rw [eq_of_ring_hom_lem_256]; exact h⟩) (Fin Ψ.natDegree × Fin p) (aux_decl_775 Ψ p)
    (of_poly_coeff_lem_30 p h0)
  obtain ⟨j, hj, h_step_23378⟩ := matrix_submodule_ne_zero_of_ring_hom_lem σR (aux_decl_775 Ψ p) hE 𝒰 g hgs hg aux_sym_10836 hsg
  obtain ⟨Y, h_step_40752, h_step_33477⟩ := h_step_50854 S L Ψ.natDegree p (fun i => h_step_3650 i) lam
  have h_step_45343 : ∀ y ∈ Y, aux_sym_10836^[j] y = y := by
    intro y hy
    rw [← eq_of_ring_hom_lem_256]
    refine h_step_40752 (aux_sym_10836 ^ j) (fun D => ?_) y hy
    obtain ⟨D', hD'⟩ := h_step_23378 _ hT (W D) ⟨D, rfl⟩
    refine ⟨D', ?_⟩
    funext i
    rw [eq_of_ring_hom_lem_256]
    exact (congrFun hD' i).symm
  have h_step_8435 : ∀ (D : Derivation S.E L L) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.derivationDef_128 D ξ a = algebraMap S.E L (v b)) → ∀ b, v b = 0 := by
    intro D v aux_sym_6589 b
    obtain ⟨u', hu'⟩ := sum_eq_of_alg_hom_lem_5 lam v (S.derivationDef_128 D ξ) aux_sym_6589
    have hk : ∀ b, ∑ a, lam b a • (fun a => S.derivationDef_128 D ξ a - algebraMap S.E L (u' a)) a = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E L (u' a) = algebraMap S.E L (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, aux_sym_6589 b, h1, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 ((aux_sym_6910 L _).1 hk)
    have aux_sym_7719 : ∀ i, ∃ h_step_43465 : Derivation S.E L L, S.derivationDef_128 h_step_43465 ξ = fun a => algebraMap S.E L (e i a) := by
      intro i
      rw [← h_step_27256]
      exact (S.derivation_alg_hom_iff_lem_2 f P (e i)).2 ((hN (e i)).2 (Submodule.subset_span ⟨i, rfl⟩))
    choose h_step_43465 h_step_44711 using aux_sym_7719
    have hconst : S.derivationDef_128 (D - ∑ i, c i • h_step_43465 i) (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
        fun a => algebraMap S.E L (u' a) := by
      rw [h_step_27256]
      change derivationLinearMapDef_9 S ξ (D - ∑ i, c i • h_step_43465 i) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.derivationDef_128 D ξ - ∑ i, c i • S.derivationDef_128 (h_step_43465 i) ξ = _
      simp only [h_step_44711]
      rw [hc]
      funext a
      simp
    have h_step_51220 := (hN u').1 ((S.derivation_alg_hom_iff_lem_2 f P u').1 ⟨_, hconst⟩)
    have := (aux_sym_6910 S.E u').2 (by simpa using h_step_51220) b
    rw [← hu' b]
    simpa [smul_eq_mul] using this
  have hpos : 0 < Ψ.natDegree := hn
  let i0 : Fin Ψ.natDegree := ⟨0, hpos⟩
  have hμ : ∀ b, ∀ v : Fin Ψ.natDegree × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E L (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine h_step_8435 D (fun b' => v (i0, b')) (fun b' => ?_) b
    have := congrFun hD (i0, b')
    change ∑ a, lam b' a • S.derivationDef_128 D (h_step_3650 0) a = _ at this
    rwa [h_step_25833] at this
  choose aux_sym_2733 tb yb halg hrep using fun b => h_step_33477 _ (hμ b)
  have hw0 : ∀ b D, ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i • W D i =
      ∑ a, lam b a • S.derivationDef_128 D ξ a := by
    intro b D
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change ∑ a, lam b a • S.derivationDef_128 D (h_step_3650 0) a = _
    rw [h_step_25833]
  have hr : ∀ b D, ∑ a, lam b a • S.derivationDef_128 D ξ a = ∑ k, tb b k * D (yb b k) :=
    fun b D => (hw0 b D).symm.trans (hrep b D)
  let Z : Finset L := Finset.univ.biUnion fun b => Finset.univ.image (tb b) ∪ Finset.univ.image (yb b)
  obtain ⟨J, aux_sym_5952, h_step_55576⟩ := ne_zero_of_intermediate_field_ring_hom_lem σR h_step_50237 aux_sym_10836 h_step_24985 Y hj h_step_45343 Z (by
    intro z hz
    simp only [Z, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨b, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hz
    · exact (halg b k).1
    · exact (halg b k).2)
  have ht : ∀ b k, aux_sym_10836^[J] (tb b k) = tb b k := fun b k => h_step_55576 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hy : ∀ b k, aux_sym_10836^[J] (yb b k) = yb b k := fun b k => h_step_55576 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have h_step_25556 : ∀ (J : ℕ) (D : Derivation S.E L L) a,
      S.derivationDef_128 ((conj S aux_sym_10836 σR h_step_24985)^[J] D) (h_step_3650 J) a = aux_sym_10836^[J] (S.derivationDef_128 D ξ a) := by
    intro J
    induction J with
    | zero => intro D a; simp [h_step_25833]
    | succ J ih =>
      intro D a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hvs]
      rfl
  have h_step_55397 : ∀ (J : ℕ) (D : Derivation S.E L L) x,
      ((conj S aux_sym_10836 σR h_step_24985)^[J] D) (aux_sym_10836^[J] x) = aux_sym_10836^[J] (D x) := by
    intro J
    induction J with
    | zero => intro D x; rfl
    | succ J ih =>
      intro D x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', aux_eq_lem_202,
        RingEquiv.symm_apply_apply, ih]
  have h_step_28902 : ∀ (J : ℕ) b a (x : L), aux_sym_10836^[J] (lam b a • x) = lam b a • aux_sym_10836^[J] x := by
    intro J b a
    induction J with
    | zero => intro x; rfl
    | succ J ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact h_step_1700 b a _
  have hfin : ∀ b (D' : Derivation S.E L L),
      ∑ a, lam b a • S.derivationDef_128 D' (h_step_3650 J) a = ∑ a, lam b a • S.derivationDef_128 D' ξ a := by
    intro b D'
    obtain ⟨D, rfl⟩ := (surjective_of_ring_hom_alg_hom_lem S aux_sym_10836 σR h_step_24985).iterate J D'
    have e1 : ∑ a, lam b a • S.derivationDef_128 ((conj S aux_sym_10836 σR h_step_24985)^[J] D) (h_step_3650 J) a =
        (aux_sym_10836 ^ J) (∑ a, lam b a • S.derivationDef_128 D ξ a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h_step_25556, eq_of_ring_hom_lem_256, h_step_28902]
    rw [e1, hr b D, hr b, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, eq_of_ring_hom_lem_256, eq_of_ring_hom_lem_256, ht, ← h_step_55397, hy]
  set δ := γ fun t => (S.aux_sym_47 σ ^ J) t - t with hδ
  have aux_sym_5513 : δ = h_step_3650 J - ξ := by
    rw [hδ, ← map_sub]
    rfl
  have h_step_39441 : S.AuxNs5559 P δ := by
    intro h_step_53604 h_step_4369 D
    obtain ⟨c, hc⟩ := sum_eq_lem_756 lam h_step_53604 (fun v aux_sym_6589 => h_step_4369 v ((hN v).2 (by
      have := (aux_sym_6910 S.E v).1 (fun b => by simpa [smul_eq_mul] using aux_sym_6589 b)
      simpa using this)))
    have hsub : ∀ a, S.derivationDef_128 D (h_step_3650 J - ξ) a = S.derivationDef_128 D (h_step_3650 J) a - S.derivationDef_128 D ξ a := fun a => by
      simp only [AuxNs1802.derivationDef_128, map_sub]
    have key : ∀ Z : Fin S.ω.g → L, ∑ a, (∑ b, c b • lam b) a • Z a = ∑ b, c b • ∑ a, lam b a • Z a := by
      intro Z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [aux_sym_5513, hc, key]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hsub, smul_sub, Finset.sum_sub_distrib, hfin b D, sub_self, smul_zero]
  have h_step_32753 := hSub S K L P δ hP h_step_39441
  obtain ⟨t₀, ht₀⟩ := (hloc fun t => (S.aux_sym_47 σ ^ J) t - t).exists
  refine ⟨J, (S.aux_sym_47 σ ^ J) t₀ - t₀, aux_sym_5952, fun t ht => hA.1 ht.1, ?_⟩
  intro q e hq h0
  exact h_step_39047 _ (hloc fun t => (S.aux_sym_47 σ ^ J) t - t) q e hq fun x hx => h0 x ⟨hx.1, h_step_32753 _ hx.2 _ ht₀⟩

end AuxNs3019.AuxNs3294.AuxNs2606
