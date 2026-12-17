import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.IntermediateField.IntermediateFieldPolyMatrix30
import Proofs.Matrix.MatrixFinrankSubmodule49
import Proofs.Galois.GaloisPolyTraceNeZero
import Proofs.Galois.GaloisIntermediateFieldNumberField53
import Proofs.Polynomial.PolyMatrixDetEq58

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial

section h_step_18459
variable {n : ℕ}

theorem aeval_eq_of_poly_complex_lem_2 {M : aux_sym_5046 n ℂ} {w : Fin n → ℂ} {μ : ℂ} (h : M *ᵥ w = μ • w) (P : ℂ[X]) :
    aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem complex_eq_lem_260 (L : MatrixSumStruct n) {z u v : Fin n → ℂ} {l m : ℂ} (hu : ad L ℂ z *ᵥ u = l • u)
    (aux_sym_6589 : ad L ℂ z *ᵥ v = m • v) : ad L ℂ z *ᵥ (ad L ℂ u *ᵥ v) = (l + m) • (ad L ℂ u *ᵥ v) := by
  rw [aux_sym_6671.L.aux_sym_211, hu, aux_sym_6589, aux_sym_6671.L.aux_sym_8511, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

theorem alg_hom_complex_eq_of_ring_hom_lem (σ : ℂ ≃+* ℂ) (M : aux_sym_5046 n ℚ) (z : Fin n → ℂ) :
    σ ∘ (M.map (algebraMap ℚ ℂ) *ᵥ z) = M.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ z) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem mem_of_alg_hom_complex_lem_2 (M : aux_sym_5046 n ℚ) {μ : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z) :
    μ ∈ aux_sym_638 M := by
  have m0 := minpoly.ne_zero (aux_lem_17650 M)
  have e1 := aeval_eq_of_poly_lem_4 h (minpoly ℚ M)
  rw [← alg_hom_aeval_eq_of_poly_lem_24, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  exact mem_rootSet.2 ⟨m0, by by_contra aux_sym_8036; exact hz ((smul_eq_zero.1 e1.symm).resolve_left aux_sym_8036)⟩

theorem alg_hom_complex_ne_zero_lem_3 (M : aux_sym_5046 n ℚ) {μ : ℂ} (hμ : μ ∈ aux_sym_638 M) : ∃ z : Fin n → ℂ, z ≠ 0 ∧ M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z := by
  have hb' := (mem_rootSet.1 hμ).2
  have hch : eval μ ((M.map (algebraMap ℚ ℂ)).charpoly) = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly M
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  refine ⟨v, aux_sym_10642, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at aux_sym_6589
  rw [← aux_sym_6589]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem ne_zero_of_complex_lem_12 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : aux_sym_5046 n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {μ : ℂ} {z : Fin n → ℂ} (hz : M *ᵥ z = μ • z) :
    ∀ j, B.repr z j ≠ 0 → lam j = μ := by
  have h1 : M *ᵥ z = ∑ k, (B.repr z k * lam k) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB, smul_smul]
  have h2 : μ • z = ∑ k, (B.repr z k * μ) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have h3 : ∑ k, (B.repr z k * (lam k - μ)) • B k = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, hz, sub_self]
  intro j hj
  have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 j
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hj)

theorem eq_of_complex_lem_616 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : aux_sym_5046 n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {j : I} (hj : ∀ k, lam k = lam j → k = j) {z : Fin n → ℂ}
    (hz : M *ᵥ z = lam j • z) : z = B.repr z j • B j := by
  have hc := ne_zero_of_complex_lem_12 B hB hz
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    by_cases h : B.repr z k = 0
    · rw [h, zero_smul]
    · exact absurd (hj k (hc k h)) hk
  · simp

theorem alg_hom_aeval_eq_of_poly_lem_14 {A : aux_sym_5046 n ℚ} {P : ℚ[X]} (aux_sym_2439 : aeval (0 : ℚ) P = 1) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : A.map (algebraMap ℚ R) *ᵥ w = 0) : (aeval A P).map (algebraMap ℚ R) *ᵥ w = w := by
  rw [alg_hom_aeval_eq_of_poly_lem_24, aeval_eq_of_poly_lem_4 (μ := (0 : R)) (by rw [hw, zero_smul]) P, ← map_zero (algebraMap ℚ R),
    aeval_algebraMap_apply, aux_sym_2439, map_one, one_smul]

theorem eq_of_complex_lem_1109 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M N : aux_sym_5046 n ℂ}
    (h : ∀ j, M *ᵥ B j = N *ᵥ B j) : M = N :=
  Matrix.toLin'.injective (B.ext fun j => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

end h_step_18459

theorem aux_lem_11467 : auxDef_13919 := by
  classical
  intro D 𝔱 x hmax
  obtain ⟨⟨hx, hsub, hxr⟩, aux_sym_4296⟩ := hmax
  by_cases hn : D.n = 0
  · haveI : IsEmpty (Fin D.n) := by rw [hn]; exact Fin.isEmpty'
    have aux_sym_8367 : ∀ (R : Type) (u v : Fin D.n → R), u = v := fun _ u v => funext fun i => isEmptyElim i
    have aux_sym_10448 : ∀ (R : Type) (u v : aux_sym_5046 D.n R), u = v := fun _ u v => Matrix.ext fun i => isEmptyElim i
    refine ⟨1, ⟨⟨⟨fun a => aux_sym_10448 _ _ _, fun y hy => by rwa [aux_sym_8367 ℝ (_ *ᵥ y) y]⟩, by simp, fun a _ => aux_sym_8367 _ _ _⟩,
      fun a _ => by rw [aux_sym_8367 ℚ a 0]; exact 𝔱.zero_mem, ?_, by omega⟩,
      fun δ _ => ⟨0, aux_sym_10448 _ _ _⟩, ⟨0, aux_sym_10448 _ _ _⟩⟩
    exact separable_one.of_dvd (minpoly.dvd ℚ _ (aux_sym_10448 _ _ _))
  have hxp : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hx
  have hab : ∀ t ∈ 𝔱, ∀ u ∈ 𝔱, ad D.L ℚ t *ᵥ u = 0 := fun t ht u hu => (aux_sym_4296 u).1 hu t ht
  have ty : ∀ t ∈ 𝔱, ad D.L ℝ (aux_sym_8218 t) *ᵥ x = 0 := fun t u => aux_sym_6671.L.aux_sym_10238 (W := ⊥) (fun y v => by
    rw [aux_sym_6671.L.aux_eq_lem_7051, hab t u y v]; exact funext fun _ => Rat.cast_zero) x hxr
  have sk := fun t u (z : aux_sym_3583 D.n ℂ) (l : ℂ) =>
    aux_sym_6671.LT.aux_sym_3752 (x := z) (l := l) hxp ((aux_sym_6671.L.aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← aux_sym_6671.LT.aux_eq_lem_16066] at sk
  set H₀ : Submodule ℂ (aux_sym_3583 D.n ℂ) := Submodule.span ℂ (aux_sym_6671.LT.aux_sym_5937 D.n '' (𝔱 : Set (aux_sym_3583 D.n ℚ))) with h_step_265
  have hc : ∀ z, z ∈ H₀ ↔ ∀ t ∈ 𝔱, ad D.L ℂ (aux_sym_6671.LT.aux_sym_5937 D.n t) *ᵥ z = 0 := fun z =>
    (aux_sym_6671.L.aux_sym_4674 (R := ℂ)).trans ⟨fun k t u => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1
      fun φ => congrFun ((aux_sym_6671.LT.aux_sym_10566 (L := D.L) t ▸ aux_sym_6671.L.alg_hom_eq_of_linear_map_lem_4 φ _ z :).trans ((aux_sym_4296 _).1 (k φ) t u)) i,
      fun k φ => (aux_sym_4296 _).2 fun t u => by
        rw [← aux_sym_6671.L.alg_hom_eq_of_linear_map_lem_4, ← aux_sym_6671.LT.aux_sym_10566, k t u]; exact funext fun _ => φ.map_zero⟩
  have aux_sym_8385 : ∀ z, z ∈ H₀ → ∀ u ∈ H₀, ad D.L ℂ u *ᵥ z = 0 := by
    intro z hz u hu
    have k := (hc z).1 hz
    rw [h_step_265] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨t, ht, rfl⟩ := hu; exact k t ht
    | zero => rw [aux_sym_6671.L.aux_eq_zero_lem_1359, Matrix.zero_mulVec]
    | add u v _ _ hu aux_sym_6589 => rw [aux_sym_6671.L.aux_sym_5935, Matrix.add_mulVec, hu, aux_sym_6589, add_zero]
    | smul c u _ hu => rw [aux_sym_6671.L.aux_sym_8511, Matrix.smul_mulVec, hu, smul_zero]
  have h_step_6653 : ∀ u ∈ H₀, ∀ v ∈ H₀, ad D.L ℂ u *ᵥ v = 0 := fun u hu v aux_sym_6589 => aux_sym_8385 v aux_sym_6589 u hu
  have ha' : ∀ y, (∀ u ∈ H₀, ad D.L ℂ u *ᵥ (ad D.L ℂ u *ᵥ y) = 0) → y ∈ H₀ := fun y k =>
    (hc y).2 fun t u => (sk t u y 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩))
  have hxH : aux_sym_135 x ∈ H₀ := (hc _).2 fun t u => by
    rw [aux_sym_6671.LT.aux_eq_lem_16066, aux_sym_6671.L.complex_eq_lem_106, ← aux_sym_6671.L.eq_of_matrix_lem_759, ty t u]; exact funext fun _ => Complex.ofReal_zero
  have h_step_48869 : ∀ v : aux_sym_3583 D.n ℚ, aux_sym_6671.LT.aux_sym_5937 D.n v = 0 → v = 0 := fun v h => funext fun i => by
    have := congrFun h i; simpa [aux_sym_6671.LT.aux_sym_5937] using this
  have h_step_39417 : ∀ δ : aux_sym_5046 D.n ℚ, (∀ t ∈ 𝔱, δ *ᵥ t = t) → ∀ z ∈ H₀, δ.map (algebraMap ℚ ℂ) *ᵥ z = z := by
    intro δ hδ z hz
    rw [h_step_265] at hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, ht, rfl⟩ := hu
      calc _ = aux_sym_6671.LT.aux_sym_5937 D.n (δ *ᵥ t) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ t i).symm
        _ = _ := by rw [hδ t ht]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu aux_sym_6589 => rw [Matrix.mulVec_add, hu, aux_sym_6589]
    | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
  letI := aux_sym_6671.LT.aux_sym_8942 D.L ℂ
  letI := aux_sym_6671.LT.la D.L ℂ
  haveI : LieAlgebra.IsKilling ℂ (aux_sym_3583 D.n ℂ) := aux_sym_6671.LT.aux_lem_29580 D.L ℂ hxp
  let H : LieSubalgebra ℂ (aux_sym_3583 D.n ℂ) :=
    { toSubmodule := H₀
      lie_mem' := fun {u v} hu aux_sym_6589 => by
        show ad D.L ℂ u *ᵥ v ∈ H₀
        rw [h_step_6653 u hu v aux_sym_6589]; exact H₀.zero_mem }
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (h_step_6653 _ u.2 _ v.2)⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => ha' y fun u k =>
    h_step_6653 u k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m u k)) H.le_normalizer⟩
  haveI : IsAddTorsionFree (aux_sym_3583 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) :=
    ⟨_, inferInstance, (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, B, w, W⟩ := aux_sym_6671.LT.complex_exists_lem_5 b

  choose α hα using fun k => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp k)
  replace hα : ∀ k (h : H), b.baseSupp k h = α k h := fun k h => (LinearMap.congr_fun (hα k) h).symm
  set V : Finset (ι → ℤ) := ((Finset.univ ×ˢ Finset.univ).image (fun p : I × I => w p.1 - w p.2) ∪
    Finset.univ.image w).filter (· ≠ 0) with hV
  let f : (ι → ℤ) → (aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ) := fun v => ∑ k, ((v k : ℤ) : ℂ) • α k
  let g : (ι → ℤ) → (𝔱 →ₗ[ℚ] ℂ) := fun v => ((f v).restrictScalars ℚ) ∘ₗ (aux_sym_6671.LT.aux_sym_5937 D.n) ∘ₗ 𝔱.subtype
  have hfv : ∀ v z, f v z = ∑ k, ((v k : ℤ) : ℂ) * α k z := fun v z => by
    simp [f, LinearMap.sum_apply]
  have hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤ := by
    intro v aux_sym_6589 htop
    have aux_sym_10642 : v ≠ 0 := (Finset.mem_filter.1 aux_sym_6589).2
    obtain ⟨h, hh⟩ := aux_sym_6671.LT.eq_of_complex_lem_22 b (fun k => ((v k : ℤ) : ℂ))
    have h_step_17180 : ∀ z ∈ H₀, f v z = 0 := by
      intro z hz
      rw [h_step_265] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨t, ht⟩ : 𝔱) ∈ LinearMap.ker (g v))
      | zero => exact map_zero _
      | add u v' _ _ hu hv' => rw [map_add, hu, hv', add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have e1 := h_step_17180 h.1 h.2
    rw [hfv] at e1
    have e2 : ((∑ k, v k * v k : ℤ) : ℂ) = 0 := by
      rw [← e1]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hα, hh]
    have aux_sym_7858 : ∑ k, v k * v k = 0 := by exact_mod_cast e2
    apply aux_sym_10642; funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).1 aux_sym_7858 k (Finset.mem_univ _)
    simpa using this
  obtain ⟨a', -, ha'⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℚ) (M := 𝔱)
    (Finset.univ : Finset V) (fun v => LinearMap.ker (g v.1)) (fun v => hg v.1 v.2)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _))
  have h_step_13826 : ∀ v ∈ V, f v (aux_sym_6671.LT.aux_sym_5937 D.n a'.1) ≠ 0 := fun v aux_sym_6589 h0 =>
    ha' (Set.mem_iUnion₂.2 ⟨⟨v, aux_sym_6589⟩, Finset.mem_univ _, (LinearMap.mem_ker.2 h0 : a' ∈ LinearMap.ker (g v))⟩)
  set a : aux_sym_3583 D.n ℚ := a'.1 with h_step_6211
  have ha : a ∈ 𝔱 := a'.2
  set hA : H := ⟨aux_sym_6671.LT.aux_sym_5937 D.n a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ with aux_sym_1977
  set lam : I → ℂ := fun j => ∑ k, ((w j k : ℤ) : ℂ) * b.baseSupp k hA with aux_sym_6910
  have h_step_44975 : ∀ j, lam j = f (w j) (aux_sym_6671.LT.aux_sym_5937 D.n a) := fun j => by
    rw [hfv]; exact Finset.sum_congr rfl fun k _ => by rw [hα]
  have h_step_54826 : ∀ j j', w j ≠ w j' → lam j ≠ lam j' := by
    intro j j' aux_sym_8036 heq
    have aux_sym_6589 : w j - w j' ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, j'), by simp, rfl⟩),
      sub_ne_zero.2 aux_sym_8036⟩
    apply h_step_13826 _ aux_sym_6589
    have e : f (w j - w j') (aux_sym_6671.LT.aux_sym_5937 D.n a) = lam j - lam j' := by
      rw [h_step_44975, h_step_44975, hfv, hfv, hfv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [e, heq, sub_self]
  have hnz : ∀ j, w j ≠ 0 → lam j ≠ 0 := by
    intro j aux_sym_8036 heq
    have aux_sym_6589 : w j ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), aux_sym_8036⟩
    exact h_step_13826 _ aux_sym_6589 (by rw [← h_step_44975]; exact heq)
  have h_step_8882 : ∀ j, ad D.L ℂ (aux_sym_6671.LT.aux_sym_5937 D.n a) *ᵥ B j = lam j • B j := fun j => W.aux_sym_7358 hA j
  have h_step_30459 : (ad D.L ℚ a).map (algebraMap ℚ ℂ) = ad D.L ℂ (aux_sym_6671.LT.aux_sym_5937 D.n a) := (aux_sym_6671.LT.aux_sym_10566 a).symm
  have h_step_1233 : ∀ j, (ad D.L ℚ a).map (algebraMap ℚ ℂ) *ᵥ B j = lam j • B j := fun j => by rw [h_step_30459]; exact h_step_8882 j
  have hr : ∀ j, lam j ∈ aux_sym_638 (ad D.L ℚ a) := fun j => mem_of_alg_hom_complex_lem_2 _ (B.ne_zero j) (h_step_1233 j)

  set A := ad D.L ℚ a with h_step_53407
  have aux_sym_4120 := minpoly.ne_zero (aux_lem_17650 A)
  obtain ⟨P, h_step_1538, hP⟩ := aux_sym_6671.aux_sym_2902.GaloisPolyNs.aux_sym_4076 (minpoly ℚ A) aux_sym_4120
  set δ₀ := aeval A P with hδ₀
  have h_step_53108 : δ₀.map (algebraMap ℚ ℂ) = aeval (A.map (algebraMap ℚ ℂ)) P := alg_hom_aeval_eq_of_poly_lem_24 A P
  have h_step_49986 : ∀ j, δ₀.map (algebraMap ℚ ℂ) *ᵥ B j = aeval (lam j) P • B j := fun j => by
    rw [h_step_53108]; exact aeval_eq_of_poly_lem_4 (h_step_1233 j) P
  obtain ⟨t₀, ht₀, h_step_21500⟩ : ∃ t ∈ 𝔱, t ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have i0 : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (Pi.single i0 (1 : ℚ) : aux_sym_3583 D.n ℚ) ∈ 𝔱 := (aux_sym_4296 _).2 fun t ht => by
      rw [hcon t ht, aux_sym_6671.L.aux_eq_zero_lem_1359, Matrix.zero_mulVec]
    have := congrFun (hcon _ hm) i0
    simp at this
  have h_step_33469 : (0 : ℂ) ∈ aux_sym_638 A := by
    refine mem_of_alg_hom_complex_lem_2 A (z := aux_sym_6671.LT.aux_sym_5937 D.n t₀) (fun h => h_step_21500 (h_step_48869 _ h)) ?_
    rw [h_step_30459, ← aux_sym_6671.LT.complex_eq_lem_688, hab a ha t₀ ht₀, map_zero, zero_smul]
  have hP0 : aeval (0 : ℂ) P = 1 := by
    have := (hP 0 h_step_33469).2 0 h_step_33469 (by rwa [add_zero])
    rw [add_zero] at this
    exact (mul_eq_left₀ (hP 0 h_step_33469).1).1 this.symm
  have aux_sym_2439 : aeval (0 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, hP0, map_one]
  have h_step_36210 : ∀ u, δ₀ * ad D.L ℚ u = ad D.L ℚ (δ₀ *ᵥ u) * δ₀ := by
    have hF : matrixLinearMapDef_20 D.L (δ₀.map (algebraMap ℚ ℂ)) = 0 := by
      refine B.ext fun j => ?_
      rw [LinearMap.zero_apply]
      refine Matrix.toLin'.injective (B.ext fun j' => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, eq_of_matrix_lem_348, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_step_49986, h_step_49986, aux_sym_6671.L.aux_sym_8511, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, sub_eq_zero]
      by_cases h0 : ad D.L ℂ (B j) *ᵥ B j' = 0
      · rw [h0, Matrix.mulVec_zero, smul_zero]
      have hb := complex_eq_lem_260 D.L (h_step_8882 j) (h_step_8882 j')
      rw [← h_step_30459] at hb
      rw [h_step_53108, aeval_eq_of_poly_lem_4 hb, (hP _ (hr j)).2 _ (hr j') (mem_of_alg_hom_complex_lem_2 A h0 hb)]
    intro u
    have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (u i))) hF
    simp only [eq_of_matrix_lem_348, LinearMap.zero_apply, sub_eq_zero] at e
    rw [← eq_of_ring_hom_lem_89,
      show (δ₀.map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (u i)) =
        fun i => algebraMap ℚ ℂ ((δ₀ *ᵥ u) i) from
        funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ u k).symm,
      ← eq_of_ring_hom_lem_89, ← Matrix.map_mul, ← Matrix.map_mul] at e
    exact Matrix.map_injective (algebraMap ℚ ℂ).injective e
  have aux_sym_6395 : δ₀.det ≠ 0 := det_aeval_ne_zero_of_poly_lem_2 fun b hb => (hP b hb).1
  have hAx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
    rw [eq_of_ring_hom_lem_89]
    have : (fun i => algebraMap ℚ ℝ (a i)) = aux_sym_8218 a := funext fun i => by simp [aux_sym_8218]
    rw [this]; exact ty a ha
  have hfx : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by rw [alg_hom_eq_lem_254]; exact alg_hom_aeval_eq_of_poly_lem_14 aux_sym_2439 hAx
  have h_step_35187 : ∀ t ∈ 𝔱, δ₀ *ᵥ t = t := fun t ht => by
    have := alg_hom_aeval_eq_of_poly_lem_14 (R := ℚ) (w := t) aux_sym_2439 (by simpa using hab a ha t ht)
    simpa using this
  have h_step_44787 : aux_sym_4504.AuxNs742 D 𝔱 δ₀ := ⟨(of_det_lem_11 D hx h_step_36210 aux_sym_6395 hfx).2.2, aux_sym_6395, h_step_35187⟩
  have h_step_50025 : (minpoly ℚ δ₀).Separable := (aux_lem_17454 D x hx δ₀ h_step_36210 aux_sym_6395 hfx).2.1
  have hwl : ∀ j j', lam j = lam j' → w j = w j' := fun j j' h => by
    by_contra aux_sym_8036; exact h_step_54826 j j' aux_sym_8036 h
  have hPl : ∀ j j', aeval (lam j) P = aeval (lam j') P → w j = w j' := fun j j' h => hwl j j' (h_step_1538 (hr j) (hr j') h)
  have h_step_11070 : ∀ j, aeval (lam j) P ∈ aux_sym_638 δ₀ := fun j => mem_of_alg_hom_complex_lem_2 δ₀ (B.ne_zero j) (h_step_49986 j)
  have h_step_33979 : ∀ v, δ₀ *ᵥ v = v → v ∈ 𝔱 := by
    intro v aux_sym_6589
    have hvc : δ₀.map (algebraMap ℚ ℂ) *ᵥ aux_sym_6671.LT.aux_sym_5937 D.n v = (1 : ℂ) • aux_sym_6671.LT.aux_sym_5937 D.n v := by
      rw [one_smul]
      calc _ = aux_sym_6671.LT.aux_sym_5937 D.n (δ₀ *ᵥ v) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ v i).symm
        _ = _ := by rw [aux_sym_6589]
    have aux_sym_8282 := ne_zero_of_complex_lem_12 B h_step_49986 hvc
    have hmem : aux_sym_6671.LT.aux_sym_5937 D.n v ∈ H₀ := by
      rw [← B.sum_repr (aux_sym_6671.LT.aux_sym_5937 D.n v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : B.repr (aux_sym_6671.LT.aux_sym_5937 D.n v) j = 0
      · rw [h, zero_smul]; exact H₀.zero_mem
      · have e1 : aeval (lam j) P = aeval (0 : ℂ) P := by rw [aux_sym_8282 j h, hP0]
        have e2 : lam j = 0 := h_step_1538 (hr j) h_step_33469 e1
        have aux_sym_7858 : w j = 0 := by by_contra hw; exact hnz j hw e2
        exact H₀.smul_mem _ (W.tor j aux_sym_7858)
    refine (aux_sym_4296 v).2 fun t ht => h_step_48869 _ ?_
    rw [aux_sym_6671.LT.complex_eq_lem_688]; exact (hc _).1 hmem t ht
  have h_step_40890 : D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 := by
    have hI : Fintype.card I = D.n := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    have hz := W.card
    have hrk := aux_sym_6671.LT.finrank_complex_eq_lem_23 b
    have hle : Module.finrank ℂ H₀ ≤ Module.finrank ℚ 𝔱 := by
      set e := Module.finBasis ℚ 𝔱
      have aux_sym_2720 : H₀ ≤ Submodule.span ℂ (Set.range fun i => aux_sym_6671.LT.aux_sym_5937 D.n (e i : aux_sym_3583 D.n ℚ)) := by
        rw [h_step_265, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        have ht' : t = ∑ i, e.repr ⟨t, ht⟩ i • (e i : aux_sym_3583 D.n ℚ) := by
          have := congrArg Subtype.val (e.sum_repr ⟨t, ht⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at this
          exact this.symm
        rw [ht', map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc Module.finrank ℂ H₀ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => aux_sym_6671.LT.aux_sym_5937 D.n (e i : aux_sym_3583 D.n ℚ))) :=
            Submodule.finrank_mono aux_sym_2720
        _ ≤ Fintype.card (Fin (Module.finrank ℚ 𝔱)) := finrank_range_le_card _
        _ = _ := Fintype.card_fin _
    have hH : Module.finrank ℂ H.toSubmodule = Module.finrank ℂ H₀ := rfl
    have h_step_55030 : 0 < Fintype.card ι := by
      rw [← hrk, hH]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Submodule.subset_span ⟨t₀, ht₀, rfl⟩⟩,
        fun h => h_step_21500 (h_step_48869 _ (congrArg Subtype.val h))⟩
    obtain ⟨j₀, aux_sym_1391⟩ : ∃ j, w j = 0 := by
      by_contra hcon; push_neg at hcon
      have : (Finset.univ.filter fun j => w j = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hcon j
      omega
    set T := Finset.univ.filter fun j => w j ≠ 0 with hT
    have h_step_13241 : T.card + Fintype.card ι = D.n := by
      rw [← hz, ← hI, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hinj : Set.InjOn (fun j => aeval (lam j) P) (insert j₀ T : Finset I) := by
      intro j hj j' hj' h
      have e := hPl j j' h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hT, Finset.mem_filter] at hj hj'
      by_cases hw : w j = 0
      · rcases hj with rfl | hj; rcases hj' with rfl | hj'
        · rfl
        · exact absurd (e.symm.trans hw) hj'.2
        · exact absurd hw hj.2
      · exact W.inj j j' e hw
    have hsub : (insert j₀ T).image (fun j => aeval (lam j) P) ⊆ ((minpoly ℚ δ₀).aroots ℂ).toFinset := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (aux_lem_17650 δ₀), (mem_rootSet.1 (h_step_11070 j)).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp [hT, aux_sym_1391])] at h1
    have h2 : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ (minpoly ℚ δ₀).natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
    omega

  have h_step_49751 : ∀ δ, aux_sym_4504.AuxNs742 D 𝔱 δ → ∃ Q : ℚ[X], δ = aeval δ₀ Q := by
    intro δ hδ
    obtain ⟨⟨h_step_48822, -⟩, -, h_step_29547⟩ := hδ
    have aux_sym_7610 : δ * A = A * δ := by rw [h_step_53407, h_step_48822 a, h_step_29547 a ha]
    have h_step_20714 : ∀ z, ad D.L ℂ (aux_sym_6671.LT.aux_sym_5937 D.n a) *ᵥ (δ.map (algebraMap ℚ ℂ) *ᵥ z) =
        δ.map (algebraMap ℚ ℂ) *ᵥ (ad D.L ℂ (aux_sym_6671.LT.aux_sym_5937 D.n a) *ᵥ z) := fun z => by
      rw [← h_step_30459, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, aux_sym_7610]
    have hact : ∀ j, ∃ c : ℂ, δ.map (algebraMap ℚ ℂ) *ᵥ B j = c • B j ∧ (w j = 0 → c = 1) := by
      intro j
      by_cases hw : w j = 0
      · exact ⟨1, by rw [one_smul]; exact h_step_39417 δ h_step_29547 (B j) (W.tor j hw), fun _ => rfl⟩
      · refine ⟨_, eq_of_complex_lem_616 B h_step_8882 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw)) ?_,
          fun h => absurd h hw⟩
        rw [h_step_20714, h_step_8882, Matrix.mulVec_smul]
    choose c h_step_30259 hc1 using hact
    let F : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then c h.choose else 0
    have hFc : ∀ j, F (aeval (lam j) P) = c j := by
      intro j
      have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
      simp only [F, dif_pos h]
      have hw := hPl _ _ h.choose_spec
      by_cases h0 : w j = 0
      · rw [hc1 _ (hw.trans h0), hc1 _ h0]
      · rw [W.inj _ _ hw (by rwa [hw])]
    have hroots : ∀ μ ∈ aux_sym_638 δ₀, ∃ j, aeval (lam j) P = μ := by
      intro μ hμ
      obtain ⟨z, h_step_18726, hz⟩ := alg_hom_complex_ne_zero_lem_3 δ₀ hμ
      obtain ⟨j, hj⟩ : ∃ j, B.repr z j ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply h_step_18726
        rw [← B.sum_repr z]; simp [hcon]
      exact ⟨j, ne_zero_of_complex_lem_12 B h_step_49986 hz j hj⟩
    have hequiv : ∀ σ : aux_sym_5908, ∀ μ ∈ (minpoly ℚ δ₀).rootSet ℂ, σ (F μ) = F (σ μ) := by
      intro σ μ hμ
      obtain ⟨j, rfl⟩ := hroots μ hμ
      have h_step_31218 : A.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (lam j) • (σ ∘ B j) := by
        rw [← alg_hom_complex_eq_of_ring_hom_lem, h_step_1233 j, aux_sym_6671.LT.aux_eq_lem_16489]
      have h_step_41279 : σ ∘ B j ≠ 0 := aux_sym_6671.LT.aux_lem_14509 σ (B.ne_zero j)
      obtain ⟨k, hk⟩ : ∃ k, B.repr (σ ∘ B j) k ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply h_step_41279
        rw [← B.sum_repr (σ ∘ B j)]; simp [hcon]
      have hlk : lam k = σ (lam j) := ne_zero_of_complex_lem_12 B h_step_1233 h_step_31218 k hk
      rw [aux_sym_5461, ← hlk, hFc, hFc]
      by_cases hwk : w k = 0
      · have h_step_12740 : lam k = 0 := by simp [aux_sym_6910, hwk]
        have hlj : lam j = 0 := by rw   [h_step_12740] at hlk; exact (map_eq_zero σ).1 hlk.symm
        have h_step_10780 : w j = 0 := by by_contra hw; exact hnz j hw hlj
        rw [hc1 j h_step_10780, hc1 k hwk, map_one]
      · have h_step_39849 := eq_of_complex_lem_616 B h_step_1233 (j := k)
          (fun k' hk' => W.inj k' k (hwl k' k hk') (by rw [hwl k' k hk']; exact hwk)) (z := σ ∘ B j) (by rw [hlk]; exact h_step_31218)
        have e1 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (c j) • (σ ∘ B j) := by
          rw [← alg_hom_complex_eq_of_ring_hom_lem, h_step_30259, aux_sym_6671.LT.aux_eq_lem_16489]
        have e2 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = c k • (σ ∘ B j) := by
          conv_lhs => rw [h_step_39849]
          rw [Matrix.mulVec_smul, h_step_30259, smul_smul, mul_comm, ← smul_smul, ← h_step_39849]
        exact smul_left_injective ℂ h_step_41279 (e1.symm.trans e2)
    obtain ⟨Q, hQ⟩ := aux_decl_478 (minpoly ℚ δ₀) F hequiv
    refine ⟨Q, Matrix.map_injective (algebraMap ℚ ℂ).injective (eq_of_complex_lem_1109 B fun j => ?_)⟩
    show δ.map (algebraMap ℚ ℂ) *ᵥ B j = (aeval δ₀ Q).map (algebraMap ℚ ℂ) *ᵥ B j
    rw [h_step_30259, alg_hom_aeval_eq_of_poly_lem_24, aeval_eq_of_poly_lem_4 (h_step_49986 j) Q, hQ _ (h_step_11070 j), hFc]
  have h_step_50064 : ∀ z, ad D.L ℂ (aux_sym_6671.LT.aux_sym_5937 D.n a) *ᵥ (ad D.L ℂ (aux_sym_135 x) *ᵥ z) =
      ad D.L ℂ (aux_sym_135 x) *ᵥ (ad D.L ℂ (aux_sym_6671.LT.aux_sym_5937 D.n a) *ᵥ z) := fun z => by
    rw [aux_sym_6671.L.aux_sym_211, (hc _).1 hxH a ha, aux_sym_6671.L.aux_eq_zero_lem_1359, Matrix.zero_mulVec, zero_add]
  have h_step_5676 : ∀ j, ∃ d : ℂ, ad D.L ℂ (aux_sym_135 x) *ᵥ B j = d • B j ∧ (w j = 0 → d = 0) := by
    intro j
    by_cases hw : w j = 0
    · exact ⟨0, by rw [zero_smul]; exact h_step_6653 _ hxH _ (W.tor j hw), fun _ => rfl⟩
    · exact ⟨_, eq_of_complex_lem_616 B h_step_8882 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw))
        (by rw [h_step_50064, h_step_8882, Matrix.mulVec_smul]), fun h => absurd h hw⟩
  choose d h_step_33835 aux_sym_6653 using h_step_5676
  let G : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then d h.choose else 0
  have h_step_43943 : ∀ j, G (aeval (lam j) P) = d j := by
    intro j
    have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
    simp only [G, dif_pos h]
    have hw := hPl _ _ h.choose_spec
    by_cases h0 : w j = 0
    · rw [aux_sym_6653 _ (hw.trans h0), aux_sym_6653 _ h0]
    · rw [W.inj _ _ hw (by rwa [hw])]
  set S : Finset ℂ := Finset.univ.image fun j => aeval (lam j) P
  refine ⟨δ₀, ⟨h_step_44787, h_step_33979, h_step_50025, h_step_40890⟩, h_step_49751, Lagrange.interpolate S id G, ?_⟩
  have hqc : AuxNs6498.aux_decl_38 δ₀ = δ₀.map (algebraMap ℚ ℂ) := by
    ext i j; show (((δ₀ i j : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (δ₀ i j); simp
  rw [hqc]
  refine eq_of_complex_lem_1109 B fun j => ?_
  show ad D.L ℂ (aux_sym_135 x) *ᵥ B j = _
  have aux_sym_10268 := Lagrange.eval_interpolate_at_node (s := S) (v := id) G (Set.injOn_id _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [id] at aux_sym_10268
  rw [h_step_33835, aeval_eq_of_poly_complex_lem_2 (h_step_49986 j), Polynomial.coe_aeval_eq_eval, aux_sym_10268, h_step_43943]

end aux_sym_6671.AuxNs5964
