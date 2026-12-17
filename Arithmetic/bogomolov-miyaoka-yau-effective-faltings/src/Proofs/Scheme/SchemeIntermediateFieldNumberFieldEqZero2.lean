import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs1602

open aux_sym_5167.AuxNs6291

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
theorem aux_sym_210 (P : aux_sym_9762 k F) : P.aux_sym_61 0 = 0 := by
  have h : P.localRingDef_6 0 = 0 := by
    unfold aux_sym_9762.localRingDef_6
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hb hm
    omega
  simp [aux_sym_9762.aux_sym_61, h, P.R.zero_mem]

theorem aux_lem_603 (hL : AuxNs2638) (P : aux_sym_9762 k F) : P.aux_sym_61 1 = 0 := by
  simpa using hL.fld_124 k F P 1 one_ne_zero

theorem aux_eq_lem_15486 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) :
    P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have h := hL.aux_sym_7194 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_603 hL] at h
  omega

theorem aux_lem_108 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.aux_sym_61 (a ^ n) = n * P.aux_sym_61 a := by
  induction n with
  | zero => simp [aux_lem_603 hL]
  | succ n ih =>
    rw [pow_succ, hL.aux_sym_7194 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_iff_lem_47 (hL : AuxNs2638) (P : aux_sym_9762 k F) (a : F) : a ∈ P.R ↔ P.aux_decl_218 0 a :=
  hL.aux_sym_1768 k F P a

theorem aux_sym_1014 (hL : AuxNs2638) (P : aux_sym_9762 k F) {m n : ℤ} {a b : F} (ha : P.aux_decl_218 m a)
    (hb : P.aux_decl_218 n b) : P.aux_decl_218 (m + n) (a * b) := by
  rcases ha with ha | ha
  · left; simp [ha]
  rcases hb with hb | hb
  · left; simp [hb]
  by_cases ha0 : a = 0
  · left; simp [ha0]
  by_cases aux_sym_989 : b = 0
  · left; simp [aux_sym_989]
  right
  rw [hL.aux_sym_7194 k F P a b ha0 aux_sym_989]
  omega

theorem aux_lem_26278 (hL : AuxNs2638) (P : aux_sym_9762 k F) {n : ℤ} {a b : F} (ha : P.aux_decl_218 n a)
    (hb : P.aux_decl_218 n b) : P.aux_decl_218 n (a + b) :=
  hL.aux_sym_3120 k F P n a b ha hb

omit [AuxNs699 k F] in
theorem aux_lem_27824 (P : aux_sym_9762 k F) {m n : ℤ} {a : F} (ha : P.aux_decl_218 m a) (h : n ≤ m) : P.aux_decl_218 n a := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (le_trans h ha)

theorem aux_sym_1816 (hL : AuxNs2638) (P : aux_sym_9762 k F) (c : k) : P.aux_decl_218 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [hL.fld_124 k F P c hc]

theorem alg_hom_lem_70 (hL : AuxNs2638) (P : aux_sym_9762 k F) {n : ℤ} (c : k) {a : F}
    (ha : P.aux_decl_218 n a) : P.aux_decl_218 n (algebraMap k F c * a) := by
  simpa using aux_sym_1014 hL P (aux_sym_1816 hL P c) ha

theorem aux_sym_7075 (hL : AuxNs2638) (P : aux_sym_9762 k F) {n : ℤ} {a : F} (ha : P.aux_decl_218 n a) :
    P.aux_decl_218 n (-a) := by
  have h := alg_hom_lem_70 hL P (-1) ha
  simpa using h

theorem aux_sym_3675 (hL : AuxNs2638) (P : aux_sym_9762 k F) {n : ℤ} {a b : F} (ha : P.aux_decl_218 n a)
    (hb : P.aux_decl_218 n b) : P.aux_decl_218 n (a - b) := by
  rw [sub_eq_add_neg]
  exact aux_lem_26278 hL P ha (aux_sym_7075 hL P hb)

theorem sum_mem_of_finset_lem_38 (hL : AuxNs2638) (P : aux_sym_9762 k F) {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.aux_decl_218 n (f i)) : P.aux_decl_218 n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P.aux_decl_218 n) (fun _ _ ha hb => aux_lem_26278 hL P ha hb) (Or.inl rfl) h

theorem aux_ne_zero_lem_777 (hL : AuxNs2638) (P : aux_sym_9762 k F) {t : F} (ht : P.aux_decl_218 1 t) :
    1 + t ≠ 0 ∧ P.aux_sym_61 (1 + t) = 0 := by
  have h1 : P.aux_decl_218 0 (1 : F) := by simpa using aux_sym_1816 hL P (1 : k)
  have aux_sym_8036 : 1 + t ≠ 0 := by
    intro h0
    have ht' : t = -1 := by linear_combination h0
    rcases ht with ht | ht
    · rw [ht] at ht'; exact one_ne_zero (neg_eq_zero.mp ht'.symm)
    · rw [ht', show (-1 : F) = algebraMap k F (-1) by simp,
        hL.fld_124 k F P (-1) (by simp)] at ht
      omega
  refine ⟨aux_sym_8036, ?_⟩
  have h0 : P.aux_decl_218 0 (1 + t) := aux_lem_26278 hL P h1 (aux_lem_27824 P ht (by norm_num))
  rcases h0 with h0 | h0
  · exact absurd h0 aux_sym_8036
  by_contra hc
  have h2 : P.aux_decl_218 1 (1 + t) := Or.inr (by omega)
  have h3 : P.aux_decl_218 1 ((1 + t) - t) := aux_sym_3675 hL P h2 ht
  simp only [add_sub_cancel_right] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [aux_lem_603 hL] at h3; omega

theorem aux_lem_242 (hL : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) (h : P.aux_sym_61 a = 0) :
    a⁻¹ ∈ P.R := by
  rw [aux_iff_lem_47 hL]
  right
  rw [aux_eq_lem_15486 hL P ha, h]
  simp

theorem alg_hom_ne_lem_9 (hL : AuxNs2638) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) (c : k) :
    z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, aux_sym_210] at hz; omega
  · rw [hL.fld_124 k F P c hc] at hz; omega

theorem aux_sym_1272 (hL : AuxNs2638) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (E : Derivation k F F) (hE : E z = 1) : ∀ f ∈ P.R, E f ∈ P.R := by
  have h := (hL.fld_264 k F P z (E.restrictScalars ℤ) 0 hz (by intro c; simp)).1
  intro f hf
  have := h.mpr (by simp [hE]) f hf
  simpa using this

theorem of_derivation_lem_51 (hL : AuxNs2638) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (E : Derivation k F F) (hE : E z = 1) {g : F} (hg : P.aux_decl_218 2 g) : P.aux_decl_218 1 (E g) := by
  by_cases hg0 : g = 0
  · left; simp [hg0]
  have h_step_18726 : z ≠ 0 := by rintro rfl; rw [aux_sym_210] at hz; omega
  set h := g / z ^ 2 with hh
  have hgh : g = z ^ 2 * h := by rw [hh]; field_simp
  have aux_sym_8602 : h ∈ P.R := by
    rw [aux_iff_lem_47 hL]
    right
    rcases hg with hg | hg
    · exact absurd hg hg0
    rw [hh, div_eq_mul_inv, hL.aux_sym_7194 k F P _ _ hg0 (inv_ne_zero (pow_ne_zero _ h_step_18726)),
      aux_eq_lem_15486 hL P (pow_ne_zero _ h_step_18726), aux_lem_108 hL P h_step_18726, hz]
    push_cast
    omega
  have h_step_29080 : E h ∈ P.R := aux_sym_1272 hL P hz E hE h aux_sym_8602
  have h_step_12426 : P.aux_decl_218 1 z := Or.inr (le_of_eq hz.symm)
  have aux_sym_4336 : E g = z * (algebraMap k F 2 * h + z * E h) := by
    rw [hgh, E.leibniz, E.leibniz_pow, hE]
    simp only [smul_eq_mul, map_ofNat]
    ring
  rw [aux_sym_4336]
  have h1 : P.aux_decl_218 0 (algebraMap k F 2 * h + z * E h) := by
    refine aux_lem_26278 hL P (alg_hom_lem_70 hL P 2 ((aux_iff_lem_47 hL P h).mp aux_sym_8602)) ?_
    simpa using aux_sym_1014 hL P (aux_lem_27824 P h_step_12426 (by norm_num)) ((aux_iff_lem_47 hL P _).mp h_step_29080)
  simpa using aux_sym_1014 hL P h_step_12426 h1

end Ord

section Lift

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F aux_sym_7787] [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F aux_sym_7787 K]

theorem aux_lem_19239 : Algebra.IsAlgebraic F aux_sym_7787 := by
  constructor
  intro x
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F

theorem aux_sym_143 (hS : AuxStruct70) (h_step_36822 : AuxNs2369.auxDef_3164 F K₀)
    (hadj : IntermediateField.adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤) (y : K) :
    y ∈ Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K)) := by
  have : Algebra.IsAlgebraic F aux_sym_7787 := aux_lem_19239
  have hP := (hS.fld_39 F K₀ aux_sym_7787 K h_step_36822 inferInstance hadj).1
  refine hP.out.inductionOn y ?_ ?_ ?_
  · intro m
    have : (IsScalarTower.toAlgHom F aux_sym_7787 K).toLinearMap m = m • (algebraMap K₀ K 1) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro s n hn
    rw [Algebra.smul_def]
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Submodule.subset_span ⟨s * t, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem aux_lem_24376 (W : ValuationSubring K₀) (hW : ∀ c : F, algebraMap F K₀ c ∈ W)
    (aux_sym_8036 : W ≠ ⊤) : ∃ P : aux_sym_9762 aux_sym_7787 K, P.R.comap (algebraMap K₀ K) = W := by
  have : Algebra.IsAlgebraic F aux_sym_7787 := aux_lem_19239
  set A := LocalSubring.map (algebraMap K₀ K) W.toLocalSubring with hA
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have h_step_51612 : ∀ a ∈ W, algebraMap K₀ K a ∈ A.toSubring := by
    intro a ha
    rw [hA, LocalSubring.map_toSubring]
    exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have h_step_5657 : ∀ a ∈ W, algebraMap K₀ K a ∈ B := fun a ha => hle (h_step_51612 a ha)
  have hcomap : B.comap (algebraMap K₀ K) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha => ?_, fun ha => h_step_5657 a ha⟩
    by_contra h_step_24638
    have ha0 : a ≠ 0 := by rintro rfl; exact h_step_24638 W.zero_mem
    have hinv : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left h_step_24638
    have hu : IsUnit (Subring.inclusion hle ⟨_, h_step_51612 _ hinv⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K₀ K a, ha⟩ ?_
      apply Subtype.ext
      simp [Subring.inclusion, map_inv₀, ha0]
    have := hloc
    obtain ⟨v, aux_sym_6589⟩ := (isUnit_of_map_unit (Subring.inclusion hle) _ hu).exists_right_inv
    have hv1 := congrArg Subtype.val aux_sym_6589
    simp only [Subring.coe_mul, Subring.coe_one, map_inv₀] at hv1
    have hv' : (v : K) = algebraMap K₀ K a :=
      ((inv_mul_eq_one₀ (by simpa using ha0)).mp hv1).symm
    have h_step_3190 : (v : K) ∈ Subring.map (algebraMap K₀ K) W.toLocalSubring.toSubring := by
      have h2 := v.2
      simp only [hA, LocalSubring.map_toSubring] at h2
      exact h2
    obtain ⟨x, hx, hxv⟩ := Subring.mem_map.mp h_step_3190
    rw [hv'] at hxv
    have hxa : x = a := (algebraMap K₀ K).injective hxv
    subst hxa
    exact h_step_24638 hx
  have hF : ∀ c : F, algebraMap F K c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F K₀ K]; exact h_step_5657 _ (hW c)
  have hQ : ∀ c : aux_sym_7787, algebraMap aux_sym_7787 K c ∈ B := by
    intro c
    obtain ⟨p, aux_sym_6094, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) c).isIntegral
    let g : F →+* B := (algebraMap F K).codRestrict B hF
    have hint : IsIntegral B (algebraMap aux_sym_7787 K c) := by
      refine ⟨p.map g, aux_sym_6094.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hg : (algebraMap B K).comp g = (algebraMap aux_sym_7787 K).comp (algebraMap F aux_sym_7787) := by
        ext x
        simp [g, ← IsScalarTower.algebraMap_apply]
      rw [hg, ← Polynomial.hom_eval₂, hp, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  refine ⟨{ R := B, alg_hom_fld_13 := hQ, ne_top := fun h => aux_sym_8036 ?_ }, hcomap⟩
  rw [← hcomap, h]
  ext
  simp [ValuationSubring.mem_comap]

end Lift

section h_step_48489

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F aux_sym_7787] [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F aux_sym_7787 K]

theorem aux_lem_381 [Algebra.IsPushout F K₀ aux_sym_7787 K] (P : aux_sym_9762 aux_sym_7787 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hy : ∀ Q : aux_sym_9762 aux_sym_7787 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R)
    (L : IntermediateField F aux_sym_7787) [FiniteDimensional F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (k' : Fin n → K₀)
    (hrep : y = ∑ i, algebraMap aux_sym_7787 K (b i : aux_sym_7787) * algebraMap K₀ K (k' i)) :
    ∀ i, algebraMap K₀ K (k' i) ∈ P.R := by
  classical
  have : Algebra.IsAlgebraic F aux_sym_7787 := aux_lem_19239
  have : IsAlgClosure F aux_sym_7787 := IsAlgClosure.mk inferInstance inferInstance
  have : Normal F aux_sym_7787 := IsAlgClosure.normal F aux_sym_7787
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  let ψ : (L →ₐ[F] aux_sym_7787) → (K →ₐ[F] K) := fun τ =>
    Algebra.pushoutDesc K (IsScalarTower.toAlgHom F K₀ K)
      ((IsScalarTower.toAlgHom F aux_sym_7787 K).comp (τ.liftNormal aux_sym_7787)) (fun _ _ => mul_comm _ _)
  have h_step_47212 : ∀ τ a, ψ τ (algebraMap K₀ K a) = algebraMap K₀ K a := fun τ a => by
    simp [ψ, Algebra.pushoutDesc_left]
  have h_step_12147 : ∀ τ (c : aux_sym_7787),
      ψ τ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (τ.liftNormal aux_sym_7787 c) := by
    intro τ c
    simp [ψ, Algebra.pushoutDesc_right]
  have h_step_10311 : ∀ τ (c : L), ψ τ (algebraMap aux_sym_7787 K (c : aux_sym_7787)) = algebraMap aux_sym_7787 K (τ c) := by
    intro τ c
    rw [h_step_12147]
    congr 1
    have := τ.liftNormal_commutes aux_sym_7787 c
    simpa using this
  have hmem : ∀ τ, ψ τ y ∈ P.R := by
    intro τ
    have hcomp : ((ψ τ : K →+* K)).comp (algebraMap K₀ K) = algebraMap K₀ K := by
      ext a; exact h_step_47212 τ a
    let Q : aux_sym_9762 aux_sym_7787 K :=
      { R := P.R.comap (ψ τ : K →+* K)
        alg_hom_fld_13 := fun c => by
          rw [ValuationSubring.mem_comap]
          have := h_step_12147 τ c
          simp only [RingHom.coe_coe] at this ⊢
          rw [this]
          exact P.alg_hom_fld_13 _
        ne_top := fun h => hW (by
          have h2 := congrArg (fun V => ValuationSubring.comap V (algebraMap K₀ K)) h
          simp only [ValuationSubring.comap_comap, hcomp] at h2
          rw [h2]
          ext
          simp [ValuationSubring.mem_comap]) }
    have hQ : Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) := by
      simp only [Q, ValuationSubring.comap_comap, hcomp]
    exact hy Q hQ
  have hψ : ∀ τ, ψ τ y = ∑ i, algebraMap aux_sym_7787 K (τ (b i)) * algebraMap K₀ K (k' i) := by
    intro τ
    rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, h_step_10311, h_step_47212]
  have hcard : Fintype.card (L →ₐ[F] aux_sym_7787) = n := by
    rw [AlgHom.card F L aux_sym_7787, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (L →ₐ[F] aux_sym_7787) := (Fintype.equivFinOfCardEq hcard).symm
  let M := Algebra.embeddingsMatrixReindex F aux_sym_7787 (⇑b) e
  have aux_sym_6395 : IsUnit M.det := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F aux_sym_7787 (⇑b) e
    have hd := Algebra.discr_not_zero_of_basis F b
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact hd ((map_eq_zero_iff _ (algebraMap F aux_sym_7787).injective).mp h)
  let f := algebraMap aux_sym_7787 K
  let v : Fin n → K := fun i => algebraMap K₀ K (k' i)
  have aux_sym_6589 : Matrix.vecMul v (M.map f) = fun j => ψ (e j) y := by
    funext j
    rw [hψ]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, v, f,
      Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinv : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M aux_sym_6395,
      Matrix.map_one f (map_zero f) (map_one f)]
  have aux_sym_3543 : v = Matrix.vecMul (Matrix.vecMul v (M.map f)) ((M⁻¹).map f) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  change v i ∈ P.R
  rw [aux_sym_3543, aux_sym_6589]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact sum_mem fun j _ => mul_mem (hmem (e j)) (P.alg_hom_fld_13 _)

theorem aux_lem_93 [Algebra.IsPushout F K₀ aux_sym_7787 K] (P : aux_sym_9762 aux_sym_7787 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hs : y ∈ Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K)))
    (hy : ∀ Q : aux_sym_9762 aux_sym_7787 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R) :
    ∃ (n : ℕ) (β : Fin n → aux_sym_7787) (k' : Fin n → K₀), (∀ i, algebraMap K₀ K (k' i) ∈ P.R) ∧
      y = ∑ i, algebraMap aux_sym_7787 K (β i) * algebraMap K₀ K (k' i) := by
  classical
  have : Algebra.IsAlgebraic F aux_sym_7787 := aux_lem_19239
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let L := IntermediateField.adjoin F (c.frange : Set aux_sym_7787)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have aux_sym_10160 : ∀ j, c j ∈ L := by
    intro j
    by_cases h0 : c j = 0
    · rw [h0]; exact L.zero_mem
    · exact IntermediateField.subset_adjoin F _ (Finsupp.mem_frange.mpr ⟨h0, j, rfl⟩)
  let b := Module.finBasis F L
  let r : K₀ → Fin (Module.finrank F L) → F := fun j => b.repr ⟨c j, aux_sym_10160 j⟩
  let k' : Fin (Module.finrank F L) → K₀ :=
    fun i => ∑ j ∈ c.support, algebraMap F K₀ (r j i) * j
  have hcj : ∀ j, c j = ∑ i, r j i • (b i : aux_sym_7787) := by
    intro j
    have := congrArg (fun x : L => (x : aux_sym_7787)) (b.sum_repr ⟨c j, aux_sym_10160 j⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  have hrep : y = ∑ i, algebraMap aux_sym_7787 K (b i : aux_sym_7787) * algebraMap K₀ K (k' i) := by
    rw [← hc, Finsupp.sum]
    simp only [k', map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hcj j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F aux_sym_7787 K,
      IsScalarTower.algebraMap_apply F K₀ K]
    ring
  exact ⟨_, fun i => (b i : aux_sym_7787), k', aux_lem_381 P hW y hy L b k' hrep, hrep⟩

variable [AuxNs699 aux_sym_7787 K]

theorem alg_hom_comap_ne_lem (hL : AuxNs2638) (X : Frame aux_sym_7787 K)
    (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : aux_sym_9762 aux_sym_7787 K) :
    ∃ Q : aux_sym_9762 aux_sym_7787 K, Q.R.comap (algebraMap K₀ K) ≠ P.R.comap (algebraMap K₀ K) := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hnc : ∀ c : aux_sym_7787, X.x ≠ algebraMap aux_sym_7787 K c := by
    intro c hc
    have := X.hD
    rw [hc, X.D.map_algebraMap] at this
    exact zero_ne_one this
  obtain ⟨g₀, h_step_32700, h_step_15714⟩ : ∃ g₀ : K₀, algebraMap K₀ K g₀ ∈ P.R ∧
      ∀ c : aux_sym_7787, algebraMap K₀ K g₀ ≠ algebraMap aux_sym_7787 K c := by
    by_cases hxP : X.x ∈ P.R
    · exact ⟨x₀, by rw [hx₀]; exact hxP, by rw [hx₀]; exact hnc⟩
    · refine ⟨x₀⁻¹, ?_, ?_⟩
      · rw [map_inv₀, hx₀]; exact (P.R.mem_or_inv_mem X.x).resolve_left hxP
      · intro c hc
        rw [map_inv₀, hx₀] at hc
        apply hnc c⁻¹
        rw [map_inv₀, ← hc, inv_inv]
  have hno : ¬ ∀ Q : aux_sym_9762 aux_sym_7787 K, Q.aux_decl_218 0 (algebraMap K₀ K g₀) := by
    intro h
    obtain ⟨c, hc⟩ := hL.fld_1799 aux_sym_7787 K _ h
    exact h_step_15714 c hc
  push Not at hno
  obtain ⟨Q, hQ⟩ := hno
  refine ⟨Q, fun h => hQ ?_⟩
  rw [← aux_iff_lem_47 hL]
  have hg : g₀ ∈ P.R.comap (algebraMap K₀ K) := h_step_32700
  rw [← h] at hg
  exact hg

theorem aux_lem_47 [Algebra.IsPushout F K₀ aux_sym_7787 K] (hL : AuxNs2638)
    (h_step_26873 : ∀ y : K, y ∈ Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K)))
    (X : Frame aux_sym_7787 K) (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : aux_sym_9762 aux_sym_7787 K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) {z : K} (hz : P.aux_sym_61 z = 1)
    (E : Derivation aux_sym_7787 K K) (hE : E z = 1) :
    ∃ z₁ : K₀, algebraMap K₀ K z₁ ∈ P.R ∧ E (algebraMap K₀ K z₁) ≠ 0 ∧
      P.aux_sym_61 (E (algebraMap K₀ K z₁)) = 0 := by
  classical
  obtain ⟨Q₀, h_step_38679⟩ := alg_hom_comap_ne_lem hL X hx P
  have hQP : Q₀ ∉ ({P} : Finset (aux_sym_9762 aux_sym_7787 K)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact h_step_38679 rfl
  obtain ⟨y, h_step_49800, h_step_49566⟩ := hL.fld_2416 aux_sym_7787 K {P} Q₀ (fun _ => z) (fun _ => 2) hQP
  have hyz : P.aux_decl_218 2 (y - z) := h_step_49800 P (Finset.mem_singleton_self P)
  have h_step_27280 : z ∈ P.R := by rw [aux_iff_lem_47 hL]; right; rw [hz]; norm_num
  have hy : ∀ Q : aux_sym_9762 aux_sym_7787 K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R := by
    intro Q hQ
    by_cases h_step_49421 : Q = P
    · rw [h_step_49421]
      have h_step_17688 : y = z + (y - z) := by ring
      rw [h_step_17688]
      exact add_mem h_step_27280 ((aux_iff_lem_47 hL _ _).mpr (aux_lem_27824 P hyz (by norm_num)))
    · rw [aux_iff_lem_47 hL]
      refine h_step_49566 Q (by simpa using h_step_49421) ?_
      rintro rfl
      exact h_step_38679 hQ
  obtain ⟨n, β, k', hk', hrep⟩ := aux_lem_93 (F := F) P hW y (h_step_26873 y) hy
  have h_step_31300 : E y = 1 + E (y - z) := by rw [map_sub, hE]; ring
  obtain ⟨aux_sym_8036, h_step_26621⟩ := aux_ne_zero_lem_777 hL P (of_derivation_lem_51 hL P hz E hE hyz)
  rw [← h_step_31300] at aux_sym_8036 h_step_26621
  by_contra hcon
  push Not at hcon
  have aux_sym_3246 : ∀ i, P.aux_decl_218 1 (E (algebraMap K₀ K (k' i))) := by
    intro i
    have h0 : P.aux_decl_218 0 (E (algebraMap K₀ K (k' i))) :=
      (aux_iff_lem_47 hL _ _).mp (aux_sym_1272 hL P hz E hE _ (hk' i))
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · by_cases h_step_18726 : E (algebraMap K₀ K (k' i)) = 0
      · exact Or.inl h_step_18726
      · right
        have := hcon (k' i) (hk' i) h_step_18726
        omega
  have aux_sym_1561 : P.aux_decl_218 1 (E y) := by
    rw [hrep, map_sum]
    refine sum_mem_of_finset_lem_38 hL P _ _ fun i _ => ?_
    rw [E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    exact alg_hom_lem_70 hL P _ (aux_sym_3246 i)
  rcases aux_sym_1561 with h | h
  · exact aux_sym_8036 h
  · omega

theorem aux_decl_21 (hL : AuxNs2638) (hS : AuxStruct70) (h_step_36822 : AuxNs2369.auxDef_3164 F K₀)
    (X : Frame aux_sym_7787 K) (d : Derivation F K₀ K₀)
    (hadj : IntermediateField.adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤)
    (hx : X.x ∈ Set.range (algebraMap K₀ K))
    (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) (w : ℕ) (φ : K₀) :
    aux_sym_8954 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 := by
  classical
  have : Algebra.IsAlgebraic F aux_sym_7787 := aux_lem_19239
  have hP := (hS.fld_39 F K₀ aux_sym_7787 K h_step_36822 inferInstance hadj).1
  have h_step_26873 := aux_sym_143 hS h_step_36822 hadj
  have h_step_47192 : algebraMap K₀ K φ ∈ X.R w 0 ↔ ∀ P : aux_sym_9762 aux_sym_7787 K, ∀ z : K, P.aux_sym_61 z = 1 →
      P.aux_decl_218 ((w : ℤ) * P.aux_sym_61 (X.D z)) (algebraMap K₀ K φ) := by
    rw [Frame.R, hL.aux_sym_3971 aux_sym_7787 K]
    constructor
    · intro h P z hz
      have := h P
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.fld_1197 aux_sym_7787 K X P z hz] at this
      simpa using this
    · intro h P
      obtain ⟨z, hz⟩ := hL.fld_1474 aux_sym_7787 K P
      have := h P z hz
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.fld_1197 aux_sym_7787 K X P z hz]
      simpa using this
  rw [h_step_47192]
  have h_step_9502 : ∀ (P : aux_sym_9762 aux_sym_7787 K) (z : K), P.aux_sym_61 z = 1 → ∃ E : Derivation aux_sym_7787 K K,
      E z = 1 ∧ (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 := by
    intro P z hz
    obtain ⟨E, hE⟩ := hL.aux_sym_4124 aux_sym_7787 K z (alg_hom_ne_lem_9 hL P hz)
    have h1 := hL.fld_949 aux_sym_7787 K E X.D z hE
    have hDE : ∀ f, X.D f = X.D z * E f := fun f => by
      have := DFunLike.congr_fun h1 f
      simpa using this
    refine ⟨E, hE, hDE, fun h0 => ?_⟩
    have h2 := X.hD
    rw [hDE, h0, zero_mul] at h2
    exact zero_ne_one h2
  constructor
  · intro hreg P z hz
    obtain ⟨E, hE, hDE, hDz⟩ := h_step_9502 P z hz
    obtain ⟨z₁, hz₁, c, hc, hφ⟩ := hreg (P.R.comap (algebraMap K₀ K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F aux_sym_7787 K]
      exact P.alg_hom_fld_13 _)
    rw [ValuationSubring.mem_comap] at hz₁ hc
    have aux_sym_4336 : algebraMap K₀ K φ =
        X.D z ^ w * (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) := by
      rw [hφ, map_mul, map_pow, ← hD, hDE]; ring
    rw [aux_sym_4336]
    have h2 : P.aux_decl_218 0 (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) :=
      (aux_iff_lem_47 hL _ _).mp (mul_mem hc (P.R.pow_mem (aux_sym_1272 hL P hz E hE _ hz₁) _))
    have h1 : P.aux_decl_218 ((w : ℤ) * P.aux_sym_61 (X.D z)) (X.D z ^ w) := Or.inr (by rw [aux_lem_108 hL P hDz])
    simpa using aux_sym_1014 hL P h1 h2
  · intro h W hW
    by_cases h_step_25290 : W = ⊤
    · obtain ⟨x₀, hx₀⟩ := hx
      have aux_sym_1538 : d x₀ = 1 := by
        apply (algebraMap K₀ K).injective
        rw [← hD, hx₀, X.hD, map_one]
      refine ⟨x₀, by rw [h_step_25290]; exact ValuationSubring.mem_top _, φ,
        by rw [h_step_25290]; exact ValuationSubring.mem_top _, by rw [aux_sym_1538]; simp⟩
    obtain ⟨P, h_step_42658⟩ := aux_lem_24376 (K := K) W hW h_step_25290
    obtain ⟨z, hz⟩ := hL.fld_1474 aux_sym_7787 K P
    obtain ⟨E, hE, hDE, hDz⟩ := h_step_9502 P z hz
    obtain ⟨z₁, hz₁, h_step_4308, h_step_37882⟩ :=
      aux_lem_47 (F := F) hL h_step_26873 X hx P (by rw [h_step_42658]; exact h_step_25290) hz E hE
    have h_step_24935 : algebraMap K₀ K (d z₁) = X.D z * E (algebraMap K₀ K z₁) := by rw [← hD, hDE]
    have h_step_40312 : d z₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_step_24935
      exact mul_ne_zero hDz h_step_4308 h_step_24935.symm
    refine ⟨z₁, by rw [← h_step_42658]; exact hz₁, φ / d z₁ ^ w, ?_,
      (div_mul_cancel₀ φ (pow_ne_zero w h_step_40312)).symm⟩
    have h1 : algebraMap K₀ K φ / X.D z ^ w ∈ P.R := by
      rw [aux_iff_lem_47 hL]
      by_cases h_step_1004 : algebraMap K₀ K φ = 0
      · left; rw [h_step_1004, zero_div]
      rcases h P z hz with h0 | h0
      · exact absurd h0 h_step_1004
      right
      rw [div_eq_mul_inv, hL.aux_sym_7194 aux_sym_7787 K P _ _ h_step_1004 (inv_ne_zero (pow_ne_zero _ hDz)),
        aux_eq_lem_15486 hL P (pow_ne_zero _ hDz), aux_lem_108 hL P hDz]
      linarith
    have h2 : (E (algebraMap K₀ K z₁))⁻¹ ^ w ∈ P.R := P.R.pow_mem (aux_lem_242 hL P h_step_4308 h_step_37882) _
    have h3 : algebraMap K₀ K (φ / d z₁ ^ w) =
        (algebraMap K₀ K φ / X.D z ^ w) * (E (algebraMap K₀ K z₁))⁻¹ ^ w := by
      rw [map_div₀, map_pow, h_step_24935, mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ w)]
    rw [← h_step_42658, ValuationSubring.mem_comap, h3]
    exact mul_mem h1 h2

end h_step_48489

end AuxNs1602

theorem AuxNs1602 : auxDef_14043 := by
  intro hL hS F K₀ _ _ _ _ h_step_36822 K _ _ _ _ _ _ _ _ X d hadj hx hD w φ
  exact AuxNs1602.aux_decl_21 hL hS h_step_36822 X d hadj hx hD w φ

end aux_sym_5167.AuxNs6225.Scheme
