module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AlgebraicGeometry Module IsLocalRing Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNs480

private theorem schemes_curves_mem_lem_212 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem schemes_curves_eq_of_inj_lem_8 {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem schemes_curves_eq_lem_202 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (matrix_linear_eq_lem_128 δ' u) = matrix_linear_eq_lem_128 δ fun i => ρ (u i) := by
  unfold matrix_linear_eq_lem_128
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem det_card_mem_of_submodule_matrix_lem {K : Type} [CommRing K] (S : Subring K) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

private theorem det_eq_of_matrix_lem_244 {R : Type} [CommRing R] {m n : ℕ} (l : Fin m ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ a ∉ Set.range l, ∀ b, M a b = if a = b then 1 else 0) :
    M.det = (M.submatrix l l).det := by
  classical
  let e : Fin m ⊕ {a // a ∉ Set.range l} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range l))
  have he₁ : ∀ i, e (Sum.inl i) = l i := fun i => rfl
  have he₂ : ∀ c, e (Sum.inr c) = c.1 := fun c => rfl
  have h₂₁ : (M.submatrix e e).toBlocks₂₁ = 0 := by
    ext c j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, he₁, he₂,
      Matrix.zero_apply]
    simp only [hM c.1 c.2, ite_eq_right_iff]
    exact fun h => absurd ⟨j, h.symm⟩ c.2
  have h₂₂ : (M.submatrix e e).toBlocks₂₂ = 1 := by
    ext c c'
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, he₂, Matrix.one_apply,
      hM c.1 c.2, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (M.submatrix e e), h₂₁,
    h₂₂, Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero]
  rfl

private theorem schemes_curves_prop_of_ideal_val_lem {X : Scheme.{0}} [IsIntegral X] {x x' : X} (U : X.affineOpens)
    (hx : x ∈ U.1) (hx' : x' ∈ U.1) {O O' : ValuationSubring X.functionField} (hle : O' ≤ O)
    (hmax : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), O.valuation (algebraMap _ _ a) < 1)
    (hdom : Dominates O' (algebraMap (X.presheaf.stalk x') X.functionField)) : x ⤳ x' := by
  rw [specializes_iff_forall_open]
  intro W hW h_step_hyp_36500
  by_contra hxW
  obtain ⟨f, h_mem_hyp_3396, h_step_hyp_24848⟩ := U.2.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x', h_step_hyp_36500⟩ hx'
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have hxf : x ∉ X.basicOpen f := fun h => hxW (h_mem_hyp_3396 h)
  rw [Scheme.mem_basicOpen X f x hx] at hxf
  rw [Scheme.mem_basicOpen X f x' hx'] at h_step_hyp_24848
  obtain ⟨e, he⟩ := h_step_hyp_24848
  have hlt := hmax _ ((IsLocalRing.mem_maximalIdeal _).2 hxf)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx', ← he] at hlt
  set ρ := algebraMap (X.presheaf.stalk x') X.functionField
  have h0 : ρ e ≠ 0 := fun h => by
    have h1 := congrArg ρ e.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hinv : (ρ e)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  have core_arithmetic_eq_lem_15176 := (O.valuation_le_one_iff _).2 hinv
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at core_arithmetic_eq_lem_15176
  exact not_le.2 hlt core_arithmetic_eq_lem_15176

private theorem schemes_curves_mem_of_ideal_lem_16 {k : Type} [Field k] {V : SchemesCurvesPointsNs k}
    {Y : V.X.IdealSheafData} {x x' : V.X} (h : x ⤳ x') {f : V.K} (hf : f ∈ IsAbsExistsPred368 Y x') :
    f ∈ IsAbsExistsPred368 Y x := by
  obtain ⟨U, hx'U, a, ha, rfl⟩ := hf
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hx'U
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, a, ha, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

private theorem polynomial_rings_eq_lem_2502 {k : Type} [Field k] {V : SchemesCurvesPointsNs k}
    (h_step_hyp_62882 : Module.rank V.K Ω[V.K⁄k] = V.dim) (h_eq_hyp_1522 : IsSumExistsPred68) {x : V.X}
    {v : Fin V.dim → V.K} (hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (v l))
    (h_step_hyp_46074 : ∀ f, PolynomialRingsNs314 x f → ∃ c : Fin V.dim → V.K, (∀ l, PolynomialRingsNs314 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (v l)) :
    ∃ d : Fin V.dim → Derivation k V.K V.K, (∀ i l, d l (v i) = if i = l then 1 else 0) ∧
      (∀ (c g : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
        ∑ i, c i • KaehlerDifferential.D k V.K (g i) → ∀ l, d l f = ∑ i, c i * d l (g i)) ∧
      (∀ l f, PolynomialRingsNs314 x f → PolynomialRingsNs314 x (d l f)) ∧ ∀ w, finrankSubmoduleMatrixDef w = matrix_linear_eq_lem_128 d w • finrankSubmoduleMatrixDef v := by
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq h_step_hyp_62882
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat h_step_hyp_62882
  have h_mem_hyp_2074 : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (v l)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli h_mem_hyp_2074.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (v l) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  refine ⟨d, fun i l => ?_, fun c g f hf l => ?_, fun l f hf => ?_, fun w => ?_⟩
  · rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  · rw [hd, hf, map_sum]
    simp [hd]
  · obtain ⟨c, hc, hcf⟩ := h_step_hyp_46074 f hf
    have hdc : d l f = c l := by
      rw [hd, hcf]
      simp [← hb, Finsupp.single_apply]
    exact hdc ▸ hc l
  · obtain ⟨s, hs⟩ := h_eq_hyp_1522 k V.K V.K V.dim v (fun a => ⟨fun l => d l a, by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hd, ← hb]
      exact (b.sum_repr _).symm⟩) 1 (fun _ => 1) (fun _ => w)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.univ_unique, Finset.sum_singleton,
      one_smul] at hs
    have hL := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hs
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hL
    have core_arithmetic_eq_lem_15176 : (fun i => KaehlerDifferential.D k V.K (v i)) = ⇑b := funext fun i => (hb i).symm
    rw [core_arithmetic_eq_lem_15176, b.det_self, smul_eq_mul, mul_one] at hL
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 d w = s := by
      rw [← hL, b.det_apply, matrix_linear_eq_lem_128, ← Matrix.det_transpose]
      congr 1
    rw [h_step_hyp_5298]
    exact hs

private theorem zmod_eq_of_lin_indep_lem_2 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k}
    (h_step_hyp_6928 : LinIndepSumStruct12) (h_step_hyp_56614 : SchemesCurvesNs846) (h_step_hyp_55644 : MatrixLinearNs1660)
    (h_step_hyp_62882 : SchemesCurvesNs884) (h_eq_hyp_1522 : IsSumExistsPred68) {U : V.X.affineOpens} {s : ℕ}
    {t : Fin s → V.K} (ht : MvpolyPolyIdealStruct80 U t) {x x' : V.X} (hxU : x ∈ U.1) (hx'U : x' ∈ U.1)
    (h_closed_hyp_26 : IsClosed ({x'} : Set V.X)) {O O' : ValuationSubring V.K} (hle : O' ≤ O)
    (hdom : Dominates O' (algebraMap (V.X.presheaf.stalk x') V.K))
    (hreg : ∀ f, PolynomialRingsNs314 x f → f ∈ O) {η : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hη : IsIdealSumExistsPred x η)
    {m : ℕ} {z : Fin m → V.X.presheaf.stalk x'} (hz : IsPartOfParameters z) :
    ∃ (u : Fin V.dim → V.K) (σ : V.K) (l : Fin m ↪ Fin V.dim), σ ∈ O ∧ (∀ a, u a ∈ O) ∧
      (∀ a, u a ≠ 0) ∧ η = σ • finrankSubmoduleMatrixDef u ∧ ∀ i, u (l i) = algebraMap _ V.K (z i) := by
  set ρ := algebraMap (V.X.presheaf.stalk x') V.K with h_step_hyp_49854
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x') V.K
  have h_eq_hyp_4800 : ∀ f, PolynomialRingsNs314 x' f → f ∈ O := fun f ⟨a, ha⟩ => ha ▸ hle (hdom.1 a)
  have h_step_hyp_33672 : ∀ y ∈ U.1, ∀ j, PolynomialRingsNs314 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  obtain ⟨I, hli, h_step_hyp_46074⟩ := h_step_hyp_6928 k V U s t x ht hxU
  obtain ⟨derivDef_58, -, -, h_step_hyp_33548, h_step_hyp_50242⟩ := polynomial_rings_eq_lem_2502 (h_step_hyp_62882 k V) h_eq_hyp_1522 hli h_step_hyp_46074
  obtain ⟨T, c, w, hc, hw, rfl⟩ := hη
  have h_step_hyp_32424 : ∑ a, c a • finrankSubmoduleMatrixDef (w a) = (∑ a, c a * matrix_linear_eq_lem_128 derivDef_58 (w a)) • finrankSubmoduleMatrixDef (fun l => t (I l)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h_step_hyp_50242 (w a), smul_smul]
  have h_sum_hyp_368 : ∑ a, c a * matrix_linear_eq_lem_128 derivDef_58 (w a) ∈ O := sum_mem fun a _ =>
    mul_mem (hreg _ (hc a)) (det_card_mem_of_submodule_matrix_lem O.toSubring _ fun i j => hreg _ (h_step_hyp_33548 _ _ (hw a i)))
  obtain ⟨I', h_lin_indep_hyp_58, h_eq_hyp_8326⟩ := h_step_hyp_6928 k V U s t x' ht hx'U
  obtain ⟨d, hdt, matrixLinearDef_1242, h_step_hyp_414, h_deg_hyp_22⟩ := polynomial_rings_eq_lem_2502 (h_step_hyp_62882 k V) h_eq_hyp_1522 h_lin_indep_hyp_58 h_eq_hyp_8326
  have hdt' : ∀ i l, d l (t (I' i)) = if i = l then 1 else 0 := hdt
  have hJx : matrix_linear_eq_lem_128 d (fun l => t (I l)) ∈ O :=
    det_card_mem_of_submodule_matrix_lem O.toSubring _ fun i j => h_eq_hyp_4800 _ (h_step_hyp_414 _ _ (h_step_hyp_33672 x' hx'U _))
  choose d' hd' using fun l => schemes_curves_eq_of_inj_lem_8 ρ hρ (d l) fun a => h_step_hyp_414 l _ ⟨a, rfl⟩
  choose y hy using fun i => h_step_hyp_33672 x' hx'U (I' i)
  have h_step_hyp_37684 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt']
    split_ifs <;> simp
  obtain ⟨p, h_step_hyp_50082, h_step_hyp_28090⟩ := h_step_hyp_56614 k V x' h_closed_hyp_26
  have hunit : IsUnit (matrix_linear_eq_lem_128 d' p) := by
    choose e he hed using fun i => h_step_hyp_28090 (t (I' i)) (h_step_hyp_33672 x' hx'U (I' i))
    choose e' matrix_linear_eq_zero_lem_1192 using fun i l => (he i l : ∃ a, ρ a = e i l)
    have artin_galois_le_lem_3434 : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt' i j]
      exact (matrixLinearDef_1242 (e i) (fun l => ρ (p l)) _ (hed i) j).symm
    have h_step_hyp_51080 : ρ ((Matrix.of e').det * matrix_linear_eq_lem_128 d' p) = 1 := by
      unfold matrix_linear_eq_lem_128
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← matrix_linear_eq_zero_lem_1192] at artin_galois_le_lem_3434
      exact artin_galois_le_lem_3434 i j
    exact IsUnit.of_mul_eq_one_right _ (hρ (h_step_hyp_51080.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := h_step_hyp_55644 (V.X.presheaf.stalk x') V.dim m d' p z h_step_hyp_50082 hunit hz
  let u' : Fin V.dim → V.X.presheaf.stalk x' := Function.extend l z y
  have h_step_hyp_63154 : ∀ i, u' (l i) = z i := fun i => l.injective.extend_apply z y i
  have h_step_hyp_49936 : ∀ a ∉ Set.range l, u' a = y a := fun a ha => Function.extend_apply' z y a ha
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 d' u' = matrix_linear_eq_lem_128 (d' ∘ l) z := by
    unfold matrix_linear_eq_lem_128
    rw [det_eq_of_matrix_lem_244 l]
    · congr 1
      ext i j
      simp [Matrix.submatrix_apply, h_step_hyp_63154]
    · intro a ha b
      simp only [Matrix.of_apply, h_step_hyp_49936 a ha, h_step_hyp_37684]
  have h_eq_hyp_4464 : IsUnit (matrix_linear_eq_lem_128 d' u') := by
    rw [h_step_hyp_5298]
    exact hl
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_eq_hyp_4464
  have hJK : matrix_linear_eq_lem_128 d (fun a => ρ (u' a)) = ρ J := by rw [matrix_eq_zero_lem_168, schemes_curves_eq_lem_202 ρ d' d hd' u']
  have h_lt_hyp_1466 : ρ J ≠ 0 := fun h => by
    have h1 := congrArg ρ J.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_step_hyp_30664 : (ρ J)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  refine ⟨fun a => ρ (u' a), (∑ a, c a * matrix_linear_eq_lem_128 derivDef_58 (w a)) * matrix_linear_eq_lem_128 d (fun l => t (I l)) * (ρ J)⁻¹, l,
    mul_mem (mul_mem h_sum_hyp_368 hJx) h_step_hyp_30664, fun a => hle (hdom.1 _), fun a h0 => h_lt_hyp_1466 ?_, ?_,
    fun i => congrArg ρ (h_step_hyp_63154 i)⟩
  · rw [← hJK]
    unfold matrix_linear_eq_lem_128
    exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp only [Matrix.of_apply, h0, map_zero]
  · rw [h_step_hyp_32424, h_deg_hyp_22 (fun l => t (I l)), h_deg_hyp_22 (fun a => ρ (u' a)), hJK, smul_smul, smul_smul,
      inv_mul_cancel_right₀ h_lt_hyp_1466]

end SchemesCurvesNs480

open SchemesCurvesNs480 in
theorem schemes_curves_eq_lem_3432 : SchemesCurvesNs480 := by
  unfold SchemesCurvesNs480 IdealClosedSuppStruct2 IsSchemesCurvesEqPred374 IsIdealValProdExistsPred
  intro h_step_hyp_30092 h_step_hyp_56614 h_step_hyp_32340 h_step_hyp_6928 h_eq_hyp_1522 h_step_hyp_55644 h_step_hyp_62882 _ k _ _ V Y r hY
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    obtain ⟨U, h_mem_hyp_1422⟩ := schemes_curves_mem_lem_212 x₀
    obtain ⟨x, -, h_mem_hyp_2404, -⟩ := h_step_hyp_30092 k V U ⊤ ⟨x₀, h_mem_hyp_1422⟩ fun _ _ => trivial
    obtain ⟨z, hz, h_lt_hyp_340⟩ := hY x (by rw [Scheme.IdealSheafData.support_bot]; trivial) h_mem_hyp_2404
    have h_step_hyp_21172 : ∀ i, z i = 0 := by
      intro i
      obtain ⟨U', h_eq_hyp_1782, a, ha, matrix_eq_lem_2288⟩ := h_lt_hyp_340 i
      simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
      subst ha
      apply inj_eq_lem_484 x
      rw [← matrix_eq_lem_2288]
      simp
    exact (IsLocalRing.mem_maximalIdeal _).1 (hz.2 (fun _ => 1) (by simp [h_step_hyp_21172]) 0) isUnit_one
  · intro h
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    have h1 := congrArg (fun I : V.X.IdealSheafData => x₀ ∈ I.support) h
    simp only [Scheme.IdealSheafData.support_top, Scheme.IdealSheafData.support_bot] at h1
    have h2 : x₀ ∈ (⊥ : TopologicalSpace.Closeds V.X) := by
      rw [h1]
      trivial
    simp [← SetLike.mem_coe] at h2
  · intro x O _ hreg hmax η hη j hj
    rw [NNRat.num_natCast, NNRat.den_natCast]
    simp only [pow_one]
    obtain ⟨U, hxU⟩ := schemes_curves_mem_lem_212 x
    obtain ⟨s, t, ht⟩ := h_step_hyp_32340 k V U ⟨x, hxU⟩
    obtain ⟨x', hx'U, h_closed_hyp_26, O', hle, hdom⟩ :=
      h_step_hyp_30092 k V U O ⟨x, hxU⟩ fun f hf => hreg f (hf x hxU)
    have mvpoly_poly_submodule_exists_lem_6 : x ⤳ x' := schemes_curves_prop_of_ideal_val_lem U hxU hx'U hle hmax hdom
    have h_mem_hyp_3294 : j ∈ O := by
      obtain ⟨U', h_eq_hyp_1782, a, -, rfl⟩ := hj
      exact hreg _ ⟨_, rfl⟩
    by_cases h_step_hyp_23250 : x ∈ Y.support
    · obtain ⟨z, hz, h_lt_hyp_340⟩ := hY x' (mvpoly_poly_submodule_exists_lem_6.mem_closed Y.support.isClosed h_step_hyp_23250) h_closed_hyp_26
      obtain ⟨u, σ, l, hσ, h_mem_hyp_922, hu0, h_mem_hyp_272, hul⟩ :=
        zmod_eq_of_lin_indep_lem_2 h_step_hyp_6928 h_step_hyp_56614 h_step_hyp_55644 h_step_hyp_62882 h_eq_hyp_1522 ht hxU hx'U h_closed_hyp_26 hle hdom hreg hη hz
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (algebraMap _ V.K (z i))
      have infPlaceFinPlaceDiscrDef : algebraMap _ V.K (z i₀) ≠ 0 := hul i₀ ▸ hu0 (l i₀)
      refine ⟨u, σ * ∏ a, u a, _, schemes_curves_mem_of_ideal_lem_16 mvpoly_poly_submodule_exists_lem_6 (h_lt_hyp_340 i₀), infPlaceFinPlaceDiscrDef, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_mem_hyp_272
      · rw [mul_div_assoc, mul_div_assoc]
        refine mul_mem h_mem_hyp_3294 (mul_mem hσ ?_)
        have hpos : 0 < O.valuation (algebraMap _ V.K (z i₀)) ^ (r + 1) :=
          pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 infPlaceFinPlaceDiscrDef)) _
        rw [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hpos, map_prod]
        calc ∏ a, O.valuation (u a) ≤ ∏ a ∈ Finset.univ.map l, O.valuation (u a) :=
              Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
                fun a _ _ => (O.valuation_le_one_iff _).2 (h_mem_hyp_922 a)
          _ = ∏ i, O.valuation (algebraMap _ V.K (z i)) := by
              rw [Finset.prod_map]
              exact Finset.prod_congr rfl fun i _ => by rw [hul]
          _ ≤ ∏ _i : Fin (r + 1), O.valuation (algebraMap _ V.K (z i₀)) :=
              Finset.prod_le_prod fun i _ => hi₀ i
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at h_step_hyp_23250
      push Not at h_step_hyp_23250
      obtain ⟨a, ha, hxa⟩ := h_step_hyp_23250
      rw [Scheme.mem_basicOpen _ _ _ hxU] at hxa
      have h_log_height_hyp_38 : IsUnitAt x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)) :=
        schemes_curves_iff_lem_42.2 hxa
      obtain ⟨u, σ, -, hσ, h_mem_hyp_922, hu0, h_mem_hyp_272, -⟩ :=
        zmod_eq_of_lin_indep_lem_2 h_step_hyp_6928 h_step_hyp_56614 h_step_hyp_55644 h_step_hyp_62882 h_eq_hyp_1522 ht hxU hx'U h_closed_hyp_26 hle hdom hreg hη
          (z := Fin.elim0) ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩
      refine ⟨u, σ * ∏ a, u a, _, ⟨U, hxU, a, ha, rfl⟩, h_log_height_hyp_38.1, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_mem_hyp_272
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (mul_mem h_mem_hyp_3294 (mul_mem hσ (prod_mem fun a _ => h_mem_hyp_922 a)))
          (pow_mem (hreg _ h_log_height_hyp_38.2.2) _)

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
