module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368
open AlgebraicGeometry Module IsLocalRing aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs3355

private theorem aux_lem_15802 {k : Type} [Field k] {V : AuxNs4790 k} (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem derivation_eq_of_ring_hom_lem_2 {A K k : Type} [CommRing A] [Field K] [CommRing k]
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

private theorem eq_of_ring_hom_lem_25 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (aux_sym_211 δ' u) = aux_sym_211 δ fun i => ρ (u i) := by
  unfold aux_sym_211
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem det_lem_55 {K : Type} [CommRing K] (S : Subring K) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

private theorem det_eq_of_matrix_lem_45 {R : Type} [CommRing R] {m n : ℕ} (l : Fin m ↪ Fin n)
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

private theorem of_scheme_alg_hom_lem_8 {X : Scheme.{0}} [IsIntegral X] {x x' : X} (U : X.affineOpens)
    (hx : x ∈ U.1) (hx' : x' ∈ U.1) {O O' : ValuationSubring X.functionField} (hle : O' ≤ O)
    (hmax : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), O.valuation (algebraMap _ _ a) < 1)
    (hdom : AuxNs4911 O' (algebraMap (X.presheaf.stalk x') X.functionField)) : x ⤳ x' := by
  rw [specializes_iff_forall_open]
  intro W hW h_step_32208
  by_contra hxW
  obtain ⟨f, h_step_44254, h_step_22000⟩ := U.2.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x', h_step_32208⟩ hx'
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have hxf : x ∉ X.basicOpen f := fun h => hxW (h_step_44254 h)
  rw [Scheme.mem_basicOpen X f x hx] at hxf
  rw [Scheme.mem_basicOpen X f x' hx'] at h_step_22000
  obtain ⟨e, he⟩ := h_step_22000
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
  have aux_sym_6589 := (O.valuation_le_one_iff _).2 hinv
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at aux_sym_6589
  exact not_le.2 hlt aux_sym_6589

private theorem mem_of_sheaf_lem {k : Type} [Field k] {V : AuxNs4790 k}
    {Y : V.X.IdealSheafData} {x x' : V.X} (h : x ⤳ x') {f : V.K} (hf : f ∈ algHomDef_261 Y x') :
    f ∈ algHomDef_261 Y x := by
  obtain ⟨U, hx'U, a, ha, rfl⟩ := hf
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hx'U
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, a, ha, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

private theorem aux_lem_11435 {k : Type} [Field k] {V : AuxNs4790 k}
    (h_step_55664 : Module.rank V.K Ω[V.K⁄k] = V.dim) (h_step_8850 : kaehlerAlgHomSumDef) {x : V.X}
    {v : Fin V.dim → V.K} (hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (v l))
    (h_step_40667 : ∀ f, AuxNs1037 x f → ∃ c : Fin V.dim → V.K, (∀ l, AuxNs1037 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (v l)) :
    ∃ d : Fin V.dim → Derivation k V.K V.K, (∀ i l, d l (v i) = if i = l then 1 else 0) ∧
      (∀ (c g : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
        ∑ i, c i • KaehlerDifferential.D k V.K (g i) → ∀ l, d l f = ∑ i, c i * d l (g i)) ∧
      (∀ l f, AuxNs1037 x f → AuxNs1037 x (d l f)) ∧ ∀ w, aux_sym_245 w = aux_sym_211 d w • aux_sym_245 v := by
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq h_step_55664
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat h_step_55664
  have h_step_26873 : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (v l)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli h_step_26873.ge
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
  · obtain ⟨c, hc, hcf⟩ := h_step_40667 f hf
    have hdc : d l f = c l := by
      rw [hd, hcf]
      simp [← hb, Finsupp.single_apply]
    exact hdc ▸ hc l
  · obtain ⟨s, hs⟩ := h_step_8850 k V.K V.K V.dim v (fun a => ⟨fun l => d l a, by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hd, ← hb]
      exact (b.sum_repr _).symm⟩) 1 (fun _ => 1) (fun _ => w)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.univ_unique, Finset.sum_singleton,
      one_smul] at hs
    have hL := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hs
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hL
    have aux_sym_6589 : (fun i => KaehlerDifferential.D k V.K (v i)) = ⇑b := funext fun i => (hb i).symm
    rw [aux_sym_6589, b.det_self, smul_eq_mul, mul_one] at hL
    have h_step_4656 : aux_sym_211 d w = s := by
      rw [← hL, b.det_apply, aux_sym_211, ← Matrix.det_transpose]
      congr 1
    rw [h_step_4656]
    exact hs

private theorem aux_lem_30523 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k}
    (h_step_6052 : kaehlerLinIndepSumDef) (h_step_50116 : AuxNs5960) (h_step_49277 : AuxNs4109)
    (h_step_55664 : AuxNs6223) (h_step_8850 : kaehlerAlgHomSumDef) {U : V.X.affineOpens} {s : ℕ}
    {t : Fin s → V.K} (ht : aux_decl_704 U t) {x x' : V.X} (hxU : x ∈ U.1) (hx'U : x' ∈ U.1)
    (h_step_7910 : IsClosed ({x'} : Set V.X)) {O O' : ValuationSubring V.K} (hle : O' ≤ O)
    (hdom : AuxNs4911 O' (algebraMap (V.X.presheaf.stalk x') V.K))
    (hreg : ∀ f, AuxNs1037 x f → f ∈ O) {η : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hη : sumDef_84 x η)
    {m : ℕ} {z : Fin m → V.X.presheaf.stalk x'} (hz : IsPartOfParameters2 z) :
    ∃ (u : Fin V.dim → V.K) (σ : V.K) (l : Fin m ↪ Fin V.dim), σ ∈ O ∧ (∀ a, u a ∈ O) ∧
      (∀ a, u a ≠ 0) ∧ η = σ • aux_sym_245 u ∧ ∀ i, u (l i) = algebraMap _ V.K (z i) := by
  set ρ := algebraMap (V.X.presheaf.stalk x') V.K with h_step_44124
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x') V.K
  have h_step_27837 : ∀ f, AuxNs1037 x' f → f ∈ O := fun f ⟨a, ha⟩ => ha ▸ hle (hdom.1 a)
  have h_step_29658 : ∀ y ∈ U.1, ∀ j, AuxNs1037 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  obtain ⟨I, hli, h_step_40667⟩ := h_step_6052 k V U s t x ht hxU
  obtain ⟨aux_sym_3501, -, -, h_step_29538, h_step_44470⟩ := aux_lem_11435 (h_step_55664 k V) h_step_8850 hli h_step_40667
  obtain ⟨T, c, w, hc, hw, rfl⟩ := hη
  have h_step_28580 : ∑ a, c a • aux_sym_245 (w a) = (∑ a, c a * aux_sym_211 aux_sym_3501 (w a)) • aux_sym_245 (fun l => t (I l)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h_step_44470 (w a), smul_smul]
  have h_step_55174 : ∑ a, c a * aux_sym_211 aux_sym_3501 (w a) ∈ O := sum_mem fun a _ =>
    mul_mem (hreg _ (hc a)) (det_lem_55 O.toSubring _ fun i j => hreg _ (h_step_29538 _ _ (hw a i)))
  obtain ⟨I', h_step_21558, h_step_47792⟩ := h_step_6052 k V U s t x' ht hx'U
  obtain ⟨d, hdt, aux_sym_8385, h_step_323, h_step_54001⟩ := aux_lem_11435 (h_step_55664 k V) h_step_8850 h_step_21558 h_step_47792
  have hdt' : ∀ i l, d l (t (I' i)) = if i = l then 1 else 0 := hdt
  have hJx : aux_sym_211 d (fun l => t (I l)) ∈ O :=
    det_lem_55 O.toSubring _ fun i j => h_step_27837 _ (h_step_323 _ _ (h_step_29658 x' hx'U _))
  choose d' hd' using fun l => derivation_eq_of_ring_hom_lem_2 ρ hρ (d l) fun a => h_step_323 l _ ⟨a, rfl⟩
  choose y hy using fun i => h_step_29658 x' hx'U (I' i)
  have h_step_33282 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt']
    split_ifs <;> simp
  obtain ⟨p, h_step_44321, h_step_24830⟩ := h_step_50116 k V x' h_step_7910
  have hunit : IsUnit (aux_sym_211 d' p) := by
    choose e he hed using fun i => h_step_24830 (t (I' i)) (h_step_29658 x' hx'U (I' i))
    choose e' aux_sym_7719 using fun i l => (he i l : ∃ a, ρ a = e i l)
    have aux_sym_10077 : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt' i j]
      exact (aux_sym_8385 (e i) (fun l => ρ (p l)) _ (hed i) j).symm
    have h_step_45233 : ρ ((Matrix.of e').det * aux_sym_211 d' p) = 1 := by
      unfold aux_sym_211
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← aux_sym_7719] at aux_sym_10077
      exact aux_sym_10077 i j
    exact IsUnit.of_mul_eq_one_right _ (hρ (h_step_45233.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := h_step_49277 (V.X.presheaf.stalk x') V.dim m d' p z h_step_44321 hunit hz
  let u' : Fin V.dim → V.X.presheaf.stalk x' := Function.extend l z y
  have h_step_55935 : ∀ i, u' (l i) = z i := fun i => l.injective.extend_apply z y i
  have h_step_44189 : ∀ a ∉ Set.range l, u' a = y a := fun a ha => Function.extend_apply' z y a ha
  have h_step_4656 : aux_sym_211 d' u' = aux_sym_211 (d' ∘ l) z := by
    unfold aux_sym_211
    rw [det_eq_of_matrix_lem_45 l]
    · congr 1
      ext i j
      simp [Matrix.submatrix_apply, h_step_55935]
    · intro a ha b
      simp only [Matrix.of_apply, h_step_44189 a ha, h_step_33282]
  have h_step_25630 : IsUnit (aux_sym_211 d' u') := by
    rw [h_step_4656]
    exact hl
  obtain ⟨J, aux_sym_5952⟩ := h_step_25630
  have hJK : aux_sym_211 d (fun a => ρ (u' a)) = ρ J := by rw [aux_sym_5952, eq_of_ring_hom_lem_25 ρ d' d hd' u']
  have h_step_35628 : ρ J ≠ 0 := fun h => by
    have h1 := congrArg ρ J.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_step_27077 : (ρ J)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  refine ⟨fun a => ρ (u' a), (∑ a, c a * aux_sym_211 aux_sym_3501 (w a)) * aux_sym_211 d (fun l => t (I l)) * (ρ J)⁻¹, l,
    mul_mem (mul_mem h_step_55174 hJx) h_step_27077, fun a => hle (hdom.1 _), fun a h0 => h_step_35628 ?_, ?_,
    fun i => congrArg ρ (h_step_55935 i)⟩
  · rw [← hJK]
    unfold aux_sym_211
    exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp only [Matrix.of_apply, h0, map_zero]
  · rw [h_step_28580, h_step_54001 (fun l => t (I l)), h_step_54001 (fun a => ρ (u' a)), hJK, smul_smul, smul_smul,
      inv_mul_cancel_right₀ h_step_35628]

end AuxNs3355

open AuxNs3355 in
theorem aux_lem_28367 : AuxNs3355 := by
  unfold AuxNs3355 sheafNumberFieldAlgHomDef auxDef_13621 auxDef_13720
  intro h_step_26574 h_step_50116 h_step_28508 h_step_6052 h_step_8850 h_step_49277 h_step_55664 _ k _ _ V Y r hY
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    obtain ⟨U, h_step_17379⟩ := aux_lem_15802 x₀
    obtain ⟨x, -, h_step_31113, -⟩ := h_step_26574 k V U ⊤ ⟨x₀, h_step_17379⟩ fun _ _ => trivial
    obtain ⟨z, hz, h_step_8591⟩ := hY x (by rw [Scheme.IdealSheafData.support_bot]; trivial) h_step_31113
    have h_step_18726 : ∀ i, z i = 0 := by
      intro i
      obtain ⟨U', h_step_10222, a, ha, aux_sym_8343⟩ := h_step_8591 i
      simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
      subst ha
      apply alg_hom_injective_lem_6 x
      rw [← aux_sym_8343]
      simp
    exact (IsLocalRing.mem_maximalIdeal _).1 (hz.2 (fun _ => 1) (by simp [h_step_18726]) 0) isUnit_one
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
    obtain ⟨U, hxU⟩ := aux_lem_15802 x
    obtain ⟨s, t, ht⟩ := h_step_28508 k V U ⟨x, hxU⟩
    obtain ⟨x', hx'U, h_step_7910, O', hle, hdom⟩ :=
      h_step_26574 k V U O ⟨x, hxU⟩ fun f hf => hreg f (hf x hxU)
    have aux_sym_2720 : x ⤳ x' := of_scheme_alg_hom_lem_8 U hxU hx'U hle hmax hdom
    have h_step_42856 : j ∈ O := by
      obtain ⟨U', h_step_10222, a, -, rfl⟩ := hj
      exact hreg _ ⟨_, rfl⟩
    by_cases h_step_20570 : x ∈ Y.support
    · obtain ⟨z, hz, h_step_8591⟩ := hY x' (aux_sym_2720.mem_closed Y.support.isClosed h_step_20570) h_step_7910
      obtain ⟨u, σ, l, hσ, h_step_11422, hu0, h_step_2896, hul⟩ :=
        aux_lem_30523 h_step_6052 h_step_50116 h_step_49277 h_step_55664 h_step_8850 ht hxU hx'U h_step_7910 hle hdom hreg hη hz
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (algebraMap _ V.K (z i))
      have aux_sym_8602 : algebraMap _ V.K (z i₀) ≠ 0 := hul i₀ ▸ hu0 (l i₀)
      refine ⟨u, σ * ∏ a, u a, _, mem_of_sheaf_lem aux_sym_2720 (h_step_8591 i₀), aux_sym_8602, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_step_2896
      · rw [mul_div_assoc, mul_div_assoc]
        refine mul_mem h_step_42856 (mul_mem hσ ?_)
        have hpos : 0 < O.valuation (algebraMap _ V.K (z i₀)) ^ (r + 1) :=
          pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_8602)) _
        rw [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hpos, map_prod]
        calc ∏ a, O.valuation (u a) ≤ ∏ a ∈ Finset.univ.map l, O.valuation (u a) :=
              Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
                fun a _ _ => (O.valuation_le_one_iff _).2 (h_step_11422 a)
          _ = ∏ i, O.valuation (algebraMap _ V.K (z i)) := by
              rw [Finset.prod_map]
              exact Finset.prod_congr rfl fun i _ => by rw [hul]
          _ ≤ ∏ _i : Fin (r + 1), O.valuation (algebraMap _ V.K (z i₀)) :=
              Finset.prod_le_prod fun i _ => hi₀ i
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at h_step_20570
      push Not at h_step_20570
      obtain ⟨a, ha, hxa⟩ := h_step_20570
      rw [Scheme.mem_basicOpen _ _ _ hxU] at hxa
      have h_step_21538 : AuxNs5534 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)) :=
        alg_hom_iff_lem_8.2 hxa
      obtain ⟨u, σ, -, hσ, h_step_11422, hu0, h_step_2896, -⟩ :=
        aux_lem_30523 h_step_6052 h_step_50116 h_step_49277 h_step_55664 h_step_8850 ht hxU hx'U h_step_7910 hle hdom hreg hη
          (z := Fin.elim0) ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩
      refine ⟨u, σ * ∏ a, u a, _, ⟨U, hxU, a, ha, rfl⟩, h_step_21538.1, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_step_2896
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (mul_mem h_step_42856 (mul_mem hσ (prod_mem fun a _ => h_step_11422 a)))
          (pow_mem (hreg _ h_step_21538.2.2) _)

end aux_sym_5167.AuxNs416.AuxNs4368
