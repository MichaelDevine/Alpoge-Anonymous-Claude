import Proofs.Galois.GaloisIntermediateFieldNumberField62
import Proofs.Polynomial.PolyMatrixRingHom9
import Proofs.Matrix.MatrixDetFinrankEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs3977
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_2902.PolyMatrixNs23
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

theorem aux_eq_lem_10227 {n : ℕ} {L : MatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : aux_sym_3583 n R) :
    φ.mapMatrix (ad L R x) = ad L S (φ ∘ x) := Matrix.ext fun i j => by
  simp only [RingHom.mapMatrix_apply, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    map_intCast, Function.comp_apply]
theorem aux_lem_12688 (h : y ∈ D.X) {g : aux_sym_5046 D.n ℚ} (hm : aux_sym_10576 D.L (g.map (Rat.cast : ℚ → ℂ)))
    (u : IsUnit (g.map (Rat.cast : ℚ → ℂ))) (fx : aux_sym_4062 g *ᵥ y = y) : D.AuxNs199 D g := by
  replace u : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  obtain ⟨g', hg⟩ := u.exists_right_inv
  exact ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, aux_lem_29620 (Rat.castHom ℂ) hm, fun x m =>
    (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (aux_sym_4062 g *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := aux_sym_8060 D.L) ⟨y, h, fx⟩
      (Set.image_subset_iff.2 fun z b => aux_sym_10576.aux_sym_8060 (g := aux_sym_4062 g) (aux_lem_29620 ofRealHom ((congrArg (aux_sym_10576 D.L) (Matrix.ext fun i j =>
        ofReal_ratCast (g i j))).mpr hm)) (g' := aux_sym_4062 g') (by rw [← aux_eq_lem_15563, hg, aux_eq_lem_4667])
        (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)⟩
def aux_sym_78 (a s : ℂ) : ℂ := a * ((s * s - s) / 2) + a⁻¹ * ((s + s * s) / 2) + (1 - s * s)
theorem eq_of_complex_lem_237 (a : ℂ) {s : ℂ} {v : aux_sym_3583 D.n ℂ} (e : aux_decl_427 D.L (aux_sym_135 y) *ᵥ v = s • v) : aux_sym_255 D y a *ᵥ v = aux_sym_78 a s • v := by
  simp only [aux_sym_255, aux_eq_lem_15987, aux_eq_lem_16556, complexDef_523, complexDef_267, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e,
    mulVec_smul, aux_sym_78]
  module
theorem of_complex_lem_771 (a : ℂ) {M : aux_sym_5046 D.n ℂ} (c : Commute M (D.aux_sym_905 y)) : Commute M (aux_sym_255 D y a) := by
  have c1 : Commute _ (D.pm y) := ((c.smul_right I).sub_right (c.pow_right 2)).smul_right _
  have c2 : Commute _ (D.aux_sym_68 y) := (((c.smul_right I).add_right (c.pow_right 2)).smul_right _).neg_right
  exact ((c2.smul_right a).add_right (c1.smul_right _)).add_right (((Commute.one_right M).sub_right c2).sub_right c1)
theorem aux_eq_lem_5151 {n : ℕ} {H M M' : aux_sym_5046 n ℂ} (h : H * H * H = H)
    (e : ∀ s : ℂ, s = 0 ∨ s = 1 ∨ s = -1 → ∀ v, H *ᵥ v = s • v → M *ᵥ v = M' *ᵥ v) : M = M' := ext_iff_mulVec.2 fun v => by
  have h' : H *ᵥ H *ᵥ H *ᵥ v = H *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
  have e0 := e 0 (.inl rfl) (v - H *ᵥ H *ᵥ v) (by rw [mulVec_sub, h', sub_self, zero_smul])
  have e1 := e 1 (.inr (.inl rfl)) (H *ᵥ H *ᵥ v + H *ᵥ v) (by rw [mulVec_add, h', one_smul, add_comm])
  have e2 := e (-1) (.inr (.inr rfl)) (H *ᵥ H *ᵥ v - H *ᵥ v) (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
  simp only [mulVec_add, mulVec_sub] at e0 e1 e2
  linear_combination (norm := module) e0 + (2⁻¹ : ℂ) • e1 + (2⁻¹ : ℂ) • e2
theorem aux_lem_7313 (h : y ∈ D.X) {a : ℂ} (a0 : a ≠ 0) : aux_sym_10576 D.L (aux_sym_255 D y a) ∧ aux_sym_255 D y a * aux_sym_255 D y a⁻¹ = 1 := by
  have c : AuxNs307 D.L (aux_sym_135 y) := aux_lem_30361 (connectedComponentIn_subset _ _ h)
  refine ⟨fun z => aux_eq_lem_5151 c fun s m x e => ?_, aux_eq_lem_5151 c fun s m x e => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 z, aux_eq_lem_10312 (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (aux_eq_lem_5151 c fun t m' w e' => ?_)
    have k : aux_decl_427 D.L (aux_sym_135 y) *ᵥ ad D.L ℂ x *ᵥ w = (s + t) • ad D.L ℂ x *ᵥ w := by
      rw [mulVec_mulVec, ← eq_sub_iff_add_eq.1 (complex_eq_lem_507 (aux_sym_135 y) x), add_mulVec, ← mulVec_mulVec, e, e', aux_sym_8511, smul_mulVec,
        mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_complex_lem_237 a e, eq_of_complex_lem_237 a e', eq_of_complex_lem_237 a k, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    have := congrArg (· *ᵥ ad D.L ℂ x *ᵥ w) c
    simp only [← mulVec_mulVec, k, mulVec_smul, smul_smul] at this
    replace this := smul_left_injective ℂ z0 this
    congr 1
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | (norm_num [aux_sym_78, a0]; done) | (norm_num at this)
  · rw [← mulVec_mulVec, eq_of_complex_lem_237 _ e, mulVec_smul, eq_of_complex_lem_237 _ e, smul_smul, one_mulVec]
    rcases m with rfl | rfl | rfl <;> norm_num [aux_sym_78, a0]
theorem eq_zero_of_ring_hom_complex_lem (c : D.aux_sym_3590 y) (σ : ℂ ≃+* ℂ) : D.aux_sym_905 y *ᵥ (σ ∘ aux_sym_135 y) = 0 := by
  have M := (aux_lem_32166 c.1).2.2
  refine (Submodule.span_le (p := LinearMap.ker (D.aux_sym_905 y).mulVecLin)).2 ?_ (aux_lem_3956.2 fun φ => aux_lem_33201.1 M
    (φ ∘ₗ (σ.toRingHom.comp ofRealHom).toRatAlgHom.toLinearMap) : σ ∘ aux_sym_135 y ∈ aux_sym_13 (D.aux_decl_364 y))
  rintro _ ⟨t, k, rfl⟩
  show D.aux_sym_905 y *ᵥ aux_sym_135 (aux_sym_8218 t) = 0
  rw [AuxStruct54.aux_sym_905, complex_eq_lem_106, ← eq_of_matrix_lem_759, aux_eq_zero_lem_1726 c.2 y M _ (aux_sym_7515 k)]
  exact funext fun _ => rfl
theorem aux_lem_18585 (c : D.aux_sym_3590 y) (i : Fin D.n) : IsIntegral ℚ (aux_sym_135 y i) := by
  have M := aux_lem_32166 c.1
  have p : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ c.1
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := eq_zero_of_submodule_lem_9 (D.aux_decl_364 y) (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (aux_eq_zero_lem_1310 (aux_lem_4423 M) _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k)) j)) ((aux_sym_9261 D.L ℚ)⁻¹ *ᵥ Pi.single i 1)
  have e := aux_eq_zero_lem_1400 aux_sym_6691 y M.2.2
  rw [aux_eq_lem_3627, show aux_sym_8218 (_ - b) = aux_sym_8218 _ - aux_sym_8218 b from funext fun _ => Rat.cast_sub _ _, mulVec_sub, dotProduct_sub,
    sub_eq_zero, trace_eq_lem_82 y (aux_sym_8218 b), show aux_sym_9261 D.L ℝ = aux_sym_4062 (aux_sym_9261 D.L ℚ) from Matrix.ext fun i j => by simp [aux_sym_9261, aux_sym_4062], eq_of_matrix_lem_481,
    mulVec_mulVec, mul_nonsing_inv _ (det_ne_zero_lem_7 p).isUnit, one_mulVec, show aux_sym_8218 (Pi.single i 1) = Pi.single i 1 from
      funext fun j => by simp [aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], dotProduct_single_one] at e
  have aux_sym_3044 := aux_eq_lem_5927 (L := D.L) y (aux_sym_8218 b)
  rw [aux_eq_zero_lem_1726 c.2 y M.2.2 _ (aux_sym_7515 aux_sym_8407), aux_eq_zero_lem_1359, aux_eq_lem_11692] at aux_sym_3044
  rw [aux_eq_lem_11692] at e
  generalize ad D.L ℚ b = A at e aux_sym_3044
  have r : (ad D.L ℝ y * aux_sym_4062 A) * (ad D.L ℝ y * aux_sym_4062 A) * (ad D.L ℝ y * aux_sym_4062 A) = aux_sym_4062 (-(A * A)) * (ad D.L ℝ y * aux_sym_4062 A) := by
    have k : Commute (ad D.L ℝ y) (aux_sym_4062 A) := sub_eq_zero.1 aux_sym_3044.symm
    rw [← pow_three', k.mul_pow, p.1, show aux_sym_4062 (-(A * A)) = -(aux_sym_4062 A * aux_sym_4062 A) from
      (map_neg (Rat.castHom ℝ).mapMatrix _).trans (congrArg _ (aux_eq_lem_15563 _ _)), neg_mul, neg_mul, ← mul_assoc,
      ← (k.mul_right k).eq]
    noncomm_ring
  generalize ad D.L ℝ y * aux_sym_4062 A = T at e r
  rw [show aux_sym_135 y i = (T.map ofRealHom).trace from (congrArg ofReal e).trans (AddMonoidHom.map_trace ofRealHom T),
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ m => ?_
  obtain ⟨v, v0, aux_sym_6589⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  replace aux_sym_6589 : T.map ofRealHom *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at aux_sym_6589
    exact aux_sym_6589.symm
  obtain rfl | aux_sym_3731 := eq_or_ne μ 0
  · exact isIntegral_zero
  have k := congrArg (fun M : aux_sym_5046 D.n ℝ => M.map ofRealHom *ᵥ v) r
  simp only [Matrix.map_mul, ← mulVec_mulVec, aux_sym_6589, mulVec_smul] at k
  replace k : (-(A * A)).map (Rat.cast : ℚ → ℂ) *ᵥ v = (μ ^ 2) • v := by
    rw [pow_two, mul_smul, smul_right_injective _ aux_sym_3731 k]
    exact congrArg (· *ᵥ v) (Matrix.ext fun i j => (ofReal_ratCast _).symm)
  refine IsIntegral.of_pow two_pos ⟨_, (-(A * A)).charpoly_monic, (smul_eq_zero.1 ((ev k _).symm.trans ?_)).resolve_right v0⟩
  rw [aeval_self_charpoly, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]

theorem tor (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) : auxDef_11570 := by
  intro D y c
  classical
  obtain ⟨K, _, _, aux_sym_2360, aux_sym_10871⟩ : ∃ K : AuxStruct297, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ I ∈ K ∧ ∀ i, aux_sym_135 y i ∈ K := by
    have it : ∀ o : Option (Fin D.n), IsIntegral ℚ (o.elim I (aux_sym_135 y)) := fun o => by
      cases o
      · exact IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)
      · exact aux_lem_18585 c _
    obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ o : Option (Fin D.n), o.elim I (aux_sym_135 y) ∈ f.rootSet ℂ :=
      ⟨∏ o : Option (Fin D.n), minpoly ℚ (o.elim I (aux_sym_135 y)), fun o => (Polynomial.mem_rootSet_of_ne
        (Finset.prod_ne_zero_iff.2 fun o _ => minpoly.ne_zero (it o))).2 (by
          rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ o) (minpoly.aeval _ _))⟩
    have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
    have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    exact ⟨IntermediateField.adjoin ℚ (f.rootSet ℂ), inferInstance, {}, IntermediateField.subset_adjoin _ _ (hf none),
      fun i => IntermediateField.subset_adjoin _ _ (hf (some i))⟩
  let ι : aux_sym_5046 D.n K →+* aux_sym_5046 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have aux_sym_10448 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have aux_sym_6612 : D.aux_sym_905 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, aux_sym_10871 i⟩, aux_eq_lem_10227 _ _⟩
  have aux_sym_5555 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.aux_sym_68 y ∈ ι.range := neg_mem (aux_sym_10448 _ aux_sym_5555 _ (add_mem (aux_sym_10448 _ aux_sym_2360 _ aux_sym_6612) (pow_mem aux_sym_6612 2)))
  have r2 : D.pm y ∈ ι.range := aux_sym_10448 _ aux_sym_5555 _ (sub_mem (aux_sym_10448 _ aux_sym_2360 _ aux_sym_6612) (pow_mem aux_sym_6612 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (aux_sym_1524 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((aux_sym_255 D y a).map σ) (aux_sym_255 D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.aux_sym_905 y)) (D.aux_sym_905 y) := by
      have := aux_eq_lem_5927 (L := D.L) (aux_sym_135 y) (σ.symm ∘ aux_sym_135 y)
      rw [show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = 0 from eq_zero_of_ring_hom_complex_lem c _, aux_eq_zero_lem_1359] at this
      exact (congrArg (Commute · _) (aux_eq_lem_10227 σ.symm.toRingHom (aux_sym_135 y))).mpr (sub_eq_zero.1 this.symm).symm
    exact of_complex_lem_771 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((of_complex_lem_771 a k).map σ.mapMatrix).symm)
  obtain ⟨l, l1, aux_sym_1247⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨K, l.map s, inferInstance, inferInstance, fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, cm,
    fun a aux_sym_5702 a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (aux_sym_1247 τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : aux_sym_255 D y a ∈ ι.range := add_mem (add_mem (aux_sym_10448 _ aux_sym_5702 _ r1) (aux_sym_10448 _ (inv_mem aux_sym_5702) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (aux_sym_255 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (aux_sym_1247 τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, aux_sym_1247 _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (aux_sym_255 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, aux_sym_8244⟩ : aux_sym_10576 D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ aux_sym_135 y = aux_sym_135 y := by
    rw [eg]
    refine List.prod_induction (fun M => aux_sym_10576 D.L M ∧ IsUnit M ∧ M *ᵥ aux_sym_135 y = aux_sym_135 y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := aux_lem_7313 c.1 a0
    have z : aux_sym_255 D y a *ᵥ (σ.symm ∘ aux_sym_135 y) = σ.symm ∘ aux_sym_135 y := by
      rw [eq_of_complex_lem_237 a (s := 0) (by rw [aux_decl_427, smul_mulVec, show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = 0 from eq_zero_of_ring_hom_complex_lem c _, smul_zero, zero_smul])]
      simp [aux_sym_78]
    refine ⟨aux_lem_29620 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (aux_sym_255 D y a) (σ.symm ∘ aux_sym_135 y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ aux_sym_135 y = aux_sym_135 y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : aux_sym_4062 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((eq_of_matrix_lem_759 _ y).trans ((congrArg (· *ᵥ aux_sym_135 y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans aux_sym_8244)) i)
  exact ⟨of g, aux_lem_12688 c.1 g1 g2 fx, fx, eg⟩

end aux_sym_6671.H.AuxNs3977
