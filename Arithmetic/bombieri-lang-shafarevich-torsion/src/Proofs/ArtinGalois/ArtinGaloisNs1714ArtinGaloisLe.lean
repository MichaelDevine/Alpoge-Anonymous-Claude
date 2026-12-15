import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714MatrixLinearStruct10
import Proofs.ArtinGalois.CoreArithmeticNs3310ArtinGalois1528
import Proofs.PolynomialRings.PolynomialRingsNs576PolynomialRingsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

open PolynomialRingsNs360 MvPolynomial Finset

noncomputable section

namespace R

theorem artin_galois_le_lem_3010 {N N' : ℕ} {x y : ℂ} (h : IsPolynomialRingsExistsPred266 N x y) (h' : IsPolynomialRingsExistsPred266 N' x y) (c : ¬ IsCM x) : N ≤ N' := by
  have hN := PolynomialRingsNs360.J.MatrixLinearNs1378.abs_lt_lem_402 h
  obtain ⟨τ, τ', e, rfl, rfl⟩ := h
  obtain ⟨g, -, d, p, m⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_4496 N' τ τ' τ.im_pos τ'.im_pos (by simpa [PolynomialRingsNs360.artinGaloisDef_834] using h')
  rw [e] at m
  have a : g 1 0 = 0 := by_contra fun a => c ⟨τ, N * g 1 0, N * g 1 1 - g 0 0, -g 0 1,
    mul_ne_zero (by exact_mod_cast hN.ne') a, by push_cast; linear_combination -m, rfl⟩
  rw [a, Int.cast_zero] at m
  have b : g 0 0 = N * g 1 1 := by_contra fun b => c ⟨τ, g 0 0 - N * g 1 1, g 0 1, 0, sub_ne_zero.2 b,
    by push_cast; linear_combination (τ : ℂ) * m, rfl⟩
  rw [Matrix.det_fin_two, a, b] at d p
  have : 0 < g 1 1 * g 1 1 := mul_self_pos.2 fun z => by simp [z] at p
  zify
  nlinarith

theorem artin_galois_prop_lem_2142 {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {N : ℕ} {x y : ℂ} (h : IsPolynomialRingsExistsPred266 N x y)
    (a : IsAlgebraic L x) : IsAlgebraic L y :=
  (TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_prop_lem_2398 _ (algebraicClosure L ℂ) (fun _ hz =>
    (Subfield.closure_le (t := (algebraicClosure L ℂ).toSubfield)).2 (Set.union_subset (by
      rintro _ ⟨c, rfl⟩
      exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).tower_top L))
      (Set.singleton_subset_iff.2 (mem_algebraicClosure_iff.2 a))) hz) (TensorLiouvilleNs66.Z.PolynomialRingsNs576.abs_eq_lem_1466 N x y h)).restrictScalars L

theorem artin_galois_iff_lem_692 {k : Type} [Field k] [Algebra k ℂ] (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), (∀ z, z ∈ C ↔ D z = 0) ∧ ⇑D' = ⇑D ∧
      (∀ z : ℂ, IsAlgebraic C z → z ∈ C) ∧ IsAlgClosed C := by
  let S : Subfield ℂ :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      add_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      one_mem' := D.map_one_eq_zero
      zero_mem' := D.map_zero
      neg_mem' := fun {a} (x : D a = 0) => show D _ = 0 by simp [x]
      inv_mem' := fun a (x : D a = 0) => show D _ = 0 by simp [D.leibniz_inv, x] }
  obtain ⟨C, hC⟩ : ∃ C : IntermediateField ℚ ℂ, ∀ z, z ∈ C ↔ D z = 0 :=
    ⟨S.toIntermediateField fun q => SubfieldClass.ratCast_mem S q, fun _ => Iff.rfl⟩
  let D' : Derivation C ℂ ℂ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by simp [(hC _).1 c.2]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have cl : ∀ z : ℂ, IsAlgebraic C z → z ∈ C := fun z h => by
    have := D'.comp_aeval_eq z (minpoly C z)
    rw [minpoly.aeval, map_zero] at this
    exact (hC z).2 ((smul_eq_zero.1 this.symm).resolve_left
      ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval C z)))
  refine ⟨C, D', hC, rfl, cl, .of_exists_root _ fun p _ i => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p i.degree_pos.ne'
  refine ⟨⟨z, cl z ⟨p, i.ne_zero, hz⟩⟩, (map_eq_zero (algebraMap C ℂ)).1 ?_⟩
  exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ p).symm.trans hz

theorem artin_galois_eq_of_mvpoly_poly_lem_356 {K L : IntermediateField ℚ ℂ} (h : K ≤ L) {σ : Type} (y : σ → ℂ) (G : MvPolynomial σ K) :
    aeval y (map (IntermediateField.inclusion h).toRingHom G) = aeval y G := by
  rw [aeval_def, eval₂_map]
  rfl

theorem sum_eq_lem_12 (K : IntermediateField ℚ ℂ) [Countable K] : ∃ k : IntermediateField ℚ ℂ, Countable k ∧ K ≤ k ∧
    algebraicClosure ℚ ℂ ≤ k ∧ (∀ z : ℂ, z ∈ k ↔ IsAlgebraic K z) ∧ ∀ z : ℂ, IsAlgebraic k z → IsAlgebraic K z :=
  ⟨(algebraicClosure K ℂ).restrictScalars ℚ, Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (algebraicClosure K ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl)),
    fun z h => (algebraicClosure K ℂ).algebraMap_mem ⟨z, h⟩,
    fun _ h => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).tower_top K), fun _ => mem_algebraicClosure_iff,
    fun z (h : IsAlgebraic (algebraicClosure K ℂ) z) => h.restrictScalars K⟩

theorem wittPrimeDef_4 {C : Type} [Field C] [Algebra C ℂ] {t : Fin 2 → ℂ} (w : ℂ) (h : ∀ i, t i ∈ ArtinGaloisNs2896.MatrixLinearNs1980.IsArtinGaloisIffPred24 C {w}) :
    ¬ AlgebraicIndependent C t := fun a => by
  simpa using (ArtinGaloisNs2896.MatrixLinearNs1980.card_le_lem_658 t id a).trans (ArtinGaloisNs2896.MatrixLinearNs1980.card_le_lem_836 t (fun _ : Unit => w) (by simpa using h))

theorem core_arithmetic_eq_of_matrix_lem_476 (rat : MvpolyPolyAnalyticStruct4) (log : IsPolynomialRingsEqPred1598) (phi : IsMvpolyPolyIffPred12) (K : IntermediateField ℚ ℂ) [Countable K] {x : Fin 2 → ℂ}
    (tr : Transcendental K (x 0)) {N : ℕ} (h : IsPolynomialRingsExistsPred266 N (x 0) (x 1)) {G : MvPolynomial (Fin 2) K} (MatrixLinearNs1222 : G ≠ 0)
    (z : aeval x G = 0) : N ≤ G.totalDegree := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_372, linear_recurrence_eq_lem_844⟩ := sum_eq_lem_12 K
  have convexMeasureDef_126 : ∀ i, ∃ N, IsPolynomialRingsExistsPred266 N (x i) (x 0) := Fin.forall_fin_two.2
    ⟨⟨1, TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_eq_lem_7038 _⟩, N, PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 _ _ _ h⟩
  obtain ⟨D, t, P, Q, R, w, a, g, e, hD⟩ := log 2 k x ∅ {0} {0} ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320,
    fun i => iff_of_false (notMem_empty i) fun b => (convexMeasureDef_126 i).elim fun _ c => tr (artin_galois_prop_lem_2142 c (linear_recurrence_eq_lem_844 _ b)), subset_rfl,
    singleton_nonempty _, algebraicIndependent_unique_type_iff.2 (mt (linear_recurrence_eq_lem_844 _) tr),
    fun i => (convexMeasureDef_126 i).elim fun _ c => artin_galois_prop_lem_2142 (PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 _ _ _ c)
      (isAlgebraic_algebraMap (⟨x 0, IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem x (by simp))⟩ :
        IntermediateField.adjoin k (x '' (({0} : Finset (Fin 2)) : Set (Fin 2))))),
    fun i _ => ⟨0, mem_singleton_self _, convexMeasureDef_126 i⟩⟩
  obtain ⟨C, D', c1, c2, -⟩ := artin_galois_iff_lem_692 D
  have polynomial_rings_eq_lem_5520 : k ≤ C := fun u hu => (c1 u).2 (D.map_algebraMap ⟨u, hu⟩)
  obtain ⟨H, H1, H0⟩ : ∃ H : MvPolynomial (Fin 2) C, aeval t H = 0 ∧ H ≠ 0 := by
    have := mt algebraicIndependent_iff.2 (wittPrimeDef_4 (C := C) (t := t) (w none) fun i => by
      obtain ⟨-, -, b, c⟩ := hD i
      obtain ⟨c, d, f⟩ := c (notMem_empty i)
      rw [show a i = none from Option.eq_none_iff_forall_ne_some.2 fun b u => by simpa using c b u] at d f
      have u : ∀ e, g i e ∈ ArtinGaloisNs2896.MatrixLinearNs1980.IsArtinGaloisIffPred24 C {w none} := fun e => IntermediateField.algebraMap_mem _ (⟨g i e, (c1 _).2 (b e)⟩ : C)
      have v : w none ∈ ArtinGaloisNs2896.MatrixLinearNs1980.IsArtinGaloisIffPred24 C {w none} := ArtinGaloisNs2896.MatrixLinearNs1980.artin_galois_le_lem_2944 _ rfl
      exact ArtinGaloisNs2896.MatrixLinearNs1980.artin_galois_mem_lem_870 (add_mem (mul_mem (u 0) v) (u 1)) (add_mem (mul_mem (u 2) v) (u 3)) d f)
    push Not at this
    exact this
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := rat C D' t P Q R H (map (IntermediateField.inclusion (linear_recurrence_eq_lem_500.trans polynomial_rings_eq_lem_5520)).toRingHom G)
    (fun i => c2 ▸ ⟨mt (hD i).2.1.1 (notMem_empty i), (hD i).1⟩) H0
    ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 MatrixLinearNs1222) H1
    ((artin_galois_eq_of_mvpoly_poly_lem_356 _ _ G).trans ((artin_galois_eq_of_mvpoly_poly_lem_356 linear_recurrence_eq_lem_500 _ G).symm.trans ((e _).2 ((artin_galois_eq_of_mvpoly_poly_lem_356 linear_recurrence_eq_lem_500 _ G).trans z))))
  obtain ⟨Φ, -, f⟩ := phi N' (PolynomialRingsNs360.J.MatrixLinearNs1378.abs_lt_lem_402 polynomial_rings_not_lem_24)
  have v : ∀ y : Fin 2 → ℂ, aeval y (map (algebraMap ℚ k) Φ) = 0 ↔ IsPolynomialRingsExistsPred266 N' (y 0) (y 1) := fun y => by
    rw [aeval_map_algebraMap, ← f, show ![y 0, y 1] = y from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  exact (artin_galois_le_lem_3010 h ((v x).1 ((e _).1 ((v _).2 polynomial_rings_not_lem_24))) fun c => tr ((linear_recurrence_eq_lem_372 _).1 (linear_recurrence_eq_lem_320 (TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_mem_lem_980 c)))).trans
    (n1.trans (Finset.sup_mono (support_map_subset _ _)))

theorem artin_galois_le_lem_2984 (rat : MvpolyPolyAnalyticStruct4) (log : IsPolynomialRingsEqPred1598) (phi : IsMvpolyPolyIffPred12) (K : IntermediateField ℚ ℂ) [Countable K] {ι : Type} {δ : ℕ} {ξ : ι → ℂ}
    (h1 : 1 ≤ δ) (c : ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ PolynomialRingsNs756 K δ ξ S) {i a : ι}
    (tr : Transcendental K (ξ i)) {N : ℕ} (h : IsPolynomialRingsExistsPred266 N (ξ i) (ξ a)) : N ≤ δ := by
  classical
  obtain rfl | ne := eq_or_ne i a
  · exact (artin_galois_le_lem_3010 h (TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_eq_lem_7038 _) fun c => tr
      ((mem_algebraicClosure_iff.1 (TensorLiouvilleNs66.Z.CoreArithmeticNs3310.artin_galois_mem_lem_980 c)).tower_top K)).trans h1
  have hf : Function.Injective ![i, a] := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [ne, ne.symm]
  have v : ξ i ∈ ArtinGaloisNs2896.MatrixLinearNs1980.IsArtinGaloisIffPred24 K {ξ i} := ArtinGaloisNs2896.MatrixLinearNs1980.artin_galois_le_lem_2944 _ rfl
  obtain ⟨G, g1, g2, -, coreArithmeticDef_2204⟩ := (artin_galois_iff_of_inj_lem hf).1 ((c (univ.image ![i, a])).resolve_left fun b =>
    wittPrimeDef_4 (t := ξ ∘ ![i, a]) (ξ i) (Fin.forall_fin_two.2 ⟨v, ArtinGaloisNs2896.MatrixLinearNs1980.artin_galois_iff_lem_126.2 (artin_galois_prop_lem_2142 h (ArtinGaloisNs2896.MatrixLinearNs1980.artin_galois_iff_lem_126.1 v))⟩)
      (b.comp (fun j => ⟨_, mem_image_of_mem _ (mem_univ j)⟩) fun _ _ e => hf (congrArg (·.1) e)))
  exact (core_arithmetic_eq_of_matrix_lem_476 rat log phi K (x := ξ ∘ ![i, a]) tr h g1 coreArithmeticDef_2204).trans g2

end R

end

end ArtinGaloisNs1714
