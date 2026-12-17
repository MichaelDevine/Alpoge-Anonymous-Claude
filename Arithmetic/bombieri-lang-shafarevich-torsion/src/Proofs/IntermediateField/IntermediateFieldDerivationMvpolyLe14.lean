import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly69
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq19

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786

open aux_sym_1422 MvPolynomial Finset

noncomputable section

namespace R

theorem le_of_complex_lem_87 {N N' : ℕ} {x y : ℂ} (h : complexDef_349 N x y) (h' : complexDef_349 N' x y) (c : ¬ complexDef_637 x) : N ≤ N' := by
  have hN := aux_sym_1422.J.MatrixDetNs27.lt_of_complex_lem_23 h
  obtain ⟨τ, τ', e, rfl, rfl⟩ := h
  obtain ⟨g, -, d, p, m⟩ := aux_sym_1422.J.aux_lem_10723 N' τ τ' τ.im_pos τ'.im_pos (by simpa [aux_sym_1422.aux_sym_5590] using h')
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

theorem of_complex_lem_640 {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {N : ℕ} {x y : ℂ} (h : complexDef_349 N x y)
    (a : IsAlgebraic L x) : IsAlgebraic L y :=
  (aux_sym_2662.Z.aux_sym_8946.of_intermediate_field_complex_lem_14 _ (algebraicClosure L ℂ) (fun _ hz =>
    (Subfield.closure_le (t := (algebraicClosure L ℂ).toSubfield)).2 (Set.union_subset (by
      rintro _ ⟨c, rfl⟩
      exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).tower_top L))
      (Set.singleton_subset_iff.2 (mem_algebraicClosure_iff.2 a))) hz) (aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_31619 N x y h)).restrictScalars L

theorem aux_decl_907 {k : Type} [Field k] [Algebra k ℂ] (D : Derivation k ℂ ℂ) :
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

theorem intermediate_field_aeval_eq_of_mvpoly_lem {K L : IntermediateField ℚ ℂ} (h : K ≤ L) {σ : Type} (y : σ → ℂ) (G : MvPolynomial σ K) :
    aeval y (map (IntermediateField.inclusion h).toRingHom G) = aeval y G := by
  rw [aeval_def, eval₂_map]
  rfl

theorem aux_decl_91 (K : IntermediateField ℚ ℂ) [Countable K] : ∃ k : IntermediateField ℚ ℂ, Countable k ∧ K ≤ k ∧
    algebraicClosure ℚ ℂ ≤ k ∧ (∀ z : ℂ, z ∈ k ↔ IsAlgebraic K z) ∧ ∀ z : ℂ, IsAlgebraic k z → IsAlgebraic K z :=
  ⟨(algebraicClosure K ℂ).restrictScalars ℚ, Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (algebraicClosure K ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl)),
    fun z h => (algebraicClosure K ℂ).algebraMap_mem ⟨z, h⟩,
    fun _ h => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).tower_top K), fun _ => mem_algebraicClosure_iff,
    fun z (h : IsAlgebraic (algebraicClosure K ℂ) z) => h.restrictScalars K⟩

theorem aux_decl_560 {C : Type} [Field C] [Algebra C ℂ] {t : Fin 2 → ℂ} (w : ℂ) (h : ∀ i, t i ∈ AuxNs6287.aux_sym_7729.intermediateFieldDef_15 C {w}) :
    ¬ AlgebraicIndependent C t := fun a => by
  simpa using (AuxNs6287.aux_sym_7729.card_le_lem_235 t id a).trans (AuxNs6287.aux_sym_7729.card_le_lem_299 t (fun _ : Unit => w) (by simpa using h))

theorem aux_sym_5807 (rat : auxDef_4220) (log : auxDef_13449) (phi : auxDef_5472) (K : IntermediateField ℚ ℂ) [Countable K] {x : Fin 2 → ℂ}
    (tr : Transcendental K (x 0)) {N : ℕ} (h : complexDef_349 N (x 0) (x 1)) {G : MvPolynomial (Fin 2) K} (aux_sym_4746 : G ≠ 0)
    (z : aeval x G = 0) : N ≤ G.totalDegree := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_4183, aux_sym_9236⟩ := aux_decl_91 K
  have aux_sym_1530 : ∀ i, ∃ N, complexDef_349 N (x i) (x 0) := Fin.forall_fin_two.2
    ⟨⟨1, aux_sym_2662.Z.aux_sym_8946.of_complex_lem_624 _⟩, N, aux_sym_1422.J.aux_lem_25185 _ _ _ h⟩
  obtain ⟨D, t, P, Q, R, w, a, g, e, hD⟩ := log 2 k x ∅ {0} {0} ⟨aux_sym_5336, aux_sym_3657,
    fun i => iff_of_false (notMem_empty i) fun b => (aux_sym_1530 i).elim fun _ c => tr (of_complex_lem_640 c (aux_sym_9236 _ b)), subset_rfl,
    singleton_nonempty _, algebraicIndependent_unique_type_iff.2 (mt (aux_sym_9236 _) tr),
    fun i => (aux_sym_1530 i).elim fun _ c => of_complex_lem_640 (aux_sym_1422.J.aux_lem_25185 _ _ _ c)
      (isAlgebraic_algebraMap (⟨x 0, IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem x (by simp))⟩ :
        IntermediateField.adjoin k (x '' (({0} : Finset (Fin 2)) : Set (Fin 2))))),
    fun i _ => ⟨0, mem_singleton_self _, aux_sym_1530 i⟩⟩
  obtain ⟨C, D', c1, c2, -⟩ := aux_decl_907 D
  have aux_sym_8232 : k ≤ C := fun u hu => (c1 u).2 (D.map_algebraMap ⟨u, hu⟩)
  obtain ⟨H, H1, H0⟩ : ∃ H : MvPolynomial (Fin 2) C, aeval t H = 0 ∧ H ≠ 0 := by
    have := mt algebraicIndependent_iff.2 (aux_decl_560 (C := C) (t := t) (w none) fun i => by
      obtain ⟨-, -, b, c⟩ := hD i
      obtain ⟨c, d, f⟩ := c (notMem_empty i)
      rw [show a i = none from Option.eq_none_iff_forall_ne_some.2 fun b u => by simpa using c b u] at d f
      have u : ∀ e, g i e ∈ AuxNs6287.aux_sym_7729.intermediateFieldDef_15 C {w none} := fun e => IntermediateField.algebraMap_mem _ (⟨g i e, (c1 _).2 (b e)⟩ : C)
      have v : w none ∈ AuxNs6287.aux_sym_7729.intermediateFieldDef_15 C {w none} := AuxNs6287.aux_sym_7729.aux_subset_lem_181 _ rfl
      exact AuxNs6287.aux_sym_7729.mem_of_intermediate_field_lem_15 (add_mem (mul_mem (u 0) v) (u 1)) (add_mem (mul_mem (u 2) v) (u 3)) d f)
    push Not at this
    exact this
  obtain ⟨N', n1, aux_sym_6544⟩ := rat C D' t P Q R H (map (IntermediateField.inclusion (aux_sym_5555.trans aux_sym_8232)).toRingHom G)
    (fun i => c2 ▸ ⟨mt (hD i).2.1.1 (notMem_empty i), (hD i).1⟩) H0
    ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 aux_sym_4746) H1
    ((intermediate_field_aeval_eq_of_mvpoly_lem _ _ G).trans ((intermediate_field_aeval_eq_of_mvpoly_lem aux_sym_5555 _ G).symm.trans ((e _).2 ((intermediate_field_aeval_eq_of_mvpoly_lem aux_sym_5555 _ G).trans z))))
  obtain ⟨Φ, -, f⟩ := phi N' (aux_sym_1422.J.MatrixDetNs27.lt_of_complex_lem_23 aux_sym_6544)
  have v : ∀ y : Fin 2 → ℂ, aeval y (map (algebraMap ℚ k) Φ) = 0 ↔ complexDef_349 N' (y 0) (y 1) := fun y => by
    rw [aeval_map_algebraMap, ← f, show ![y 0, y 1] = y from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  exact (le_of_complex_lem_87 h ((v x).1 ((e _).1 ((v _).2 aux_sym_6544))) fun c => tr ((aux_sym_4183 _).1 (aux_sym_3657 (aux_sym_2662.Z.aux_sym_8946.complex_mem_lem_61 c)))).trans
    (n1.trans (Finset.sup_mono (support_map_subset _ _)))

theorem aux_sym_8717 (rat : auxDef_4220) (log : auxDef_13449) (phi : auxDef_5472) (K : IntermediateField ℚ ℂ) [Countable K] {ι : Type} {δ : ℕ} {ξ : ι → ℂ}
    (h1 : 1 ≤ δ) (c : ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ aux_sym_3505 K δ ξ S) {i a : ι}
    (tr : Transcendental K (ξ i)) {N : ℕ} (h : complexDef_349 N (ξ i) (ξ a)) : N ≤ δ := by
  classical
  obtain rfl | ne := eq_or_ne i a
  · exact (le_of_complex_lem_87 h (aux_sym_2662.Z.aux_sym_8946.of_complex_lem_624 _) fun c => tr
      ((mem_algebraicClosure_iff.1 (aux_sym_2662.Z.aux_sym_8946.complex_mem_lem_61 c)).tower_top K)).trans h1
  have hf : Function.Injective ![i, a] := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [ne, ne.symm]
  have v : ξ i ∈ AuxNs6287.aux_sym_7729.intermediateFieldDef_15 K {ξ i} := AuxNs6287.aux_sym_7729.aux_subset_lem_181 _ rfl
  obtain ⟨G, g1, g2, -, aux_sym_8244⟩ := (iff_of_finset_lem_35 hf).1 ((c (univ.image ![i, a])).resolve_left fun b =>
    aux_decl_560 (t := ξ ∘ ![i, a]) (ξ i) (Fin.forall_fin_two.2 ⟨v, AuxNs6287.aux_sym_7729.intermediate_field_iff_lem_2.2 (of_complex_lem_640 h (AuxNs6287.aux_sym_7729.intermediate_field_iff_lem_2.1 v))⟩)
      (b.comp (fun j => ⟨_, mem_image_of_mem _ (mem_univ j)⟩) fun _ _ e => hf (congrArg (·.1) e)))
  exact (aux_sym_5807 rat log phi K (x := ξ ∘ ![i, a]) tr h g1 aux_sym_8244).trans g2

end R

end

end AuxNs3786
