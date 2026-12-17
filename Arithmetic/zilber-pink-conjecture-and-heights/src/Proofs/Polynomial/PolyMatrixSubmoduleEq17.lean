import Proofs.Galois.GaloisNumberFieldMatrix41
import Proofs.NumberField.NumberFieldMatrixDetEq22
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero4
import Proofs.Galois.GaloisNumberFieldValuation8
import Proofs.Matrix.MatrixLinearMapRingHomIff3
import Proofs.Polynomial.PolyMatrixRingHom9
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module
section
variable {A B : Type} [Field A] [Field B] [Algebra A B] {ι κ μ : Type} [Fintype ι]
variable (A) in
theorem aux_eq_lem_9857 (y : ι → B) : ∃ (κ : Type) (s : Finset κ) (c : κ → B) (φ : κ → B →ₗ[A] A),
    ∀ i, y i = ∑ k ∈ s, c k * algebraMap A B (φ k (y i)) := by
  classical
  have b := Basis.ofVectorSpace A B
  exact ⟨_, Finset.univ.biUnion fun i => (b.repr (y i)).support, b, b.coord, fun i =>
    (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
        (by simp [Algebra.smul_def, mul_comm]))⟩
theorem alg_hom_eq_of_linear_map_lem_3 (φ : B →ₗ[A] A) (a : A) (x : B) : φ (algebraMap A B a * x) = a * φ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem submodule_linear_map_iff_lem_2 {V : Submodule A (ι → A)} {y : ι → B} :
    y ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A))) ↔ ∀ φ : B →ₗ[A] A, φ ∘ y ∈ V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ V) (funext fun i => ((mul_comm _ _).trans (alg_hom_eq_of_linear_map_lem_3 φ (x i) 1).symm).trans
        (congrArg φ (mul_one _)))).mp (V.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_zero)).mpr V.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_add _ _)).mpr (V.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft A c)
  · obtain ⟨κ, s, c, φ, e⟩ := aux_eq_lem_9857 A y
    rw [show y = ∑ k ∈ s, c k • (algebraMap A B ∘ (φ k ∘ y)) from funext fun i => (e i).trans (by simp)]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (φ k), rfl⟩)
theorem mem_of_submodule_alg_hom_lem_5 {V : Submodule A (ι → A)} {x : ι → A}
    (h : algebraMap A B ∘ x ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A)))) : x ∈ V := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap A B).injective)
  exact (congrArg (· ∈ V) (funext fun i => LinearMap.congr_fun e (x i))).mp (submodule_linear_map_iff_lem_2.1 h φ)
theorem aux_eq_lem_13155 (φ : B →ₗ[A] A) (M : Matrix κ ι A) (y : ι → B) : φ ∘ (M.map (algebraMap A B) *ᵥ y) = M *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mulVec, dotProduct, alg_hom_eq_of_linear_map_lem_3]
theorem aux_eq_lem_4021 (φ : B →ₗ[A] A) (M : Matrix κ ι A) (X : Matrix ι μ B) : (M.map (algebraMap A B) * X).map φ = M * X.map φ :=
  Matrix.ext fun i j => by simp [mul_apply, alg_hom_eq_of_linear_map_lem_3]
theorem aux_sym_6485 (φ : B →ₗ[A] A) (X : Matrix μ ι B) (M : Matrix ι κ A) : (X * M.map (algebraMap A B)).map φ = X.map φ * M :=
  Matrix.ext fun i j => by simp [mul_apply, mul_comm (X _ _), alg_hom_eq_of_linear_map_lem_3, mul_comm (φ _)]
end

variable {n m : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {V N I : aux_sym_6650 n K} {x y a b : aux_sym_3583 n K} {g ε ε' X : aux_sym_5046 n K}
theorem aux_iff_lem_1782 : x ∈ aux_sym_9307 L V ↔ ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by
  simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [aux_eq_lem_10312 b, neg_mem_iff]
theorem aux_lem_1043 : aux_sym_9307 L V = ⊤ ↔ ∀ x, ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by simp only [Submodule.eq_top_iff', aux_iff_lem_1782]
theorem aux_lem_19648 : Lie.Sub L (aux_sym_9307 L V) := fun x u y v => aux_iff_lem_1782.2 fun b w => by
  rw [Lie.aux_sym_1028, aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem (aux_iff_lem_1782.1 u _ (aux_iff_lem_1782.1 v b w)) (aux_iff_lem_1782.1 v _ (aux_iff_lem_1782.1 u b w))
theorem linear_map_iff_lem_3 (i : ε * ε = ε) : x ∈ LinearMap.range ε.mulVecLin ↔ ε *ᵥ x = x :=
  ⟨fun ⟨y, e⟩ => by rw [← e, mulVecLin_apply, mulVec_mulVec, i], fun e => ⟨x, e⟩⟩
theorem aux_eq_lem_14165 (c : ε ∈ aux_decl_138 L K) (x y : aux_sym_3583 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [mulVec_mulVec, aux_sym_3892.1 c, mulVec_mulVec]
theorem aux_eq_lem_12483 (c : ε ∈ aux_decl_138 L K) (x y : aux_sym_3583 n K) : ad L K (ε *ᵥ x) *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [aux_eq_lem_2242 c, ← mulVec_mulVec, aux_eq_lem_14165 c]
theorem aux_eq_lem_12931 (c : ε ∈ aux_decl_138 L K) (i : ε * ε = ε) (h : AuxNs3201 L (LinearMap.range ε.mulVecLin)) (z : V ≠ ⊥)
    (l : V ≤ LinearMap.range ε.mulVecLin) (k : ∀ x, ε *ᵥ x ∈ aux_sym_9307 L V) : V = LinearMap.range ε.mulVecLin :=
  l.antisymm (h.2 ⟨z, aux_lem_1043.2 fun x b u => by
    have := aux_iff_lem_1782.1 (k x) b u
    rwa [aux_eq_lem_12483 c, (linear_map_iff_lem_3 i).1 (l u)] at this⟩ l)
theorem aux_sym_10934 {S : Set (aux_sym_5046 n K)} (h : ∀ g ∈ S, ∀ v ∈ V, g *ᵥ v ∈ V) (m : g ∈ Algebra.adjoin K S) : ∀ v ∈ V, g *ᵥ v ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c u
  | add a b _ _ p q => exact fun v u => by rw [add_mulVec]; exact add_mem (p v u) (q v u)
  | mul a b _ _ p q => exact fun v u => by rw [← mulVec_mulVec]; exact p _ (q v u)
theorem of_matrix_ring_hom_lem {R S : Type} [CommRing R] [CommRing S] {L' : MatrixSumStruct m} (f : R →+* S) {P : Matrix (Fin n) (Fin m) R} (l : aux_sym_10518 L' L P) :
    aux_sym_10518 L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * aux_sym_5248 L' S (Pi.single i 1) = aux_sym_5248 L S (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_2050] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
variable [CharZero K]
theorem eq_of_matrix_ring_hom_lem_15 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {a b : Type} (A : Matrix a b ℚ) : (aux_sym_3042 K A).map f = aux_sym_3042 K' A :=
  Matrix.ext fun _ _ => map_ratCast f _
theorem eq_of_ring_hom_lem_31 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (x : aux_sym_3583 n ℚ) : f ∘ aux_sym_10744 K x = aux_sym_10744 K' x :=
  funext fun _ => map_ratCast f _
theorem aux_sym_10330 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (c : X ∈ aux_decl_138 L K) : X.map f ∈ aux_decl_138 L K' := aux_mem_lem_221 fun x => by
  rw [← eq_of_matrix_ring_hom_lem_15 f, ← Matrix.map_mul, ← Matrix.map_mul, ← aux_eq_lem_13835, aux_sym_3892.1 c]
theorem submodule_mem_lem_43 (h : X ∈ aux_decl_138 L K) : X ∈ Submodule.span K (aux_sym_3042 K '' (aux_decl_138 L ℚ : Set (aux_sym_5046 n ℚ))) := by
  obtain ⟨κ, s, c, φ, e⟩ := aux_eq_lem_9857 ℚ fun p : Fin n × Fin n => X p.1 p.2
  rw [show X = ∑ k ∈ s, c k • aux_sym_3042 K (X.map (φ k)) from Matrix.ext fun i j => (e (i, j)).trans (by simp [aux_sym_3042, Matrix.sum_apply])]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, aux_sym_3892.2 fun x => ?_, rfl⟩)
  rw [← aux_sym_6485, ← aux_eq_lem_4021]
  have := aux_sym_3892.1 h (aux_sym_10744 K x)
  rw [aux_eq_lem_13835] at this
  exact congrArg (·.map (φ k)) this
theorem mem_of_submodule_lem_60 {S : Submodule K (aux_sym_5046 n K)} (k : ∀ ω ∈ aux_decl_138 L ℚ, aux_sym_3042 K ω ∈ S) (h : X ∈ aux_decl_138 L K) : X ∈ S :=
  (Submodule.span_le.2 (Set.image_subset_iff.2 k)) (submodule_mem_lem_43 h)
theorem aux_lem_31827 (k : ∀ ω ∈ aux_decl_138 L ℚ, g * aux_sym_3042 K ω = aux_sym_3042 K ω * g) (h : X ∈ aux_decl_138 L K) : g * X = X * g :=
  mem_of_submodule_lem_60 (S := LinearMap.eqLocus (LinearMap.mulLeft K g) (LinearMap.mulRight K g)) k h
theorem aux_mem_lem_651 (k : ∀ ω ∈ aux_decl_138 L ℚ, ∀ v ∈ V, aux_sym_3042 K ω *ᵥ v ∈ V) (h : X ∈ aux_decl_138 L K) : ∀ v ∈ V, X *ᵥ v ∈ V :=
  show X ∈ E.PadicMatrixNs.aux_sym_3340 (V : Set _) V from mem_of_submodule_lem_60 k h
theorem submodule_mem_lem_28 {D : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n K} (h : ∀ t ∈ U, ad D.L K (aux_sym_10744 K t) *ᵥ y = 0) :
    y ∈ Submodule.span K (aux_sym_10744 K '' (D.aux_sym_5619 U : Set _)) := aux_sym_4674.2 fun φ => aux_iff_lem_1823.2 fun t u => by
  rw [← aux_eq_lem_13155]
  have := h t u
  rw [aux_eq_lem_13835] at this
  exact (congrArg (φ ∘ ·) this).trans (funext fun _ => φ.map_zero)
variable {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L)
include aux_sym_5952
theorem aux_sym_3763 (h : aux_sym_9307 L N = ⊤) : ∃ ε ∈ aux_decl_138 L K, ε * ε = ε ∧ LinearMap.range ε.mulVecLin = N := by
  letI := LT.aux_sym_8942 L K; letI := LT.la L K
  haveI := LT.aux_lem_29580 L K aux_sym_5952
  let N' : LieIdeal K (aux_sym_3583 n K) := ⟨N, fun {x b} u => aux_lem_1043.1 h x b u⟩
  obtain ⟨M, c⟩ := exists_isCompl N'
  have c' : IsCompl N M.toSubmodule := LieSubmodule.isCompl_toSubmodule.2 c
  let f := N.subtype ∘ₗ N.linearProjOfIsCompl _ c'
  have f1 : ∀ x ∈ N, f x = x := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left c' ⟨x, u⟩)
  have f2 : ∀ x ∈ M, f x = 0 := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right c' ⟨x, u⟩)
  have aux_sym_2616 : ∀ x, f x ∈ N := fun x => Subtype.prop _
  have e : ∀ z, LinearMap.toMatrix' f *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' f, aux_sym_3892.2 fun x => ext_iff_mulVec.2 fun z => ?_, ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, e, e, f1 _ (aux_sym_2616 z)], le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ aux_sym_2616 z) fun z w => ⟨z, (e z).trans (f1 z w)⟩⟩
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Submodule.mem_sup.1 (c'.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, mulVec_add, map_add, map_add, f1 u hu, f2 v aux_sym_6589, f1 _ (aux_lem_1043.1 h x u hu),
    f2 (ad L K x *ᵥ v) (M.lie_mem (x := x) aux_sym_6589), add_zero, add_zero]
theorem eq_of_linear_map_lem_69 [IsAlgClosed K] (c : ε ∈ aux_decl_138 L K) (i : ε * ε = ε) (h : AuxNs3201 L (LinearMap.range ε.mulVecLin)) (u : X ∈ aux_decl_138 L K) :
    ∃ z : K, ε * X = z • ε := by
  have k : ∀ v ∈ LinearMap.range ε.mulVecLin, X.mulVecLin v ∈ LinearMap.range ε.mulVecLin := fun v w => (linear_map_iff_lem_3 i).2 (by
    rw [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_2951 aux_sym_5952 c u, ← mulVec_mulVec, (linear_map_iff_lem_3 i).1 w])
  haveI := Submodule.nontrivial_iff_ne_bot.2 h.1.1
  obtain ⟨z, e⟩ := End.exists_eigenvalue (X.mulVecLin.restrict k)
  obtain ⟨v, e1, e2⟩ := e.exists_hasEigenvector
  have aux_sym_7858 : X *ᵥ v.1 = z • v.1 := congrArg Subtype.val (End.mem_eigenspace_iff.1 e1)
  have := aux_eq_lem_12931 (V := LinearMap.range ε.mulVecLin ⊓ End.eigenspace X.mulVecLin z) c i h
    ((Submodule.ne_bot_iff _).2 ⟨v.1, ⟨v.2, End.mem_eigenspace_iff.2 aux_sym_7858⟩, fun z => e2 (Subtype.ext z)⟩) inf_le_left fun x =>
      aux_iff_lem_1782.2 fun b w => ⟨aux_lem_1043.1 h.1.2 _ b w.1, End.mem_eigenspace_iff.2 (by
        rw [mulVecLin_apply, aux_eq_lem_14165 u, show X *ᵥ b = z • b from End.mem_eigenspace_iff.1 w.2, mulVec_smul])⟩
  refine ⟨z, ext_iff_mulVec.2 fun y => ?_⟩
  rw [aux_eq_lem_2951 aux_sym_5952 c u, ← mulVec_mulVec, smul_mulVec]
  exact End.mem_eigenspace_iff.1 (this.ge ⟨y, rfl⟩).2
theorem eq_of_linear_map_lem_14 (h : ∀ ε ∈ aux_decl_138 L K, ε * ε = ε → AuxNs3201 L (LinearMap.range ε.mulVecLin) → ∀ x, ε *ᵥ x ∈ V) : V = ⊤ := by
  let N : aux_sym_6650 n K := sSup {W | aux_sym_9307 L W = ⊤ ∧ W ≤ V}
  have n1 : aux_sym_9307 L N = ⊤ := aux_lem_1043.2 fun x => (sSup_le (a := N.comap (ad L K x).mulVecLin) fun W w b u =>
    (le_sSup w : W ≤ N) (aux_lem_1043.1 w.1 x b u))
  obtain ⟨ε, c, i, r⟩ := aux_sym_3763 aux_sym_5952 n1
  by_cases z : LinearMap.ker ε.mulVecLin = ⊥
  · exact top_le_iff.1 ((r.symm.trans (LinearMap.ker_eq_bot_iff_range_eq_top.1 z)).ge.trans (sSup_le fun _ w => w.2))
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : aux_sym_6650 n K => V ≠ ⊥ ∧ aux_sym_9307 L V = ⊤) _ ⟨z, aux_lem_1043.2 fun x b
    (u : ε *ᵥ b = 0) => show ε *ᵥ _ = 0 by rw [aux_eq_lem_14165 c, u, mulVec_zero]⟩
  obtain ⟨ε', c', i', r'⟩ := aux_sym_3763 aux_sym_5952 m.1.2
  have : M ≤ N := le_sSup ⟨m.1.2, r' ▸ fun _ ⟨x, e⟩ => e ▸ h ε' c' i' (r' ▸ m) x⟩
  exact absurd (eq_bot_iff.2 fun x u => ((linear_map_iff_lem_3 i).1 (r.ge (this u))).symm.trans (l u)) m.1.1
omit aux_sym_5952
open Polynomial in
theorem aux_lem_26152 {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} (p : x ∈ aux_sym_8060 D.L) {t : aux_sym_3583 D.n ℚ} (h : ad D.L ℝ x *ᵥ aux_sym_8218 t = 0) :
    End.IsSemisimple (toLinAlgEquiv' (ad D.L K (aux_sym_10744 K t))) := by
  have z : minpoly ℚ (ad D.L ℚ t) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨P, s, k, d⟩ : ∃ P : ℚ[X], Squarefree P ∧ ∃ k, minpoly ℚ (ad D.L ℚ t) ∣ P ^ k := by
    obtain ⟨P, k, s, -, d⟩ := exists_squarefree_dvd_pow_of_ne_zero z
    exact ⟨P, s, k, d⟩
  have c : ad D.L ℝ x * ad D.L ℝ (aux_sym_8218 t) = ad D.L ℝ (aux_sym_8218 t) * ad D.L ℝ x := sub_eq_zero.1 (by rw [← aux_eq_lem_5927, h, aux_eq_zero_lem_1359])
  have e : aeval (ad D.L ℚ t) P = 0 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) (aux_sym_2902.PolyMatrixNs23.aux_sym_3752 p.2 (A := ad D.L ℝ (aux_sym_8218 t)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, aux_eq_lem_351, neg_mul, mul_assoc, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, (Commute.pow_left c 2).eq]) fun μ v u => by
    have u' : (ad D.L ℚ t).map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v := by rw [← u, aux_eq_lem_11692]; rfl
    have e1 := aux_sym_2902.PolyMatrixNs23.ev u' (P ^ k)
    rw [(minpoly.dvd_iff.1 d :), Matrix.map_zero _ Rat.cast_zero, zero_mulVec, map_pow] at e1
    simp only [Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
    rw [aux_sym_2902.PolyMatrixNs23.ev u' P]
    exact smul_eq_zero.2 ((smul_eq_zero.1 e1.symm).imp_left eq_zero_of_pow_eq_zero))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := P.map (algebraMap ℚ K))
    (PerfectField.separable_iff_squarefree.2 s).map.squarefree ?_
  rw [aeval_algHom_apply, aeval_map_algebraMap, aux_eq_lem_13835]
  have := aeval_algHom_apply (Algebra.ofId ℚ K).mapMatrix (ad D.L ℚ t) P
  rw [e, map_zero] at this
  exact (congrArg _ this).trans (map_zero _)
theorem of_submodule_lem_40 {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {S : Set (End K E)} (s : ∀ f ∈ S, f.IsSemisimple)
    (c : ∀ f ∈ S, ∀ g ∈ S, Commute f g) {f : End K E} (m : f ∈ Submodule.span K S) : f.IsSemisimple := by
  have c1 : ∀ f ∈ Submodule.span K S, ∀ g ∈ Submodule.span K S, Commute f g := fun f u g v =>
    Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight K g) (LinearMap.mulLeft K g)) |>.2 (fun f u =>
      Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft K f) (LinearMap.mulRight K f)) |>.2 (c f u) v) u
  induction m using Submodule.span_induction with
  | mem f m => exact s f m
  | zero => exact End.isSemisimple_zero
  | add a b u v p q => exact p.add_of_commute (c1 a u b v) q
  | smul t a _ p => exact End.IsSemisimple_smul t p
theorem of_submodule_lem_15 {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} (p : D.aux_sym_7570 𝔱 x) (c : D.aux_sym_5619 𝔱 = 𝔱) {W : aux_sym_5046 D.n K} (w : Lie.AuxNs120 D.L W)
    {a : aux_sym_3583 D.n K} (m : W⁻¹ *ᵥ a ∈ Submodule.span K (aux_sym_10744 K '' (𝔱 : Set _))) : (minpoly K (ad D.L K a)).Separable := by
  have i := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 w.1)
  have s : End.IsSemisimple (toLinAlgEquiv' (ad D.L K (W⁻¹ *ᵥ a))) := by
    generalize W⁻¹ *ᵥ a = b at m
    have := Submodule.apply_mem_span_image_of_mem_span ((toLinAlgEquiv' : aux_sym_5046 D.n K ≃ₐ[K] _).toLinearMap ∘ₗ aux_sym_5248 D.L K) m
    refine of_submodule_lem_40 ?_ ?_ this
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
      exact aux_lem_26152 (connectedComponentIn_subset _ _ p.1) (aux_iff_lem_1689.1 (c.symm ▸ aux_sym_7515 u : aux_sym_8218 t ∈ aux_sym_4713 (D.aux_sym_5619 𝔱)) x p.2.2)
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩ _ ⟨_, ⟨t', u', rfl⟩, rfl⟩
      have : Commute (ad D.L K (aux_sym_10744 K t)) (ad D.L K (aux_sym_10744 K t')) := sub_eq_zero.1 (by
        rw [← aux_eq_lem_5927, aux_eq_lem_13835, aux_sym_2247, aux_iff_lem_1823.1 (c.ge u') t u, aux_eq_lem_13835, aux_eq_zero_lem_1359, matrix_eq_zero_lem_18])
      exact this.map (toLinAlgEquiv' : aux_sym_5046 D.n K ≃ₐ[K] _)
  have e := s.minpoly_squarefree
  rw [minpoly.algEquiv_eq] at e
  refine (PerfectField.separable_iff_squarefree.2 e).of_dvd (minpoly.dvd _ _ ?_)
  have : ad D.L K a = MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct w.1.unit) (ad D.L K (W⁻¹ *ᵥ a)) := by
    rw [MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv, IsUnit.unit_spec,
      ← aux_sym_10576.aux_eq_lem_13733 w.2 i, mulVec_mulVec, i, one_mulVec]
  rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end aux_sym_6671.E7
