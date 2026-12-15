import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped Matrix

namespace ProjectiveVarieties
namespace ArtinGaloisNs1548

section PolynomialRingsChainNs4
variable {R : Type} [CommRing R] {c : ℕ} {m : Type} [Fintype m]

theorem det_prod_prop_of_matrix_lem (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) :
    (P * Q).det = ∑ f : Fin c → m, (∏ i, P i (f i)) * (Q.submatrix f id).det := by
  have e : ∀ i, (P * Q) i = ∑ k, P i k • Q k := fun i => by
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have s := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_sum
    (fun i k => P i k • Q k)
  have t : ∀ f : Fin c → m, (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap
      (fun i => P i (f i) • Q (f i)) = (∏ i, P i (f i)) * (Q.submatrix f id).det := fun f => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  show Matrix.detRowAlternating (fun i => (P * Q) i) = _
  simp_rw [e]
  exact s.trans (Finset.sum_congr rfl fun f _ => t f)

theorem lin_indep_prop_of_matrix_lem_2 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (Q.submatrix f id).det ≠ 0 := by
  rw [det_prod_prop_of_matrix_lem] at h
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (Finset.sum_eq_zero fun f _ => by rw [hc f, mul_zero])

theorem tendsto_exp_exists_lem (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (P.submatrix id f).det ≠ 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul] at h
  obtain ⟨f, hf⟩ := lin_indep_prop_of_matrix_lem_2 _ _ h
  exact ⟨f, by rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]⟩

end PolynomialRingsChainNs4

section complexAnalyticDef_28
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

def matrix_linear_ne_zero_lem_760 {J : Type} (G : J → CombinatoricsGraphNs8 N A) : Matrix J (Fin N) k := Matrix.of fun j i => eval₂ φ x (pderiv i (G j))

theorem det_eq_lem_316 {J : Type} (G : J → CombinatoricsGraphNs8 N A) {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) = ((matrix_linear_ne_zero_lem_760 φ x G).submatrix ι κ).det := (eval₂Hom φ x).map_det _

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {J T : Type} [Fintype T] (F : J → CombinatoricsGraphNs8 N A) (H : T → CombinatoricsGraphNs8 N A) (M : J → T → CombinatoricsGraphNs8 N A)
    (hF : ∀ j, F j = ∑ t, M j t * H t) (hH : ∀ t, eval₂ φ x (H t) = 0) (j : J) (i : Fin N) :
    eval₂ φ x (pderiv i (F j)) = ∑ t, eval₂ φ x (M j t) * eval₂ φ x (pderiv i (H t)) := by
  rw [hF j]
  simp only [map_sum, eval₂_sum, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hH, zero_mul, add_zero]

theorem coeffDef_2 {J : Type} [Fintype J] {G : J → CombinatoricsGraphNs8 N A} {f : CombinatoricsGraphNs8 N A} (hf : f ∈ gen G) :
    ∃ M : J → CombinatoricsGraphNs8 N A, f = ∑ j, M j * G j := by
  obtain ⟨M, e⟩ := (Submodule.mem_span_range_iff_exists_fun (CombinatoricsGraphNs8 N A)).1 hf
  exact ⟨M, by rw [← e]; simp only [smul_eq_mul]⟩

theorem ideal_sum_mem_lem_6 {T : Type} [Fintype T] (G : T → CombinatoricsGraphNs8 N A) (M : T → CombinatoricsGraphNs8 N A) : ∑ t, M t * G t ∈ gen G :=
  Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem matrix_linear_mem_of_ideal_lem_16 {J : Type} [Fintype J] {G : J → CombinatoricsGraphNs8 N A} {I : Ideal (CombinatoricsGraphNs8 N A)} {h : CombinatoricsGraphNs8 N A} (hh : ∀ j, h * G j ∈ I)
    {f : CombinatoricsGraphNs8 N A} (hf : f ∈ gen G) : h * f ∈ I := by
  obtain ⟨M, rfl⟩ := coeffDef_2 hf
  rw [Finset.mul_sum]
  exact I.sum_mem fun j _ => by rw [mul_left_comm]; exact I.mul_mem_left _ (hh j)

theorem transfer {J J' : Type} [Fintype J'] {G : J → CombinatoricsGraphNs8 N A} {G' : J' → CombinatoricsGraphNs8 N A} (e : gen G = gen G')
    (o : ArtinGaloisNs2186 (gen G) φ x) {c : ℕ} {ι : Fin c → J} {κ : Fin c → Fin N} (h : eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) ≠ 0) :
    ∃ ι' : Fin c → J', eval₂ φ x (mvpolyPolyMvpolyDef G' ι' κ) ≠ 0 := by
  have m : ∀ t, G (ι t) ∈ gen G' := fun t => by rw [← e]; exact Ideal.subset_span ⟨ι t, rfl⟩
  choose M hM using fun t => coeffDef_2 (m t)
  have v : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have q : (matrix_linear_ne_zero_lem_760 φ x G).submatrix ι κ = Matrix.of (fun t j => eval₂ φ x (M t j)) * (matrix_linear_ne_zero_lem_760 φ x G').submatrix id κ := by
    ext t i
    simp only [Matrix.submatrix_apply, matrix_linear_ne_zero_lem_760, Matrix.of_apply, Matrix.mul_apply, id_eq]
    exact matrix_linear_prop_of_mvpoly_poly_lem_16 φ x (G ∘ ι) G' M hM v t (κ i)
  rw [det_eq_lem_316, q] at h
  obtain ⟨f, hf⟩ := lin_indep_prop_of_matrix_lem_2 _ _ h
  exact ⟨f, by rwa [det_eq_lem_316]⟩

end complexAnalyticDef_28

section One
variable {N : ℕ} {A : Type} [CommRing A]

theorem core_arithmetic_eq_lem_94 {J J' : Type} [Fintype J'] {G : J → CombinatoricsGraphNs8 N A} {G' : J' → CombinatoricsGraphNs8 N A} (e : gen G = gen G') {c : ℕ}
    (hr : ConvexMeasureNs60 c G) : ConvexMeasureNs60 c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ x o
  obtain ⟨ι', h'⟩ := transfer φ x e o hx
  exact ⟨ι', κ, h'⟩

theorem matrix_linear_prop_lem_2310 {J J' : Type} [Fintype J] [Fintype J'] {G : J → CombinatoricsGraphNs8 N A} {G' : J' → CombinatoricsGraphNs8 N A} (e : gen G = gen G')
    {c : ℕ} (hs : IdealStruct78 c G) : IdealStruct78 c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ x o
  rw [eval₂_mul] at hx
  have hh : eval₂ φ x h ≠ 0 := left_ne_zero_of_mul hx
  obtain ⟨ι', hι'⟩ := transfer φ x e o (right_ne_zero_of_mul hx)
  have h_step_hyp_33472 : ∀ j, eval₂ φ x (G j) = 0 := fun j => o.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  have h_step_hyp_35832 : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have hG' : ∀ j, h * G' j ∈ gen (G ∘ ι) := fun j => matrix_linear_mem_of_ideal_lem_16 hm (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  choose B hB using fun j => coeffDef_2 (hG' j)
  let MatrixLinearNs298 : Matrix (Fin c) (Fin c) (CombinatoricsGraphNs8 N A) := Matrix.of fun s t => B (ι' s) t
  have key : ∀ t, MatrixLinearNs298.det * G (ι t) ∈ gen (G' ∘ ι') := by
    intro t
    have h3 : MatrixLinearNs298 *ᵥ (fun u => G (ι u)) = fun s => h * G' (ι' s) := by
      funext s
      simp only [Matrix.mulVec, dotProduct, MatrixLinearNs298, Matrix.of_apply]
      exact (hB (ι' s)).symm
    have h1 : MatrixLinearNs298.adjugate *ᵥ (MatrixLinearNs298 *ᵥ fun u => G (ι u)) = MatrixLinearNs298.det • fun u => G (ι u) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext u
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h3] at h1
    have h4 := congrFun h1 t
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h4
    rw [← h4]
    have := ideal_sum_mem_lem_6 (G' ∘ ι') (fun s => MatrixLinearNs298.adjugate t s * h)
    simpa only [Function.comp_apply, mul_assoc] using this
  refine ⟨ι', κ, MatrixLinearNs298.det * h, fun j => ?_, ?_⟩
  · rw [mul_assoc, hB j, Finset.mul_sum]
    exact Ideal.sum_mem _ fun t _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (key t)
  · have dA : eval₂ φ x MatrixLinearNs298.det = (Matrix.of fun s t => eval₂ φ x (B (ι' s) t)).det := (eval₂Hom φ x).map_det MatrixLinearNs298
    have q : eval₂ φ x h • (matrix_linear_ne_zero_lem_760 φ x G').submatrix ι' κ =
        Matrix.of (fun s t => eval₂ φ x (B (ι' s) t)) * (matrix_linear_ne_zero_lem_760 φ x G).submatrix ι κ := by
      ext s i
      have l := matrix_linear_prop_of_mvpoly_poly_lem_16 φ x (fun s => h * G' (ι' s)) (G ∘ ι) (fun s t => B (ι' s) t) (fun s => hB (ι' s))
        (fun t => h_step_hyp_33472 (ι t)) s (κ i)
      simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, h_step_hyp_35832, zero_mul,
        add_zero] at l
      simpa only [Matrix.smul_apply, Matrix.submatrix_apply, matrix_linear_ne_zero_lem_760, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
        using l
    have d := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at d
    rw [det_eq_lem_316] at hι'
    rw [eval₂_mul, eval₂_mul]
    refine mul_ne_zero (mul_ne_zero ?_ hh) ?_
    · intro z
      rw [dA] at z
      rw [z, zero_mul] at d
      exact mul_ne_zero (pow_ne_zero _ hh) hι' d
    · rwa [det_eq_lem_316]

end One

section CombinatoricsGraphNs704
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

theorem core_arithmetic_eq_lem_15990 {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R)
    (F : MvPolynomial (Fin n) R) : eval y (SmoothHypersurfaces.subst M F) = eval (M *ᵥ y) F := by
  apply MvPolynomial.induction_on F
  · intro a
    simp [SmoothHypersurfaces.subst]
  · intro p q hp hq
    simp only [SmoothHypersurfaces.subst, map_add] at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [SmoothHypersurfaces.subst, map_mul, aeval_X] at hp ⊢
    rw [hp]
    simp [Matrix.mulVec, dotProduct]

theorem matrix_linear_eq_lem_1316 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (h : CombinatoricsGraphNs8 N A) (g : GL (Fin N) A) :
    eval₂ φ x (SmoothHypersurfaces.subst g.val h) = eval₂ φ ((g.val.map φ) *ᵥ x) h := by
  rw [← eval_map, ((artin_galois_le_lem_2234 N A h).2.2.2.2.2.1 k φ).1 g.val, core_arithmetic_eq_lem_15990, eval_map]

theorem log_card_sum_le_lem (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (G : CombinatoricsGraphNs8 N A) (g : GL (Fin N) A) (i : Fin N) :
    eval₂ φ x (pderiv i (SmoothHypersurfaces.subst g.val G)) =
      ∑ l, (g.val.map φ) l i * eval₂ φ ((g.val.map φ) *ᵥ x) (pderiv l G) := by
  rw [← eval_map, ← pderiv_map, ((artin_galois_le_lem_2234 N A G).2.2.2.2.2.1 k φ).1 g.val,
    (artin_galois_le_lem_2234 N k (map φ G)).2.2.2.2.2.2.2.1 (g.val.map φ) x i]
  simp only [pderiv_map, eval_map]

theorem matrix_linear_eq_lem_6146 (mv : IsIdealMatrixIffPred) {J : Type} (G : J → CombinatoricsGraphNs8 N A) (g : GL (Fin N) A) :
    gen (fun j => SmoothHypersurfaces.subst g.val (G j)) = move g (gen G) := (mv N A (gen G) g).2.2.2.2.1 J G

theorem matrix_linear_iff_of_ideal_lem_2 (mv : IsIdealMatrixIffPred) {J : Type} (G : J → CombinatoricsGraphNs8 N A) (g : GL (Fin N) A) :
    ArtinGaloisNs2186 (gen fun j => SmoothHypersurfaces.subst g.val (G j)) φ x ↔ ArtinGaloisNs2186 (gen G) φ ((g.val.map φ) *ᵥ x) := by
  rw [matrix_linear_eq_lem_6146 mv]
  exact ((mv N A (gen G) g).2.2.2.2.2.2.1 k φ x).1

theorem matrix_linear_ne_zero_lem_388 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) {J : Type} {G : J → CombinatoricsGraphNs8 N A} (g : GL (Fin N) A) {c : ℕ} {ι : Fin c → J}
    {κ : Fin c → Fin N} (hx : eval₂ φ ((g.val.map φ) *ᵥ x) (mvpolyPolyMvpolyDef G ι κ) ≠ 0) :
    ∃ f : Fin c → Fin N, eval₂ φ x (mvpolyPolyMvpolyDef (fun j => SmoothHypersurfaces.subst g.val (G j)) ι f) ≠ 0 := by
  have hg : g.val.map φ * (g⁻¹).val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
  have q : (matrix_linear_ne_zero_lem_760 φ x fun j => SmoothHypersurfaces.subst g.val (G j)).submatrix ι id =
      (matrix_linear_ne_zero_lem_760 φ ((g.val.map φ) *ᵥ x) G).submatrix ι id * g.val.map φ := by
    ext t i
    simp only [Matrix.submatrix_apply, matrix_linear_ne_zero_lem_760, Matrix.of_apply, Matrix.mul_apply, id_eq, log_card_sum_le_lem φ x artin_galois_le_lem_2234]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have r : (matrix_linear_ne_zero_lem_760 φ x fun j => SmoothHypersurfaces.subst g.val (G j)).submatrix ι id * ((g⁻¹).val.map φ).submatrix id κ =
      (matrix_linear_ne_zero_lem_760 φ ((g.val.map φ) *ᵥ x) G).submatrix ι κ := by
    have s : ∀ X : Matrix (Fin c) (Fin N) k,
        X * ((g⁻¹).val.map φ).submatrix id κ = (X * (g⁻¹).val.map φ).submatrix id κ := fun X => by
      ext a b
      rfl
    rw [s, q, Matrix.mul_assoc, hg, Matrix.mul_one]
    rfl
  rw [det_eq_lem_316, ← r] at hx
  obtain ⟨f, hf⟩ := tendsto_exp_exists_lem _ _ hx
  exact ⟨f, by rwa [det_eq_lem_316]⟩

theorem matrix_linear_eq_lem_10286 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (mv : IsIdealMatrixIffPred) {J : Type} {G : J → CombinatoricsGraphNs8 N A} (g : GL (Fin N) A) {c : ℕ}
    (hr : ConvexMeasureNs60 c G) : ConvexMeasureNs60 c fun j => SmoothHypersurfaces.subst g.val (G j) := by
  intro k _ φ x o
  rw [matrix_linear_iff_of_ideal_lem_2 φ x mv] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ _ o
  obtain ⟨f, hf⟩ := matrix_linear_ne_zero_lem_388 φ x artin_galois_le_lem_2234 g hx
  exact ⟨ι, f, hf⟩

theorem matrix_linear_eq_lem_1234 (artin_galois_le_lem_2234 : SmoothHypersurfaces.IsMvpolyPolyEqPred100) (mv : IsIdealMatrixIffPred) {J : Type} {G : J → CombinatoricsGraphNs8 N A} (g : GL (Fin N) A) {c : ℕ}
    (hs : IdealStruct78 c G) : IdealStruct78 c fun j => SmoothHypersurfaces.subst g.val (G j) := by
  intro k _ φ x o
  rw [matrix_linear_iff_of_ideal_lem_2 φ x mv] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ _ o
  rw [eval₂_mul] at hx
  obtain ⟨f, hf⟩ := matrix_linear_ne_zero_lem_388 φ x artin_galois_le_lem_2234 g (right_ne_zero_of_mul hx)
  refine ⟨ι, f, SmoothHypersurfaces.subst g.val h, fun j => ?_, ?_⟩
  · have e : gen ((fun j => SmoothHypersurfaces.subst g.val (G j)) ∘ ι) =
        (gen (G ∘ ι)).map (aeval fun i => ∑ j, C (g.val i j) * X j : CombinatoricsGraphNs8 N A →ₐ[A] CombinatoricsGraphNs8 N A) := by
      unfold gen
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [e]
    have := Ideal.mem_map_of_mem (aeval fun i => ∑ j, C (g.val i j) * X j : CombinatoricsGraphNs8 N A →ₐ[A] CombinatoricsGraphNs8 N A) (hm j)
    rwa [map_mul] at this
  · rw [eval₂_mul, matrix_linear_eq_lem_1316 φ x artin_galois_le_lem_2234]
    exact mul_ne_zero (left_ne_zero_of_mul hx) hf

end CombinatoricsGraphNs704

end ArtinGaloisNs1548

open ArtinGaloisNs1548 in
theorem matrix_linear_eq_lem_7324 : SmoothHypersurfaces.IsMvpolyPolyEqPred100 → IsDerivSumIffPred → IsIdealMatrixIffPred → IsMatrixLinearEqPred2030 := by
  intro artin_galois_le_lem_2234 _ mv N c A J J' _ _ _ G G' g e
  have e' : gen (fun j => SmoothHypersurfaces.subst g.val (G j)) = gen G' := (matrix_linear_eq_lem_6146 mv G g).trans e.symm
  exact ⟨fun hr => core_arithmetic_eq_lem_94 e' (matrix_linear_eq_lem_10286 artin_galois_le_lem_2234 mv g hr), fun hs => matrix_linear_prop_lem_2310 e' (matrix_linear_eq_lem_1234 artin_galois_le_lem_2234 mv g hs)⟩

end ProjectiveVarieties
