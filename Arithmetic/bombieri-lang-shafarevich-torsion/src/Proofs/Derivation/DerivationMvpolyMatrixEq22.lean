import Proofs.MvPolynomial.MvpolyMatrixDet128

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped Matrix

namespace aux_sym_7646
namespace aux_sym_5345

section aux_sym_9993
variable {R : Type} [CommRing R] {c : ℕ} {m : Type} [Fintype m]

theorem det_sum_eq_of_matrix_lem_2 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) :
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

theorem aux_lem_3207 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (Q.submatrix f id).det ≠ 0 := by
  rw [det_sum_eq_of_matrix_lem_2] at h
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (Finset.sum_eq_zero fun f _ => by rw [hc f, mul_zero])

theorem aux_lem_4453 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (P.submatrix id f).det ≠ 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul] at h
  obtain ⟨f, hf⟩ := aux_lem_3207 _ _ h
  exact ⟨f, by rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]⟩

end aux_sym_9993

section aux_sym_1891
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

def aux_sym_9735 {J : Type} (G : J → aux_sym_123 N A) : Matrix J (Fin N) k := Matrix.of fun j i => eval₂ φ x (pderiv i (G j))

theorem det_eval_eq_lem {J : Type} (G : J → aux_sym_123 N A) {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (aux_sym_14 G ι κ) = ((aux_sym_9735 φ x G).submatrix ι κ).det := (eval₂Hom φ x).map_det _

theorem aux_sym_378 {J T : Type} [Fintype T] (F : J → aux_sym_123 N A) (H : T → aux_sym_123 N A) (M : J → T → aux_sym_123 N A)
    (hF : ∀ j, F j = ∑ t, M j t * H t) (hH : ∀ t, eval₂ φ x (H t) = 0) (j : J) (i : Fin N) :
    eval₂ φ x (pderiv i (F j)) = ∑ t, eval₂ φ x (M j t) * eval₂ φ x (pderiv i (H t)) := by
  rw [hF j]
  simp only [map_sum, eval₂_sum, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hH, zero_mul, add_zero]

theorem aux_decl_325 {J : Type} [Fintype J] {G : J → aux_sym_123 N A} {f : aux_sym_123 N A} (hf : f ∈ gen G) :
    ∃ M : J → aux_sym_123 N A, f = ∑ j, M j * G j := by
  obtain ⟨M, e⟩ := (Submodule.mem_span_range_iff_exists_fun (aux_sym_123 N A)).1 hf
  exact ⟨M, by rw [← e]; simp only [smul_eq_mul]⟩

theorem sum_mem_lem_36 {T : Type} [Fintype T] (G : T → aux_sym_123 N A) (M : T → aux_sym_123 N A) : ∑ t, M t * G t ∈ gen G :=
  Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem mem_of_ideal_lem_10 {J : Type} [Fintype J] {G : J → aux_sym_123 N A} {I : Ideal (aux_sym_123 N A)} {h : aux_sym_123 N A} (hh : ∀ j, h * G j ∈ I)
    {f : aux_sym_123 N A} (hf : f ∈ gen G) : h * f ∈ I := by
  obtain ⟨M, rfl⟩ := aux_decl_325 hf
  rw [Finset.mul_sum]
  exact I.sum_mem fun j _ => by rw [mul_left_comm]; exact I.mul_mem_left _ (hh j)

theorem transfer {J J' : Type} [Fintype J'] {G : J → aux_sym_123 N A} {G' : J' → aux_sym_123 N A} (e : gen G = gen G')
    (o : aux_sym_7508 (gen G) φ x) {c : ℕ} {ι : Fin c → J} {κ : Fin c → Fin N} (h : eval₂ φ x (aux_sym_14 G ι κ) ≠ 0) :
    ∃ ι' : Fin c → J', eval₂ φ x (aux_sym_14 G' ι' κ) ≠ 0 := by
  have m : ∀ t, G (ι t) ∈ gen G' := fun t => by rw [← e]; exact Ideal.subset_span ⟨ι t, rfl⟩
  choose M hM using fun t => aux_decl_325 (m t)
  have v : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have q : (aux_sym_9735 φ x G).submatrix ι κ = Matrix.of (fun t j => eval₂ φ x (M t j)) * (aux_sym_9735 φ x G').submatrix id κ := by
    ext t i
    simp only [Matrix.submatrix_apply, aux_sym_9735, Matrix.of_apply, Matrix.mul_apply, id_eq]
    exact aux_sym_378 φ x (G ∘ ι) G' M hM v t (κ i)
  rw [det_eval_eq_lem, q] at h
  obtain ⟨f, hf⟩ := aux_lem_3207 _ _ h
  exact ⟨f, by rwa [det_eval_eq_lem]⟩

end aux_sym_1891

section One
variable {N : ℕ} {A : Type} [CommRing A]

theorem aux_lem_197 {J J' : Type} [Fintype J'] {G : J → aux_sym_123 N A} {G' : J' → aux_sym_123 N A} (e : gen G = gen G') {c : ℕ}
    (hr : AuxNs257 c G) : AuxNs257 c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ x o
  obtain ⟨ι', h'⟩ := transfer φ x e o hx
  exact ⟨ι', κ, h'⟩

theorem aux_lem_30085 {J J' : Type} [Fintype J] [Fintype J'] {G : J → aux_sym_123 N A} {G' : J' → aux_sym_123 N A} (e : gen G = gen G')
    {c : ℕ} (hs : ringHomEvalDef_3 c G) : ringHomEvalDef_3 c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ x o
  rw [eval₂_mul] at hx
  have hh : eval₂ φ x h ≠ 0 := left_ne_zero_of_mul hx
  obtain ⟨ι', hι'⟩ := transfer φ x e o (right_ne_zero_of_mul hx)
  have h_step_29469 : ∀ j, eval₂ φ x (G j) = 0 := fun j => o.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  have h_step_31598 : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have hG' : ∀ j, h * G' j ∈ gen (G ∘ ι) := fun j => mem_of_ideal_lem_10 hm (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  choose B hB using fun j => aux_decl_325 (hG' j)
  let aux_sym_998 : Matrix (Fin c) (Fin c) (aux_sym_123 N A) := Matrix.of fun s t => B (ι' s) t
  have key : ∀ t, aux_sym_998.det * G (ι t) ∈ gen (G' ∘ ι') := by
    intro t
    have h3 : aux_sym_998 *ᵥ (fun u => G (ι u)) = fun s => h * G' (ι' s) := by
      funext s
      simp only [Matrix.mulVec, dotProduct, aux_sym_998, Matrix.of_apply]
      exact (hB (ι' s)).symm
    have h1 : aux_sym_998.adjugate *ᵥ (aux_sym_998 *ᵥ fun u => G (ι u)) = aux_sym_998.det • fun u => G (ι u) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext u
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h3] at h1
    have h4 := congrFun h1 t
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h4
    rw [← h4]
    have := sum_mem_lem_36 (G' ∘ ι') (fun s => aux_sym_998.adjugate t s * h)
    simpa only [Function.comp_apply, mul_assoc] using this
  refine ⟨ι', κ, aux_sym_998.det * h, fun j => ?_, ?_⟩
  · rw [mul_assoc, hB j, Finset.mul_sum]
    exact Ideal.sum_mem _ fun t _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (key t)
  · have dA : eval₂ φ x aux_sym_998.det = (Matrix.of fun s t => eval₂ φ x (B (ι' s) t)).det := (eval₂Hom φ x).map_det aux_sym_998
    have q : eval₂ φ x h • (aux_sym_9735 φ x G').submatrix ι' κ =
        Matrix.of (fun s t => eval₂ φ x (B (ι' s) t)) * (aux_sym_9735 φ x G).submatrix ι κ := by
      ext s i
      have l := aux_sym_378 φ x (fun s => h * G' (ι' s)) (G ∘ ι) (fun s t => B (ι' s) t) (fun s => hB (ι' s))
        (fun t => h_step_29469 (ι t)) s (κ i)
      simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, h_step_31598, zero_mul,
        add_zero] at l
      simpa only [Matrix.smul_apply, Matrix.submatrix_apply, aux_sym_9735, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
        using l
    have d := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at d
    rw [det_eval_eq_lem] at hι'
    rw [eval₂_mul, eval₂_mul]
    refine mul_ne_zero (mul_ne_zero ?_ hh) ?_
    · intro z
      rw [dA] at z
      rw [z, zero_mul] at d
      exact mul_ne_zero (pow_ne_zero _ hh) hι' d
    · rwa [det_eval_eq_lem]

end One

section AuxNs4456
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

theorem aux_lem_20678 {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R)
    (F : MvPolynomial (Fin n) R) : eval y (aux_sym_4033.subst M F) = eval (M *ᵥ y) F := by
  apply MvPolynomial.induction_on F
  · intro a
    simp [aux_sym_4033.subst]
  · intro p q hp hq
    simp only [aux_sym_4033.subst, map_add] at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [aux_sym_4033.subst, map_mul, aeval_X] at hp ⊢
    rw [hp]
    simp [Matrix.mulVec, dotProduct]

theorem eval_eq_lem_14 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (h : aux_sym_123 N A) (g : GL (Fin N) A) :
    eval₂ φ x (aux_sym_4033.subst g.val h) = eval₂ φ ((g.val.map φ) *ᵥ x) h := by
  rw [← eval_map, ((aux_sym_6682 N A h).2.2.2.2.2.1 k φ).1 g.val, aux_lem_20678, eval_map]

theorem aux_decl_49 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (G : aux_sym_123 N A) (g : GL (Fin N) A) (i : Fin N) :
    eval₂ φ x (pderiv i (aux_sym_4033.subst g.val G)) =
      ∑ l, (g.val.map φ) l i * eval₂ φ ((g.val.map φ) *ᵥ x) (pderiv l G) := by
  rw [← eval_map, ← pderiv_map, ((aux_sym_6682 N A G).2.2.2.2.2.1 k φ).1 g.val,
    (aux_sym_6682 N k (map φ G)).2.2.2.2.2.2.2.1 (g.val.map φ) x i]
  simp only [pderiv_map, eval_map]

theorem aux_eq_lem_7199 (mv : matrixIdealRingHomDef_3) {J : Type} (G : J → aux_sym_123 N A) (g : GL (Fin N) A) :
    gen (fun j => aux_sym_4033.subst g.val (G j)) = move g (gen G) := (mv N A (gen G) g).2.2.2.2.1 J G

theorem aux_iff_lem_163 (mv : matrixIdealRingHomDef_3) {J : Type} (G : J → aux_sym_123 N A) (g : GL (Fin N) A) :
    aux_sym_7508 (gen fun j => aux_sym_4033.subst g.val (G j)) φ x ↔ aux_sym_7508 (gen G) φ ((g.val.map φ) *ᵥ x) := by
  rw [aux_eq_lem_7199 mv]
  exact ((mv N A (gen G) g).2.2.2.2.2.2.1 k φ x).1

theorem eval_ne_zero_lem_13 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) {J : Type} {G : J → aux_sym_123 N A} (g : GL (Fin N) A) {c : ℕ} {ι : Fin c → J}
    {κ : Fin c → Fin N} (hx : eval₂ φ ((g.val.map φ) *ᵥ x) (aux_sym_14 G ι κ) ≠ 0) :
    ∃ f : Fin c → Fin N, eval₂ φ x (aux_sym_14 (fun j => aux_sym_4033.subst g.val (G j)) ι f) ≠ 0 := by
  have hg : g.val.map φ * (g⁻¹).val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
  have q : (aux_sym_9735 φ x fun j => aux_sym_4033.subst g.val (G j)).submatrix ι id =
      (aux_sym_9735 φ ((g.val.map φ) *ᵥ x) G).submatrix ι id * g.val.map φ := by
    ext t i
    simp only [Matrix.submatrix_apply, aux_sym_9735, Matrix.of_apply, Matrix.mul_apply, id_eq, aux_decl_49 φ x aux_sym_6682]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have r : (aux_sym_9735 φ x fun j => aux_sym_4033.subst g.val (G j)).submatrix ι id * ((g⁻¹).val.map φ).submatrix id κ =
      (aux_sym_9735 φ ((g.val.map φ) *ᵥ x) G).submatrix ι κ := by
    have s : ∀ X : Matrix (Fin c) (Fin N) k,
        X * ((g⁻¹).val.map φ).submatrix id κ = (X * (g⁻¹).val.map φ).submatrix id κ := fun X => by
      ext a b
      rfl
    rw [s, q, Matrix.mul_assoc, hg, Matrix.mul_one]
    rfl
  rw [det_eval_eq_lem, ← r] at hx
  obtain ⟨f, hf⟩ := aux_lem_4453 _ _ hx
  exact ⟨f, by rwa [det_eval_eq_lem]⟩

theorem aux_lem_24294 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (mv : matrixIdealRingHomDef_3) {J : Type} {G : J → aux_sym_123 N A} (g : GL (Fin N) A) {c : ℕ}
    (hr : AuxNs257 c G) : AuxNs257 c fun j => aux_sym_4033.subst g.val (G j) := by
  intro k _ φ x o
  rw [aux_iff_lem_163 φ x mv] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ _ o
  obtain ⟨f, hf⟩ := eval_ne_zero_lem_13 φ x aux_sym_6682 g hx
  exact ⟨ι, f, hf⟩

theorem aux_lem_2974 (aux_sym_6682 : aux_sym_4033.derivationMvpolyMatrixDef_4) (mv : matrixIdealRingHomDef_3) {J : Type} {G : J → aux_sym_123 N A} (g : GL (Fin N) A) {c : ℕ}
    (hs : ringHomEvalDef_3 c G) : ringHomEvalDef_3 c fun j => aux_sym_4033.subst g.val (G j) := by
  intro k _ φ x o
  rw [aux_iff_lem_163 φ x mv] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ _ o
  rw [eval₂_mul] at hx
  obtain ⟨f, hf⟩ := eval_ne_zero_lem_13 φ x aux_sym_6682 g (right_ne_zero_of_mul hx)
  refine ⟨ι, f, aux_sym_4033.subst g.val h, fun j => ?_, ?_⟩
  · have e : gen ((fun j => aux_sym_4033.subst g.val (G j)) ∘ ι) =
        (gen (G ∘ ι)).map (aeval fun i => ∑ j, C (g.val i j) * X j : aux_sym_123 N A →ₐ[A] aux_sym_123 N A) := by
      unfold gen
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [e]
    have := Ideal.mem_map_of_mem (aeval fun i => ∑ j, C (g.val i j) * X j : aux_sym_123 N A →ₐ[A] aux_sym_123 N A) (hm j)
    rwa [map_mul] at this
  · rw [eval₂_mul, eval_eq_lem_14 φ x aux_sym_6682]
    exact mul_ne_zero (left_ne_zero_of_mul hx) hf

end AuxNs4456

end aux_sym_5345

open aux_sym_5345 in
theorem aux_lem_17184 : aux_sym_4033.derivationMvpolyMatrixDef_4 → mvpolyRingHomEvalDef_6 → matrixIdealRingHomDef_3 → auxDef_14201 := by
  intro aux_sym_6682 _ mv N c A J J' _ _ _ G G' g e
  have e' : gen (fun j => aux_sym_4033.subst g.val (G j)) = gen G' := (aux_eq_lem_7199 mv G g).trans e.symm
  exact ⟨fun hr => aux_lem_197 e' (aux_lem_24294 aux_sym_6682 mv g hr), fun hs => aux_lem_30085 e' (aux_lem_2974 aux_sym_6682 mv g hs)⟩

end aux_sym_7646
