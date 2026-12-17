import Mathlib
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230.AuxNs1170
open Matrix
open scoped Kronecker
section
variable {n d : ℕ} {R : Type} [CommRing R] (A A' : Matrix (Fin n) (Fin n) R) (B B' : Matrix (Fin d) (Fin d) R) (v : (Fin d → R))
abbrev eq (n d : ℕ) : Fin (n * d) ≃ Fin n × Fin d := finProdFinEquiv.symm
def aux_sym_6806 : Matrix (Fin (n * d)) (Fin (n * d)) R := (A ⊗ₖ B).submatrix (eq n d) (eq n d)
def aux_decl_224 : Matrix (Fin (n * d)) (Fin n) R := of fun p j => A (eq n d p).1 j * v (eq n d p).2
def aux_sym_130 : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin (n * d)) (Fin (n * d)) R :=
  ⟨⟨(aux_sym_6806 · B), fun _ _ => Matrix.ext fun _ _ => add_mul _ _ _⟩, fun _ _ => Matrix.ext fun _ _ => mul_assoc _ _ _⟩
theorem aux_sym_10448 {M : Type} [AddCommMonoid M] (F : Fin n → Fin d → M) : ∑ p, F (eq n d p).1 (eq n d p).2 = ∑ i, ∑ k, F i k :=
  ((eq n d).sum_comp fun q => F q.1 q.2).trans (Fintype.sum_prod_type _)
theorem aux_eq_lem_16406 : aux_sym_6806 A B * aux_sym_6806 A' B' = aux_sym_6806 (A * A') (B * B') := by rw [aux_sym_6806, aux_sym_6806, aux_sym_6806, submatrix_mul_equiv, mul_kronecker_mul]
theorem matrix_eq_lem_112 : aux_sym_6806 (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin d) (Fin d) R) = 1 := by rw [aux_sym_6806, one_kronecker_one, submatrix_one_equiv]
variable (n d) in
def aux_sym_5119 : Matrix (Fin d) (Fin d) R →ₐ[R] Matrix (Fin (n * d)) (Fin (n * d)) R := .ofLinearMap ⟨⟨aux_sym_6806 1, fun _ _ => Matrix.ext fun _ _ => mul_add _ _ _⟩,
  fun _ _ => Matrix.ext fun _ _ => mul_left_comm _ _ _⟩ matrix_eq_lem_112 fun a b => ((aux_eq_lem_16406 1 1 a b).trans (congrArg (aux_sym_6806 · _) (mul_one 1))).symm
theorem sum_eq_of_matrix_lem_24 (a : (Fin n → R)) (b : (Fin d → R)) (A : Fin n → Matrix (Fin n) (Fin n) R) (B : Fin d → Matrix (Fin d) (Fin d) R) :
    ∑ i, ∑ k, (a i * b k) • aux_sym_6806 (A i) (B k) = aux_sym_6806 (∑ i, a i • A i) (∑ k, b k • B k) := Matrix.ext fun p q => by
  simp only [aux_sym_6806, Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, kroneckerMap_apply, smul_eq_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem aux_eq_lem_4392 : aux_sym_6806 A B * aux_decl_224 A' v = aux_decl_224 (A * A') (B *ᵥ v) := Matrix.ext fun p j =>
  (aux_sym_10448 fun i k => A (eq n d p).1 i * B (eq n d p).2 k * (A' i j * v k)).trans
    ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _).trans (Finset.sum_mul_sum _ _ _ _).symm)
theorem aux_lem_9173 : aux_decl_224 A v * A' = aux_decl_224 (A * A') v := Matrix.ext fun _ _ => by
  simp only [aux_decl_224, mul_apply, of_apply, Finset.sum_mul, mul_right_comm]
theorem aux_lem_8259 (x : (Fin n → R)) : aux_decl_224 1 v *ᵥ x = fun p => x (eq n d p).1 * v (eq n d p).2 := funext fun p => by
  simp [aux_decl_224, mulVec, dotProduct, one_apply, mul_comm]
theorem trace_eq_lem_55 : (aux_sym_6806 A B).trace = A.trace * B.trace := (aux_sym_10448 fun i k => A i i * B k k).trans (Finset.sum_mul_sum _ _ _ _).symm
theorem aux_lem_14677 (u : (Fin d → ℤ)) : (aux_decl_224 (1 : Matrix (Fin n) (Fin n) ℤ) u).map (Int.cast : ℤ → R) = aux_decl_224 1 fun k => (u k : R) := Matrix.ext fun p j =>
  (Int.cast_mul _ _).trans (congrArg (· * _) (congrFun₂ (Matrix.map_one (Int.cast : ℤ → R) Int.cast_zero Int.cast_one) (eq n d p).1 j))
theorem aux_eq_lem_14174 (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin d) (Fin d) ℤ) : (aux_sym_6806 A B).map (Int.cast : ℤ → R) = aux_sym_6806 (A.map Int.cast) (B.map Int.cast) :=
  Matrix.ext fun _ _ => Int.cast_mul _ _
theorem of_matrix_lem_185 {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin d) (Fin d) ℝ} (a : (-A).PosDef) (b : B.PosDef) : (-aux_sym_6806 A B).PosDef :=
  (congrArg PosDef (map_neg (aux_sym_130 B) A)).mp ((a.kronecker b).submatrix (eq n d).injective)
theorem matrix_eq_lem_116 (A : Matrix (Fin n) (Fin n) ℝ) : 1 + (2 : ℝ) • aux_sym_6806 A (1 : Matrix (Fin d) (Fin d) ℝ) ^ 2 = aux_sym_6806 (1 + (2 : ℝ) • A ^ 2) 1 := by
  rw [sq, sq, aux_eq_lem_16406, mul_one]
  exact ((map_add (aux_sym_130 1) _ _).trans (congrArg₂ (· + ·) matrix_eq_lem_112 (map_smul (aux_sym_130 1) _ _))).symm
theorem sum_of_matrix_lem_6 {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} {u : (Fin d → ℤ)} (aux_sym_7098 : ∑ k, u k • μ k = 1) (x : (Fin n → R)) :
    ∑ p, (aux_decl_224 1 (fun k => (u k : R)) *ᵥ x) p • (aux_sym_6806 (c (eq n d p).1) (μ (eq n d p).2)).map (Int.cast : ℤ → R) =
      aux_sym_6806 (∑ i, x i • (c i).map (Int.cast : ℤ → R)) 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix aux_sym_7098
  simp only [map_sum, map_zsmul, map_one] at this
  simp only [← Int.cast_smul_eq_zsmul R] at this
  rw [aux_lem_8259, ← this]
  simp only [aux_eq_lem_14174]
  exact (aux_sym_10448 fun i k => (x i * u k) • aux_sym_6806 ((c i).map (Int.cast : ℤ → R)) ((μ k).map (Int.cast : ℤ → R))).trans (sum_eq_of_matrix_lem_24 _ _ _ _)
theorem sum_of_matrix_lem_9 {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} (jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k)
    (s1 : ∀ k l s, μ k s l = μ l s k) (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s) (i j k l) :
    aux_sym_6806 (c i) (μ k) * aux_sym_6806 (c j) (μ l) - aux_sym_6806 (c j) (μ l) * aux_sym_6806 (c i) (μ k) =
      ∑ r, (c i (eq n d r).1 j * μ k (eq n d r).2 l) • aux_sym_6806 (c (eq n d r).1) (μ (eq n d r).2) := by
  rw [aux_sym_10448 fun a b => (c i a j * μ k b l) • aux_sym_6806 (c a) (μ b), sum_eq_of_matrix_lem_24, ← jac, aux_eq_lem_16406, aux_eq_lem_16406, s2 l, s2 k]
  simp only [s1 l k]
  exact (map_sub (aux_sym_130 _) _ _).symm
theorem sum_eq_of_matrix_lem_66 {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} {w : Matrix (Fin d) (Fin d) ℤ} (aux_sym_9858 : ∀ k, w * μ k = μ k * w) (x : (Fin (n * d) → ℤ)) :
    aux_sym_6806 1 w * ∑ p, x p • aux_sym_6806 (c (eq n d p).1) (μ (eq n d p).2) = (∑ p, x p • aux_sym_6806 (c (eq n d p).1) (μ (eq n d p).2)) * aux_sym_6806 1 w := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, aux_eq_lem_16406, aux_sym_9858, one_mul, mul_one]
theorem sum_bijective_of_matrix_lem {w : Matrix (Fin d) (Fin d) ℤ} {u : (Fin d → ℤ)} (aux_sym_2697 : ∀ k : Fin d, w ^ (k : ℕ) *ᵥ u = Pi.single k 1) :
    Function.Bijective fun a : Fin d → (Fin n → ℤ) => ∑ k : Fin d, aux_sym_6806 1 w ^ (k : ℕ) *ᵥ aux_decl_224 1 u *ᵥ a k := by
  have e : ∀ a : Fin d → (Fin n → ℤ), ∑ k : Fin d, aux_sym_6806 1 w ^ (k : ℕ) *ᵥ aux_decl_224 1 u *ᵥ a k = fun p => a (eq n d p).2 (eq n d p).1 :=
    fun a => funext fun p => by
      have k : ∀ k : ℕ, aux_sym_6806 (1 : Matrix (Fin n) (Fin n) ℤ) w ^ k = aux_sym_6806 1 (w ^ k) := fun k => (map_pow (aux_sym_5119 n d) w k).symm
      simp only [Finset.sum_apply, mulVec_mulVec, k, aux_eq_lem_4392, aux_sym_2697, one_mul]
      simp [aux_lem_8259, Pi.single_apply]
  rw [funext e]
  exact Function.bijective_iff_has_inverse.2 ⟨fun x k i => x ((eq n d).symm (i, k)), fun a => by
    simp only [Equiv.apply_symm_apply], fun x => by simp only [Prod.mk.eta, Equiv.symm_apply_apply]⟩
theorem matrix_sum_eq_of_ring_hom_lem {m : ℕ} {Ω : Matrix (Fin m) (Fin m) ℤ} {ι : Matrix (Fin m) (Fin n) ℤ}
    (h : Function.Bijective fun a : Fin d → (Fin n → ℤ) => ∑ k : Fin d, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k) (f : ℤ →+* R) :
    ∃ S : Fin d → Matrix (Fin n) (Fin m) R, ∑ k : Fin d, Ω.map f ^ (k : ℕ) * ι.map f * S k = 1 ∧
      ∀ l k : Fin d, S l * (Ω.map f ^ (k : ℕ) * ι.map f) = if l = k then 1 else 0 := by
  choose a ha using fun p => h.2 (Pi.single p 1)
  obtain ⟨S, t1⟩ : ∃ S : Fin d → Matrix (Fin n) (Fin m) ℤ, ∑ k : Fin d, Ω ^ (k : ℕ) * ι * S k = 1 :=
    ⟨fun k => of fun i p => a p k i, Matrix.ext fun q p => by
      have := congrFun (ha p) q
      simp only [Finset.sum_apply, mulVec_mulVec, Pi.single_apply] at this
      rw [Matrix.sum_apply, one_apply]
      exact this⟩
  have t2 : ∀ l k : Fin d, S l * (Ω ^ (k : ℕ) * ι) = if l = k then 1 else 0 := fun l k => mulVec_injective (funext fun x => by
    have := congrFun (h.1 (a₁ := fun l => (S l * (Ω ^ (k : ℕ) * ι)) *ᵥ x) (a₂ := Pi.single k x) (by
      refine Eq.trans ?_ (Finset.sum_eq_single k (fun l _ n => by simp [n]) (by simp)).symm
      rw [Pi.single_eq_same, ← one_mulVec (Ω ^ (k : ℕ) *ᵥ ι *ᵥ x), ← t1, Matrix.sum_mulVec]
      simp only [← mulVec_mulVec])) l
    rw [Pi.single_apply] at this
    split_ifs at this ⊢
    · rwa [one_mulVec]
    · rwa [zero_mulVec])
  have zp : ∀ k : ℕ, (Ω ^ k).map f = Ω.map f ^ k := map_pow f.mapMatrix Ω
  refine ⟨fun k => (S k).map f, ?_, fun l k => ?_⟩
  · have := congrArg f.mapMatrix t1
    rw [map_sum, map_one] at this
    simpa only [RingHom.mapMatrix_apply, Matrix.map_mul, zp] using this
  · rw [← zp, ← Matrix.map_mul, ← Matrix.map_mul, t2]
    split_ifs
    exacts [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
theorem eq_of_ring_hom_lem_303 {S : Type} [CommRing S] (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : (Fin n → R)) = Pi.single i 1 := funext fun k => by
  simp [Pi.single_apply, apply_ite f]
theorem aux_sym_378 {M : Type} [AddCommGroup M] [Module R M] (a b : (Fin n → R) →ₗ[R] M) (h : ∀ i, a (Pi.single i 1) = b (Pi.single i 1)) (x) : a x = b x :=
  LinearMap.congr_fun ((Pi.basisFun R (Fin n)).ext fun i => by rw [Pi.basisFun_apply]; exact h i) x
theorem aux_lem_6541 {F E : Type} [CommRing F] [Ring E] [Algebra F E] (f : Polynomial ℤ) (x : E) :
    Polynomial.aeval x (f.map (Int.castRingHom F)) = f.eval₂ (Int.castRingHom E) x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom E)]
theorem poly_aeval_eq_zero_of_matrix_lem {m : ℕ} {Ω : Matrix (Fin m) (Fin m) ℤ} {f : Polynomial ℤ} (h : Polynomial.aeval Ω f = 0) :
    Polynomial.aeval (Ω.map (Int.castRingHom R)) (f.map (Int.castRingHom R)) = 0 := by
  rw [aux_lem_6541, Subsingleton.elim (Int.castRingHom _) ((Int.castRingHom R).mapMatrix.comp (algebraMap ℤ (Matrix (Fin m) (Fin m) ℤ)))]
  exact (Polynomial.hom_eval₂ f _ _ Ω).symm.trans ((congrArg _ h).trans (map_zero _))
end
end aux_sym_6671.aux_sym_4230.AuxNs1170
