module

public import Proofs.Measure.MeasureMvpolyPoly20

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs2070
open aux_sym_10033 MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem aux_eq_lem_2432 (m : aux_sym_87 n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : aux_sym_87 n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def aux_sym_10904 (m : aux_sym_87 n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem aux_lem_15850 (m : aux_sym_87 n) (i : Fin 3) : aux_sym_10904 m i = m.1 i := rfl

theorem aux_injective_lem_124 : Function.Injective (aux_sym_10904 : aux_sym_87 n → _) := fun m m' h =>
  Subtype.ext <| funext fun i => by simpa using DFunLike.congr_fun h i

theorem aux_eq_lem_4592 (m : aux_sym_87 n) : (aux_sym_10904 m).degree = n := by
  simp [Finsupp.degree_eq_sum, aux_eq_lem_2432]

theorem aux_eq_lem_12824 (σ : Equiv.Perm (Fin 3)) (m : aux_sym_87 n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (aux_eq_lem_2432 m)

theorem coeff_sum_eq_lem_26 {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : aux_sym_87 n, monomial (aux_sym_10904 m) (f.coeff (aux_sym_10904 m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : aux_sym_10904 (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [aux_injective_lem_124.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ =>
      ite_eq_right_iff.2 fun hm => absurd (hm ▸ aux_eq_lem_4592 m) hd).symm

def aux_sym_378 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def aux_sym_139 (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K :=
  ∏ r, aux_sym_378 g r ^ a r

theorem coeff_eq_of_matrix_lem (g : Matrix (Fin 3) (Fin 3) K) (m m' : aux_sym_87 n) :
    mvpolyMatrixCoeffDef_2 g n m m' = (aux_sym_139 g m'.1).coeff (aux_sym_10904 m) := rfl

theorem aux_lem_8277 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    (aux_sym_378 g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem of_matrix_lem_297 (g : Matrix (Fin 3) (Fin 3) K) (m : aux_sym_87 n) :
    (aux_sym_139 g m.1).IsHomogeneous n := by
  simpa [aux_eq_lem_2432, aux_sym_139] using IsHomogeneous.prod Finset.univ (fun r => aux_sym_378 g r ^ m.1 r) _
    fun r _ => (aux_lem_8277 g r).pow (m.1 r)

theorem eq_of_matrix_lem_622 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    aux_sym_378 g r = X i := by
  simp [aux_sym_378, h, Pi.single_apply]

theorem mvpoly_prod_eq_lem (m : aux_sym_87 n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (aux_sym_10904 m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

private theorem mvpoly_prod_eq_lem_2 (k : aux_sym_87 n) (c : K) :
    monomial (aux_sym_10904 k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [mvpoly_prod_eq_lem, C_mul_monomial, mul_one]

theorem matrix_eq_lem_334 : mvpolyMatrixCoeffDef_2 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [coeff_eq_of_matrix_lem, aux_sym_139, aux_sym_378, Matrix.one_apply, mvpoly_prod_eq_lem, coeff_monomial,
    aux_injective_lem_124.eq_iff, eq_comm]

theorem aeval_eq_lem_11 (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    aeval (aux_sym_378 γ) (aux_sym_378 g r) = aux_sym_378 (g * γ) r := by
  simp only [aux_sym_378, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem eq_of_matrix_lem_70 (g γ : Matrix (Fin 3) (Fin 3) K) :
    mvpolyMatrixCoeffDef_2 (g * γ) n = mvpolyMatrixCoeffDef_2 γ n * mvpolyMatrixCoeffDef_2 g n := by
  ext m m'
  have hc : aux_sym_139 (g * γ) m'.1 = ∑ k : aux_sym_87 n, C ((aux_sym_139 g m'.1).coeff (aux_sym_10904 k)) * aux_sym_139 γ k.1 := by
    simpa only [map_sum, mvpoly_prod_eq_lem_2, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, aeval_eq_lem_11, aux_sym_139] using congrArg (aeval (aux_sym_378 γ)) (coeff_sum_eq_lem_26 (of_matrix_lem_297 g m'))
  simp only [coeff_eq_of_matrix_lem, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : aux_sym_87 n) : aux_sym_87 (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, aux_eq_lem_2432])

theorem aux_eq_lem_6792 (i : Fin 3) (m : aux_sym_87 n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem aux_injective_lem_230 (i : Fin 3) : Function.Injective (up i : aux_sym_87 n → _) := fun m m' h =>
  Subtype.ext <| funext fun k => by simpa [aux_eq_lem_6792] using congrFun (congrArg Subtype.val h) k

theorem aux_lem_18408 {i : Fin 3} {m : aux_sym_87 (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k => by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ => hle k, aux_eq_lem_2432]
  exact ⟨mk _ hs, Subtype.ext (funext fun k => Nat.sub_add_cancel (hle k))⟩

theorem eq_of_matrix_lem_937 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : aux_sym_87 n) : mvpolyMatrixCoeffDef_2 g (n + 1) (up i m) (up r m') = mvpolyMatrixCoeffDef_2 g n m m' := by
  have hcol : aux_sym_139 g (up r m').1 = aux_sym_139 g m'.1 * X i := by
    simp only [aux_sym_139, aux_eq_lem_6792, pow_add, Finset.prod_mul_distrib]
    simp [← eq_of_matrix_lem_622 h, pow_ite]
  have he : aux_sym_10904 (up i m) = aux_sym_10904 m + Finsupp.single i 1 := by
    ext k
    simp [aux_eq_lem_6792, Finsupp.single_apply, eq_comm]
  rw [coeff_eq_of_matrix_lem, coeff_eq_of_matrix_lem, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem eq_of_matrix_lem_342 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : aux_sym_87 (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    aux_sym_47 W (mvpolyMatrixCoeffDef_2 g (n + 1)) y ∘ up i = aux_sym_47 W (mvpolyMatrixCoeffDef_2 g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, aux_sym_9294]
  refine (Fintype.sum_of_injective (up r) (aux_injective_lem_230 r) _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 => hx (aux_lem_18408 h0)), smul_zero]
  · rw [eq_of_matrix_lem_937 h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : aux_sym_87 n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem aux_eq_lem_8818 : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem aux_eq_lem_6812 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem aux_eq_lem_1744 : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem aux_eq_lem_5976 (σ : Equiv.Perm (Fin 3)) {m m' : aux_sym_87 n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := aux_eq_lem_12824 σ m
    have := aux_eq_lem_12824 σ m'
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem aux_injective_lem_276 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h =>
  Fin.ext (by rw [← aux_eq_lem_8818 σ hd r, ← aux_eq_lem_8818 σ hd r', h])

theorem aux_lem_31119 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : aux_sym_87 n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := aux_eq_lem_12824 σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, aux_eq_lem_5976 σ ?_ ?_⟩
  · rw [aux_eq_lem_8818]
  · rw [aux_eq_lem_1744, h]

open Polynomial in
def aux_sym_3706 (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem poly_lem_32 (τ : Equiv.Perm (Fin 3)) (k : aux_sym_87 n) (c : K) :
    aux_sym_3706 K τ (monomial (aux_sym_10904 k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [mvpoly_prod_eq_lem_2, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [aux_sym_3706, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

theorem coeff_eq_lem_86 (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : aux_sym_87 n) : ((aux_sym_3706 K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (aux_sym_10904 m) := by
  conv_lhs => rw [coeff_sum_eq_lem_26 hf]
  simp only [map_sum, poly_lem_32, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 => absurd (aux_eq_lem_5976 τ h0 h2) hk

def AuxNs581 (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem AuxNs581.poly_lem_172 (hg : AuxNs581 g σ τ h) (a : Fin 3 → ℕ) : aux_sym_3706 K τ (aux_sym_139 g a) =
    Polynomial.monomial (a (σ 2)) (polyMatrixDef_9 h 0 ^ a (σ 0) * polyMatrixDef_9 h 1 ^ a (σ 1)) := by
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k => congrFun (congrFun hg j) k
  have hl : ∀ j, aux_sym_3706 K τ (aux_sym_378 g (σ j)) =
      ![Polynomial.C (polyMatrixDef_9 h 0), Polynomial.C (polyMatrixDef_9 h 1), Polynomial.X] j := by
    intro j
    rw [aux_sym_378, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, aux_sym_3706, polyMatrixDef_9, Polynomial.algebraMap_apply]
  rw [aux_sym_139, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

theorem AuxNs581.aux_eq_lem_8827 (hg : AuxNs581 g σ τ h) {d : ℕ} (hd : d ≤ n) (y : aux_sym_87 n → W) :
    aux_sym_47 W (mvpolyMatrixCoeffDef_2 g n) y ∘ slice τ hd = aux_sym_47 W (matrixDef_277 h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : aux_sym_87 n), mvpolyMatrixCoeffDef_2 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (polyMatrixDef_9 h 0 ^ m'.1 (σ 0) * polyMatrixDef_9 h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [coeff_eq_of_matrix_lem, ← coeff_eq_lem_86 τ (of_matrix_lem_297 g m') (slice τ hd r), hg.poly_lem_172,
      aux_eq_lem_1744, aux_eq_lem_8818, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, aux_sym_9294, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (aux_injective_lem_276 σ hd) _ _
    (fun x hx => ite_eq_right_iff.2 fun h2 => absurd (aux_lem_31119 σ hd h2) hx) fun x => ?_).symm
  simp [aux_eq_lem_8818, aux_eq_lem_6812, aux_eq_lem_1744, matrixDef_277]

end AuxNs2070
end aux_sym_4249.aux_sym_1256
