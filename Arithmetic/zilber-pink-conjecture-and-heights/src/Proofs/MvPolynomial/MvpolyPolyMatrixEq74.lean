import Proofs.MvPolynomial.MvpolyMatrixFinrank27

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem eq_of_complex_lem_897 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, Complex.exp_add]
theorem sum_prod_eq_of_complex_lem_7 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]
theorem eq_of_complex_lem_1085 (n : ℕ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
theorem aux_lem_18200 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t := by
  obtain ⟨P, hP, e⟩ := ht
  exact ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hP,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
theorem aux_lem_4536 {E : Subfield ℂ} {t : ℂ} (h : t ∈ E) : IsAlgebraic E t := isAlgebraic_algebraMap (⟨t, h⟩ : E)
theorem aux_mem_lem_1669 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ aux_sym_4696 K x :=
  (le_sup_right : _ ≤ aux_sym_4696 K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
def aux_sym_6281 {κ : Type} (x : κ → ℂ) (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
theorem eq_of_complex_lem_1104 {κ : Type} (x : κ → ℂ) (β γ : κ →₀ ℕ) : aux_sym_6281 x (β + γ) = aux_sym_6281 x β * aux_sym_6281 x γ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem sum_eq_lem_648 {κ ι : Type} (x : κ → ℂ) (s : Finset ι) (f : ι → κ →₀ ℕ) : aux_sym_6281 x (∑ i ∈ s, f i) = ∏ i ∈ s, aux_sym_6281 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_6281]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, eq_of_complex_lem_1104, ih]
theorem aux_eq_lem_11206 {κ κ' : Type} (x : κ' → ℂ) (f : κ → κ') (β : κ →₀ ℕ) : aux_sym_6281 x (β.mapDomain f) = aux_sym_6281 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem aux_lem_22959 {κ : Type} (x t : κ → ℂ) (β : κ →₀ ℕ) : aux_sym_6281 (fun k => x k * t k) β = aux_sym_6281 x β * aux_sym_6281 t β := by
  simp only [aux_sym_6281, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
theorem mem_of_subfield_complex_lem_12 {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (K : Subfield ℂ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    {β β' : aux_sym_3063 g r M →₀ ℕ} (h : sumDef_207 𝔲 β β') : aux_sym_6281 (co M T) β / aux_sym_6281 (co M T) β' ∈ aux_sym_4696 K (D.θ T) := by
  classical
  obtain ⟨γ, e, h0, hj⟩ := D.gen T hT {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, h, ⟨h.1.symm, fun S hS => (h.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨j, e1⟩ := hj β (by simp)
  obtain ⟨j', e2⟩ := hj β' (by simp)
  have n0 : aux_sym_6281 (co M T) γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h0 k hk)
  rw [← mul_div_mul_right _ _ n0, ← eq_of_complex_lem_1104, ← eq_of_complex_lem_1104, e1, e2, sum_eq_lem_648, sum_eq_lem_648, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => aux_mem_lem_1669 K (D.θ T) (j' i) (j i)
theorem aux_lem_9460 {r' M : ℕ} {𝔲 : Sub r} {h_step_2034 : Sub r'} (f : aux_sym_3063 g r M → aux_sym_3063 g r' M)
    (hf : ∀ S' ∈ h_step_2034, ∃ S ∈ 𝔲, ∀ k, aux_sym_317 (f k).1 ⬝ᵥ S' *ᵥ aux_sym_317 (f k).1 = aux_sym_317 k.1 ⬝ᵥ S *ᵥ aux_sym_317 k.1)
    {β β' : aux_sym_3063 g r M →₀ ℕ} (h : sumDef_207 𝔲 β β') : sumDef_207 h_step_2034 (β.mapDomain f) (β'.mapDomain f) := by
  have dg : ∀ γ : aux_sym_3063 g r M →₀ ℕ, (γ.mapDomain f).degree = γ.degree := fun γ =>
    Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by rw [dg, dg, h.1], fun S' hS' => ?_⟩
  obtain ⟨S, hS, e⟩ := hf S' hS'
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [e]; exact h.2 S hS

section
variable {n : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin r) (Fin (r + n)) R}
  (hA : ∀ i j, A i j = if Fin.castAdd n i = j then 1 else 0)
include hA
theorem aux_eq_lem_2965 (x : Fin (r + n) → R) : A *ᵥ x = fun i => x (Fin.castAdd n i) := by
  ext i; simp [mulVec, dotProduct, hA]
theorem eq_of_matrix_lem_659 (S : Matrix (Fin r) (Fin r) R) (x : Fin (r + n) → R) :
    x ⬝ᵥ (Aᵀ * S * A) *ᵥ x = (fun i => x (Fin.castAdd n i)) ⬝ᵥ S *ᵥ fun i => x (Fin.castAdd n i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_2965 hA]
theorem aux_eq_lem_8103 (Y : Matrix (Fin (r + n)) (Fin (r + n)) R) : A * Y * Aᵀ = Y.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
  ext i j; simp [mul_apply, hA]
theorem aux_eq_lem_10908 : A * Aᵀ = 1 := by
  have := aux_eq_lem_8103 hA 1
  rwa [Matrix.mul_one, submatrix_one _ (Fin.castAdd_injective _ _)] at this
theorem eq_of_matrix_lem_196 (S : Matrix (Fin r) (Fin r) R) : A * (Aᵀ * S * A) * Aᵀ = S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_eq_lem_10908 hA, Matrix.one_mul, Matrix.mul_assoc, aux_eq_lem_10908 hA, Matrix.mul_one]
end
theorem aux_eq_lem_15327 (n : ℕ) (i : Fin r) (j) : aux_decl_271 r n i j = if Fin.castAdd n i = j then 1 else 0 := rfl
theorem aux_eq_lem_4277 (n : ℕ) (i : Fin r) (j) : aux_sym_4062 (aux_decl_271 r n) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [aux_sym_4062, map_apply, aux_eq_lem_15327]; split_ifs <;> simp
theorem aux_eq_lem_14689 (n : ℕ) (i : Fin r) (j) : aux_sym_267 (aux_sym_4062 (aux_decl_271 r n)) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [aux_sym_267, map_apply, aux_eq_lem_4277]; split_ifs <;> simp
theorem aux_ne_lem_95 {n : ℕ} (i : Fin r) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd r j := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem aux_eq_lem_2464 {n : ℕ} (o : aux_sym_6554 (r + n)) : ∃ o₁ : aux_sym_6554 r, ∀ i, aux_sym_317 o (Fin.castAdd n i) = aux_sym_317 o₁ i := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl⟩
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(a, b), h⟩, fun i => by simp [aux_sym_317]⟩
    | right b => exact ⟨some ⟨(a, a), le_rfl⟩, fun i => by simp [aux_sym_317, aux_ne_lem_95]⟩
  | right a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(b, b), le_rfl⟩, fun i => by simp [aux_sym_317, aux_ne_lem_95]⟩
    | right b => exact ⟨none, fun i => by simp [aux_sym_317, aux_ne_lem_95]⟩
theorem aux_lem_26423 (n : ℕ) (o₁ : aux_sym_6554 r) : ∃ o : aux_sym_6554 (r + n), (∀ i, aux_sym_317 o (Fin.castAdd n i) = aux_sym_317 o₁ i) ∧
    ∀ j, aux_sym_317 o (Fin.natAdd r j) = 0 := by
  rcases o₁ with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨some ⟨(Fin.castAdd n a, Fin.castAdd n b), h⟩, fun i => by simp [aux_sym_317],
      fun j => by simp [aux_sym_317, (aux_ne_lem_95 _ _).symm]⟩
theorem aux_sym_3385 (o : aux_sym_6554 r) (j : Fin r) : aux_sym_317 o j = 0 ∨ aux_sym_317 o j = 1 := by
  rcases o with _ | o
  · exact Or.inl rfl
  · simp only [aux_sym_317, Option.elim]; split_ifs <;> simp

theorem aux_eq_lem_15862 (l : aux_sym_3875) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) :
    T + aux_sym_161 g S ∈ aux_sym_10858 g r ∧ aux_sym_358 (T + aux_sym_161 g S) = aux_sym_358 T ∧ aux_sym_4028 (T + aux_sym_161 g S) = aux_sym_4028 T ∧
      aux_sym_9323 (T + aux_sym_161 g S) = aux_sym_9323 T + S := by
  obtain ⟨-, a, -, b⟩ := (l.fld_558 g r).1 T hT
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (l.fld_558 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) (aux_sym_9323 T + S) (a.add hS)
  rw [b]; exact ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩
theorem aux_eq_lem_4228 (l : aux_sym_3875) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    pull D T ∈ aux_sym_10858 g r' ∧ aux_sym_358 (pull D T) = aux_sym_358 T ∧ aux_sym_4028 (pull D T) = aux_sym_4028 T * aux_sym_4062 D ∧
      aux_sym_9323 (pull D T) = (aux_sym_267 (aux_sym_4062 D))ᵀ * aux_sym_9323 T * aux_sym_267 (aux_sym_4062 D) := by
  have a : (aux_sym_9323 T)ᵀ = aux_sym_9323 T := ((l.fld_558 g r).1 T hT).2.1
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (l.fld_558 g r').2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T * aux_sym_4062 D) ((aux_sym_267 (aux_sym_4062 D))ᵀ * aux_sym_9323 T * aux_sym_267 (aux_sym_4062 D))
    (by simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, a, Matrix.mul_assoc])
  exact ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩
theorem complex_prod_eq_lem_9 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) {n M : ℕ} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (w : Fin n → ℂ) {o : aux_sym_6554 (r + n)}
    {o₁ : aux_sym_6554 r} (h : ∀ i, aux_sym_317 o (Fin.castAdd n i) = aux_sym_317 o₁ i) (c : aux_sym_6119 g M) : co M (aux_sym_240 T w) (o, c) = co M T (o₁, c) *
      ∏ j, ex ((aux_sym_317 o (Fin.natAdd r j) : ℂ) * (w j * aux_sym_317 o (Fin.natAdd r j)) / 2) := by
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_eq_lem_4228 l (aux_decl_271 r n) hT
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_eq_lem_15862 l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) w))
  rw [aux_sym_240, (((aux_sym_8407 g (r + n)).1 _ c1).2.2.2 M (o, c)).1, (((aux_sym_8407 g r).1 _ hT).2.2.2 M (o₁, c)).1, c2, aux_sym_10146, aux_sym_10046, p2, aux_sym_838, aux_sym_2364,
    ← mulVec_mulVec, aux_eq_lem_2965 (aux_eq_lem_4277 n), add_mulVec, dotProduct_add, eq_of_matrix_lem_659 (aux_eq_lem_14689 n), add_div, eq_of_complex_lem_897, ← sum_prod_eq_of_complex_lem_7, mul_assoc]
  simp only [h]
  congr 3
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, Finset.sum_div]

theorem aux_lem_6522 (l : aux_sym_3875) (𝔢 : Sub r) {A : AuxNs196 (g + r) ℚ} (h : auxDef_2505 A) : A ∈ (aux_decl_215 g 𝔢).normalizer := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨a, v, S, ha, -, rfl⟩ := ((l.aux_sym_1008 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => ?_
  obtain ⟨S', hS', rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 𝔢 y).1 hy
  refine ((l.aux_sym_1008 g r).2.2.1 𝔢 _).2 ⟨(2 * c) • S', 𝔢.smul_mem _ hS', ?_⟩
  rw [Ring.lie_def, ((l.aux_sym_1008 g r).1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [aux_sym_2941])]
  simp [aux_sym_6869]
theorem aux_lem_2618 {𝔲 h_step_2034 : Sub r} (h : 𝔲 ≤ h_step_2034) : aux_decl_215 g 𝔲 ≤ aux_decl_215 g h_step_2034 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨S, a, b⟩ => ⟨S, h a, b⟩
theorem aux_le_lem_9372 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {𝔩 h_step_24355 : Lie (g + r)} (h : 𝔩 ≤ h_step_24355) : aux_sym_68 D 𝔩 ≤ aux_sym_68 D h_step_24355 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨c, a, v, S, x, y⟩ => ⟨c, a, v, S, h x, y⟩

theorem lin_indep_of_complex_lem_4 {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) {w : ℕ → Fin n → ℂ}
    (hw : ∀ k j, ex (w k j / 2) = κ j + k) : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have key : ∀ (s : Finset (ℕ × Fin n)) (a : ℕ × Fin n → ℤ), ∑ i ∈ s, a i • w i.1 i.2 = 0 → ∀ i ∈ s, a i ≤ 0 := by
    intro s a e i hi
    by_contra hn
    have e1 : ∑ p ∈ s, ((a p).toNat : ℂ) * (w p.1 p.2 / 2) = ∑ p ∈ s, ((-a p).toNat : ℂ) * (w p.1 p.2 / 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_div (2 : ℂ), ← e, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((a p).toNat : ℂ) - ((-a p).toNat : ℂ) = a p := by exact_mod_cast Int.toNat_sub_toNat_neg (a p)
      rw [← sub_mul, this, zsmul_eq_mul]; ring
    have e2 := congrArg ex e1
    simp only [sum_prod_eq_of_complex_lem_7, eq_of_complex_lem_1085, hw] at e2
    have aux_sym_7858 : (∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (a p).toNat : MvPolynomial (Fin n) ℚ) =
        ∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (-a p).toNat :=
      algebraicIndependent_iff_injective_aeval.1 h (by simpa using e2)
    have aux_sym_755 := congrArg (eval fun j => if j = i.2 then -(i.1 : ℚ) else 1) aux_sym_7858
    simp only [map_prod, map_pow, map_add, eval_X, eval_C] at aux_sym_755
    rw [Finset.prod_eq_zero hi (by simp; omega)] at aux_sym_755
    refine Finset.prod_ne_zero_iff.2 (fun p _ => ?_) aux_sym_755.symm
    by_cases hp : p = i
    · rw [hp, show (-a i).toNat = 0 by omega, pow_zero]; exact one_ne_zero
    refine pow_ne_zero _ ?_
    split_ifs with h2
    · intro h3
      have : (p.1 : ℚ) = i.1 := by linarith
      exact hp (Prod.ext (by exact_mod_cast this) h2)
    · positivity
  intro s a e i hi
  have h1 := key s a e i hi
  have h2 := key s (-a) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, e, neg_zero]) i hi
  simp only [Pi.neg_apply] at h2
  omega

theorem aux_sym_2624 (G : AuxStruct184) (l : aux_sym_3875) {n : ℕ} {X' : aux_sym_3628 (g + r)} (hX : X' ∈ aux_sym_10858 g r) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (E : Fin n → AuxNs4330 r ℚ) {w : ℕ → Fin n → ℂ} (hw : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2)
    (hs : ∀ k, (∑ j, w k j • aux_sym_267 (aux_sym_4062 (E j))).IsSymm) :
    ∃ k, aux_decl_215 g (Submodule.span ℚ (Set.range E)) ≤ aux_sym_2974 𝔲 (X' + aux_sym_161 g (∑ j, w k j • aux_sym_267 (aux_sym_4062 (E j)))) := by
  by_contra hn
  simp only [not_exists] at hn
  let U : Set ℂ := insert 1 (Set.range (fun p : Fin r × Fin r => aux_sym_9323 X' p.1 p.2) ∪
    Set.range fun p : aux_sym_6975 g × Fin r => (aux_sym_4028 X' p.1 p.2 : ℂ))
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 1
  have key : ∀ k, ∃ β : Fin n → ℚ, β ≠ 0 ∧ ∑ j, β j • w k j ∈ Submodule.span ℚ U := fun k => by
    obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_eq_lem_15862 l hX (hs k)
    have hk := hn k
    generalize X' + aux_sym_161 g (∑ j, w k j • aux_sym_267 (aux_sym_4062 (E j))) = X at c1 c2 aux_sym_10146 aux_sym_10046 hk
    obtain ⟨v₀, s₀, hs₀, hw₀⟩ := (l.fld_2166 g r X c1).1
    have aux_sym_9366 : aux_decl_405 (aux_sym_175 1 v₀ s₀) := (((l.fld_164 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v₀, s₀, hs₀, rfl⟩
    obtain ⟨-, t1, t2, -⟩ := l.fld_664 g r _ aux_sym_9366
    have m1 := ((l.aux_sym_8447 g r X c1).2.2.2 _ aux_sym_9366).1
    have A1 := (((l.fld_1691 g r).2.2 _ m1).2.2.2.2.2 𝔲 hu).1
    have aux_sym_3055 : aux_sym_237 g r ∈ aux_sym_2974 𝔲 (complexDef_601 (aux_sym_175 1 v₀ s₀) X) := (le_sup_left : _ ≤ aux_sym_2974 𝔲 _) hw₀
    obtain ⟨aux_sym_9805, le, eq, -⟩ := (l.fld_2166 g r _ m1).2.2.1 _ A1.2.1 (LieSubalgebra.le_normalizer _ aux_sym_3055)
    have aux_sym_10448 := (((l.fld_2166 g r _ m1).2.1 _ _ _ aux_sym_9805).1.1 (eq aux_sym_3055 ▸ A1)).2.2
    obtain ⟨j₀, hj⟩ : ∃ j, E j ∉ aux_decl_287 (aux_sym_2974 𝔲 (complexDef_601 (aux_sym_175 1 v₀ s₀) X)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine hk fun A hA => (t2 𝔲 X c1 A).2 (le ?_)
      obtain ⟨S, hS, e⟩ := ((l.aux_sym_1008 g r).2.2.1 _ _).1 ((t1 _ A).1 hA)
      exact LieSubalgebra.subset_lieSpan ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S,
        Submodule.span_le.2 (Set.range_subset_iff.2 hc) hS, e⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hj
    let Λ : aux_sym_3628 r →ₗ[ℂ] ℂ := ∑ a, ∑ b, (f (single a b 1) : ℂ) • Matrix.entryLinearMap ℂ ℂ a b
    have h_step_45627 : ∀ Y, Λ Y = ∑ a, ∑ b, f (single a b 1) • Y a b := fun Y => by
      simp [Λ, LinearMap.sum_apply, Rat.smul_def]
    have h_step_49385 : ∀ S : AuxNs4330 r ℚ, Λ (S.map (Rat.cast : ℚ → ℂ)) = f S := fun S => by
      conv_rhs => rw [matrix_eq_sum_single S]
      simp only [h_step_45627, map_sum, map_apply, Rat.smul_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show single a b (S a b) = S a b • single a b (1 : ℚ) by simp, map_smul, smul_eq_mul]; push_cast; ring
    have aux_sym_816 : ∀ S : AuxNs4330 r ℚ, aux_sym_267 (aux_sym_4062 S) = S.map (Rat.cast : ℚ → ℂ) := fun S => by ext; simp [aux_sym_267, aux_sym_4062]
    have z : Λ (aux_sym_9323 (complexDef_601 (aux_sym_175 1 v₀ s₀) X)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_ aux_sym_10448
      rintro _ ⟨S, hS, rfl⟩
      have : f S = 0 := f2 hS
      simp [h_step_49385, this]
    obtain ⟨x1, aux_sym_9368, -⟩ := (l.fld_558 g r).1 X c1
    have aux_sym_9616 := ((l.fld_558 g r).2.1 (aux_sym_358 X) c1.2 (aux_sym_4028 X) (aux_sym_9323 X) aux_sym_9368).2.2.2.2 1 (one_mem _) v₀ s₀ hs₀
    have h_step_20771 : toR (1 : AuxNs196 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
    rw [x1, ((G.f.fld_1768 g).2.2.1 _).1, h_step_20771, Matrix.one_mul] at aux_sym_9616
    have aux_sym_4960 : (aux_sym_267 (aux_sym_4062 s₀ + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 v₀) (aux_sym_4028 X))).IsSymm :=
      ((hs₀.map _).add ((((l.aux_sym_1008 g r).1 ℝ 0 0 0 0 0 (aux_sym_4062 v₀) (aux_sym_4028 X) 0 0).2.2.2.1).smul _)).map _
    rw [aux_sym_9616, ((l.fld_558 g r).2.1 (aux_sym_358 X) c1.2 _ _ (aux_sym_9368.add aux_sym_4960)).2.2.2.1, aux_sym_10046, aux_sym_10146, map_add, map_add, map_sum] at z
    refine ⟨fun j => f (E j), fun h => f1 (congrFun h j₀), ?_⟩
    have e : ∑ j, f (E j) • w k j = -(Λ (aux_sym_9323 X') + Λ (aux_sym_267 (aux_sym_4062 s₀ + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 v₀) (aux_sym_4028 X')))) := by
      simp only [map_smul, aux_sym_816, h_step_49385, smul_eq_mul] at z
      simp only [Rat.smul_def, mul_comm _ (w k _)]
      linear_combination z
    have aux_sym_6589 : ∀ (q : ℚ) i b, ((q : ℂ) * (aux_sym_4028 X' i b : ℂ)) ∈ Submodule.span ℚ U := fun q i b => by
      rw [← Rat.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(i, b), rfl⟩)))
    have aux_sym_5952 : J (Fin g) ℝ = aux_sym_4062 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [aux_sym_4062, J, one_apply, apply_ite]
    rw [e, h_step_45627, h_step_45627]
    refine neg_mem (add_mem (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨(a, b), rfl⟩)))) (sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_))
    have e2 : aux_sym_267 (aux_sym_4062 s₀ + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 v₀) (aux_sym_4028 X')) a b = s₀ a b • (1 : ℂ) +
        (∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ j b : ℚ) : ℂ) * (aux_sym_4028 X' i a : ℂ) -
          ∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ i a : ℚ) : ℂ) * (aux_sym_4028 X' j b : ℂ)) := by
      simp only [aux_sym_267, aux_sym_6869, aux_sym_5952, aux_sym_4062, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
        transpose_apply, smul_eq_mul, Rat.smul_def, Finset.sum_mul, mul_sub, Finset.mul_sum]
      push_cast
      congr 2
      · ring
      all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => aux_sym_6589 _ _ _) (sum_mem fun _ _ => sum_mem fun _ _ => aux_sym_6589 _ _ _))
  choose β aux_sym_8407 aux_sym_6691 using key
  have li : LinearIndependent ℚ fun k => ∑ j, β k j • w k j := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a e k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_8407 k)
    have := hw (s ×ˢ Finset.univ) (fun p => a p.1 * β p.1 p.2) (by
      rw [Finset.sum_product, ← e]
      simp only [Finset.smul_sum, mul_smul]) (k, j) (by simp [hk])
    exact (mul_eq_zero.1 this).resolve_right hj
  have := fU.to_subtype
  have := LinearIndependent.finite_of_le_span_finite _ li U (Set.range_subset_iff.2 aux_sym_6691)
  exact not_finite ℕ
end aux_sym_2832
