module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private theorem combinatorics_graph_le_lem_1332 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) hij b')

private theorem mvpoly_poly_le_lem_240 {G' : ℕ → ℕ} (h : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) :
    G^[k] b ≤ G' b :=
  (combinatorics_graph_le_lem_1586 h.1 hk le_rfl).trans (h.2 b)

private theorem abelian_heights_le_lem_284 (hG : CoreArithmeticNs3170 G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m := by
  have : x + y ≤ (m + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m))

private theorem witt_subspace_le_lem_890 (hG : CoreArithmeticNs3170 G) (g : ℕ) : g * g + g ≤ G g := by
  have : g * g + g ≤ (g + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g))

private theorem witt_subspace_le_lem_662 (hG : CoreArithmeticNs3170 G) {g a b : ℕ} (ha : a ≤ g) (hb : b ≤ g) :
    a + b ^ a ≤ G g := by
  have h1 : b ^ a ≤ (g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h2 : a ≤ (g + 2) ^ g :=
    (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) g)
  calc a + b ^ a ≤ 2 * (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (g + 2) ^ (g + 2) := by ring
    _ ≤ G g := hG.2 g

end Bounds

section ConvexMeasureNs2232

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ} (h : g ≤ g')
    (ha : AlgOfSize g y a) : AlgOfSize g' y a :=
  let ⟨H, h0, hb, hz⟩ := ha
  ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem polynomial_rings_prop_lem_1226 {g g' : ℕ} (h : g ≤ g') {X : PolynomialRingsNs44} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hs : Sized2 g X y c w) :
    Sized2 g' X y c w :=
  ⟨hs.indep, hs.base, hs.top, hs.card_le.trans h, fun j => artin_galois_prop_lem_3028 h (hs.size.1 j),
    fun l => artin_galois_prop_lem_3028 h (hs.size.2.1 l), fun i => artin_galois_prop_lem_3028 h (hs.size.2.2 i)⟩

private theorem polynomial_rings_prop_lem_566 {τ κ K F : Type} [CommRing K] [CommRing F] {w : τ → K} {w' : τ → F}
    (h : Specialises w w') (f : κ → τ) : Specialises (w ∘ f) (w' ∘ f) := fun P hP => by
  rw [← aeval_rename] at hP ⊢
  exact h _ hP

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (f := x) f.toIntAlgHom) P

private theorem matrix_det_eq_of_mvpoly_poly_lem_10 {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → R) :
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det =
      aeval x (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det := by
  rw [AlgHom.map_det]
  rfl

end ConvexMeasureNs2232

section Point
variable {K F : Type} [Field K] [Field F]

private lemma polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold CoreArithmeticNs62.val
  simp [ha]

private lemma artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem z.A)]
  exact map_one z.φ

private lemma artin_galois_eq_lem_28 (z : CoreArithmeticNs62 K F) (m : ℤ) : z.val (m : K) = m := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma artin_galois_mem_lem_22 (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (add_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_add]
  rfl

private lemma artin_galois_mem_lem_24 (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_mul]
  rfl

private lemma abs_ne_zero_lem (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [artin_galois_eq_zero_lem_6]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← artin_galois_mem_lem_24 z ha ha', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]

private lemma sum_mem_lem_4 (z : CoreArithmeticNs62 K F) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_6, zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [artin_galois_mem_lem_22 z (hf a) ih.1, ih.2]⟩

private lemma mvpoly_poly_mem_lem_304 (z : CoreArithmeticNs62 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A)
    (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A m, artin_galois_eq_lem_28 z m⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (hw i), by rw [artin_galois_mem_lem_24 z hp.1 (hw i), hp.2]⟩

private lemma det_mem_of_matrix_lem_30 (z : CoreArithmeticNs62 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hd : M.det = (N.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  refine ⟨hd ▸ N.det.2, ?_⟩
  rw [hd, polynomial_rings_eq_lem_4206 z N.det.2, RingHom.map_det]
  congr 1
  ext i j
  simp [N, polynomial_rings_eq_lem_4206 z (hM i j)]

end Point

private theorem discr_log_abs_le_lem_2 (F : Type) [Field F] [NumberField F] :
    0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a :=
  div_nonneg (zero_le_logHeight₁ a) (Nat.cast_nonneg _)

section Tangent
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_318 {K L : Type} [Field K] [Field L] (f : K →+* L)
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} {v : σ → σ ⊕ ν → K} (h : Tangent2 ρ x v) :
    Tangent2 ρ (f ∘ x) fun s l => f (v s l) := by
  obtain ⟨h0, diff_det_eq_of_matrix_lem_6, h_sum_hyp_218, hsum⟩ := h
  refine ⟨fun i => by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142, h0, map_zero], ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [matrix_det_eq_of_mvpoly_poly_lem_10, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, ← matrix_det_eq_of_mvpoly_poly_lem_10]
    exact (map_ne_zero f).2 diff_det_eq_of_matrix_lem_6
  · beta_reduce
    rw [h_sum_hyp_218]
    split_ifs <;> simp
  · simp_rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142, ← map_mul, ← map_sum, hsum, map_zero]

variable {K F : Type} [Field K] [Field F]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_320 (z : CoreArithmeticNs62 K F) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x' : σ ⊕ ν → K}
    {v' : σ → σ ⊕ ν → K} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (hx : ∀ l, x' l ∈ z.A)
    (core_arithmetic_eq_lem_15176 : ∀ s l, v' s l ∈ z.A) (hxv : ∀ l, z.val (x' l) = x l) (ht' : Tangent2 ρ x' v')
    (ht : Tangent2 ρ x v) :
    Tangent2 ρ x fun s l => z.val (v' s l) := by
  have hx' : (fun l => z.val (x' l)) = x := funext hxv
  refine ⟨ht.1, ht.2.1, fun s t => ?_, fun s i => ?_⟩
  · beta_reduce
    rw [ht'.2.2.1]
    split_ifs
    exacts [tensor_liouville_eq_zero_lem_2 z, artin_galois_eq_zero_lem_6 z]
  · have hP : ∀ l, aeval x' (pderiv l (ρ i)) ∈ z.A ∧
        z.val (aeval x' (pderiv l (ρ i))) = aeval x (pderiv l (ρ i)) := fun l => by
      rw [← hx']
      exact mvpoly_poly_mem_lem_304 z x' hx _
    have hs := sum_mem_lem_4 z Finset.univ (fun l => v' s l * aeval x' (pderiv l (ρ i)))
      fun l => mul_mem (core_arithmetic_eq_lem_15176 s l) (hP l).1
    rw [ht'.2.2.2 s i, artin_galois_eq_zero_lem_6] at hs
    rw [hs.2]
    exact Finset.sum_congr rfl fun l _ => by rw [artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 s l) (hP l).1, (hP l).2]

private theorem witt_subspace_eq_lem_888 (z : CoreArithmeticNs62 K F) {ι : Type} {x' : ι → K} {v' : σ → ι → K} {x : ι → F}
    {v : σ → ι → F} (hx : ∀ l, x' l ∈ z.A) (hinv : ∀ l, (x' l)⁻¹ ∈ z.A) (core_arithmetic_eq_lem_15176 : ∀ s l, v' s l ∈ z.A)
    (hxv : ∀ l, z.val (x' l) = x l) (h_eq_hyp_9068 : ∀ s l, z.val (v' s l) = v s l) (I : σ → ι) :
    z.val (matrixDetDef_4 x' v' I) = matrixDetDef_4 x v I := by
  have hM : ∀ s t, (Matrix.of fun s t => v' s (I t) / x' (I t)) s t ∈ z.A := fun s t => by
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (core_arithmetic_eq_lem_15176 _ _) (hinv _)
  rw [matrixDetDef_4, (det_mem_of_matrix_lem_30 z _ hM).2, matrixDetDef_4]
  congr 1
  ext s t
  simp only [Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 _ _) (hinv _), abs_ne_zero_lem z (hx _) (hinv _), hxv, h_eq_hyp_9068]

end Tangent

theorem witt_subspace_eq_lem_2284 : IsWittSubspaceEqPred450 := by
  intro basis G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 quot fib point small g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v
    c core_arithmetic_eq_lem_15176 hat h_step_hyp_43232 hdisc hc
  classical
  have hG := hL.1
  obtain ⟨core_arithmetic_eq_lem_13166, nat_deg_ne_zero_of_coeff_lem, dependent, -, -, -, -, -, norm, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350
  obtain ⟨X, c', x', T, hT, log_height_finrank_log_le_lem_8, hspec, witt_subspace_eq_zero_lem_174⟩ := fib g σ ν F ρ S x v c hcard hρ hS core_arithmetic_eq_lem_15176 hat
  let E : ArtinGaloisNs758 := { K := X.K, τ := S.U ⊕ S.T, y := S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl), indep := log_height_finrank_log_le_lem_8.indep }
  have hσ : card σ ≤ g := by
    have := Fintype.card_sum (α := σ) (β := ν)
    omega
  have h_step_hyp_1686 : ∀ l, AlgOfSize (G g) E.y (x' l) := log_height_finrank_log_le_lem_8.size.2.1
  have h_card_le_hyp_198 := log_height_finrank_log_le_lem_8.card_le
  have h_le_hyp_13138 : g ≤ G g := combinatorics_graph_le_lem_1332 hG g
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · left
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ :=
      dependent E (G g) σ (x' ∘ .inl) ⟨by simp only [E]; omega, by omega, fun s => h_step_hyp_1686 _⟩ hind
    exact ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_le_lem_240 hL (k := 2) (by norm_num) g) h_step_hyp_60686,
      polynomial_rings_prop_lem_566 hspec (Sum.inr ∘ Sum.inl) H h_step_hyp_24646⟩
  let K₀ := gen x'
  let x'' : σ ⊕ ν → K₀ := fun l => ⟨x' l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  let ι : K₀ →+* X.K := algebraMap K₀ X.K
  have htop : gen x'' = ⊤ := K₀.lift_injective (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl)
  have hsx : Specialises x' x := polynomial_rings_prop_lem_566 hspec Sum.inr
  have h_matrix_det_ne_zero_hyp_10 : (Matrix.of fun i j => aeval x'' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h0
    apply core_arithmetic_eq_lem_15176.2.1
    rw [matrix_det_eq_of_mvpoly_poly_lem_10] at h0 ⊢
    refine hsx _ ?_
    have := congrArg ι h0
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_142, map_zero] at this
  obtain ⟨deriv_sum_eq_of_coeff_lem, htan⟩ := basis σ ν K₀ ρ x'' htop
    (fun i => ι.injective (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, map_zero]; exact witt_subspace_eq_zero_lem_174 i)) h_matrix_det_ne_zero_hyp_10
    (AlgebraicIndependent.of_comp K₀.val hind)
  have h_step_hyp_10830 : ι ∘ x'' = x' := funext fun l => rfl
  let v' : σ → σ ⊕ ν → X.K := fun s l => ι (deriv_sum_eq_of_coeff_lem s (x'' l))
  have h_eq_hyp_8550 : Tangent2 ρ x' v' := h_step_hyp_10830 ▸ witt_subspace_eq_of_mvpoly_poly_lem_318 ι htan
  obtain ⟨-, h_le_hyp_120, h_mem_hyp_2638⟩ := quot g σ ν X.K ρ x' v' hcard hρ h_eq_hyp_8550
  have h_step_hyp_43516 : ∀ s l, AlgOfSize (G (G g)) E.y (v' s l) :=
    fun s l => (nat_deg_ne_zero_of_coeff_lem E (G g) (σ ⊕ ν)).1 x' _ h_step_hyp_1686 (h_le_hyp_120 s l)
  have h_step_hyp_3036 : ∀ I, AlgOfSize (G (G g)) E.y (matrixDetDef_4 x' v' I) :=
    fun I => (nat_deg_ne_zero_of_coeff_lem E (G g) (σ ⊕ ν)).1 x' _ h_step_hyp_1686 (h_mem_hyp_2638 I)
  have h_step_hyp_44148 : ∀ l, AlgOfSize (G (G g)) E.y (x' l)⁻¹ :=
    fun l => (core_arithmetic_eq_lem_13166 E (G g) _ _ (h_step_hyp_1686 l) (h_step_hyp_1686 l)).2.2.2.1
  let B := {I : σ → σ ⊕ ν // matrixDetDef_4 x' v' I ≠ 0}
  let e := Fintype.equivFin σ
  let val_lt_lem_122 := deriv_sum_eq_of_coeff_lem.reindex e
  let u : B → Fin (card σ) → K₀ := fun β i => x'' (β.1 (e.symm i))
  have h_step_hyp_5298 : ∀ β : B, ι (abelianHeightsDef_608 val_lt_lem_122 (u β)) = matrixDetDef_4 x' v' β.1 := by
    intro β
    rw [abelianHeightsDef_608, matrixDetDef_4, RingHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a i
    simp [val_lt_lem_122, u, v', x'', ι, Basis.reindex_apply, map_div₀]
  have hB : card σ + card B ≤ G (G g) := by
    have h1 : card B ≤ card (σ ⊕ ν) ^ card σ :=
      (Fintype.card_subtype_le _).trans Fintype.card_fun.le
    have h2 := witt_subspace_le_lem_662 hG hσ hcard
    have h3 := combinatorics_graph_le_lem_1332 hG (G g)
    omega
  have hFG : (⊤ : IntermediateField ℚ K₀).FG := by
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨𝒢, h𝒢, h_step_hyp_47216⟩ := small (G (G g)) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) E.y c' x'
    (polynomial_rings_prop_lem_1226 (combinatorics_graph_le_lem_1332 hG _) log_height_finrank_log_le_lem_8) K₀ hFG ι (card σ) val_lt_lem_122 (fun i => x'' (.inl (T i)))
    (funext hT) B u hB
    (fun a i => artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hG _) (h_step_hyp_1686 _))
    fun a => ⟨fun h0 => a.2 (by rw [← h_step_hyp_5298, h0, map_zero]), by rw [h_step_hyp_5298]; exact h_step_hyp_3036 _⟩
  let 𝒢' : Finset X.K := 𝒢 ∪ Finset.univ.image (fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪
    Finset.univ.image fun l => (x' l)⁻¹
  have h1 : G g ≤ G (G g) := combinatorics_graph_le_lem_1332 hG _
  have h2 : G (G g) ≤ G (G (G g)) := combinatorics_graph_le_lem_1332 hG _
  have h3 : G (G (G g)) ≤ G (G (G (G g))) := combinatorics_graph_le_lem_1332 hG _
  have h_lt_hyp_1852 : FewOptimal (G (G (G (G g)))) E.y 𝒢' := by
    refine ⟨?_, fun f hf => ?_⟩
    · have linear_recurrence_eq_lem_486 := Finset.card_union_le (𝒢 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
        (Finset.univ.image fun l => (x' l)⁻¹)
      have linear_recurrence_eq_lem_500 := Finset.card_union_le 𝒢 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      have linear_recurrence_eq_lem_320 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν))))
        (f := fun p => v' p.1 p.2)
      have linear_recurrence_eq_lem_844 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
      simp only [Finset.card_univ, Fintype.card_prod] at linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
      have linear_recurrence_eq_lem_372 := Nat.mul_le_mul hσ hcard
      have core_arithmetic_le_of_matrix_zmod_lem := witt_subspace_le_lem_890 hG g
      have core_arithmetic_eq_lem_21820 : 𝒢'.card ≤ G (G (G g)) + G (G (G g)) := by linarith [h𝒢.1]
      exact core_arithmetic_eq_lem_21820.trans (abelian_heights_le_lem_284 hG le_rfl le_rfl)
    · simp only [𝒢', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
      · exact artin_galois_prop_lem_3028 h3 (h𝒢.2 f hf)
      · exact artin_galois_prop_lem_3028 (h2.trans h3) (h_step_hyp_43516 _ _)
      · exact artin_galois_prop_lem_3028 (h2.trans h3) (h_step_hyp_44148 _)
  have sumDef_588 : E.ConvexMeasureNs1988 (G (G (G (G g)))) (Sum.elim c' x') := by
    refine ⟨by simp only [E]; omega, by simp only [Fintype.card_sum] at h_card_le_hyp_198 ⊢; omega, ?_⟩
    rintro (j | l)
    · exact artin_galois_prop_lem_3028 (h1.trans (h2.trans h3)) (log_height_finrank_log_le_lem_8.size.1 j)
    · exact artin_galois_prop_lem_3028 (h1.trans (h2.trans h3)) (h_step_hyp_1686 l)
  obtain ⟨h, h_step_hyp_32836, infPlaceFinPlaceDiscrDef, matrix_linear_exists_lem_288⟩ := point E _ (S.γ ⊕ (σ ⊕ ν)) (Sum.elim c' x') 𝒢' sumDef_588 log_height_finrank_log_le_lem_8.top h_lt_hyp_1852
  by_cases hh : aeval (Sum.elim c x) h = 0
  ·
    right; left
    let WittSubspaceNs282 : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hTm : Sum.elim c' x' ∘ WittSubspaceNs282 = E.y := by
      funext j
      rcases j with j | j <;> rfl
    have hw : ∀ l, AlgOfSize (G (G (G (G (G g))))) E.y (Sum.elim c' x' l) := by
      have h4 := combinatorics_graph_le_lem_1332 hG (G (G (G (G g))))
      rintro (j | l)
      · exact artin_galois_prop_lem_3028 (h1.trans (h2.trans (h3.trans h4))) (log_height_finrank_log_le_lem_8.size.1 j)
      · exact artin_galois_prop_lem_3028 (h1.trans (h2.trans (h3.trans h4))) (h_step_hyp_1686 l)
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := norm E _ _ (Sum.elim c' x') WittSubspaceNs282 h hTm hw h_step_hyp_32836 infPlaceFinPlaceDiscrDef
    refine ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_le_lem_240 hL (k := 6) (by norm_num) g) h_step_hyp_60686, ?_⟩
    have h_supp_mem_hyp_54 : Sum.elim c x ∘ WittSubspaceNs282 = S.ncard_supp_eq_zero_of_lin_indep_lem c (x ∘ .inl) := by
      funext j
      rcases j with j | j <;> rfl
    rw [← h_supp_mem_hyp_54]
    exact hH F (Sum.elim c x) hspec hh
  obtain ⟨z, h_step_hyp_56860, hzw⟩ := matrix_linear_exists_lem_288 F (Sum.elim c x) hspec hh
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hzw (.inr l)).1
  have hxv : ∀ l, z.val (x' l) = x l := fun l => (hzw (.inr l)).2
  have h_exp_le_hyp_16 : ∀ j, z.val (c' j) = c j := fun j => (hzw (.inl j)).2
  have h_det_lt_hyp_2 : ∀ s l, v' s l ∈ z.A := fun s l => h_step_hyp_56860 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, l)))))
  have h_step_hyp_62490 : ∀ l, (x' l)⁻¹ ∈ z.A :=
    fun l => h_step_hyp_56860 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have h_eq_hyp_9068 : ∀ s l, z.val (v' s l) = v s l := fun s l => congrFun (congrFun
    ((quot g σ ν F ρ x v hcard hρ core_arithmetic_eq_lem_15176).1 _ (witt_subspace_eq_of_mvpoly_poly_lem_320 z hxA h_det_lt_hyp_2 hxv h_eq_hyp_8550 core_arithmetic_eq_lem_15176)) s) l
  have h_ne_hyp_74 : ∀ I, z.val (matrixDetDef_4 x' v' I) = matrixDetDef_4 x v I :=
    witt_subspace_eq_lem_888 z hxA h_step_hyp_62490 h_det_lt_hyp_2 hxv h_eq_hyp_9068
  obtain ⟨a, b, ha, hb, hlt⟩ := h_step_hyp_43232
  have h_step_hyp_38104 : ∀ I, matrixDetDef_4 x v I ≠ 0 → matrixDetDef_4 x' v' I ≠ 0 :=
    fun I hI h0 => hI (by rw [← h_ne_hyp_74, h0, artin_galois_eq_zero_lem_6])
  let a' : InfinitePlace F → B := fun w => ⟨a w, h_step_hyp_38104 _ (ha w)⟩
  let b' : FinitePlace F → B := fun w => ⟨b w, h_step_hyp_38104 _ (hb w)⟩
  have hframe :
      infPlaceFinPlaceDef_4 (fun β => z.val (ι (abelianHeightsDef_608 val_lt_lem_122 (u β)))) (fun β i => z.val (ι (u β i))) a' b' =
      infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b := by
    have linear_recurrence_eq_lem_486 : ∀ β : B, z.val (ι (abelianHeightsDef_608 val_lt_lem_122 (u β))) = matrixDetDef_4 x v β.1 :=
      fun β => by rw [h_step_hyp_5298, h_ne_hyp_74]
    have linear_recurrence_eq_lem_500 : ∀ (β : B) (w : FinitePlace F),
        (∃ i, w (z.val (ι (u β i))) ≠ 1) ↔ ∃ s, w (x (β.1 s)) ≠ 1 := fun β w => by
      change (∃ i, w (z.val (x' (β.1 (e.symm i)))) ≠ 1) ↔ _
      simp only [hxv]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
    simp only [infPlaceFinPlaceDef_4, linear_recurrence_eq_lem_486, a', b']
    refine congrArg (fun t => _ + t) (finsum_congr fun w => ?_)
    by_cases hw : ∃ s, w (x (b w s)) ≠ 1
    · rw [ite_eq_left ((linear_recurrence_eq_lem_500 (b' w) w).2 hw), ite_eq_left hw]
    · rw [ite_eq_right (mt (linear_recurrence_eq_lem_500 (b' w) w).1 hw), ite_eq_right hw]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_le_hyp_3272 : (finrank ℚ F : ℝ) * ∑ l, ht (x l) = ∑ l, logHeight₁ (x l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ht]; field_simp
  have hxJ : ∀ l, ht (x l) ≤ ∑ l, ht (x l) :=
    fun l => Finset.single_le_sum (fun l _ => log_height_le_lem_88 (x l)) (Finset.mem_univ l)
  generalize ∑ l, ht (x l) = J at hdisc hc h_le_hyp_3272 hxJ ⊢
  have hfr : (finrank ℚ F : ℝ) * J ≤ ((G (G g) : ℕ) + 1 : ℝ) *
      infPlaceFinPlaceDef_4 (fun β => z.val (ι (abelianHeightsDef_608 val_lt_lem_122 (u β)))) (fun β i => z.val (ι (u β i))) a' b' := by
    rw [hframe, h_le_hyp_3272]
    have linear_recurrence_eq_lem_486 : (0 : ℝ) ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
    have linear_recurrence_eq_lem_500 : (g : ℝ) + 1 ≤ (G (G g) : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (h_le_hyp_13138.trans h1) 1
    have linear_recurrence_eq_lem_320 : ∑ l, logHeight₁ (x l) <
        ((g : ℝ) + 1) * infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hlt
      exact hlt
    have linear_recurrence_eq_lem_844 : 0 ≤ infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_le_hyp_724 : G (G (G g) + g') ≤ G' g' := by
    have linear_recurrence_eq_lem_486 : G (G g) ≤ G (G g') := combinatorics_graph_le_lem_1586 hG (i := 2) le_rfl (by omega)
    have linear_recurrence_eq_lem_500 : g' ≤ G (G g') := combinatorics_graph_le_lem_1586 hG (i := 0) (j := 2) (by norm_num) le_rfl
    exact (hG.1 (abelian_heights_le_lem_284 hG linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)).trans (mvpoly_poly_le_lem_240 hL (k := 4) (by norm_num) g')
  have h_le_hyp_706 : (G (G (G g) + g') : ℝ) ≤ G' g' := by exact_mod_cast h_le_hyp_724
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_ne_zero_hyp_124, h_step_hyp_24646⟩ := h_step_hyp_47216 F (G (G g) + g') r (by omega)
    (by push_cast; nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]) z J
    (fun f hf => h_step_hyp_56860 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right h_le_hyp_706 (discr_log_abs_le_lem_2 F).le).trans hdisc)
    (fun j => by rw [h_exp_le_hyp_16]; exact (mul_le_mul_of_nonneg_right h_le_hyp_706 (log_height_le_lem_88 _)).trans (hc j))
    (fun l => by rw [hxv]; exact hxJ l)
    a' b' hfr
  right; right
  refine ⟨rename T H, fun h0 => h_ne_zero_hyp_280 (rename_injective _ T.injective (by rw [h0, map_zero])),
    (totalDegree_rename_le T H).trans
      (h_tot_deg_hyp_2.trans (mvpoly_poly_le_lem_240 hL (k := 3) (by norm_num) g)),
    fun α => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ : ∃ β, Finsupp.mapDomain T β = α := ⟨Finsupp.mapDomain T.symm α, by
      rw [← Finsupp.mapDomain_comp, T.self_comp_symm, Finsupp.mapDomain_id]⟩
    rw [coeff_rename_mapDomain T T.injective]
    exact h_ne_zero_hyp_124 β
  · rw [eval_rename]
    convert h_step_hyp_24646 using 3
    funext i
    simp [hT, hxv]

end Arithmetic2.V.EffectiveForm.Field
