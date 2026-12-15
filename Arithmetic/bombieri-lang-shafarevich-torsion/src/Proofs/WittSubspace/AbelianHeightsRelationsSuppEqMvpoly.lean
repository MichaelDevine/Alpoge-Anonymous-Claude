module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

section h_step_hyp_4684

private theorem supp_eq_of_mvpoly_poly_lem {ι W : Type} [CommRing W] (T : ι → Prop)
    [DecidablePred T] (n : ι) (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) = f n ^ (E.support.sup (mvpolyPolyDef_1424 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (mvpolyPolyDef_1424 T)
  conv_rhs => rw [E.as_sum]
  simp only [combinatorics_graph_prop_of_mvpoly_poly_lem_94, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : mvpolyPolyDef_1424 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have mvpoly_poly_tot_deg_le_lem_206 : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ mvpolyPolyDef_1424 T m := by
    simp only [Finsupp.prod, mvpolyPolyDef_1424, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [mvpoly_poly_tot_deg_le_lem_206]
  have hD : f n ^ D = f n ^ (D - mvpolyPolyDef_1424 T m) * f n ^ mvpolyPolyDef_1424 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ mvpolyPolyDef_1424 T m * u ^ mvpolyPolyDef_1424 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - mvpolyPolyDef_1424 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def wittSubspaceDef_232 {R : Type} [CommRing R] (f : SharpForm 𝒞 d₀ d' → R)
    (t : SharpForm 𝒞 d₀ d') : R :=
  if absDef_458 true t then f t * Ring.inverse (f (den true))
  else if absDef_458 false t then f t * Ring.inverse (f (den false))
  else if absDef_244 t then f t * Ring.inverse (f wittSubspaceDef_268) else f t

private theorem witt_subspace_exists_lem_46 {R : Type} [CommRing R] (f : SharpForm 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f wittSubspaceDef_268))
    (E : mvpolyPolyDef_678 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval f (wittSubspaceDef_208 E) = U * aeval (wittSubspaceDef_232 f) E := by
  classical
  unfold wittSubspaceDef_208
  rw [supp_eq_of_mvpoly_poly_lem _ _ f _ (Ring.mul_inverse_cancel _ h₁)]
  rw [supp_eq_of_mvpoly_poly_lem _ _ _ (Ring.inverse (f (den false))) (by
    simpa [absDef_458, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [supp_eq_of_mvpoly_poly_lem _ _ _ (Ring.inverse (f wittSubspaceDef_268)) (by
    simpa [absDef_458, wittSubspaceDef_268] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [absDef_458, den]
  have e₂ : ¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true wittSubspaceDef_268 := by
    simp [absDef_458, wittSubspaceDef_268]
  have e₃ : ¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false wittSubspaceDef_268 := by
    simp [absDef_458, wittSubspaceDef_268]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg₂ (· * ·) rfl ?_⟩
  congr 2
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [wittSubspaceDef_232, absDef_458, absDef_244, den, wittSubspaceDef_268]

end h_step_hyp_4684

section Relations

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem witt_subspace_prop_lem_864 (c : Bool) :
    (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (wittSubspaceDef_634 c k) : mvpolyPolyDef_678 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [polySumDef, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_98 {R : Type} [CommRing R] (ψ : mvpolyPolyDef_678 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G).map ψ =
      aeval (fun v => (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_240 {R : Type} [CommRing R] (ψ : mvpolyPolyDef_678 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (∀ k, ψ (polyDef_26 c (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      G ∈ Ideal.comap (aeval fun v => (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
        (Ideal.span {(polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := by
  have hc := witt_subspace_prop_lem_864 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd
    (hc.1.map ψ), ← witt_subspace_prop_of_mvpoly_poly_lem_98, ← Polynomial.map_modByMonic ψ hc.1]
  set r := aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G %ₘ polySumDef c
  have hr : ∀ n, d' ≤ n → r.coeff n = 0 := fun n hn => by
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine (Polynomial.degree_modByMonic_lt _ hc.1).trans_le ?_
    rw [Polynomial.degree_eq_natDegree hc.1.ne_zero, hc.2]
    exact_mod_cast hn
  change (∀ k : Fin d', ψ (r.coeff k) = 0) ↔ r.map ψ = 0
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact h ⟨n, hn⟩
    · rw [hr n (not_lt.1 hn), map_zero]
  · intro h k
    simpa [Polynomial.coeff_map] using congrArg (fun q => q.coeff (k : ℕ)) h

private theorem witt_subspace_mem_of_mvpoly_poly_lem_128 {R : Type} [CommRing R] (ψ : mvpolyPolyDef_678 𝒞 d₀ d' →+* R)
    (c : Bool) (s t : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hst : Ideal.span (s : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = Ideal.span (t : Set _)) :
    (∀ G ∈ s, ∀ k, ψ (polyDef_26 c (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      ∀ G ∈ t, ∀ k,
        ψ (polyDef_26 c (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0 := by
  have key : ∀ u : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ),
      (∀ G ∈ u, ∀ k,
        ψ (polyDef_26 c (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      Ideal.span (u : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
        Ideal.comap (aeval fun v => (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
          (Ideal.span {(polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := fun u => by
    rw [Ideal.span_le]
    constructor
    · intro h G hG
      exact (witt_subspace_prop_of_mvpoly_poly_lem_240 ψ c G).1 (h G (Finset.mem_coe.1 hG))
    · intro h G hG
      exact (witt_subspace_prop_of_mvpoly_poly_lem_240 ψ c G).2 (h (Finset.mem_coe.2 hG))
  rw [key, key, hst]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_288 {R : Type} [CommRing R] (f : SharpForm 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f wittSubspaceDef_268))
    (complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (h_ideal_mem_hyp_38 : Ideal.span (complex_analytic_eq_lem_98 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I) (g e a a' : ℕ) :
    (∀ i, aeval f (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
      ∀ i, aeval f (IsMvpolyPolyPropPred68 (d₀ := d₀) (d' := d') complex_analytic_eq_lem_98 g e a a' i) = 0 := by
  have hz : ∀ E : mvpolyPolyDef_678 𝒞 d₀ d',
      aeval f (wittSubspaceDef_208 E) = 0 ↔ (aeval (wittSubspaceDef_232 f)).toRingHom E = 0 := fun E => by
    obtain ⟨U, hU, hE⟩ := witt_subspace_exists_lem_46 f h₁ h₂ h₃ E
    rw [hE, hU.mul_right_eq_zero]
    rfl
  have hrel : Ideal.span (𝒞.mvpolyPolyDef_816 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have key : ∀ c, (∀ G ∈ 𝒞.mvpolyPolyDef_816, ∀ k, aeval f (wittSubspaceDef_208
        (polyDef_26 c (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0) ↔
      ∀ G ∈ complex_analytic_eq_lem_98, ∀ k, aeval f (wittSubspaceDef_208
        (polyDef_26 c (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0 := fun c => by
    simp only [hz]
    exact witt_subspace_mem_of_mvpoly_poly_lem_128 _ c _ _ (hrel.trans h_ideal_mem_hyp_38.symm)
  constructor
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).1 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).2 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))

private theorem witt_subspace_eq_lem_1580 (ζ : SharpForm 𝒞 d₀ d' → ℤ) (E : mvpolyPolyDef_678 𝒞 d₀ d') :
    aeval (fun t => (ζ t : ℚ)) E = ((eval ζ E : ℤ) : ℚ) := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add E F hE hF => simp [hE, hF]
  | mul_X E v hE => simp [hE]

end Relations

theorem witt_subspace_iff_lem_82 : IsMvpolyPolyIdealNeZeroPred14 := by
  intro 𝒞 d₀ d' g e a a' a₀ α complex_analytic_eq_lem_98 h_ideal_mem_hyp_38
  refine ⟨fun ζ h₁ h₂ h₃ => ?_, fun p _ S _ _ x hunit => ?_⟩
  · have hcast : ∀ E : mvpolyPolyDef_678 𝒞 d₀ d',
        eval ζ E = 0 ↔ aeval (fun t => (ζ t : ℚ)) E = 0 := fun E => by
      rw [witt_subspace_eq_lem_1580, Int.cast_eq_zero]
    simp only [hcast]
    exact witt_subspace_prop_of_mvpoly_poly_lem_288 _ (isUnit_iff_ne_zero.2 (by exact_mod_cast h₁))
      (isUnit_iff_ne_zero.2 (by exact_mod_cast h₂)) (isUnit_iff_ne_zero.2 (by exact_mod_cast h₃))
      complex_analytic_eq_lem_98 h_ideal_mem_hyp_38 g e a a'
  · have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    have hu := isUnit_iff_ne_zero.mp hunit
    simp only [polyDerivProdDef, map_mul, aeval_X, WittVector.mul_coeff_zero, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, -⟩, -⟩, -⟩ := hu
    exact witt_subspace_prop_of_mvpoly_poly_lem_288 x (WittVector.isUnit_of_coeff_zero_ne_zero _ h₁)
      (WittVector.isUnit_of_coeff_zero_ne_zero _ h₂) (WittVector.isUnit_of_coeff_zero_ne_zero _ h₃)
      complex_analytic_eq_lem_98 h_ideal_mem_hyp_38 g e a a'

end Arithmetic2.AbelianHeights
