module
public import Proofs.WittVector.WittIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

section h_step_4113

private theorem aeval_eq_of_mvpoly_lem_44 {ι W : Type} [CommRing W] (T : ι → Prop)
    [DecidablePred T] (n : ι) (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (mvpoly_aux_3 T n E) = f n ^ (E.support.sup (sumDef_235 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (sumDef_235 T)
  conv_rhs => rw [E.as_sum]
  simp only [mvpoly_aux_3, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumDef_235 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have aux_sym_8200 : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ sumDef_235 T m := by
    simp only [Finsupp.prod, sumDef_235, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [aux_sym_8200]
  have hD : f n ^ D = f n ^ (D - sumDef_235 T m) * f n ^ sumDef_235 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ sumDef_235 T m * u ^ sumDef_235 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - sumDef_235 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def auxDef_2737 {R : Type} [CommRing R] (f : AuxNs1303 𝒞 d₀ d' → R)
    (t : AuxNs1303 𝒞 d₀ d') : R :=
  if aux_sym_8554 true t then f t * Ring.inverse (f (den true))
  else if aux_sym_8554 false t then f t * Ring.inverse (f (den false))
  else if aux_sym_4458 t then f t * Ring.inverse (f auxDef_3142) else f t

private theorem aeval_eq_lem_35 {R : Type} [CommRing R] (f : AuxNs1303 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f auxDef_3142))
    (E : mvpolyDef_152 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval f (auxDef_2382 E) = U * aeval (auxDef_2737 f) E := by
  classical
  unfold auxDef_2382
  rw [aeval_eq_of_mvpoly_lem_44 _ _ f _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_eq_of_mvpoly_lem_44 _ _ _ (Ring.inverse (f (den false))) (by
    simpa [aux_sym_8554, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_eq_of_mvpoly_lem_44 _ _ _ (Ring.inverse (f auxDef_3142)) (by
    simpa [aux_sym_8554, auxDef_3142] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [aux_sym_8554, den]
  have e₂ : ¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true auxDef_3142 := by
    simp [aux_sym_8554, auxDef_3142]
  have e₃ : ¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false auxDef_3142 := by
    simp [aux_sym_8554, auxDef_3142]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg₂ (· * ·) rfl ?_⟩
  congr 2
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [auxDef_2737, aux_sym_8554, aux_sym_4458, den, auxDef_3142]

end h_step_4113

section Relations

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem poly_eq_lem_173 (c : Bool) :
    (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (auxDef_8348 c k) : mvpolyDef_152 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [polySumDef_4, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem aeval_of_mvpoly_lem_27 {R : Type} [CommRing R] (ψ : mvpolyDef_152 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G).map ψ =
      aeval (fun v => (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG]

private theorem ideal_comap_iff_of_mvpoly_lem {R : Type} [CommRing R] (ψ : mvpolyDef_152 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (∀ k, ψ (polyDef_49 c (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      G ∈ Ideal.comap (aeval fun v => (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
        (Ideal.span {(polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := by
  have hc := poly_eq_lem_173 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd
    (hc.1.map ψ), ← aeval_of_mvpoly_lem_27, ← Polynomial.map_modByMonic ψ hc.1]
  set r := aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G %ₘ polySumDef_4 c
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

private theorem aeval_iff_of_mvpoly_ideal_lem_5 {R : Type} [CommRing R] (ψ : mvpolyDef_152 𝒞 d₀ d' →+* R)
    (c : Bool) (s t : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hst : Ideal.span (s : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = Ideal.span (t : Set _)) :
    (∀ G ∈ s, ∀ k, ψ (polyDef_49 c (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      ∀ G ∈ t, ∀ k,
        ψ (polyDef_49 c (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0 := by
  have key : ∀ u : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ),
      (∀ G ∈ u, ∀ k,
        ψ (polyDef_49 c (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      Ideal.span (u : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
        Ideal.comap (aeval fun v => (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
          (Ideal.span {(polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := fun u => by
    rw [Ideal.span_le]
    constructor
    · intro h G hG
      exact (ideal_comap_iff_of_mvpoly_lem ψ c G).1 (h G (Finset.mem_coe.1 hG))
    · intro h G hG
      exact (ideal_comap_iff_of_mvpoly_lem ψ c G).2 (h (Finset.mem_coe.2 hG))
  rw [key, key, hst]

private theorem aeval_iff_of_mvpoly_ideal_lem_4 {R : Type} [CommRing R] (f : AuxNs1303 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f auxDef_3142))
    (aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (h_step_27057 : Ideal.span (aux_sym_1281 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I) (g e a a' : ℕ) :
    (∀ i, aeval f (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
      ∀ i, aeval f (mvpolyFinsetDef_6 (d₀ := d₀) (d' := d') aux_sym_1281 g e a a' i) = 0 := by
  have hz : ∀ E : mvpolyDef_152 𝒞 d₀ d',
      aeval f (auxDef_2382 E) = 0 ↔ (aeval (auxDef_2737 f)).toRingHom E = 0 := fun E => by
    obtain ⟨U, hU, hE⟩ := aeval_eq_lem_35 f h₁ h₂ h₃ E
    rw [hE, hU.mul_right_eq_zero]
    rfl
  have hrel : Ideal.span (𝒞.mvpolyFinsetDef_9 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have key : ∀ c, (∀ G ∈ 𝒞.mvpolyFinsetDef_9, ∀ k, aeval f (auxDef_2382
        (polyDef_49 c (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0) ↔
      ∀ G ∈ aux_sym_1281, ∀ k, aeval f (auxDef_2382
        (polyDef_49 c (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0 := fun c => by
    simp only [hz]
    exact aeval_iff_of_mvpoly_ideal_lem_5 _ c _ _ (hrel.trans h_step_27057.symm)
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

private theorem aux_sym_5101 (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) (E : mvpolyDef_152 𝒞 d₀ d') :
    aeval (fun t => (ζ t : ℚ)) E = ((eval ζ E : ℤ) : ℚ) := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add E F hE hF => simp [hE, hF]
  | mul_X E v hE => simp [hE]

end Relations

theorem aux_lem_17708 : mvpolyIdealPrimeDef_13 := by
  intro 𝒞 d₀ d' g e a a' a₀ α aux_sym_1281 h_step_27057
  refine ⟨fun ζ h₁ h₂ h₃ => ?_, fun p _ S _ _ x hunit => ?_⟩
  · have hcast : ∀ E : mvpolyDef_152 𝒞 d₀ d',
        eval ζ E = 0 ↔ aeval (fun t => (ζ t : ℚ)) E = 0 := fun E => by
      rw [aux_sym_5101, Int.cast_eq_zero]
    simp only [hcast]
    exact aeval_iff_of_mvpoly_ideal_lem_4 _ (isUnit_iff_ne_zero.2 (by exact_mod_cast h₁))
      (isUnit_iff_ne_zero.2 (by exact_mod_cast h₂)) (isUnit_iff_ne_zero.2 (by exact_mod_cast h₃))
      aux_sym_1281 h_step_27057 g e a a'
  · have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    have hu := isUnit_iff_ne_zero.mp hunit
    simp only [polyAevalProdDef, map_mul, aeval_X, WittVector.mul_coeff_zero, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, -⟩, -⟩, -⟩ := hu
    exact aeval_iff_of_mvpoly_ideal_lem_4 x (WittVector.isUnit_of_coeff_zero_ne_zero _ h₁)
      (WittVector.isUnit_of_coeff_zero_ne_zero _ h₂) (WittVector.isUnit_of_coeff_zero_ne_zero _ h₃)
      aux_sym_1281 h_step_27057 g e a a'

end aux_sym_5167.aux_sym_6953
