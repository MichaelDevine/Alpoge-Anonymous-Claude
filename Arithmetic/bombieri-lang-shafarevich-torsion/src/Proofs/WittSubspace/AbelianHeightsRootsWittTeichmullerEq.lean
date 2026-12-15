module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section h_step_hyp_46496

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_teichmuller_eq_of_prime_lem_10 (t : WittVector p S) :
    t = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => t.coeff (n + 1)) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n),
        WittVector.verschiebung_coeff_succ]
      simp
  · intro n
    rcases n with _ | n
    · right; simp
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem witt_coeff_eq_of_prime_lem_10 (t z : WittVector p S) :
    (t + WittVector.verschiebung z).coeff 1 = t.coeff 1 + z.coeff 0 := by
  have h : t + WittVector.verschiebung z = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung ((WittVector.mk p fun n => t.coeff (n + 1)) + z) := by
    conv_lhs => rw [witt_teichmuller_eq_of_prime_lem_10 t]
    rw [map_add, add_assoc]
  rw [h, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ one_pos, WittVector.verschiebung_coeff_succ,
      WittVector.add_coeff_zero]
    simp
  · intro n
    rcases n with _ | n
    · right; exact WittVector.verschiebung_coeff_zero _
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem witt_coeff_eq_of_poly_lem (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 0 = (h.map WittVector.constantCoeff).eval (t.coeff 0) := by
  rw [Polynomial.eval_map, ← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  change WittVector.constantCoeff (h.eval₂ (RingHom.id _) t) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

private theorem coeff_eq_of_witt_poly_lem (h : Polynomial (WittVector p S)) {t t' : WittVector p S}
    (ht : t.coeff 0 = t'.coeff 0) : (h.eval t).coeff 0 = (h.eval t').coeff 0 := by
  rw [witt_coeff_eq_of_poly_lem, witt_coeff_eq_of_poly_lem, ht]

private theorem witt_teichmuller_poly_eq_lem_8 [CharP S p] (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 1 = (h.eval (WittVector.teichmuller p (t.coeff 0))).coeff 1 +
      ((Polynomial.derivative h).eval t).coeff 0 ^ p * t.coeff 1 := by
  set u := WittVector.teichmuller p (t.coeff 0)
  set s : WittVector p S := WittVector.mk p fun n => t.coeff (n + 1) with hs
  have ht : t = u + WittVector.verschiebung s := witt_teichmuller_eq_of_prime_lem_10 t
  have hu0 : u.coeff 0 = t.coeff 0 := WittVector.teichmuller_coeff_zero _ _
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion h u (WittVector.verschiebung s)
  have hsq : k * WittVector.verschiebung s ^ 2 = WittVector.verschiebung
      (WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    have h1 : WittVector.verschiebung s * WittVector.verschiebung s =
        WittVector.verschiebung (WittVector.verschiebung (WittVector.frobenius (s * s))) := by
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
        WittVector.verschiebung_frobenius, mul_assoc]
    rw [sq, h1, WittVector.verschiebung_mul_frobenius]
    exact mul_comm _ _
  have matrixLinearDef_1242 : (Polynomial.derivative h).eval u * WittVector.verschiebung s =
      WittVector.verschiebung (s * WittVector.frobenius ((Polynomial.derivative h).eval u)) := by
    rw [WittVector.verschiebung_mul_frobenius, mul_comm]
  have hsum : h.eval t = h.eval u + WittVector.verschiebung
      (s * WittVector.frobenius ((Polynomial.derivative h).eval u) +
        WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    conv_lhs => rw [ht]
    rw [hk, matrixLinearDef_1242, hsq, map_add, add_assoc]
  have hd : ((Polynomial.derivative h).eval u).coeff 0 =
      ((Polynomial.derivative h).eval t).coeff 0 := coeff_eq_of_witt_poly_lem _ hu0
  rw [hsum, witt_coeff_eq_of_prime_lem_10, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.verschiebung_coeff_zero, zero_mul, add_zero,
    WittVector.coeff_frobenius_charP, hd]
  simp [hs, mul_comm]

end h_step_hyp_46496

section h_step_hyp_62344

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_456 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) (hT : ∀ i ∈ s, ¬ T i) : combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E = E := by
  have h_ne_zero_hyp_400 : ↑E.vars ⊆ s := mem_supported.mp hE
  have hpd : ∀ m ∈ E.support, mvpolyPolyDef_1424 T m = 0 := by
    intro m hm
    unfold mvpolyPolyDef_1424 Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ T i := hT i (h_ne_zero_hyp_400 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
    simp [this]
  have hsup : E.support.sup (mvpolyPolyDef_1424 T) = 0 := by
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hpd m hm).le)
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94
  conv_rhs => rw [← E.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, hpd m hm]
  simp

private theorem supp_mem_of_mvpoly_poly_lem_32 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) : combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E ∈ supported ℤ (insert n s) := by
  have h_ne_zero_hyp_400 : ↑E.vars ⊆ s := mem_supported.mp hE
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_add_single]
  refine Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ ((X_mem_supported).mpr (Set.mem_insert _ _)) _)
  refine supported_mono (Set.subset_insert _ _) (mem_supported.mpr ?_)
  rw [vars_monomial (mem_support_iff.mp hm)]
  intro i hi
  exact h_ne_zero_hyp_400 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)

private theorem witt_subspace_eq_lem_1134 {R : Type} [CommRing R] (x : ι → R) (u : R) (hu : IsUnit u)
    (m : ι →₀ ℕ) :
    m.prod (fun i k => x i ^ k) =
      m.prod (fun i k => (if T i then x i * Ring.inverse u else x i) ^ k) *
        u ^ mvpolyPolyDef_1424 T m := by
  unfold mvpolyPolyDef_1424 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : T i
  · simp only [hi, ite_true]
    rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  · simp [hi]

private theorem supp_eq_of_mvpoly_poly_lem_2 {R : Type} [CommRing R] (x : ι → R) {n : ι} (hu : IsUnit (x n))
    (E : MvPolynomial ι ℤ) :
    aeval x (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) = x n ^ (E.support.sup (mvpolyPolyDef_1424 T)) *
      aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  have hE : aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E =
      ∑ m ∈ E.support, aeval (fun i => if T i then x i * Ring.inverse (x n) else x i)
        (monomial m (E.coeff m)) := by
    conv_lhs => rw [← E.support_sum_monomial_coeff]
    rw [map_sum]
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : mvpolyPolyDef_1424 T m ≤ E.support.sup (mvpolyPolyDef_1424 T) := Finset.le_sup hm
  rw [monomial_add_single, map_mul, map_pow, aeval_X, aeval_monomial, aeval_monomial,
    witt_subspace_eq_lem_1134 T x (x n) hu m]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

end h_step_hyp_62344

section CoreArithmeticNs288

variable {𝒞 : Cone} {d₀ d' : ℕ}

open SharpForm

private theorem witt_subspace_eq_lem_2388 {c c' : Bool} {t : SharpForm 𝒞 d₀ d'} (h : absDef_458 c t)
    (h' : absDef_458 c' t) : c = c' := by
  rcases t with ⟨c₁, _ | _⟩ | _ <;> simp_all [absDef_458]

private theorem witt_subspace_not_lem_18 {c : Bool} {t : SharpForm 𝒞 d₀ d'} (h : absDef_458 c t) :
    ¬ absDef_244 t := by
  rcases t with ⟨c₁, _ | _⟩ | (_ | _) | _ <;> simp_all [absDef_458, absDef_244]

private theorem witt_subspace_not_lem_4 (c c' : Bool) :
    ¬ absDef_458 c (den c' : SharpForm 𝒞 d₀ d') := by
  simp [absDef_458, den]

private theorem witt_subspace_prop_lem_532 (c : Bool) : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem witt_subspace_prop_lem_800 (c : Bool) :
    (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree ≤ d' :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_X_pow_le _) (Polynomial.degree_sum_fin_lt _).le)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_subspace_eq_of_supp_abs_lem (c : Bool) {E : mvpolyPolyDef_678 𝒞 d₀ d'}
    (hE : E ∈ supported ℤ {t | absDef_458 c t}) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (hu : IsUnit (x (den c))) : ∃ N : ℕ, aeval x (wittSubspaceDef_208 E) = x (den c) ^ N * wittDef_36 x E := by
  have h_ne_zero_hyp_400 : (E.vars : Set (SharpForm 𝒞 d₀ d')) ⊆ {t | absDef_458 c t} :=
    mem_supported.mp hE
  have h_step_hyp_10702 : combinatorics_graph_prop_of_mvpoly_poly_lem_94 absDef_244 wittSubspaceDef_268 E = E :=
    witt_subspace_eq_of_mvpoly_poly_lem_456 _ hE fun i hi => witt_subspace_not_lem_18 hi
  have zmodDef_48 : aeval (fun i => if absDef_458 c i then x i * Ring.inverse (x (den c)) else x i) E =
      wittDef_36 x E := by
    rw [wittDef_36, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
    apply eval₂_congr
    intro i m hi hm
    have hci : absDef_458 c i :=
      h_ne_zero_hyp_400 ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩)
    cases c
    · have hnt : ¬ absDef_458 true i := fun h => absurd (witt_subspace_eq_lem_2388 hci h) (by decide)
      simp [wittDef_106, hci, hnt]
    · simp [wittDef_106, hci]
  unfold wittSubspaceDef_208
  rw [h_step_hyp_10702]
  cases c
  · have hmem := supp_mem_of_mvpoly_poly_lem_32 (absDef_458 false) (n := den false) hE
    rw [witt_subspace_eq_of_mvpoly_poly_lem_456 (absDef_458 true) hmem, supp_eq_of_mvpoly_poly_lem_2 _ x hu]
    · exact ⟨_, by rw [zmodDef_48]⟩
    · rintro i (rfl | hi)
      · exact witt_subspace_not_lem_4 _ _
      · exact fun h => absurd (witt_subspace_eq_lem_2388 hi h) (by decide)
  · rw [witt_subspace_eq_of_mvpoly_poly_lem_456 (absDef_458 false) hE, supp_eq_of_mvpoly_poly_lem_2 _ x hu]
    · exact ⟨_, by rw [zmodDef_48]⟩
    · exact fun i hi h => absurd (witt_subspace_eq_lem_2388 hi h) (by decide)

private theorem witt_subspace_prop_lem_720 (g : ℕ) (c : Bool) (k : Fin d') :
    absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) ∈
      supported ℤ {t : SharpForm 𝒞 d₀ d' | absDef_458 c t} := by
  set B := supported ℤ {t : SharpForm 𝒞 d₀ d' | absDef_458 c t}
  have hX : ∀ t : SharpForm 𝒞 d₀ d', absDef_458 c t → (X t : mvpolyPolyDef_678 𝒞 d₀ d') ∈ B :=
    fun t ht => X_mem_supported.mpr ht
  let polynomial_rings_eq_of_matrix_lem_166 : Polynomial B := Polynomial.X ^ d₀ + ∑ k : Fin d₀,
    Polynomial.C ⟨X (coeffFinrankDef c k), hX _ (by simp [absDef_458, coeffFinrankDef])⟩ *
      Polynomial.X ^ (k : ℕ)
  let mc' : Polynomial B := Polynomial.X ^ d' + ∑ k : Fin d',
    Polynomial.C ⟨X (wittSubspaceDef_634 c k), hX _ (by simp [absDef_458, wittSubspaceDef_634])⟩ *
      Polynomial.X ^ (k : ℕ)
  let combinatorics_graph_eq_lem_5482 : Polynomial B := ∑ k : Fin d',
    Polynomial.C ⟨X (wittSubspaceDef_216 c k), hX _ (by simp [absDef_458, wittSubspaceDef_216])⟩ *
      Polynomial.X ^ (k : ℕ)
  have matrix_eq_lem_588 : polynomial_rings_eq_of_matrix_lem_166.map (algebraMap B (mvpolyPolyDef_678 𝒞 d₀ d')) = polySumDef_8 c := by
    simp [polynomial_rings_eq_of_matrix_lem_166, polySumDef_8, Polynomial.map_sum]
  have h_step_hyp_48596 : mc'.map (algebraMap B (mvpolyPolyDef_678 𝒞 d₀ d')) = polySumDef c := by
    simp [mc', polySumDef, Polynomial.map_sum]
  have hpe : combinatorics_graph_eq_lem_5482.map (algebraMap B (mvpolyPolyDef_678 𝒞 d₀ d')) = polyDef_12 c := by
    simp [combinatorics_graph_eq_lem_5482, polyDef_12, polySumDef_16, Polynomial.map_sum]
  have h_step_hyp_18768 : mc'.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have heq : absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) =
      (((polynomial_rings_eq_of_matrix_lem_166.comp combinatorics_graph_eq_lem_5482) %ₘ mc').map (algebraMap B (mvpolyPolyDef_678 𝒞 d₀ d'))).coeff k := by
    rw [Polynomial.map_modByMonic _ h_step_hyp_18768, Polynomial.map_comp, matrix_eq_lem_588, h_step_hyp_48596, hpe]
    rfl
  rw [heq, Polynomial.coeff_map]
  exact SetLike.coe_mem _

end CoreArithmeticNs288

section Roots

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open SharpForm Polynomial

private theorem witt_subspace_prop_lem_480 {g : ℕ} {c : Bool}
    {x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S}
    (h_mem_hyp_1784 : ∀ i, aeval x (wittSubspaceDef_208 (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit (x (den c))) {ρ : WittVector p S}
    (hρ : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval ρ = 0) :
    ((polySumDef_8 c).map (wittDef_36 x)).eval (((polyDef_12 c).map (wittDef_36 x)).eval ρ) = 0 := by
  have hk : ∀ k : Fin d',
      wittDef_36 x (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k)) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := witt_subspace_eq_of_supp_abs_lem c (witt_subspace_prop_lem_720 g c k) x hu
    have h := h_mem_hyp_1784 (Sum.inl k)
    rw [hN] at h
    exact (hu.pow N).mul_right_eq_zero.mp h
  have h_step_hyp_18768 := witt_subspace_prop_lem_532 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hr : ((polySumDef_8 c).comp (polyDef_12 c) %ₘ polySumDef c).map (wittDef_36 x) = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact hk ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ h_step_hyp_18768)
        ((witt_subspace_prop_lem_800 c).trans (by exact_mod_cast not_lt.mp hn))
  rw [map_modByMonic _ h_step_hyp_18768, modByMonic_eq_zero_iff_dvd (h_step_hyp_18768.map _)] at hr
  obtain ⟨q, hq⟩ := hr
  have h := congrArg (eval ρ) hq
  rwa [Polynomial.eval_mul, hρ, zero_mul, Polynomial.map_comp, Polynomial.eval_comp] at h

end Roots

section Evaluation

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

private theorem combinatorics_graph_eq_of_supp_zmod_lem_2 (y y' : ArtinGaloisNs1088 p ι S) (F : CoreArithmeticNs16 K dep)
    (h : ∀ m ∈ F.support, ∀ v ∈ m.support, (y v.1.1).coeff v.1.2 = (y' v.1.1).coeff v.1.2) :
    ev K dep y F = ev K dep y' F := by
  change aeval _ F = aeval _ F
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i m hi hm
  exact h m (mem_support_iff.mpr hm) i hi

end Evaluation

open SharpForm in
public theorem witt_subspace_eq_lem_1164 : IsWittPrimeEqPred := by
  intro 𝒞 d₀ d' g e a b a₀ c p _ P hP S _ _ x ρ ρ' h_mem_hyp_1784 hu hρ h_le_hyp_10960 h0
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  have hu' : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  have h_step_hyp_44052 : (((polyDef_12 c).map (wittDef_36 x)).eval ρ).coeff 0 =
      (((polyDef_12 c).map (wittDef_36 x)).eval ρ').coeff 0 := coeff_eq_of_witt_poly_lem _ h0
  have hD : (((Polynomial.derivative (polySumDef_8 c)).map (wittDef_36 x)).eval
      (((polyDef_12 c).map (wittDef_36 x)).eval ρ)).coeff 0 =
      (((Polynomial.derivative (polySumDef_8 c)).map (wittDef_36 x)).eval
        (((polyDef_12 c).map (wittDef_36 x)).eval ρ')).coeff 0 := coeff_eq_of_witt_poly_lem _ h_step_hyp_44052
  have hy0 : ∀ v, (wittDef_32 c x ρ v).coeff 0 = (wittDef_32 c x ρ' v).coeff 0 :=
    fun v => coeff_eq_of_witt_poly_lem _ h0
  have hB0 : ∀ f, (((polyDef_36 c f).map (wittDef_36 x)).eval ρ).coeff 0 =
      (((polyDef_36 c f).map (wittDef_36 x)).eval ρ').coeff 0 := fun f => coeff_eq_of_witt_poly_lem _ h0
  have h_step_hyp_19782 : (∀ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (wittDef_32 c x ρ) (P f) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (wittDef_32 c x ρ') (P f)) →
      coreArithmeticDef_1616 g a b a₀ c P x ρ = coreArithmeticDef_1616 g a b a₀ c P x ρ' := by
    intro matrix_linear_eq_of_mvpoly_poly_lem_12
    simp only [coreArithmeticDef_1616, hD, hB0, matrix_linear_eq_of_mvpoly_poly_lem_12, hy0]
  by_cases hD0 : (((Polynomial.derivative (polySumDef_8 c)).map (wittDef_36 x)).eval
      (((polyDef_12 c).map (wittDef_36 x)).eval ρ)).coeff 0 = 0
  · by_cases hg : g = 0
    · refine h_step_hyp_19782 fun f => combinatorics_graph_eq_of_supp_zmod_lem_2 _ _ _ fun m hm v core_arithmetic_eq_lem_15176 => ?_
      have hw : Finsupp.weight (fun v : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 𝒞.depth => v.1.2) m = 0 :=
        Nat.eq_zero_of_le_zero ((le_weightedTotalDegree _ hm).trans (hg ▸ (hP.1 f).2.2))
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hw
      have h_cont_hyp_126 : m v ≠ 0 := Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176
      have h_step_hyp_33556 : v.1.2 = 0 := by
        have := hw v core_arithmetic_eq_lem_15176
        simp only [smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left h_cont_hyp_126
      rw [h_step_hyp_33556]
      exact hy0 _
    · by_cases ha : a = 0
      · simp only [coreArithmeticDef_1616, ha, hy0, mul_zero, pow_zero, zero_mul, Nat.sub_zero]
      · have h_ne_zero_hyp_926 : p * g * a ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hg) ha
        simp only [coreArithmeticDef_1616, ← hD, hD0, zero_pow h_ne_zero_hyp_926, zero_mul]
  · have hC := witt_subspace_prop_lem_480 h_mem_hyp_1784 hu' hρ
    have hC' := witt_subspace_prop_lem_480 h_mem_hyp_1784 hu' h_le_hyp_10960
    have e1 := witt_teichmuller_poly_eq_lem_8 ((polySumDef_8 c).map (wittDef_36 x))
      (((polyDef_12 c).map (wittDef_36 x)).eval ρ)
    have e2 := witt_teichmuller_poly_eq_lem_8 ((polySumDef_8 c).map (wittDef_36 x))
      (((polyDef_12 c).map (wittDef_36 x)).eval ρ')
    rw [hC, Polynomial.derivative_map] at e1
    rw [hC', Polynomial.derivative_map, ← h_step_hyp_44052, ← hD] at e2
    have h_coeff_eq_hyp_2 : (((polyDef_12 c).map (wittDef_36 x)).eval ρ).coeff 1 =
        (((polyDef_12 c).map (wittDef_36 x)).eval ρ').coeff 1 := by
      refine mul_left_cancel₀ (pow_ne_zero p hD0) ?_
      rw [WittVector.zero_coeff] at e1 e2
      linear_combination e2 - e1
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (a' : 𝒞.θ) (r : WittVector p S), wittDef_32 c x r (Sum.inl a') =
        (∑ k : Fin d₀, Polynomial.C (wittDef_36 x (X (wittSubspaceDef_644 c a' k))) * Polynomial.X ^ (k : ℕ)).eval
          (((polyDef_12 c).map (wittDef_36 x)).eval r) := by
      intro a' r
      simp [wittDef_32, mvpolyPolyDef_974, polySumDef_4, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine h_step_hyp_19782 fun f => combinatorics_graph_eq_of_supp_zmod_lem_2 _ _ _ fun m _ v _ => ?_
    obtain ⟨⟨l, n⟩, hn⟩ := v
    rcases l with a' | j
    · change n < 2 at hn
      interval_cases n
      · exact hy0 _
      · change (wittDef_32 c x ρ (Sum.inl a')).coeff 1 = (wittDef_32 c x ρ' (Sum.inl a')).coeff 1
        rw [polynomial_rings_le_of_mvpoly_poly_lem_152, polynomial_rings_le_of_mvpoly_poly_lem_152]
        conv_lhs => rw [witt_teichmuller_poly_eq_lem_8]
        conv_rhs => rw [witt_teichmuller_poly_eq_lem_8]
        rw [← h_step_hyp_44052, h_coeff_eq_hyp_2, coeff_eq_of_witt_poly_lem (Polynomial.derivative _) h_step_hyp_44052]
    · change n < 1 at hn
      obtain rfl : n = 0 := by omega
      exact hy0 _

end Arithmetic2.AbelianHeights
