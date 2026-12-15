module
public import Proofs.ArtinGalois.WittSubspaceNs60MatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
open NumberField Height Real Module Polynomial IntermediateField Arithmetic2.V.EffectiveForm Corollaries.Curves

namespace CombinatoricsGraphFieldNs8

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev mvpolyPolyDef_4 (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem combinatorics_graph_eq_lem_2088 (t : K) :
    (algebraMap k⟮t⟯ K).comp (mvpolyPolyDef_4 t) = (aeval t : k[X] →ₐ[k] K).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [mvpolyPolyDef_4]

theorem inj_eq_lem_280 {t : K} (ht : Transcendental k t) : Function.Injective (mvpolyPolyDef_4 (k := k) t) := by
  intro a b hab
  have h := congrArg (algebraMap k⟮t⟯ K) hab
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, combinatorics_graph_eq_lem_2088] at h
  exact (transcendental_iff_injective.mp ht) h

theorem combinatorics_graph_eq_lem_3756 (t y : K) (G : k[X][X]) :
    aeval y (G.map (mvpolyPolyDef_4 t)) = G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  rw [aeval_def, eval₂_map, combinatorics_graph_eq_lem_2088]

theorem irred_iff_lem {t : K} (ht : Transcendental k t) (G : k[X][X]) :
    Irreducible (G.map (mvpolyPolyDef_4 t)) ↔ Irreducible (G.map (algebraMap k[X] (RatFunc k))) := by
  have h : G.map (mvpolyPolyDef_4 t) =
      mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (G.map (algebraMap k[X] (RatFunc k))) := by
    rw [mapEquiv_apply, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun g => ?_
    simp [mvpolyPolyDef_4]
  rw [h]
  exact MulEquiv.irreducible_iff (mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv).toMulEquiv

theorem finrank_nat_deg_eq_lem_4 {t y : K} (htop : k⟮t, y⟯ = ⊤) (hy : IsIntegral k⟮t⟯ y) :
    finrank k⟮t⟯ K = (minpoly k⟮t⟯ y).natDegree := by
  have h : k⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, htop]
  rw [← IntermediateField.adjoin.finrank hy, h, IntermediateField.finrank_top']

end Field

variable {K : Type} [Field K] [Algebra ℚ K]

theorem irred_prop_lem_44 {G : ℚ[X][X]} {t y : K} (hM : IsModel G t y) (hG : G.IsPrimitive) :
    Irreducible G := by
  rw [hG.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ),
    ← irred_iff_lem hM.transcendental]
  have hn : 0 < finrank ℚ⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional ℚ⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral ℚ⟮t⟯ y := IsIntegral.of_finite ℚ⟮t⟯ y
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y (G.map (mvpolyPolyDef_4 t)) = 0 := by rw [combinatorics_graph_eq_lem_3756]; exact hM.root
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ⟮t⟯ y witt_subspace_prop_of_mvpoly_poly_lem_138
  have IsPolyCoeffNatDegLePred6 : (G.map (mvpolyPolyDef_4 t)).natDegree = (minpoly ℚ⟮t⟯ y).natDegree := by
    rw [natDegree_map_eq_of_injective (inj_eq_lem_280 hM.transcendental), hM.natDegree_eq,
      finrank_nat_deg_eq_lem_4 hM.adjoin_eq hyi]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at IsPolyCoeffNatDegLePred6
    exact (minpoly.natDegree_pos hyi).ne' IsPolyCoeffNatDegLePred6.symm
  have hr1 : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, IsPolyCoeffNatDegLePred6] at h
    omega
  have hu : IsUnit r := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hr1]; rfl
  rw [hr]
  exact (irreducible_mul_isUnit hu).mpr (minpoly.irreducible hyi)

theorem finrank_nat_deg_eq_of_irred_lem_4 {G : ℚ[X][X]} {t y : K} (ht : Transcendental ℚ t) (htop : ℚ⟮t, y⟯ = ⊤)
    (hmo : G.Monic) (hG : Irreducible G) (witt_subspace_prop_of_mvpoly_poly_lem_138 : G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0) :
    G.natDegree = finrank ℚ⟮t⟯ K := by
  have hirr : Irreducible (G.map (mvpolyPolyDef_4 t)) := (irred_iff_lem ht G).mpr
    ((hmo.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hG)
  have h_eq_hyp_3056 := hmo.map (mvpolyPolyDef_4 t)
  have hr : aeval y (G.map (mvpolyPolyDef_4 t)) = 0 := by rw [combinatorics_graph_eq_lem_3756]; exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have hyi : IsIntegral ℚ⟮t⟯ y := ⟨_, h_eq_hyp_3056, by rwa [aeval_def] at hr⟩
  rw [finrank_nat_deg_eq_lem_4 htop hyi, ← minpoly.eq_of_irreducible_of_monic hirr hr h_eq_hyp_3056,
    natDegree_map_eq_of_injective (inj_eq_lem_280 ht)]

abbrev combinatoricsGraphDef_380 (c : ℚ) : ℚ[X][X] := C X + C (C c) * X

def wittSubspaceDef_454 (c : ℚ) : ℚ[X][X] →+* ℚ[X][X] := eval₂RingHom (eval₂RingHom (C.comp C) (combinatoricsGraphDef_380 c)) X

theorem combinatorics_graph_eq_lem_5164 {S : Type} [CommRing S] (f : ℚ[X] →+* S) (y : S) (c : ℚ) (P : ℚ[X][X]) :
    (wittSubspaceDef_454 c P).eval₂ f y = P.eval₂ (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
  have h : (eval₂RingHom f y).comp (wittSubspaceDef_454 c) = eval₂RingHom (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
    ext <;> simp [wittSubspaceDef_454]
  exact congrArg (fun φ : ℚ[X][X] →+* S => φ P) h

theorem combinatorics_graph_eq_lem_1946 (c u v : ℚ) (P : ℚ[X][X]) : (wittSubspaceDef_454 c P).evalEval u v = P.evalEval (u + c * v) v := by
  rw [← eval₂_evalRingHom, ← eval₂_evalRingHom, combinatorics_graph_eq_lem_5164]
  have h : eval₂RingHom ((evalRingHom u).comp C) ((evalRingHom u) X + (evalRingHom u) (C c) * v) =
      evalRingHom (u + c * v) := by
    ext <;> simp
  rw [h]

theorem combinatorics_graph_eq_lem_1454 (c : ℚ) (t y : K) (P : ℚ[X][X]) :
    (wittSubspaceDef_454 c P).eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y =
      P.eval₂ (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  rw [combinatorics_graph_eq_lem_5164]
  have h : eval₂RingHom ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom.comp C)
      ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom X + (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom (C c) * y) =
      (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext <;> simp
  rw [h]

theorem mvpoly_poly_abs_eq_lem_32 (c : ℚ) (P : ℚ[X][X]) : wittSubspaceDef_454 (-c) (wittSubspaceDef_454 c P) = P := by
  have h : (wittSubspaceDef_454 (-c)).comp (wittSubspaceDef_454 c) = RingHom.id _ := by
    ext <;> simp [wittSubspaceDef_454]
  exact congrArg (fun φ : ℚ[X][X] →+* ℚ[X][X] => φ P) h

def CombinatoricsGraphFieldNs2 (Q : ℚ[X][X]) (m : ℕ) : Prop := ∀ i j, (Q.coeff i).coeff j ≠ 0 → i + j ≤ m

namespace CombinatoricsGraphFieldNs2

theorem mono {Q : ℚ[X][X]} {m m' : ℕ} (h : CombinatoricsGraphFieldNs2 Q m) (hm : m ≤ m') : CombinatoricsGraphFieldNs2 Q m' :=
  fun i j hij => (h i j hij).trans hm

theorem mvpoly_poly_eq_lem_20 (m : ℕ) : CombinatoricsGraphFieldNs2 0 m := fun i j h => by simp at h

theorem add {Q R : ℚ[X][X]} {m : ℕ} (hQ : CombinatoricsGraphFieldNs2 Q m) (hR : CombinatoricsGraphFieldNs2 R m) : CombinatoricsGraphFieldNs2 (Q + R) m := by
  intro i j h
  rw [coeff_add, coeff_add] at h
  by_cases hq : (Q.coeff i).coeff j = 0
  · rw [hq, zero_add] at h; exact hR i j h
  · exact hQ i j hq

theorem core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) (f : ι → ℚ[X][X]) {m : ℕ} (h : ∀ a ∈ s, CombinatoricsGraphFieldNs2 (f a) m) :
    CombinatoricsGraphFieldNs2 (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_20 m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {Q R : ℚ[X][X]} {a b : ℕ} (hQ : CombinatoricsGraphFieldNs2 Q a) (hR : CombinatoricsGraphFieldNs2 R b) : CombinatoricsGraphFieldNs2 (Q * R) (a + b) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨⟨k, l⟩, artin_galois_exists_lem_838, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h1
  obtain ⟨⟨k', l'⟩, h_le_hyp_2592, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := hQ k k' (left_ne_zero_of_mul h2)
  have h4 := hR l l' (right_ne_zero_of_mul h2)
  have e1 := Finset.HasAntidiagonal.mem_antidiagonal.mp artin_galois_exists_lem_838
  have e2 := Finset.HasAntidiagonal.mem_antidiagonal.mp h_le_hyp_2592
  simp only at e1 e2 h3 h4
  omega

theorem const (q : ℚ) : CombinatoricsGraphFieldNs2 (C (C q)) 0 := by
  intro i j h
  rcases i with _ | i
  · rcases j with _ | j
    · exact le_rfl
    · simp [coeff_C] at h
  · simp at h

theorem pow {Q : ℚ[X][X]} {a : ℕ} (hQ : CombinatoricsGraphFieldNs2 Q a) (j : ℕ) : CombinatoricsGraphFieldNs2 (Q ^ j) (j * a) := by
  induction j with
  | zero => rw [pow_zero, zero_mul]; simpa using const 1
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hQ

theorem mvpoly_poly_coeff_exists_lem (i : ℕ) : CombinatoricsGraphFieldNs2 (X ^ i) i := by
  intro k j h
  by_cases hk : k = i
  · subst hk
    rcases j with _ | j
    · exact le_rfl
    · simp [coeff_X_pow, coeff_one] at h
  · simp [coeff_X_pow, hk] at h

theorem combinatoricsGraphDef_380 (c : ℚ) : CombinatoricsGraphFieldNs2 (combinatoricsGraphDef_380 c) 1 := by
  intro i j h
  rcases i with _ | _ | i
  · have : j = 1 := by
      by_contra hj
      simp [CombinatoricsGraphFieldNs8.combinatoricsGraphDef_380, coeff_X, Ne.symm hj] at h
    omega
  · have : j = 0 := by
      by_contra hj
      simp [CombinatoricsGraphFieldNs8.combinatoricsGraphDef_380, coeff_C, hj] at h
    omega
  · simp [CombinatoricsGraphFieldNs8.combinatoricsGraphDef_380] at h

theorem witt_subspace_eq_zero_lem_10 {Q : ℚ[X][X]} {m i : ℕ} (h : CombinatoricsGraphFieldNs2 Q m) (hi : m < i) : Q.coeff i = 0 := by
  ext j
  by_contra hj
  have := h i j hj
  omega

theorem nat_deg_abs_le_lem_2 {Q : ℚ[X][X]} {m : ℕ} (h : CombinatoricsGraphFieldNs2 Q m) : Q.natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => h.witt_subspace_eq_zero_lem_10 (by exact_mod_cast hi)

theorem coeff_nat_deg_abs_eq_zero_lem {Q : ℚ[X][X]} {m : ℕ} (h : CombinatoricsGraphFieldNs2 Q m) (i : ℕ) : (Q.coeff i).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    by_contra coeff_ne_zero_of_val_lem
    have := h i j coeff_ne_zero_of_val_lem
    have : m < j := by exact_mod_cast hj
    omega

end CombinatoricsGraphFieldNs2

theorem mvpoly_poly_eq_lem_1848 (c : ℚ) (p : ℚ[X]) : wittSubspaceDef_454 c (C p) = p.eval₂ (C.comp C) (combinatoricsGraphDef_380 c) := by
  simp [wittSubspaceDef_454]

theorem polynomial_rings_eq_zero_lem_316 (c : ℚ) : wittSubspaceDef_454 c X = X := by
  simp [wittSubspaceDef_454]

theorem poly_supp_coeff_mem_lem_2 (c : ℚ) (P : ℚ[X][X]) : wittSubspaceDef_454 c P = ∑ i ∈ Finset.range (P.natDegree + 1),
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), C (C ((P.coeff i).coeff j)) * combinatoricsGraphDef_380 c ^ j * X ^ i := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, mvpoly_poly_eq_lem_1848, polynomial_rings_eq_zero_lem_316, eval₂_eq_sum_range, Finset.sum_mul,
    RingHom.comp_apply]

theorem coeff_eq_zero_lem_114 {P : ℚ[X][X]} {m : ℕ} (h : CombinatoricsGraphFieldNs2 P m) (c : ℚ) : CombinatoricsGraphFieldNs2 (wittSubspaceDef_454 c P) m := by
  rw [poly_supp_coeff_mem_lem_2]
  refine CombinatoricsGraphFieldNs2.core_arithmetic_prop_lem_8 _ _ fun i _ => CombinatoricsGraphFieldNs2.core_arithmetic_prop_lem_8 _ _ fun j _ => ?_
  by_cases hq : (P.coeff i).coeff j = 0
  · rw [hq]; simpa using CombinatoricsGraphFieldNs2.mvpoly_poly_eq_lem_20 m
  · have := h i j hq
    exact (((CombinatoricsGraphFieldNs2.const _).mul ((CombinatoricsGraphFieldNs2.combinatoricsGraphDef_380 c).pow j)).mul (CombinatoricsGraphFieldNs2.mvpoly_poly_coeff_exists_lem i)).mono (by omega)

def matrixLinearDef_1402 (P : ℚ[X][X]) (D : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C ((P.coeff i).coeff (D - i)) * X ^ (D - i)

theorem coeff_eq_lem_76 (c : ℚ) (j : ℕ) : (combinatoricsGraphDef_380 c ^ j).coeff j = C (c ^ j) := by
  have h := coeff_pow_of_natDegree_le (p := combinatoricsGraphDef_380 c) (m := j) (CombinatoricsGraphFieldNs2.combinatoricsGraphDef_380 c).nat_deg_abs_le_lem_2
  rw [mul_one] at h
  rw [h]
  simp [combinatoricsGraphDef_380, coeff_C]

theorem coeff_eq_of_mvpoly_poly_lem_382 {P : ℚ[X][X]} {D : ℕ} (h : CombinatoricsGraphFieldNs2 P D) (c : ℚ) :
    (wittSubspaceDef_454 c P).coeff D = C ((matrixLinearDef_1402 P D).eval c) := by
  rw [poly_supp_coeff_mem_lem_2, finsetSum_coeff, matrixLinearDef_1402, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsetSum_coeff, Finset.sum_eq_single (D - i)]
  · by_cases hi : i ≤ D
    · rw [coeff_mul_X_pow']
      simp only [hi, ↓reduceIte]
      rw [coeff_C_mul, coeff_eq_lem_76]
      simp
    · have hq : (P.coeff i).coeff (D - i) = 0 := by
        by_contra hq
        have := h i _ hq
        omega
      simp [hq]
  · intro j _ hj
    by_cases hq : (P.coeff i).coeff j = 0
    · simp [hq]
    · have hij := h i j hq
      rw [coeff_mul_X_pow']
      simp only [show i ≤ D by omega, ↓reduceIte]
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := combinatoricsGraphDef_380 c ^ j), mul_zero]
      calc (combinatoricsGraphDef_380 c ^ j).natDegree ≤ j * 1 := ((CombinatoricsGraphFieldNs2.combinatoricsGraphDef_380 c).pow j).nat_deg_abs_le_lem_2
        _ < D - i := by omega
  · intro hj
    have hq : (P.coeff i).coeff (D - i) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
    simp [hq]

theorem nat_deg_le_lem_206 (P : ℚ[X][X]) (D : ℕ) : (matrixLinearDef_1402 P D).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

def schemesCurvesDef_684 (P : ℚ[X][X]) : ℕ := P.support.sup fun i => i + (P.coeff i).natDegree

theorem supp_mem_lem_78 (P : ℚ[X][X]) : CombinatoricsGraphFieldNs2 P (schemesCurvesDef_684 P) := by
  intro i j h
  have hi : i ∈ P.support := mem_support_iff.mpr fun h0 => h (by simp [h0])
  exact (Nat.add_le_add_left (le_natDegree_of_ne_zero h) i).trans
    (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree) hi)

theorem supp_ne_zero_lem_8 {P : ℚ[X][X]} (hP : P ≠ 0) : matrixLinearDef_1402 P (schemesCurvesDef_684 P) ≠ 0 := by
  have coeff_ne_zero_of_val_lem : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup P.support coeff_ne_zero_of_val_lem fun i => i + (P.coeff i).natDegree
  have val_fld_256 := supp_mem_lem_78 P
  have hD : schemesCurvesDef_684 P = i₀ + (P.coeff i₀).natDegree := hmax
  intro h0
  have hc := congrArg (fun p => p.coeff (schemesCurvesDef_684 P - i₀)) h0
  simp only [matrixLinearDef_1402, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · simp only [↓reduceIte] at hc
    rw [show schemesCurvesDef_684 P - i₀ = (P.coeff i₀).natDegree by omega] at hc
    exact (mem_support_iff.mp hi₀) (leadingCoeff_eq_zero.mp hc)
  · intro i _ hne'
    split_ifs with heq
    · by_contra hq
      have := val_fld_256 i _ hq
      omega
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i₀ hi₀))) h

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 (h : ℚ[X]) (h0 : h ≠ 0) (N : ℕ) (hN : h.natDegree ≤ N) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ N + 1 ∧ h.eval (c : ℚ) ≠ 0 := by
  classical
  have hcard : h.roots.toFinset.card < ((Finset.Icc 1 (N + 1)).image fun c : ℕ => (c : ℚ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    calc h.roots.toFinset.card ≤ Multiset.card h.roots := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := card_roots' h
      _ < N + 1 + 1 - 1 := by omega
  obtain ⟨x, hx, hxr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2, fun he => hxr ?_⟩
  rw [Multiset.mem_toFinset, mem_roots h0]
  exact he

def mvpolyPolyDef_60 (c : ℚ) : ℚ[X][X] ≃+* ℚ[X][X] :=
  RingEquiv.ofRingHom (wittSubspaceDef_454 c) (wittSubspaceDef_454 (-c))
    (RingHom.ext fun P => by simpa using mvpoly_poly_abs_eq_lem_32 (-c) P)
    (RingHom.ext fun P => mvpoly_poly_abs_eq_lem_32 c P)

theorem log_height_log_le_lem (a b : ℚ) (c n : ℕ) (hc : 1 ≤ c) (core_arithmetic_mem_lem_832 : c ≤ 2 * n + 1) :
    logHeight₁ (a - c * b) ≤ logHeight₁ a + logHeight₁ b + (2 * n + 1) := by
  have : NeZero c := ⟨by omega⟩
  have hw : (totalWeight ℚ : ℝ) = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]; simp
  have h1 := logHeight₁_sub_le a ((c : ℚ) * b)
  have h2 := logHeight₁_mul_le (c : ℚ) b
  rw [Rat.logHeight₁_natCast] at h2
  have h3 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < c))
  have h4 := Real.log_two_lt_d9
  have h5 : (c : ℝ) ≤ 2 * n + 1 := by exact_mod_cast core_arithmetic_mem_lem_832
  rw [hw] at h1
  linarith

theorem abs_le_lem_410 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 3 * G (2 * n + 1) ≤ G' n := by
  have hg := hG.1
  have h0 : n ≤ G^[1] n := hg.core_arithmetic_le_lem_262 1 n
  have h1 : n + 1 ≤ G^[1] n := by rw [Function.iterate_one]; exact hg.core_arithmetic_le_lem_36 n
  have h2 : 2 * n + 1 ≤ G^[2] n := by have := hg.log_le_lem_14 h0 h1; rw [two_mul, add_assoc]; exact this
  have h3 : G (2 * n + 1) ≤ G^[3] n := hg.abelian_heights_le_lem_2 h2
  have h4 : 3 ≤ G^[3] n := hg.up ((by norm_num : 3 ≤ 1000).trans (hg.core_arithmetic_le_lem_2840 n)) (by norm_num)
  exact hG.le (hg.tensor_liouville_le_lem_8 h4 h3) (by norm_num)

end CombinatoricsGraphFieldNs8

open CombinatoricsGraphFieldNs8 in
theorem combinatorics_graph_prop_of_poly_lem (G G' : ℕ → ℕ) (hG : Lift G G') (monic : IsCardLePred62 Polynomial.Monic G) :
    CombinatoricsGraphFieldNs8 G' := by
  intro n J K _ _ P x y T matrix_eq_zero_lem_168 hK h_step_hyp_43076 hM IsPolyCoeffNatDegLePred6 hprim _ hT
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have val_fld_256 := supp_mem_lem_78 P
  have h_le_hyp_13932 : schemesCurvesDef_684 P ≤ 2 * n := Finset.sup_le fun i hi => by
    have := le_natDegree_of_mem_supp i hi
    have := IsPolyCoeffNatDegLePred6.2 i
    have := IsPolyCoeffNatDegLePred6.1
    omega
  have h_lt_hyp_780 : P.natDegree ≤ schemesCurvesDef_684 P :=
    (Nat.le_add_right _ _).trans (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree)
      (natDegree_mem_support_of_nonzero hP0))
  obtain ⟨c, hc1, norm_le_lem_26, hc⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 _ (supp_ne_zero_lem_8 hP0) (2 * n)
    ((nat_deg_le_lem_206 P _).trans h_le_hyp_13932)
  set a := (matrixLinearDef_1402 P (schemesCurvesDef_684 P)).eval (c : ℚ)
  set P' := wittSubspaceDef_454 c P * C (C a⁻¹) with hP'
  have h_ne_zero_hyp_248 : CombinatoricsGraphFieldNs2 P' (schemesCurvesDef_684 P) := ((coeff_eq_zero_lem_114 val_fld_256 c).mul (CombinatoricsGraphFieldNs2.const _)).mono (by omega)
  have hcoeff : P'.coeff (schemesCurvesDef_684 P) = 1 := by
    rw [hP', coeff_mul_C, coeff_eq_of_mvpoly_poly_lem_382 val_fld_256, ← C_mul, mul_inv_cancel₀ hc, C_1]
  have log_height_abs_le_lem : P'.natDegree = schemesCurvesDef_684 P :=
    le_antisymm h_ne_zero_hyp_248.nat_deg_abs_le_lem_2 (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmonic : P'.Monic := by rw [Monic, leadingCoeff, log_height_abs_le_lem, hcoeff]
  have hirr : Irreducible P' := by
    have h1 : Irreducible (wittSubspaceDef_454 c P) :=
      (MulEquiv.irreducible_iff (mvpolyPolyDef_60 c).toMulEquiv).mpr (irred_prop_lem_44 hM hprim)
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_C.mpr (inv_ne_zero hc).isUnit))).mpr h1
  set x' := x - algebraMap ℚ K c * y with hx'
  have hx : x = x' + algebraMap ℚ K c * y := by rw [hx']; ring
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : P'.eval₂ (aeval x' : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0 := by
    rw [hP', eval₂_mul, combinatorics_graph_eq_lem_1454, ← hx, hM.root, zero_mul]
  have htop : ℚ⟮x', y⟯ = ⊤ := by
    rw [eq_top_iff, ← hM.adjoin_eq, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · rw [hx]
      exact add_mem (subset_adjoin _ _ (by simp))
        (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ (by simp)))
    · exact subset_adjoin _ _ (by simp)
  have matrix_linear_mem_lem_1702 : Transcendental ℚ x' := by
    intro halg
    obtain ⟨q, hq⟩ := hK.2 x' halg
    have h_step_hyp_47550 : IsAlgebraic ℚ y := by
      refine ⟨P'.map (evalRingHom q), (hmonic.map _).ne_zero, ?_⟩
      rw [aeval_def, eval₂_map, ← witt_subspace_prop_of_mvpoly_poly_lem_138]
      congr 1
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [← hq]
    apply hM.transcendental
    rw [hx, ← hq]
    exact (isAlgebraic_algebraMap q).add ((isAlgebraic_algebraMap (c : ℚ)).mul h_step_hyp_47550)
  have hM' : IsModel P' x' y :=
    ⟨matrix_linear_mem_lem_1702, htop, witt_subspace_prop_of_mvpoly_poly_lem_138, by have := hM.natDegree_pos; omega, finrank_nat_deg_eq_of_irred_lem_4 matrix_linear_mem_lem_1702 htop hmonic hirr witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  set T' := T.image fun z : ℚ × ℚ => (z.1 - c * z.2, z.2)
  have hcard : T'.card = T.card := by
    refine Finset.card_image_of_injective _ fun z w h => ?_
    simp only [Prod.mk.injEq] at h
    ext
    · linear_combination h.1 + (c : ℚ) * h.2
    · exact h.2
  have IsConvexMeasureExistsPred82 : IsMatrixLinearEqPred1534 P' (2 * J + (2 * n + 1)) T' := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1, h2, h3⟩ := hT z hz
    refine ⟨?_, by linarith, ?_⟩
    · have := log_height_log_le_lem z.1 z.2 c n hc1 norm_le_lem_26
      linarith
    · rw [hP', evalEval_mul, combinatorics_graph_eq_lem_1946, sub_add_cancel, h3, zero_mul]
  have h_card_hyp_132 := monic (2 * n + 1) (2 * J + (2 * n + 1)) K P' x' y T' (by positivity) hK h_step_hyp_43076 hM'
    ⟨h_ne_zero_hyp_248.nat_deg_abs_le_lem_2.trans (by omega), fun i => (h_ne_zero_hyp_248.coeff_nat_deg_abs_eq_zero_lem i).trans (by omega)⟩
    hmonic.isPrimitive hmonic IsConvexMeasureExistsPred82
  rw [hcard] at h_card_hyp_132
  have hn : (0 : ℝ) < n + 1 := by positivity
  have matrix_linear_eq_lem_5150 : exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ 3 * exp (J / (n + 1)) := by
    have hle : (2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ J / (n + 1) + 1 := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div, mul_div_assoc]
      push_cast
      rw [show (2 * (n : ℝ) + 1 + 1) / (n + 1) = 2 by field_simp; ring]
      linarith
    calc exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.mpr hle
      _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
      _ ≤ 3 * exp (J / (n + 1)) := by
        gcongr
        have := Real.exp_one_lt_d9
        linarith
  have val_fld_4290 : (3 * G (2 * n + 1) : ℝ) ≤ G' n := by exact_mod_cast abs_le_lem_410 hG n
  calc (T.card : ℝ) ≤ G (2 * n + 1) * exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) := h_card_hyp_132
    _ ≤ G (2 * n + 1) * (3 * exp (J / (n + 1))) := by gcongr
    _ = 3 * G (2 * n + 1) * exp (J / (n + 1)) := by ring
    _ ≤ G' n * exp (J / (n + 1)) := by gcongr

end Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
