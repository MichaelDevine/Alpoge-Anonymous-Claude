import Proofs.NumberField.NumberFieldPlaceMvpoly147
import Proofs.NumberField.NumberFieldPlaceFinrank66
import Proofs.NumberField.NumberFieldFinrankRingHomLe3

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

namespace AuxNs4181

variable {R : Type} [CommRing R]

lemma aux_eq_lem_3212 (j : R) : aux_sym_4519 j (X 0) = X 0 - C j * X 1 := by
  simp [aux_sym_4519]

lemma aux_eq_lem_5879 (j : R) : aux_sym_4519 j (X 1) = X 1 := by
  simp [aux_sym_4519]

lemma aux_eq_lem_11518 (j a : R) : aux_sym_4519 j (C a) = C a := by
  simp [aux_sym_4519, algebraMap_eq]

lemma of_mvpoly_lem_217 (j : R) (p q : MvPolynomial (Fin 2) R) : aux_sym_4519 j (p + q) =
    aux_sym_4519 j p + aux_sym_4519 j q := by
  simp [aux_sym_4519]

lemma aux_lem_30641 (j : R) (p q : MvPolynomial (Fin 2) R) : aux_sym_4519 j (p * q) =
    aux_sym_4519 j p * aux_sym_4519 j q := by
  simp [aux_sym_4519]

lemma aux_sym_4309 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma eq_of_mvpoly_lem_212 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    auxDef_426 (aux_sym_4519 j G) (x + j * y) y = auxDef_426 G x y := by
  unfold auxDef_426 aux_sym_4519
  rw [aux_sym_4309]
  congr 2
  funext i
  fin_cases i <;> simp

lemma eq_of_mvpoly_lem_203 (j : R) (G : MvPolynomial (Fin 2) R) :
    auxDef_426 (aux_sym_4519 j G) 0 1 = auxDef_426 G (-j) 1 := by
  have h := eq_of_mvpoly_lem_212 j G (-j) 1
  simpa using h

lemma aux_lem_25077 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (aux_sym_4519 j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold aux_sym_4519
  exact h

lemma aux_eq_lem_16519 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (aux_sym_4519 j G) = aux_sym_4519 (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [aux_eq_lem_11518]
  | add p q hp hq => simp [of_mvpoly_lem_217, hp, hq]
  | mul_X p n hp =>
    rw [aux_lem_30641, map_mul, hp, map_mul, aux_lem_30641, map_X]
    fin_cases n <;> simp [aux_eq_lem_3212, aux_eq_lem_5879]

lemma aux_eq_lem_12159 (j : R) : aux_sym_4519 (-j) (aux_sym_4519 j (X 0)) = X 0 := by
  rw [aux_eq_lem_3212]
  simp [aux_sym_4519, algebraMap_eq]

lemma aux_eq_lem_6554 (j : R) (G : MvPolynomial (Fin 2) R) : aux_sym_4519 (-j) (aux_sym_4519 j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [aux_eq_lem_11518]
  | add p q hp hq => simp [of_mvpoly_lem_217, hp, hq]
  | mul_X p n hp =>
    rw [aux_lem_30641, aux_lem_30641, hp]
    fin_cases n
    · show p * aux_sym_4519 (-j) (aux_sym_4519 j (X 0)) = p * X 0
      rw [aux_eq_lem_12159]
    · simp [aux_eq_lem_5879]

end AuxNs4181

open AuxNs4181 in
theorem aux_lem_23338 : aux_sym_5167.AuxNs477.AuxNs4181 := by
  intro R _ j G
  exact ⟨aux_lem_25077 j G, eq_of_mvpoly_lem_212 j G, eq_of_mvpoly_lem_203 j G,
    fun S _ f => aux_eq_lem_16519 f j G, aux_eq_lem_6554 j G⟩

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def numberFieldMvpolyPolyDef_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → auxDef_426 G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, aux_sym_2211 (G.coeff i) ≤ B') →
    ∃ (h_step_54303 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_54303 ≠ 0 ∧
      u * mvpolyPolyAevalDef_5 G + w * Polynomial.derivative (mvpolyPolyAevalDef_5 G) = Polynomial.C h_step_54303 ∧
      aux_sym_2211 h_step_54303 ≤ 8 * q ^ 2 * (B' + 1)

def AuxNs1327 : Prop := AuxNs4395 → mvpolyPolyDef_28 → numberFieldPolyAlgHomDef_2 → numberFieldMvpolyPolyDef_19

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs4149

theorem coeff_finsupp_eq_of_mvpoly_lem_34 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : auxDef_426 G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [auxDef_426, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm aux_sym_8036
    have aux_sym_8921 : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply aux_sym_8036
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end AuxNs4149

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

namespace AuxNs5364

theorem aux_lem_30641 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    aux_sym_4519 j (a * b) = aux_sym_4519 j a * aux_sym_4519 j b := by
  unfold aux_sym_4519
  exact map_mul _ a b

theorem of_mvpoly_lem_342 {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    aux_sym_4519 j a ∣ aux_sym_4519 j b := by
  unfold aux_sym_4519
  exact map_dvd _ h

theorem of_mvpoly_lem_361 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (aux_sym_4519 j a) := by
  unfold aux_sym_4519
  exact h.map _

end AuxNs5364

open AuxNs5364 in
theorem aux_lem_21898 : AuxNs5364 := by
  intro hA K _ j G hG x hx
  have hinv : aux_sym_4519 j (aux_sym_4519 (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_step_14939 : aux_sym_4519 (-j) (aux_sym_4519 j G) = G := (hA K j G).2.2.2.2
  have hd : aux_sym_4519 (-j) x * aux_sym_4519 (-j) x ∣ G := by
    rw [← aux_lem_30641, ← h_step_14939]
    exact of_mvpoly_lem_342 (-j) hx
  rw [← hinv]
  exact of_mvpoly_lem_361 j (hG _ hd)

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

namespace AuxNs4395

theorem poly_coeff_eq_of_mvpoly_lem_10 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyAevalDef_5 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [mvpolyPolyAevalDef_5, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem coeff_sum_eq_of_mvpoly_lem_28 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (mvpolyPolyAevalDef_5 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [poly_coeff_eq_of_mvpoly_lem_10, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem finsupp_eq_lem_28 {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem eq_of_mvpoly_ring_hom_lem_37 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyAevalDef_5 (map f G) = (mvpolyPolyAevalDef_5 G).map f := by
  rw [mvpolyPolyAevalDef_5, mvpolyPolyAevalDef_5, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end AuxNs4395

open AuxNs4395 in
theorem aux_lem_8237 : AuxNs4395 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => eq_of_mvpoly_ring_hom_lem_37 f G⟩
  have aux_sym_8921 : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coeff_sum_eq_of_mvpoly_lem_28]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [finsupp_eq_lem_28 m (aux_sym_8921 m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := aux_sym_8921 m hm
    simp [show m 1 ≠ i by omega]

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

private lemma poly_aeval_eq_of_mvpoly_lem_15 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = mvpolyPolyAevalDef_5 G := by
  rw [mvpolyPolyAevalDef_5, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma eq_of_mvpoly_lem_118 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have aux_sym_8526 : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [aux_sym_8526, rename_id_apply]

private lemma eq_of_mvpoly_lem_136 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (mvpolyPolyAevalDef_5 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (poly_aeval_eq_of_mvpoly_lem_15 G)

private lemma coeff_eval_eq_of_poly_lem_3 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ aux_sym_8910 aux_sym_8036
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem aux_lem_29395 : mvpolyPolyDef_28 := by
  intro K _ _ q G hG hsq aux_sym_3145
  have hH := eq_of_mvpoly_lem_136 hG
  have hc : (mvpolyPolyAevalDef_5 G).coeff q ≠ 0 := by
    rw [← coeff_eval_eq_of_poly_lem_3, hH]
    rw [auxDef_426, ← eq_of_mvpoly_lem_118 G, eval_rename] at aux_sym_3145
    convert aux_sym_3145 using 3
    funext i
    fin_cases i <;> simp
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    simp [auxDef_426] at aux_sym_3145
  have hle : (mvpolyPolyAevalDef_5 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree h_step_41509).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [mvpolyPolyAevalDef_5] using h
  have aux_sym_8921 : (mvpolyPolyAevalDef_5 G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨aux_sym_8921, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have aux_sym_706 : mvpolyPolyAevalDef_5 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← aux_sym_8921, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have aux_sym_8200 : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      eq_of_mvpoly_lem_118]
  have hunit := (hsq _ ⟨_, aux_sym_8200⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [eq_of_mvpoly_lem_118] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs1327

theorem eq_of_mvpoly_ring_hom_lem_44 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : auxDef_426 (map f G) 0 1 = f (auxDef_426 G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [auxDef_426, auxDef_426, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem aux_eq_zero_lem_460 {F : Type} [Field F] [NumberField F] : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, house]

end AuxNs1327

open AuxNs1327 in
theorem aux_lem_12696 : AuxNs1327 := by
  intro hAC h_step_109 h_step_30612 F _ _ q G B' hq hG hsq aux_sym_3145 hB' h_step_36023
  obtain ⟨h_step_13919, h_step_35406⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_step_44633 : auxDef_426 (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [eq_of_mvpoly_ring_hom_lem_44]
    exact fun h => aux_sym_3145 (hinj (h.trans (map_zero _).symm))
  obtain ⟨aux_sym_8921, hsep⟩ := h_step_109 F q _ (hG.map _) hsq h_step_44633
  rw [h_step_35406] at aux_sym_8921 hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at aux_sym_8921
  refine h_step_30612 F q (mvpolyPolyAevalDef_5 G) B' hq aux_sym_8921 hsep hB' fun i => ?_
  rw [h_step_13919 i]
  split_ifs
  · exact h_step_36023 _
  · rw [aux_eq_zero_lem_460]; exact hB'

end aux_sym_5167.AuxNs477

end

noncomputable section
namespace aux_sym_5167.AuxNs477
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs1791

variable {F : Type} [Field F] [NumberField F]

theorem place_log_lem_11 (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = aux_sym_4393 y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold aux_sym_4393
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem log_eq_of_place_lem_10 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end AuxNs1791

open AuxNs1791 in
theorem aux_lem_22450 : AuxNs1791 := by
  intro h_step_20790 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [h_step_20790 F x y hy, ← place_log_lem_11 y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, log_eq_of_place_lem_10 w _ _ hy']

end aux_sym_5167.AuxNs477

end
