import Proofs.ArtinGalois.KExistsPoly
import Proofs.PolynomialRings.QMvpolyPolyCard
import Proofs.MatrixLinear.XSuppSumMem
import Proofs.ArtinGalois.ArtinGaloisNs1714MatrixLinearStruct10

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.K
open MvPolynomial Finset MatrixLinearNs2372 MatrixLinearNs2372.CurveReduction ArtinGaloisNs2896.MatrixLinearNs1980
open CoreArithmeticNs1418 (ContainsSpecialLinear E)
open OptimalSubvarieties (complexAnalyticDef_96)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106)
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

variable {κ σ ι L : Type} [Field L] [CharZero L]

theorem ideal_mem_lem_216 {v : σ → L} {P : MvPolynomial σ ℤ} (h0 : P ≠ 0) (h : aeval v P = 0) : ¬ AlgebraicIndependent ℚ v :=
  fun u => h0 ((u.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P h)

theorem artin_galois_prop_of_mvpoly_poly_lem_122 {v : σ → L} {w : σ → ℂ} (h : ∀ f : MvPolynomial σ ℤ, aeval v f = 0 → aeval w f = 0)
    (u : AlgebraicIndependent ℚ w) : AlgebraicIndependent ℚ v :=
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  (algebraicIndependent_iff.2 fun f a => by_contra fun b => ideal_mem_lem_216 b (h f a) u).extendScalars ℚ

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {R : ℕ} (h : 1 ≤ R) (i j : σ) : MatrixLinearNs1270 (X i - X j) R (2 ^ R) :=
  ((MatrixLinearNs1270.X _).core_arithmetic_prop_lem_12 (MatrixLinearNs1270.X _)).mono h (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))

theorem card_le_lem_1146 [Fintype σ] {v : σ → L} (h : AlgebraicIndependent ℚ v) : Fintype.card σ ≤ mvpolyPolyIdealDef_142 ℚ v := card_le_lem_658 v id h

theorem IsAbelianHeightsLePred24 [Algebra ℂ L] [Fintype κ] {S : κ → ℂ} {R : ℕ} (hR : 1 ≤ R) {I : Finset κ}
    (core_arithmetic_le_lem_2850 : AlgebraicIndependent ℚ fun l : I => S l) {y : κ → L}
    (t : CoreArithmeticNs1748 R (Sum.elim (fun l : I => S l) S) (Sum.elim (fun l : I => algebraMap ℂ L (S l)) y)) (h : mvpolyPolyIdealDef_142 ℚ y ≤ I.card)
    (i : κ) : y i = algebraMap ℂ L (S i) := by
  have d : ¬ AlgebraicIndependent ℚ fun o : Option I => o.elim (y i) fun l => algebraMap ℂ L (S l) := fun u => by
    have := (card_le_lem_1146 u).trans ((ArtinGaloisNs1714.R.artin_galois_le_lem_2768 (g := y) (by
      rintro (_ | l)
      · exact artin_galois_le_lem_2944 _ ⟨i, rfl⟩
      · have := t.2 _ (matrix_linear_prop_of_mvpoly_poly_lem_16 hR (.inr l.1) (.inl l)) (by simp)
        rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at this
        exact artin_galois_le_lem_2944 _ ⟨l, this⟩)).trans h)
    rw [Fintype.card_option, Fintype.card_coe] at this
    omega
  rw [algebraicIndependent_iff, not_forall] at d
  obtain ⟨G, g⟩ := d
  obtain ⟨g1, g2⟩ := Classical.not_imp.1 g
  have e : (algebraMap ℂ L).comp (aeval fun l : I => S l : _ →ₐ[ℚ] ℂ).toRingHom =
      (aeval fun l : I => algebraMap ℂ L (S l) : _ →ₐ[ℚ] L).toRingHom :=
    ringHom_ext' (Subsingleton.elim _ _) fun l => by simp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1084, ← e, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at g1
  have al : IsAlgebraic ℂ (y i) := ⟨_, (Polynomial.map_ne_zero_iff (algebraicIndependent_iff_injective_aeval.1 core_arithmetic_le_lem_2850)).2
    ((map_ne_zero_iff _ (optionEquivLeft ℚ I).injective).2 g2), g1⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible al.isIntegral))
  have := t.1 (X (.inr i) - C c) (by rw [map_sub, aeval_X, aeval_C, hc, Sum.elim_inr, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
  exact hc.symm.trans (congrArg _ this.symm)

theorem mvpoly_poly_eq_zero_lem_14 (cut : CoreArithmeticNs1418.Q.MvpolyPolyCardStruct40) [Fintype κ] (S : κ → ℂ) {R : ℕ} (hR : ContainsSpecialLinear R) (hκ : Fintype.card κ ≤ R)
    (h : ∀ (L : Type) [Field L] [CharZero L] [Algebra ℂ L] (y : κ → L), CoreArithmeticNs1748 R S y → mvpolyPolyIdealDef_142 ℚ y ≤ mvpolyPolyIdealDef_142 ℚ S) :
    ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, MatrixLinearNs1270 f (E 5 (E 2 R)) (2 ^ E 5 (E 2 R)) ∧ aeval S f = 0) ∧
      ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0 := by
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := ArtinGaloisNs1714.R.MatrixLinearStruct10 (k := ℚ) S
  exact cut κ I S Subtype.val (E 2 R) (hR.E 2) (hκ.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 2 R)) core_arithmetic_le_lem_2850 fun i => by
    obtain ⟨f, f1, f2, k, linear_recurrence_eq_lem_228⟩ := val_exists_of_poly_lem hR ((Fintype.card_subtype_le _).trans hκ) hκ (a := fun l : I => S l) (b := S)
      (j := i) fun L _ _ y t =>
        have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
        IsAbelianHeightsLePred24 (le_trans (by norm_num) hR) core_arithmetic_le_lem_2850 t ((h L y (t.comp le_rfl .inr)).trans core_arithmetic_le_lem_4728.ge) i
    refine ⟨f, fun e => linear_recurrence_eq_lem_228 (by rw [e, map_zero, Polynomial.coeff_zero, map_zero]), f1, ?_⟩
    rw [← f2]
    exact congrArg (aeval · f) (_root_.funext fun o => by cases o <;> rfl)

theorem core_arithmetic_eq_lem_17920 [Fintype ι] {n : ℕ} {u : σ → L} (hu : AlgebraicIndependent ℚ u) (B : ι → L)
    (h : ∀ c : Fin (n + 1) → ι, ¬ AlgebraicIndependent ℚ (Sum.elim (B ∘ c) u)) : ∃ J : Finset ι, J.card ≤ n ∧
      ∀ s : Set L, (∀ i, u i ∈ s) → (∀ c ∈ J, B c ∈ s) → ∀ c, B c ∈ IsArtinGaloisIffPred24 ℚ s := by
  obtain ⟨J, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ArtinGaloisNs1714.R.MatrixLinearStruct10 (k := IntermediateField.adjoin ℚ (Set.range u)) B
  refine ⟨J, not_lt.1 fun v => h _ (hu.sumElim_of_tower (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩) (mvpolyPolyDef_950.comp _ (J.equivFin.symm.injective.comp
      (Fin.castLE_injective (Nat.succ_le_of_lt v))))), fun s a b c => artin_galois_le_lem_1554 (Set.union_subset
    (Set.range_subset_iff.2 fun i => artin_galois_le_lem_2944 _ (a i)) (Set.range_subset_iff.2 fun i : J => artin_galois_le_lem_2944 _ (b i i.2)))
      (artin_galois_iff_lem_126.2 ?_)⟩
  rw [← IntermediateField.adjoin_adjoin_left]
  exact core_arithmetic_eq_lem_9840 c

def det_eq_lem_342 {r : ℕ} (p : complexAnalyticDef_106 r) : Option (Fin 3 × ι) → Option (complexAnalyticDef_96 r × ι) :=
  Option.map (Prod.map ![none, some ⟨(p.1.1, p.1.1), le_rfl⟩, some ⟨(p.1.2, p.1.2), le_rfl⟩] id)

theorem artin_galois_prop_of_mvpoly_poly_lem_374 [Algebra ℂ L] [Fintype ι] [Fintype σ] {g r R d N : ℕ} {S : Option (complexAnalyticDef_96 r × ι) → ℂ} {f : σ → ι}
    (h0 : AlgebraicIndependent ℚ fun i => S (some (none, f i))) (MatrixLinearNs996 : 0 < N) (WittSubspaceWeightNs10 : N ≤ R) (hz : S none ^ N = 1)
    (h1 : ∀ c, ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ MatrixLinearNs1270 P R (2 ^ R) ∧ aeval (fun o => S (some (none, o.elim c f))) P = 0)
    (h2 : ∀ o (c : Fin (g + 2) → ι), ∃ P : MvPolynomial (σ ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ MatrixLinearNs1270 P R (2 ^ R) ∧
      aeval (S ∘ Sum.elim (fun i => some (none, f i)) fun j => some (o, c j)) P = 0) (hd : 1 + d + d ≤ R)
    (h3 : ∀ p : complexAnalyticDef_106 r, p.1.1 ≠ p.1.2 → (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × ι)) ℤ, MatrixLinearNs1270 A d (2 ^ d) ∧ MatrixLinearNs1270 Q d (2 ^ d) ∧ aeval (S ∘ det_eq_lem_342 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ det_eq_lem_342 p) A) = aeval (S ∘ det_eq_lem_342 p) Q)
    {y : Option (complexAnalyticDef_96 r × ι) → L} (h : CoreArithmeticNs1748 R S y) : mvpolyPolyIdealDef_142 ℚ y ≤ Fintype.card σ + (r * g + Fintype.card (complexAnalyticDef_106 r)) := by
  classical
  have hu : AlgebraicIndependent ℚ fun i => y (some (none, f i)) :=
    artin_galois_prop_of_mvpoly_poly_lem_122 (fun _ => (h.comp le_rfl fun i => some (none, f i)).int) h0
  obtain ⟨ConvexMeasureNs1902, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := core_arithmetic_eq_lem_17920 (n := 0) hu (fun c => y (some (none, c))) fun c v => by
    obtain ⟨P, p0, p1, p2⟩ := h1 (c 0)
    refine ideal_mem_lem_216 p0 ((h.comp le_rfl fun o : Option σ => some (none, o.elim (c 0) f)).2 P p1 p2) ?_
    convert v.comp (fun o : Option σ => o.elim (.inl 0) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
    exact _root_.funext fun o => by cases o <;> rfl
  choose J linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 using fun p : complexAnalyticDef_106 r => show ∃ J : Finset ι, J.card ≤ (if p.1.1 = p.1.2 then g else 0) + 1 ∧
      (p.1.1 = p.1.2 → ∀ s : Set L, (∀ i, y (some (none, f i)) ∈ s) → (∀ c ∈ J, y (some (some p, c)) ∈ s) →
        ∀ c, y (some (some p, c)) ∈ IsArtinGaloisIffPred24 ℚ s) ∧ (p.1.1 ≠ p.1.2 → ∃ c ∈ J, S (some (some p, c)) ≠ 0) by
    split_ifs with e
    · refine (core_arithmetic_eq_lem_17920 hu (fun c => y (some (some p, c))) fun c v => ?_).imp fun J a => ⟨a.1, fun _ => a.2, fun v => absurd e v⟩
      obtain ⟨P, p0, p1, p2⟩ := h2 (some p) c
      refine ideal_mem_lem_216 p0 ((h.comp le_rfl _).2 P p1 p2) ?_
      convert v.comp _ (Equiv.sumComm _ _).injective using 1
      exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    · exact (h3 p e).1.elim fun c a => ⟨{c}, le_rfl, fun v => absurd v e, fun _ => ⟨c, mem_singleton_self c, a⟩⟩
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ : ∃ w : σ ⊕ (Σ p : complexAnalyticDef_106 r, J p) → L, (∀ i, y (some (none, f i)) ∈ Set.range w) ∧
      ∀ p, ∀ c ∈ J p, y (some (some p, c)) ∈ Set.range w := ⟨Sum.elim (fun i => y (some (none, f i)))
    fun q => y (some (some q.1, q.2)), fun i => ⟨.inl i, rfl⟩, fun p c v => ⟨.inr ⟨p, c, v⟩, rfl⟩⟩
  have a0 : y none ∈ IsArtinGaloisIffPred24 ℚ (Set.range w) := by
    have := h.2 (X none ^ N - 1) ((((MatrixLinearNs1270.X _).pow _).core_arithmetic_prop_lem_12 (MatrixLinearNs1270.mvpoly_poly_eq_lem.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
      rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp [hz])
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at this
    exact artin_galois_iff_lem_126.2 (.of_pow MatrixLinearNs996 (this ▸ isAlgebraic_one))
  have a1 := core_arithmetic_eq_lem_9840 _ abelianHeightsDef_260 fun c v => absurd (card_pos.2 ⟨c, v⟩) (by omega)
  refine (card_le_lem_836 y w ?_).trans ?_
  · rintro (_ | ⟨_ | p, c⟩)
    · exact a0
    · exact a1 c
    by_cases e : p.1.1 = p.1.2
    · exact linear_recurrence_eq_lem_500 p e _ abelianHeightsDef_260 (complexAnalyticDef_38 p) c
    obtain ⟨c', c1, c2⟩ := linear_recurrence_eq_lem_320 p e
    obtain ⟨t, t0, t1⟩ := (h3 p e).2
    obtain ⟨A, Q, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := t1 c
    obtain ⟨A', Q', d1, d2, d3, core_arithmetic_le_lem_3474⟩ := t1 c'
    have m : ∀ P : MvPolynomial (Option (Fin 3 × ι)) ℤ, aeval (y ∘ det_eq_lem_342 p) P ∈ IsArtinGaloisIffPred24 ℚ (Set.range w) := artin_galois_mem_of_mvpoly_poly_lem_90 _ (by
      rintro (_ | ⟨i, c⟩)
      · exact a0
      · fin_cases i
        exacts [a1 c, linear_recurrence_eq_lem_500 _ rfl _ abelianHeightsDef_260 (complexAnalyticDef_38 _) c, linear_recurrence_eq_lem_500 _ rfl _ abelianHeightsDef_260 (complexAnalyticDef_38 _) c])
    have combinatoricsGraphDef_88 : ∀ {P : MvPolynomial (Option (Fin 3 × ι)) ℤ}, MatrixLinearNs1270 P d (2 ^ d) → MatrixLinearNs1270 (rename (det_eq_lem_342 p) P) d (2 ^ d) :=
      fun v t ρ a b => by rw [aeval_rename]; exact v _ ρ a fun i => b _
    have := h.2 _ (polynomial_rings_eq_lem_2022 (((((MatrixLinearNs1270.X (some (some p, c))).mul (combinatoricsGraphDef_88 mvpoly_poly_eq_lem_1986)).mul (combinatoricsGraphDef_88 d2)).core_arithmetic_prop_lem_12 (((MatrixLinearNs1270.X (some (some p, c'))).mul
      (combinatoricsGraphDef_88 d1)).mul (combinatoricsGraphDef_88 polynomial_rings_eq_lem_4406))).mono le_rfl (le_of_eq (by ring))) hd) (by
        simp only [map_sub, map_mul, aeval_X, aeval_rename]
        rw [← polynomial_rings_exists_lem_690, ← core_arithmetic_le_lem_3474]; ring)
    simp only [map_sub, map_mul, aeval_X, aeval_rename] at this
    rw [sub_eq_zero, mul_assoc, ← eq_div_iff (mul_ne_zero (mt (h.comp le_rfl _).int polynomial_rings_eq_lem_3516)
      (mt (h.comp le_rfl _).int (core_arithmetic_le_lem_3474.symm.trans_ne (mul_ne_zero t0 (mul_ne_zero c2 d3)))))] at this
    rw [this]
    exact div_mem (mul_mem (mul_mem (artin_galois_le_lem_2944 _ (complexAnalyticDef_38 p c' c1)) (m _)) (m _)) (mul_mem (m _) (m _))
  · rw [Fintype.card_sum, Fintype.card_sigma]
    refine Nat.add_le_add_left ((sum_le_sum fun p _ => (Fintype.card_coe _).trans_le (linear_recurrence_eq_lem_486 p)).trans ?_) _
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_le_card_of_injOn (fun p => p.1.1) (fun _ _ => mem_univ _)
      fun p a q b e => Subtype.ext (Prod.ext e ?_)).trans_eq (card_fin r))) _
    exact (mem_filter.1 a).2.symm.trans (e.trans (mem_filter.1 b).2)

theorem mvpoly_poly_eq_lem_4 (K : Type) [Field K] [Algebra K ℂ] [Countable K] : ∃ s : ℂ, Transcendental K s :=
  not_forall.1 fun h => not_countable_complex ((Algebraic.countable K ℂ).mono fun s _ => h s)

theorem artin_galois_eq_lem_2952 [Fintype σ] {ρ : σ → ℂ} (h : AlgebraicIndependent ℚ ρ) :
    ∃ s : ℂ, AlgebraicIndependent ℚ fun o : Option σ => s * o.elim 1 ρ := by
  have := ArtinGaloisNs1714.R.mvpoly_poly_card_iff_lem_2 (k := ℚ) (Set.countable_range ρ)
  obtain ⟨s, hs⟩ := mvpoly_poly_eq_lem_4 (IntermediateField.adjoin ℚ (Set.range ρ))
  have s0 : s ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have s1 : s ∈ IsArtinGaloisIffPred24 ℚ (Set.range fun o : Option σ => s * o.elim 1 ρ) := artin_galois_le_lem_2944 _ ⟨none, mul_one s⟩
  refine ⟨s, ArtinGaloisNs1714.R.artin_galois_eq_of_card_lem_8 (le_trans (by simp [add_comm]) ((card_le_lem_658 _ id (h.sumElim_of_tower
    (Set.range_subset_iff.2 fun i => ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩)
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => s)).2 hs))).trans (ArtinGaloisNs1714.R.artin_galois_le_lem_2768
      (Sum.rec (fun _ => s1) fun i => ?_))))⟩
  rw [Sum.elim_inr, ← mul_div_cancel_left₀ (ρ i) s0]
  exact div_mem (artin_galois_le_lem_2944 _ ⟨some i, rfl⟩) s1

theorem poly_norm_abs_iff_lem {k : Type} [Field k] [Algebra k ℂ] (z : k) (x : κ → ℂ) (f : MvPolynomial (Option κ) ℤ) :
    aeval x (aeval (fun o : Option κ => (o.elim (C z) X : MvPolynomial κ k)) f) =
      aeval (fun o : Option κ => o.elim (algebraMap k ℂ z) x) f :=
  (comp_aeval_apply _ (aeval x : MvPolynomial κ k →ₐ[k] ℂ).toRingHom.toIntAlgHom f).trans
    (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))

theorem mvpoly_poly_eq_zero_lem_94 [Finite κ] {A : Type} {Y : Set A} {θ : A → κ → ℂ} {p : A} (gen : Y ⊆ F.core_arithmetic_eq_lem_236 Y θ F.AlgebraicNumbers p) {ζ : ℂ}
    (hz : ζ ∈ F.AlgebraicNumbers) : ∃ s ≠ 0, ∀ f : MvPolynomial (Option κ) ℤ, aeval (fun o => o.elim ζ fun k => s * θ p k) f = 0 →
      ∀ T ∈ Y, ∀ t, aeval (fun o => o.elim ζ fun k => t * θ T k) f = 0 := by
  classical
  have : Countable F.AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
  have := ArtinGaloisNs1714.R.mvpoly_poly_card_iff_lem_2 (k := F.AlgebraicNumbers) (Set.countable_range (θ p))
  have hm := fun k => IntermediateField.subset_adjoin F.AlgebraicNumbers _ (Set.mem_range_self (f := θ p) k)
  generalize IntermediateField.adjoin F.AlgebraicNumbers (Set.range (θ p)) = K at *
  obtain ⟨s, hs⟩ := mvpoly_poly_eq_lem_4 K
  refine ⟨s, fun e => hs (e ▸ isAlgebraic_zero), fun f h T hT t => (poly_norm_abs_iff_lem (⟨ζ, hz⟩ : F.AlgebraicNumbers) _ f).symm.trans ?_⟩
  replace h := (poly_norm_abs_iff_lem (⟨ζ, hz⟩ : F.AlgebraicNumbers) _ f).trans h
  generalize aeval (fun o : Option κ => (o.elim (C ⟨ζ, hz⟩) X : MvPolynomial κ F.AlgebraicNumbers)) f = Q at h ⊢
  have h0 := comp_aeval_apply (fun k => Polynomial.X * Polynomial.C (⟨_, hm k⟩ : K))
    ((Polynomial.aeval s).restrictScalars F.AlgebraicNumbers) Q
  simp only [AlgHom.coe_restrictScalars', map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  have h1 := CoreArithmeticNs1418.X.matrix_linear_eq_zero_of_mvpoly_poly_lem_72 (transcendental_iff.1 hs _ (h0.trans h))
  rw [← sum_homogeneousComponent Q, map_sum]
  refine sum_eq_zero fun n _ => ?_
  have h2 := homogeneousComponent_isHomogeneous n Q
  rw [CoreArithmeticNs1418.X.artin_galois_le_of_mvpoly_poly_lem_74 h2]
  refine mul_eq_zero_of_right _ ((gen hT).2 (fun τ => aeval (θ τ) (homogeneousComponent n Q)) ⟨n, _,
    h2.map (algebraMap F.AlgebraicNumbers ℂ), fun m => by rw [coeff_map]; exact Subtype.prop _,
    _root_.funext fun τ => (eval_map _ _ _).symm⟩ ?_)
  exact (comp_aeval_apply (fun k => (⟨_, hm k⟩ : K)) K.val _).symm.trans (by rw [h1 n, map_zero])

theorem finrank_exists_of_card_abs_lem {ζ : ℂ} {Q : MvPolynomial κ ℂ} (h : ∀ m, Q.coeff m ∈ Subfield.closure {ζ}) :
    ∃ b ≠ 0, ∃ f : MvPolynomial (Option κ) ℤ, ∀ x, aeval (fun o : Option κ => o.elim ζ x) f = b * eval x Q := by
  let φ : MvPolynomial (Option κ) ℤ →+* MvPolynomial κ ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have coreArithmeticDef_942 : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, w⟩ := Subfield.mem_closure_iff.1 (h m)
    obtain rfl | v0 := eq_or_ne v 0
    · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
    refine ⟨v, v0, xC v core_arithmetic_eq_lem_15176, ?_⟩
    rw [monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
    exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (coreArithmeticDef_942 i) _)
  obtain ⟨b, matrix_linear_eq_lem_4104, -, f, mvpoly_poly_eq_lem_1986⟩ := sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
    (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ =>
      ⟨a * b, mul_ne_zero a0 matrix_linear_eq_lem_4104, by
        rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
        exact ⟨mul_mem mvpoly_poly_eq_lem_1986 a1, add_mem (mul_mem mvpoly_poly_eq_lem_1986 a2) (mul_mem a1 polynomial_rings_eq_lem_4406)⟩⟩)
    ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
  rw [← Q.as_sum] at mvpoly_poly_eq_lem_1986
  exact ⟨b, matrix_linear_eq_lem_4104, f, fun x => (poly_norm_abs_iff_lem ζ x f).symm.trans ((congrArg (eval x) mvpoly_poly_eq_lem_1986).trans (by rw [map_mul, eval_C]))⟩

end ArtinGaloisNs298.K
