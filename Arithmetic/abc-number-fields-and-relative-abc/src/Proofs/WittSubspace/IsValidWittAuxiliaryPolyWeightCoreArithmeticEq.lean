import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514Part2
import Foundations.TensorSpectrum.WittJetPolynomialsFinPlaceLog
import Foundations.WittJets.WittJetPolynomialsWittSubspace328

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open scoped ENNReal

theorem core_arithmetic_eq_lem_7702 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (wittMvpolyPolyDef_78 p) (Finsupp.equivFunOnFinite.symm a) = p * WittJetPolynomials.CombinatoricsGraphNs4.wt (WittJetPolynomials.wittSubspaceDef_598 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • wittMvpolyPolyDef_78 p v) (fun _ => zero_smul ℕ _),
      WittJetPolynomials.CombinatoricsGraphNs4.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, wittMvpolyPolyDef_78, WittJetPolynomials.wittSubspaceDef_598, pow_succ]
  ring

theorem core_arithmetic_eq_lem_11882 (p : ℕ) {s m : ℕ} (i : Fin s)
    (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (wittSubspaceDef_192 p i) (Finsupp.equivFunOnFinite.symm a) =
        p * WittJetPolynomials.CombinatoricsGraphNs4.wt (WittJetPolynomials.wittSubspaceDef_654 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • wittSubspaceDef_192 p i v)
      (fun _ => zero_smul ℕ _), WittJetPolynomials.CombinatoricsGraphNs4.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, wittSubspaceDef_192, WittJetPolynomials.wittSubspaceDef_654]
  split_ifs <;> ring

theorem core_arithmetic_prop_of_prime_lem_70 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞)
    (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    sumDef_180 p (m := m + 1) x A =
      WittJetPolynomials.mass_2 (n := s) (m := m) (x ^ p) (WittJetPolynomials.wittSubspaceDef_598 p)
          (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold sumDef_180 WittJetPolynomials.mass_2
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, core_arithmetic_eq_lem_7702, pow_mul]
  · simp only [h, ↓reduceIte]

theorem core_arithmetic_prop_of_prime_lem_86 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * sumDef_180 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      2 * 2 ^ h * sumDef_180 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [core_arithmetic_prop_of_prime_lem_70, core_arithmetic_prop_of_prime_lem_70, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WittJetPolynomials.mass_2 ((z ^ p) ^ 2) (WittJetPolynomials.wittSubspaceDef_598 p)
        (fun a => K < Finsupp.weight (wittSubspaceDef_192 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WittJetPolynomials.mass_2 ((z ^ p) ^ 2) (WittJetPolynomials.wittSubspaceDef_598 p)
          (fun a => 2 * u * p ^ m < a.wt (WittJetPolynomials.wittSubspaceDef_654 p i)) := by
        gcongr
        refine WittJetPolynomials.Count2.fin_place_log_sum_exists_lem_2 _ _ fun a ha => ?_
        rw [core_arithmetic_eq_lem_11882] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WittJetPolynomials.convex_measure_eq_of_zmod_lem_256 hp hz' hh i

theorem core_arithmetic_prop_of_prime_lem_12 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * sumDef_180 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      4 * sumDef_180 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with h_step_hyp_5108
  have hz2 : z ^ 2 = x := by
    rw [h_step_hyp_5108, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := core_arithmetic_prop_of_prime_lem_86 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := sumDef_180 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (wittSubspaceDef_192 p i) b)
  set Z := sumDef_180 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have coeff_ne_zero_of_val_lem : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right coeff_ne_zero_of_val_lem hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_100 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceLePred82 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_prop_of_prime_lem_12 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs
open MvPolynomial WittJetPolynomials

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def mvpolyPolyDef_600 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem supp_iff_of_mvpoly_poly_lem_4 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ mvpolyPolyDef_600 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem mvpoly_poly_supp_mem_lem_88 (a : R) : C a ∈ mvpolyPolyDef_600 (σ := σ) w 0 := (supp_iff_of_mvpoly_poly_lem_4 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem mvpoly_poly_supp_mem_lem_96 (v : σ) : (X v : MvPolynomial σ R) ∈ mvpolyPolyDef_600 w (w v) :=
  (supp_iff_of_mvpoly_poly_lem_4 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def mvpolyPolyDef_1304 : FilteredRingGrading (MvPolynomial σ R) where
  F := mvpolyPolyDef_600 w
  one := C_1 (R := R) ▸ mvpoly_poly_supp_mem_lem_88 w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem mvpoly_poly_mono_iff_lem_2 : Monotone (mvpolyPolyDef_1304 (R := R) w).F := fun _ _ hxy _ hP =>
  (supp_iff_of_mvpoly_poly_lem_4 w).2 fun b hb => ((supp_iff_of_mvpoly_poly_lem_4 w).1 hP b hb).trans hxy

theorem witt_subspace_iff_of_mvpoly_poly_lem {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ mvpolyPolyDef_600 w (N : ℤ) ↔ PolynomialRingsNs1934 w N P := by
  simp only [supp_iff_of_mvpoly_poly_lem_4, PolynomialRingsNs1934, Nat.cast_le]

theorem witt_subspace_mem_lem_530 {S : Type} [CommRing S] (Φ : FilteredRingGrading S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem witt_subspace_mem_of_mvpoly_poly_lem_110 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ mvpolyPolyDef_600 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ mvpolyPolyDef_600 w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ mvpolyPolyDef_600 w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (mvpolyPolyDef_1304 w').one
    | insert v t core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176, Nat.cast_add]
      have h1 := witt_subspace_mem_lem_530 (mvpolyPolyDef_1304 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (mvpolyPolyDef_1304 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem witt_subspace_mem_of_mvpoly_poly_lem_12 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ mvpolyPolyDef_600 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ mvpolyPolyDef_600 w x) :
    aeval φ Q ∈ mvpolyPolyDef_600 w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (mvpolyPolyDef_1304 w').mul (mvpoly_poly_supp_mem_lem_88 w' (Q.coeff b)) (witt_subspace_mem_of_mvpoly_poly_lem_110 w w' φ hφ b)
  rw [zero_add] at h
  exact mvpoly_poly_mono_iff_lem_2 w' ((supp_iff_of_mvpoly_poly_lem_4 w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem witt_eq_lem_98 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A)
    (y : Fin m → A) :
    WittVector.map g (suppCoeffDef p x₀ y) = suppCoeffDef p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [suppCoeffDef]
  · simp only [suppCoeffDef, WittVector.coeff_mk]
    split_ifs <;> simp

def wittDef_44 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  suppCoeffDef p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else suppCoeffDef p 1 fun j => y (i, j))

theorem witt_eq_lem_26 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittDef_44 p y n i₀ i) = wittDef_44 p (fun v => g (y v)) n i₀ i := by
  unfold wittDef_44
  split_ifs <;> simp [witt_eq_lem_98]

def wittSubspaceDef_698 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    ArtinGaloisNs2104 R s m :=
  (wittDef_44 p (X : Fin s × Fin m → ArtinGaloisNs2104 R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem witt_subspace_eq_lem_244 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    wittSubspaceDef_594 p R m e i₀ = aeval (wittSubspaceDef_698 p R m e i₀) :=
  rfl

theorem witt_subspace_prop_lem_810 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    WittSubspaceNs982 (mvpolyPolyDef_1304 (R := R) (wittMvpolyPolyDef_78 p (s := s) (m := m))) 0 m
            (suppCoeffDef p (A := ArtinGaloisNs2104 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [suppCoeffDef] using (mvpolyPolyDef_1304 (R := R) (wittMvpolyPolyDef_78 p (s := s) (m := m))).one
  · simp only [suppCoeffDef, WittVector.coeff_mk]
    split_ifs with h
    · refine mvpoly_poly_mono_iff_lem_2 _ (le_of_eq ?_)
          (mvpoly_poly_supp_mem_lem_96 (R := R) (wittMvpolyPolyDef_78 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [wittMvpolyPolyDef_78]
      push_cast
      ring
    · exact zero_mem _

theorem coeff_mem_lem_228 {R : Type} [CommRing R] {s m : ℕ} [CharP (ArtinGaloisNs2104 R s m) p] (n : ℕ)
    (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (wittDef_44 p (X : Fin s × Fin m → ArtinGaloisNs2104 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      mvpolyPolyDef_600 (wittMvpolyPolyDef_78 p) (wittMvpolyPolyDef_78 p v : ℤ) := by
  have hm := mvpoly_poly_mono_iff_lem_2 (R := R) (wittMvpolyPolyDef_78 p (s := s) (m := m))
  have h1 : WittSubspaceNs982 (mvpolyPolyDef_1304 (R := R) (wittMvpolyPolyDef_78 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else suppCoeffDef p (A := ArtinGaloisNs2104 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact LinearRecurrenceNs54.toR hm LinearRecurrenceNs54.mvpoly_poly_eq_lem
    · exact witt_subspace_prop_lem_810 p v.1
  have h : WittSubspaceNs982 (mvpolyPolyDef_1304 (R := R) (wittMvpolyPolyDef_78 p (s := s) (m := m))) 0 m
      (wittDef_44 p (X : Fin s × Fin m → ArtinGaloisNs2104 R s m) n i₀ v.1) := by
    unfold wittDef_44
    simpa only [add_zero] using WittSubspaceNs982.mul hm (WittSubspaceNs982.pow hm (witt_subspace_prop_lem_810 p i₀) n) h1
  have core_arithmetic_eq_lem_15176 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [wittMvpolyPolyDef_78]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem witt_subspace_prop_lem_840 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : ArtinGaloisNs2104 R s m) (N : ℕ) (hQ : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) N Q) : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) N (wittSubspaceDef_594 p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (ArtinGaloisNs2104 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (ArtinGaloisNs2104 R s m)).injective p
    rw [← witt_subspace_iff_of_mvpoly_poly_lem] at hQ ⊢
    rw [witt_subspace_eq_lem_244]
    exact witt_subspace_mem_of_mvpoly_poly_lem_12 _ _ _ (fun v => coeff_mem_lem_228 p _ i₀ v) hQ

theorem coeff_mem_of_submodule_lem {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s)
    (Q : ArtinGaloisNs2104 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (wittSubspaceDef_594 p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      wittSubspaceDef_698 p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
          fun v =>
    RingHom.mem_range.2 ⟨wittSubspaceDef_698 p K m e i₀ v, by
      unfold wittSubspaceDef_698
      rw [← WittVector.map_coeff, witt_eq_lem_26]
      simp [map_X]⟩
  rw [witt_subspace_eq_lem_244, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have mvpoly_poly_tot_deg_le_lem_206 : (c.prod fun v k => wittSubspaceDef_698 p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, wittSubspaceDef_698 p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 mvpoly_poly_tot_deg_le_lem_206
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem coeff_eq_lem_820 {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : ArtinGaloisNs2104 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (wittSubspaceDef_594 p R m e i₀ Q) =
      eval₂ f (fun v => (wittDef_44 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (ArtinGaloisNs2104 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (wittSubspaceDef_594 p R m e i₀ Q) = _
  rw [witt_subspace_eq_lem_244, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, wittSubspaceDef_698]
  rw [← WittVector.map_coeff, witt_eq_lem_26]
  simp

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs

open Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_prop_lem_6 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsSubmoduleCoeffMemPred p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => witt_subspace_prop_lem_840 p K e i₀ Q N hN, fun V hV b => coeff_mem_of_submodule_lem p K e i₀ Q V hV b,
    fun A _ f v' => coeff_eq_lem_820 p e i₀ Q f v'⟩

end

end
