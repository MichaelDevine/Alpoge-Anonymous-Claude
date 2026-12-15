module
public import Proofs.MatrixLinear.SharpFormSize
public import Proofs.PolynomialRings.PolynomialRingsNs10CoeffNatDeg
public import Proofs.PolynomialRings.PolynomialRingsNs10CardDegTot
public import Proofs.PolynomialRings.PolynomialRingsNs10WittSubspaceMvpoly
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.AbelianHeights.SharpFormLogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs MatrixLinearNs2674 mvpolyPolySuppDef_48)
open Fintype (card)

namespace PolynomialRingsNs248
open AbelianHeightsNs454

variable {K μ : Type} [Field K] [CharZero K]

def sum_eq_lem_32 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m

def primeDef_30 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m

omit [CharZero K] in
theorem polynomial_rings_eq_lem_6270 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (primeDef_30 A i) = sum_eq_lem_32 A y i := by
  simp [primeDef_30, sum_eq_lem_32, map_sum]

theorem polynomial_rings_prop_lem_1486 {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)

theorem mvpoly_poly_exists_lem_122 [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (sum_eq_lem_32 A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (sum_eq_lem_32 A y j) fun i => sum_eq_lem_32 A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (sum_eq_lem_32 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (sum_eq_lem_32 A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (sum_eq_lem_32 A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (sum_eq_lem_32 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (sum_eq_lem_32 A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.PolynomialRingsNs772.polynomial_rings_prop_lem_1866 (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [sum_eq_lem_32]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have deriv_coeff_nat_deg_le_lem_6 : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (sum_eq_lem_32 A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (deriv_coeff_nat_deg_le_lem_6 _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, h_step_hyp_56208, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (deriv_coeff_nat_deg_le_lem_6 _ hn)) hind
    obtain ⟨c, h_step_hyp_41072, hc⟩ := Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.polynomial_rings_eq_lem_2956 Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.card_deg_tot_deg_eq_lem ℚ K
      {i // i ≠ j} (sum_eq_lem_32 A y j) (fun i => sum_eq_lem_32 A y i) P D hP0 h_step_hyp_56208 hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have sumDef_264 : ∀ k, sum_eq_lem_32 A' y k = sum_eq_lem_32 A y (e k) - (c (e k) : K) * sum_eq_lem_32 A y j := by
      intro k
      simp only [sum_eq_lem_32, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast h_step_hyp_41072 _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          add_le_add h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have h_closed_hyp_32 : Set.range (sum_eq_lem_32 A' y) =
          Set.range fun i : {i // i ≠ j} => sum_eq_lem_32 A y i - (c i : K) * sum_eq_lem_32 A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (sumDef_264 k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [sumDef_264]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (sum_eq_lem_32 A' y))) (sum_eq_lem_32 A y j) := by
        rw [h_closed_hyp_32]
        exact hc
      have core_arithmetic_eq_lem_7230 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (sum_eq_lem_32 A' y))) (sum_eq_lem_32 A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : sum_eq_lem_32 A y i = sum_eq_lem_32 A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * sum_eq_lem_32 A y j := by
            rw [sumDef_264]
            simp
          rw [hi]
          refine (Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.PolynomialRingsNs772.polynomial_rings_prop_lem_1866
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.PolynomialRingsNs772.polynomial_rings_prop_lem_1866 (natCast_mem _ _)
      exact Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.PolynomialRingsNs772.matrix_linear_prop_lem_2582
        (fun x hx => polynomial_rings_prop_lem_1486 core_arithmetic_eq_lem_7230 hx) (hint m)

theorem polynomial_rings_exists_lem_418 {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
    ∃ (j : ι) (S : Finset ι), j ∉ S ∧ AlgebraicIndependent ℚ (fun i : S => w i) ∧
      IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : S => w i)) (w j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι => AlgebraicIndependent ℚ (fun i : S => w i))
    Finset.card ⟨(∅ : Finset ι), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (hS.comp (fun i => (⟨i, h i⟩ : S)) fun i i' hii => by simpa using congrArg Subtype.val hii)
  refine ⟨j, S, hj, hS, ?_⟩
  by_contra matrix_linear_mem_lem_1702
  have h_step_hyp_51478 := (hS.option_iff_transcendental (w j)).2 matrix_linear_mem_lem_1702
  have core_arithmetic_prop_lem_2620 : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
    rcases Finset.mem_insert.1 i.2 with h1 | h1
    · exact h1
    · exact absurd h1 h
  let f : ↥(insert j S) → Option S := fun i => if h : (i : ι) ∈ S then some ⟨i, h⟩ else none
  have hf : Function.Injective f := by
    intro i i' hii
    by_cases h : (i : ι) ∈ S
    · by_cases h' : (i' : ι) ∈ S
      · simp only [f, h, h', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hii
        exact Subtype.ext hii
      · simp [f, h, h'] at hii
    · by_cases h' : (i' : ι) ∈ S
      · simp [f, h, h'] at hii
      · exact Subtype.ext ((core_arithmetic_prop_lem_2620 i h).trans (core_arithmetic_prop_lem_2620 i' h').symm)
  have h_mem_hyp_2722 : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert h_step_hyp_51478.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [core_arithmetic_prop_lem_2620 i h]
  have := hmax _ h_mem_hyp_2722
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem polynomial_rings_prop_lem_1226 {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : Sized2 X L y f) : Sized2 X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)

theorem tot_deg_le_of_mvpoly_poly_lem_326 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem polynomial_rings_prop_of_abs_lem_4 [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : ConvexMeasurePermNs X b (primeDef_30 A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.sum_le_of_mvpoly_poly_lem_54 _ _) (le_trans ?_ hM)
    calc ∑ m, mvpolyPolySuppDef_48 (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp

theorem polynomial_rings_prop_of_abs_lem_34 (hS : IsMatrixLinearLePred80) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, Sized2 X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : Sized2 X (L + sumDef_256 a 1) T (sum_eq_lem_32 A y i) := by
  have h_le_hyp_15306 : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← polynomial_rings_eq_lem_6270]
  exact (hS a X L s K μ T y hT hs h_lt_hyp_154 hX h_le_hyp_15306 hy).1 _ (polynomial_rings_prop_of_abs_lem_4 A hL hA hM i)

theorem mvpoly_poly_exists_of_abs_lem (hS : IsMatrixLinearLePred80) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, Sized2 X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ (sum_eq_lem_32 A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + sumDef_256 a 1 + sumDef_256 a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (sum_eq_lem_32 A y j) fun i => sum_eq_lem_32 A y i) P = 0 := by
  classical
  obtain ⟨j, S, h_mem_hyp_3684, hind, halg⟩ := polynomial_rings_exists_lem_418 (sum_eq_lem_32 A y) h_lin_indep_not_hyp
  have hw : ∀ i, Sized2 X (L + sumDef_256 a 1) T (sum_eq_lem_32 A y i) := polynomial_rings_prop_of_abs_lem_34 hS T y A M hT hs h_lt_hyp_154 hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + sumDef_256 a 1) s K S T (fun i : S => sum_eq_lem_32 A y i) hT hs
    (h_lt_hyp_154.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (sum_eq_lem_32 A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => h_mem_hyp_3684 (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((tot_deg_le_of_mvpoly_poly_lem_326 _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (sum_eq_lem_32 A y j) fun i => sum_eq_lem_32 A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (sum_eq_lem_32 A y j) fun i => sum_eq_lem_32 A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe

omit [CharZero K] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key

theorem mvpoly_poly_eq_lem_1248 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key

theorem polynomial_rings_eq_lem_4260 {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

theorem coeff_nat_deg_le_of_mvpoly_poly_lem {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : ConvexMeasurePermNs X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, ConvexMeasurePermNs X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have IsPolyCoeffNatDegLePred6 : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (polynomial_rings_eq_lem_4260 d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp coeff_ne_zero_of_val_lem
    have := IsPolyCoeffNatDegLePred6 k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := IsPolyCoeffNatDegLePred6 k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold mvpolyPolySuppDef_48
    have himage : ∑ d ∈ ((optionEquivLeft ℤ σ V).coeff k).support, (((optionEquivLeft ℤ σ V).coeff k).coeff d).natAbs =
        ∑ c ∈ ((optionEquivLeft ℤ σ V).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (V.coeff c).natAbs := by
      rw [Finset.sum_image fun d₁ _ d₂ _ h => by simpa using congrArg Finsupp.some h]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff]
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hd

theorem mvpoly_poly_eq_zero_lem_118 {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
    (hb : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim b z) P = 0) :
    ∃ W : MvPolynomial (Option (Fin r)) ℚ, W ∣ P ∧ (optionEquivLeft ℚ (Fin r) W).Monic ∧
      aeval (fun o : Option (Fin r) => o.elim b z) W = 0 := by
  let : Algebra (MvPolynomial (Fin r) ℚ) K := (aeval z).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin r) ℚ) K = (aeval z).toRingHom := rfl
  have : FaithfulSMul (MvPolynomial (Fin r) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr (by rw [halg]; exact hz)
  have hmem : ∀ f : MvPolynomial (Fin r) ℚ, aeval z f ∈ Algebra.adjoin ℚ (Set.range z) := fun f => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  let g : MvPolynomial (Fin r) ℚ →+* Algebra.adjoin ℚ (Set.range z) := (aeval z).toRingHom.codRestrict _ hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range z)) K).comp g = algebraMap (MvPolynomial (Fin r) ℚ) K :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral (MvPolynomial (Fin r) ℚ) b := by
    obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) matrix_linear_eq_lem_7668
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, polynomial_rings_eq_of_mvpoly_poly_lem_666, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint witt_subspace_prop_of_mvpoly_poly_lem_138)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_666, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]

end PolynomialRingsNs248

open PolynomialRingsNs248 AbelianHeightsNs454 in
theorem polynomial_rings_eq_lem_6416 : PolynomialRingsNs248 := by
  intro h_step_hyp_30558 hFH hS a X L s K μ _ _ _ T y b hT hs h_lt_hyp_154 hX hμ hy hb hint
  classical
  set L₀ := L + sumDef_256 a 2 with h_lt_hyp_1648
  set D := size (L₀ + sumDef_256 a 1 + sumDef_256 a 1) with hD
  have h_le_hyp_6696 : a ≤ L₀ := le_trans h_lt_hyp_154 (Nat.le_add_right _ _)
  have hy₀ : ∀ m, Sized2 X L₀ T (y m) := fun m => polynomial_rings_prop_lem_1226 hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := abelian_heights_le_lem_252 hX hμ
  obtain ⟨r, A, hr, hA, hind, h_step_hyp_7018⟩ := mvpoly_poly_exists_lem_122 y D (fun ι _ A hι hA h_lin_indep_not_hyp =>
    mvpoly_poly_exists_of_abs_lem hS T y ((D + 1) ^ card μ) hT hs h_le_hyp_6696 hX hμ hy₀ hM ι A hι hA h_lin_indep_not_hyp)
  set z := sum_eq_lem_32 A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.PolynomialRingsNs772.matrix_linear_prop_lem_2582 (fun x hx => polynomial_rings_prop_lem_1486 h_step_hyp_7018 hx) hint
  have hzs : ∀ i, Sized2 X (L₀ + sumDef_256 a 1) T (z i) := fun i => polynomial_rings_prop_of_abs_lem_34 hS T y A _ hT hs h_le_hyp_6696 hX hμ hy₀ hA hM i
  have h_step_hyp_46952 : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨CoreArithmeticNs2170, h_step_hyp_16276, h_step_hyp_7456, hPz⟩ := (hS a X (L₀ + sumDef_256 a 1) s K (Fin r) T z hT hs (h_le_hyp_6696.trans (Nat.le_add_right _ _))
    hX h_step_hyp_46952 hzs).2 b (polynomial_rings_prop_lem_1226 hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set PolynomialRingsNs782 := MvPolynomial.map (Int.castRingHom ℚ) CoreArithmeticNs2170 with h_step_hyp_12124
  have h_step_hyp_55452 : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have h_ne_zero_hyp_172 : PolynomialRingsNs782 ≠ 0 := fun h => h_step_hyp_16276 (h_step_hyp_55452 _ (by rw [← h_step_hyp_12124, h, map_zero]))
  have h_eq_hyp_1520 : aeval (fun o : Option (Fin r) => o.elim b z) PolynomialRingsNs782 = 0 := by
    rw [h_step_hyp_12124, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, h_step_hyp_20602, h_step_hyp_59764, hW⟩ := mvpoly_poly_eq_zero_lem_118 z b hind hbz PolynomialRingsNs782 h_eq_hyp_1520
  have val_fld_3716 : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, h_step_hyp_59764.coeff_natDegree]
    simp
  have h_tot_deg_le_hyp_88 : PolynomialRingsNs782.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans h_step_hyp_7456.1
  have h_tot_deg_le_hyp : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := h_step_hyp_20602
    have h_prod_ne_zero_hyp_6 : W ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_172 (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_172 (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain h_prod_ne_zero_hyp_6 hV0
    rw [← hV] at this
    omega
  have h_log_le_hyp_386 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_step_hyp_46722 : ∀ α, AbcStatement.ht (PolynomialRingsNs782.coeff α) ≤ D * Real.log X := by
    intro α
    rw [h_step_hyp_12124, MvPolynomial.coeff_map, eq_intCast]
    have hle : (CoreArithmeticNs2170.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ h_step_hyp_7456.2
      by_cases hα : α ∈ CoreArithmeticNs2170.support
      · exact Finset.single_le_sum (f := fun β => (CoreArithmeticNs2170.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (log_height_finrank_le_of_abs_lem_2 _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have h_step_hyp_23504 := hFH a D ℚ (Option (Fin r)) PolynomialRingsNs782 W (D * Real.log X) hcard h_ne_zero_hyp_172 h_tot_deg_le_hyp_88 h_step_hyp_46722 h_step_hyp_20602 val_fld_3716
  generalize hG : (WittSubspaceNs66.coreArithmeticDef_1626 a)^[81] = G at h_step_hyp_23504
  have h_eq_hyp_696 : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (h_step_hyp_30558 a).2.1 81 b
  have h_ne_zero_hyp_280 : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) h_log_le_hyp_386; linarith)
  obtain ⟨N, complex_analytic_eq_lem_662, hN, h_step_hyp_59616, h_step_hyp_7932, h_step_hyp_46796⟩ := mvpoly_poly_exp_exists_lem W (a + 1) D _ h_ne_zero_hyp_280
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) h_tot_deg_le_hyp h_step_hyp_23504
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have val_fld_1682 : mvpolyPolySuppDef_48 complex_analytic_eq_lem_662 ≤ X ^ e := by
    have h1 := exp_le_of_log_lem_6 hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (mvpolyPolySuppDef_48 complex_analytic_eq_lem_662 : ℝ) ≤ (X : ℝ) ^ e := by
      refine h_step_hyp_46796.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := exp_le_lem_402 G h_lt_hyp_154 h_eq_hyp_696
  have h_step_hyp_63378 : ConvexMeasurePermNs X e complex_analytic_eq_lem_662 := ⟨h_step_hyp_7932.trans hfin.1, val_fld_1682⟩
  set Q := optionEquivLeft ℤ (Fin r) complex_analytic_eq_lem_662 with h_step_hyp_55996
  set ψ := (aeval (primeDef_30 A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [h_step_hyp_55996, mvpoly_poly_eq_lem_1248, h_step_hyp_59616, map_mul, optionEquivLeft_C]
  have h_step_hyp_17210 : Q.leadingCoeff = C (N : ℤ) := by
    apply h_step_hyp_55452 (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (h_step_hyp_55452 (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, h_step_hyp_59764.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have h_step_hyp_2536 : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have h_det_le_hyp : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + sumDef_256 a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨h_step_hyp_24324, matrix_linear_eq_lem_12664⟩ := coeff_nat_deg_le_of_mvpoly_poly_lem complex_analytic_eq_lem_662 h_step_hyp_63378
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (h_step_hyp_24324.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [h_step_hyp_17210, h_step_hyp_2536]; exact h_det_le_hyp), h_step_hyp_17210, h_step_hyp_2536]
  · rw [Polynomial.coeff_map]
    have hsub := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (primeDef_30 A) (matrix_linear_eq_lem_12664 k)
      (polynomial_rings_prop_of_abs_lem_4 A Nat.one_le_two_pow hA hM)
    exact (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, polynomial_rings_eq_lem_6270, hz]
    rw [Polynomial.eval₂_map, hcomp, polynomial_rings_eq_of_mvpoly_poly_lem_666, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, h_step_hyp_59616,
      map_mul, hW, mul_zero]

end Arithmetic2.V.SharpForm
