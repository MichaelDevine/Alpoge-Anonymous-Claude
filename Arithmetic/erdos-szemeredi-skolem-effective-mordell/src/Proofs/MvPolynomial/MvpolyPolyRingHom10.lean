module
public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.MvPolynomial.MvpolyPolyRingHomLe6
public import Proofs.MvPolynomial.MvpolyFinset5
public import Proofs.MvPolynomial.MvpolyRingHomSubalgebra
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.MvPolynomial.MvpolyExpLogEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 AuxNs6277 mvpolyCoeffSumDef_18)
open Fintype (card)

namespace AuxNs839
open MvpolyExpNs

variable {K μ : Type} [Field K] [CharZero K]

def aux_sym_198 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m

def aux_sym_1537 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m

omit [CharZero K] in
theorem aeval_eq_lem_134 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (aux_sym_1537 A i) = aux_sym_198 A y i := by
  simp [aux_sym_1537, aux_sym_198, map_sum]

theorem aux_lem_24287 {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)

theorem aux_lem_11871 [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (aux_sym_198 A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (aux_sym_198 A y j) fun i => aux_sym_198 A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (aux_sym_198 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (aux_sym_198 A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (aux_sym_198 A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (aux_sym_198 A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (aux_sym_198 A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs2459.of_subalgebra_lem_53 (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [aux_sym_198]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have aux_sym_5406 : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (aux_sym_198 A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (aux_sym_5406 _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, h_step_49761, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (aux_sym_5406 _ hn)) hind
    obtain ⟨c, h_step_36264, hc⟩ := aux_sym_5167.V.aux_sym_7037.AuxNs32.aux_lem_13294 aux_sym_5167.V.aux_sym_7037.AuxNs32.aux_lem_22244 ℚ K
      {i // i ≠ j} (aux_sym_198 A y j) (fun i => aux_sym_198 A y i) P D hP0 h_step_49761 hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have aux_sym_4336 : ∀ k, aux_sym_198 A' y k = aux_sym_198 A y (e k) - (c (e k) : K) * aux_sym_198 A y j := by
      intro k
      simp only [aux_sym_198, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast h_step_36264 _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          add_le_add h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have h_step_10179 : Set.range (aux_sym_198 A' y) =
          Set.range fun i : {i // i ≠ j} => aux_sym_198 A y i - (c i : K) * aux_sym_198 A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (aux_sym_4336 k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [aux_sym_4336]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (aux_sym_198 A' y))) (aux_sym_198 A y j) := by
        rw [h_step_10179]
        exact hc
      have aux_sym_3246 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (aux_sym_198 A' y))) (aux_sym_198 A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : aux_sym_198 A y i = aux_sym_198 A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * aux_sym_198 A y j := by
            rw [aux_sym_4336]
            simp
          rw [hi]
          refine (aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs2459.of_subalgebra_lem_53
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs2459.of_subalgebra_lem_53 (natCast_mem _ _)
      exact aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs2459.aux_lem_33265
        (fun x hx => aux_lem_24287 aux_sym_3246 hx) (hint m)

theorem finset_exists_lem_16 {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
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
  by_contra aux_sym_6778
  have h_step_45595 := (hS.option_iff_transcendental (w j)).2 aux_sym_6778
  have aux_sym_7472 : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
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
      · exact Subtype.ext ((aux_sym_7472 i h).trans (aux_sym_7472 i' h').symm)
  have h_step_35346 : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert h_step_45595.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [aux_sym_7472 i h]
  have := hmax _ h_step_35346
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem aux_lem_20031 {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : AuxNs302 X L y f) : AuxNs302 X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)

theorem mvpoly_le_of_ring_hom_lem_4 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem of_card_lem_12 [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : aux_sym_270 X b (aux_sym_1537 A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (aux_sym_5167.aux_sym_10678.AuxNs6472.sum_le_of_mvpoly_finset_lem_16 _ _) (le_trans ?_ hM)
    calc ∑ m, mvpolyCoeffSumDef_18 (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_10125]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp

theorem of_card_lem_58 (hS : cardAevalDef) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, AuxNs302 X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : AuxNs302 X (L + aux_sym_4185 a 1) T (aux_sym_198 A y i) := by
  have h_step_55639 : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← aeval_eq_lem_134]
  exact (hS a X L s K μ T y hT hs h_step_4123 hX h_step_55639 hy).1 _ (of_card_lem_12 A hL hA hM i)

theorem mvpoly_option_ne_zero_of_card_lem (hS : cardAevalDef) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, AuxNs302 X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (h_step_32633 : ¬ AlgebraicIndependent ℚ (aux_sym_198 A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + aux_sym_4185 a 1 + aux_sym_4185 a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (aux_sym_198 A y j) fun i => aux_sym_198 A y i) P = 0 := by
  classical
  obtain ⟨j, S, h_step_47315, hind, halg⟩ := finset_exists_lem_16 (aux_sym_198 A y) h_step_32633
  have hw : ∀ i, AuxNs302 X (L + aux_sym_4185 a 1) T (aux_sym_198 A y i) := of_card_lem_58 hS T y A M hT hs h_step_4123 hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + aux_sym_4185 a 1) s K S T (fun i : S => aux_sym_198 A y i) hT hs
    (h_step_4123.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (aux_sym_198 A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => h_step_47315 (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((mvpoly_le_of_ring_hom_lem_4 _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (aux_sym_198 A y j) fun i => aux_sym_198 A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (aux_sym_198 A y j) fun i => aux_sym_198 A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe

omit [CharZero K] in
theorem aeval_eval_of_mvpoly_lem_8 {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key

theorem mvpoly_eq_of_ring_hom_option_lem {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key

theorem sum_eq_lem_530 {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

theorem poly_coeff_le_of_mvpoly_lem {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : aux_sym_270 X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, aux_sym_270 X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have aux_sym_8921 : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (sum_eq_lem_530 d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra aux_sym_8036
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp aux_sym_8036
    have := aux_sym_8921 k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := aux_sym_8921 k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold mvpolyCoeffSumDef_18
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

theorem mvpoly_poly_eq_zero_lem_8 {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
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
    obtain ⟨p, aux_sym_6094, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) aux_sym_6094
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have aux_sym_5102 : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, aeval_eval_of_mvpoly_lem_8, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint aux_sym_5102)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← aeval_eval_of_mvpoly_lem_8, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]

end AuxNs839

open AuxNs839 MvpolyExpNs in
theorem aux_sym_9542 : AuxNs839 := by
  intro h_step_26971 hFH hS a X L s K μ _ _ _ T y b hT hs h_step_4123 hX hμ hy hb hint
  classical
  set L₀ := L + aux_sym_4185 a 2 with h_step_39855
  set D := size (L₀ + aux_sym_4185 a 1 + aux_sym_4185 a 1) with hD
  have h_step_24001 : a ≤ L₀ := le_trans h_step_4123 (Nat.le_add_right _ _)
  have hy₀ : ∀ m, AuxNs302 X L₀ T (y m) := fun m => aux_lem_20031 hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := aux_le_lem_1954 hX hμ
  obtain ⟨r, A, hr, hA, hind, h_step_6147⟩ := aux_lem_11871 y D (fun ι _ A hι hA h_step_32633 =>
    mvpoly_option_ne_zero_of_card_lem hS T y ((D + 1) ^ card μ) hT hs h_step_24001 hX hμ hy₀ hM ι A hι hA h_step_32633)
  set z := aux_sym_198 A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs2459.aux_lem_33265 (fun x hx => aux_lem_24287 h_step_6147 hx) hint
  have hzs : ∀ i, AuxNs302 X (L₀ + aux_sym_4185 a 1) T (z i) := fun i => of_card_lem_58 hS T y A _ hT hs h_step_24001 hX hμ hy₀ hA hM i
  have h_step_41482 : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨aux_sym_5771, h_step_14336, h_step_6540, hPz⟩ := (hS a X (L₀ + aux_sym_4185 a 1) s K (Fin r) T z hT hs (h_step_24001.trans (Nat.le_add_right _ _))
    hX h_step_41482 hzs).2 b (aux_lem_20031 hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set aux_sym_3623 := MvPolynomial.map (Int.castRingHom ℚ) aux_sym_5771 with h_step_10685
  have h_step_49099 : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have h_step_5017 : aux_sym_3623 ≠ 0 := fun h => h_step_14336 (h_step_49099 _ (by rw [← h_step_10685, h, map_zero]))
  have h_step_8840 : aeval (fun o : Option (Fin r) => o.elim b z) aux_sym_3623 = 0 := by
    rw [h_step_10685, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, h_step_18222, h_step_52881, hW⟩ := mvpoly_poly_eq_zero_lem_8 z b hind hbz aux_sym_3623 h_step_8840
  have aux_sym_6200 : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, h_step_52881.coeff_natDegree]
    simp
  have h_step_48554 : aux_sym_3623.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans h_step_6540.1
  have h_step_16 : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := h_step_18222
    have h_step_30850 : W ≠ 0 := by rintro rfl; exact h_step_5017 (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact h_step_5017 (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain h_step_30850 hV0
    rw [← hV] at this
    omega
  have h_step_19400 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_step_41288 : ∀ α, aux_sym_4157.ht (aux_sym_3623.coeff α) ≤ D * Real.log X := by
    intro α
    rw [h_step_10685, MvPolynomial.coeff_map, eq_intCast]
    have hle : (aux_sym_5771.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ h_step_6540.2
      by_cases hα : α ∈ aux_sym_5771.support
      · exact Finset.single_le_sum (f := fun β => (aux_sym_5771.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (aux_le_lem_4174 _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have h_step_20818 := hFH a D ℚ (Option (Fin r)) aux_sym_3623 W (D * Real.log X) hcard h_step_5017 h_step_48554 h_step_41288 h_step_18222 aux_sym_6200
  generalize hG : (AuxNs391.aux_sym_6031 a)^[81] = G at h_step_20818
  have h_step_4260 : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (h_step_26971 a).2.1 81 b
  have h_step_8519 : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) h_step_19400; linarith)
  obtain ⟨N, aux_sym_7093, hN, h_step_52757, h_step_6975, h_step_41346⟩ := mvpoly_lem W (a + 1) D _ h_step_8519
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) h_step_16 h_step_20818
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have aux_sym_2961 : mvpolyCoeffSumDef_18 aux_sym_7093 ≤ X ^ e := by
    have h1 := exp_le_of_log_lem_4 hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (mvpolyCoeffSumDef_18 aux_sym_7093 : ℝ) ≤ (X : ℝ) ^ e := by
      refine h_step_41346.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := aux_lem_19674 G h_step_4123 h_step_4260
  have h_step_56126 : aux_sym_270 X e aux_sym_7093 := ⟨h_step_6975.trans hfin.1, aux_sym_2961⟩
  set Q := optionEquivLeft ℤ (Fin r) aux_sym_7093 with h_step_49587
  set ψ := (aeval (aux_sym_1537 A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [h_step_49587, mvpoly_eq_of_ring_hom_option_lem, h_step_52757, map_mul, optionEquivLeft_C]
  have h_step_15189 : Q.leadingCoeff = C (N : ℤ) := by
    apply h_step_49099 (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (h_step_49099 (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, h_step_52881.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have h_step_2176 : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have h_step_12645 : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + aux_sym_4185 a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨h_step_21559, aux_sym_9943⟩ := poly_coeff_le_of_mvpoly_lem aux_sym_7093 h_step_56126
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (h_step_21559.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [h_step_15189, h_step_2176]; exact h_step_12645), h_step_15189, h_step_2176]
  · rw [Polynomial.coeff_map]
    have hsub := (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (aux_sym_1537 A) (aux_sym_9943 k)
      (of_card_lem_12 A Nat.one_le_two_pow hA hM)
    exact (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, aeval_eq_lem_134, hz]
    rw [Polynomial.eval₂_map, hcomp, aeval_eval_of_mvpoly_lem_8, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, h_step_52757,
      map_mul, hW, mul_zero]

end aux_sym_5167.V.AuxNs1303
