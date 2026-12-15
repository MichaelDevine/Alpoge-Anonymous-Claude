import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.CoreArithmetic.CombinatoricsGraphNs184MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {X a b : ℝ} {e f : ℕ} (x : 2 ≤ X)
include x
theorem abs_le_lem_986 (p : a ≤ X ^ e) (q : b ≤ X ^ f) : a + b ≤ X ^ (e + f + 1) := by
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_right e f)
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_left f e)
  rw [pow_succ]; nlinarith [pow_pos (two_pos.trans_le x) (e + f)]
theorem linear_recurrence_le_lem_46 (p : a ≤ X ^ e) (q : b ≤ X ^ f) (o : 0 ≤ b := by positivity) : a * b ≤ X ^ (e + f) :=
  pow_add X e f ▸ mul_le_mul p q o (pow_pos (two_pos.trans_le x) e).le
theorem linear_recurrence_le_lem_88 (c : ℕ) : (c : ℝ) ≤ X ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le x c)
omit x in
theorem card_ne_zero_lem_44 (p : a ≤ X ^ e) (k : ℕ) (o : 0 ≤ a := by positivity) : a ^ k ≤ X ^ (e * k) := pow_mul X e k ▸ pow_le_pow_left₀ o p k
end
theorem core_arithmetic_le_lem_1162 {G β : Type} [Group G] [Finite β] (H : Subgroup G) (f : G → β) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ Nat.card β := by
  have i : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective _ i⟩
theorem card_zmod_exists_lem_12 (n N : ℕ) : Nat.card (CoreArithmeticNs1920 n (ZMod N)) = N ^ n ^ 2 := (Nat.card_congr of.symm).trans (by simp [Nat.card_fun, ← pow_mul, pow_two])
theorem linear_recurrence_exists_lem_104 {α : Type} {S : Set α} (f : α → ℕ) {n : ℕ} (h : ∀ a, f a ≤ n) (o : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a :=
  have b : BddAbove (f '' S) := ⟨n, by rintro _ ⟨a, -, rfl⟩; exact h a⟩
  let ⟨a, p, e⟩ := Nat.sSup_mem (o.image f) b; ⟨a, p, fun c q => (le_csSup b ⟨c, q, rfl⟩).trans_eq e.symm⟩
theorem matrix_zmod_iff_lem_18 {n N : ℕ} (o : 0 < N) {A B : CoreArithmeticNs1920 n ℤ} :
    MatrixLinearNs774 N A B ↔ ∀ (l : ℕ) [Fact l.Prime], ArtinGaloisNs2372 ‖(N : ℚ_[l])‖ (core_arithmetic_eq_lem_218 (l := l) (matrixMatrixDef_106 A) - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 B)) := by
  have e : ∀ (l : ℕ) [Fact l.Prime], core_arithmetic_eq_lem_218 (l := l) (matrixMatrixDef_106 A) - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 B) = (matrixMatrixDef_106 (A - B)).map (Rat.castHom _) := fun l _ =>
    Matrix.ext fun i j => by simp [core_arithmetic_eq_lem_218, matrixMatrixDef_106]
  have := matrix_iff_lem_156 (A := matrixMatrixDef_106 (A - B)) N (by positivity) (r := fun l => ‖(N : ℚ_[l])‖) fun l => by simp
  refine ⟨fun h l p => ?_, fun h i j => ?_⟩
  · choose c h using h
    rw [e]; exact this.2 ⟨of c, Matrix.ext fun i j => by simp [matrixMatrixDef_106, h]⟩ ⟨l, p.out⟩
  · obtain ⟨c, h⟩ := this.1 fun l => by rw [← e]; exact h l
    exact ⟨c i j, by exact_mod_cast (show (N : ℚ) * (c i j : ℚ) = ((A - B) i j : ℤ) from congrFun₂ h i j).symm⟩
theorem linear_recurrence_iff_lem_16 {k : AlgClosureLoc10} {σ : LinearRecurrenceNs94} : σ ∈ IsPolynomialRingsEqPred380 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
theorem linear_recurrence_le_lem_58 {k k' : AlgClosureLoc10} (h : k ≤ k') : IsPolynomialRingsEqPred380 k' ≤ IsPolynomialRingsEqPred380 k := fixingSubgroup_antitone _ _ h
theorem sum_exists_of_lin_indep_lem (k : AlgClosureLoc10) [FiniteDimensional ℚ k] : NumberField k := ⟨⟩
section
variable {k : AlgClosureLoc10} {A B : Subgroup (IsPolynomialRingsEqPred380 k)} {r r' : ℕ}
def CoreArithmeticNs112 (A : Subgroup (IsPolynomialRingsEqPred380 k)) : Prop := ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ ∀ σ : IsPolynomialRingsEqPred380 k, σ.1 ∈ IsPolynomialRingsEqPred380 k' → σ ∈ A
def SchemesCurvesNs752 (r : ℕ) (A : Subgroup (IsPolynomialRingsEqPred380 k)) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : IsPolynomialRingsEqPred380 k), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1728 O σ.1 → σ ∈ A
theorem CoreArithmeticNs112.convex_measure_prop_lem_8 (a : CoreArithmeticNs112 A) (b : CoreArithmeticNs112 B) : CoreArithmeticNs112 (A ⊓ B) := by
  obtain ⟨⟨k₁, _, a⟩, k₂, _, b⟩ := And.intro a b
  exact ⟨k₁ ⊔ k₂, inferInstance, fun σ h => ⟨a σ (linear_recurrence_le_lem_58 le_sup_left h), b σ (linear_recurrence_le_lem_58 le_sup_right h)⟩⟩
theorem CoreArithmeticNs112.mono (a : CoreArithmeticNs112 A) (h : A ≤ B) : CoreArithmeticNs112 B := a.imp fun _ a => ⟨a.1, fun σ b => h (a.2 σ b)⟩
theorem SchemesCurvesNs752.mono (a : SchemesCurvesNs752 r A) (h : A ≤ B) (d : r ∣ r') : SchemesCurvesNs752 r' B := fun q O σ p n v i => h (a q O σ p (mt (·.trans d) n) v i)
theorem linear_recurrence_exists_lem_56 {N : Subgroup LinearRecurrenceNs94} (a : ArtinGaloisNs1938 r N) (d : r ∣ r') : ArtinGaloisNs1938 r' N := fun q O σ p n => a q O σ p (mt (·.trans d) n)
theorem linear_recurrence_exists_lem_24 (h_step_hyp_24102 : IsDiscrFinrankEqPred) (k : AlgClosureLoc10) [FiniteDimensional ℚ k] : ∃ r, 0 < r ∧ ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k) :=
  have := sum_exists_of_lin_indep_lem k; ⟨_, Int.natAbs_pos.2 (discr_ne_zero k), (h_step_hyp_24102 k).2⟩
theorem CoreArithmeticNs112.IsArtinGaloisLtPred2 (h_step_hyp_24102 : IsDiscrFinrankEqPred) (a : CoreArithmeticNs112 A) : A.index ≠ 0 := by
  obtain ⟨k', _, a⟩ := a
  have := sum_exists_of_lin_indep_lem k'
  have : (IsPolynomialRingsEqPred380 k').FiniteIndex := ⟨(h_step_hyp_24102 k').1 ▸ finrank_pos.ne'⟩
  exact (Subgroup.finiteIndex_of_le (H := (IsPolynomialRingsEqPred380 k').subgroupOf (IsPolynomialRingsEqPred380 k)) a).index_ne_zero
theorem norm_iff_lem (mvpoly_poly_deriv_eq_lem_24 : FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) : ∃ c : ℕ, ∀ (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (A : Subgroup (IsPolynomialRingsEqPred380 k)) (τ : IsPolynomialRingsEqPred380 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → CoreArithmeticNs112 A → ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k) → SchemesCurvesNs752 r A → ∃ (p : ℕ) (v : ArtinGaloisNs2550 p), ∃ g ∈ A, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := mvpoly_poly_deriv_eq_lem_24.imp fun c h k _ A τ r n abelianHeightsDef_526 ⟨k', _, o⟩ u u' => by
  have := sum_exists_of_lin_indep_lem k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (IsPolynomialRingsEqPred380 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, linear_recurrence_le_lem_58 le_sup_left m⟩, o _ (linear_recurrence_le_lem_58 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) abelianHeightsDef_526
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (h_step_hyp_24102 k).1] using f⟩
end
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} (R : ArtinGaloisNs2828 C k y) {M N : ℕ} {σ τ s : IsPolynomialRingsEqPred380 k}
theorem matrixLinearDef_800 (l : ℕ) [Fact l.Prime] (σ : IsPolynomialRingsEqPred380 k) : matrixDef_514 D.L (R.ϱ l σ) := (R.ex σ).elim fun u h => (R.lim σ u h l).1
variable {R}
theorem linear_recurrence_eq_lem_188 (h : R.ArtinGaloisNs2926 N σ τ) (a b : IsPolynomialRingsEqPred380 k) : R.ArtinGaloisNs2926 N (a * σ * b) (a * τ * b) := fun l _ => by
  have := (MatrixLinearNs2280.mul (v := polynomialRingsDef_1212 l) (matrixLinearDef_800 R l a).2.1 (h l) one_pos.le (norm_nonneg _)).mul (matrixLinearDef_800 R l b).2.1 (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
theorem linear_recurrence_eq_lem_396 (h : R.ArtinGaloisNs2926 N σ τ) : R.ArtinGaloisNs2926 N τ σ := fun l _ => neg_sub (R.ϱ l σ) _ ▸ matrix_eq_lem_1926 (v := polynomialRingsDef_1212 l) (h l)
theorem linear_recurrence_eq_lem_76 (h : R.ArtinGaloisNs2926 N σ τ) (h' : R.ArtinGaloisNs2926 N τ s) : R.ArtinGaloisNs2926 N σ s := fun l _ =>
  sub_add_sub_cancel (R.ϱ l σ) (R.ϱ l τ) _ ▸ MatrixLinearNs2280.add (v := polynomialRingsDef_1212 l) (h l) (h' l)
variable (R) in
def K (N : ℕ) : Subgroup (IsPolynomialRingsEqPred380 k) where
  carrier := {σ | R.ArtinGaloisNs2926 N σ 1}
  one_mem' l _ i j := by simp
  mul_mem' {a b} p q := linear_recurrence_eq_lem_76 (by simpa using linear_recurrence_eq_lem_188 p 1 b) q
  inv_mem' {a} p := linear_recurrence_eq_lem_396 (by simpa using linear_recurrence_eq_lem_188 p a⁻¹ 1)
instance : (K R N).Normal := ⟨fun a p g => show R.ArtinGaloisNs2926 _ _ 1 by simpa using linear_recurrence_eq_lem_188 p g g⁻¹⟩
theorem linear_recurrence_iff_lem_100 : R.ArtinGaloisNs2926 N σ τ ↔ τ⁻¹ * σ ∈ K R N :=
  ⟨fun h => show R.ArtinGaloisNs2926 _ _ 1 by simpa using linear_recurrence_eq_lem_188 h τ⁻¹ 1, fun h => by simpa using linear_recurrence_eq_lem_188 h τ 1⟩
theorem core_arithmetic_ne_lem_180 (h : M ∣ N) : K R N ≤ K R M := fun _ a l _ i j => (a l i j).trans (norm_le_lem_882 h)
theorem prime_norm_iff_lem_2 {l j : ℕ} [Fact l.Prime] (h : σ ∈ K R (l ^ j)) : ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ j) (R.ϱ l σ - 1) := by simpa using h l
theorem sum_ne_zero_of_abs_lem {n l : ℕ} [Fact l.Prime] {r : ℝ} {X Y A B : CoreArithmeticNs1920 n ℚ_[l]} (p : ArtinGaloisNs2372 r (X - A)) (q : ArtinGaloisNs2372 r (Y - B)) : ArtinGaloisNs2372 r (X - Y) ↔ ArtinGaloisNs2372 r (A - B) :=
  ⟨fun h => (by abel : -(X - A) + (X - Y) + (Y - B) = A - B) ▸ (MatrixLinearNs2280.add (v := polynomialRingsDef_1212 l) (matrix_eq_lem_1926 p) h).add q, fun h =>
    (by abel : X - A + (A - B) + -(Y - B) = X - Y) ▸ (MatrixLinearNs2280.add (v := polynomialRingsDef_1212 l) p h).add (matrix_eq_lem_1926 q)⟩
theorem prime_iff_lem_24 (o : 0 < N) {u} (h : C.SchemesCurvesNs244 σ.1 y y u) : σ ∈ K R N ↔ MatrixLinearNs774 N (u N) 1 := (forall₂_congr fun (l : ℕ) (_ : Fact l.Prime) => by
  exact sum_ne_zero_of_abs_lem ((R.lim σ u h l).2 N o) fun i j => by simp [core_arithmetic_eq_lem_218, matrixMatrixDef_106, one_apply]).trans (matrix_zmod_iff_lem_18 o).symm
variable (R)
theorem linear_recurrence_ne_zero_lem_38 (o : 0 < N) : (K R N).index ≠ 0 ∧ (K R N).index ≤ N ^ D.n ^ 2 := by
  choose u h using R.ex
  have : NeZero N := ⟨o.ne'⟩
  exact card_zmod_exists_lem_12 D.n N ▸ core_arithmetic_le_lem_1162 _ (fun σ => (u σ N).map Int.cast) fun a b e => linear_recurrence_iff_lem_100.1 fun l _ =>
    (sum_ne_zero_of_abs_lem ((R.lim b _ (h b) l).2 N o) ((R.lim a _ (h a) l).2 N o)).2 ((matrix_zmod_iff_lem_18 o).1 (fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)) l)
theorem linear_recurrence_eq_lem_664 (o : 0 < N) : CoreArithmeticNs112 (K R N) := (R.val_lt_lem_294 N o).imp fun _ a => ⟨a.1, fun σ m => (a.2 σ m).elim fun _ b => (prime_iff_lem_24 o b.1).2 b.2⟩
end
section
variable {n : ℕ} {F : Type} [Field F]
theorem IsMatrixCoeffMatrixEqZeroPred {A : Type} [Ring A] {ε a b c d : A} (e : ε * ε = ε) (p : Commute ε a) (q : Commute ε c) :
    (ε * a + (1 - ε) * c) * (ε * b + (1 - ε) * d) = ε * (a * b) + (1 - ε) * (c * d) := by
  have r : ∀ x, ε * (ε * x) = ε * x := fun x => by rw [← mul_assoc, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← p.left_comm, ← q.left_comm, r]; abel
theorem linear_recurrence_eq_lem_544 {A : Type} [Ring A] {ε a : A} (e : ε * ε = ε) (p : Commute ε a) (b : A) :
    (ε * a + (1 - ε)) * (ε * b + (1 - ε)) = ε * (a * b) + (1 - ε) := by
  simpa only [mul_one] using IsMatrixCoeffMatrixEqZeroPred (b := b) (d := 1) e p (Commute.one_right ε)
theorem poly_eq_lem_54 {F' : Type} [Field F'] (i : F →+* F') (A : CoreArithmeticNs1920 n F) (P : Polynomial F) :
    (Polynomial.aeval A P).map i = Polynomial.aeval (A.map i) (P.map i) :=
  Polynomial.map_aeval_eq_aeval_map (ψ := i.mapMatrix) (RingHom.ext fun x => Matrix.ext fun a b => by
    simp [algebraMap_matrix_apply, apply_ite i]) P A
theorem artin_galois_mem_lem_616 {F' : Type} [Field F'] (i : F →+* F') {A x : CoreArithmeticNs1920 n F} (h : x ∈ Algebra.adjoin F {A}) : x.map i ∈ Algebra.adjoin F' {A.map i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (poly_eq_lem_54 i A P).symm⟩
theorem matrix_le_of_prime_lem {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (A : CoreArithmeticNs1920 n ℚ) : (core_arithmetic_eq_lem_218 A).map i = polynomial_rings_eq_of_matrix_lem_166 A := Matrix.ext fun _ _ => map_ratCast i _
variable {ε g : CoreArithmeticNs1920 n ℂ}
theorem poly_card_ncard_le_lem (g : CoreArithmeticNs1920 n ℂ) : poly_exists_lem_4 g ≤ n := by
  classical
  rw [poly_exists_lem_4, show spectrum ℂ g = ↑g.charpoly.roots.toFinset from Set.ext fun x => by
    simp [mem_spectrum_iff_isRoot_charpoly, g.charpoly_monic.ne_zero], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
theorem linear_recurrence_eq_lem_270 (e : ε * ε = ε) (c : Commute ε g) (u : IsUnit g) (t : PolynomialRingsStruct214 g) {m : ℕ} (o : 0 < m) :
    poly_exists_lem_4 (ε * g ^ m + (1 - ε)) = poly_exists_lem_4 (ε * g + (1 - ε)) := by
  have p : ∀ m : ℕ, ε * g ^ m + (1 - ε) = (ε * g + (1 - ε)) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_succ', ← h, linear_recurrence_eq_lem_544 e c]
  have s : ∀ μ ∈ spectrum ℂ (ε * g + (1 - ε)), ∃ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, z.1 = μ := fun μ a => by
    obtain rfl | d := eq_or_ne μ 1
    · exact ⟨1, one_mem _, rfl⟩
    have : μ ∈ spectrum ℂ g := fun b => a <| by
      have k := (Algebra.commutes μ ε).symm
      have := IsMatrixCoeffMatrixEqZeroPred (b := algebraMap ℂ _ μ - 1) (d := algebraMap ℂ _ μ - g) e (Commute.sub_right k c) (Commute.sub_right k (.one_right ε))
      rw [show ε * (algebraMap ℂ _ μ - g) + (1 - ε) * (algebraMap ℂ _ μ - 1) = algebraMap ℂ _ μ - (ε * g + (1 - ε)) by noncomm_ring,
        show algebraMap ℂ (CoreArithmeticNs1920 n ℂ) μ - 1 = algebraMap ℂ _ (μ - 1) by simp, Algebra.commutes (μ - 1), ← add_mul, add_sub_cancel, one_mul] at this
      have w := (isUnit_iff_isUnit_det _).1 (this ▸ IsUnit.mul b ((sub_ne_zero.2 d).isUnit.map _))
      rw [det_mul] at w
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left w)
    exact ⟨.mk0 μ (spectrum.ne_zero_of_mem_of_unit (a := u.unit) this), Subgroup.subset_closure this, rfl⟩
  rw [p, poly_exists_lem_4, spectrum.map_pow_of_pos _ o]
  refine Set.InjOn.ncard_image fun μ a ν b h => ?_
  obtain ⟨⟨z, a', rfl⟩, w, b', rfl⟩ := And.intro (s μ a) (s ν b)
  exact congrArg Units.val (div_eq_one.1 (t _ (div_mem a' b') (isOfFinOrder_iff_pow_eq_one.2 ⟨m, o, by
    rw [div_pow, div_eq_one]; exact Units.ext h⟩)))
theorem linear_recurrence_eq_lem_522 {W A B : CoreArithmeticNs1920 n ℂ} (u : IsUnit W) (c : Commute ε W) (h : W * A = B * W) : poly_exists_lem_4 (ε * B + (1 - ε)) = poly_exists_lem_4 (ε * A + (1 - ε)) := by
  obtain ⟨W, rfl⟩ := u
  rw [poly_exists_lem_4, poly_exists_lem_4, ← spectrum.units_conjugate (u := W) (a := ε * A + _), (W.mul_inv_eq_iff_eq_mul (c := ε * B + (1 - ε))).2]
  rw [mul_add, add_mul, mul_assoc, ← h, c.left_comm, mul_sub, sub_mul, c.eq, mul_one, one_mul]
open MvPolynomial in
theorem linear_recurrence_ne_zero_of_mvpoly_poly_lem (h : IsMvpolyPolyMatrixIffPred2) (ε : CoreArithmeticNs1920 n ℂ) : ∃ d, ∀ g : CoreArithmeticNs1920 n ℂ, ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ d ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : CoreArithmeticNs1920 n ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → poly_exists_lem_4 (ε * g + (1 - ε)) ≤ poly_exists_lem_4 (ε * g' + (1 - ε)) := by
  choose 𝒬 q using h n
  choose s s1 s2 using fun m => (Submodule.fg_span_iff_fg_span_finset_subset (𝒬 m)).1 (IsNoetherian.noetherian (Ideal.span (𝒬 m)))
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : CoreArithmeticNs1920 n ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  refine ⟨(Finset.range n).sup fun m => (s m).sup fun Q => (f Q).totalDegree, fun g => ?_⟩
  obtain o | ⟨m, o⟩ := (poly_exists_lem_4 (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ s m, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q m ℂ _).2 fun Q a => (Submodule.span_le (p := RingHom.ker (aeval _))).2 c ((s2 m).le (Submodule.subset_span a)))
      (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  exact ⟨f Q, Finset.le_sup_of_le (Finset.mem_range.2 (o.ge.trans (poly_card_ncard_le_lem _))) (Finset.le_sup (f := fun Q => (f Q).totalDegree) a), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q m ℂ _).1 d Q (s1 m a))))⟩
end
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} {R : ArtinGaloisNs2828 C k y} {σ : IsPolynomialRingsEqPred380 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) {ε : CoreArithmeticNs1920 D.n ℂ}
theorem prime_mem_lem_6 (log : IsPolynomialRingsEqPred1598) (h : σ ∈ K R (l ^ 2)) {a} (p : MatrixLinearNs1324 D.L (R.ϱ l σ) a) : R.ϱ l σ ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a} :=
  ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).2 a p).2.2 fun a b => (prime_norm_iff_lem_2 h a b).trans_lt (by
    rw [← Padic.norm_p]; exact pow_lt_self_of_lt_one₀ (fin_place_log_lt_lem (Fact.out : l.Prime).pos) Padic.norm_p_lt_one one_lt_two)
theorem linear_recurrence_lt_lem_12 (log : IsPolynomialRingsEqPred1598) (h : σ ∈ K R (l ^ 2)) (e : MatrixLinearNs120 D ε) : Commute ε ((R.ϱ l σ).map i) :=
  (log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).1.elim fun _ p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (artin_galois_mem_lem_616 i (prime_mem_lem_6 log h p)) (by rw [matrix_sum_eq_lem_132]; exact e.2.1 _)
theorem linear_recurrence_eq_lem_260 (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h : σ ∈ K R (l ^ 2)) (e : MatrixLinearNs120 D ε) {m : ℕ} (o : 0 < m) :
    matrixDef_726 i ε (R.ϱ l (σ ^ m)) = matrixDef_726 i ε (R.ϱ l σ) := by
  rw [matrixDef_726, map_pow, Matrix.map_pow]
  exact linear_recurrence_eq_lem_270 e.1 (linear_recurrence_lt_lem_12 i log h e) ((matrixLinearDef_800 R l σ).1.1.map i.mapMatrix) ((mvpoly_poly_eq_lem_1152 _).1 l i _ (prime_norm_iff_lem_2 h)) o
theorem matrix_mem_lem_218 {W : CoreArithmeticNs1920 D.n ℚ_[l]} (h : PolynomialRingsChainNs4 D W) : ∀ ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D, Commute (polynomial_rings_eq_of_matrix_lem_166 ω) (W.map i) := fun ω a => by
  rw [← matrix_le_of_prime_lem i]; exact Commute.map (h ω a).symm i.mapMatrix
theorem linear_recurrence_eq_lem_414 (h_step_hyp_59162 : IsSubmoduleSumIffPred4) {W : CoreArithmeticNs1920 D.n ℚ_[l]} (h : PolynomialRingsChainNs4 D W) (e : MatrixLinearNs120 D ε) : Commute ε (W.map i) := by
  obtain ⟨s, a, -, b, -⟩ := (h_step_hyp_59162 D).2
  exact Commute.span_left (by rintro _ ⟨ω, c, rfl⟩; exact matrix_mem_lem_218 i h ω c) ε (b.le (Submodule.subset_span ((a ε).2 e)))
theorem linear_recurrence_eq_lem_868 (h_step_hyp_59162 : IsSubmoduleSumIffPred4) {W : CoreArithmeticNs1920 D.n ℚ_[l]} {δ : CoreArithmeticNs1920 D.n ℚ} {c e : ℕ} (u : matrixDef_514 D.L W) (h : PolynomialRingsChainNs4 D W) (p : W * core_arithmetic_eq_lem_218 δ ^ e = R.ϱ l σ ^ c * W)
    (q : MatrixLinearNs120 D ε) (j : ℕ) : matrixDef_726 i ε (R.ϱ l (σ ^ (c * j))) = poly_exists_lem_4 (ε * polynomial_rings_eq_of_matrix_lem_166 δ ^ (e * j) + (1 - ε)) :=
  linear_recurrence_eq_lem_522 (u.1.1.map i.mapMatrix) (linear_recurrence_eq_lem_414 i h_step_hyp_59162 h q) (by
    rw [← matrix_le_of_prime_lem i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact ((SemiconjBy.pow_right p j).map i.mapMatrix).eq)
end
theorem matrix_linear_eq_lem_192 (val_iff_lem_160 : MvpolyPolyMatrixStruct6) (ne : IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ,
    ∀ {C : D.LinearRecurrenceNs6} {k y} (R : ArtinGaloisNs2828 C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (IsPolynomialRingsEqPred380 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, MatrixLinearNs120 D ε → ∀ τ ∈ K R (l ^ 2), matrixDef_726 i ε (R.ϱ l τ) ≤ matrixDef_726 i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (h_step_hyp_59162 D).2
  choose d Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using linear_recurrence_ne_zero_of_mvpoly_poly_lem (n := D.n) ne
  refine (val_iff_lem_160 (Fin D.n) l (s.sup d) s.card).imp fun c h C k y R i G G₂ g₀ m p p' nm primeDef_258 => ?_
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), matrixDef_726 i ε (R.ϱ l τ) ≤ matrixDef_726 i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := linear_recurrence_exists_lem_104 (S := K R (l ^ 2)) (fun τ => matrixDef_726 i ε (R.ϱ l τ)) (fun _ => poly_card_ncard_le_lem _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero primeDef_258 τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (linear_recurrence_eq_lem_260 i mvpoly_poly_eq_lem_1152 log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨primeDef_258⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, polynomial_rings_le_lem_1056, e0, polynomial_rings_exists_lem_148, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => prime_norm_iff_lem_2 (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨(witt_subspace_eq_lem_336 _ _).trans (Finset.le_sup (s.equivFin.symm j).2), g (s.equivFin.symm j), core_arithmetic_exists_lem_182 _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, polynomial_rings_exists_lem_148 _ b.1 fun u v => (prime_norm_iff_lem_2 b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ polynomial_rings_le_lem_1056
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (matrix_linear_ne_zero_lem_334 ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end PureShimura.ArtinGaloisNs896.B
