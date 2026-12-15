import Proofs.PolynomialRings.CMvpolyPolyEq
import Proofs.PolynomialRings.ArtinGaloisNs2890MatrixLinearNs2246
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs MvPolynomial MatrixLinearNs184
noncomputable section

theorem artin_galois_eq_lem_8700 {R V : Type} [Field R] [MulAction R V] {F : V → V} {d : ℕ} (h : ∀ (c : R) x, F (c • x) = c ^ d • F x)
    (n : ℕ) (c : R) (x : V) : F^[n] (c • x) = c ^ d ^ n • F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {P P' : ArtinGaloisNs1088 k 2}
theorem prime_tot_deg_sum_exists_lem (G : MatrixLinearNs2040 k 2) : PolynomialRingsNs232 G → ∃ (r : ℕ) (C : Fin r → ArtinGaloisNs1088 k 2), ∑ i, (C i).e ≤ G.totalDegree ∧
    (∀ i, (C i).H ∣ G) ∧ (∀ Q, Prime Q → Q ∣ G → ∃ i, Q ∣ (C i).H) ∧ ∀ i j, (C i).H ∣ (C j).H → i = j := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, (·.elim0),
      fun Q a b => absurd (isUnit_of_dvd_unit b hx) a.not_isUnit, (·.elim0)⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2, h3, h4⟩ := ih (h.polynomial_rings_eq_lem_88 (dvd_mul_left _ _))
    rw [totalDegree_mul_of_isDomain hp.ne_zero ha]
    by_cases e : p ∣ a
    · exact ⟨r, C, by omega, fun i => (h2 i).mul_left p,
        fun Q s t => h3 Q s ((s.dvd_or_dvd t).elim (·.trans e) id), h4⟩
    obtain ⟨P, h5⟩ := artin_galois_eq_of_prime_lem_122 (h.polynomial_rings_eq_lem_88 (dvd_mul_right _ _)) hp
    have n : ∀ i, ¬ P.H ∣ (C i).H := fun i s => e ((h5.symm.dvd.trans s).trans (h2 i))
    refine ⟨r + 1, Fin.cons P C, ?_, Fin.cases (h5.dvd.mul_right a) fun i => (h2 i).mul_left p, fun Q s t =>
      (s.dvd_or_dvd t).elim (fun u => ⟨0, u.trans h5.symm.dvd⟩) fun u => (h3 Q s u).elim fun i v => ⟨i.succ, v⟩,
      Fin.cases (Fin.cases (fun _ => rfl) fun j s => absurd s (n j)) fun i => Fin.cases
        (fun s => absurd (((C i).prime_eq_lem_242.associated_of_dvd P.prime_eq_lem_242 s).symm.dvd) (n i))
        fun j s => congrArg _ (h4 i j s)⟩
    rw [Fin.sum_univ_succ]
    exact add_le_add (totalDegree_le_of_dvd_of_isDomain h5.dvd hp.ne_zero) h1
theorem polynomial_rings_eq_zero_of_card_lem_2 {A : MatrixLinearNs2040 k 2} {r : ℕ} (hA : A.IsHomogeneous r) (S : Finset (Place k P.Φ)) (h : r * P.e < S.card)
    (hS : ∀ v ∈ S, ∃ x, v.CoreArithmeticNs2600 P.y x ∧ eval x A = 0) : aeval P.y A = 0 := by_contra fun n => h.not_ge (by
  have := card_le_lem_814 hA n S fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).elim fun x s => (s.1.polynomial_rings_iff_lem_258 hA).2 s.2
  rw [← P.polynomial_rings_iff_lem_178] at this
  exact_mod_cast this)
theorem polynomial_rings_exists_of_card_tot_deg_lem {ι : Type} (t : Finset ι) (C : ι → ArtinGaloisNs1088 k 2) (h : ∀ i ∈ t, ∀ j ∈ t, (C i).H ∣ (C j).H → i = j)
    {G : MatrixLinearNs2040 k 2} (hG : PolynomialRingsNs232 G) (lt : G.totalDegree < t.card) : ∃ i ∈ t, aeval (C i).y G ≠ 0 := by
  by_contra n
  have h1 := totalDegree_le_of_dvd_of_isDomain (Finset.prod_dvd_of_isRelPrime (t := t) (s := fun i => (C i).H)
    (fun i a j b e => (C i).prime_eq_lem_242.irreducible.isRelPrime_iff_not_dvd.2 fun s => e (h i a j b s))
    fun i a => ((C i).polynomial_rings_iff_lem_186 hG.2).1 (by_contra fun s => n ⟨i, a, s⟩)) hG.1
  rw [(IsHomogeneous.prod t _ (fun i => (C i).e) fun i _ => (C i).prime_eq_lem_116.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun i _ => (C i).prime_eq_lem_116.1)] at h1
  have h2 := Finset.card_nsmul_le_sum t (fun i => (C i).e) 1 fun i _ => (C i).polynomial_rings_lt_lem_40
  rw [smul_eq_mul] at h2
  omega
theorem primeCardDef {g : PolynomialRingsNs.ArtinGaloisNs82 k 2} (o : Over g P' P) (n' : ¬ IsSqrtPrimeLePred P') (n : ¬ IsSqrtPrimeLePred P) {U : Finset (Place k P.Φ)} (hU : U.card = 3)
    {G : MatrixLinearNs2040 k 2} {r : ℕ} (hG : G.IsHomogeneous r) (h0 : aeval P'.y G ≠ 0)
    (h : ∀ v, tensor_liouville_le_lem_2 o.φ v ∈ U → v.PolynomialRingsNs2168 P'.y G 1) : artinGaloisDef_56 o.φ ≤ r * P'.e := by
  classical
  have h1 := sum_le_lem_252 o.φ (U.biUnion (abs_le_lem_6 o.φ))
  have h2 := card_le_lem_814 hG h0 (U.biUnion (abs_le_lem_6 o.φ)) fun v core_arithmetic_eq_lem_15176 => h v (by simpa using core_arithmetic_eq_lem_15176)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_biUnion fun a _ b _ e => Finset.disjoint_left.2 fun v s t =>
    e ((sum_iff_lem_32.1 s).symm.trans (sum_iff_lem_32.1 t)), complex_analytic_eq_lem_908 n, complex_analytic_eq_lem_908 n'] at h1
  simp only [sum_mem_lem_272, Finset.sum_const, hU, smul_eq_mul, nsmul_one] at h1
  rw [← P'.polynomial_rings_iff_lem_178, ← Nat.cast_mul] at h2
  omega
theorem polynomial_rings_eq_lem_1866 {g : PolynomialRingsNs.ArtinGaloisNs82 k 2} (o : Over g P' P) (n : IsSqrtPrimeLePred P) : IsSqrtPrimeLePred P' := fun O a r e => by
  obtain ⟨z, hz⟩ := polynomial_rings_exists_lem_790 P (tensor_liouville_le_lem_2 o.φ O)
  have := (matrix_linear_eq_lem_192 o.φ ⟨r, by omega, fun _ _ _ => by omega⟩ hz).1
  have := hz.neg
  exact n _ z hz.reg (by omega)
variable (g : PolynomialRingsNs.ArtinGaloisNs82 k 2) (b : ℕ)
def WittSubspaceNs304 (x : Fin 3 → k) : Prop := ∃ G : MatrixLinearNs2040 k 2, PolynomialRingsNs232 G ∧ G.totalDegree ≤ b ∧
  ∀ y, y ≠ 0 → (∃ (m n : ℕ) (c : k), g.matrix_linear_exists_lem_20^[m] y = c • g.matrix_linear_exists_lem_20^[n] x) → eval y G = 0
def IsAbsIffPred42 (P : ArtinGaloisNs1088 k 2) : Set (Place k P.Φ) := {v | ∃ x, v.CoreArithmeticNs2600 P.y x ∧ WittSubspaceNs304 g b x}
variable {g b}
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_iff_lem_26 {a : k} (a0 : a ≠ 0) (r : ℕ) (x : Fin 3 → k) : WittSubspaceNs304 g b (a • g.matrix_linear_exists_lem_20^[r] x) ↔ WittSubspaceNs304 g b x := by
  refine exists_congr fun G => and_congr_right' (and_congr_right' (forall₂_congr fun y _ => imp_congr_left
    ⟨fun ⟨m, n, c, e⟩ => ⟨m, n + r, _, by rw [e, artin_galois_eq_lem_8700 g.artin_galois_eq_lem_66, smul_smul, Function.iterate_add_apply]⟩,
      fun ⟨m, n, c, e⟩ => ⟨r + m, n, c ^ g.d ^ r * (a ^ g.d ^ n)⁻¹, ?_⟩⟩))
  rw [Function.iterate_add_apply, e, artin_galois_eq_lem_8700 g.artin_galois_eq_lem_66, artin_galois_eq_lem_8700 g.artin_galois_eq_lem_66, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ a0), ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm r]
theorem polynomial_rings_iff_lem_278 {g' : PolynomialRingsNs.ArtinGaloisNs82 k 2} {r : ℕ} (h : ∀ x : Fin 3 → k, g'.matrix_linear_exists_lem_20 x = g.matrix_linear_exists_lem_20^[r] x) (o : Over g' P' P)
    (v : Place k P'.Φ) : v ∈ IsAbsIffPred42 g b P' ↔ tensor_liouville_le_lem_2 o.φ v ∈ IsAbsIffPred42 g b P := by
  refine ⟨fun ⟨x, s, t⟩ => ⟨_, o.polynomial_rings_prop_lem_22 s, by rw [h, ← one_smul k (_^[r] x)]; exact (polynomial_rings_iff_lem_26 one_ne_zero r x).2 t⟩,
    fun ⟨x', s, t⟩ => ?_⟩
  obtain ⟨x, hx⟩ := v.polynomial_rings_exists_lem_780 P'.polynomial_rings_ne_zero_lem_176
  obtain ⟨c, rfl⟩ := (o.polynomial_rings_prop_lem_22 hx).convex_measure_mem_lem_14 s
  exact ⟨x, hx, (polynomial_rings_iff_lem_26 (left_ne_zero_of_smul s.1) r x).1 (h x ▸ t)⟩
end

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} (f : PolynomialRingsNs582 K δ) (δ0 : 0 < δ)
omit [NumberField K] in
theorem polynomial_rings_eq_lem_1162 {a : K} (a0 : a ≠ 0) {p : Fin 3 → K} (h : f.CoreArithmeticNs228 p) : f.CoreArithmeticNs228 (a • p) := by
  obtain ⟨m, n, c, lt, e⟩ := h
  have s := artin_galois_eq_lem_8700 (F := f.arithmeticAction) fun (c : K) x => _root_.funext fun i => matrix_linear_eq_lem_5798 (f.hom i) c x
  exact ⟨m, n, c * a ^ δ ^ n * (a ^ δ ^ m)⁻¹, lt, by
    rw [s, s, e, mul_smul, inv_smul_smul₀ (pow_ne_zero _ a0), smul_smul, mul_comm]⟩
omit [NumberField K] in
theorem polynomial_rings_mem_lem_64 (S : Finset (CoreArithmeticNs226 K)) (h : ∀ p ∈ S, f.CoreArithmeticNs228 p.rep) : ∃ Z : Set (CoreArithmeticNs226 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (IsPolynomialRingsExistsPred10 f) Z Z ∧ ∀ p ∈ Z, f.CoreArithmeticNs228 p.rep := by
  have h1 : (⋃ p ∈ S, Set.range fun n => (IsPolynomialRingsExistsPred10 f)^[n] p).Finite := S.finite_toSet.biUnion fun p hp => by
    obtain ⟨m, n, c, lt, e⟩ := h p hp
    obtain ⟨a, a0, e1⟩ := abs_le_lem_10 f p m
    obtain ⟨a', -, e2⟩ := abs_le_lem_10 f p n
    have matrix_linear_eq_lem_9940 : (IsPolynomialRingsExistsPred10 f)^[n] p = (IsPolynomialRingsExistsPred10 f)^[m] p := by
      rw [← ((IsPolynomialRingsExistsPred10 f)^[n] p).mk_rep, ← ((IsPolynomialRingsExistsPred10 f)^[m] p).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a' * c * a⁻¹, by rw [e1, e2, e, mul_smul, inv_smul_smul₀ a0, mul_smul]⟩
    refine ((Set.finite_lt_nat n).image fun j => (IsPolynomialRingsExistsPred10 f)^[j] p).subset (Set.range_subset_iff.2 fun j => ?_)
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j n with s | s
      · exact ⟨j, s, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' s
        rw [Function.iterate_add_apply, matrix_linear_eq_lem_9940, ← Function.iterate_add_apply]
        exact ih _ (by omega)
  have h2 : Set.MapsTo (IsPolynomialRingsExistsPred10 f) (⋃ p ∈ S, Set.range fun n => (IsPolynomialRingsExistsPred10 f)^[n] p) (⋃ p ∈ S, Set.range fun n => (IsPolynomialRingsExistsPred10 f)^[n] p) := by
    intro q hq
    obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  refine ⟨_, h1, fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, h2, fun p hp => ?_⟩
  obtain ⟨m, n, lt, e⟩ := h1.exists_lt_map_eq_of_forall_mem fun n => h2.iterate n hp
  obtain ⟨a, -, e1⟩ := abs_le_lem_10 f p m
  obtain ⟨a', a0, e2⟩ := abs_le_lem_10 f p n
  exact ⟨m, n, a'⁻¹ * a, lt, by rw [mul_smul, ← e1, e, e2, inv_smul_smul₀ a0]⟩

structure ConvexMeasureNs1988 (D : ℕ) where
  r : ℕ
  C : Fin r → ArtinGaloisNs1088 (AlgClosureLoc6 K) 2
  X : ∀ i, Finset (Place (AlgClosureLoc6 K) (C i).Φ)
  le : ∀ i, (C i).e ≤ D
  ne : ∀ i j, (C i).H ∣ (C j).H → i = j
  pre : ∀ i, ∀ v ∈ X i, ConvexMeasureConeNs2 (C i) v ∧ ∃ p, f.CoreArithmeticNs228 p ∧ v.CoreArithmeticNs2600 (C i).y (up p)
  polynomial_rings_prop_lem_664 : ∀ i, δ * D * D < (X i).card → CoreArithmeticNs2824 (C i)
  IsCombinatoricsGraphLePred60 : Fin r → Fin r
  matrix_linear_eventually_lem_124 : ∀ i, δ * D * D < (X i).card → ∃ o : Over (IsPolynomialRingsExistsPred102 f δ0) (C i) (C (IsCombinatoricsGraphLePred60 i)), ∀ v ∈ X i, tensor_liouville_le_lem_2 o.φ v ∈ X (IsCombinatoricsGraphLePred60 i)

theorem matrix_prop_lem_24 {D M : ℕ} (S : Finset (CoreArithmeticNs226 K)) (hG : ¬ GeneralPosition D {x : ArtinGaloisStruct14 K 2 | x ≠ 0 ∧ f.CoreArithmeticNs228 x})
    (hS : ∀ p ∈ S, f.CoreArithmeticNs228 p.rep) (hc : D * (M + (D ^ 2 + 1)) < S.card) : ∃ F : ConvexMeasureNs1988 f δ0 D, ∃ i, M < (F.X i).card := by
  classical
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, h_step_hyp_15942⟩ := polynomial_rings_mem_lem_64 f S hS
  obtain ⟨G, m, matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩ := not_not.1 hG
  obtain ⟨artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := PolynomialRingsNs232.tot_deg_eq_lem_24 (g1.map (algebraMap K (AlgClosureLoc6 K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (AlgClosureLoc6 K)).injective)).2 matrixLinearDef_936)
  have artin_galois_eq_lem_4184 : ∀ p ∈ Z, aeval (up p.rep) (map (algebraMap K (AlgClosureLoc6 K)) G) = 0 := fun p hp => (polynomial_rings_eq_of_mvpoly_poly_lem_460 _ _).trans (by
    rw [show eval p.rep G = 0 from by_contra (coreArithmeticDef_2204 _ ⟨p.rep_nonzero, h_step_hyp_15942 p hp⟩), map_zero])
  obtain ⟨r, C, c1, -, c2, matrix_linear_eq_lem_12938⟩ := prime_tot_deg_sum_exists_lem _ artin_galois_eq_lem_10278
  generalize map (algebraMap K (AlgClosureLoc6 K)) G = G at artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 c1 c2
  have combinatoricsGraphDef_634 : ∀ {L : Type} [Field L] [Algebra (AlgClosureLoc6 K) L] (y : Fin 3 → L), aeval y G = 0 → ∃ i, aeval y (C i).H = 0 :=
    fun y e => by
      obtain ⟨Q, a, b, c⟩ := prime_exists_of_mvpoly_poly_lem y G artin_galois_eq_lem_10278.1 e
      exact (c2 Q a b).imp fun i ⟨R, s⟩ => by rw [s, map_mul, c, zero_mul]
  have coreArithmeticDef_430 : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have prod_eq_lem_196 : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).polynomial_rings_lt_lem_40
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨X, hX⟩ : ∃ X : ∀ i, Finset (Place (AlgClosureLoc6 K) (C i).Φ), ∀ i v, v ∈ X i ↔ ∃ p ∈ Z, ArtinGaloisNs1958 (C i) v p :=
    ⟨fun i => ((matrix_linear_mem_lem_1776.biUnion fun p _ => abs_eq_lem_164 (C i) (up p.rep)).subset (t := {v | ∃ p ∈ Z, ArtinGaloisNs1958 (C i) v p})
      fun v ⟨p, a, b⟩ => Set.mem_biUnion a b.2).toFinset, fun i v => Set.Finite.mem_toFinset _⟩
  have polynomial_rings_prop_lem_664 : ∀ i, δ * D * D < (X i).card → CoreArithmeticNs2824 (C i) := fun i h σ => by
    obtain ⟨τ, a, b⟩ := hom (C i) ((algebraMap _ (C i).Φ).comp (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K)) (C i).y (by
      rw [← eval₂_map]
      refine polynomial_rings_eq_zero_of_card_lem_2 ((C i).prime_eq_lem_116.2.map _) (X i) (lt_of_le_of_lt (Nat.mul_le_mul
        ((coreArithmeticDef_430 i).trans (Nat.le_mul_of_pos_left D δ0)) (coreArithmeticDef_430 i)) h) fun v core_arithmetic_eq_lem_15176 => ?_
      obtain ⟨p, -, -, core_arithmetic_eq_lem_15176⟩ := (hX i v).1 core_arithmetic_eq_lem_15176
      have h1 := (core_arithmetic_eq_lem_15176.polynomial_rings_iff_lem_258 (C i).prime_eq_lem_116.2).1 ((Place.polynomial_rings_iff_lem_258 (C i).prime_eq_lem_116.2).2 (by
        rw [((C i).polynomial_rings_iff_lem_186 (C i).prime_eq_lem_116.2).2 dvd_rfl]; exact v.matrix_linear_eq_lem_12404 _))
      have h2 := MvPolynomial.map_eval (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K) (up p.rep) (C i).H
      rw [h1, map_zero, show (σ : AlgClosureLoc6 K →+* AlgClosureLoc6 K) ∘ up p.rep = up p.rep from _root_.funext fun i => σ.commutes _] at h2
      exact ⟨_, core_arithmetic_eq_lem_15176, h2.symm⟩) fun c x => artin_galois_ne_lem_114 (C i) c fun j => σ (x j)
    exact ⟨τ, a, fun j => by rw [b, (C i).one, inv_one, one_mul]⟩
  have IsCombinatoricsGraphLePred60 : ∀ i, ∃ j, δ * D * D < (X i).card → ∃ o : Over (IsPolynomialRingsExistsPred102 f δ0) (C i) (C j), ∀ v ∈ X i, tensor_liouville_le_lem_2 o.φ v ∈ X j := by
    intro i
    by_cases h : δ * D * D < (X i).card
    swap
    · exact ⟨i, fun a => absurd a h⟩
    obtain ⟨j, linear_recurrence_eq_lem_500⟩ := combinatoricsGraphDef_634 _ (((IsPolynomialRingsExistsPred102 f δ0).matrix_linear_eq_lem_7390 _ G).symm.trans (polynomial_rings_eq_zero_of_card_lem_2 ((IsPolynomialRingsExistsPred102 f δ0).matrix_linear_eq_lem_4342 artin_galois_eq_lem_10278.2) (X i)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left δ (artin_galois_eq_lem_1364.le.trans g2)) (coreArithmeticDef_430 i)) h) fun v core_arithmetic_eq_lem_15176 => by
        obtain ⟨p, a, -, core_arithmetic_eq_lem_15176⟩ := (hX i v).1 core_arithmetic_eq_lem_15176
        obtain ⟨c, c0, e⟩ := polynomial_rings_ne_zero_lem_392 f δ0 p
        have linear_recurrence_eq_lem_500 := artin_galois_eq_lem_4184 _ (matrix_linear_mem_lem_616 a)
        rw [e, matrix_linear_eq_lem_5798 artin_galois_eq_lem_10278.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at linear_recurrence_eq_lem_500
        exact ⟨_, core_arithmetic_eq_lem_15176, ((IsPolynomialRingsExistsPred102 f δ0).matrix_linear_eq_lem_7390 _ G).trans linear_recurrence_eq_lem_500⟩))
    obtain ⟨o⟩ := artin_galois_eq_lem_1870 _ (((C i).polynomial_rings_iff_lem_186 ((IsPolynomialRingsExistsPred102 f δ0).matrix_linear_eq_lem_4342 (C j).prime_eq_lem_116.2)).1
      (((IsPolynomialRingsExistsPred102 f δ0).matrix_linear_eq_lem_7390 _ _).trans linear_recurrence_eq_lem_500))
    refine ⟨j, fun _ => ⟨o, fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩
    obtain ⟨p, a, b, s⟩ := (hX i v).1 core_arithmetic_eq_lem_15176
    obtain ⟨c, c0, e⟩ := polynomial_rings_ne_zero_lem_392 f δ0 p
    exact (hX j _).2 ⟨_, matrix_linear_mem_lem_616 a, b.tensor_liouville_le_lem_2 (fun _ => ⟨_, rfl⟩) o (polynomial_rings_prop_lem_664 i h), e ▸ polynomial_rings_eq_zero_lem_344 (o.polynomial_rings_prop_lem_22 s) c0⟩
  choose IsCombinatoricsGraphLePred60 matrix_linear_eventually_lem_124 using IsCombinatoricsGraphLePred60
  refine ⟨⟨r, C, X, coreArithmeticDef_430, matrix_linear_eq_lem_12938, fun i v core_arithmetic_eq_lem_15176 => let ⟨p, a, b⟩ := (hX i v).1 core_arithmetic_eq_lem_15176; ⟨b.1, _, h_step_hyp_15942 p a, b.2⟩, polynomial_rings_prop_lem_664, IsCombinatoricsGraphLePred60, matrix_linear_eventually_lem_124⟩, ?_⟩
  choose c v core_arithmetic_eq_lem_15176 using fun p : S => (combinatoricsGraphDef_634 _ (artin_galois_eq_lem_4184 _ (matrix_linear_ne_zero_lem_38 _ p.2))).imp fun i e => (C i).polynomial_rings_eq_lem_5426
    (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e
  obtain ⟨i, linear_recurrence_eq_lem_500⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := M + (D ^ 2 + 1)) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ prod_eq_lem_196) hc)
  have linear_recurrence_eq_lem_320 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, ArtinGaloisNs1958 (C i) w p.1
  have linear_recurrence_eq_lem_844 := card_le_lem_616 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, ArtinGaloisNs1958 (C i) w p.1)
    (fun p => up p.1.rep) (fun p q a e => Subtype.ext (polynomial_rings_eq_lem_1100 _ _ a e)) fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
      obtain rfl := (Finset.mem_filter.1 a).2
      by_contra e
      exact b ⟨v p, artin_galois_prop_lem_1174 (core_arithmetic_eq_lem_15176 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, core_arithmetic_eq_lem_15176 p⟩, core_arithmetic_eq_lem_15176 p⟩
  have linear_recurrence_eq_lem_372 := Nat.pow_le_pow_left (coreArithmeticDef_430 i) 2
  have core_arithmetic_le_of_matrix_zmod_lem := Finset.card_le_card_of_forall_subsingleton (fun (p : S) w => ArtinGaloisNs1958 (C i) w p.1)
    (s := (Finset.univ.filter (c · = i)).filter fun p => ∃ w, ArtinGaloisNs1958 (C i) w p.1) (t := X i)
    (fun p hp => (Finset.mem_filter.1 hp).2.imp fun w s => ⟨(hX i w).2 ⟨_, matrix_linear_ne_zero_lem_38 _ p.2, s⟩, s⟩)
    fun w _ p a q b => Subtype.ext (a.2.eq b.2)
  exact ⟨i, show M < (X i).card by omega⟩

theorem polynomial_rings_exists_of_card_lem_2 {P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2} (d : CoreArithmeticNs2824 P) {S : Finset (Place (AlgClosureLoc6 K) P.Φ)} (hS : ∀ v ∈ S, ConvexMeasureConeNs2 P v) {O} (hO : O ∈ S)
    {D n : ℕ} (le : P.e ≤ D) (h : (2 * D + 3) * D * (n + 1) + 1 < S.card) :
    ∃ x, MatrixLinearNs44 P O x ∧ GeneralPosition n (mvpoly_poly_ideal_eq_zero_lem_18 x (S : Set (Place (AlgClosureLoc6 K) P.Φ))) := by
  classical
  have linear_recurrence_eq_lem_500 : (2 * P.e + 3) * P.e * (n + 1) < (S.erase O).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := O)
    have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 3) le)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt linear_recurrence_eq_lem_500)
  obtain ⟨x₀, l1, sqrtNormIntegralDef⟩ := artin_galois_exists_lem_16 P (Finset.ne_of_mem_erase hw)
  obtain ⟨x, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := artin_galois_exists_of_card_lem (hS O hO) l1 sqrtNormIntegralDef _ (Finset.notMem_erase _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) linear_recurrence_eq_lem_500) fun w hw => hS w (Finset.mem_of_mem_erase hw)
  obtain ⟨V, core_arithmetic_le_lem_6338, core_arithmetic_le_lem_4034⟩ := core_arithmetic_le_lem_1308.1.ideal_mem_of_mvpoly_poly_lem core_arithmetic_le_lem_2090 _ (Finset.notMem_erase _ _) linear_recurrence_eq_lem_500
  have core_arithmetic_le_lem_1406 : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ![a, 1] ∈ mvpoly_poly_ideal_eq_zero_lem_18 x (S : Set (Place (AlgClosureLoc6 K) P.Φ)) := fun c hc => by
    obtain ⟨w, hw, e⟩ := core_arithmetic_le_lem_4034 c hc
    obtain ⟨a, rfl⟩ := core_arithmetic_le_lem_1308.val d (hS w (Finset.mem_of_mem_erase hw)) e
    refine ⟨a, rfl, some a, ⟨w, Finset.mem_of_mem_erase hw, ?_⟩, rfl⟩
    convert polynomial_rings_lt_lem_62 e
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)
  choose! a a1 a2 using core_arithmetic_le_lem_1406
  refine ⟨x, core_arithmetic_le_lem_1308, sum_prod_eq_lem_152 (V.image a) ?_ fun c hc => ?_⟩
  · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
    omega
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact a2 c' hc'

end
end ArtinGaloisNs2890.C
