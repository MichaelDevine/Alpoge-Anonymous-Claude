import Proofs.WittSubspace.WittSubspaceNs66AtPrimeWittSubspaceAtPart2
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleLe70
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWittPart2

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66.WittSubspaceReductionNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem witt_subspace_eq_lem_2296 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (abelianHeightsDef_36 c x) = abelianHeightsDef_36 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [abelianHeightsDef_36]
  · intro i; cases i <;> simp [abelianHeightsDef_36]

theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (abelianHeightsDef_36 c x f) = abelianHeightsDef_36 (φ ∘ c) (φ ∘ x) f := by
  rw [← witt_subspace_eq_lem_2296]; rfl

theorem poly_deriv_eq_of_mvpoly_lem_32 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (mvpolyPolyDef_1352 c x Θ a) = mvpolyPolyDef_1352 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [mvpolyPolyDef_1352, Polynomial.hom_eval₂, witt_subspace_eq_lem_2296]

theorem witt_subspace_prop_of_mvpoly_poly_lem_276 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : MatrixLinearNs402 I c) : MatrixLinearNs402 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem polynomial_rings_prop_lem_524 {Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsWittSubspacePropPred52 𝓜 c T Θ v) :
    IsWittSubspacePropPred52 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← deriv_sum_eq_of_mvpoly_poly_lem_70]; exact h1.map φ, by rw [← poly_deriv_eq_of_mvpoly_lem_32, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← deriv_sum_eq_of_mvpoly_poly_lem_70, ← poly_deriv_eq_of_mvpoly_lem_32, ← map_mul, h3 f]

theorem tot_deg_mem_of_mvpoly_poly_lem_14 {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (matrix_linear_le_lem_250 : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have matrix_linear_le_lem_796 : (1 : R) ∈ V 0 := by simpa using hint 1
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using matrix_linear_le_lem_796
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using matrix_linear_le_lem_796
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (deriv_coeff_nat_deg_le_lem_6 _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine matrix_linear_le_lem_250 _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (mvpoly_poly_tot_deg_le_lem_206 d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end General

section CoreArithmeticNs2844
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem witt_subspace_prop_of_witt_lem_82 {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y c w) (hc : c ≤ c') : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y c' w := by
  intro j hj
  refine CombinatoricsGraphNs30.submodule_le_lem_70 p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem witt_subspace_prop_of_witt_mvpoly_lem_52 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y 1 (c i))
    (hx : ∀ i, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y d (abelianHeightsDef_36 c x f) := by
  obtain ⟨-, -, -, -, hint, h_step_hyp_2036, h_step_hyp_38430, -⟩ := CombinatoricsGraphNs30.abs_eq_lem_1488 p K n η S y
  have h := tot_deg_mem_of_mvpoly_poly_lem_14 (fun e : ℕ => {w | CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y e w})
    (fun a b hab w hw => witt_subspace_prop_of_witt_lem_82 hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (h_step_hyp_2036 e a b ha hb).1) (fun e e' a b ha hb => h_step_hyp_38430 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact witt_subspace_prop_of_witt_lem_82 h hf

theorem sum_mem_of_witt_lem_6 (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y c (f i)) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y c (∑ i ∈ t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, h_step_hyp_2036, -⟩ := CombinatoricsGraphNs30.abs_eq_lem_1488 p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using witt_subspace_prop_of_witt_lem_82 (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h_step_hyp_2036 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem witt_subspace_prop_of_witt_mvpoly_lem_44 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y 1 (c i))
    (hx : ∀ i, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g : ℕ}
    (ha : PolynomialRingsNs1488 g a) {Θ : WittVector p S} {e : ℕ} (hΘ : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y e Θ) :
    CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y ((g + g * e : ℕ) : ℝ) (mvpolyPolyDef_1352 c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, h_step_hyp_38430, -⟩ := CombinatoricsGraphNs30.abs_eq_lem_1488 p K n η S y
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := h_step_hyp_38430 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : mvpolyPolyDef_1352 c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      abelianHeightsDef_36 c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine sum_mem_of_witt_lem_6 y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := h_step_hyp_38430 _ _ _ _ (witt_subspace_prop_of_witt_mvpoly_lem_52 y c x hc hx _ (ha.2 k).1) (deriv_coeff_nat_deg_le_lem_6 k)
  refine witt_subspace_prop_of_witt_lem_82 h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem witt_teichmuller_coeff_prop_lem_2 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y c w) : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem witt_prop_lem_16 (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    CombinatoricsGraphNs30.ArtinGaloisNs544 p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine CombinatoricsGraphNs30.submodule_le_lem_70 p K n y ?_ (CombinatoricsGraphNs30.supp_coeff_mem_lem_12 p K n y _)
  positivity

end CoreArithmeticNs2844

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def wittSubspaceDef_18 (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : ArtinGaloisNs1088 p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → CoreArithmeticNs16 K (fun _ : Fin s => n), (∀ j, A j ∈ IsSubmoduleAbsLePred p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : ArtinGaloisNs1088 p (Fin s) S} {θ : S} {N : ℕ}

theorem supp_coeff_sum_mem_lem_50 [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 r := by
  classical
  refine supp_iff_lem_50.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [deg_ne_lem] using hr
  · exact absurd rfl hd

theorem core_arithmetic_eq_lem_6108 [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ wittSubspaceDef_18 K n T θ N r) :
    z ∈ wittSubspaceDef_18 K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => supp_iff_lem_50.2 fun d hd => (supp_iff_lem_50.1 (hA j) d hd).trans h, rfl⟩

theorem submodule_mem_lem_66 (r : ℝ) : (0 : S) ∈ wittSubspaceDef_18 K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem witt_subspace_mem_lem_416 {r : ℝ} {z z' : S} (hz : z ∈ wittSubspaceDef_18 K n T θ N r)
    (hz' : z' ∈ wittSubspaceDef_18 K n T θ N r) :
    z + z' ∈ wittSubspaceDef_18 K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem witt_subspace_mem_lem_328 {r : ℝ} (k : K) {z : S} (hz : z ∈ wittSubspaceDef_18 K n T θ N r) :
    k • z ∈ wittSubspaceDef_18 K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem sum_mem_lem_1372 {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ wittSubspaceDef_18 K n T θ N r) :
    ∑ i ∈ t, f i ∈ wittSubspaceDef_18 K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using submodule_mem_lem_66 r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact witt_subspace_mem_lem_416 (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem witt_subspace_mem_of_prime_lem_32 [Fact p.Prime] {r d : ℝ} {Q : CoreArithmeticNs16 K (fun _ : Fin s => n)}
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 d) {z : S}
    (hz : z ∈ wittSubspaceDef_18 K n T θ N r) :
    ev K _ T Q * z ∈ wittSubspaceDef_18 K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => witt_subspace_mem_lem_190 hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem witt_subspace_mem_of_prime_lem_24 [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ wittSubspaceDef_18 K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using supp_coeff_sum_mem_lem_50 (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem witt_subspace_mem_of_prime_sum_lem [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → CoreArithmeticNs16 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ IsSubmoduleAbsLePred p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ wittSubspaceDef_18 K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact core_arithmetic_eq_lem_6108 (by positivity) (witt_subspace_mem_of_prime_lem_24 he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ wittSubspaceDef_18 K n T θ N ((N + m : ℕ) * w) →
        -z ∈ wittSubspaceDef_18 K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using witt_subspace_mem_lem_328 (-1 : K) hz
    refine hneg _ (sum_mem_lem_1372 _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := witt_subspace_mem_of_prime_lem_32 (hω k) (ih (k + m) (by omega))
    refine core_arithmetic_eq_lem_6108 ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem witt_subspace_mem_of_witt_teichmuller_lem [Fact p.Prime] {g : ℕ} (ω : Fin N → CoreArithmeticNs16 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ IsSubmoduleAbsLePred p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ wittSubspaceDef_18 K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sum_mem_lem_1372 _ _ fun a ha => ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 a ≤ r := (supp_iff_lem_50.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine witt_subspace_mem_lem_328 _ ?_
  rcases CombinatoricsGraphNs30.witt_teichmuller_exists_of_prime_lem p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact submodule_mem_lem_66 _
  have hb : 0 ≤ deg_ne_lem p 1 b := witt_subspace_le_lem_98 (fun _ => zero_le_one) b
  have matrix_linear_iff_lem_194 : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have h_step_hyp_18768 : monomial b (1 : K) ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) K 1 (deg_ne_lem p 1 b) :=
      supp_iff_lem_50.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := witt_subspace_mem_of_prime_lem_32 h_step_hyp_18768 (witt_subspace_mem_of_prime_sum_lem (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine core_arithmetic_eq_lem_6108 ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end Arithmetic2.V.WittSubspaceNs66.WittSubspaceReductionNs
