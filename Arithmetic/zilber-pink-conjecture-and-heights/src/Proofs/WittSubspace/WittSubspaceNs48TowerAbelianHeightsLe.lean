module
public import Proofs.WittSubspace.WittSubspaceNs48WittSubspacePred52
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEqPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

namespace WittSubspaceTowerNs

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (κ : WittSubspaceNs76 Φ B s)

theorem abelian_heights_le_lem_24 {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.tower 𝓜 (v * w) u = κ.tower 𝓜 v u * κ.tower 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [WittSubspaceNs76.tower] <;> ring

theorem witt_subspace_eq_lem_3534 {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.wittSubspaceDef_534 𝓜 l D (v * w) u = κ.wittSubspaceDef_534 𝓜 l D v u * κ.wittSubspaceDef_534 𝓜 l D w 1 := by
  simp [WittSubspaceNs76.wittSubspaceDef_534]
  ring

theorem combinatorics_graph_eq_lem_342 {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.wittSubspaceDef_534 𝓜 l (D + D') v u = κ.wittSubspaceDef_534 𝓜 l D v u * v κ.top ^ D' := by
  simp only [WittSubspaceNs76.wittSubspaceDef_534, pow_add]
  ring

theorem witt_subspace_eq_lem_400 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R) (u : Bool → Rˣ)
    (i : TowerConstants Φ s) : κ.tower 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.tower 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [WittSubspaceNs76.tower, ← map_zpow]

theorem witt_subspace_eq_lem_492 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.wittSubspaceDef_534 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.wittSubspaceDef_534 𝓜 l D v u) := by
  simp [WittSubspaceNs76.wittSubspaceDef_534, ← map_inv, ← map_pow]

theorem witt_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ) {v v' : Φ → WittVector p R}
    (u : Bool → (WittVector p R)ˣ) (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g))
    (i : TowerConstants Φ s) : WittVector.truncate n (κ.tower 𝓜 v u i) = WittVector.truncate n (κ.tower 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [WittSubspaceNs76.tower, h]

theorem witt_coeff_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ) (v : Φ → WittVector p R)
    (u : Bool → (WittVector p R)ˣ) : (κ.wittSubspaceDef_534 𝓜 l D v u).coeff 0 = (v (𝓜.absDef_232 κ.frame)).coeff 0 ^ l *
      (v κ.top).coeff 0 ^ D * ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [WittSubspaceNs76.wittSubspaceDef_534, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ)

def primeDef_202 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) : ℤ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => (p : ℤ) ^ v.1.2) a

theorem witt_subspace_eq_lem_686 {ι : Type} {dep : ι → ℕ} (a b : CombinatoricsGraphNs4 dep) :
    primeDef_202 p (a + b) = primeDef_202 p a + primeDef_202 p b := map_add _ _ _

theorem prime_eq_zero_lem_2 {ι : Type} {dep : ι → ℕ} : primeDef_202 p (0 : CombinatoricsGraphNs4 dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem witt_subspace_eq_of_prime_lem_90 {ι : Type} (n : ℕ) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a * (p : ℝ) ^ n = p * (primeDef_202 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, val_iff_lem_160]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem witt_subspace_iff_lem_6 {ι : Type} {n : ℕ} (hn : 0 < n) (a : CombinatoricsGraphNs4 fun _ : ι => n) (k : ℝ) :
    deg_ne_lem p 1 a ≤ k ↔ (primeDef_202 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := witt_subspace_eq_of_prime_lem_90 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (primeDef_202 p a : ℝ) = deg_ne_lem p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem prime_supp_coeff_mem_lem {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  classical
  rw [supp_iff_lem_50]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def wittSubspaceDef_656 (x : ℤ) : AddSubgroup (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J) ∧
    (x < primeDef_202 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem witt_subspace_mem_lem_282 {h : CoreArithmeticNs16 K fun _ : Φ => n} (hh : h ∈ IsSubmoduleAbsLePred p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ wittSubspaceDef_656 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with matrix_eq_zero_lem_168
  · rw [coeff_C]
    split_ifs with ha
    · subst matrix_eq_zero_lem_168 ha
      refine ⟨by simpa [deg_ne_lem] using hh, fun h => ?_⟩
      rw [prime_eq_zero_lem_2] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mvpoly_poly_mem_of_coeff_lem {P : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) :
    (MvPolynomial.map C P : CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ wittSubspaceDef_656 p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [prime_eq_zero_lem_2]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem witt_subspace_mem_lem_64 (v : ConvexMeasureNs106 fun _ : ι => n) :
    (C (X v) : CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ wittSubspaceDef_656 p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with matrix_eq_zero_lem_168
  · subst matrix_eq_zero_lem_168
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [deg_ne_lem] using prime_supp_coeff_mem_lem p (1 : K),
        fun h => absurd h (by subst ha; simp [primeDef_202, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def wittSubspaceDef_642 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := wittSubspaceDef_656 p n N
  one := by simpa using witt_subspace_mem_lem_282 (ι := ι) (κ := κ) (N := N) (prime_supp_coeff_mem_lem p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have matrix_eq_zero_lem_168 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := witt_subspace_mem_lem_190 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← witt_subspace_le_lem_1044, matrix_eq_zero_lem_168] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, witt_subspace_eq_lem_686] at h
      rcases lt_or_ge x (primeDef_202 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem mono_mem_lem_12 : Monotone (wittSubspaceDef_642 (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem witt_subspace_mem_lem_334 (c : K) :
    algebraMap K (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (wittSubspaceDef_642 p n N).F 0 := by
  have : algebraMap K (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact witt_subspace_mem_lem_282 (prime_supp_coeff_mem_lem p c) le_rfl

theorem prime_abs_mem_lem_2 {S : Type} [CommRing S] (Ψ : WittJetPolynomials.FilteredRingGrading S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (κ : WittSubspaceNs76 Φ B s) (n : ℕ)

def wittSubspaceDef_610 (ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n)) :
    ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : TowerConstants Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def wittSubspaceDef_658 : ArtinGaloisNs1088 p (TowerConstants Φ s) (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : TowerConstants Φ s => n) fun _ : Fin s => n) :=
  ArtinGaloisNs1088.map C (threeSiteGhzOrWittVar p (fun _ : TowerConstants Φ s => n) (CoreArithmeticNs16 K fun _ : Φ => n))

def wittSubspaceDef_522 (l E : ℕ) (ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n)) (R : CoreArithmeticNs16 K fun _ : TowerConstants Φ s => n) :
    CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : TowerConstants Φ s => n) fun _ : Fin s => n :=
  (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_610 p n ρ) 1).coeff 0 ^ p ^ (n - 1) * ev K _ (wittSubspaceDef_658 p n * κ.tower 𝓜 (wittSubspaceDef_610 p n ρ) 1) R

variable {p} in
theorem witt_subspace_prop_of_witt_lem_96 {S : Type} [CommRing S] {Ψ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (w f)) (i : TowerConstants Φ s) : WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (κ.tower 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [WittSubspaceNs76.tower] using hw (𝓜.inv κ.top)
  · simpa [WittSubspaceNs76.tower] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [WittSubspaceNs76.tower] using (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem : WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (1 : WittVector p S))
  · simpa [WittSubspaceNs76.tower] using hw (𝓜.fr κ.frame i)
  · simpa [WittSubspaceNs76.tower] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem witt_subspace_mem_of_coeff_lem_24 (hn : 0 < n) (N : ℝ) (ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) (l E k : ℕ)
    (R : CoreArithmeticNs16 K fun _ : TowerConstants Φ s => n) (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) :
    wittSubspaceDef_522 p 𝓜 κ n l E ρ R ∈ (wittSubspaceDef_642 p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := wittSubspaceDef_642 (K := K) (Φ := Φ) (ι := TowerConstants Φ s) (κ := Fin s) p n N
  have hw : ∀ f, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 (n - 1) (wittSubspaceDef_610 p n ρ f) := fun f =>
    WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact mvpoly_poly_mem_of_coeff_lem (hρ f j (by omega))
  have IsConvexMeasureExistsPred82 : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Ψ 1 (n - 1) (wittSubspaceDef_658 p n i) := fun i j hj => by
    rw [wittSubspaceDef_658, ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 (by omega : j < n), one_mul]
    exact witt_subspace_mem_lem_64 _
  have hg : WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 (n - 1) (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_610 p n ρ) 1) := by
    simp only [WittSubspaceNs76.wittSubspaceDef_534, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).core_arithmetic_eq_lem_216 (by ring)
  have h_step_hyp_40868 : (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_610 p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    prime_abs_mem_lem_2 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Ψ 1 (n - 1) (wittSubspaceDef_658 p n i * κ.tower 𝓜 (wittSubspaceDef_610 p n ρ) 1 i) := fun i =>
    ((IsConvexMeasureExistsPred82 i).mul (witt_subspace_prop_of_witt_lem_96 𝓜 κ hw i)).core_arithmetic_eq_lem_216 (by ring)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K _ (wittSubspaceDef_658 p n * κ.tower 𝓜 (wittSubspaceDef_610 p n ρ) 1) R ∈ Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 Ψ mono_mem_lem_12 witt_subspace_mem_lem_334 (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
      fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (witt_subspace_iff_lem_6 p hn a k).1 (supp_iff_lem_50.1 hR a ha)
      change primeDef_202 p a ≤ _
      exact_mod_cast this
  unfold wittSubspaceDef_522
  simpa only [zero_add] using Ψ.mul h_step_hyp_40868 matrix_linear_eq_of_mvpoly_poly_lem_12
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : ArtinGaloisNs80 γ s Φ B) (κ : WittSubspaceNs76 Φ B s)

def wittSubspaceDef_660 (n : ℕ) : CoreArithmeticNs16 K (fun _ : Option Φ => n) →ₐ[K] CoreArithmeticNs16 K fun _ : TowerConstants Φ s => n :=
  ev K _ fun o => threeSiteGhzOrWittVar p (fun _ : TowerConstants Φ s => n) K (Sum.inl o)

variable {p} in
theorem witt_subspace_eq_lem_2904 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p (TowerConstants Φ s) S)
    (X : CoreArithmeticNs16 K fun _ : Option Φ => n) : ev K _ z (wittSubspaceDef_660 p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (wittSubspaceDef_660 (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, wittSubspaceDef_660, ideal_eq_lem_354]
    rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : TowerConstants Φ s => n) (l := Sum.inl v.1.1) v.2, ideal_eq_lem_354]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
theorem witt_subspace_prop_lem_998 {n : ℕ} (hn : 0 < n) {X : CoreArithmeticNs16 K fun _ : Option Φ => n} {c : ℝ} (hX : X ∈ IsSubmoduleAbsLePred p _ K 1 c) :
    wittSubspaceDef_660 (s := s) p n X ∈ IsSubmoduleAbsLePred p _ K 1 c := by
  have h : aeval (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) =>
      (threeSiteGhzOrWittVar p (fun _ : TowerConstants Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : TowerConstants Φ s => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (WittJetPolynomials.mono_mem_lem_14 _) (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ a)
      (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 v.2]
      exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (witt_subspace_iff_lem_6 p hn a c).1 (supp_iff_lem_50.1 hX a ha))
  have e : wittSubspaceDef_660 (s := s) p n X = aeval (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) =>
      (threeSiteGhzOrWittVar p (fun _ : TowerConstants Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, supp_iff_lem_50]
  intro b hb
  rw [witt_subspace_iff_lem_6 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem witt_mem_of_coeff_lem (clear : IsWittPrimeCoeffExistsPred2) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : TowerConstants Φ s => n)
    (hH : ∀ a, H.coeff a ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < primeDef_202 p a → H.coeff a = 0)) :
    ∃ R' : CoreArithmeticNs16 K (fun _ : TowerConstants Φ s => n), R' ∈ IsSubmoduleAbsLePred p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : ArtinGaloisNs1088 p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.tower 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have hc := fun (h : CoreArithmeticNs16 K fun _ : Φ => n) (hh : h ∈ IsSubmoduleAbsLePred p _ K 1 c) => clear p K Φ n c h hn hh
  choose CoreArithmeticNs286 h_deg_hyp_20 h_step_hyp_20574 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * wittSubspaceDef_660 p n (CoreArithmeticNs286 (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : deg_ne_lem p 1 a ≤ k := by
      rw [witt_subspace_iff_lem_6 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : CoreArithmeticNs16 K fun _ : TowerConstants Φ s => n) ∈ IsSubmoduleAbsLePred p _ K 1 k := by
      rw [supp_iff_lem_50]
      intro b hb
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := witt_subspace_prop_lem_998 (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (supp_iff_lem_50.2 fun b hb => le_of_eq (supp_iff_lem_32.1 (h_deg_hyp_20 (H.coeff a) (hH a).1) b hb))
    simpa using witt_subspace_mem_lem_190 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : CombinatoricsGraphNs4 fun _ : TowerConstants Φ s => n) (r : CoreArithmeticNs16 K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.tower 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : ConvexMeasureNs106 (fun _ : TowerConstants Φ s => n) =>
        (κ.tower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.tower 𝓜 v u (Sum.inl o)) = fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, witt_subspace_eq_lem_2904, e, h_step_hyp_20574 _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

end WittSubspaceTowerNs
end Arithmetic2.V.WittSubspaceNs48
