import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Proofs.WittSubspace.WittSubspaceNs48MainWittSubspaceEqPart2

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial PolynomialRingsNs1930.WittSubspaceNs48
  PolynomialRingsNs1930.WittSubspaceNs48.WittSubspaceMainNs2 PolynomialRingsNs1930.WittSubspaceNs48.WittSubspaceTowerNs
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceClassesNs

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ)

theorem witt_subspace_eq_lem_2594 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    prodDef_142 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (prodDef_142 v u μ) := by
  simp only [prodDef_142, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

theorem witt_subspace_eq_lem_2890 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    prodDef_142 (v * w) u μ = prodDef_142 v u μ * prodDef_142 w 1 μ := by
  simp only [prodDef_142, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

theorem witt_subspace_eq_lem_872 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.wittSubspaceDef_800 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.wittSubspaceDef_800 b D v u f) := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittSubspaceDef_534, witt_subspace_eq_lem_2594, map_mul, map_pow]

theorem witt_subspace_eq_lem_3572 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.wittSubspaceDef_800 b D (v * w) u f = 𝒞.wittSubspaceDef_800 b D v u f * 𝒞.wittSubspaceDef_800 b D w 1 f := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittSubspaceDef_534, witt_subspace_eq_lem_2890, Pi.mul_apply]
  ring

theorem witt_subspace_eq_lem_116 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.wittSubspaceDef_800 b (D + D') v u f = 𝒞.wittSubspaceDef_800 b D v u f * v f.2 ^ D' := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, pow_add]
  ring

theorem witt_subspace_eq_lem_3060 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.wittPrimeDef_16 inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.wittPrimeDef_16 inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inl, WittSubspaceAtPrimeNs.wittSubspaceDef_20]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, witt_subspace_eq_lem_2594]
  · simp [WittSubspaceAtPrimeNs.wittPrimeDef_16]
  · simp [WittSubspaceAtPrimeNs.wittPrimeDef_16]

theorem witt_subspace_eq_lem_2664 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.wittPrimeDef_16 inv (v * w) u f i = 𝒞.wittPrimeDef_16 inv v u f i * 𝒞.wittPrimeDef_16 inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inl, WittSubspaceAtPrimeNs.wittSubspaceDef_20]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, witt_subspace_eq_lem_2890]
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

theorem witt_subspace_prop_of_witt_prime_lem_20 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (𝒞.wittPrimeDef_16 inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inl, WittSubspaceAtPrimeNs.wittSubspaceDef_20]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [prodDef_142] using hw μ.1
  · simpa [WittSubspaceAtPrimeNs.wittPrimeDef_16] using hw (inv f.2)
  · simpa [WittSubspaceAtPrimeNs.wittPrimeDef_16] using (hw g).mul (hw (inv f.2))

theorem witt_subspace_prop_of_witt_prime_lem_26 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 m (𝒞.wittSubspaceDef_800 b D w 1 f) := by
  simp only [WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittSubspaceDef_534, prodDef_142, Pi.one_apply, one_zpow, Finset.prod_const_one,
    Units.val_one, mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).core_arithmetic_eq_lem_216 (by ring)
end Classes

abbrev PrimePrimeStruct4 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Fin s => n

abbrev PrimePrimeStruct (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

def wittSubspaceDef_292 (ι : Type) (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) :
    ArtinGaloisNs1088 p Φ (PrimePrimeStruct p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
def IsCoeffLtPred (ι : Type) : ArtinGaloisNs1088 p ι (PrimePrimeStruct p Φ ι s n) :=
  ArtinGaloisNs1088.map C (threeSiteGhzOrWittVar p (fun _ : ι => n) (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n))

theorem witt_subspace_prop_of_coeff_lem_12 (hn : 0 < n) {N : ℝ} {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (N * deg_ne_lem p 1 J)) (f : Φ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittSubspaceNs48.WittSubspaceTowerNs.wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n
        - 1)
        (wittSubspaceDef_292 ι ρ f) :=
  WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact WittSubspaceNs48.WittSubspaceTowerNs.mvpoly_poly_mem_of_coeff_lem (hρ f j (by omega))

theorem witt_subspace_prop_lem_678 (hn : 0 < n) (N : ℝ) (i : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittSubspaceNs48.WittSubspaceTowerNs.wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n
        - 1)
        (IsCoeffLtPred p Φ s n ι i) :=
  fun j hj => by
    rw [IsCoeffLtPred, ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 (by omega : j < n),
        one_mul]
    exact WittSubspaceNs48.WittSubspaceTowerNs.witt_subspace_mem_lem_64 _

theorem witt_subspace_prop_lem_1026 (hn : 0 < n) (N : ℝ)
    {z : ArtinGaloisNs1088 p ι (PrimePrimeStruct p Φ ι s n)}
    (hz : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (WittSubspaceNs48.WittSubspaceTowerNs.wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s)
        p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ι => n} (hR : R ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) :
    ev (AlgClosureLoc6 p) _ z R ∈
      (WittSubspaceNs48.WittSubspaceTowerNs.wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ WittSubspaceNs48.WittSubspaceTowerNs.mono_mem_lem_12
      WittSubspaceNs48.WittSubspaceTowerNs.witt_subspace_mem_lem_334 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (WittSubspaceNs48.WittSubspaceTowerNs.witt_subspace_iff_lem_6 p hn a k).1 (supp_iff_lem_50.1 hR a ha)
    change WittSubspaceNs48.WittSubspaceTowerNs.primeDef_202 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
def wittSubspaceDef_866 : (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[AlgClosureLoc6 p] CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (AlgClosureLoc6 p) _) X

theorem witt_subspace_eq_lem_1454 (a : CombinatoricsGraphNs4 fun _ : Φ => n) (r : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) :
    wittSubspaceDef_866 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (AlgClosureLoc6 p) (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

theorem witt_subspace_mem_of_coeff_lem_26 (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < WittSubspaceNs48.WittSubspaceTowerNs.primeDef_202 p a → H.coeff a = 0)) :
    wittSubspaceDef_866 p Φ n H ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : deg_ne_lem p 1 a ≤ k := by
    rw [WittSubspaceNs48.WittSubspaceTowerNs.witt_subspace_iff_lem_6 p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k := by
    rw [supp_iff_lem_50]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [witt_subspace_eq_lem_1454]
  exact witt_subspace_mem_lem_190 (hH a).1 h1

variable (p s n) in
def absDef_358 (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) (J : CombinatoricsGraphNs4 fun _ : Fin s => n)
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n :=
  wittSubspaceDef_866 p Φ n ((ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n Φ * wittSubspaceDef_292 Φ ρ) P).coeff J)

theorem witt_subspace_mem_of_supp_lem (hn : 0 < n) {N : ℕ} {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (N * deg_ne_lem p 1 J)) {t : ℕ}
    (J : CombinatoricsGraphNs4 fun _ : Fin s => n) (matrix_eq_zero_lem_168 : deg_ne_lem p 1 J ≤ t) {k : ℕ} {P : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n}
    (hP : P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) : absDef_358 p s n ρ J P ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := witt_subspace_prop_lem_1026 hn (N : ℝ)
    (fun f => ((witt_subspace_prop_lem_678 (s := s) hn (N : ℝ) f).mul (witt_subspace_prop_of_coeff_lem_12 (ι := Φ) hn hρ f)).core_arithmetic_eq_lem_216
        (by ring)) hP
  refine witt_subspace_mem_of_coeff_lem_26 hn _ fun a => ⟨?_, (hW J a).2⟩
  exact supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg N))

variable (p s n) in
def wittSubspaceDef_668 {η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) (f : ψ × Φ)
    (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n) :
    PrimePrimeStruct p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.wittSubspaceDef_800 b E (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n (ζ ⊕ Option Φ) * 𝒞.wittPrimeDef_16 inv
        (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f) R

theorem witt_subspace_mem_of_coeff_lem_4 (hn : 0 < n) {N : ℝ} {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (N * deg_ne_lem p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) :
    wittSubspaceDef_668 p s n 𝒞 inv b E ρ f R ∈
      (WittSubspaceNs48.WittSubspaceTowerNs.wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n
          N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := WittSubspaceNs48.WittSubspaceTowerNs.wittSubspaceDef_642 (K := AlgClosureLoc6 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p
      n N
  have hw : ∀ g, WittJetPolynomials.LinearRecurrenceNs54 Ψ 0 (n - 1) (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ g) := witt_subspace_prop_of_coeff_lem_12 hn hρ
  have h_step_hyp_40868 : (𝒞.wittSubspaceDef_800 b E (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    WittSubspaceNs48.WittSubspaceTowerNs.prime_abs_mem_lem_2 Ψ
        (by simpa using witt_subspace_prop_of_witt_prime_lem_26 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := witt_subspace_prop_lem_1026 hn N (z := IsCoeffLtPred p Φ s n (ζ ⊕ Option Φ) *
    𝒞.wittPrimeDef_16 inv (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((witt_subspace_prop_lem_678 hn N i).mul (witt_subspace_prop_of_witt_prime_lem_20 𝒞 inv hw f i)).core_arithmetic_eq_lem_216 (by ring)) hR
  unfold wittSubspaceDef_668
  simpa only [zero_add] using Ψ.mul h_step_hyp_40868 matrix_linear_eq_of_mvpoly_poly_lem_12
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]

variable (n) in
def wittSubspaceDef_1014 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) :
    (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ι => n) →ₐ[AlgClosureLoc6 p] S :=
  aevalTower (ev (AlgClosureLoc6 p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
def wittSubspaceDef_760 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) :
    (PrimePrimeStruct p Φ ι s n) →ₐ[AlgClosureLoc6 p] WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t :=
  (Ideal.Quotient.mkₐ (AlgClosureLoc6 p) _).comp (mapAlgHom (wittSubspaceDef_1014 n v y))

theorem mvpoly_poly_ideal_eq_lem_144 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S)
    (P : PrimePrimeStruct p Φ ι s n) :
    wittSubspaceDef_760 s t v y P = Ideal.Quotient.mk (WittSubspaceNs48.WittSubspaceMainNs2.IsIdealAbsLePred p S s n t)
      (MvPolynomial.map (wittSubspaceDef_1014 n v y : (CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

theorem witt_mvpoly_poly_eq_lem_38 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) (P : PrimePrimeStruct4 p Φ s n) :
    wittSubspaceDef_760 s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (AlgClosureLoc6 p) _
          fun f => WittVector.map (algebraMap S (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t))
          (v f)).toRingHom
        (fun x : ConvexMeasureNs106 (fun _ : Fin s => n) =>
            (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t x.1.1).coeff x.1.2) P := by
  have h : (wittSubspaceDef_760 (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (AlgClosureLoc6 p) _
          fun f => WittVector.map (algebraMap S (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t))
          (v f)).toRingHom
        (fun x : ConvexMeasureNs106 (fun _ : Fin s => n) =>
            (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [wittSubspaceDef_760, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, wittSubspaceDef_1014,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, WittSubspaceNs48.WittSubspaceMainNs2.ideal_coeff_le_lem]
      exact (witt_eq_lem_238 (IsScalarTower.toAlgHom (AlgClosureLoc6 p) S (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [wittSubspaceDef_760, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef, ArtinGaloisNs1088.map, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_le_lem_6]
  exact DFunLike.congr_fun h P

theorem witt_eq_lem_204 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S)
    (ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)) (f : Φ) :
    WittVector.map (wittSubspaceDef_760 s t v y).toRingHom (wittSubspaceDef_292 ι ρ f) =
      WittSubspaceNs48.WittSubspaceMainNs2.wittSubspaceDef_896 ρ
          (fun g => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g))
              (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t) f := by
  rw [wittSubspaceDef_292, map_add, map_one, WittSubspaceNs48.WittSubspaceMainNs2.wittSubspaceDef_896]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_mvpoly_poly_eq_lem_38 v y _

theorem witt_eq_lem_168 (v : ArtinGaloisNs1088 p Φ S) (y : ArtinGaloisNs1088 p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (wittSubspaceDef_760 s t v y).toRingHom
      (IsCoeffLtPred p Φ s n ι i)) = WittVector.truncate n (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (y
          i)) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [WittVector.map_coeff, WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54, WittVector.map_coeff, IsCoeffLtPred, ArtinGaloisNs1088.map,
    WittVector.map_coeff, WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, wittSubspaceDef_760, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, wittSubspaceDef_1014, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk,
        WittSubspaceNs48.WittSubspaceMainNs2.ideal_coeff_le_lem]
  rfl

theorem witt_subspace_eq_lem_1002 {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)} (v : ArtinGaloisNs1088 p Φ S)
    {v' : ArtinGaloisNs1088 p Φ (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)}
    (hv' : ∀ g, WittSubspaceNs940.IsCoeffWittLtPred n (v' g) (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g) *
      WittSubspaceNs48.WittSubspaceMainNs2.wittSubspaceDef_896 ρ
          (fun g => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g))
              (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t) g))
    (P : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) :
    ev (AlgClosureLoc6 p) _ v' P = wittSubspaceDef_760 s t v v
        (ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n Φ * wittSubspaceDef_292 Φ ρ) P) := by
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun g => ?_) P
  rw [WittSubspaceNs882.witt_coeff_iff_lem_8.2 (hv' g)]
  simp only [ArtinGaloisNs1088.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [witt_eq_lem_168, witt_eq_lem_204]

theorem witt_subspace_eq_lem_1072 (v : ArtinGaloisNs1088 p Φ S)
    (H : CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : Φ => n) :
    wittSubspaceDef_1014 n v v H = ev (AlgClosureLoc6 p) _ v (wittSubspaceDef_866 p Φ n H) := by
  have h : wittSubspaceDef_1014 n v v = (ev (AlgClosureLoc6 p) _ v).comp (wittSubspaceDef_866 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, wittSubspaceDef_1014, wittSubspaceDef_866, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, wittSubspaceDef_1014, wittSubspaceDef_866, aevalTower_X, ideal_eq_lem_354]
  exact DFunLike.congr_fun h H

theorem witt_subspace_eq_of_witt_lem_36 (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : ArtinGaloisNs1088 p Φ (PrimePrimeStruct4 p Φ s n)} (v : ArtinGaloisNs1088 p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : ArtinGaloisNs1088 p Φ (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)}
    (hv' : ∀ g, WittSubspaceNs940.IsCoeffWittLtPred n (v' g) (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g) *
      WittSubspaceNs48.WittSubspaceMainNs2.wittSubspaceDef_896 ρ
          (fun g => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g))
              (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t) g))
    (f : ψ × Φ) (R : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n) :
    mvpolyPolyDef_66 (𝒞.wittSubspaceDef_800 b E v'
        (fun j => Units.map (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t :
          WittVector p S →* WittVector p (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)) (u j)) f) R
        (𝒞.wittPrimeDef_16 inv v'
          (fun j => Units.map (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t :
            WittVector p S →* WittVector p (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)) (u j)) f) =
      algebraMap S (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t) ((𝒞.wittSubspaceDef_800 b E v u f).coeff 0 ^ p ^ (n
          - 1)) *
        wittSubspaceDef_760 s t v (𝒞.wittPrimeDef_16 inv v u f) (wittSubspaceDef_668 p s n 𝒞 inv b E ρ f R) := by
  set Ψ := wittSubspaceDef_760 s t v (𝒞.wittPrimeDef_16 inv v u f) with hΨ
  set w := WittSubspaceNs48.WittSubspaceMainNs2.wittSubspaceDef_896 ρ
      (fun g => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g))
          (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t) with h_step_hyp_24272
  set u' := fun j =>
    Units.map (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t : WittVector p S →* WittVector p
        (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => witt_eq_lem_204 v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (PrimePrimeStruct p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.wittSubspaceDef_800 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.wittSubspaceDef_800 b E v u f).coeff 0) *
        Ψ ((𝒞.wittSubspaceDef_800 b E (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.wittSubspaceDef_800 b E v' u' f).coeff 0 =
        (𝒞.wittSubspaceDef_800 b E
            ((fun g => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← witt_subspace_eq_lem_872, ← witt_subspace_eq_lem_872]
      refine congrArg (fun x => 𝒞.wittSubspaceDef_800 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, witt_subspace_eq_lem_3572, WittVector.mul_coeff_zero, hu', witt_subspace_eq_lem_872, WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54,
        WittVector.map_coeff,
      ← hw, ← h1, witt_subspace_eq_lem_872, WittVector.map_coeff]
    rfl
  have he : ev (AlgClosureLoc6 p) _ (𝒞.wittPrimeDef_16 inv v' u' f) R =
      Ψ (ev (AlgClosureLoc6 p) _ (IsCoeffLtPred p Φ s n (ζ ⊕ Option Φ) * 𝒞.wittPrimeDef_16 inv
          (wittSubspaceDef_292 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [witt_eq_lem_238]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.wittPrimeDef_16 inv v' u' f i) =
        WittVector.truncate n (𝒞.wittPrimeDef_16 inv
            ((fun g => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g)) * w) u' f i) := by
      rw [← witt_subspace_eq_lem_3060, ← witt_subspace_eq_lem_3060]
      refine congrArg (fun x => 𝒞.wittPrimeDef_16 inv x _ f i) (funext fun g => ?_)
      exact WittSubspaceNs882.witt_coeff_iff_lem_8.2 (hv' g)
    rw [e1, witt_subspace_eq_lem_2664, map_mul, hu', witt_subspace_eq_lem_3060]
    simp only [ArtinGaloisNs1088.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_eq_lem_168]
    congr 1
    all_goals first | rfl | rw [witt_subspace_eq_lem_3060] | rw [← hw, ← h1, witt_subspace_eq_lem_3060]
  rw [mvpolyPolyDef_66, hg, he, wittSubspaceDef_668, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
def wittSubspaceDef_894 (ζ : Type) : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : Option Φ => n) →ₐ[AlgClosureLoc6 p] CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (AlgClosureLoc6 p) _ fun o => threeSiteGhzOrWittVar p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) (Sum.inr o)

theorem witt_subspace_eq_lem_2016 {ζ S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (z : ArtinGaloisNs1088 p (ζ ⊕ Option Φ) S)
    (X : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Option Φ => n) :
    ev (AlgClosureLoc6 p) _ z (wittSubspaceDef_894 p n ζ X) = ev (AlgClosureLoc6 p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (AlgClosureLoc6 p) _ z).comp (wittSubspaceDef_894 p n ζ) = ev (AlgClosureLoc6 p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, wittSubspaceDef_894, ideal_eq_lem_354]
    rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ideal_eq_lem_354]
    rfl
  exact DFunLike.congr_fun h X

theorem witt_subspace_mem_lem_184 {ζ : Type} (hn : 0 < n) {X : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c) : wittSubspaceDef_894 p n ζ X ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c := by
  have h : aeval (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) =>
      (threeSiteGhzOrWittVar p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WittJetPolynomials.mvpolyPolyDef_300 (AlgClosureLoc6 p) fun v : ConvexMeasureNs106 (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (WittJetPolynomials.mono_mem_lem_14 _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ a)
      (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 v.2]
      exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
    · exact Int.le_floor.2
        (by exact_mod_cast (WittSubspaceNs48.WittSubspaceTowerNs.witt_subspace_iff_lem_6 p hn a c).1 (supp_iff_lem_50.1 hX a ha))
  have e : wittSubspaceDef_894 p n ζ X = aeval (fun v : ConvexMeasureNs106 (fun _ : Option Φ => n) =>
      (threeSiteGhzOrWittVar p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, supp_iff_lem_50]
  intro b hb
  rw [WittSubspaceNs48.WittSubspaceTowerNs.witt_subspace_iff_lem_6 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

theorem witt_subspace_mem_of_coeff_lem_16 [Finite Φ] (clear : WittSubspaceWeightsNs12.IsWittPrimeCoeffExistsPred6) (hn : 0 < n)
    {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : CoreArithmeticNs16 (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < WittSubspaceNs48.WittSubspaceTowerNs.primeDef_202 p a → H.coeff a = 0)) :
    ∃ R' : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (v : ArtinGaloisNs1088 p Φ S) (u : η → (WittVector p S)ˣ),
        ev (AlgClosureLoc6 p) _ (𝒞.wittPrimeDef_16 inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          wittSubspaceDef_1014 n v (𝒞.wittPrimeDef_16 inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n) (hh : h ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c) =>
      clear p (AlgClosureLoc6 p) Φ n c h hn hh
  choose CoreArithmeticNs286 h_deg_hyp_20 h_step_hyp_20574 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * wittSubspaceDef_894 p n ζ (CoreArithmeticNs286 (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : deg_ne_lem p 1 a ≤ k := by
      rw [WittSubspaceNs48.WittSubspaceTowerNs.witt_subspace_iff_lem_6 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k := by
      rw [supp_iff_lem_50]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := witt_subspace_mem_lem_184 (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (supp_iff_lem_50.2 fun b hb => le_of_eq (supp_iff_lem_32.1 (h_deg_hyp_20 (H.coeff a) (hH a).1) b hb))
    simpa using witt_subspace_mem_lem_190 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : CombinatoricsGraphNs4 fun _ : ζ ⊕ Option Φ => n) (r : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => n),
        wittSubspaceDef_1014 n v (𝒞.wittPrimeDef_16 inv v u f) (monomial a r) =
          ev (AlgClosureLoc6 p) _ v r * ev (AlgClosureLoc6 p) _ (𝒞.wittPrimeDef_16 inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (AlgClosureLoc6 p) (fun _ : Φ => n) v).toRingHom
          (fun x : ConvexMeasureNs106 (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.wittPrimeDef_16 inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.wittPrimeDef_16 inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, witt_subspace_eq_lem_2016, e, h_step_hyp_20574 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

end WittSubspaceClassesNs

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
