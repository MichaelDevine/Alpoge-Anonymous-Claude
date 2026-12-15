module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open PlacedTensorLiouville MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core

variable {γ Φ B : Type} {s A : ℕ}

def mvpolyPolyDef_104 (γ B : Type) (s A : ℕ) :
    MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ :=
  (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ).toRingHom

def wittSubspaceDef_138 (g : WittSubspaceNs338 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, false)))

def mvpolyPolyDef_206 (g : WittSubspaceNs338 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, true)))

open Classical in
def mvpolyPolyDef_340 [Fintype B] (E : ℕ) (f : WittSubspaceNs338 B s A) :
    MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ :=
  ∏ g ∈ Finset.univ.erase f, (wittSubspaceDef_138 g * mvpolyPolyDef_206 g) ^ E

open Classical in
theorem mvpoly_poly_prod_eq_lem_36 [Fintype B] (E : ℕ) (f : WittSubspaceNs338 B s A) :
    (wittSubspaceDef_138 f * mvpolyPolyDef_206 f : MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ) ^ E * mvpolyPolyDef_340 E f =
      ∏ g, (wittSubspaceDef_138 g * mvpolyPolyDef_206 g) ^ E := by
  unfold mvpolyPolyDef_340
  exact Finset.mul_prod_erase _ (fun g => (wittSubspaceDef_138 g * mvpolyPolyDef_206 g) ^ E) (Finset.mem_univ f)

def mvpolyPolyDef_392 [Fintype B] (𝓜 : ArtinGaloisNs80 γ s Φ B) (A l E : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ :=
  mvpolyPolyDef_104 γ B s A 𝓜.dl ^ (l + 1) * ∏ g, (wittSubspaceDef_138 g * mvpolyPolyDef_206 g) ^ E

def mvpolyPolyDef_672 [Fintype B] (𝓜 : ArtinGaloisNs80 γ s Φ B) (A l E : ℕ) (f : WittSubspaceNs338 B s A) (j a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ :=
  mvpolyPolyDef_104 γ B s A 𝓜.dl ^ (l + 1 - j) * mvpolyPolyDef_340 E f * wittSubspaceDef_138 f ^ (E - a) * mvpolyPolyDef_206 f ^ (E - b)

theorem polynomial_rings_eq_lem_4306 [Fintype B] (𝓜 : ArtinGaloisNs80 γ s Φ B) (A l E : ℕ) (f : WittSubspaceNs338 B s A) {j a b : ℕ}
    (hj : j ≤ l + 1) (ha : a ≤ E) (hb : b ≤ E) :
    mvpolyPolyDef_104 γ B s A 𝓜.dl ^ j * wittSubspaceDef_138 f ^ a * mvpolyPolyDef_206 f ^ b * mvpolyPolyDef_672 𝓜 A l E f j a b =
      mvpolyPolyDef_392 𝓜 A l E := by
  rw [mvpolyPolyDef_392, ← mvpoly_poly_prod_eq_lem_36 E f, mvpolyPolyDef_672, mul_pow,
    ← pow_mul_pow_sub (mvpolyPolyDef_104 γ B s A 𝓜.dl) hj,
    ← pow_mul_pow_sub (wittSubspaceDef_138 f : MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ) ha,
    ← pow_mul_pow_sub (mvpolyPolyDef_206 f : MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ) hb]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_954 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ WittSubspaceNs338 B s A × Bool → S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvpolyPolyDef_454 κ x (mvpolyPolyDef_104 γ B s A P) = mvpolyPolyDef_454 κ (fun i => x (.inl i)) P := by
  show eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) x) (rename (Sum.map id Sum.inl) P) =
    eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) fun i => x (.inl i)) P
  rw [eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem polynomial_rings_eq_lem_1072 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ WittSubspaceNs338 B s A × Bool → S)
    (g : WittSubspaceNs338 B s A) : mvpolyPolyDef_454 κ x (wittSubspaceDef_138 g) = x (.inr (g, false)) :=
  eval₂_X _ _ _

theorem polynomial_rings_eq_lem_1468 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ WittSubspaceNs338 B s A × Bool → S)
    (g : WittSubspaceNs338 B s A) : mvpolyPolyDef_454 κ x (mvpolyPolyDef_206 g) = x (.inr (g, true)) :=
  eval₂_X _ _ _

section
variable {γ ι S : Type} [CommRing S] (κ : γ → ℤ) (x : ι → S) (Θ : S)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_256 (a b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    zmodDef_250 κ x Θ (a * b) = zmodDef_250 κ x Θ a * zmodDef_250 κ x Θ b :=
  Polynomial.eval₂_mul _ _

theorem mvpoly_poly_eq_lem_2520 (r : MvPolynomial (γ ⊕ ι) ℤ) : zmodDef_250 κ x Θ (Polynomial.C r) = mvpolyPolyDef_454 κ x r :=
  Polynomial.eval₂_C _ _

theorem mvpoly_poly_eq_lem_2514 : zmodDef_250 κ x Θ (Polynomial.X : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) = Θ :=
  Polynomial.eval₂_X _ _

theorem polynomial_rings_eq_of_mvpoly_poly_lem_970 (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (n : ℕ) :
    zmodDef_250 κ x Θ (a ^ n) = zmodDef_250 κ x Θ a ^ n :=
  Polynomial.eval₂_pow _ _ _
end

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1334 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ WittSubspaceNs338 B s A × Bool → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    zmodDef_250 κ x Θ (a.map (mvpolyPolyDef_104 γ B s A)) = zmodDef_250 κ (fun i => x (.inl i)) Θ a := by
  unfold zmodDef_250
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => polynomial_rings_eq_of_mvpoly_poly_lem_954 κ x P

theorem WittSubspaceNs338.polynomial_rings_le_lem_582 (f : WittSubspaceNs338 B s A) (i : Fin s) : -(A : ℤ) ≤ f.mvpolyPolyIdealDef_196 i ∧ f.mvpolyPolyIdealDef_196 i ≤ A :=
  (f.2.2 i).2

theorem WittSubspaceNs338.polynomial_rings_le_lem_788 (l c W : ℕ) (f : WittSubspaceNs338 B s A) : f.sumDef_144 l c W ≤ W := by
  unfold WittSubspaceNs338.sumDef_144
  split_ifs <;> omega

def polynomialRingsDef_458 [Fintype B] (𝓜 : ArtinGaloisNs80 γ s Φ B) (A l c W D₀ : ℕ) (artin_galois_mem_lem_526 : WittSubspaceNs338 B s A) :
    wittSubspaceDef_950 γ Φ B s A where
  D := mvpolyPolyDef_392 𝓜 A l (A + W + D₀ + 1)
  W := 𝓜.W.map (mvpolyPolyDef_104 γ B s A)
  y f := Sum.elim
    (fun a => Polynomial.C (mvpolyPolyDef_672 𝓜 A l (A + W + D₀ + 1) f 1 0 0 * mvpolyPolyDef_206 f) *
      (𝓜.el a).map (mvpolyPolyDef_104 γ B s A))
    (Sum.elim (fun _ => Polynomial.C (mvpolyPolyDef_392 𝓜 A l (A + W + D₀ + 1) * mvpolyPolyDef_206 f)) fun i =>
      Polynomial.C (mvpolyPolyDef_672 𝓜 A l (A + W + D₀ + 1) f 1 (-(f.mvpolyPolyIdealDef_196 i + f.expDef_4)).toNat 0 *
        wittSubspaceDef_138 f ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4).toNat) * (𝓜.el (𝓜.inv (𝓜.fr f.1 i))).map (mvpolyPolyDef_104 γ B s A))
  be f := Polynomial.C (mvpolyPolyDef_672 𝓜 A l (A + W + D₀ + 1) f l (f.sumDef_144 l c W) D₀) *
    (𝓜.el (𝓜.absDef_232 f.1)).map (mvpolyPolyDef_104 γ B s A) ^ l
  mvpolyPolyDef_720 f o := o.elim 0 fun i => (𝓜.el (𝓜.fr f.1 i)).map (mvpolyPolyDef_104 γ B s A)
  witt_subspace_eq_lem_2366 f o := o.elim Polynomial.X fun i => (𝓜.mp (𝓜.fr f.1 i)).map (mvpolyPolyDef_104 γ B s A)
  submoduleDef_176 f o := o.elim (Polynomial.C (mvpolyPolyDef_392 𝓜 A l (A + W + D₀ + 1) * wittSubspaceDef_138 f)) fun i =>
    Polynomial.C (mvpolyPolyDef_672 𝓜 A l (A + W + D₀ + 1) f 1 (f.mvpolyPolyIdealDef_196 i).toNat 0 * wittSubspaceDef_138 f ^ (-f.mvpolyPolyIdealDef_196 i).toNat) *
      Polynomial.X
  schemes_curves_eq_lem_2522 f := !decide (f.2.1 = 0)
  inf := artin_galois_mem_lem_526
  monic := ⟨𝓜.monic.1.map _, fun f o => by
    cases o with
    | none => exact Polynomial.monic_X
    | some i => exact (𝓜.monic.2 _).map _⟩

theorem polynomial_rings_eq_lem_7274 : WittSubspaceStruct74 := by
  intro γ Φ B _ s A l c W D₀ 𝓜 artin_galois_mem_lem_526
  refine ⟨polynomialRingsDef_458 𝓜 A l c W D₀ artin_galois_mem_lem_526, rfl, ?_⟩
  unfold IsWittSubspaceEqPred1530
  dsimp only
  refine ⟨fun f => by simp [polynomialRingsDef_458], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [polynomialRingsDef_458, mvpolyPolyDef_392, map_mul, map_pow, map_prod, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, Sum.elim_inl, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, polynomial_rings_eq_of_mvpoly_poly_lem_1334, map_mul, polynomial_rings_eq_lem_1468]
    linear_combination (x (.inr (f, true)) * zmodDef_250 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [polynomialRingsDef_458, Sum.elim_inr, Sum.elim_inl, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, map_mul, polynomial_rings_eq_lem_1468]
  · have he := f.polynomial_rings_le_lem_582 i
    have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.mvpolyPolyIdealDef_196 i + f.expDef_4)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, Sum.elim_inr, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, polynomial_rings_eq_of_mvpoly_poly_lem_970, polynomial_rings_eq_of_mvpoly_poly_lem_1334, map_mul, map_pow, polynomial_rings_eq_lem_1072]
    linear_combination (x (.inr (f, false)) ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4).toNat *
      zmodDef_250 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.polynomial_rings_le_lem_788 l c W
    have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.sumDef_144 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, polynomial_rings_eq_of_mvpoly_poly_lem_970, polynomial_rings_eq_of_mvpoly_poly_lem_1334]
    linear_combination (zmodDef_250 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.absDef_232 f.1)) ^ l) * h
  · simp only [polynomialRingsDef_458, Option.elim, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, map_mul, polynomial_rings_eq_lem_1072]
  · have he := f.polynomial_rings_le_lem_582 i
    have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.mvpolyPolyIdealDef_196 i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, Option.elim, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, mvpoly_poly_eq_lem_2514, polynomial_rings_eq_of_mvpoly_poly_lem_970, map_mul, map_pow, polynomial_rings_eq_lem_1072]
    linear_combination (x (.inr (f, false)) ^ (-f.mvpolyPolyIdealDef_196 i).toNat * Ξ) * h

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
