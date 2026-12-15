module
public import Proofs.MatrixLinear.LogCotangentAbelianHeights706

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1204

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1288 {σ τ S : Type} [CommRing S] [Algebra k S] (f : τ → S) (g : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) : aeval f (aeval g p) = aeval (fun i => aeval f (g i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem ideal_eq_of_mvpoly_poly_lem_56 {σ : Type} (J : Ideal (MvPolynomial (Fin (r + 1)) k)) (f : σ → MvPolynomial (Fin (r + 1)) k)
    (p : MvPolynomial σ k) : Ideal.Quotient.mk J (aeval f p) = aeval (fun i => Ideal.Quotient.mk J (f i)) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, comp_aeval]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1308 {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : ∀ j, aeval x (ρ j) = 0) {p q : MvPolynomial (Fin (r + 1)) k} (h : p - q ∈ Ideal.span (Set.range ρ)) :
    aeval x p = aeval x q := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.2 (hx j)
  have := RingHom.mem_ker.1 (hle h)
  rwa [map_sub, sub_eq_zero] at this

theorem matrix_linear_prop_of_mvpoly_poly_lem_348 {σ : Type} {p : MvPolynomial σ k} {m n : ℕ} (h : p.IsHomogeneous m) (e : m = n) :
    p.IsHomogeneous n :=
  e ▸ h

variable (F : PolynomialRingsNs1204 ρ)

theorem polynomial_rings_eq_lem_5566 (d : Fin (F.r₁ + 1)) : (F.Φ d).IsHomogeneous F.D := by
  rw [F.eq_mul d]
  exact matrix_linear_prop_of_mvpoly_poly_lem_348 ((isHomogeneous_X k (F.artin_galois_eq_lem_7100 d)).mul (F.prop_fld_116 d))
    (by have := F.pos; omega)

theorem mvpoly_poly_prop_lem_294 (b l : Fin (r + 1)) :
    (X l * X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (1 * F.D) := by
  exact matrix_linear_prop_of_mvpoly_poly_lem_348 ((isHomogeneous_X k l).mul
    (show (X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (F.D - 1) from isHomogeneous_X_pow _ _))
    (by have := F.pos; omega)

def matrix_linear_prop_of_mvpoly_poly_lem_16 (b l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.mvpoly_poly_ideal_mem_lem_16 1 (F.mvpoly_poly_prop_lem_294 b l)).choose

theorem mvpoly_poly_eq_lem_660 (b l : Fin (r + 1)) : (F.matrix_linear_prop_of_mvpoly_poly_lem_16 b l).IsHomogeneous 1 :=
  (F.mvpoly_poly_ideal_mem_lem_16 1 (F.mvpoly_poly_prop_lem_294 b l)).choose_spec.1

theorem ideal_mem_lem_22 (b l : Fin (r + 1)) :
    aeval F.Φ (F.matrix_linear_prop_of_mvpoly_poly_lem_16 b l) - X l * X b ^ (F.D - 1) ∈ Ideal.span (Set.range ρ) :=
  (F.mvpoly_poly_ideal_mem_lem_16 1 (F.mvpoly_poly_prop_lem_294 b l)).choose_spec.2

def mvpolyPolyIdealDef (c : Fin (F.r₁ + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.mvpoly_poly_ideal_mem_lem_16 (F.D - 1) ((F.prop_fld_116 c).pow F.D)).choose

theorem ideal_mem_lem_56 (c : Fin (F.r₁ + 1)) : (F.mvpolyPolyIdealDef c).IsHomogeneous (F.D - 1) :=
  (F.mvpoly_poly_ideal_mem_lem_16 (F.D - 1) ((F.prop_fld_116 c).pow F.D)).choose_spec.1

theorem ideal_mem_lem_62 (c : Fin (F.r₁ + 1)) :
    aeval F.Φ (F.mvpolyPolyIdealDef c) - F.mvpolyPolyMvpolyDef_354 c ^ F.D ∈ Ideal.span (Set.range ρ) :=
  (F.mvpoly_poly_ideal_mem_lem_16 (F.D - 1) ((F.prop_fld_116 c).pow F.D)).choose_spec.2

def artinGaloisDef_50 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.artin_galois_eq_lem_7100 c) l * F.mvpolyPolyIdealDef c

theorem polynomial_rings_eq_lem_5504 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : (F.artinGaloisDef_50 c l).IsHomogeneous F.D := by
  exact matrix_linear_prop_of_mvpoly_poly_lem_348 ((F.mvpoly_poly_eq_lem_660 (F.artin_galois_eq_lem_7100 c) l).mul (F.ideal_mem_lem_56 c))
    (by have := F.pos; omega)

theorem ideal_eq_lem_396 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.artinGaloisDef_50 c l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * (X (F.artin_galois_eq_lem_7100 c) ^ (F.D - 1) * F.mvpolyPolyMvpolyDef_354 c ^ F.D)) := by
  rw [artinGaloisDef_50, map_mul, map_mul, Ideal.Quotient.eq.2 (F.ideal_mem_lem_22 _ l), Ideal.Quotient.eq.2 (F.ideal_mem_lem_62 c),
    ← map_mul, mul_assoc]

theorem ideal_mem_lem_208 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    aeval F.Φ (F.artinGaloisDef_50 c l) - X l * (X (F.artin_galois_eq_lem_7100 c) ^ (F.D - 1) * F.mvpolyPolyMvpolyDef_354 c ^ F.D) ∈ Ideal.span (Set.range ρ) :=
  Ideal.Quotient.eq.1 (F.ideal_eq_lem_396 c l)

abbrev MvpolyPolyAbsStruct30 : Type := Fin (F.r₁ + 1) ⊕ (Fin (F.r₁ + 1) × Fin F.n₀) ⊕ (Fin (F.r₁ + 1) × Fin (F.r₁ + 1))

def mvpolyPolyAbsDef_2 : F.MvpolyPolyAbsStruct30 → MvPolynomial (Fin (F.r₁ + 1)) k
  | .inl c => F.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.artin_galois_eq_lem_7100 c) (F.artin_galois_eq_lem_7100 c) * F.mvpolyPolyIdealDef c - X c ^ F.D
  | .inr (.inl (c, j)) => aeval (F.artinGaloisDef_50 c) (ρ (F.eqn j))
  | .inr (.inr (c, d)) => X d * X c ^ (F.D * F.D) - F.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.artin_galois_eq_lem_7100 c) (F.artin_galois_eq_lem_7100 c) * aeval (F.artinGaloisDef_50 c) (F.Φ d)

def mvpolyPolyCardDef_4 : ℕ := Fintype.card F.MvpolyPolyAbsStruct30

def mvpoly_poly_exists_lem_6 (i : Fin F.mvpolyPolyCardDef_4) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.mvpolyPolyAbsDef_2 ((Fintype.equivFin F.MvpolyPolyAbsStruct30).symm i)

theorem polynomial_rings_exists_lem_784 (hρ : Homogeneous2 ρ) (i : F.MvpolyPolyAbsStruct30) : ∃ e, (F.mvpolyPolyAbsDef_2 i).IsHomogeneous e := by
  have hD := F.pos
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · have h1 : (F.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.artin_galois_eq_lem_7100 c) (F.artin_galois_eq_lem_7100 c) * F.mvpolyPolyIdealDef c).IsHomogeneous F.D := by
      convert (F.mvpoly_poly_eq_lem_660 _ _).mul (F.ideal_mem_lem_56 c) using 1
      omega
    exact ⟨F.D, h1.sub (isHomogeneous_X_pow _ _)⟩
  · obtain ⟨e, he⟩ := hρ (F.eqn j)
    exact ⟨F.D * e, he.aeval _ (F.polynomial_rings_eq_lem_5504 c)⟩
  · exact ⟨1 + F.D * F.D, ((isHomogeneous_X k d).mul (isHomogeneous_X_pow _ _)).sub
      ((F.mvpoly_poly_eq_lem_660 _ _).mul ((F.polynomial_rings_eq_lem_5566 d).aeval _ (F.polynomial_rings_eq_lem_5504 c)))⟩

theorem ideal_mem_lem_158 (hρ : Homogeneous2 ρ) : Homogeneous2 F.mvpoly_poly_exists_lem_6 :=
  fun i => F.polynomial_rings_exists_lem_784 hρ _

theorem ideal_mem_lem_176 (hρ : Homogeneous2 ρ) (i : F.MvpolyPolyAbsStruct30) :
    aeval F.Φ (F.mvpolyPolyAbsDef_2 i) ∈ Ideal.span (Set.range ρ) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hl : ∀ b l, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.matrix_linear_prop_of_mvpoly_poly_lem_16 b l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * X b ^ (F.D - 1)) := fun b l => Ideal.Quotient.eq.2 (F.ideal_mem_lem_22 b l)
  have hΦ : ∀ d, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.Φ d) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.artin_galois_eq_lem_7100 d)) * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.mvpolyPolyMvpolyDef_354 d) := fun d => by
    rw [F.eq_mul, map_mul]
  have hsub : ∀ (e : ℕ) (p : MvPolynomial (Fin (r + 1)) k), p.IsHomogeneous e → ∀ c,
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (aeval (F.artinGaloisDef_50 c) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.artin_galois_eq_lem_7100 c) ^ (F.D - 1) * F.mvpolyPolyMvpolyDef_354 c ^ F.D) ^ e * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) p := by
    intro e p hp c
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1288, ideal_eq_of_mvpoly_poly_lem_56]
    have : (fun l => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.artinGaloisDef_50 c l))) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.artin_galois_eq_lem_7100 c) ^ (F.D - 1) * F.mvpolyPolyMvpolyDef_354 c ^ F.D) •
          fun l : Fin (r + 1) => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l : MvPolynomial (Fin (r + 1)) k) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [F.ideal_eq_lem_396, map_mul, mul_comm]
    rw [this, polynomial_rings_eq_of_mvpoly_poly_lem_662 hp, ← ideal_eq_of_mvpoly_poly_lem_56, aeval_X_left_apply]
  obtain ⟨D', hD⟩ : ∃ D' : ℕ, F.D = D' + 1 := ⟨F.D - 1, by have := F.pos; omega⟩
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · simp only [mvpolyPolyAbsDef_2, map_sub, map_mul, map_pow, aeval_X, hl, hΦ,
      Ideal.Quotient.eq.2 (F.ideal_mem_lem_62 c)]
    rw [hD, Nat.add_sub_cancel]
    ring
  · simp only [mvpolyPolyAbsDef_2]
    obtain ⟨e, he⟩ := hρ (F.eqn j)
    rw [hsub e _ he, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (F.eqn j))), mul_zero]
  · simp only [mvpolyPolyAbsDef_2, map_sub, map_mul, map_pow, aeval_X]
    rw [hsub _ _ (F.polynomial_rings_eq_lem_5566 d) c]
    simp only [map_mul, map_pow, hl, hΦ]
    rw [hD, Nat.add_sub_cancel]
    ring

def ArtinGaloisNs1958 (T : PolynomialRingsNs1094 ρ) {R : Type} [CommRing R] [Algebra k R] (P : T.ArtinGaloisNs1088 R) (c : Fin (F.r₁ + 1))
    (z : Fin (F.r₁ + 1) → R) : Prop :=
  z c = 1 ∧ ∃ x u, T.ArtinGaloisNs1958 P (F.artin_galois_eq_lem_7100 c) x ∧ ∀ d, z d = u * aeval x (F.Φ d)

theorem polynomial_rings_eq_zero_lem_458 (hρ : Homogeneous2 ρ) {T : PolynomialRingsNs1094 ρ} {R : Type} [CommRing R] [Algebra k R]
    {P : T.ArtinGaloisNs1088 R} {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (h : F.ArtinGaloisNs1958 T P c z) (i : Fin F.mvpolyPolyCardDef_4) :
    aeval z (F.mvpoly_poly_exists_lem_6 i) = 0 := by
  obtain ⟨-, x, u, hx, hz⟩ := h
  obtain ⟨-, h_step_hyp_63056⟩ := T.matrix_linear_iff_lem_538 hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  obtain ⟨e, he⟩ := F.polynomial_rings_exists_lem_784 hρ ((Fintype.equivFin F.MvpolyPolyAbsStruct30).symm i)
  change aeval z (F.mvpolyPolyAbsDef_2 _) = 0
  rw [hz', polynomial_rings_eq_of_mvpoly_poly_lem_662 he, ← polynomial_rings_eq_of_mvpoly_poly_lem_1288,
    polynomial_rings_eq_of_mvpoly_poly_lem_1308 h_step_hyp_63056 (q := 0) (by rw [sub_zero]; exact F.ideal_mem_lem_176 hρ _), map_zero, mul_zero]

theorem schemes_curves_exists_lem_120 {T : PolynomialRingsNs1094 ρ} (hT : ∀ j, T.IsChart j) {R : Type} [CommRing R] [Algebra k R]
    {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (hc : z c = 1) (hz : ∀ i, aeval z (F.mvpoly_poly_exists_lem_6 i) = 0) :
    ∃ P, F.ArtinGaloisNs1958 T P c z := by
  have hrel : ∀ i, aeval z (F.mvpolyPolyAbsDef_2 i) = 0 := fun i => by
    have := hz (Fintype.equivFin F.MvpolyPolyAbsStruct30 i)
    change aeval z (F.mvpolyPolyAbsDef_2 ((Fintype.equivFin F.MvpolyPolyAbsStruct30).symm (Fintype.equivFin F.MvpolyPolyAbsStruct30 i))) = 0 at this
    rwa [Equiv.symm_apply_apply] at this
  have hxb : aeval z (F.artinGaloisDef_50 c (F.artin_galois_eq_lem_7100 c)) = 1 := by
    have := hrel (.inl c)
    simp only [mvpolyPolyAbsDef_2, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, sub_eq_zero] at this
    rw [artinGaloisDef_50, map_mul, this]
  have hx0 : ∀ i, aeval (fun l => aeval z (F.artinGaloisDef_50 c l)) (ρ (F.eqn i)) = 0 := fun i => by
    have := hrel (.inr (.inl (c, i)))
    rwa [mvpolyPolyAbsDef_2, polynomial_rings_eq_of_mvpoly_poly_lem_1288] at this
  have hx : ∀ j, aeval (fun l => aeval z (F.artinGaloisDef_50 c l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range fun i => ρ (F.eqn i)) ≤
        RingHom.ker (aeval (fun l => aeval z (F.artinGaloisDef_50 c l)) : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.2 (hx0 i)
    exact RingHom.mem_ker.1 (hle (F.mem_span j))
  obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 (hT (F.artin_galois_eq_lem_7100 c)) hxb hx
  refine ⟨P, hc, _, aeval z (F.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.artin_galois_eq_lem_7100 c) (F.artin_galois_eq_lem_7100 c)), hP, fun d => ?_⟩
  have := hrel (.inr (.inr (c, d)))
  simp only [mvpolyPolyAbsDef_2, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, mul_one, sub_eq_zero] at this
  rw [this, polynomial_rings_eq_of_mvpoly_poly_lem_1288]

theorem polynomial_rings_eq_lem_5812 {T : PolynomialRingsNs1094 ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.ArtinGaloisNs1088 R} {c : Fin (F.r₁ + 1)}
    {z : Fin (F.r₁ + 1) → R} {x : Fin (r + 1) → R} {u : R} (hx : T.ArtinGaloisNs1958 P (F.artin_galois_eq_lem_7100 c) x) (hc : z c = 1)
    (hz : ∀ d, z d = u * aeval x (F.Φ d)) : x = fun l => aeval z (F.artinGaloisDef_50 c l) := by
  obtain ⟨hxb, h_step_hyp_63056⟩ := T.matrix_linear_iff_lem_538 hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  have hu : u * aeval x (F.mvpolyPolyMvpolyDef_354 c) = 1 := by
    have := hz c
    rw [hc, F.eq_mul, map_mul, aeval_X, hxb, one_mul] at this
    exact this.symm
  funext l
  rw [hz', polynomial_rings_eq_of_mvpoly_poly_lem_662 (F.polynomial_rings_eq_lem_5504 c l), ← polynomial_rings_eq_of_mvpoly_poly_lem_1288,
    polynomial_rings_eq_of_mvpoly_poly_lem_1308 h_step_hyp_63056 (F.ideal_mem_lem_208 c l)]
  simp only [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end PolynomialRingsNs1204
end Corollaries.LogCotangent
