import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.PolynomialRingsNs1554

section
variable {σ : WittSubspaceNs8} {k E L A A₀ J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] [CommRing A] [CommRing A₀] {a b p : ℕ}
  {v : A →+* E} {G' : J' → CombinatoricsGraphNs8 σ.N' A} {P : ConvexMeasureNs1584 σ A} {γ : polynomialRingsDef_1168 σ.N σ.n a E} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L}

theorem inj_eq_lem_178 {N : ℕ} (v : A →+* E) (z : Fin N → L) (f : CombinatoricsGraphNs8 N A) : aeval z (map v f) = eval₂ ((algebraMap E L).comp v) z f := by
  rw [aeval_def, eval₂_map]

variable (pa : PolynomialRingsStruct258 b (complexAnalyticDef_134 v G') (P.complexAnalyticDef_134 v) γ l₀ S₀ x D ω z)
include pa

theorem polynomial_rings_eq_of_inj_lem_10 (inj : Function.Injective v) (β : Fin σ.q) : (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e :=
  ⟨.of_map inj (pa.hom β).1, .of_map inj (pa.hom β).2.1, fun i => ⟨map_injective _ inj ((pa.hom β).2.2 i).1, fun j => .of_map inj (((pa.hom β).2.2 i).2 j)⟩⟩

theorem polynomial_rings_eq_zero_of_inj_lem_2 [IsDomain A] [Fintype J'] (matrix_det_eq_lem_252 : WittSubspaceVanishingNs2) (inj : Function.Injective v) {c : ℕ} (matrix_linear_le_lem_2338 : IdealStruct78 c G') (φ : A →+* ℂ) (w : Fin σ.N' → ℂ)
    (on : ArtinGaloisNs2186 (gen G') φ w) (f : CombinatoricsGraphNs8 σ.N' A) (d : ℕ) (h : f.IsHomogeneous d) (e : eval₂ ((algebraMap E L).comp v) z f = 0) : eval₂ φ w f = 0 :=
  matrix_det_eq_lem_252 σ.N' c A E J' v G' f inj matrix_linear_le_lem_2338 ((pa.generic.2 _ d (h.map _)).2 ((inj_eq_lem_178 v z f).trans e)) ℂ φ w on

theorem polynomial_rings_eq_lem_5686 (β : Fin σ.q) (i : Fin σ.r) (s : Fin σ.N) : ((x i (σ.l β i))⁻¹ • x i) s =
    eval₂ ((algebraMap E L).comp v) z (P.ψ β i s) / eval₂ ((algebraMap E L).comp v) z (P.h β) := by
  rw [← (pa.val β).2.1 i, ← eval₂_map, ← eval₂_map]
  rfl

theorem prod_eq_lem_476 {v₀ : A₀ →+* E} {γ₀ : polynomialRingsDef_1168 σ.N σ.n a A₀} (hγ : ∀ l S, map v₀ (γ₀ l S) = γ l S) (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N)
    (h : ∀ i, ((x i (σ.l β i))⁻¹ • x i) (l' i) ≠ 0) :
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) ^ a *
      ∏ i, eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (artinGaloisDef_1432 γ₀ (σ.l β i) (σ.S β i)) / ((x i (σ.l β i))⁻¹ • x i) (l' i) ^ b =
        ω ^ a * ∏ i, aeval (x i) (artinGaloisDef_1432 γ l₀ S₀) / x i (l' i) ^ b := by
  have matrix_linear_le_lem_1238 : (aeval z (map v (P.u β)) / aeval z (map v (P.h β))) ^ a * _ = _ := (pa.val β).2.2.2
  have e : ∀ i, aeval ((P.complexAnalyticDef_134 v).IsConvexMeasureExistsPred2 (algebraMap E L) β z i) (artinGaloisDef_1432 γ (σ.l β i) (σ.S β i)) =
      eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (artinGaloisDef_1432 γ₀ (σ.l β i) (σ.S β i)) := fun i => by
    rw [(pa.val β).2.1 i, artinGaloisDef_1432, artinGaloisDef_1432, ← hγ, inj_eq_lem_178]
  rw [inj_eq_lem_178, inj_eq_lem_178, Finset.prod_congr rfl fun i _ => e i] at matrix_linear_le_lem_1238
  rw [Finset.prod_div_distrib, ← mul_div_assoc, matrix_linear_le_lem_1238, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_div, ← mul_pow, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (inv_eq_zero.not.1 (left_ne_zero_of_mul (h i)))]

end

theorem IsTensorLiouvilleEqPred10 {k E : Type} [Field k] [Field E] [Algebra k E] {m : ℕ} {y : Fin m → E} {A₀ A : Subalgebra k E} (g : A₀ = Algebra.adjoin k (Set.range y))
    {y₁ : Fin m → A} (hy : ∀ i, (y₁ i : E) = y i) : ∃ ι : A₀ →+* A, (A.val : A →+* E).comp ι = A₀.val ∧ ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F := by
  have le : A₀ ≤ A := g.le.trans (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; rw [← hy i]; exact (y₁ i).2))
  refine ⟨Subalgebra.inclusion le, RingHom.ext fun _ => rfl, fun c => ?_⟩
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval k y).le (g.le c.2))
  refine ⟨F, Subtype.ext (hF.symm.trans ?_)⟩
  rw [← funext hy]
  exact (comp_aeval_apply _ A.val F).symm

theorem polynomial_rings_prop_lem_1050 {k E L J : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L] {N n a r m b κ p : ℕ}
    {τ : Fin p → E} {y : Fin m → E} {G : J → CombinatoricsGraphNs8 N E} {γ : polynomialRingsDef_1168 N n a E} {l : Fin N} {S : Fin n → Fin N} {x : Fin r → Fin N → L}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k L L} {ω : L} (wittSubspaceDef_534 : PolynomialRingsStruct304 b κ τ y G γ l S x D ω) {A₀ : Subalgebra k E}
    (g : A₀ = Algebra.adjoin k (Set.range y)) (t : Fin r → L) (l' : Fin r → Fin N) (O : ValuationSubring L)
    (hc : ∀ c, (algebraMap E L).comp (A₀.val : A₀ →+* E) c ∈ O) (hx : ∀ i, (t i • x i) (l' i) ≠ 0 ∧ ∀ q, (t i • x i) q / (t i • x i) (l' i) ∈ O) :
    ω ^ a * ∏ i, aeval (x i) (artinGaloisDef_1432 γ l S) / x i (l' i) ^ b ∈ O := by
  refine wittSubspaceDef_534.int O l' (fun c => ?_) (fun i => hc ⟨y i, g.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) fun i => ⟨right_ne_zero_of_mul (hx i).1, fun s => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k E L]
    exact hc (algebraMap k A₀ c)
  · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul (hx i).1)]
    exact (hx i).2 s

end ProjectiveVarieties.PolynomialRingsNs1554
