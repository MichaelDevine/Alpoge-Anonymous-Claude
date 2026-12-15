import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758
import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesEqPart2

namespace PolynomialRingsNs410

open CategoryTheory AlgebraicGeometry Limits MvPolynomial ArtinGaloisNs790 SchemesCurvesNs36 MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : SchemesCurvesNs6 X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.ArtinGaloisNs1958 P.left (x (θ P)))
include h₁

omit [AddCommGroup G] in
theorem schemes_curves_ne_zero_of_mvpoly_poly_lem_2 {T : Over (Spec (.of k))} (π : Fin 2 → (T ⟶ X)) {l : Fin 2 → ι} {V : T.left.Opens}
    (hV : ∀ j, V ≤ (π j).left ⁻¹ᵁ c.U (l j)) {p : ι → MvPolynomial (Σ _ : Fin 2, ι) k} {d : Fin 2 →₀ ℕ}
    (p1 : ∀ i, IsWeightedHomogeneous (fun s : Σ _ : Fin 2, ι => Finsupp.single s.1 1) (p i) d) :
    ∃ t : ι → Γ(T.left, V), ∀ Q : spec e ⟶ T, ⊤ ≤ Q.left ⁻¹ᵁ V → ∃ u : Ω, u ≠ 0 ∧ ∀ i,
      eval₂ e (fun s : Σ _ : Fin 2, ι => x (θ (Q ≫ π s.1)) s.2) (p i) = u * ev Q.left V (t i) := by
  let κ : k →+* Γ(T.left, V) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appLE ⊤ V le_top).hom
  let r : ∀ j, Γ(X.left, c.U (l j)) → Γ(T.left, V) := fun j y =>
    (π j).left.appLE (c.U (l j)) V (hV j) y
  let t : ι → Γ(T.left, V) := fun i =>
    eval₂ κ (fun s : Σ _ : Fin 2, ι => r s.1 (c.t (l s.1) s.2)) (p i)
  refine ⟨t, fun Q hQ => ?_⟩
  obtain ⟨f, hf⟩ := scheme_le_lem_12 hQ
  have a := fun j => schemes_curves_le_lem_232 hQ (π j).left (hV j)
  have b := fun j => (h₁ (Q ≫ π j)).artin_galois_eq_lem_7100 c (l j)
  have u := fun j => (b j).1.1 (a j 1).1
  refine ⟨d.prod fun j n => x (θ (Q ≫ π j)) (l j) ^ n,
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (u j).ne_zero, fun i => ?_⟩
  rw [hf, eval₂_comp_left, show f.comp κ = e from RingHom.ext fun y => by
    refine (hf _).symm.trans ((schemes_curves_le_lem_232 hQ T.hom le_top _).2.trans ?_)
    rw [Over.w Q]
    exact scheme_eq_lem_124 _ y, ← schemes_curves_eq_of_mvpoly_poly_lem_10 _ (p1 i)]
  congr 1
  funext s
  rw [(b s.1).2 (u s.1) s.2, Function.comp_apply, ← hf, (a s.1 _).2]
  rfl

theorem schemes_curves_le_lem_372 {T : Over (Spec (.of k))} (π : Fin 2 → (T ⟶ X))
    (matrix_linear_le_lem_2468 : CoreArithmeticNs134 e (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) (P : spec e ⟶ T) :
    ∃ (V : T.left.Opens) (s : ι → Γ(T.left, V)), ⊤ ≤ P.left ⁻¹ᵁ V ∧
      ∀ Q : spec e ⟶ T, ⊤ ≤ Q.left ⁻¹ᵁ V →
        c.ArtinGaloisNs1958 (θ.symm (θ (Q ≫ π 0) - θ (Q ≫ π 1))).left fun i => ev Q.left V (s i) := by
  have coreArithmeticDef_1180 : ∀ (Q : spec e ⟶ T) (j : Fin 2),
      ![θ (Q ≫ π 0), θ (Q ≫ π 1)] j = θ (Q ≫ π j) := fun Q j => by fin_cases j <;> rfl
  obtain ⟨p, d, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_le_lem_2468 (θ (P ≫ π 0), θ (P ≫ π 1))
  choose l l1 _ using fun j => h₁ (P ≫ π j)
  obtain ⟨V, hV, hP⟩ : ∃ V : T.left.Opens, (∀ j, V ≤ (π j).left ⁻¹ᵁ c.U (l j)) ∧ ⊤ ≤ P.left ⁻¹ᵁ V :=
    ⟨(π 0).left ⁻¹ᵁ c.U (l 0) ⊓ (π 1).left ⁻¹ᵁ c.U (l 1), fun j => by
      fin_cases j
      exacts [inf_le_left, inf_le_right],
      fun y _ => ⟨l1 0 (Set.mem_univ y), l1 1 (Set.mem_univ y)⟩⟩
  obtain ⟨t, ht⟩ := schemes_curves_ne_zero_of_mvpoly_poly_lem_2 h₁ π hV p1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 p2
  have hle := T.left.basicOpen_le (t i₀)
  refine ⟨T.left.basicOpen (t i₀), fun i => Scheme.Hom.appLE (𝟙 T.left) V _ hle (t i),
    (schemes_curves_iff_lem_16 hP _).2 (Ne.isUnit fun z => hi₀ ?_), fun Q hQ => ?_⟩
  · obtain ⟨u, -, hu⟩ := ht P hP
    simp only [coreArithmeticDef_1180, hu, z, mul_zero, Pi.zero_apply]
  · have hQ' : ⊤ ≤ Q.left ⁻¹ᵁ V := fun y hy => hle (hQ hy)
    obtain ⟨u, u0, hu⟩ := ht Q hQ'
    obtain ⟨w, hw⟩ := core_arithmetic_ne_zero_lem_70 (θ (Q ≫ π 0), θ (Q ≫ π 1))
    simp only [coreArithmeticDef_1180, hu] at hw
    have polynomial_rings_lt_lem_158 : w ≠ 0 := fun z => mul_ne_zero u0 ((schemes_curves_iff_lem_16 hQ' _).1 hQ).ne_zero (by
      simpa [z] using congrFun hw i₀)
    have a := h₁ (θ.symm (θ (Q ≫ π 0) - θ (Q ≫ π 1)))
    rw [Equiv.apply_symm_apply] at a
    refine a.smul.2 ⟨Units.mk0 (w / u) (div_ne_zero polynomial_rings_lt_lem_158 u0), funext fun i => ?_⟩
    rw [(schemes_curves_le_lem_232 hQ (𝟙 _) hle _).2, Category.comp_id]
    have := congrFun hw i
    simp only [Pi.smul_apply, smul_eq_mul, Units.smul_mk0] at this ⊢
    rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ u0]

end

end PolynomialRingsNs410
