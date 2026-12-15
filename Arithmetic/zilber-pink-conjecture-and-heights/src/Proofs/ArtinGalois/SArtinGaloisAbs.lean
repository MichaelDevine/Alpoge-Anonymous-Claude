import Proofs.ArtinGalois.ArtinGaloisNs2422ArtinGaloisNs1006

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.S
open MatrixLinearNs2372.F CoreArithmeticNs1418 CoreArithmeticNs1418.FinitelyGeneratedOfDegree CoreArithmeticNs1418.CoreArithmeticNs1604 CoreArithmeticNs1418.ArtinGaloisNs2422 MvPolynomial IntermediateField
open MatrixLinearNs2372 (ConvexMeasureNs1122)

theorem artin_galois_prop_of_abs_lem_10 (f : SchemesCurvesNs450) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {PolynomialRingsNs272 : Set A → Prop}
    {sp : A → Set A} {CoreArithmeticNs2664 : Set A → ℕ → Prop} {ζ : ℂ} (hM : ArtinGaloisNs80 X θ 𝒯) (hS : Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ) (hζ : ζ ∈ AlgebraicNumbers)
    {S : Set A} (h : PolynomialRingsNs272 S) {w n : ℕ} (hw : dim X (polynomial_rings_iff_lem_218 θ) S = w)
    (hn : ∀ (c₀ : κ) (j : Fin w → κ) (s : Fin w → ℂ),
      (linear_recurrence_le_lem θ c₀ '' {τ ∈ S | θ τ c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ τ ∘ j = s}).Countable → ∀ Q : Finset A,
      (∀ p ∈ Q, p ∈ S ∧ θ p c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ p ∘ j = s) → (∀ p ∈ Q, ∀ q ∈ Q, ConvexMeasureNs1122 (θ p) (θ q) → p = q) → Q.card ≤ n)
    (c : Fin (w + 2) → κ) : ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ PolynomialRingsNs232 AlgebraicNumbers ((w + 1) * n + 1) P ∧
      ∀ τ ∈ S, eval (θ τ ∘ c) P = 0 := by
  classical
  have hac : IsAlgClosed AlgebraicNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : Countable AlgebraicNumbers := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hN := f.val_fld_2810 A X (polynomial_rings_iff_lem_218 θ) (f.val_fld_4112 A κ X θ 𝒯 hM).1
  obtain ⟨schemesCurvesDef_666, polynomial_rings_prop_lem_664⟩ := hS.sub S h
  have cl := ((f.val_fld_1230 A κ X θ).1 S schemesCurvesDef_666.1).2.1 _ polynomial_rings_prop_lem_664
  have sub : S ⊆ X := by obtain ⟨T, -, e⟩ := cl; rw [e]; exact Set.sep_subset _ _
  have artin_galois_le_lem_820 : ∀ τ ∈ S, core_arithmetic_eq_lem_236 X θ AlgebraicNumbers τ ⊆ S := fun τ hτ y hy => by
    obtain ⟨T, hT, e⟩ := cl
    rw [e] at hτ ⊢
    exact ⟨hy.1, fun u hu => hy.2 u (hT hu) (hτ.2 u hu)⟩
  have p2 := fun τ hτ => ((f.val_fld_3504 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 AlgebraicNumbers hac τ (sub hτ)).2
  obtain ⟨p, hp, hl⟩ := (f.val_fld_3504 A κ X θ 𝒯 hM).1 S AlgebraicNumbers schemesCurvesDef_666 (Set.countable_coe_iff.1 hK)
  have alg : ∀ c₀ (j : Fin w → κ) s, AlgebraicIndependent AlgebraicNumbers s → ∀ τ ∈ S, θ τ c₀ ≠ 0 → linear_recurrence_le_lem θ c₀ τ ∘ j = s → ∀ a,
      linear_recurrence_le_lem θ c₀ τ a ∈ algebraicClosure (artinGaloisDef_162 AlgebraicNumbers 1 s) ℂ := fun c₀ j s hs τ hτ hc e a => by
    refine core_arithmetic_mem_lem_456 (K := AlgebraicNumbers) s
      (fun k hk => isAlgebraic_algebraMap (⟨k, artin_galois_le_lem_1656 s hk⟩ : artinGaloisDef_162 AlgebraicNumbers 1 s)) (artin_galois_mem_lem_828 _) hs _ fun hi => ?_
    have h1 := ((p2 τ hτ c₀ hc).2 _).2 ⟨Fin.cons a j, by rw [Fin.comp_cons, e]; exact hi⟩
    have h2 := hN.2.2.2.1 _ _ (artin_galois_le_lem_820 τ hτ)
    omega
  have deg : ∀ c₀ (j : Fin w → κ), θ p c₀ ≠ 0 → AlgebraicIndependent AlgebraicNumbers (linear_recurrence_le_lem θ c₀ p ∘ j) →
      PolynomialRingsDegreesNs (artinGaloisDef_162 AlgebraicNumbers 1 (linear_recurrence_le_lem θ c₀ p ∘ j)) n (θ p) := fun c₀ j hc hs => by
    have hE := artin_galois_eq_lem_5146 (K := AlgebraicNumbers) (ζ := 1) (linear_recurrence_le_lem θ c₀ p ∘ j)
    obtain ⟨d, σ, s1, -, ⟨L, a1, a2, a3⟩, s2⟩ := (f.val_fld_6430 _ hE).2.2 κ (θ p) (hM.ne p (sub hp)) fun c₁ a => by
      rw [← WittSubspaceNs26.schemes_curves_eq_lem_1602 hc]
      exact mem_algebraicClosure_iff.1 (div_mem (alg c₀ j _ hs p hp hc rfl a) (alg c₀ j _ hs p hp hc rfl c₁))
    have z := fun i => s1 i ζ (artin_galois_le_lem_1656 _ hζ)
    choose q hq _ using fun i => hS.galois_mem_lem_4 (σ i) (z i) p (sub hp)
    have inj : ∀ i i', ConvexMeasureNs1122 (θ (q i)) (θ (q i')) → i = i' := fun i i' e =>
      s2 i i' (artin_galois_eq_lem_9188 (hq i).2.2 (hq i').2.2 e)
    refine ⟨L, a1, a2.trans ?_, a3⟩
    have := hn c₀ j (linear_recurrence_le_lem θ c₀ p ∘ j) ((Set.countable_pi (s := fun _ : κ =>
        ((algebraicClosure (artinGaloisDef_162 AlgebraicNumbers 1 (linear_recurrence_le_lem θ c₀ p ∘ j)) ℂ).toSubfield : Set ℂ))
        fun _ => Set.countable_coe_iff.1 (core_arithmetic_prop_lem_3812 _)).mono (by
          rintro _ ⟨τ, b, rfl⟩ a
          exact alg c₀ j _ hs τ b.1 b.2.1 b.2.2 a)) (Finset.univ.image q)
      (Finset.forall_mem_image.2 fun i _ => by
        obtain ⟨a, a0, e⟩ := (hq i).2.2
        have e' : ∀ c, θ (q i) c = a * σ i (θ p c) := fun c => by simpa using congrFun e c
        refine ⟨(((((f.val_fld_6206 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS).2.2 (σ i) (z i)).2 p (q i) (hq i)).2 _
          fun y hy => s1 i y (artin_galois_le_lem_1656 _ hy)).2 S cl).1.1 hp, ?_, funext fun k => ?_⟩
        · rw [e']; exact mul_ne_zero a0 ((map_ne_zero _).2 hc)
        · have := s1 i _ (artin_galois_mem_lem_828 (K := AlgebraicNumbers) (ζ := 1) (linear_recurrence_le_lem θ c₀ p ∘ j) k)
          simp only [Function.comp, linear_recurrence_le_lem, map_div₀] at this ⊢
          rw [e', e', mul_div_mul_left _ _ a0, this])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ e => congrArg q (inj i i' e))
    rwa [Finset.card_image_of_injective _ fun i i' e => inj i i' ⟨1, one_ne_zero, by rw [e, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin] at this
  have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) AlgebraicNumbers), P ≠ 0 ∧ k ≤ (w + 1) * n + 1 ∧
      P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap AlgebraicNumbers ℂ) (rename c P)) = 0 := by
    by_cases hc : θ p (c 0) = 0
    · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
    obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 (A := AlgebraicNumbers) (n := 1 * n) (linear_recurrence_le_lem θ (c 0) p)
      (((p2 p hp _ hc).2 w).1 (hw.ge.trans (hN.2.2.2.1 _ _ hl))) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := deg _ j hc hj
        exact artin_galois_prop_lem_1864 (artin_galois_prop_lem_374 one_pos (one_pow 1) _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap AlgebraicNumbers _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
      (c ∘ Fin.succ)
    obtain ⟨P, p1, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := artin_galois_eq_lem_14 R r1
    refine ⟨_, P, p1, (r2.trans (by rw [one_mul])).trans (Nat.le_succ _), core_arithmetic_ne_zero_lem_70, ?_⟩
    rw [← WittSubspaceNs26.schemes_curves_iff_of_mvpoly_poly_lem_4 (core_arithmetic_ne_zero_lem_70.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← matrix_linear_le_lem_238, ← matrix_linear_le_lem_512]
    congr 2
    funext i
    exact Fin.cases (div_self hc) (fun _ => rfl) i
  obtain ⟨k, P, p1, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := this
  refine ⟨map (algebraMap AlgebraicNumbers ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap AlgebraicNumbers ℂ).injective)).2 p1,
    ⟨⟨k, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
  rw [← eval_rename, ← map_rename]
  exact (hl hτ).2 _ ⟨k, _, matrix_linear_le_lem_512.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ core_arithmetic_iff_lem_736

end ArtinGaloisNs298.S
