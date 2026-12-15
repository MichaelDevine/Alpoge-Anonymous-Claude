import Proofs.WittSubspace.FlatMatrixLinearStruct290
import Proofs.ArtinGalois.FlatMatrixLinearEq
import Proofs.PolynomialRings.WittSubspaceNs10MatrixLinearEq
import Proofs.WittSubspace.WittSubspaceNs10CoeffEqPrime
import Proofs.PolynomialRings.WittSubspaceNs10PolynomialRingsEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

namespace MatrixLinearNs2434

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem matrix_linear_eq_lem_10392 {ι ι' : Type} (f : ι → ι') :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (fun l => threeSiteGhzOrWittVar p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p) (f l)) =
      wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← polynomial_rings_eq_lem_6334 p (MatrixLinearNs370.AlgClosureLoc6 p) _ ι ι' n f (threeSiteGhzOrWittVar p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p)) G, witt_subspace_eq_lem_1172]

theorem matrix_linear_eq_of_mvpoly_poly_lem_344 {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)) :
    wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n f (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) h) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename f h) := by
  have e : (wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n f).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι' => n) (MatrixLinearNs370.AlgClosureLoc6 p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact witt_subspace_eq_lem_480 p _ _ _ n f l
  exact DFunLike.congr_fun e h

theorem matrix_linear_eq_of_mvpoly_poly_lem_352 {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n f (mvpolyPolySubmoduleDef_26 p n g) = mvpolyPolySubmoduleDef_26 p n (rename f g) := by
  rw [mvpolyPolySubmoduleDef_26, mvpolyPolySubmoduleDef_26, matrix_linear_eq_of_mvpoly_poly_lem_344, map_rename]

theorem matrix_linear_eq_lem_5610 {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : ConvexMeasureNs280 p n ι) :
    wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n g (wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n f Q) = wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (g ∘ f) Q := by
  simp only [wittSubspaceDef_466]
  exact rename_rename _ _ Q

theorem mvpoly_poly_eq_lem_1716 {ι : Type} (a b : MvPolynomial ι ℤ) : mvpolyPolySubmoduleDef_26 p n (a * b) = mvpolyPolySubmoduleDef_26 p n a * mvpolyPolySubmoduleDef_26 p n b := by
  simp only [mvpolyPolySubmoduleDef_26, map_mul]

theorem mvpoly_poly_sum_mem_lem_22 {ι : Type} (a b : MvPolynomial ι ℤ) : mvpolyPolySubmoduleDef_26 p n (a - b) = mvpolyPolySubmoduleDef_26 p n a - mvpolyPolySubmoduleDef_26 p n b := by
  simp only [mvpolyPolySubmoduleDef_26, map_sub]

theorem sum_mem_of_mvpoly_poly_lem_8 {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    mvpolyPolySubmoduleDef_26 p n (∑ i ∈ s, a i) = ∑ i ∈ s, mvpolyPolySubmoduleDef_26 p n (a i) := by
  simp only [mvpolyPolySubmoduleDef_26, map_sum]

theorem witt_subspace_mem_lem_580 {ι : Type} (ω : ι → ℝ) :
    (1 : ConvexMeasureNs280 p n ι) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω 0 := by
  simpa using abs_mem_lem_232 (p := p) (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω 0)) 0

theorem sum_prod_mem_lem_224 {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → ConvexMeasureNs280 p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580 (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact witt_subspace_mem_lem_190 (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem matrix_linear_mem_of_mvpoly_poly_lem_148 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) g ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [IsPolynomialRingsExistsPred102, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (ArtinGaloisNs2400.witt_subspace_mem_lem_394 (h a ha) ?_)
  refine sum_prod_mem_lem_224 ω a.support _ _ fun l _ => ?_
  have hX := ArtinGaloisNs2400.witt_subspace_mem_lem_518 (p := p) hn ω l
  rw [IsPolynomialRingsExistsPred102, aeval_X] at hX
  exact abs_mem_lem_232 hX (a l)

theorem matrix_linear_mem_of_submodule_lem_122 {ι : Type} (A : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (ConvexMeasureNs280 p n ι)) {a b c : ℝ} {x y : ConvexMeasureNs280 p n ι}
    (hx : x ∈ A * IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 a) (hy : y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => ArtinGaloisNs2400.witt_subspace_mem_lem_394 hab (witt_subspace_mem_lem_190 hu' hv')) core_arithmetic_eq_lem_15176)) h

theorem artin_galois_le_of_prime_lem_20 {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : ArtinGaloisNs1088 p κ (ConvexMeasureNs280 p n ι)) :
    submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k r ≤ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => ArtinGaloisNs2400.witt_subspace_mem_lem_394 (by exact_mod_cast hk) hQ)

theorem matrix_linear_eq_lem_1392 {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end MatrixLinearNs2434

open MatrixLinearNs2434 in
theorem matrix_linear_le_lem_1620 : IsWittSubspaceEqPred388 := by
  intro h_step_hyp_62672 F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 h_le_hyp_8336 h_step_hyp_40974 h_step_hyp_39300 h_step_hyp_7322 h_eq_hyp_1930 hh
  classical
  have schemes_curves_mem_lem_272 : 1 ≤ k' := by omega
  have h0 := h_step_hyp_62672 p n k ι (MvpolyPolyAbsStruct14 ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, mvpolyPolyAbsDef_10, mvpolyPolyAbsDef_66, rename_rename]) rfl rfl
  have h1 := h_step_hyp_62672 p n k' (Ext ι Φ Ψ) (MvpolyPolyAbsStruct14 ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use) (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [matrix_linear_eq_lem_10392 (Sum.inl ∘ Sum.inl)] at h0
  rw [matrix_linear_eq_lem_10392 Sum.inl] at h1
  obtain ⟨h_sum_mem_hyp_86, -, h_step_hyp_53686, -⟩ := h0
  obtain ⟨-, -, -, h_step_hyp_31922⟩ := h1
  rw [h_le_hyp_8336] at h_step_hyp_31922
  have hb1 : ∀ a : MvpolyPolyAbsStruct14 ι Φ Ψ, mvpolyPolySubmoduleDef_26 p n (X a) ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 :=
    fun a => by rw [mvpolyPolySubmoduleDef_26, map_X]; exact ArtinGaloisNs2400.witt_subspace_mem_lem_518 hn 1 a
  have h_step_hyp_34096 : ∀ a : MvpolyPolyAbsStruct14 ι Φ Ψ, mvpolyPolySubmoduleDef_26 p n (X a) ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (τ a) :=
    fun a => by rw [mvpolyPolySubmoduleDef_26, map_X]; exact ArtinGaloisNs2400.witt_subspace_mem_lem_518 hn τ a
  have hΛ : ∀ f, mvpolyPolySubmoduleDef_26 p n (c.Λ f) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ⊓
      IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨IsPolyCoeffNatDegLePred6, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨matrix_linear_mem_of_mvpoly_poly_lem_148 hn _ _ _ fun a ha => ?_, matrix_linear_mem_of_mvpoly_poly_lem_148 hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans IsPolyCoeffNatDegLePred6
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have val_fld_5668 : ∀ f, mvpolyPolySubmoduleDef_26 p n (rename (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (c.Λ f)) ∈
      IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := fun f => by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_352]
    exact h_step_hyp_53686 _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have h_step_hyp_11564 : ∀ f, mvpolyPolySubmoduleDef_26 p n (rename (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (c.Λ f)) ∈
      IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (t * c.lam f) := fun f => by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_352]
    exact (polynomial_rings_eq_lem_1960 p (MatrixLinearNs370.AlgClosureLoc6 p) ι (MvpolyPolyAbsStruct14 ι Φ Ψ) n (Sum.inl ∘ Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, h_step_hyp_40974, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have h_step_hyp_61992 : mvpolyPolySubmoduleDef_26 p n (omega (Ψ := Ψ) c.Λ) = mvpolyPolySubmoduleDef_26 p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, mvpolyPolySubmoduleDef_26 p n (X (.inr (.inr f))) * mvpolyPolySubmoduleDef_26 p n (rename (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (c.Λ f)) := by
    rw [omega, mvpoly_poly_eq_lem_1716, sum_mem_of_mvpoly_poly_lem_8]
    simp only [mvpoly_poly_eq_lem_1716]
  have h_step_hyp_14296 : mvpolyPolySubmoduleDef_26 p n (omega (Ψ := Ψ) c.Λ) ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * k + 2 : ℕ) := by
    rw [h_step_hyp_61992]
    refine ArtinGaloisNs2400.witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (hb1 _) (Submodule.sum_mem _ fun f _ => witt_subspace_mem_lem_190 (hb1 _) (val_fld_5668 f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have h_step_hyp_18196 : mvpolyPolySubmoduleDef_26 p n (omega (Ψ := Ψ) c.Λ) ∈ IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ ((W + 1) * t) := by
    rw [h_step_hyp_61992]
    have h_abs_hyp_36 : ∀ f, mvpolyPolySubmoduleDef_26 p n (X (.inr (.inr f))) * mvpolyPolySubmoduleDef_26 p n (rename (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (c.Λ f)) ∈
        IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (W * t) := fun f =>
      ArtinGaloisNs2400.witt_subspace_mem_lem_394 (le_of_eq (by ring)) (witt_subspace_mem_lem_190 (ArtinGaloisNs2400.witt_subspace_mem_lem_394 (h_eq_hyp_1930 f) (h_step_hyp_34096 _)) (h_step_hyp_11564 f))
    refine ArtinGaloisNs2400.witt_subspace_mem_lem_394 (le_of_eq ?_) (witt_subspace_mem_lem_190 (h_step_hyp_34096 _) (Submodule.sum_mem _ fun f _ => h_abs_hyp_36 f))
    rw [h_step_hyp_39300]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨h_step_hyp_14296, h_step_hyp_18196⟩, ?_⟩
  set T := submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j i)) ⊔
    submoduleMvpolyPolyDef_8 p n k' (fun i => map (Int.castRingHom (WittSubspaceNs46 p)) (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have h_eq_hyp_322 : ∀ P, c.IsArtinGaloisMemPred54 p P → mvpolyPolySubmoduleDef_26 p n (omega (Ψ := Ψ) c.Λ) * wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n
      (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) P ∈ T * IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, h_step_hyp_55674, h_deg_hyp_20⟩ := artin_galois_prop_of_mvpoly_poly_lem_234 p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => h_step_hyp_40974 l) h_step_hyp_39300 (fun f ψ => h_step_hyp_7322 f ψ) hP.1 hP.2
    have hN1 := h_step_hyp_31922 _ hN
    have h_step_hyp_10304 : wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl : Ext ι Φ Ψ → MvpolyPolyAbsStruct14 ι Φ Ψ)
        (mvpolyPolySubmoduleDef_26 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, mvpolyPolySubmoduleDef_26 p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          extend_2 p n (R f ψ)) =
        mvpolyPolySubmoduleDef_26 p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          mvpolyPolySubmoduleDef_26 p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_352, rename_X, ArtinGaloisNs2400.artin_galois_prop_lem_32, matrix_linear_eq_lem_5610]
    have hD : ∀ f, wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ)
        (mvpolyPolySubmoduleDef_26 p n (c.Λ f) * P - ∑ ψ ∈ c.use f, mvpolyPolySubmoduleDef_26 p n (c.μ f ψ) * R f ψ) =
        mvpolyPolySubmoduleDef_26 p n (rename (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (c.Λ f)) *
          wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, mvpolyPolySubmoduleDef_26 p n (rename (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (c.μ f ψ)) *
          wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_352]
    have hr : ∀ f, ∀ ψ ∈ c.use f, mvpolyPolySubmoduleDef_26 p n (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        mvpolyPolySubmoduleDef_26 p n (X (.inr (.inl 4))) * mvpolyPolySubmoduleDef_26 p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          mvpolyPolySubmoduleDef_26 p n (X (.inr (.inr f))) * mvpolyPolySubmoduleDef_26 p n (rename (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [mvpolyPolyAbsDef_10, if_pos hψ, mvpoly_poly_sum_mem_lem_22, mvpoly_poly_eq_lem_1716]
    rw [h_step_hyp_61992, matrix_linear_eq_lem_1392 (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ => mvpolyPolySubmoduleDef_26 p n (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← h_step_hyp_10304]
    have h_step_hyp_23294 : submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (fun i => symbol p n (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (artin_galois_le_of_prime_lem_20 (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := h_sum_mem_hyp_86 _ (h_step_hyp_55674 f)
      have hx' : _ ∈ T * IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (h_step_hyp_23294 ha) hb) hx
      rw [show ∀ a b d : ConvexMeasureNs280 p n (MvpolyPolyAbsStruct14 ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact matrix_linear_mem_of_submodule_lem_122 T hx' (witt_subspace_mem_lem_190 (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (ArtinGaloisNs2400.artin_galois_mem_of_mvpoly_poly_lem_98 hn k' schemes_curves_mem_lem_272 _ _)) ?_
      exact ArtinGaloisNs2400.witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (hb1 _) (h_step_hyp_53686 _ _ (h_deg_hyp_20 f ψ hψ)))
    · rw [mul_comm (mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (MvpolyPolyAbsStruct14 ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (ArtinGaloisNs2400.witt_subspace_mem_lem_394 (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have h_step_hyp_40868 : IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → MvpolyPolyAbsStruct14 ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [matrix_linear_eq_of_mvpoly_poly_lem_344, rename_rename, hx]
  rw [h_step_hyp_40868]
  suffices hS : ∀ y ∈ Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {P | c.IsArtinGaloisMemPred54 p P} * IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
      mvpolyPolySubmoduleDef_26 p n (omega (Ψ := Ψ) c.Λ) * wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) y ∈
        T * IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => mvpolyPolySubmoduleDef_26 p n (omega (Ψ := Ψ) c.Λ) *
      wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl ∘ Sum.inl : ι → MvpolyPolyAbsStruct14 ι Φ Ψ) (m * q) ∈
        T * IsSubmoduleAbsLePred p (fun _ : MvpolyPolyAbsStruct14 ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact matrix_linear_mem_of_submodule_lem_122 T (h_eq_hyp_322 P hP) (h_step_hyp_53686 _ _ hq) (by push_cast; linarith)

end Arithmetic2.Flat
