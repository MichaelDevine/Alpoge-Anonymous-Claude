import Proofs.WittSubspace.FlatExt
import Proofs.WittSubspace.WittSubspaceNs10WittEq238
import Proofs.PolynomialRings.WittSubspaceNs10MatrixLinearEq
import Proofs.WittSubspace.WittSubspaceNs10WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs10CoeffEqPrime
import Proofs.PolynomialRings.WittSubspaceNs10PolynomialRingsEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

namespace ArtinGaloisNs2400

theorem matrix_linear_eq_lem_1392 {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) :
    M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) +
          ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ =
      ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ =
      (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f =
      (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring

theorem sum_eq_zero_lem_4 {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) :
    ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]

theorem schemes_curves_eq_of_mvpoly_poly_lem_170 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem witt_subspace_eq_lem_2702 (hn : 0 < n) {ι : Type} (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) = X (σ := ConvexMeasureNs106 (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos hn]

theorem polynomial_rings_eq_of_prime_lem (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : ConvexMeasureNs106 (fun _ : ι => n)) (core_arithmetic_eq_lem_15176 : v.1.2 = 0) :
    deg_ne_lem p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, nsmul_eq_mul, Nat.cast_pow, core_arithmetic_eq_lem_15176, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem witt_subspace_mem_lem_518 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω (ω l) := by
  classical
  let v : ConvexMeasureNs106 (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [witt_subspace_eq_lem_2702 hn]
  refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (polynomial_rings_eq_of_prime_lem hn ω _ rfl).le

theorem witt_subspace_mem_lem_394 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : ConvexMeasureNs280 p n ι}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ) : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ' :=
  (supp_iff_lem_50 (p := p)).2 fun a ha => ((supp_iff_lem_50 (p := p)).1 hQ a ha).trans h

theorem artin_galois_prop_lem_32 {ι Φ Ψ : Type} :
    extend_2 p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [extend_2, ideal_eq_lem_354, wittSubspaceDef_466]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _

theorem artin_galois_prop_of_mvpoly_poly_lem_20 {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    extend_2 p n (Φ := Φ) (Ψ := Ψ) (mvpolyPolySubmoduleDef_26 p n f) = mvpolyPolySubmoduleDef_26 p n (rename Sum.inl f) := by
  have h : (extend_2 p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((IsPolynomialRingsExistsPred102 p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom.comp (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_170 fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [artin_galois_prop_lem_32]
    exact witt_subspace_eq_lem_480 p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f

theorem witt_eq_of_mvpoly_poly_lem_12 {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p))
      (map (Int.castRingHom (WittSubspaceNs46 p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem coeff_eq_of_mvpoly_poly_lem_386 {ι : Type} (f : MvPolynomial ι ℤ) :
    mvpolyPolySubmoduleDef_26 p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (ConvexMeasureNs280 p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (ConvexMeasureNs280 p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (ConvexMeasureNs280 p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)))) := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_170 fun l => ?_
    simp [IsPolynomialRingsExistsPred102, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this

theorem artin_galois_mem_of_mvpoly_poly_lem_98 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    mvpolyPolySubmoduleDef_26 p n (r j) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : ConvexMeasureNs106 (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := polynomial_rings_eq_of_prime_lem hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast hk
  · rw [coeff_eq_of_mvpoly_poly_lem_386]
    simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

end ArtinGaloisNs2400

open ArtinGaloisNs2400 in
theorem artin_galois_prop_of_mvpoly_poly_lem_234 (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : ConvexMeasureNs280 p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (h_step_hyp_40974 : ∀ l, τ (.inl l) = w l * t) (h_step_hyp_39300 : τ (.inr (.inl 1)) = t)
    (h_step_hyp_7322 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ IsSubmoduleAbsLePred p _ _ 1 k) (matrix_linear_eq_lem_5150 : ∀ f, ArtinGaloisNs134 p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) :
    ∃ R : Φ → Ψ → ConvexMeasureNs280 p n ι,
      mvpolyPolySubmoduleDef_26 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          extend_2 p n (R f ψ) ∈
        submoduleMvpolyPolyDef_8 p n k' (fun i => map (Int.castRingHom (WittSubspaceNs46 p)) (mvpolyPolyAbsDef_66 ρ Λ μ use i)) (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
      (∀ f, mvpolyPolySubmoduleDef_26 p n (Λ f) * P - ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (μ f ψ) * R f ψ ∈ submodulePrimeDef_6 p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → ConvexMeasureNs280 p n ι, (∀ ψ ∈ use f, R ψ ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ⊓
      IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      mvpolyPolySubmoduleDef_26 p n (Λ f) * P - ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (μ f ψ) * R ψ ∈ submodulePrimeDef_6 p n k ρ := by
    intro f
    have h := matrix_linear_eq_lem_5150 f
    unfold ArtinGaloisNs134 at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, h_le_hyp_14146, rfl⟩ := sum_eq_zero_lem_4 (use f) _ _ x hx
    exact ⟨R, h_le_hyp_14146, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R h_le_hyp_14146 h_step_hyp_55674 using hR
  refine ⟨R, ?_, h_step_hyp_55674, fun f ψ hψ => (Submodule.mem_inf.1 (h_le_hyp_14146 f ψ hψ)).1⟩
  have schemes_curves_mem_lem_272 : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, mvpolyPolySubmoduleDef_26 p n (X a) ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 :=
    fun a => by rw [mvpolyPolySubmoduleDef_26, map_X]; exact witt_subspace_mem_lem_518 hn 1 a
  have h_step_hyp_34096 : ∀ a : Ext ι Φ Ψ, mvpolyPolySubmoduleDef_26 p n (X a) ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (τ a) :=
    fun a => by rw [mvpolyPolySubmoduleDef_26, map_X]; exact witt_subspace_mem_lem_518 hn τ a
  have h_eq_hyp_908 := (polynomial_rings_eq_lem_1960 p (MatrixLinearNs370.AlgClosureLoc6 p) ι (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have h_mem_hyp_3564 : ∀ x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
      extend_2 p n (Φ := Φ) (Ψ := Ψ) x ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := fun x hx => by
    have := h_eq_hyp_908 (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [artin_galois_prop_lem_32]
    exact this
  have h_mem_hyp_4110 : ∀ f, ∀ ψ ∈ use f, extend_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
    fun f ψ hψ => h_mem_hyp_3564 _ (Submodule.mem_inf.1 (h_le_hyp_14146 f ψ hψ)).1
  have h_mem_hyp_1110 := h_mem_hyp_3564 P hP
  have h_mem_hyp_854 : ∀ f, ∀ ψ ∈ use f, extend_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (t * (((E + lam f : ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (polynomial_rings_eq_lem_1960 p (MatrixLinearNs370.AlgClosureLoc6 p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [h_step_hyp_40974, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (h_le_hyp_14146 f ψ hψ)).2)
    rw [artin_galois_prop_lem_32]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      extend_2 p n (R f ψ) ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => witt_subspace_mem_lem_190 (hb1 _) (h_mem_hyp_4110 f ψ hψ)
  have val_fld_588 : _ ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k' : ℝ) := witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (hb1 (Sum.inr (Sum.inl 1))) hS)
  have h_sum_mem_hyp_134 : ∑ f, ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      extend_2 p n (R f ψ) ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => witt_subspace_mem_lem_394 (le_of_eq (by push_cast; ring))
      (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_394 (h_step_hyp_7322 f ψ) (h_step_hyp_34096 _)) (h_mem_hyp_854 f ψ hψ))
  have h_le_hyp_1274 := h_step_hyp_34096 (Sum.inr (Sum.inl 1))
  rw [h_step_hyp_39300] at h_le_hyp_1274
  have h_step_hyp_11970 : _ ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (((G : ℝ) + 1) * t) :=
    witt_subspace_mem_lem_394 (le_of_eq (by ring)) (witt_subspace_mem_lem_190 h_le_hyp_1274 h_sum_mem_hyp_134)
  have h_step_hyp_34084 : submoduleMvpolyPolyDef_8 p n k' (fun i => map (Int.castRingHom (WittSubspaceNs46 p)) (mvpolyPolyAbsDef_66 ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (mvpolyPolyAbsDef_66 ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [submoduleMvpolyPolyDef_8, witt_eq_of_mvpoly_poly_lem_12, mvpolyPolySubmoduleDef_26, map_X, pow_one]
  rw [h_step_hyp_34084, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨val_fld_588, h_step_hyp_11970⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have h_eq_hyp_322 := matrix_linear_eq_lem_1392 use (mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 0)))) (mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 1))))
    (mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 2)))) (mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 3))))
    (extend_2 p n (Φ := Φ) (Ψ := Ψ) P) (mvpolyPolySubmoduleDef_26 p n (mvpolyPolyAbsDef_66 ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => mvpolyPolySubmoduleDef_26 p n (rename Sum.inl (Λ f)))
    (fun f => extend_2 p n (Φ := Φ) (Ψ := Ψ) (mvpolyPolySubmoduleDef_26 p n (Λ f) * P - ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (rename Sum.inl (μ f ψ)) * extend_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => mvpolyPolySubmoduleDef_26 p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => extend_2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => mvpolyPolySubmoduleDef_26 p n (mvpolyPolyAbsDef_66 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => mvpolyPolySubmoduleDef_26 p n (mvpolyPolyAbsDef_66 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [mvpolyPolyAbsDef_66, mvpolyPolySubmoduleDef_26]) (fun f ψ hψ => by simp [mvpolyPolyAbsDef_66, hψ, mvpolyPolySubmoduleDef_26])
    (fun f ψ hψ => by simp [mvpolyPolyAbsDef_66, hψ, mvpolyPolySubmoduleDef_26]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, artin_galois_prop_of_mvpoly_poly_lem_20])
  beta_reduce at h_eq_hyp_322
  rw [h_eq_hyp_322]
  have hrel : ∀ j, mvpolyPolySubmoduleDef_26 p n (mvpolyPolyAbsDef_66 ρ Λ μ use j) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (mvpolyPolyAbsDef_66 ρ Λ μ use i)) :=
    fun j => artin_galois_mem_of_mvpoly_poly_lem_98 hn k' (by omega) _ j
  have hN : ∀ {x y : ConvexMeasureNs280 p n (Ext ι Φ Ψ)}, x ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (mvpolyPolyAbsDef_66 ρ Λ μ use i)) →
      y ∈ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (mvpolyPolyAbsDef_66 ρ Λ μ use i))) *
          IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 3))) * extend_2 p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * extend_2 p n (R f ψ) -
      mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 2))) * mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * extend_2 p n (R f ψ) ∈
      IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k' : ℝ) :=
    sub_mem (add_mem (witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (hb1 _) h_mem_hyp_1110))
      (sum_mem fun f _ => sum_mem fun ψ hψ => witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (hb1 _) (h_mem_hyp_4110 f ψ hψ))))
      (witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (hb1 _) (hb1 _)) hS))
  have h_mem_hyp_1374 : ∀ i, (fun i => symbol p n (mvpolyPolyAbsDef_66 ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [witt_eq_of_mvpoly_poly_lem_12, witt_eq_of_mvpoly_poly_lem_12, map_rename, mvpoly_poly_abs_eq_lem_26]
  have h_eq_hyp_4572 := witt_subspace_eq_lem_2678 polynomial_rings_eq_lem_1960 polynomial_rings_eq_lem_6334 p (MatrixLinearNs370.AlgClosureLoc6 p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (mvpolyPolyAbsDef_66 ρ Λ μ use i)) (by omega) h_mem_hyp_1374
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ f, extend_2 p n (Φ := Φ) (Ψ := Ψ) (mvpolyPolySubmoduleDef_26 p n (Λ f) * P - ∑ ψ ∈ use f, mvpolyPolySubmoduleDef_26 p n (μ f ψ) * R f ψ) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' (fun i => symbol p n (mvpolyPolyAbsDef_66 ρ Λ μ use i)) *
        IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((1 : ℝ) * k) := fun f => by
    rw [artin_galois_prop_lem_32]
    have := Submodule.mem_map_of_mem (f := (wittSubspaceDef_466 (MatrixLinearNs370.AlgClosureLoc6 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toLinearMap) (h_step_hyp_55674 f)
    rw [submodulePrimeDef_6, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' h_eq_hyp_4572 h_eq_hyp_908) this
  have h_step_hyp_42674 : IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((1 : ℝ) * k) *
      IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 2 ≤ IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (witt_subspace_mem_lem_394 (by linarith) h_mem_hyp_1110)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (witt_subspace_mem_lem_394 (by linarith) (h_mem_hyp_4110 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (hb1 _) (h_mem_hyp_4110 f ψ hψ)))
  · rw [show ∀ a b : ConvexMeasureNs280 p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inl 1))) *
        mvpolyPolySubmoduleDef_26 p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈
        IsSubmoduleAbsLePred p (fun _ : Ext ι Φ Ψ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 2 :=
      sub_mem (witt_subspace_mem_lem_394 (by norm_num) (hb1 _)) (witt_subspace_mem_lem_394 (by norm_num) (witt_subspace_mem_lem_190 (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (polynomial_rings_eq_of_mvpoly_poly_lem_560 f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl h_step_hyp_42674) h3)

theorem artin_galois_eq_lem_6326 : ArtinGaloisNs2400 := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht h_step_hyp_40974 h_step_hyp_39300 h_step_hyp_7322 hP matrix_linear_eq_lem_5150
  obtain ⟨R, h₁, h₂, -⟩ := artin_galois_prop_of_mvpoly_poly_lem_234 p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht h_step_hyp_40974 h_step_hyp_39300 h_step_hyp_7322 hP matrix_linear_eq_lem_5150
  exact ⟨R, h₁, h₂⟩

end Arithmetic2.Flat
