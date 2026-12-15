module
public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPolyPred44
public import Proofs.WittSubspace.AbelianHeightsAbelianHeightsNs38
public import Proofs.AbelianHeights.AbelianHeights86

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype

def mvpolyPolyMvpolyDef_234 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : MvPolynomial (σ ⊕ Unit) ℤ :=
  q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr ()))

def mvpolyPolyDef_772 (σ : Type) (wt : ℕ) : σ ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => wt


namespace MatrixLinearNs2302

theorem matrix_linear_eq_of_mvpoly_poly_lem_558 {σ S : Type} [CommRing S] (q : Polynomial (MvPolynomial σ ℤ)) (t : σ → S) (y : S) :
    aeval (Sum.elim t fun _ => y) (mvpolyPolyMvpolyDef_234 q) = q.eval₂ (aeval (R := ℤ) t).toRingHom y := by
  rw [mvpolyPolyMvpolyDef_234, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · ext <;> simp
  · simp

theorem poly_deriv_eq_of_mvpoly_lem_72 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) :
    pderiv (Sum.inr ()) (mvpolyPolyMvpolyDef_234 q) = mvpolyPolyMvpolyDef_234 (Polynomial.derivative q) := by
  have h0 : ∀ a : MvPolynomial σ ℤ, pderiv (Sum.inr ()) (rename Sum.inl a : MvPolynomial (σ ⊕ Unit) ℤ) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, pderiv_X]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [mvpolyPolyMvpolyDef_234, Polynomial.eval₂_add, Polynomial.derivative_add, map_add] at *; rw [hp, hq]
  | monomial k a =>
    simp only [mvpolyPolyMvpolyDef_234, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, h0, pderiv_X_self]
    cases k with
    | zero => simpa using h0 a
    | succ k =>
      simp [Polynomial.eval₂_monomial, h0, Polynomial.derivative_monomial]
      ring

theorem weighted_homog_prop_of_mvpoly_poly_lem_30 {σ τ R : Type} [CommSemiring R] {e : σ → τ} (he : Function.Injective e)
    {w : σ → ℕ} {w' : τ → ℕ} (hw : ∀ i, w' (e i) = w i) {P : MvPolynomial σ R} {D : ℕ}
    (hP : P.IsWeightedHomogeneous w D) : (rename e P).IsWeightedHomogeneous w' D := by
  classical
  intro c hc
  rw [← MvPolynomial.mem_support_iff, support_rename_of_injective he, Finset.mem_image] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [← hP (MvPolynomial.mem_support_iff.1 hc')]
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, hw, add_mul]

theorem weighted_homog_prop_of_mvpoly_poly_lem_82 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {wt D : ℕ}
    (hq : ∀ i, q.coeff i = 0 ∨ ∃ d, d + i * wt = D ∧ (q.coeff i).IsHomogeneous d) :
    (mvpolyPolyMvpolyDef_234 q).IsWeightedHomogeneous (mvpolyPolyDef_772 σ wt) D := by
  rw [mvpolyPolyMvpolyDef_234, Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rcases hq i with h | ⟨d, hd, h⟩
  · simp [h, isWeightedHomogeneous_zero]
  · rw [← hd]
    refine (weighted_homog_prop_of_mvpoly_poly_lem_30 Sum.inl_injective (w' := mvpolyPolyDef_772 σ wt) (fun _ => rfl) h).mul ?_
    have := (isWeightedHomogeneous_X (R := ℤ) (mvpolyPolyDef_772 σ wt) (Sum.inr ())).pow i
    simpa [mvpolyPolyDef_772, mul_comm] using this

theorem ideal_mem_of_mvpoly_poly_lem_68 {σ : Type} {w : σ → ℕ} {F : MvPolynomial σ ℤ} {D : ℕ}
    (hF : F.IsWeightedHomogeneous w D) {G : MvPolynomial σ ℤ} (hG : G ∈ Ideal.span {F}) (m : ℕ) :
    weightedHomogeneousComponent w m G ∈ Ideal.span {F} := by
  classical
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hG
  clear hG
  induction H using MvPolynomial.induction_on' with
  | monomial d c =>
    have h := (isWeightedHomogeneous_monomial w d c rfl).mul hF
    rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h)]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact zero_mem _
  | add p q hp hq => rw [add_mul, map_add]; exact add_mem hp hq

end MatrixLinearNs2302

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

namespace MatrixLinearNs2302
variable {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : PolynomialRingsNs82 s ρ w θ u v n)

theorem weighted_homog_nat_deg_prop_lem :
    (mvpolyPolyMvpolyDef_234 π.F).IsWeightedHomogeneous (mvpolyPolyDef_772 _ π.wt) (π.F.natDegree * π.wt) := by
  refine weighted_homog_prop_of_mvpoly_poly_lem_82 fun i => ?_
  by_cases hi : i ≤ π.F.natDegree
  · exact Or.inr ⟨_, by rw [← add_mul, Nat.sub_add_cancel hi], π.homogeneous.2.1 i hi⟩
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

theorem poly_weighted_homog_deriv_prop_lem :
    (mvpolyPolyMvpolyDef_234 (Polynomial.derivative π.F)).IsWeightedHomogeneous (mvpolyPolyDef_772 _ π.wt)
      ((π.F.natDegree - 1) * π.wt) := by
  refine weighted_homog_prop_of_mvpoly_poly_lem_82 fun i => ?_
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ π.F.natDegree
  · refine Or.inr ⟨(π.F.natDegree - (i + 1)) * π.wt, by rw [← add_mul]; congr 1; omega, ?_⟩
    have hc : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1).IsHomogeneous 0 := by
      simpa using isHomogeneous_C (Fin (n + 2)) ((i : ℤ) + 1)
    simpa using (π.homogeneous.2.1 (i + 1) hi).mul hc
  · left
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem weighted_homog_tot_deg_prop_lem (k : ι) :
    (mvpolyPolyMvpolyDef_234 (π.num (some k))).IsWeightedHomogeneous (mvpolyPolyDef_772 _ π.wt) π.Δ.totalDegree := by
  simpa using weighted_homog_prop_of_mvpoly_poly_lem_82 (π.homogeneous.2.2 (some k))

end MatrixLinearNs2302

open MatrixLinearNs2302

def PolynomialRingsNs82.cone_2 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : PolynomialRingsNs82 s ρ w θ u v n) (m : ℕ) : Cone where
  θ := Fin (n + 2)
  η := Unit
  Φ := γ × α
  A := Unit
  wt := fun _ => π.wt
  I := Ideal.span {mvpolyPolyMvpolyDef_234 π.F}
  IsMatrixLinearIffPred80 := fun _ hG m => ideal_mem_of_mvpoly_poly_lem_68 (weighted_homog_nat_deg_prop_lem π) hG m
  integral := fun y => ⟨π.F, π.monic.1, by cases y; exact Ideal.subset_span rfl⟩
  k₁ := 2 * m * π.Δ.totalDegree
  W := fun f : γ × α => (mvpolyPolyMvpolyDef_234 (π.num (some (v f.1))) * mvpolyPolyMvpolyDef_234 (π.num (some (θ f.2)))) ^ m
  weighted_homog_eq_fld := fun f => by
    have := ((weighted_homog_tot_deg_prop_lem π (v f.1)).mul (weighted_homog_tot_deg_prop_lem π (θ f.2))).pow m
    rw [show 2 * m * π.Δ.totalDegree = m • (π.Δ.totalDegree + π.Δ.totalDegree) by rw [smul_eq_mul]; ring]
    exact this
  bound := fun _ => {Sum.inr ()}
  eqn := fun _ _ => mvpolyPolyMvpolyDef_234 π.F
  abs_mem_lem_180 := fun _ _ => Ideal.subset_span rfl
  Δ := fun _ => rename Sum.inl π.Δ * mvpolyPolyMvpolyDef_234 (Polynomial.derivative π.F)
  weighted_homog_exists_fld := fun _ =>
    ⟨_, (weighted_homog_prop_of_mvpoly_poly_lem_30 Sum.inl_injective (w' := mvpolyPolyDef_772 _ π.wt) (fun _ => rfl)
      π.homogeneous.1).mul (poly_weighted_homog_deriv_prop_lem π)⟩
  matrix_det_dvd_fld := fun _ => by
    refine (dvd_of_eq ?_).trans (dvd_mul_left _ _)
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) ⟨Sum.inr (), Finset.mem_singleton_self _⟩]
    exact poly_deriv_eq_of_mvpoly_lem_72 π.F
  span := fun _ _ hG => Ideal.mul_mem_left _ _ (Ideal.span_mono
    (by rintro _ rfl; exact ⟨⟨Sum.inr (), Finset.mem_singleton_self _⟩, rfl⟩) hG)

def matrixLinearDef_294 (s m c : ℕ) : ℕ := c + 2 ^ ((m + 1) * (3 * s + 3) ^ 2)

def PolynomialRingsNs2314 : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ n m N : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : PolynomialRingsNs82 s ρ w θ u v n),
  matrixLinearDef_294 s m (card γ * card α) ≤ N → (π.cone_2 m).AbelianHeightsNs38 N

def WittSubspaceNs1202 : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ b n m p₀ : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : PolynomialRingsNs82 s ρ w θ u v n),
  (∃ a, w (θ a) = 1) → 0 < m → π.WittSubspaceWeightsNs4 b p₀ →
    (π.cone_2 m).IsWeightedHomogPrimeTotDegExistsPred2 1 m (b * m + (π.F.natDegree - 1) * π.wt)
      fun _ => p₀ + b * m + π.F.natDegree * π.wt

def IsMvpolyPolyNeZeroPred38 : Prop := ∀ (G : ℕ → ℕ) (E : ArtinGaloisNs758) (s s' : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K)
  (T : E.τ → ι) (off : MvPolynomial ι ℤ) (F : Type) [Field F] (x : ι → F), CoreArithmeticNs3170 G → ArtinGaloisNs1256.ConvexMeasureNs2232 G →
  E.ConvexMeasureNs1988 s w → w ∘ T = E.y → Bounded2 s' off → aeval w off ≠ 0 → Specialises w x → aeval x off = 0 →
    Exceptional (G^[3] (s + s')) (x ∘ T)

def LogHeightSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι α β γ : Type) [Fintype α] [Fintype β]
  [Fintype γ] (r ρ s₀ m : ℕ) (x : ι → F) (θ : α → ι) (u : β → ι) (v : γ → ι) (t : Fin r → F)
  (ℓ : Fin r → β × α × α → ℤ) (D : F) (ε C : ℝ), D ≠ 0 → (∃ a, x (θ a) ≠ 0) → x ∘ u ≠ 0 → x ∘ v ≠ 0 → 0 < m →
  0 ≤ ε → ε * (ρ + 1) ≤ 1 → 0 ≤ C → (∀ j q, (ℓ j q).natAbs ≤ s₀) →
  (∀ j, t j = ∑ q, (ℓ j q : F) * (x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2))) →
  logHeight (fun f : γ × α => (D * x (v f.1) * (D * x (θ f.2))) ^ m) / finrank ℚ F ≤
      (m + ε) * logHeight t / finrank ℚ F + (Real.log |(discr F : ℝ)| / finrank ℚ F + C) →
    logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / m +
        finrank ℚ F * (C + 2 * Real.log (card (β × α × α)) + 2 * Real.log (s₀ + 1))

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
