import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs1468

open Module IntermediateField

theorem bound (hE : MatrixLinearNs122) {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (ψ : M.K) (Z : MatrixLinearDefsNs Γ ψ)
    (hψ : Transcendental M.F ψ) (m : ℕ) (f : Γ.V) (hf : f.1 ∈ IsSubmoduleCoeffWittLtPred M.F ψ m) :
    Γ.ρ f ∈ finrank_submodule_iff_of_ideal_lem M.PolynomialRingsStruct14 (fun Q => Γ.ρ (Z.t Q)) m := by
  refine Submodule.subset_span ?_
  intro Q hQ
  obtain ⟨hg, heq⟩ := Z.germ Q hQ
  have h1 := ((hE M Γ Q (Z.A Q) ψ hg hψ).2 _ heq).2.1 m f.1 f.2 hf
  have h2 : Γ.ρ (Z.t Q ^ m * f) ∈ (Q : Set Γ.L) := by
    rw [← hg.image]
    exact ⟨_, by simpa using h1, rfl⟩
  simpa [map_mul, map_pow] using h2

theorem le (hD : ConvexMeasureNs62) {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (ψ : M.K) (Z : MatrixLinearDefsNs Γ ψ)
    (hψ : Transcendental M.F ψ) :
    ∑ Q ∈ Z.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)) ≤ finrank M.F⟮ψ⟯ M.K := by
  have val_fld_1804 : ∀ Q ∈ Z.S, Over M.PolynomialRingsStruct14 Q := Z.divisor.1
  have h := hD M Z.S (fun _ => Γ) (fun Q => Q.1) (fun Q => Z.A Q.1) ψ
    (fun Q => (Z.germ Q.1 (val_fld_1804 Q.1 Q.2)).1) ?_ hψ (fun Q => Z.t Q.1)
    (fun Q => (Z.germ Q.1 (val_fld_1804 Q.1 Q.2)).2)
  · rwa [Finset.sum_coe_sort Z.S (fun Q => finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)))] at h
  · intro Q Q' h
    apply Subtype.ext
    have hQ := (Z.germ Q.1 (val_fld_1804 Q.1 Q.2)).1.image
    have hQ' := (Z.germ Q'.1 (val_fld_1804 Q'.1 Q'.2)).1.image
    have h' : Z.A Q.1 = Z.A Q'.1 := h
    rw [h'] at hQ
    exact SetLike.coe_injective (hQ.symm.trans hQ')

theorem suppSumProdDef (h_step_hyp_24628 : IsMvpolyPolyDegLtPred4) (h_step_hyp_9082 : SchemesCurvesNs322) (hG : CombinatoricsGraphNs20) (hP : IsFinrankLePred26)
    (h_step_hyp_20206 : ArtinGaloisNs1996) (hE : MatrixLinearNs122) (h_step_hyp_11368 : PolynomialRingsNs18) {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (ψ : M.K)
    (Z : MatrixLinearDefsNs Γ ψ) (hψ : Transcendental M.F ψ) :
    finrank M.F⟮ψ⟯ M.K ≤ ∑ Q ∈ Z.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)) := by
  have matrix_linear_le_lem_796 : IsArtinGaloisExistsPred16 M.F M.K := M.function.1
  have hfin : FiniteDimensional M.F⟮ψ⟯ M.K := (h_step_hyp_9082 M.F M.K matrix_linear_le_lem_796).1 ψ hψ
  obtain ⟨c, hc⟩ := h_step_hyp_24628.slope M.F M.K ψ hψ hfin
  obtain ⟨c', hc'⟩ := hG M.PolynomialRingsStruct14 Γ.L (h_step_hyp_20206 M Γ).2.1
  have key : ∀ m : ℕ, (m * finrank M.F⟮ψ⟯ M.K : ℤ) - c ≤
      c' + m * ∑ Q ∈ Z.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)) := by
    intro m
    have hfd : FiniteDimensional M.F (IsSubmoduleCoeffWittLtPred M.F ψ m) := (hP M.F M.K matrix_linear_le_lem_796 ψ m hψ).1
    obtain ⟨E', h_step_hyp_63210, h_step_hyp_930⟩ := h_step_hyp_11368 M Γ (IsSubmoduleCoeffWittLtPred M.F ψ m) hfd
    obtain ⟨h_step_hyp_17226, hsle⟩ := hc' (fun Q => Γ.ρ (Z.t Q)) Z.S m Z.divisor
    have hle : E' ≤ finrank_submodule_iff_of_ideal_lem M.PolynomialRingsStruct14 (fun Q => Γ.ρ (Z.t Q)) m := by
      intro y hy
      have hy' : y ∈ (E' : Set Γ.L) := hy
      rw [h_step_hyp_63210] at hy'
      obtain ⟨f, hf, rfl⟩ := hy'
      exact bound hE Γ ψ Z hψ m f hf
    have h1 := Submodule.finrank_mono hle
    have h3 : (finrank M.F (IsSubmoduleCoeffWittLtPred M.F ψ m) : ℤ) ≤
        c' + m * ∑ Q ∈ Z.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)) := by
      exact_mod_cast h_step_hyp_930 ▸ h1.trans hsle
    have h2 := (abs_le.mp (hc m)).1
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ∑ Q ∈ Z.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q))
  set n := finrank M.F⟮ψ⟯ M.K
  have hm := key (c.toNat + c' + 1)
  have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hmul : ((c.toNat + c' + 1 : ℕ) : ℤ) * (d + 1) ≤ (c.toNat + c' + 1 : ℕ) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at hm hmul
  nlinarith

end ArtinGaloisNs1468

theorem ArtinGaloisNs1468 : IsCoreArithmeticEqPred1528 := by
  intro h_step_hyp_24628 h_step_hyp_9082 hG hP h_step_hyp_20206 hE hD h_step_hyp_11368 M Γ ψ Z hψ
  exact ⟨le_antisymm (ArtinGaloisNs1468.le hD Γ ψ Z hψ)
      (ArtinGaloisNs1468.suppSumProdDef h_step_hyp_24628 h_step_hyp_9082 hG hP h_step_hyp_20206 hE h_step_hyp_11368 Γ ψ Z hψ),
    fun m f hf => ArtinGaloisNs1468.bound hE Γ ψ Z hψ m f hf⟩

end Arithmetic2.SmoothCurve
