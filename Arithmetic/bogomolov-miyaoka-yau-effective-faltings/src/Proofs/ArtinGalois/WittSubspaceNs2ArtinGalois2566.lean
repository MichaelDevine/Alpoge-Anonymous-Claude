import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace ArtinGaloisNs1750

variable {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ}

theorem artin_galois_prop_lem_2566 [NumberField F] (a : ArtinGaloisStruct462) (h : ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, γ a = a) :
    ArtinGaloisNs846 F a := by
  have : IsScalarTower ℚ F ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F ArtinGaloisStruct462 := ⟨inferInstance, inferInstance⟩
  have : IsGalois F ArtinGaloisStruct462 := IsAlgClosure.isGalois F ArtinGaloisStruct462
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed a).2 h)
  exact ⟨c, hc⟩

theorem sum_eq_lem_570 (C : Plane F K n) (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → ArtinGaloisStruct462) (he : ∀ i, C.WittSubspaceNs42 F (e i)) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, he i γ (fun c => γ.commutes c), ← Algebra.smul_def]

theorem coeff [NumberField F] (C : Plane F K n) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → ArtinGaloisStruct462) (hl : LinearIndependent ArtinGaloisStruct462 e) (he : ∀ i, C.WittSubspaceNs42 F (e i))
    (hs : C.WittSubspaceNs42 F (∑ i, a i • e i)) (i : ι) : ArtinGaloisNs846 F (a i) := by
  apply artin_galois_prop_lem_2566
  intro γ
  have h1 := hs γ (fun c => γ.commutes c)
  rw [sum_eq_lem_570 C γ e a he] at h1
  have h2 : ∑ j, (γ (a j) - a j) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hl _ h2 i)

theorem mvpoly_poly_val_le_lem [NumberField F] (C : Plane F K n) {r : ℕ} (a : Fin r → ArtinGaloisStruct462) (ψ : Fin r → K)
    (ha : LinearIndependent F a) (hψ : ∀ i, C.WittSubspaceNs42 F (ψ i)) (hs : ∑ i, a i • ψ i = 0)
    (i : Fin r) : ψ i = 0 := by
  obtain ⟨κ, f, hf, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' ArtinGaloisStruct462 ψ
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have matrix_linear_eq_lem_5150 : ∀ i, ∃ c : κ → ArtinGaloisStruct462, ∑ j, c j • (ψ ∘ f) j = ψ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (h_mem_hyp_2074 ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using matrix_linear_eq_lem_5150
  have core_arithmetic_prop_lem_2620 : ∀ i j, ArtinGaloisNs846 F (c i j) := fun i j =>
    coeff C (ψ ∘ f) (c i) hli (fun j => hψ _) (by rw [hc i]; exact hψ i) j
  choose d hd using core_arithmetic_prop_lem_2620
  have h3 : ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j = 0 := by
    calc ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j
          = ∑ i, a i • ∑ j, c i j • (ψ ∘ f) j := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ i, a i • ψ i := Finset.sum_congr rfl fun i _ => by rw [hc i]
      _ = 0 := hs
  have h4 : ∀ j, ∑ i, d i j • a i = 0 := fun j => by
    have := Fintype.linearIndependent_iff.1 hli _ h3 j
    simp only [Algebra.smul_def]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (· * a i) (hd i j)).trans (mul_comm _ _)
  have h5 : ∀ j, c i j = 0 := fun j => by
    rw [← hd i j, Fintype.linearIndependent_iff.1 ha _ (h4 j) i]
    simp
  rw [← hc i]
  simp [h5]

theorem artin_galois_eq_lem_10220 [MatrixLinearNs232 ArtinGaloisStruct462 K] (hc : LinearRecurrenceNs64) (C : Plane F K n) (X : Frame ArtinGaloisStruct462 K)
    (hx : C.WittSubspaceNs42 F X.x) (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) (φ : K) :
    C.ρ γ (X.D φ) = X.D (C.ρ γ φ) := by
  set σ := C.ρ γ with hσ
  have mvpoly_poly_supp_mem_lem_114 : ∀ c : ArtinGaloisStruct462, σ.symm (algebraMap ArtinGaloisStruct462 K (γ c)) = algebraMap ArtinGaloisStruct462 K c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσ, C.mvpoly_poly_eq_lem_416]
  let L : K →ₗ[ArtinGaloisStruct462] K :=
    { toFun := fun u => σ.symm (X.D (σ u))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun c u => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [map_mul, hσ, C.mvpoly_poly_eq_lem_416, ← hσ, Derivation.leibniz, X.D.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, map_mul, mvpoly_poly_supp_mem_lem_114] }
  let D' : Derivation ArtinGaloisStruct462 K K := Derivation.mk' L fun u v => by
    show σ.symm (X.D (σ (u * v))) = u • σ.symm (X.D (σ v)) + v • σ.symm (X.D (σ u))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]
  have h_le_hyp_3524 : D' X.x = 1 := by
    show σ.symm (X.D (σ X.x)) = 1
    rw [hσ, hx γ (fun c => γ.commutes c), X.hD, map_one]
  have hD := hc.val_fld_2134 ArtinGaloisStruct462 K X.D D' X.x X.hD
  rw [h_le_hyp_3524, one_smul] at hD
  have h1 : σ.symm (X.D (σ φ)) = X.D φ := by
    show D' φ = X.D φ
    rw [hD]
  rw [← h1, RingEquiv.apply_symm_apply]

end ArtinGaloisNs1750

theorem ArtinGaloisNs1750 : IsMatrixLinearEqPred1898 := by
  intro hc _ F K _ _ _ _ _ _ n C
  exact ⟨fun X hx γ φ => ArtinGaloisNs1750.artin_galois_eq_lem_10220 hc C X hx γ φ,
    fun r e a hl he hs i => ArtinGaloisNs1750.coeff C e a hl he hs i,
    fun r a ψ ha hψ hs i => ArtinGaloisNs1750.mvpoly_poly_val_le_lem C a ψ ha hψ hs i⟩

end Arithmetic2.Parshin.WittSubspaceNs2
