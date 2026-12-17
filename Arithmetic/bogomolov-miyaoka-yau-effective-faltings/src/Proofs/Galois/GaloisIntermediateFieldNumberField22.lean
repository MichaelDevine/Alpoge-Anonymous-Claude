import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

namespace AuxNs3882

variable {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ}

theorem of_number_field_alg_hom_lem_9 [NumberField F] (a : aux_sym_7787) (h : ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, γ a = a) :
    AuxStruct101 F a := by
  have : IsScalarTower ℚ F aux_sym_7787 := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F aux_sym_7787 := ⟨inferInstance, inferInstance⟩
  have : IsGalois F aux_sym_7787 := IsAlgClosure.isGalois F aux_sym_7787
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed a).2 h)
  exact ⟨c, hc⟩

theorem sum_eq_lem_186 (C : AuxNs1909 F K n) (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → aux_sym_7787) (he : ∀ i, C.AuxNs243 F (e i)) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, C.aux_sym_1933, he i γ (fun c => γ.commutes c), ← Algebra.smul_def]

theorem coeff [NumberField F] (C : AuxNs1909 F K n) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → aux_sym_7787) (hl : LinearIndependent aux_sym_7787 e) (he : ∀ i, C.AuxNs243 F (e i))
    (hs : C.AuxNs243 F (∑ i, a i • e i)) (i : ι) : AuxStruct101 F (a i) := by
  apply of_number_field_alg_hom_lem_9
  intro γ
  have h1 := hs γ (fun c => γ.commutes c)
  rw [sum_eq_lem_186 C γ e a he] at h1
  have h2 : ∑ j, (γ (a j) - a j) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hl _ h2 i)

theorem aux_lem_150 [NumberField F] (C : AuxNs1909 F K n) {r : ℕ} (a : Fin r → aux_sym_7787) (ψ : Fin r → K)
    (ha : LinearIndependent F a) (hψ : ∀ i, C.AuxNs243 F (ψ i)) (hs : ∑ i, a i • ψ i = 0)
    (i : Fin r) : ψ i = 0 := by
  obtain ⟨κ, f, hf, h_step_26873, hli⟩ := exists_linearIndependent' aux_sym_7787 ψ
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have aux_sym_4200 : ∀ i, ∃ c : κ → aux_sym_7787, ∑ j, c j • (ψ ∘ f) j = ψ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1 (h_step_26873 ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using aux_sym_4200
  have aux_sym_7472 : ∀ i j, AuxStruct101 F (c i j) := fun i j =>
    coeff C (ψ ∘ f) (c i) hli (fun j => hψ _) (by rw [hc i]; exact hψ i) j
  choose d hd using aux_sym_7472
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

theorem aux_eq_lem_16078 [AuxNs699 aux_sym_7787 K] (hc : AuxNs2638) (C : AuxNs1909 F K n) (X : Frame aux_sym_7787 K)
    (hx : C.AuxNs243 F X.x) (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) (φ : K) :
    C.ρ γ (X.D φ) = X.D (C.ρ γ φ) := by
  set σ := C.ρ γ with hσ
  have aux_sym_9897 : ∀ c : aux_sym_7787, σ.symm (algebraMap aux_sym_7787 K (γ c)) = algebraMap aux_sym_7787 K c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσ, C.aux_sym_1933]
  let L : K →ₗ[aux_sym_7787] K :=
    { toFun := fun u => σ.symm (X.D (σ u))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun c u => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [map_mul, hσ, C.aux_sym_1933, ← hσ, Derivation.leibniz, X.D.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, map_mul, aux_sym_9897] }
  let D' : Derivation aux_sym_7787 K K := Derivation.mk' L fun u v => by
    show σ.symm (X.D (σ (u * v))) = u • σ.symm (X.D (σ v)) + v • σ.symm (X.D (σ u))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]
  have h_step_12819 : D' X.x = 1 := by
    show σ.symm (X.D (σ X.x)) = 1
    rw [hσ, hx γ (fun c => γ.commutes c), X.hD, map_one]
  have hD := hc.fld_949 aux_sym_7787 K X.D D' X.x X.hD
  rw [h_step_12819, one_smul] at hD
  have h1 : σ.symm (X.D (σ φ)) = X.D φ := by
    show D' φ = X.D φ
    rw [hD]
  rw [← h1, RingEquiv.apply_symm_apply]

end AuxNs3882

theorem AuxNs3882 : auxDef_13403 := by
  intro hc _ F K _ _ _ _ _ _ n C
  exact ⟨fun X hx γ φ => AuxNs3882.aux_eq_lem_16078 hc C X hx γ φ,
    fun r e a hl he hs i => AuxNs3882.coeff C e a hl he hs i,
    fun r a ψ ha hψ hs i => AuxNs3882.aux_lem_150 C a ψ ha hψ hs i⟩

end aux_sym_5167.AuxNs6225.AuxNs9
