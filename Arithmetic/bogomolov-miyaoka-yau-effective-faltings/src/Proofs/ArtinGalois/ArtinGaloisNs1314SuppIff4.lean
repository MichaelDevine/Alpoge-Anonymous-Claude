import Proofs.ArtinGalois.ArtinGaloisNs1314CoreArithmeticNs14

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

section

variable {F F' W W' : Type} [Field F] [Field F'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F' W']
  {V : ValuationSubring F} {V' : ValuationSubring F'} {S S' : Set W} {a a' c : F} {s w : W}

theorem supp_iff_lem_4 (a : F) (h : s ∈ S) : a • s ∈ coreArithmeticDef_62 V a S := Submodule.subset_span ⟨s, h, rfl⟩

theorem artin_galois_mem_of_submodule_lem_14 {U : Submodule V W} (ha : a ≠ 0) (hc : c / a ∈ V) (h : a • s ∈ U) : c • s ∈ U := by
  have := matrix_linear_mem_lem_2108 hc h
  rwa [smul_smul, div_mul_cancel₀ _ ha] at this

theorem submodule_le_lem_218 (ha : a ≠ 0) (hc : c / a ∈ V) (h : s ∈ S) : c • s ∈ coreArithmeticDef_62 V a S := artin_galois_mem_of_submodule_lem_14 ha hc (supp_iff_lem_4 a h)

theorem matrix_linear_le_of_card_lem_2 {U : Submodule V W} (h : ∀ s ∈ S, a • s ∈ U) : coreArithmeticDef_62 V a S ≤ U :=
  Submodule.span_le.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem abelian_heights_le_lem_1046 (h : S ⊆ S') : coreArithmeticDef_62 V a S ≤ coreArithmeticDef_62 V a S' := matrix_linear_le_of_card_lem_2 fun _ hs => supp_iff_lem_4 a (h hs)

theorem artin_galois_le_lem_1532 (ha : a' ≠ 0) (hc : a / a' ∈ V) : coreArithmeticDef_62 V a S ≤ coreArithmeticDef_62 V a' S := matrix_linear_le_of_card_lem_2 fun _ hs => submodule_le_lem_218 ha hc hs

theorem abelian_heights_ne_zero_lem_190 : coreArithmeticDef_62 V 1 S = .span V S := by simp [coreArithmeticDef_62]

theorem submodule_mem_lem_390 : coreArithmeticDef_62 V a (insert s S) = coreArithmeticDef_62 V a {s} ⊔ coreArithmeticDef_62 V a S := by
  rw [coreArithmeticDef_62, coreArithmeticDef_62, coreArithmeticDef_62, ← Submodule.span_union, ← Set.image_union, Set.singleton_union]

theorem matrix_linear_mem_of_mvpoly_poly_lem (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    {U : Submodule V' W'} (h : ∀ s ∈ S, T s ∈ U) (hw : w ∈ Submodule.span V S) : T w ∈ U := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul e x _ hx => exact (hT e x).symm ▸ matrix_linear_mem_lem_2108 (hV e e.2) hx

theorem convex_measure_mem_lem_322 [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, T s ∈ U)
    (hw : w ∈ Submodule.span V S) : T w ∈ U :=
  matrix_linear_mem_of_mvpoly_poly_lem (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul h hw

theorem artin_galois_mem_of_submodule_lem_20 [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, a • T s ∈ U)
    (hw : w ∈ coreArithmeticDef_62 V a S) : T w ∈ U :=
  convex_measure_mem_lem_322 T (by rintro _ ⟨s, hs, rfl⟩; exact (T.map_smul a s).symm ▸ h s hs) hw

theorem submodule_mem_lem_40 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, c • s ∈ U) (hw : w ∈ Submodule.span V S) : c • w ∈ U :=
  convex_measure_mem_lem_322 (c • (LinearMap.id : W →ₗ[F] W)) h hw

theorem artin_galois_mem_of_submodule_lem_4 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, (c * a) • s ∈ U) (hw : w ∈ coreArithmeticDef_62 V a S) : c • w ∈ U :=
  submodule_mem_lem_40 c (by rintro _ ⟨s, hs, rfl⟩; exact (smul_smul c a s).symm ▸ h s hs) hw

theorem artin_galois_mem_lem_1242 (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    (c : F') {S' : Set W'} (h : ∀ s ∈ S, T s ∈ S') (hw : w ∈ coreArithmeticDef_62 V a S) : c • T w ∈ coreArithmeticDef_62 V' (c * σ a) S' :=
  artin_galois_mem_of_submodule_lem_4 c (a := σ a) (fun _ hs => supp_iff_lem_4 _ hs) <| matrix_linear_mem_of_mvpoly_poly_lem σ hV T hT
    (by rintro _ ⟨s, hs, rfl⟩; exact (hT a s).symm ▸ supp_iff_lem_4 _ (h s hs)) hw

end

theorem Loc.map {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {ρ ρ' N : ℕ}
    {V : ValuationSubring F} {V' : ValuationSubring F'} {κ : Fin ρ → Ω} {κ' : Fin ρ' → Ω} {E G G' : Set (IsMultiplicativeSpectrumPoint F ρ)}
    {E₁ H H' : Set (IsMultiplicativeSpectrumPoint F' ρ')} {Λ : Set (F × F)} {Λ' : Set (F' × F')} {p l : IsMultiplicativeSpectrumPoint F ρ} {u ξ z m : F}
    (h : Loc V N κ E G G' Λ p l u ξ z m) (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : IsMultiplicativeSpectrumPoint F ρ →+ IsMultiplicativeSpectrumPoint F' ρ')
    (hT : ∀ (a : F) w, T (a • w) = σ a • T w) (h2 : ∀ g, (T g).2 = σ g.2)
    (hκ : ∀ g, rho κ' (T g) = Prod.map σ σ (rho κ g)) (c : F') (hE : ∀ e ∈ E, T e ∈ E₁)
    (hΛ : ∀ ω ∈ Λ, Prod.map σ σ ω ∈ Λ') (hG : ∀ g ∈ H, g ∈ coreArithmeticDef_62 V' c (T '' G))
    (hG' : Submodule.span V' H' = coreArithmeticDef_62 V' c (T '' G')) :
    Loc V' N κ' E₁ H H' Λ' (T p) (T l) (c * σ u) (σ ξ) (σ z) (σ m) := by
  have pr : ∀ (c : F') (a : F) ω, ω ∈ coreArithmeticDef_62 V a Λ → c • Prod.map σ σ ω ∈ coreArithmeticDef_62 V' (c * σ a) Λ' := fun c a ω hω =>
    artin_galois_mem_lem_1242 σ hV (σ.toAddMonoidHom.prodMap σ.toAddMonoidHom) (fun a w => by ext <;> simp) c hΛ hω
  have e : c * σ u * σ ξ = c * σ (u * ξ) := by rw [map_mul, mul_assoc]
  refine ⟨hV _ h.IsMvpolyPolyMvpolyLePred2, by simpa using hV _ h.submoduleDef_176, by simpa using hV _ h.mm, by rw [h2, h.one, map_one],
    fun g hg => ?_, fun g hg => ?_, by simpa [hκ] using pr 1 _ _ h.log_fld_4, fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · refine artin_galois_mem_of_submodule_lem_20 (LinearMap.id - (LinearMap.snd F' _ _).smulRight (T l)) ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    have := artin_galois_mem_lem_1242 σ hV T hT c (S' := insert (σ z • T p) E₁) ?_ (h.sec g hg)
    · simpa [e, hT, h2] using this
    · rintro _ (rfl | hs)
      · exact Or.inl (hT _ _)
      · exact Or.inr (hE _ hs)
  · refine artin_galois_mem_of_submodule_lem_20 (artinGaloisDef_1212 κ') ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    rw [artin_galois_eq_lem_6238, hκ, e]
    exact pr _ _ _ (h.log g hg)
  · refine matrix_linear_le_of_card_lem_2 ?_ (hG' ▸ Submodule.subset_span core_arithmetic_eq_lem_15176)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub g hg)
    rw [map_add, smul_add, e]
    exact Submodule.add_mem_sup (artin_galois_mem_lem_1242 σ hV T hT c (by simp) hy) (artin_galois_mem_lem_1242 σ hV T hT c hE hy')
  · obtain ⟨y, hy, y', hy', hp⟩ := Submodule.mem_sup.1 h.gen
    rw [mul_smul, ← hT, ← hp, map_add, smul_add, e, hG']
    refine Submodule.add_mem_sup ?_ (artin_galois_mem_lem_1242 σ hV T hT c hE hy')
    simpa using artin_galois_mem_lem_1242 σ hV T hT c (a := 1) (fun s hs => Set.mem_image_of_mem T hs) (abelian_heights_ne_zero_lem_190.ge hy)

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
