import Proofs.NumberField.NumberFieldMvpolyAlgHomNeZero
import Proofs.Scheme.SchemeMvpolyIdeal8

namespace AuxNs4536.AuxNs1624.AuxNs5195

open CategoryTheory AlgebraicGeometry MonObj AuxNs3019.AuxNs3294 AuxNs6036 AuxNs6481

theorem aux_surjective_lem_78 {K : aux_decl_563} (G : AuxNs1624 K) :
    Function.Surjective (auxDef_12716 G aux_sym_335) := by
  intro P
  obtain ⟨s, hs, h⟩ := aux_lem_477 P
  obtain ⟨f, aux_sym_6822, hf⟩ : ∃ f ∈ s, f ≠ 0 := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    rw [Ideal.span_eq_bot.2 aux_sym_8036] at hs
    exact bot_ne_top hs
  obtain ⟨Q, hQ⟩ := h f aux_sym_6822
  have hle : Submonoid.powers f ≤ IsUnit.submonoid aux_sym_335 :=
    (Submonoid.powers_le (P := IsUnit.submonoid aux_sym_335)).2 (IsUnit.mk0 f hf)
  let e : aux_sym_335 ≃ₐ[aux_sym_335] Localization.Away f := IsLocalization.atUnits _ _ hle
  let g : Localization.Away f →ₐ[K] aux_sym_335 := (e.symm : Localization.Away f →ₐ[aux_sym_335] aux_sym_335).restrictScalars K
  have hg : g.comp (IsScalarTower.toAlgHom K aux_sym_335 (Localization.Away f)) = AlgHom.id K aux_sym_335 := by
    ext x
    change e.symm (algebraMap aux_sym_335 (Localization.Away f) x) = x
    exact e.symm.commutes x
  refine ⟨schemeDef_53 g ≫ Q, ?_⟩
  change (schemeDef_53 g ≫ Q) ≫ G.proj.hom.hom = P
  have aux_sym_8526 := eq_of_alg_hom_lem_131 (IsScalarTower.toAlgHom K aux_sym_335 (Localization.Away f)) g
  rw [hg, alg_hom_eq_lem_154] at aux_sym_8526
  rw [Category.assoc, hQ, ← Category.assoc]
  exact (congrArg (· ≫ P) aux_sym_8526).symm.trans (Category.id_comp P)

theorem aux_eq_lem_13553 {t m : ℕ} (hm : m ≠ 0) (u : Fin t → aux_sym_335ˣ) : ∃ v, v ^ m = u := by
  have key (a : aux_sym_335ˣ) : ∃ b : aux_sym_335ˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : aux_sym_335) (Nat.pos_of_ne_zero hm)
    have h_step_18726 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z h_step_18726, Units.ext (by simpa using hz)⟩
  choose b hb using key
  exact ⟨fun j => b (u j), funext fun j => by simpa using hb (u j)⟩

theorem aux_sym_1817 (aux_sym_3943 : numberFieldDef_70) (aux_sym_3527 : AuxNs2792) (presentation : AuxNs426)
    (aux_sym_7210 : AuxNs4989) (aux_sym_1024 : AuxNs2887) (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K)
    (m : ℕ) (hm : m ≠ 0) (P : G.AuxStruct13) : ∃ Q, Q ^ m = P := by
  obtain ⟨x, hx⟩ := eq_of_number_field_alg_hom_lem_2 aux_sym_3943 aux_sym_3527 presentation aux_sym_7210 aux_sym_1024 K G.base m hm
    (auxDef_12716 G aux_sym_335 P)
  obtain ⟨P₀, rfl⟩ := aux_surjective_lem_78 G x
  obtain ⟨u, hu⟩ := (G.exact (algebraMap K aux_sym_335) (P * (P₀ ^ m)⁻¹)).1 (by
    change auxDef_12716 G aux_sym_335 (P * (P₀ ^ m)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
  obtain ⟨v, rfl⟩ := aux_eq_lem_13553 hm u
  refine ⟨P₀ * G.aux_sym_2624 _ v, ?_⟩
  rw [mul_pow, ← map_pow, hu, mul_comm, inv_mul_cancel_right]

end AuxNs4536.AuxNs1624.AuxNs5195
