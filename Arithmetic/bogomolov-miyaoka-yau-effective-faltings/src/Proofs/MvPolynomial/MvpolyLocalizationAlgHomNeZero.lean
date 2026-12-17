module
public import Proofs.MvPolynomial.MvpolyLocalizationAlgHom

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs5765
variable (S : AuxNs1802)

theorem alg_hom_aeval_ne_zero_of_finset_lem {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.AuxStruct13 K₀} (aux_sym_5944 : S.aux_sym_2671 Z = Set.univ) {ζ : Fin (S.r + 1) → K₀} (hζ : Z.AuxNs346 ζ)
    {T₀ : Finset (Fin (S.r + 1))} (hT : AlgebraicIndependent S.E fun t : T₀ => ζ t) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra S.k K₂) (_ : Algebra S.E K₂) (_ : IsScalarTower S.k S.E K₂)
      (i i' : K₀ →ₐ[S.E] K₂) (s s' : K₂),
      AlgebraicIndependent S.E (Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ : Unit => s)
        (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ : Unit => s')) ∧
      ∀ b b' : Fin (S.r + 1), ζ b ≠ 0 → ζ b' ≠ 0 →
        (∀ j, aeval (fun l => s * (i (ζ l) / i (ζ b))) (S.ρ j) = 0) ∧
        (∀ j, aeval (fun l => s' * (i' (ζ l) / i' (ζ b'))) (S.ρ j) = 0) ∧
        ∀ (p q : S.G.AuxStruct13 S.E) (x y : Fin (S.r + 1) → S.E), p.AuxNs346 x → q.AuxNs346 y → x b ≠ 0 → y b' ≠ 0 →
          AuxNs2546 S.E (Sum.elim (fun l => s * (i (ζ l) / i (ζ b))) fun l => s' * (i' (ζ l) / i' (ζ b')))
            (Sum.elim x y) := by
  classical
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let aux_sym_991 := FractionRing (MvPolynomial Unit S.E)
  let aux_sym_7779 : aux_sym_991 := algebraMap (MvPolynomial Unit S.E) aux_sym_991 (X ())
  obtain ⟨L₁, _, _, _, _, i₀, j₀, h₀⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E K₀ aux_sym_991
  obtain ⟨K₂, _, _, _, _, i₁, i₁', h₁⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E L₁ L₁
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i₁.comp i₀, i₁'.comp i₀, i₁ (j₀ aux_sym_7779),
    i₁' (j₀ aux_sym_7779), ?_, fun b b' hb hb' => ?_⟩
  · have hs : AlgebraicIndependent S.E fun _ : Unit => aux_sym_7779 :=
      (MvPolynomial.algebraicIndependent_X Unit S.E).map'
        (f := IsScalarTower.toAlgHom S.E (MvPolynomial Unit S.E) aux_sym_991) (IsFractionRing.injective _ _)
    have h1 := AuxNs4208.aux_lem_1474 i₀ j₀ h₀ hT hs
    have h2 := AuxNs4208.aux_lem_1474 i₁ i₁' h₁ h1 h1
    convert h2 using 1
    funext v
    rcases v with (t | u) | (t | u) <;> rfl
  have h_step_18188 : aux_sym_7779 ≠ 0 := fun h => X_ne_zero (R := S.E) () (IsFractionRing.injective _ aux_sym_991 (h.trans (map_zero _).symm))
  have aux_sym_7047 : ∀ (f : K₀ →ₐ[S.E] K₂) (c : K₂), c ≠ 0 → ∀ (o : Fin (S.r + 1)), ζ o ≠ 0 →
      ∀ j, aeval (fun l => c * (f (ζ l) / f (ζ o))) (S.ρ j) = 0 := by
    intro f c hc o ho j
    have hm := S.G.aux_lem_17408 S.homogeneous (f.restrictScalars S.k) hζ
    have hfo : f (ζ o) ≠ 0 := (map_ne_zero f).2 ho
    have h := hm.smul (div_ne_zero hc hfo)
    have e : (fun l => c * (f (ζ l) / f (ζ o))) = (c / f (ζ o)) • fun l => (f.restrictScalars S.k) (ζ l) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.coe_restrictScalars']
      ring
    rw [e]
    exact AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 S.homogeneous h j
  refine ⟨aux_sym_7047 _ _ ((map_ne_zero i₁).2 ((map_ne_zero j₀).2 h_step_18188)) b hb,
    aux_sym_7047 _ _ ((map_ne_zero i₁').2 ((map_ne_zero j₀).2 h_step_18188)) b' hb', fun p q x y hp hq hx hy => ?_⟩
  have aux_sym_3753 : ∀ (p : S.G.AuxStruct13 S.E) (x : Fin (S.r + 1) → S.E) (o : Fin (S.r + 1)), p.AuxNs346 x → x o ≠ 0 → ζ o ≠ 0 →
      AuxNs6525 S.E (fun l => i₀ ((ζ o)⁻¹ * ζ l) * j₀ aux_sym_7779) fun l => (x o)⁻¹ * x l * x o := by
    intro p x o hp hx ho
    have h_step_14199 : Z.AuxNs3351 S.E p := AuxNs4688.aux_lem_4060 S aux_sym_5944 S.E p
    have hξ := hζ.smul (inv_ne_zero ho)
    have hx' := hp.smul (inv_ne_zero hx)
    have hs1 := (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 (b := o) hξ hx' (by simp [ho]) (by simp [hx])).1 h_step_14199
    have J := (aux_lem_33019 hs1).aux_sym_352 i₀ j₀ h₀ (mvpoly_localization_lem_12 (x o))
    have J' := J.aeval (fun l : Fin (S.r + 1) => X (Sum.inl l) * X (Sum.inr ()))
    simpa using J'
  have J := (aux_sym_3753 p x b hp hx hb).aux_sym_352 i₁ i₁' h₁ (aux_sym_3753 q y b' hq hy hb')
  have e1 : (Sum.elim (fun l => i₁ (j₀ aux_sym_7779) * ((i₁.comp i₀) (ζ l) / (i₁.comp i₀) (ζ b)))
      fun l => i₁' (j₀ aux_sym_7779) * ((i₁'.comp i₀) (ζ l) / (i₁'.comp i₀) (ζ b'))) =
      Sum.elim (fun l => i₁ (i₀ ((ζ b)⁻¹ * ζ l) * j₀ aux_sym_7779)) fun l => i₁' (i₀ ((ζ b')⁻¹ * ζ l) * j₀ aux_sym_7779) := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply, map_mul, map_inv₀] <;> ring
  have e2 : Sum.elim x y = Sum.elim (fun l => (x b)⁻¹ * x l * x b) fun l => (y b')⁻¹ * y l * y b' := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp
  rw [e1, e2]
  exact J.aux_lem_12718

end AuxNs5765
end AuxNs3019.AuxNs3294
