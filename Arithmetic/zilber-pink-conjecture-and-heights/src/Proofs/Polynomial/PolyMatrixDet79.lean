import Proofs.Padic.PadicMatrixDetEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230
open Matrix aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902

theorem aux_lem_8621 (lv : F.aux_sym_3085) (fn : auxDef_5492) (aux_sym_3795 : auxDef_306) : auxDef_3764 := fun D D₁ C C₁ f ι Ω σ y u v b m m' N q => by
  refine ⟨?_, aux_sym_3795 _ _ _ _ _ _ m' Ω b.aux_sym_5619 N q⟩
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := fn _ _ C C₁ σ _ _ _ _ _ _ b.hom m m'
  obtain ⟨w, -, aux_sym_10939, c, -⟩ := C.wf _ _ _ _ m
  obtain ⟨w', -, v3, c', -⟩ := C₁.wf _ _ _ _ m'
  obtain ⟨u', i, j⟩ := C.inv _ _ _ _ m
  rw [aux_iff_lem_888 c c'] at aux_sym_6691
  obtain ⟨B, rfl⟩ := aux_eq_lem_8362 ((AuxNs6696.mul c' (.const ι)).mul (C.wf _ _ _ _ i).2.2.2.1) (β := β) (by
    rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, aux_sym_6691, Matrix.mul_assoc, ← aux_eq_lem_308, aux_sym_3133 fun N p => aux_lem_21845 (j N p), aux_lem_25729, Matrix.mul_one])
  rw [← aux_lem_10617, ← aux_lem_10617, ← aux_eq_lem_308, ← aux_eq_lem_308, ← aux_iff_lem_1224 (AuxNs6696.mul c' (.const ι)) ((AuxNs6696.const B).mul c)] at aux_sym_6691
  suffices B = ι from this ▸ aux_sym_6691 N q
  let Ψ := fun X : aux_sym_9930 D₁.n D.n ℤ => ∑ k : Fin f.natDegree, (Ω ^ (k : ℕ) * X).mulVecLin ∘ₗ
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin f.natDegree => aux_sym_3583 D.n ℤ) k
  have ψ : ∀ X a, Ψ X a = ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ X *ᵥ a k := fun X a => by simp [Ψ]
  let E := LinearEquiv.ofBijective (Ψ ι) ((funext (ψ ι) : ⇑(Ψ ι) = _) ▸ b.bas)
  obtain ⟨g, hg⟩ : ∃ g : aux_sym_5046 D₁.n ℤ, ∀ a, g *ᵥ Ψ ι a = Ψ B a :=
    ⟨LinearMap.toMatrix' (Ψ B ∘ₗ E.symm), fun a => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg (Ψ B) (E.symm_apply_apply a))⟩
  have g1 : ∀ (r : ℕ) a, g *ᵥ Ω ^ r *ᵥ ι *ᵥ a = Ω ^ r *ᵥ B *ᵥ a := fun r a => by
    have e := (Polynomial.aeval_modByMonic_eq_self_of_root (p := .X ^ r) b.rel.2).symm
    rw [← Polynomial.sum_modByMonic_coeff b.rel.1 Polynomial.degree_le_natDegree, map_pow, Polynomial.aeval_X, map_sum] at e
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def] at e
    simpa only [ψ, e, sum_mulVec, smul_mulVec, mulVec_smul] using hg fun k => (Polynomial.X ^ r %ₘ f).coeff k • a
  have o : ∀ (r : ℕ) x z, ad D₁.L ℤ x *ᵥ Ω ^ r *ᵥ z = Ω ^ r *ᵥ ad D₁.L ℤ x *ᵥ z := fun r x z => by
    rw [mulVec_mulVec, mulVec_mulVec, (Commute.pow_left (b.aux_sym_5619 x) r).eq]
  have h0 : ∀ {X : aux_sym_9930 D₁.n D.n ℤ}, D.Hom D₁ (aux_sym_3395 X) → ∀ (r t : ℕ) a c, ad D₁.L ℤ (Ω ^ r *ᵥ X *ᵥ a) *ᵥ Ω ^ t *ᵥ X *ᵥ c =
      Ω ^ (t + r) *ᵥ X *ᵥ ad D.L ℤ a *ᵥ c := fun {X} h r t a c => by
    have : X * ad D.L ℤ a = ad D₁.L ℤ (X *ᵥ a) * X := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
      simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_2050]; exact h.1 (Int.castRingHom ℚ ∘ a))
    rw [o, L.aux_eq_lem_10312, o, L.aux_eq_lem_10312 (X *ᵥ c), mulVec_neg, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec c,
      ← this, ← mulVec_mulVec, pow_add, ← mulVec_mulVec]
  have g2 : L.aux_sym_10576 D₁.L g := fun x => ext_iff_mulVec.2 fun z => by
    obtain ⟨a, rfl⟩ := b.bas.2 x
    obtain ⟨c, rfl⟩ := b.bas.2 z
    simp only [← mulVec_mulVec, L.aux_eq_lem_15803, map_sum, mulVec_sum, sum_mulVec, g1]
    simp only [← L.aux_eq_lem_15803, h0 b.hom, h0 aux_sym_8407, g1]
  have aux_sym_8244 : aux_sym_2711 3 g 1 := fun i j => by
    obtain ⟨a, e⟩ := b.bas.2 (Pi.single j 1)
    have t : aux_sym_2711 3 B ι := by
      have := aux_lem_30736 (aux_lem_4726 (aux_sym_6724 aux_sym_6933 aux_sym_10939)) (aux_lem_30736 (aux_lem_4726 (aux_sym_6691 3 three_pos)) (aux_sym_6724 v3 aux_sym_6933))
      rwa [Matrix.mul_one, Matrix.one_mul] at this
    rw [show (g - 1) i j = ((g - 1) *ᵥ Pi.single j 1) i by simp, ← e, mulVec_sum, Finset.sum_apply]
    refine Finset.dvd_sum fun k _ => ?_
    rw [sub_mulVec, one_mulVec, g1, mulVec_mulVec, mulVec_mulVec]
    exact aux_lem_32960 (aux_sym_6724 aux_sym_6933 t) _ i
  have aux_sym_10718 : g * ι = B := ext_iff_mulVec.2 fun a => by simpa using g1 0 a
  have aux_sym_1654 : aux_sym_4062 (aux_sym_3395 g) *ᵥ aux_sym_4062 (aux_sym_3395 ι) *ᵥ y = aux_sym_4062 (aux_sym_3395 ι) *ᵥ y := by
    rw [mulVec_mulVec, ← aux_eq_lem_15563, ← aux_eq_lem_7136, aux_sym_10718]
    exact aux_sym_5404.symm
  obtain ⟨γ, t, rfl⟩ := (aux_lem_16364 lv D₁).1 g ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    have := congrArg det (aux_lem_1067.1 aux_sym_8244)
    rw [← Int.cast_det, Int.cast_eq_zero] at z
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact absurd this (by decide)), aux_lem_29620 (Int.castRingHom ℚ) g2⟩ _ w' (aux_sym_1654.symm ▸ w')
  rw [← aux_sym_10718, (aux_lem_16364 lv D₁).2 γ (((lv D₁ 3).1 γ).2 ⟨aux_decl_416 lv t, aux_sym_8244⟩) _ w' (aux_sym_122.aux_eq_lem_9447 γ ▸ aux_sym_1654), Units.val_one, Matrix.one_mul]

end aux_sym_6671.aux_sym_4230
