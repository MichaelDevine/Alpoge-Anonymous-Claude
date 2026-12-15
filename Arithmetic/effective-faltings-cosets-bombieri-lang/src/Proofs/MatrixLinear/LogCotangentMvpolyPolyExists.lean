module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyIdeal

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs1918
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)

theorem mvpoly_poly_exists_lem_52 (b b' : Fin (r + 1)) :
    ∃ H : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k,
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.ArtinGaloisNs1088 L) x y, T.ConvexMeasureNs74 P x → T.ConvexMeasureNs74 Q y →
        (T.IsChart b → T.IsChart b' → x b ≠ 0 → y b' ≠ 0 → ∃ j l, aeval (Sum.elim x y) (H j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (H j l) ≠ 0 → T.ConvexMeasureNs74 (P - Q) fun l => aeval (Sum.elim x y) (H j l) := by
  by_cases hc : T.IsChart b ∧ T.IsChart b'
  swap
  · refine ⟨0, fun L _ _ P Q x y _ _ => ⟨fun h h' => absurd ⟨h, h'⟩ hc, fun j l h => ?_⟩⟩
    simp at h
  obtain ⟨hb, hb'⟩ := hc
  let A := MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ mvpolyPolyIdealDef_46 ρ b b'
  obtain ⟨P₀, hP₀⟩ := mvpoly_poly_ideal_eq_lem_8 T (b' := b') hb
  obtain ⟨Q₀, h_step_hyp_43780⟩ := mvpoly_poly_ideal_eq_lem_110 T (b := b) hb'
  choose J matrix_eq_zero_lem_168 using T.isOpen (P₀ - Q₀)
  have htop : (⨆ j ∈ (Finset.univ : Finset (Fin (r + 1))), J j) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    obtain ⟨j, z, hz⟩ := T.cover (T.map (Ideal.Quotient.mkₐ k m) (P₀ - Q₀))
    have h1 := (matrix_eq_zero_lem_168 j (A ⧸ m) (Ideal.Quotient.mkₐ k m)).mp ⟨z, hz⟩
    have h_step_hyp_51740 : J j ≤ m := le_trans (le_iSup₂_of_le j (Finset.mem_univ j) le_rfl) hle
    have h2 : (J j).map (Ideal.Quotient.mkₐ k m) = ⊥ := by
      refine le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr fun t ht => ?_)
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h_step_hyp_51740 ht)]
    rw [h2] at h1
    exact bot_ne_top h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum J (1 : A)).mp (htop ▸ Submodule.mem_top)
  let g : Fin (r + 1) → A := fun j => (μ j : A)
  have hsum : ∑ j, g j = 1 := hμ
  have hloc : ∀ j, ∃ (N : ℕ) (z : Fin (r + 1) → A), ∀ {L : Type} [Field L] [Algebra k L] (f : A →ₐ[k] L),
      f (g j) ≠ 0 → T.ArtinGaloisNs1958 (T.map f (P₀ - Q₀)) j fun l => f (z l) / f (g j) ^ N := by
    intro j
    let S := Localization.Away (g j)
    obtain ⟨w, hw⟩ := (matrix_eq_zero_lem_168 j S (IsScalarTower.toAlgHom k A S)).mpr
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (μ j).2)
        (by rw [IsScalarTower.coe_toAlgHom']; exact IsLocalization.Away.algebraMap_isUnit (S := S) (g j)))
    obtain ⟨⟨c, hc⟩, h_step_hyp_22396⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (g j)) w
    obtain ⟨N, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
    choose z hz using fun l => RingHom.mem_rangeS.mp (h_step_hyp_22396 l)
    refine ⟨N, z, fun {L} _ _ f hf => ?_⟩
    let φ : S →ₐ[k] L := IsLocalization.Away.liftAlgHom (S := S) (g j) (f := f) (isUnit_iff_ne_zero.mpr hf)
    have hφ : ∀ t, φ (algebraMap A S t) = f t := fun t => by simp [φ]
    have h := T.abelian_heights_iff_lem_144 φ hw
    rw [T.map_map, show φ.comp (IsScalarTower.toAlgHom k A S) = f from AlgHom.ext fun t => by simp [hφ]] at h
    convert h using 2 with l
    have e := congrArg φ (hz l)
    rw [hφ, Algebra.smul_def, map_mul, hφ, map_pow] at e
    rw [e]
    field_simp
  choose N z hz using hloc
  choose g' hg' using fun j => Ideal.Quotient.mk_surjective (g j)
  choose z' hz' using fun j l => Ideal.Quotient.mk_surjective (z j l)
  choose D₀ hH using fun t : Fin (r + 1) × Fin (r + 1) => mvpoly_poly_ne_zero_lem_78 b b' (g' t.1 * z' t.1 t.2)
  let D := Finset.univ.sup D₀
  choose H h_step_hyp_12052 using fun t => hH t D (Finset.le_sup (Finset.mem_univ t))
  refine ⟨fun j l => X (Sum.inl b) * X (Sum.inr b') * H (j, l), fun L _ _ P Q x y hP hQ => ?_⟩
  have key : x b ≠ 0 → y b' ≠ 0 → ∃ f : A →ₐ[k] L, T.map f (P₀ - Q₀) = P - Q ∧ ∀ j l,
      aeval (Sum.elim x y) (X (Sum.inl b) * X (Sum.inr b') * H (j, l)) =
        (x b * y b' * (x b * y b') ^ D) * (f (g j) * f (z j l)) := by
    intro hx hy
    have hPb := polynomial_rings_prop_lem_590 T hP hb hx
    have hQb := polynomial_rings_prop_lem_590 T hQ hb' hy
    let f := mvpolyPolyMvpolyDef_266 (ρ := ρ) b b' ((x b)⁻¹ • x) ((y b')⁻¹ • y) (T.matrix_linear_iff_lem_538 hPb).1 (T.matrix_linear_iff_lem_538 hQb).1
      (T.matrix_linear_iff_lem_538 hPb).2 (T.matrix_linear_iff_lem_538 hQb).2
    have hf : ∀ q, f (Ideal.Quotient.mk _ q) = aeval (Sum.elim ((x b)⁻¹ • x) ((y b')⁻¹ • y)) q := fun q => rfl
    refine ⟨f, ?_, fun j l => ?_⟩
    · have h1 := T.abelian_heights_iff_lem_144 f hP₀
      have h2 := T.abelian_heights_iff_lem_144 f h_step_hyp_43780
      simp only [hf, aeval_X, Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [map_sub, T.ext h1 hPb, T.ext h2 hQb]
    · rw [map_mul, map_mul, aeval_X, aeval_X, h_step_hyp_12052 (j, l) L x y hx hy, ← hg' j, ← hz' j l, hf, hf, ← map_mul]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
  refine ⟨fun _ _ hx hy => ?_, fun j l coeff_ne_zero_of_val_lem => ?_⟩
  · obtain ⟨f, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := key hx hy
    have hs : ∑ j, f (g j) ≠ 0 := by rw [← map_sum, hsum, map_one]; exact one_ne_zero
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨j, j, ?_⟩
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_12]
    have h1 := (T.matrix_linear_iff_lem_538 (hz j f hj)).1
    have h_step_hyp_364 : f (z j j) ≠ 0 := fun h0 => by rw [h0, zero_div] at h1; exact zero_ne_one h1
    have hc : x b * y b' * (x b * y b') ^ D ≠ 0 := by positivity
    exact mul_ne_zero hc (mul_ne_zero hj h_step_hyp_364)
  · have hx : x b ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by simp [h0])
    have hy : y b' ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by simp [h0])
    obtain ⟨f, h_step_hyp_17178, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := key hx hy
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_12] at coeff_ne_zero_of_val_lem ⊢
    have h_ne_zero_hyp_298 : f (g j) ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by simp [h0])
    have h_step_hyp_364 := hz j f h_ne_zero_hyp_298
    rw [h_step_hyp_17178] at h_step_hyp_364
    have hc : x b * y b' * (x b * y b') ^ D ≠ 0 := by positivity
    convert polynomial_rings_prop_lem_562 T h_step_hyp_364 (u := x b * y b' * (x b * y b') ^ D * f (g j) * f (g j) ^ N j)
      (by positivity) using 1
    ext l
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

end PolynomialRingsNs1918

theorem matrix_linear_eq_lem_11612 : PolynomialRingsNs1918 := by
  intro k _ r ι ρ T
  choose H hH using fun t : Fin (r + 1) × Fin (r + 1) => PolynomialRingsNs1918.mvpoly_poly_exists_lem_52 T t.1 t.2
  let e := Fintype.equivFin (Fin (r + 1) × Fin (r + 1) × Fin (r + 1))
  refine ⟨Fintype.card (Fin (r + 1) × Fin (r + 1) × Fin (r + 1)),
    fun i => H ((e.symm i).1, (e.symm i).2.1) (e.symm i).2.2,
    fun L _ _ P Q x y hP hQ => ⟨?_, fun i l h => (hH _ L P Q x y hP hQ).2 _ l h⟩⟩
  obtain ⟨b, hxb, hPb⟩ := hP
  obtain ⟨b', hyb, hQb⟩ := hQ
  obtain ⟨j, l, h⟩ := (hH (b, b') L P Q x y ⟨b, hxb, hPb⟩ ⟨b', hyb, hQb⟩).1 (T.schemes_curves_mem_lem_198 hPb) (T.schemes_curves_mem_lem_198 hQb)
    hxb hyb
  exact ⟨e (b, b', j), l, by simpa using h⟩

end Corollaries.LogCotangent
