module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField MvPolynomial

section aux_sym_8613

variable {σ R A : Type*} [CommRing R] [CommRing A]

private noncomputable def mvpolyCoeffSumDef_17 (p : MvPolynomial σ R) (i : σ) (n : ℕ) :
    MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial α (p.coeff α) * X i ^ (n - α.degree)

private theorem of_mvpoly_lem_209 (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) : (mvpolyCoeffSumDef_17 p i n).IsHomogeneous n := by
  classical
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have h := (isHomogeneous_monomial (d := α) (p.coeff α) rfl).mul
    (isHomogeneous_X_pow i (n - α.degree))
  rwa [Nat.add_sub_cancel' hα'] at h

private theorem prod_lem_83 (α : σ →₀ ℕ) (s : A) (z : σ → A) :
    (α.prod fun j e => (s * z j) ^ e) = s ^ α.degree * α.prod fun j e => z j ^ e := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem eval_eq_of_mvpoly_ring_hom_lem_10 (φ : R →+* A) (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) (s : A) (z : σ → A) (hz : z i = 1) :
    eval₂ φ (fun j => s * z j) (mvpolyCoeffSumDef_17 p i n) = s ^ n * eval₂ φ z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [mvpolyCoeffSumDef_17, ← coe_eval₂Hom, map_sum, map_mul, map_pow, eval₂Hom_X',
    eval₂Hom_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have hs : s ^ n = s ^ α.degree * s ^ (n - α.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' hα']
  rw [prod_lem_83, hz, mul_one, hs]
  ring

end aux_sym_8613

namespace AuxNs4306

variable {k : Type} [Field k] (V : AuxNs4306 k)

private theorem aeval_of_mvpoly_lem_82 (b : Fin (V.M + 1)) (p : MvPolynomial (Fin (V.M + 1)) k)
    {z : V.X} (hz : z ∈ (V.aux_sym_7565 b).1) :
    AuxNs1037 z (aeval (fun i => V.coord i / V.coord b) p) :=
  (V.aux_sym_7518 b _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩) z hz

end AuxNs4306

private theorem of_scheme_alg_hom_lem_3 {Y : Scheme} [IsIntegral Y] {x : Y}
    {c : Y.presheaf.stalk x} {y : Y.functionField} (hc : algebraMap _ _ c = y) (hy : y ≠ 0)
    (hinv : AuxNs1037 x y⁻¹) : IsUnit c := by
  obtain ⟨d, hd⟩ := hinv
  have h : c * d = 1 := IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField (by
    rw [map_mul, map_one, hc, hd, mul_inv_cancel₀ hy])
  exact isUnit_iff_exists_inv.2 ⟨d, h⟩

theorem aux_lem_660 : sheafNumberFieldMvpolyDef := by
  intro k _ _ V D x hx
  classical
  obtain ⟨b₀, hx₀⟩ := V.fld_1630 x
  have h_step_48475 : x ∉ V.X.zeroLocus (U := (V.aux_sym_7565 b₀).1) (D.ideal (V.aux_sym_7565 b₀)) := by
    rwa [← D.mem_support_iff_of_mem hx₀]
  obtain ⟨f, h_step_9062, hfx⟩ : ∃ f ∈ D.ideal (V.aux_sym_7565 b₀), x ∈ V.X.basicOpen f := by
    by_contra h
    push Not at h
    exact h_step_48475 ((Scheme.mem_zeroLocus_iff _ _ _).2 h)
  have : Nonempty (V.aux_sym_7565 b₀).1 := ⟨⟨x, hx₀⟩⟩
  set aux_sym_4889 : V.K := V.X.germToFunctionField (V.aux_sym_7565 b₀).1 f with hfK
  have h_step_41252 : ∀ z (hz : z ∈ (V.aux_sym_7565 b₀).1),
      algebraMap _ V.K (V.X.presheaf.germ (V.aux_sym_7565 b₀).1 z hz f) = aux_sym_4889 := fun z hz =>
    Scheme.algebraMap_germ_eq_germToFunctionField _ hz f
  have hmem : aux_sym_4889 ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b₀) :=
    (V.aux_sym_7518 b₀ aux_sym_4889).1 fun z hz => ⟨_, h_step_41252 z hz⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  replace hP : aeval (fun i => V.coord i / V.coord b₀) P = aux_sym_4889 := hP
  obtain ⟨⟨β, hβ⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) P.coeffs
  obtain ⟨Q, hQ⟩ :
      C (algebraMap (𝓞 k) k β) * P ∈
        Set.range (MvPolynomial.map (algebraMap (𝓞 k) k)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨α, hα, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    rw [coeff_C_mul]
    have aux_sym_8036 : P.coeff α ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, coeff_C_mul, h0, mul_zero] at hα
      exact hα rfl
    obtain ⟨r, hr⟩ := hint _ (MvPolynomial.coeff_mem_coeffs _ aux_sym_8036)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have h_step_45916 : algebraMap (𝓞 k) k β ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)]
    exact nonZeroDivisors.ne_zero hβ
  set h_step_17024 : V.K := algebraMap k V.K (algebraMap (𝓞 k) k β) with h_step_23312
  have h_step_39390 : h_step_17024 ≠ 0 := (map_ne_zero _).2 h_step_45916
  set n := Q.totalDegree
  have heval : ∀ m, n ≤ m → ∀ b : Fin (V.M + 1),
      aeval (fun i => V.coord i / V.coord b)
          ((mvpolyCoeffSumDef_17 Q b₀ m).map (algebraMap (𝓞 k) k)) =
        (V.coord b₀ / V.coord b) ^ m * (h_step_17024 * aux_sym_4889) := by
    intro m hm b
    have h_step_55675 : (fun i => V.coord i / V.coord b) =
        fun i => V.coord b₀ / V.coord b * (V.coord i / V.coord b₀) := by
      funext i
      field_simp [V.aux_sym_10820 b, V.aux_sym_10820 b₀]
    rw [aeval_def, eval₂_map, h_step_55675, eval_eq_of_mvpoly_ring_hom_lem_10 _ _ _ hm _ _
      (div_self (V.aux_sym_10820 b₀)), ← eval₂_map, ← aeval_def, hQ, map_mul, aeval_C, hP]
  have hG : (mvpolyCoeffSumDef_17 Q b₀ (n + 1)).IsHomogeneous (n + 1) :=
    of_mvpoly_lem_209 Q b₀ (Nat.le_succ n)
  have h_step_14591 : ∀ b z, z ∈ (V.aux_sym_7565 b).1 → AuxNs1037 z h_step_17024 := fun b z hz => by
    simpa [aeval_C, h_step_23312] using V.aeval_of_mvpoly_lem_82 b (C (algebraMap (𝓞 k) k β)) hz
  refine ⟨mvpolyCoeffSumDef_17 Q b₀ (n + 1), n + 1, hG, ⟨⟨n + 1, hG⟩, fun z hz b hzb => ?_⟩,
    fun b hxb => ?_⟩
  · obtain ⟨cs, hcs⟩ := (V.aux_sym_5640 b z).1 hzb b₀
    by_cases h_step_25586 : z ∈ (V.aux_sym_7565 b₀).1
    · have h_step_1294 := (D.mem_support_iff_of_mem h_step_25586).1 hz
      have hfz : V.X.presheaf.germ (V.aux_sym_7565 b₀).1 z h_step_25586 f ∈
          IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← Scheme.mem_basicOpen _ _ z h_step_25586]
        exact (Scheme.mem_zeroLocus_iff _ _ _).1 h_step_1294 f h_step_9062
      obtain ⟨cβ, h_step_38914⟩ := h_step_14591 b z hzb
      refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.aux_sym_7565 b₀).1 z h_step_25586 f,
        Ideal.mul_mem_left _ _ hfz, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_step_38914, h_step_41252, mul_assoc]
    · have h_step_40347 : cs ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        apply h_step_25586
        refine (V.aux_sym_5640 b₀ z).2 fun i => ?_
        obtain ⟨e, he⟩ := (V.aux_sym_5640 b z).1 hzb i
        refine ⟨e * d, ?_⟩
        have hd' : algebraMap _ V.K d = V.coord b / V.coord b₀ := by
          have h1 : algebraMap _ V.K cs * algebraMap _ V.K d = 1 := by
            rw [← map_mul, hd, map_one]
          rw [hcs] at h1
          rw [eq_div_iff (V.aux_sym_10820 b₀)]
          field_simp [V.aux_sym_10820 b, V.aux_sym_10820 b₀] at h1
          linear_combination h1
        rw [map_mul, he, hd']
        field_simp [V.aux_sym_10820 b, V.aux_sym_10820 b₀]
      obtain ⟨c₂, hc₂⟩ :=
        V.aeval_of_mvpoly_lem_82 b ((mvpolyCoeffSumDef_17 Q b₀ n).map (algebraMap (𝓞 k) k)) hzb
      refine ⟨cs * c₂, Ideal.mul_mem_right _ _ h_step_40347, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, hcs, hc₂, heval n le_rfl b, pow_succ]
      ring
  · obtain ⟨cs, hcs⟩ := (V.aux_sym_5640 b x).1 hxb b₀
    obtain ⟨cβ, h_step_38914⟩ := h_step_14591 b x hxb
    have hus : IsUnit cs := of_scheme_alg_hom_lem_3 hcs
      (div_ne_zero (V.aux_sym_10820 b₀) (V.aux_sym_10820 b)) (by
        rw [inv_div]; exact (V.aux_sym_5640 b₀ x).1 hx₀ b)
    have h_step_51711 : IsUnit cβ := of_scheme_alg_hom_lem_3 h_step_38914 h_step_39390 (by
      simpa [aeval_C, h_step_23312, map_inv₀] using
        V.aeval_of_mvpoly_lem_82 b (C (algebraMap (𝓞 k) k β)⁻¹) hxb)
    have huf : IsUnit (V.X.presheaf.germ (V.aux_sym_7565 b₀).1 x hx₀ f) :=
      (Scheme.mem_basicOpen _ _ x hx₀).1 hfx
    refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.aux_sym_7565 b₀).1 x hx₀ f,
      ((hus.pow _).mul h_step_51711).mul huf, ?_⟩
    rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_step_38914, h_step_41252, mul_assoc]

end aux_sym_5167.V.aux_sym_956
