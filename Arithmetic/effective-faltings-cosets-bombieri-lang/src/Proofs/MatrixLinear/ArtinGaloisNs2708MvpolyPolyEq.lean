module
public import Proofs.ArtinGalois.ArtinGaloisNs2708SumEq372
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart4
public import Proofs.ArtinGalois.ArtinGaloisNs2708WittSubspaceEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2708
open MvPolynomial Module

variable (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (k' : IntermediateField ℚ Ω) (ξ : Fin (S.r + 1) → Ω)

def IsMvpolyPolyEqPred68 : Fin (S.r + 1) → IntermediateField.adjoin k' (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin k' _ ⟨l, rfl⟩⟩

theorem matrix_linear_eq_of_mvpoly_poly_lem_578 (f : S.k →+* k') (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (IsMvpolyPolyEqPred68 S k' ξ) (map f p) : IntermediateField.adjoin k' (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem matrix_linear_mem_lem_296 (D : Derivation S.E Ω Ω) (hk : ∀ x ∈ k', D x = 0)
    (hξ : ∀ l, D (ξ l) ∈ IntermediateField.adjoin k' (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k' (Set.range ξ)) : D x ∈ IntermediateField.adjoin k' (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hξ l
  | algebraMap c =>
    rw [show D (algebraMap k' Ω c) = 0 from hk _ c.2]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

set_option maxHeartbeats 800000 in
theorem matrix_linear_prop_lem_94 (h_step_hyp_12104 : MvpolyPolyStruct92) (hΛ : ∀ b, S.ω.Λ b = ∅) (K : Type) [Field K]
    [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IsMvpolyPolyEqZeroPred o₁ ζ)
    {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} (core_arithmetic_prop_lem_2620 : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (hP : P.ConvexMeasureNs74 ξ) (f : S.k →+* k')
    (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g) (hδ : ∀ i j, e i (σ j) = if i = j then 1 else 0)
    (he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k')
    (h_step_hyp_54974 : ∀ i, S.artinGaloisDef_1510 (D i) P = fun a => algebraMap S.E Ω (e i a)) (h_eq_hyp_7178 : ∀ i, ∀ x ∈ k', D i x = 0)
    (h_mem_hyp_2074 : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.artinGaloisDef_1510 D' P (σ s) • D s) :
    ∃ (Φ : (S.ω.injDef f).SchemesCurvesNs168 o (IsMvpolyPolyEqPred68 S k' ξ)) (a : Fin Φ.n → Fin S.ω.g),
      (∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
        ∀ i l, ∃ j, (Φ.D i (IsMvpolyPolyEqPred68 S k' ξ l) : Ω) = D j (ξ l) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let val_fld_48 := IsMvpolyPolyEqPred68 S k' ξ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := matrix_linear_eq_of_mvpoly_poly_lem_578 S k' ξ f hf
  have h_le_hyp_178 : (S.ω.injDef f).IsAbelianHeightsEqZeroPred8 o val_fld_48 :=
    ⟨core_arithmetic_prop_lem_2620.1, Subtype.ext core_arithmetic_prop_lem_2620.2.1, fun i => Subtype.ext ((matrix_linear_eq_of_mvpoly_poly_lem_12 (S.ρ i)).trans (core_arithmetic_prop_lem_2620.2.2 i))⟩
  obtain ⟨d, hd⟩ := h_step_hyp_12104 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen o (hΛ o)
  have h_ne_zero_hyp_490 : ∀ i l, D i (ξ l) ∈ K' := by
    intro i l
    have h := hd Ω ξ core_arithmetic_prop_lem_2620 ((D i).restrictScalars S.k) l
    simp only [Derivation.coe_restrictScalars] at h
    rw [h]
    refine K'.sum_mem fun a _ => K'.mul_mem ?_ ?_
    · have core_arithmetic_eq_lem_15176 : S.ω.value_2 a o ξ (D i) = algebraMap S.E Ω (e i a) := by
        rw [← congrFun (h_step_hyp_54974 i) a, sum_eq_lem_372 S core_arithmetic_prop_lem_2620 hP]
        rfl
      rw [core_arithmetic_eq_lem_15176]
      exact K'.algebraMap_mem (⟨_, he i a⟩ : k')
    · rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact (aeval val_fld_48 (map f (d a l))).2
  have h_ne_zero_hyp_1494 : ∀ i, ∀ x ∈ K', D i x ∈ K' := fun i x hx =>
    matrix_linear_mem_lem_296 S k' ξ (D i) (h_eq_hyp_7178 i) (h_ne_zero_hyp_490 i) hx
  let R : Fin n → Derivation k' K' K' := fun i =>
    { toFun := fun x => ⟨D i x, h_ne_zero_hyp_1494 i x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (D i) (x : Ω) y)
      map_smul' := fun c x => Subtype.ext (by
        change D i ((c : Ω) * x) = (c : Ω) * D i x
        rw [Derivation.leibniz, h_eq_hyp_7178 i _ c.2, smul_zero, add_zero, smul_eq_mul])
      map_one_eq_zero' := Subtype.ext (D i).map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (by
        change D i ((x : Ω) * y) = (x : Ω) * D i y + (y : Ω) * D i x
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) }
  have h_step_hyp_864 : ∀ (E : Derivation k' K' K') a,
      (((S.ω.injDef f).value_2 a o val_fld_48 E : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * (E (val_fld_48 l) : Ω) := by
    intro E a
    have hc : ∀ l, (S.ω.injDef f).c a o l = map f (S.ω.c a o l) := fun l => rfl
    have h_step_hyp_38134 : ∀ p, ((aeval val_fld_48 (map f p) : K') : Ω) = aeval ξ p := matrix_linear_eq_of_mvpoly_poly_lem_12
    unfold PolynomialRingsNs1216.value_2
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, hc, h_step_hyp_38134]
  let e' : Fin n → Fin S.ω.g → k' := fun i a => ⟨_, he i a⟩
  have h_step_hyp_26926 : ∀ i j, e' i (σ j) = if i = j then 1 else 0 := fun i j => by
    apply Subtype.ext
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  have h_ne_zero_hyp_504 : ∀ i a, (S.ω.injDef f).value_2 a o val_fld_48 (R i) = algebraMap k' K' (e' i a) := by
    intro i a
    apply Subtype.ext
    rw [h_step_hyp_864, IntermediateField.coe_algebraMap_apply]
    have h1 : ∑ l, aeval ξ (S.ω.c a o l) * ((R i (val_fld_48 l) : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * D i (ξ l) := rfl
    rw [h1, ← sum_eq_lem_372 S core_arithmetic_prop_lem_2620 hP (D i) a, h_step_hyp_54974 i]
    rfl
  let val : Derivation k' K' K' →ₗ[K'] (Fin S.ω.g → K') :=
    { toFun := fun E a => (S.ω.injDef f).value_2 a o val_fld_48 E
      map_add' := fun E E' => by
        funext a
        simp [PolynomialRingsNs1216.value_2, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c E => by
        funext a
        simp [PolynomialRingsNs1216.value_2, Finset.mul_sum, mul_left_comm] }
  have hli : LinearIndependent K' R := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg val hc) (σ j)
    have hR : ∀ i, val (R i) (σ j) = if i = j then 1 else 0 := fun i => by
      refine (h_ne_zero_hyp_504 i (σ j)).trans ?_
      rw [h_step_hyp_26926]
      split_ifs <;> simp
    simpa [map_sum, hR] using h
  have h_sum_hyp_326 : ∀ (c : Fin n → Ω) (t : Ω), (∑ s, c s • D s) t = ∑ s, c s * D s t := fun c t => by
    change ((∑ s, c s • D s : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have h_sum_mem_hyp_98 : ∀ (c : Fin n → K') (x : K'), ((∑ s, c s • R s) x : Ω) = ∑ s, (c s : Ω) * D s x := by
    intro c x
    change (((∑ s, c s • R s : Derivation k' K' K') : K' →ₗ[k'] K') x : Ω) = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, IntermediateField.coe_sum]
    rfl
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K' (Set.range R) := by
    intro E _
    obtain ⟨D₁, h_le_hyp_11480⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := k') (C := K') (K := Ω) E
    have h_step_hyp_54452 : ∀ s : S.E, D₁.restrictScalars ℚ (algebraMap S.E Ω s) = 0 := fun s => by
      have hs : IsAlgebraic S.k (algebraMap S.E Ω s) := (Algebra.IsAlgebraic.isAlgebraic s).algebraMap
      exact MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 (D₁.restrictScalars ℚ) (hs.restrictScalars_of_isIntegral ℚ)
    obtain ⟨D', hD'⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := S.E) (K := Ω) (D₁.restrictScalars ℚ) h_step_hyp_54452
    have h_mem_hyp_688 : ∀ x ∈ k', D' x = 0 := fun x hx => by
      rw [hD']
      exact D₁.map_algebraMap (⟨x, hx⟩ : k')
    have h_step_hyp_9738 : ∀ s, S.artinGaloisDef_1510 D' P (σ s) = (val E (σ s) : Ω) := by
      intro s
      rw [sum_eq_lem_372 S core_arithmetic_prop_lem_2620 hP]
      refine Eq.trans ?_ (h_step_hyp_864 E (σ s)).symm
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hD']
      exact congrArg _ (h_le_hyp_11480 (val_fld_48 l))
    have hE : E = ∑ s, val E (σ s) • R s := by
      ext x
      rw [h_sum_mem_hyp_98]
      have h := congrArg (fun D'' : Derivation S.E Ω Ω => D'' x) (h_mem_hyp_2074 D' h_mem_hyp_688)
      rw [hD', h_sum_hyp_326] at h
      have h2 : D₁ (x : Ω) = (E x : Ω) := h_le_hyp_11480 x
      have h3 : (D₁.restrictScalars ℚ) (x : Ω) = D₁ x := rfl
      rw [← h2, ← h3, h]
      exact Finset.sum_congr rfl fun s _ => by rw [h_step_hyp_9738]
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : IntermediateField.adjoin k' (Set.range val_fld_48) = ⊤ :=
    artin_galois_eq_lem_826 K'.val val_fld_48 fun z => z.2
  have h_zmod_eq_hyp_14 := PolynomialRingsNs1216.PolynomialRingsNs1710 h_step_hyp_12104 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o val_fld_48
    h_le_hyp_178
  have h_le_hyp_120 : ∀ i a, (S.ω.injDef f).value_2 a o val_fld_48 (Basis.mk hli mvpoly_poly_submodule_exists_lem_6 i) = algebraMap k' K' (e' i a) := by
    intro i a
    rw [Basis.mk_apply]
    exact h_ne_zero_hyp_504 i a
  have hreg : ∀ b, (S.ω.injDef f).Λ b = ∅ → ∀ i l,
      Basis.mk hli mvpoly_poly_submodule_exists_lem_6 i (val_fld_48 l / val_fld_48 b) ∈ Algebra.adjoin k' (Set.range fun j => val_fld_48 j / val_fld_48 b) := by
    intro b _ i l
    rw [Basis.mk_apply]
    exact h_zmod_eq_hyp_14 (R i) (fun a => ⟨e' i a, (h_ne_zero_hyp_504 i a).symm⟩) b l
  have hind : LinearIndependent k' e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, h_step_hyp_26926] using this
  exact ⟨⟨h_le_hyp_178, hadj, n, Basis.mk hli mvpoly_poly_submodule_exists_lem_6, e', hind, h_le_hyp_120, hreg⟩, σ, h_step_hyp_26926, fun i l =>
    ⟨i, by rw [Basis.mk_apply]; rfl⟩⟩

end Corollaries.LogCotangent.ArtinGaloisNs2708
