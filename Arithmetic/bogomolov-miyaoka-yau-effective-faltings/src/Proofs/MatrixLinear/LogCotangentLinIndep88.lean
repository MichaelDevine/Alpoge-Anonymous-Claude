module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.MatrixLinear.LogCotangentDeriv96

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace MatrixLinearNs1926

theorem lin_indep_prop_lem_88 {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem matrix_linear_le_of_lin_indep_submodule_lem {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (core_arithmetic_eq_lem_15176 : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v core_arithmetic_eq_lem_15176 (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

theorem matrix_linear_le_of_submodule_inj_lem {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M]
    [Algebra L M] [IsScalarTower E L M] {n : Type} [Finite n] {ξ : n → L}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L))
    (hW : Function.Injective W) (w : Fin r → Fin g → M)
    (hw : ∀ D, (fun a => algebraMap L M (W D a)) ∈ Submodule.span M (Set.range w)) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := L) hξ
  obtain ⟨b, -⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (LinearMap.range W)
  have htm : t ≤ m := by
    refine matrix_linear_le_of_lin_indep_submodule_lem (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [mvpoly_poly_submodule_exists_lem_6 _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have h_le_hyp_10594 : m ≤ r := by
    refine matrix_linear_le_of_lin_indep_submodule_lem (K := M) (v := fun s a => algebraMap L M (e s a))
      (lin_indep_prop_lem_88 (σ := σ) fun s s' => ?_) w fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hw D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans h_le_hyp_10594

theorem ideal_mem_of_mvpoly_poly_lem_50 {E K M : Type} [CommRing E] [Field K] [Field M] [Algebra E K] [Algebra E M]
    (f : K →ₐ[E] M) {g n : ℕ} (u : Fin n → Fin g → K) {v : Fin g → K} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span K (Set.range u)) :
    (fun a => f (v a)) ∈ Submodule.span M (Set.range fun t a => f (u t a)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 core_arithmetic_eq_lem_15176
  refine (Submodule.mem_span_range_iff_exists_fun M).2 ⟨fun t => f (c t), ?_⟩
  funext a
  simp [Finset.sum_apply, map_sum, map_mul]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem matrix_linear_prop_of_submodule_lem_52 (ω : PolynomialRingsNs1216 ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) {n : ℕ} {y : Fin n → K} (hy : IsTranscendenceBasis E y)
    (bas : Fin n → Derivation E K K) (artin_galois_eq_lem_1764 : ∀ i j, bas i (y j) = if i = j then 1 else 0)
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value_2 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun t a => j (ω.value_2 a o ξ (bas t))) := by
  classical
  let _ : Algebra K M := j.toRingHom.toAlgebra
  have : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have matrix_linear_eq_lem_5150 := MatrixLinearNs2620.sum_eq_lem_2600 (M := M) hy bas artin_galois_eq_lem_1764 D
  have hsum : (fun a => ω.value_2 a o (fun l => j (ξ l)) D) =
      ∑ t, D (j (y t)) • fun a => algebraMap K M (ω.value_2 a o ξ (bas t)) := by
    funext a
    simp only [PolynomialRingsNs1216.value_2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ t, D (j (y t)) * algebraMap K M (bas t (ξ l)) := fun l => matrix_linear_eq_lem_5150 (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem matrix_linear_prop_lem_1436 {ω : PolynomialRingsNs1216 ρ} {E K K' : Type} [Field E] [Field K] [Field K'] [Algebra k E] [Algebra k K]
    [Algebra k K'] [Algebra E K] [Algebra E K'] [IsScalarTower k E K'] (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ)
    {P : G.CoreArithmeticNs62 K} {p : G.CoreArithmeticNs62 E} (h : P.Specialises E p) :
    P.Specialises E (G.map hρ (IsScalarTower.toAlgHom k E K') p) := by
  intro q e hq h0
  have hm := G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k E K') (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)
  obtain ⟨u, -, hrep⟩ := hm.artin_galois_ne_zero_lem_280 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (G.map hρ (IsScalarTower.toAlgHom k E K') p))
  rw [hrep, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K') (p.1.rep l)) q = algebraMap E K' (aeval p.1.rep q) :=
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Algebra.ofId E K') _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

variable (S : MatrixLinearNs708) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem matrix_linear_prop_of_submodule_sum_lem_2 {P : S.G.CoreArithmeticNs62 K} {δ : S.G.CoreArithmeticNs62 L} (matrix_linear_ne_zero_lem_686 : S.CoreArithmeticNs3258 P δ) {m p : ℕ}
    {e : Fin m → Fin S.ω.g → S.E} {lam : Fin p → Fin S.ω.g → S.E}
    (hN : ∀ v, (∃ D, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e))
    (val_fld_4140 : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)))
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (j : L →ₐ[S.E] M)
    (D : Derivation S.E M M) :
    S.artinGaloisDef_1510 D (S.G.map S.homogeneous (j.restrictScalars S.k) δ) ∈
      Submodule.span M (Set.range fun s a => algebraMap S.E M (e s a)) := by
  have hδ : ∀ (D' : Derivation S.E L L) i, ∑ a, lam i a • S.artinGaloisDef_1510 D' δ a = 0 := by
    intro D' i
    refine matrix_linear_ne_zero_lem_686 (lam i) (fun v core_arithmetic_eq_lem_15176 => ?_) D'
    have h1 := (val_fld_4140 S.E v).2 (by simpa using (hN v).1 core_arithmetic_eq_lem_15176)
    simpa only [smul_eq_mul] using h1 i
  have core_arithmetic_eq_lem_15176 := (S.submodule_iff_lem_58 j (fun _ : Unit => δ)
    (fun _ => S.artinGaloisDef_1510 D (S.G.map S.homogeneous (j.restrictScalars S.k) δ))).1 ⟨D, fun _ => rfl⟩
  have hv' := Submodule.mem_map_of_mem (f := (LinearMap.proj () : (Unit → Fin S.ω.g → M) →ₗ[M] _)) core_arithmetic_eq_lem_15176
  rw [Submodule.map_span] at hv'
  refine Submodule.span_le.2 ?_ hv'
  rintro _ ⟨_, ⟨D', rfl⟩, rfl⟩
  refine (val_fld_4140 M _).1 fun i => ?_
  have := congrArg j (hδ D' i)
  simpa only [LinearMap.proj_apply, map_sum, map_smul, AlgHom.map_smul_of_tower, map_zero] using this

theorem matrix_linear_prop_lem_1520 {P : S.G.CoreArithmeticNs62 K} {δ : S.G.CoreArithmeticNs62 L} (hgen : S.CoreArithmeticNs18 P) (matrix_linear_ne_zero_lem_686 : S.CoreArithmeticNs3258 P δ)
    {c c' : S.G.CoreArithmeticNs62 S.E} (hc : δ.Specialises S.E c) (hc' : δ.Specialises S.E c') :
    (P - S.const K c).Specialises S.E (P - S.const K c') := by
  classical
  obtain ⟨o, ξ, hξ, hP, h_step_hyp_46490⟩ := hgen
  obtain ⟨m, p, e, lam, -, hN, val_fld_4140⟩ := S.lin_indep_submodule_sum_iff_lem P
  obtain ⟨n, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := K) h_step_hyp_46490
  obtain ⟨bas, artin_galois_eq_lem_1764⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (C := K) (K := K) hy
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E K L
  have hci : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => i (ξ l) :=
    ⟨hξ.1, by simp [hξ.2.1], fun i' =>
      (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (i.restrictScalars S.k) ξ (S.ρ i')).trans (by rw [hξ.2.2 i', map_zero])⟩
  have h_step_hyp_55148 : ∀ s, (fun a => algebraMap S.E M (e s a)) ∈
      Submodule.span M (Set.range fun t a => i (S.ω.value_2 a o ξ (bas t))) := by
    intro s
    obtain ⟨D, hD⟩ := (hN (e s)).2 (Submodule.subset_span ⟨s, rfl⟩)
    have core_arithmetic_eq_lem_15176 : ∀ a, S.ω.value_2 a o ξ D = algebraMap S.E K (e s a) := fun a =>
      (S.G.zmod_eq_lem_400 S.homogeneous a (D.restrictScalars S.k) hP hξ).symm.trans (congrFun hD a)
    have h3 : (fun a => algebraMap S.E M (e s a)) = fun a => i (S.ω.value_2 a o ξ D) := by
      funext a
      rw [core_arithmetic_eq_lem_15176 a, i.commutes]
    rw [h3]
    simpa only [AlgHom.id_apply] using
      ideal_mem_of_mvpoly_poly_lem_50 i _ (matrix_linear_prop_of_submodule_lem_52 S.ω o ξ hy (fun t => bas t) artin_galois_eq_lem_1764 (AlgHom.id S.E K) D)
  have h_eq_hyp_7050 : P.Specialises S.E P := fun _ _ _ h => h
  have S1 := S.G.polynomial_rings_prop_of_inj_lem_60 S.homogeneous i j hi h_eq_hyp_7050 (matrix_linear_prop_lem_1436 (K' := K) S.G S.homogeneous hc)
  have CoreArithmeticNs2740 := S.G.polynomial_rings_prop_of_inj_lem_60 S.homogeneous i j hi h_eq_hyp_7050 (matrix_linear_prop_lem_1436 (K' := K) S.G S.homogeneous hc')
  obtain ⟨b, δ', x, h_nat_deg_le_hyp_34, hx, h_step_hyp_60002, hxc, -⟩ := S1.convex_measure_exists_lem_112 S.homogeneous
  have h_ne_hyp_106 : IntermediateField.adjoin S.E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← h_step_hyp_46490]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin S.E (Set.range x)
    let polynomial_rings_eq_lem_7034 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    let artinGaloisDef_1050 : Fin (S.r + 1) → F := fun l => algebraMap S.E F ((-c).1.rep l)
    have hPx : (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c).ConvexMeasureNs74
        fun l => (F.val.restrictScalars S.k) (polynomial_rings_eq_lem_7034 l) := hx
    have hsy : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (-c)).ConvexMeasureNs74
        fun l => (F.val.restrictScalars S.k) (artinGaloisDef_1050 l) :=
      S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (-c))
    obtain ⟨z, hz, -⟩ := S.G.polynomial_rings_eq_of_inj_lem_20 (F.val.restrictScalars S.k) Subtype.val_injective
      (F.val.restrictScalars S.k) polynomial_rings_eq_lem_7034 artinGaloisDef_1050 hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨u, -, h_step_hyp_63212⟩ := hz.artin_galois_ne_zero_lem_280 hP
    have ho : u * ((z o : F) : K) = 1 := by
      have := congrFun h_step_hyp_63212 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have huF : u ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_step_hyp_63212 l]
    exact mul_mem huF (z l).2
  have h_log_abs_hyp_18 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤ n := by
    let F := IntermediateField.adjoin S.E (Set.range δ')
    let h_step_hyp_51638 : Fin (S.r + 1) → F := fun l => ⟨δ' l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    have h_step_hyp_12180 : IntermediateField.adjoin S.E (Set.range h_step_hyp_51638) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have prop_fld_2202 : S.ω.IsAbelianHeightsEqZeroPred8 b h_step_hyp_51638 := ⟨h_step_hyp_60002.1, Subtype.ext h_step_hyp_60002.2.1, fun i' => Subtype.val_injective
      ((MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (F.val.restrictScalars S.k) h_step_hyp_51638 (S.ρ i')).symm.trans (h_step_hyp_60002.2.2 i'))⟩
    let W := MatrixLinearNs2620.derivDef_96 (E := S.E) S.ω b h_step_hyp_51638
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := S.spanning F b h_step_hyp_51638 prop_fld_2202 (D.restrictScalars S.k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range h_step_hyp_51638)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_step_hyp_12180 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range h_step_hyp_51638)))
    obtain ⟨o', ζ, h_step_hyp_47580, hζ⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous δ
    have h_step_hyp_46364 : S.ω.IsAbelianHeightsEqZeroPred8 o' fun l => j (ζ l) :=
      ⟨h_step_hyp_47580.1, by simp [h_step_hyp_47580.2.1], fun i' =>
        (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (j.restrictScalars S.k) ζ (S.ρ i')).trans (by rw [h_step_hyp_47580.2.2 i', map_zero])⟩
    have h_mem_hyp_3774 : ∀ D, (fun a => algebraMap F M (W D a)) ∈
        Submodule.span M (Set.range fun t a => i (S.ω.value_2 a o ξ (bas t))) := by
      intro D
      obtain ⟨D₂, h_le_hyp_440⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (C := F) (K := M) D
      have h_step_hyp_9322 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (i.restrictScalars S.k) hP
      have h_le_hyp_5894 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (j.restrictScalars S.k) hζ
      have abelianHeightsDef_556 : (fun a => algebraMap F M (W D a)) =
          (fun a => S.ω.value_2 a o (fun l => i (ξ l)) D₂) - fun a => S.ω.value_2 a o' (fun l => j (ζ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (S.G.invariant M _ _ _ _ δ' o o' b h_step_hyp_9322 h_le_hyp_5894 h_nat_deg_le_hyp_34 hci h_step_hyp_46364 h_step_hyp_60002 a (D₂.restrictScalars S.k))
        simp only [W, MatrixLinearNs2620.derivDef_96, LinearMap.coe_mk, AddHom.coe_mk, PolynomialRingsNs1216.value_2, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (F.val.restrictScalars S.k) h_step_hyp_51638 _).symm
        · exact (h_le_hyp_440 (h_step_hyp_51638 l)).symm
      rw [abelianHeightsDef_556]
      refine Submodule.sub_mem _ (matrix_linear_prop_of_submodule_lem_52 S.ω o ξ hy (fun t => bas t) artin_galois_eq_lem_1764 i D₂) ?_
      have h1 := matrix_linear_prop_of_submodule_sum_lem_2 S matrix_linear_ne_zero_lem_686 hN val_fld_4140 j D₂
      have h2 : S.artinGaloisDef_1510 D₂ (S.G.map S.homogeneous (j.restrictScalars S.k) δ) =
          fun a => S.ω.value_2 a o' (fun l => j (ζ l)) D₂ :=
        funext fun a => S.G.zmod_eq_lem_400 S.homogeneous a _ h_le_hyp_5894 h_step_hyp_46364
      rw [h2] at h1
      exact Submodule.span_le.2 (Set.range_subset_iff.2 h_step_hyp_55148) h1
    exact matrix_linear_le_of_submodule_inj_lem h_step_hyp_12180 W hW _ h_mem_hyp_3774
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) := by
    rw [h_ne_hyp_106, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact h_log_abs_hyp_18
  exact (S1.artin_galois_prop_lem_134 h_nat_deg_le_hyp_34 hx h_step_hyp_60002.2.1 hxc.2.1 ht).trans CoreArithmeticNs2740

end MatrixLinearNs1926

theorem matrix_linear_eq_lem_4332 : MatrixLinearNs1926 := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen matrix_linear_ne_zero_lem_686 c hc c' hc'
  rw [MatrixLinearNs708.artin_galois_iff_lem_514]
  intro p hp
  have h2 := S.G.polynomial_rings_prop_lem_1036 S.homogeneous (MatrixLinearNs1926.matrix_linear_prop_lem_1520 S hgen matrix_linear_ne_zero_lem_686 hc hc') (-c)
  have h3 := S.G.polynomial_rings_prop_lem_1036 S.homogeneous (show P.Specialises S.E p from hp) (-(c - c'))
  simp only [MatrixLinearNs708.const, map_neg, sub_neg_eq_add, sub_add_cancel, S.G.matrix_linear_eq_lem_228 S.homogeneous] at h2 h3
  show P.Specialises S.E (p + (c - c'))
  refine h2.trans ?_
  convert h3 using 2
  rw [map_sub]
  abel_nf

end Corollaries.LogCotangent
