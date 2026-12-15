import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module
open scoped NNReal Classical

namespace MatrixLinearNs640

open Finset

variable {L K X : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] [AddCommGroup X] [Module L X]
  [Module.Finite L X]

theorem core_arithmetic_prop_lem_2 (hC : LinearRecurrenceNs64) (P : Place L K) (l : X →ₗ[L] K) (m : ℤ) (U : Submodule L X)
    (h : ∀ u ∈ U, P.suppSumProdDef m (l u)) (k : ℕ) :
    ∃ U' ≤ U, finrank L U ≤ finrank L U' + k ∧ ∀ u ∈ U', P.suppSumProdDef (m + k) (l u) := by
  induction k with
  | zero => exact ⟨U, le_rfl, le_rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨U', h1, h2, h3⟩ := ih
    have z0 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
    have coreArithmeticDef_1360 : ∀ n : ℤ, P.suppSumProdDef n (P.polynomial_rings_exists_lem_18 ^ n) := fun n =>
      .inr (by rw [P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 z0, P.matrix_linear_exists_lem_1188 hC.val_fld_3306, mul_one])
    have reg : ∀ u : U', P.suppSumProdDef 0 (l u * P.polynomial_rings_exists_lem_18 ^ (-(m + k))) := fun u =>
      add_neg_cancel (m + k) ▸ P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (h3 u u.2) (coreArithmeticDef_1360 _)
    let f : U' →ₗ[L] L := ⟨⟨fun u => P.val (l u * P.polynomial_rings_exists_lem_18 ^ (-(m + k))), fun u v => by
      rw [← P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (reg u) (reg v), ← add_mul, ← map_add]
      rfl⟩, fun c u => by
      simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul]
      rw [Algebra.smul_def, mul_assoc, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
        (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) (reg u), P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]⟩
    refine ⟨(LinearMap.ker f).map U'.subtype, (Submodule.map_subtype_le _ _).trans h1, ?_, ?_⟩
    · have h4 := f.finrank_range_add_finrank_ker
      have h5 := (LinearMap.range f).finrank_le
      rw [finrank_self] at h5
      rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro _ ⟨u, hu, rfl⟩
      have h4 := P.matrix_linear_prop_lem_254 hC.val_fld_4816 (reg u)
      rw [show P.val _ = 0 from hu, map_zero, sub_zero] at h4
      have h5 := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h4 (coreArithmeticDef_1360 (m + k))
      rw [mul_assoc, ← zpow_add₀ z0, neg_add_cancel, zpow_zero, mul_one] at h5
      exact P.sum_mem_lem_1812 (by push_cast; omega) h5

theorem abs_ne_zero_lem_284 (hC : LinearRecurrenceNs64) {ι : Type} (P : ι → Place L K) (l : ι → X →ₗ[L] K) (m : ℤ) (k : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ u, (P i).suppSumProdDef m (l i u)) :
    ∃ U : Submodule L X, finrank L X ≤ finrank L U + ∑ i ∈ s, k i ∧ ∀ i ∈ s, ∀ u ∈ U, (P i).suppSumProdDef (m + k i) (l i u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨U', h3, h4, h5⟩ := core_arithmetic_prop_lem_2 hC (P i) (l i) m U (fun u _ => h i (mem_insert_self _ _) u) (k i)
    refine ⟨U', by rw [sum_insert hi]; omega, fun j hj u hu => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact h5 u hu
    · exact h2 j hj u (h3 hu)

theorem submodule_det_eq_of_matrix_lem {Ω V : Type} [Field Ω] (b : Valuation Ω ℝ≥0)
    [AddCommGroup V] [Module Ω V] (h : IsContCompactNormExistsPred Ω V V b) {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    {g : Matrix (Fin r) (Fin r) Ω} (hg : g.det ≠ 0) (on : MatrixLinearNs1310 b ν fun i => ∑ j, g i j • e j) :
    matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν e) = -matrixLinearDef_900 (b g.det) ∧
      Submodule.span Ω (Set.range fun i => ∑ j, g i j • e j) = .span Ω (Set.range e) := by
  have e1 : ∀ i, ∑ j, g⁻¹ i j • ∑ k, g j k • e k = e i := fun i => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hg), Matrix.one_apply]
  have := h.matrix_prod_eq_lem_10 ν r _ g⁻¹ on
  simp only [e1] at this
  refine ⟨by rw [this, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, log_le_lem_40],
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact e1 i ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem det_sum_exists_of_matrix_lem {N : Type} [Field N] (b : Valuation N ℝ≥0) {r : ℕ} (h : IsContCompactNormExistsPred N (Fin r → N) (Fin r → N) b)
    (μ : (Fin r → N) → ℝ≥0) (g : Matrix (Fin r) (Fin r) N) (hg : MatrixLinearNs1310 b μ g) :
    g.det ≠ 0 ∧ ∃ (l : Fin r → (Fin r → N) →ₗ[N] N) (c : Fin r → N), (∀ i, c i ≠ 0) ∧
      matrixLinearDef_900 (b g.det) = ∑ i, matrixLinearDef_900 (b (c i)) ∧ (∀ a s, (∀ i, b (a i) ≤ s) → ∀ i, b (l i a) ≤ s) ∧
      ∀ a s, (∀ i, b (l i a / c i) ≤ s) → μ a ≤ s := by
  have row : ∀ g : Matrix (Fin r) (Fin r) N, (fun i => ∑ j, g i j • (Pi.single j 1 : Fin r → N)) = g := fun g => by
    ext i j
    simp [Finset.sum_apply, Pi.single_apply]
  have dt : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, MatrixLinearNs1310 b μ g → g.det ≠ 0 := fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h.nat_deg_eq_of_lin_indep_deriv_lem)).ne_zero
  have polynomial_rings_eq_lem_1228 : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, MatrixLinearNs1310 b μ g →
      matrixLinearDef_900 (convex_measure_eq_lem_7024 N μ fun j => Pi.single j 1) = -matrixLinearDef_900 (b g.det) := fun k =>
    (submodule_det_eq_of_matrix_lem b h (dt k) (by rwa [row])).1
  have sp : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, MatrixLinearNs1310 b μ g → AbelianHeightsNs22 b μ ⊤ := fun k =>
    ⟨r, _, Submodule.eq_top_of_finrank_eq (by rw [AbelianHeightsNs22.finrank_matrix_eq_lem k rfl]; simp), k⟩
  have submodule_eq_lem_354 : MatrixLinearNs1310 b (fun a => univ.sup fun i => b (a i)) (1 : Matrix (Fin r) (Fin r) N) := fun a => by
    simp [Finset.sum_apply, Matrix.one_apply]
  obtain ⟨r', f, c, f1, f2, linear_recurrence_eq_lem_228, -⟩ := h.common _ μ ⊤ (sp submodule_eq_lem_354) (sp hg)
  obtain rfl : r = r' := by simpa using AbelianHeightsNs22.finrank_matrix_eq_lem f2 f1
  have c0 : ∀ i, c i ≠ 0 := fun i e => linear_recurrence_eq_lem_228.nat_deg_eq_of_lin_indep_deriv_lem.ne_zero i (by rw [e, zero_smul])
  let B := Basis.mk f2.nat_deg_eq_of_lin_indep_deriv_lem f1.ge
  have hB : ∀ a, ∑ i, B.coord i a • f i = a := fun a => by simpa [B] using B.sum_repr a
  refine ⟨dt hg, B.coord, c, c0, ?_, fun a s ha i => ?_, fun a s ha => ?_⟩
  · have h1 := (polynomial_rings_eq_lem_1228 hg).symm.trans (polynomial_rings_eq_lem_1228 (g := .of fun i j => c i * Matrix.of f i j) linear_recurrence_eq_lem_228)
    have h2 := (polynomial_rings_eq_lem_1228 submodule_eq_lem_354).symm.trans (polynomial_rings_eq_lem_1228 (g := .of f) f2)
    rw [Matrix.det_mul_column, map_mul, map_prod, artin_galois_le_lem_1172 (prod_ne_zero_iff.2 fun i _ => b.ne_zero_iff.2 (c0 i))
      (b.ne_zero_iff.2 (dt (g := .of f) f2)), sum_prod_mem_lem_42 _ _ fun i _ => b.ne_zero_iff.2 (c0 i)] at h1
    rw [Matrix.det_one, map_one, matrix_linear_eq_zero_lem_146] at h2
    linarith
  · have := f2 fun i => B.coord i a
    rw [hB] at this
    exact ((le_sup (f := fun i => b (B.coord i a)) (mem_univ i)).trans_eq this.symm).trans
      (Finset.sup_le fun i _ => ha i)
  · have := linear_recurrence_eq_lem_228 fun i => B.coord i a / c i
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), hB] at this
    exact this.trans_le (Finset.sup_le fun i _ => ha i)

end MatrixLinearNs640

set_option maxHeartbeats 800000 in
open MatrixLinearNs640 Finset in
theorem matrix_linear_eq_lem_12996 : IsArtinGaloisEqPred82 := by
  intro hN hM hC _ hB hL L Ω _ _ _ t hb N
  have matrixLinearDef_444 := hM L Ω t hb
  obtain ⟨cur, π, πs, h_step_hyp_18916, h_eq_hyp_7588, h_mem_hyp_1886, -⟩ := matrixLinearDef_444.card_le_lem_860 N
  have fin := N.2
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < finrank L⟮t⟯ N.1 := Nat.cast_pos.2 finrank_pos
  refine ⟨(genus L N.1 + 1) / finrank L⟮t⟯ N.1, fun V _ _ ν r e abelianHeightsDef_526 li ⟨rat, prod_mem_of_submodule_lem_12⟩ ad => ?_⟩
  obtain ⟨-, mv, -, poly_iff_of_inj_lem⟩ := hB L Ω t hb V V V ν r e ad li
  let B : ArtinGaloisDefsNs6 L t → ℤ → ℝ≥0 := fun b m => ⟨Real.exp (-(m * b.tensor_liouville_prop_lem_2 N)), (Real.exp_pos _).le⟩
  have h_le_hyp_10052 : ∀ b m, matrixLinearDef_900 (B b m) = m * b.tensor_liouville_prop_lem_2 N := fun b m => by
    change -Real.log (Real.exp _) = _
    rw [Real.log_exp, neg_neg]
  have ge : ∀ (b : ArtinGaloisDefsNs6 L t) m (x : N.1), (π b).suppSumProdDef m x ↔ b.1 x ≤ B b m := fun b m x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [Place.suppSumProdDef]
    have h1 : (0 : ℝ) < b.1 x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (b.1.ne_zero_iff.2 (by simpa using h)))
    rw [(π b).matrix_linear_iff_lem_570 h, ← NNReal.coe_le_coe, show (B b m : ℝ) = Real.exp _ from rfl,
      ← Real.log_le_iff_le_exp h1, le_neg, ← matrixLinearDef_900, h_eq_hyp_7588, mul_le_mul_iff_left₀ (matrixLinearDef_444.deriv_norm_eventually_lem N b).1, Int.cast_le]
  have comb : ∀ (a : Fin r → Ω) (g : Matrix (Fin r) (Fin r) Ω),
      ∑ i, a i • ∑ j, g i j • e j = ∑ j, (∑ i, a i * g i j) • e j := fun a g => by
    simp only [smul_sum, smul_smul, sum_smul]
    exact sum_comm
  have loc : ∀ P : Place L N.1, ∃ (l : Fin r → (Fin r → N.1) →ₗ[N.1] N.1) (o : Fin r → ℤ),
      (∀ a m, (∀ i, P.suppSumProdDef m (a i)) → ∀ i, P.suppSumProdDef m (l i a)) ∧ ∀ b, π b = P →
        matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e) = -(∑ i, o i : ℤ) * b.tensor_liouville_prop_lem_2 N ∧
        ∀ a m, (∀ i, P.suppSumProdDef (m + o i) (l i a)) → ν b (∑ i, (a i : Ω) • e i) ≤ B b m := fun P => by
    obtain ⟨b, rfl⟩ := πs P
    obtain ⟨g, g1, g2⟩ := prod_mem_of_submodule_lem_12 b
    obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin r) (Fin r) N.1, (algebraMap N.1 Ω).mapMatrix g' = g :=
      ⟨fun i j => ⟨_, g1 i j⟩, rfl⟩
    obtain ⟨d0, l, c, c0, s1, s2, witt_subspace_eq_lem_2272⟩ := det_sum_exists_of_matrix_lem (b.1.comap (algebraMap N.1 Ω)) (hN _ _ _ _)
      (fun a => ν b (∑ i, (a i : Ω) • e i)) g fun a => by
        refine Eq.trans (congrArg (ν b) ?_) (g2 fun i => a i)
        rw [comb]
        simp [Finset.sum_apply]
    refine ⟨l, fun i => (π b).nat_deg_exists_lem (c i), fun a m h i => (ge _ _ _).2 (s2 a _ (fun i => (ge _ _ _).1 (h i)) i),
      fun b' h => ?_⟩
    have statement_type_bridge := (h_step_hyp_18916 b b').1 h.symm
    obtain ⟨γ, hγ⟩ := matrixLinearDef_444.conj N b b' statement_type_bridge
    have hu : b'.tensor_liouville_prop_lem_2 N = b.tensor_liouville_prop_lem_2 N := by
      obtain ⟨z, hz⟩ := hC.val_fld_3306 L N.1 (π b)
      simpa [h, hz] using (h_eq_hyp_7588 b' z).symm.trans ((congrArg matrixLinearDef_900 (statement_type_bridge z z.2).symm).trans (h_eq_hyp_7588 b z))
    refine ⟨?_, fun a m ha => ?_⟩
    · rw [(submodule_det_eq_of_matrix_lem b'.1 (hN _ _ _ _) (g := (algebraMap N.1 Ω).mapMatrix g) (by
        rw [← RingHom.map_det]; exact (_root_.map_ne_zero _).2 d0) fun a => by
          rw [comb, rat γ b b' hγ]
          simp only [map_sum, map_mul, hγ (a _), RingHom.mapMatrix_apply, Matrix.map_apply, AlgEquiv.commutes]
          exact (congrArg (ν b) (comb _ _).symm).trans (g2 fun i => γ (a i))).1, ← RingHom.map_det, hu,
        Int.cast_sum, neg_mul, sum_mul]
      exact congrArg _ (((congrArg matrixLinearDef_900 (statement_type_bridge _ g.det.2).symm).trans s1).trans (sum_congr rfl fun i _ => h_eq_hyp_7588 b _))
    · rw [rat γ b b' hγ, show B b' m = B b m from NNReal.eq (congrArg (fun x => Real.exp (-(m * x))) hu)]
      refine (le_of_eq (congrArg (ν b) (sum_congr rfl fun i _ => congrArg (· • e i) (γ.commutes (a i))))).trans
        (witt_subspace_eq_lem_2272 a _ fun i => (ge b m (l i a / c i)).1 ?_)
      simpa [div_eq_mul_inv] using (π b).matrix_linear_le_lem_176 hC.val_eq_lem_308 (ha i) (.inr ((π b).artin_galois_eq_lem_9850 hC.val_eq_lem_308 (c0 i)).ge)
  choose l o l1 sqrtNormIntegralDef using loc
  obtain ⟨s, hs⟩ := matrixLinearDef_444.finite N _ poly_iff_of_inj_lem
  obtain ⟨P₀⟩ := (hC.val_fld_5518 L N.1).nonempty
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset (Place L N.1), P₀ ∈ S ∧ ∀ b, π b ∉ S → MatrixLinearNs1310 b.1 (ν b) e :=
    ⟨insert P₀ (s.image π), mem_insert_self _ _, fun b h => (hs b).resolve_right fun ⟨b', h1, h2⟩ =>
      h (mem_insert_of_mem (mem_image.2 ⟨b', h1, ((h_step_hyp_18916 b b').2 h2).symm⟩))⟩
  have ind : ∀ {R : Type} [AddCommMonoid R] (f : Place L N.1 → R) P,
      (∑ Q ∈ S, Finsupp.single Q (f Q)) P = if P ∈ S then f P else 0 := fun f P => by
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have tot : ∀ {R : Type} [AddCommMonoid R] (f : Place L N.1 → R),
      (∑ Q ∈ S, Finsupp.single Q (f Q)).sum (fun _ x => x) = ∑ Q ∈ S, f Q := fun f => by
    rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp
  have dA : submoduleDef_78 ν (.span Ω (Set.range e)) = -(∑ P ∈ S, ∑ i, o P i : ℤ) / finrank L⟮t⟯ N.1 := by
    rw [mv, Int.cast_sum, ← sum_neg_distrib, ← tot, ← (h_mem_hyp_1886 _).2]
    refine congrArg integrable_integral_eq_of_tendsto_lem (funext fun b => ?_)
    rw [ind]
    split_ifs with h
    · exact (sqrtNormIntegralDef _ b rfl).1
    · simpa [Matrix.one_apply, matrix_linear_eq_zero_lem_146] using congrArg matrixLinearDef_900 ((hN Ω V V b.1).matrix_prod_eq_lem_10 _ _ _ 1 (S1 b h))
  generalize hD : ∑ P ∈ S, ∑ i, o P i = D at dA
  have r1 : (0 : ℤ) < r := by exact_mod_cast abelianHeightsDef_526
  have n1 := Int.mul_ediv_self_le (x := -D - r * genus L N.1) r1.ne'
  have polynomial_rings_not_lem_24 := Int.lt_mul_ediv_self_add (x := -D - r * genus L N.1) r1
  generalize (-D - r * genus L N.1) / r = n at n1 polynomial_rings_not_lem_24
  obtain ⟨c, c1, c2⟩ : ∃ c : ℤ, 2 * genus L N.1 ≤ c ∧
      ∀ p ∈ S ×ˢ univ, 0 ≤ c + (Finsupp.single P₀ n p.1 + o p.1 p.2) := by
    obtain ⟨c, hc⟩ := ((S ×ˢ univ).image fun p => -(Finsupp.single P₀ n p.1 + o p.1 p.2)).exists_le
    exact ⟨max _ c, le_max_left _ _, fun p hp => by have := hc _ (mem_image_of_mem _ hp); omega⟩
  let E : SchemesCurvesNs8 L N.1 := ∑ Q ∈ S, .single Q c
  have IsConvexMeasureEqPred148 : E.deg_ne_lem = S.card * c := (tot _).trans (by simp)
  have CoreArithmeticNs2740 : (1 : ℤ) ≤ S.card := by exact_mod_cast card_pos.2 ⟨_, S0⟩
  have rk := hC.val_fld_3828 L N.1 E (by nlinarith)
  have := hC.val_fld_3990 L N.1 E
  have : Module.Free L (matrixDef_200 L E) := .of_divisionRing L _
  have mem : ∀ (u : Fin r → matrixDef_200 L E) i (P : Place L N.1), P.suppSumProdDef (-if P ∈ S then c else 0) (u i).1 := fun u i P =>
    ind (fun _ => c) P ▸ (hC.val_fld_2362 _ _ _ _).1 (u i).2 P
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := abs_ne_zero_lem_284 hC (X := Fin r → matrixDef_200 L E) (fun p : Place L N.1 × Fin r => p.1)
    (fun p => (l p.1 p.2).restrictScalars L ∘ₗ (matrixDef_200 L E).subtype.compLeft (Fin r)) (-c)
    (fun p => (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat) (S ×ˢ univ) fun p hp u =>
      l1 _ _ _ (fun i => by simpa [(mem_product.1 hp).1] using mem u i p.1) _
  have card_le_of_mvpoly_poly_lem_20 : ((∑ p ∈ S ×ˢ univ, (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat : ℕ) : ℤ) =
      r * (S.card * c) + r * n + D := by
    rw [Nat.cast_sum, sum_congr rfl fun p hp => Int.toNat_of_nonneg (c2 p hp), sum_product, ← hD]
    simp [sum_add_distrib, Finsupp.single_apply, S0]
    ring
  obtain ⟨u, hu, u0⟩ := U.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot, zero_add, finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.cast_le (α := ℤ), card_le_of_mvpoly_poly_lem_20, Nat.cast_mul, rk, IsConvexMeasureEqPred148] at u1
    linarith)
  have m : ∑ i, ((u i).1 : Ω) • e i ∈ Submodule.span Ω (Set.range e) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have z : ∑ i, ((u i).1 : Ω) • e i ≠ 0 := fun h => u0 (funext fun i => by
    simpa using Fintype.linearIndependent_iff.1 li _ h i)
  obtain ⟨s1, m1⟩ := h_mem_hyp_1886 (.single P₀ n)
  refine ⟨_, m, z, le_trans ?_ (matrixLinearDef_444.val_fld_2324.mono matrixLinearDef_444.both s1 (hL L Ω t hb V V V ν _ _ ad m z).1 fun b => ?_)⟩
  · have r2 : (0 : ℝ) < r := by exact_mod_cast abelianHeightsDef_526
    have convexMeasureDef_106 : (-D - r * genus L N.1 : ℝ) < r * n + r := by exact_mod_cast polynomial_rings_not_lem_24
    rw [m1, dA, Finsupp.sum_single_index rfl, div_right_comm, ← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ((div_le_iff₀ r2).2 ?_)) linear_recurrence_eq_lem_476.le
    linarith
  · have pos : 0 < ν b (∑ i, ((u i).1 : Ω) • e i) := pos_iff_ne_zero.2 fun h => z (by
      obtain ⟨r', f, f1, f2⟩ := ad.1 b
      obtain ⟨a, ha⟩ := MatrixLinearNs1310.submodule_mem_lem_4 _ (f1.ge m)
      have := ((f2 a).symm.trans (congrArg (ν b) ha.symm)).trans h
      rw [ha]
      exact sum_eq_zero fun i _ => by
        rw [b.1.zero_iff.1 (le_zero_iff.1 ((le_sup (f := fun i => b.1 (a i)) (mem_univ i)).trans_eq this)), zero_smul])
    refine le_trans (le_of_eq ?_) (log_sum_prod_ne_zero_lem pos (y := B b (Finsupp.single P₀ n (π b))) ?_)
    · simp [h_le_hyp_10052, Finsupp.single_apply]
    by_cases h : π b ∈ S
    · refine (sqrtNormIntegralDef _ b rfl).2 (fun i => (u i).1) _ fun i => ?_
      have h1 := mem_product.2 (show (π b, i).1 ∈ S ∧ (π b, i).2 ∈ univ from ⟨h, mem_univ i⟩)
      have := core_arithmetic_eq_lem_20322 _ h1 u hu
      rwa [Int.toNat_of_nonneg (c2 _ h1), neg_add_cancel_left] at this
    · rw [S1 b h, Finsupp.single_eq_of_ne (show π b ≠ P₀ from fun e => h (e ▸ S0))]
      exact Finset.sup_le fun i _ => (ge _ _ _).1 (by simpa [h] using mem u i (π b))

end Arithmetic2.CoreArithmeticNs3662
