import Proofs.ArtinGalois.ArtinGaloisNs3138ArtinGaloisEq
import Proofs.MatrixLinear.Data2SumEq1562
import Proofs.ArtinGalois.Data2ArtinGaloisEqPart9
import Proofs.ArtinGalois.Data2ArtinGaloisEqPart5
import Proofs.ArtinGalois.Data2PolynomialRingsEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

namespace ArtinGaloisNs3138

theorem artin_galois_eq_lem_368 {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l ≤ T.card, ((l : ℕ) : k) ∉ T := by
  obtain ⟨c, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (Finset.range (T.card + 1)).image Nat.cast) (by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h1
  exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), h2⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]

theorem choose (cl : LinearRecurrenceNs64) (derivDef_58 : ArtinGaloisNs3152.ArtinGaloisStruct266) (pd : AbsFinrankStruct k K) (fd : NcardAbsStruct6 k K) {u : K} {n : ℕ}
    (hj : ∀ c, u ≠ algebraMap k K c) (hn : mvpolyPolyDef_1002 k u ≤ n) : ∃ (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
      l ≤ 2 * genus k K + 4 * n ∧ l' ≤ 2 * genus k K + 4 * n ∧ s ≤ 2 * genus k K + 4 * n + 2 ∧ mvpolyPolyDef_1002 k X.x ≤ n ∧
      X.x = l' + (u - l)⁻¹ ∧ MatrixLinearNs118 X b ∧ IsArtinGaloisExistsPred486 2 X b ∧ ∀ i, b i ≠ 0 := by
  have := MatrixLinearNs232.val_fld_5046 (k := k) K
  have matrix_linear_ne_zero_lem_412 (X : Frame k K) (h : mvpolyPolyDef_1002 k X.x ≤ n) : X.K.support.card ≤ 2 * genus k K + 4 * n := by
    have := fd.matrix_linear_ne_zero_lem_412 X
    rw [show {P | X.K P ≠ 0} = ↑X.K.support by ext; simp, Set.ncard_coe_finset] at this
    omega
  obtain ⟨D₀, h₀⟩ := cl.val_fld_2444 k K _ hj
  let Z : Frame k K := ⟨u, D₀, h₀⟩
  obtain ⟨l, matrixLinearDef_486, hl⟩ := artin_galois_eq_lem_368 (Z.K.support.image fun y => y.val u)
  have h1 : u - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.val_fld_2444 k K (u - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  have detDef_12 : mvpolyPolyDef_1002 k (u - l)⁻¹ ≤ n := (pd.inv _).trans_le (le_trans (by simpa using artin_galois_le_lem_1726 pd u l) hn)
  obtain ⟨l', bl', hl'⟩ := artin_galois_eq_lem_368 (Y.K.support.image fun y => -y.val (u - l)⁻¹)
  let X : Frame k K := ⟨l' + (u - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  have dX : mvpolyPolyDef_1002 k X.x ≤ n := (pd.add _ _).trans (by
    have := pd.const l'
    rw [map_natCast] at this
    omega)
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.suppSumProdDef 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : Place k K, y.suppSumProdDef 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨l, l', X, B.card, fun i => B.equivFin.symm i, matrixLinearDef_486.trans (Finset.card_image_le.trans (matrix_linear_ne_zero_lem_412 Z hn)),
    bl'.trans (Finset.card_image_le.trans (matrix_linear_ne_zero_lem_412 Y detDef_12)), ?_, dX, rfl,
    ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (matrix_linear_ne_zero_lem_412 X dX)))).trans_eq (add_comm _ _))
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.artinGaloisDef_482 k K y _ _ _ (y.sum_mem_lem_1812 (m := 0) (by omega) (by simpa using y.artin_galois_eq_lem_1500 cl.val_fld_270 l')) (.inr ?_)
    rw [y.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h1]
    by_contra h
    have h2 := (derivDef_58 k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.nat_deg_exists_lem (u - l) ≠ 0 → Z.K y = y.nat_deg_exists_lem (u - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (ConvexMeasureNs74.artin_galois_eq_lem_3832 cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, one_le_two, by simpa using h⟩, .inl ⟨2, le_rfl, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (ConvexMeasureNs74.core_arithmetic_prop_lem_12 cl ⟨core_arithmetic_le_lem_1694, h_val_hyp_172.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

theorem sum_mem_lem_1460 (artin_galois_le_lem_818 : IsArtinGaloisExistsPred420) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : MatrixLinearNs118 X b) {z : Fin 2 → K} {w r N : ℕ}
    {f : Fin r → K} (hf : LinearRecurrenceNs4 X w f) (polynomial_rings_eq_lem_2330 : ∀ φ ∈ X.R w 0,
      (∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → core_arithmetic_iff_lem_726 X z J φ = 0) → φ = 0) :
    ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      (Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J j) (f i)).det ≠ 0 := by
  have lin (J : ℕ × ℕ × ℕ) (matrix_eq_zero_lem_168 : (J.1 : k) ∉ Set.range b) (a : Fin r → k) :
      core_arithmetic_iff_lem_726 X z J (∑ i, a i • f i) = ∑ i, a i * core_arithmetic_iff_lem_726 X z J (f i) := by
    obtain ⟨μ, hμ⟩ := artin_galois_le_lem_818 k K X s b hb z J w matrix_eq_zero_lem_168
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i), smul_eq_mul]
  let C : Set (Fin r → k) :=
    {c | ∃ J : ℕ × ℕ × ℕ, (J ≤ (N, N, N) ∧ (J.1 : k) ∉ Set.range b) ∧ c = fun i => core_arithmetic_iff_lem_726 X z J (f i)}
  have top : Submodule.span k C = ⊤ := by
    by_contra h
    obtain ⟨l, convexMeasureDef_642, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
      (polynomial_rings_eq_lem_2330 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i))
        fun J hN matrix_eq_zero_lem_168 => by
          have := hl (Submodule.subset_span ⟨J, ⟨hN, matrix_eq_zero_lem_168⟩, rfl⟩)
          rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
          rw [lin J matrix_eq_zero_lem_168]
          exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
    exact convexMeasureDef_642 (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
  have ex := Submodule.exists_fun_fin_finrank_span_eq k C
  rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
  obtain ⟨g, g1, -, g2⟩ := ex
  choose J matrix_eq_zero_lem_168 hg using g1
  refine ⟨J, matrix_eq_zero_lem_168, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  convert g2 using 1
  exact funext fun j => (hg j).symm

end ArtinGaloisNs3138

theorem artin_galois_eq_lem_6172 : IsArtinGaloisEqPred1400 := by
  intro o normSumDef_16 _ _
  have cl := o.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have re := polynomial_rings_eq_lem_5158 cl o.val.coreArithmeticDef_992
  have artin_galois_le_lem_818 := artin_galois_eq_lem_8478 cl o.val.coreArithmeticDef_992 re
  have mvpolyPolyDef_182 := sum_eq_lem_1562 o.term.polynomial_rings_eq_lem_4394 artin_galois_le_lem_818 (artin_galois_eq_lem_7600 cl o.val o.val.val_fld_5476 re)
  refine ⟨fun p => (2 * p.2.1 + p.2.2 + 1) * (2 * p.1 ^ 2 + 2 * p.1) +
    (2 * p.2.1 + p.2.2 + 1) * ((2 * p.1 ^ 2 + 4 * p.1 + 2) * p.1) +
    (p.1 * (p.1 + p.1 * (2 * p.1 * p.1)) + p.1 * (p.1 + p.1 * (2 * p.1 * p.1))) +
    (2 * p.1 ^ 2 + 4 * p.1 + 2 + 2 * p.1), by fun_prop, ?_⟩
  intro K _ _ _ z G g n n₀ n₁ N ⟨hz, MatrixLinearNs1222, CoreArithmeticNs3954, G2⟩ hg h2 h₀ h₁ hN
  dsimp only at hN
  have pd := normSumDef_16.mvpolyPolyDef_1002 ArtinGaloisStruct462 K
  have fd := normSumDef_16.form ArtinGaloisStruct462 K
  obtain ⟨hn, mvpolyPolySuppDef_90, j, hj⟩ := normSumDef_16.CombinatoricsGraphNs350 ArtinGaloisStruct462 K z G n hz MatrixLinearNs1222 G2 CoreArithmeticNs3954
  obtain ⟨l, l', X, s, b, matrixLinearDef_486, bl', bs, dX, hx, hb, hex, coeff_ne_zero_of_val_lem⟩ := ArtinGaloisNs3138.choose cl o.matrix_linear_eq_lem_7804.val_fld_4818 pd fd hj (hn j)
  replace bs : s ≤ 2 * n ^ 2 + 4 * n + 2 := by omega
  have key (w : ℕ) : ∃ e : Fin (dim g w) → K, w ∈ convex_measure_le_of_zmod_lem n₀ n₁ → LinearRecurrenceNs4 X w e ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : ArtinGaloisStruct462) ∉ Set.range b) ∧
        ∀ i j, core_arithmetic_iff_lem_726 X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := artin_galois_le_lem_296 h₀ h₁ hw
    obtain ⟨f, hf⟩ := (sum_exists_lem o.MatrixLinearNs2798 X hg h2).2 w abelianHeightsDef_260
    obtain ⟨J, h3, h4⟩ := ArtinGaloisNs3138.sum_mem_lem_1460 (N := N) artin_galois_le_lem_818 hb hf fun φ hφ =>
      ArtinGaloisNs3138.val_ne_lem_10 pd cl o.val re hb hz hn dX hφ (fd.form X w φ hφ) (le_trans (by gcongr) hN)
    obtain ⟨⟨e, h5, core_arithmetic_eq_lem_23628⟩, -⟩ := (mvpolyPolyDef_182 ArtinGaloisStruct462 K X s b hb z w _ f hf).2 J (fun j => (h3 j).2) h4
    exact ⟨e, fun _ => ⟨h5, J, h3, core_arithmetic_eq_lem_23628⟩⟩
  choose e he using key
  have rk : deg_ne_lem X ≤ n := (pd.rank _ (artin_galois_ne_lem_38 X)).1.symm.trans_le dX
  have artin_galois_mem_lem_526 : s * (2 * n₀ + n₁ + 1) * deg_ne_lem X ≤ (2 * n₀ + n₁ + 1) * ((2 * n ^ 2 + 4 * n + 2) * n) := by
    rw [mul_comm s, mul_assoc]
    gcongr
  exact ⟨X, s, b, e, fun i => (hex i).imp_left fun ⟨m, h, h'⟩ => ⟨m, by omega, h'⟩, ⟨h2, h₀, h₁⟩, hg,
    ⟨j, l, l', by omega, by omega, hx⟩, hb, coeff_ne_zero_of_val_lem, ⟨by unfold ConvexMeasureNs1206; omega, le_rfl⟩, he⟩

end Arithmetic2.EffectiveForm
