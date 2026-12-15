import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546
import Proofs.WittSubspace.WittSubspaceNs22FinPlaceIdeal
import Proofs.MatrixLinear.MatrixLinearNs2464MatrixLinearLin
import Proofs.MatrixLinear.MatrixLinearNs704SumMemCoeff

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
open MatrixLinearNs110 Genus Genus.PolynomialRingsNs50

private theorem witt_subspace_eq_lem_2454 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def wittSubspaceDef (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [matrix_linear_le_lem_1900, witt_subspace_eq_lem_2454]
    by_cases h : n = 0 <;> simp [h]


private theorem coeff_sum_mem_lem_50 (val_fld_5560 : MatrixLinearNs1716) {R : Type} [CommRing R] {g : ℕ} {C : CoreArithmeticNs2430 R g}
    (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    ∃ s : Finset ℕ, (∀ l ∈ s, l ∉ C.card_le_of_prime_lem_16) ∧ y = ∑ l ∈ s, y.coeff (-(l : ℤ)) • C.f l := by
  have hfin := ((val_fld_5560 R g C hC).1 y).1 hy
  refine ⟨(Finset.range ((-y.order).toNat + 1)).filter (· ∉ C.card_le_of_prime_lem_16), fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
  refine hfin.trans (finsum_eq_sum_of_support_subset _ ?_)
  intro l hl
  rw [Function.mem_support] at hl
  rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
  refine ⟨?_, fun hg => hl (by rw [hC.zero l hg, smul_zero])⟩
  by_contra h
  apply hl
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]

private theorem matrix_linear_eq_lem_10008 {F L : Type} [Field F] [Field L] [Algebra F L] (f : F⸨X⸩) :
    (wittSubspaceDef F L f).order = f.order ∧ (wittSubspaceDef F L f).leadingCoeff = algebraMap F L f.leadingCoeff := by
  have hc : ∀ n, (wittSubspaceDef F L f).coeff n = algebraMap F L (f.coeff n) := fun n => rfl
  by_cases hf : f = 0
  · subst hf
    simp
  have coeff_ne_zero_of_val_lem : (wittSubspaceDef F L f).coeff f.order ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 (fun h => hf (HahnSeries.coeff_order_eq_zero.1 h))
  have h_step_hyp_30152 : (wittSubspaceDef F L f).order = f.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem) ?_
    by_contra h
    have hm : wittSubspaceDef F L f ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [h0, HahnSeries.coeff_zero])
    exact hm (HahnSeries.coeff_order_eq_zero.1
      (by rw [hc, HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge h), map_zero]))
  refine ⟨h_step_hyp_30152, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_hyp_30152, hc]

private theorem coeff_sum_mem_lem_76 {R : Type} [CommRing R] {g : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {G : Finset ℕ}
    (hG : C.card_le_of_prime_lem_16 = G) (s : Finset {l : ℕ // l ∉ G}) (c : {l : ℕ // l ∉ G} → R) {i : {l : ℕ // l ∉ G}}
    (hi : i ∈ s) : (∑ l ∈ s, c l • C.f l.1).coeff (-(i.1 : ℤ)) = c i := by
  have hg : ∀ l : {l : ℕ // l ∉ G}, l.1 ∉ C.card_le_of_prime_lem_16 := fun l h => l.2 (hG ▸ h)
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · rw [HahnSeries.coeff_smul, hC.mvpoly_poly_submodule_exists_lem_28 i.1 (hg i) i.1 (hg i)]
    simp
  · intro l _ hl
    rw [HahnSeries.coeff_smul, hC.mvpoly_poly_submodule_exists_lem_28 l.1 (hg l) i.1 (hg i),
      ite_eq_right_iff.2 (fun h => absurd (Subtype.ext h.symm) hl)]
    simp
  · intro h
    exact absurd hi h

theorem matrix_linear_eq_lem_5362 : IsMatrixLinearEqPred1556 := by
  intro cells sums ext F L _ _ _ _ _ g A A' j w v ι μ O B hg hj hA core_arithmetic_eq_lem_15176 hB
  obtain ⟨E, h_step_hyp_61088, h_le_hyp_1800, h_step_hyp_60436⟩ := WittSubspaceNs22.coeff_le_of_fin_place_lem cells hg hA hB
  obtain ⟨⟨hμ, h_step_hyp_17486, hdisc⟩, hO, hBi, h_mem_hyp_2074, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hB
  have hvw : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1 := fun x => ((sums.2.2.1 F L).2.2 w v core_arithmetic_eq_lem_15176 x).1
  obtain ⟨C, h_step_hyp_35444, hCe, hCA⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5536 F g A).1 hA.2.1 hA.2.2
  obtain ⟨-, hlift⟩ := (ext F L A).2 A' j hj
  have hφc : ∀ c : F, ((wittSubspaceDef F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) (algebraMap F A c) =
      algebraMap L L⸨X⸩ (algebraMap F L c) := by
    intro c
    change wittSubspaceDef F L (ι (algebraMap F A c)) = _
    rw [AlgHom.commutes, AlgHom.commutes, witt_subspace_eq_lem_2454, witt_subspace_eq_lem_2454]
    rfl
  obtain ⟨ι', hι'⟩ := hlift L⸨X⸩ ((wittSubspaceDef F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) hφc
  have h_step_hyp_25434 : ∀ f, ι' (j f) = wittSubspaceDef F L (ι f) := hι'
  replace hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L) := hι'
  have h_eq_hyp_7982 := MatrixLinearNs704.matrix_linear_eq_lem_4406 h_step_hyp_35444 hCe hCA cells.core_arithmetic_eq_lem_24118.val_fld_5560 hj h_step_hyp_17486 hι'
  have h_inj_hyp_302 : Function.Injective ι' := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (h_eq_hyp_7982 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ ((map_ne_zero _).2 hμ))
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have h_inj_hyp_116 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (h_step_hyp_17486 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have h_step_hyp_37516 : ∀ (c : L) (x : A'), ι' (c • x) = c • ι' x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, polynomial_rings_eq_lem_646]
  have h_step_hyp_55250 : ∀ (c : F) (x : A), ι (c • x) = c • ι x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, polynomial_rings_eq_lem_646]
  have hms : ∀ (c : F) (y : F⸨X⸩), wittSubspaceDef F L (c • y) = algebraMap F L c • wittSubspaceDef F L y := by
    intro c y
    ext n
    change algebraMap F L ((c • y).coeff n) = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  have h_le_hyp_2016 : ∀ l, E.f l ∈ ι.range := fun l => h_le_hyp_1800 ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  choose b hb using fun l => (AlgHom.mem_range ι).1 (h_le_hyp_2016 l)
  have h_le_hyp_3448 : ∀ l, b l ∈ B := fun l => (hBi _).2 (fun n => by rw [hb l]; exact h_step_hyp_60436 l n)
  have h_eq_hyp_1400 := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 F g E h_step_hyp_61088).2.2.2.2.2.1 L (algebraMap F L)).1
  have h_step_hyp_5372 : ∀ l, (E.map (algebraMap F L)).f l = ι' (j (b l)) := fun l => by rw [hι', hb l]; rfl
  have hrange : ∀ y : A', ι' y ∈ (E.map (algebraMap F L)).ring := by
    intro y
    have hy : y ∈ Submodule.span L (Set.range j) := hj.2 ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : ι a ∈ E.ring := h_le_hyp_1800 ▸ AlgHom.mem_range_self ι a
      obtain ⟨s, -, hs⟩ := coeff_sum_mem_lem_50 cells.core_arithmetic_eq_lem_24118.val_fld_5560 h_step_hyp_61088 ha
      rw [h_step_hyp_25434, hs, map_sum]
      refine Subalgebra.sum_mem _ fun l _ => ?_
      rw [hms]
      exact core_arithmetic_mem_lem_1086 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx => rw [h_step_hyp_37516]; exact core_arithmetic_mem_lem_1086 _ c hx
  have h_mem_hyp_3048 : ∀ x ∈ B, ∀ n, v ((ι' (j x)).coeff n) ≤ 1 := fun x hx n => by
    rw [hι']
    exact (hvw _).2 ((hBi x).1 hx n)
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  let O' : Subring L :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, map_mul]; exact hm1 _ _ ha (AbsoluteValue.nonneg _ b) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => (NumberField.FinitePlace.add_le v a b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have h_step_hyp_30618 : ∀ (c : O') (x : A'), c • x = (c : L) • x := fun c x => rfl
  let IsAbsExistsPred92 : Submodule O' A' := Submodule.span O' (j '' B)
  have matrix_linear_le_lem_796 : (1 : A') ∈ IsAbsExistsPred92 := Submodule.subset_span ⟨1, B.one_mem, map_one j⟩
  have hmul : ∀ x y : A', x ∈ IsAbsExistsPred92 → y ∈ IsAbsExistsPred92 → x * y ∈ IsAbsExistsPred92 := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * c, B.mul_mem ha hc, map_mul j a c⟩
  let B' : Subalgebra O' A' := IsAbsExistsPred92.toSubalgebra matrix_linear_le_lem_796 hmul
  have hiff : ∀ f : A', f ∈ IsAbsExistsPred92 ↔ ∀ n, v ((ι' f).coeff n) ≤ 1 := by
    intro f
    constructor
    · intro hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact h_mem_hyp_3048 a ha
      | zero => intro n; simp
      | add x y _ _ hx hy =>
        intro n
        rw [map_add, HahnSeries.coeff_add]
        exact (NumberField.FinitePlace.add_le v _ _).trans (max_le (hx n) (hy n))
      | smul c x _ hx =>
        intro n
        rw [h_step_hyp_30618, h_step_hyp_37516, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
        exact hm1 _ _ c.2 (AbsoluteValue.nonneg _ _) (hx n)
    · intro hf
      obtain ⟨s, -, hs⟩ := coeff_sum_mem_lem_50 cells.core_arithmetic_eq_lem_24118.val_fld_5560 h_eq_hyp_1400 (hrange f)
      have hmem : ∑ l ∈ s, (⟨(ι' f).coeff (-(l : ℤ)), hf _⟩ : O') • j (b l) ∈ IsAbsExistsPred92 :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b l, h_le_hyp_3448 l, rfl⟩)
      convert hmem using 1
      apply h_inj_hyp_302
      refine hs.trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_hyp_30618, h_step_hyp_37516, ← h_step_hyp_5372]
  refine ⟨ι', O', B', ⟨⟨(map_ne_zero _).2 hμ, h_eq_hyp_7982, ?_⟩, fun a => Iff.rfl, hiff, ?_, ?_⟩, rfl⟩
  · intro k hk
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hdisc k hk
    refine ⟨wittSubspaceDef F L f, ?_, (matrix_linear_eq_lem_10008 f).1.trans hfo, ?_, fun n => (hvw _).2 (hfw n)⟩
    · clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Submodule.subset_span ⟨j a, h_step_hyp_25434 a⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [hms]; exact Submodule.smul_mem _ _ hx
    · rw [(matrix_linear_eq_lem_10008 f).2, hfl, map_one]
  · rw [eq_top_iff, ← hj.2, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span F (B : Set A) := h_mem_hyp_2074 ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (show j x ∈ IsAbsExistsPred92 from Submodule.subset_span ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have he : j (c • x) = algebraMap F L c • j x := by
        apply h_inj_hyp_302
        rw [h_step_hyp_25434, h_step_hyp_55250, hms, h_step_hyp_37516, h_step_hyp_25434]
      rw [he]
      exact Submodule.smul_mem _ _ hx
  ·
    let ρ : O →+* O' :=
      { toFun := fun x => ⟨algebraMap F L x, (hvw x).2 ((hO x).1 x.2)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    let _ : Algebra O O' := ρ.toAlgebra
    let _ : Algebra O B' := ((algebraMap O' B').comp ρ).toAlgebra
    have : IsScalarTower O O' B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hjc : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := by
      intro c
      apply h_inj_hyp_302
      rw [h_step_hyp_25434, ι'.commutes]
      exact hφc c
    let bv : {l : ℕ // l ∉ E.card_le_of_prime_lem_16} → B := fun l => ⟨b l.1, h_le_hyp_3448 l.1⟩
    have h_step_hyp_28022 : ∀ (s : Finset {l : ℕ // l ∉ E.card_le_of_prime_lem_16}) (c : {l : ℕ // l ∉ E.card_le_of_prime_lem_16} → O),
        ι ((∑ l ∈ s, c l • bv l : B) : A) = ∑ l ∈ s, (c l : F) • E.f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← h_step_hyp_55250]
      rfl
    have matrix_linear_eq_lem_7622 : LinearIndependent O bv := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B => (ι (x : A)).coeff (-(i.1 : ℤ))) hc
      simp only [h_step_hyp_28022] at h
      rw [coeff_sum_mem_lem_76 h_step_hyp_61088 rfl s _ hi] at h
      exact Subtype.ext (by simpa using h)
    have hbs : ⊤ ≤ Submodule.span O (Set.range bv) := by
      rintro x -
      have hx : ι x.1 ∈ E.ring := h_le_hyp_1800 ▸ AlgHom.mem_range_self ι x.1
      obtain ⟨s, hsg, hs⟩ := coeff_sum_mem_lem_50 cells.core_arithmetic_eq_lem_24118.val_fld_5560 h_step_hyp_61088 hx
      have hmem : ∑ l ∈ s.attach, (⟨(ι x.1).coeff (-(l.1 : ℤ)), (hO _).2 ((hBi x.1).1 x.2 _)⟩ : O) •
          bv ⟨l.1, hsg l.1 l.2⟩ ∈ Submodule.span O (Set.range bv) :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      convert hmem using 1
      apply Subtype.ext
      apply h_inj_hyp_116
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      conv_lhs => rw [hs]
      rw [← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← h_step_hyp_55250]
      rfl
    let φ : B →ₐ[O] B' :=
      { toFun := fun x => ⟨j x, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one j)
        map_mul' := fun x y => Subtype.ext (map_mul j _ _)
        map_zero' := Subtype.ext (map_zero j)
        map_add' := fun x y => Subtype.ext (map_add j _ _)
        commutes' := fun r => by
          apply Subtype.ext
          change j (algebraMap O A r) = algebraMap L A' (algebraMap F L r)
          rw [IsScalarTower.algebraMap_apply O F A]
          exact hjc r }
    have h_step_hyp_36526 : ∀ (s : Finset {l : ℕ // l ∉ E.card_le_of_prime_lem_16}) (c : {l : ℕ // l ∉ E.card_le_of_prime_lem_16} → O'),
        ι' ((∑ l ∈ s, c l • φ (bv l) : B') : A') = ∑ l ∈ s, (c l : L) • (E.map (algebraMap F L)).f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_hyp_5372, ← h_step_hyp_37516]
      rfl
    have hli : LinearIndependent O' (φ ∘ Basis.mk matrix_linear_eq_lem_7622 hbs) := by
      rw [Basis.coe_mk, linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B' => (ι' (x : A')).coeff (-(i.1 : ℤ))) hc
      simp only [Function.comp_apply, h_step_hyp_36526] at h
      erw [coeff_sum_mem_lem_76 h_eq_hyp_1400 rfl s (fun l => (c l : L)) hi] at h
      exact Subtype.ext (by simpa using h)
    have mvpoly_poly_submodule_exists_lem_6 : Submodule.span O' (Set.range (φ ∘ Basis.mk matrix_linear_eq_lem_7622 hbs)) = ⊤ := by
      rw [Basis.coe_mk, eq_top_iff]
      rintro y -
      have hy : (y : A') ∈ IsAbsExistsPred92 := y.2
      have hle : IsAbsExistsPred92 ≤ (Submodule.span O' (Set.range (φ ∘ bv))).map (B'.val.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have h_surj_hyp_32 : ∀ z ∈ Submodule.span O (Set.range bv), φ z ∈ Submodule.span O (Set.range (φ ∘ bv)) := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨i, rfl⟩ := hz
            exact Submodule.subset_span ⟨i, rfl⟩
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add z z' _ _ hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
          | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
        exact ⟨φ ⟨x, hx⟩, Submodule.span_subset_span O O' _ (h_surj_hyp_32 _ (hbs Submodule.mem_top)), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle hy
      rw [show y = z from Subtype.ext hzy.symm]
      exact hz
    exact MatrixLinearNs2464.matrix_linear_prop_of_lin_indep_submodule_lem_6 (Basis.mk matrix_linear_eq_lem_7622 hbs) φ hli mvpoly_poly_submodule_exists_lem_6

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
