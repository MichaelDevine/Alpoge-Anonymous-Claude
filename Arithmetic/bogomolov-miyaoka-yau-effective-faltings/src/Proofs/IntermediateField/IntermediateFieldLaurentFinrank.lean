import Proofs.Measure.MeasurableMeasureIntegral46
import Proofs.IntermediateField.IntermediateFieldLaurentFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldLaurentFilter
import Proofs.IntermediateField.IntermediateFieldLaurentAlgHom

noncomputable section
open Module Filter IntermediateField
open scoped LaurentSeries
namespace aux_sym_5167.aux_sym_7962.AuxNs1254
open aux_sym_5167.aux_sym_7962.Field

namespace AuxNs2013

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_24583 {φ y : K} (hy : Transcendental k y)
    (h : IsAlgebraic (Algebra.adjoin k {φ}) y) : IsAlgebraic (Algebra.adjoin k {y}) φ := by
  by_contra hφ
  have h1 : AlgebraicIndependent k (fun o : Option Unit => o.elim φ fun _ => y) := by
    refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hy, ?_⟩
    rwa [Set.range_const]
  have h2 := (algebraicIndependent_equiv (Equiv.swap none (some ()))).2 h1
  have h3 := (AlgebraicIndependent.option_iff (x := fun _ : Unit => φ) (a := y)).1 (by
    convert h2 using 1
    funext o
    rcases o with _ | _ <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right])
  exact h3.2 (by rwa [Set.range_const])

theorem aux_lem_3407 {φ y : K} [FiniteDimensional k⟮φ⟯ K] (hy : Transcendental k y) :
    FiniteDimensional k⟮y⟯ K := by
  have h : IsAlgebraic (Algebra.adjoin k {φ}) y := isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic y)
  have h' : IsIntegral k⟮y⟯ φ := (isAlgebraic_adjoin_iff.2 (aux_lem_24583 hy h)).isIntegral
  have hle : k⟮φ⟯ ≤ (IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self _ φ)
  have := adjoin.finiteDimensional h'
  let _ := (inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k⟮φ⟯ ((IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k) K :=
    .of_algebraMap_eq fun _ => rfl
  have : Module.Finite ((IntermediateField.adjoin k⟮y⟯ {φ}).restrictScalars k) K :=
    .of_restrictScalars_finite k⟮φ⟯ _ K
  have : Module.Finite (IntermediateField.adjoin k⟮y⟯ {φ}) K := this
  exact Module.Finite.trans (IntermediateField.adjoin k⟮y⟯ {φ}) K

theorem aux_lem_16559 (S : AddSubmonoid ℕ) {a : ℕ} (ha : a ∈ S) (ha' : a + 1 ∈ S) : {i | i ∉ S}.Finite := by
  refine (Set.finite_Iio (a * a)).subset fun i hi => ?_
  by_contra hlt
  simp only [Set.mem_Iio, not_lt] at hlt
  have key : (i / a - i % a) • a + (i % a) • (a + 1) = i := by
    rcases a.eq_zero_or_pos with rfl | h0
    · simp
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt i h0).le.trans ((Nat.le_div_iff_mul_le h0).2 hlt))
    have := Nat.div_add_mod i a
    rw [hc] at this ⊢
    simp only [smul_eq_mul, Nat.add_sub_cancel_left]
    linarith
  exact hi (key ▸ add_mem (nsmul_mem ha _) (nsmul_mem ha' _))

variable (j : K →ₐ[k] k⸨X⸩)

include j in
theorem aux_le_lem_732 {x : K} (hx : IsIntegral k x) : 0 ≤ (j x).order := by
  obtain ⟨Q, hQ⟩ := aux_iff_lem_1229 j
  have h0 : IsIntegral (Algebra.adjoin k {(0 : K)}) x := hx.tower_top
  exact (hQ x).1 ((alg_hom_iff_lem_61 (k := k) 0 x).1 h0 Q (fun a => (hQ _).2 (alg_hom_lem_58 j a).ge)
    ((hQ 0).2 (by simp)))

include j in
theorem alg_hom_mem_lem_25 {x : K} (hx : IsIntegral k x) : x ∈ (algebraMap k K).range := by
  obtain ⟨a, rfl | h⟩ := alg_hom_lem_17 j (aux_le_lem_732 j hx)
  · exact ⟨a, rfl⟩
  have hi : IsIntegral k (x - algebraMap k K a) := hx.sub isIntegral_algebraMap
  have := aux_le_lem_732 j hi.isAlgebraic.inv.isIntegral
  rw [aux_eq_lem_3735] at this
  omega

theorem aux_lem_15770 {y : K} (hy : (j y).order ≠ 0) : Transcendental k y := fun ha =>
  hy (by obtain ⟨a, rfl⟩ := alg_hom_mem_lem_25 j ha.isIntegral; exact alg_hom_lem_58 j a)

include j in
theorem alg_hom_mem_lem_51 {f : K} (hf : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → f ∈ P) :
    f ∈ (algebraMap k K).range := by
  have : Algebra.IsIntegral k (Algebra.adjoin k {(0 : K)}) :=
    Algebra.IsIntegral.adjoin fun x hx => hx ▸ isIntegral_zero
  exact alg_hom_mem_lem_25 j (isIntegral_trans f ((alg_hom_iff_lem_61 0 f).2 fun P hP _ => hf P hP))

theorem alg_hom_iff_lem_46 : (∀ y, y ∈ regularOff_2 j ↔ ∃ f, laurentAlgHomDef_5 j f ∧ j f = y) ∧
    ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ P := by
  refine ⟨fun y => ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => Algebra.subset_adjoin ⟨f, hf, e⟩⟩,
    fun P hk hP y hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap a => exact ⟨algebraMap k K a, fun P h _ => h a, j.commutes a⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f + h, fun P a b => P.add_mem _ _ (hf P a b) (hh P a b), map_add j f h⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f * h, fun P a b => P.mul_mem _ _ (hf P a b) (hh P a b), map_mul j f h⟩
  · obtain ⟨a, rfl | ha⟩ := alg_hom_lem_17 j hy
    · exact hk a
    obtain h | h := P.mem_or_inv_mem (y - algebraMap k K a)
    · simpa using P.add_mem _ _ h (hk a)
    · have := hP _ h
      rw [aux_eq_lem_3735] at this
      omega

theorem aux_le_lem_6573 {f : K} (hf : laurentAlgHomDef_5 j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := alg_hom_mem_lem_51 j (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact (alg_hom_iff_lem_46 j).2 P hP (fun z h_step_7754 => not_lt.1 fun h => hz ⟨z, h_step_7754, h⟩) _ (not_le.1 h).le
  exact h (alg_hom_lem_58 j a).le

theorem aux_lt_lem_446 [PerfectField k] (cl : AuxNs101) (sl : AuxNs1082.AuxNs215) {φ t : K}
    [FiniteDimensional k⟮φ⟯ K] (ht : (j t).order = 1) : ∃ y, laurentAlgHomDef_5 j y ∧ (j y).order < 0 := by
  by_contra! hno
  have h1 := aux_lem_15770 j (y := t) (by omega)
  have h0 := aux_lem_15770 j (y := t⁻¹) (by rw [aux_eq_lem_3735]; omega)
  have := aux_lem_3407 (φ := φ) h1
  have : FiniteDimensional k⟮t⁻¹⟯ K := aux_lem_3407 (φ := φ) h0
  obtain ⟨c, hc⟩ := sl k K t⁻¹ h0 ‹_›
  rw [show k⟮t⁻¹⟯ = k⟮t⟯ from le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))] at hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c + 1 < m := ⟨c.toNat + 2, by omega⟩
  have key : ((m * finrank k⟮t⟯ K : ℕ) : ℤ) ≤ finrank k (aux_sym_1962 k t⁻¹ m) + c := by
    push_cast
    linarith [(abs_le.1 (hc m)).1]
  obtain ⟨z, hz, hzt, h_step_7754⟩ := alg_hom_lt_of_laurent_lem_4 cl j h1 ht
  obtain ⟨W, _, hW, aux_sym_7253⟩ := finrank_submodule_le_lem_8 h1 m
  obtain ⟨Q, hQ⟩ := aux_iff_lem_1229 j
  have hL := (cl k K t⁻¹ h0 ‹_›).2.2.2.1 m
  rw [inv_inv] at hL
  simp only [inv_pow, div_inv_eq_mul] at hL
  have hn : m ≤ m * finrank k⟮t⟯ K := Nat.le_mul_of_pos_right _ finrank_pos
  have : FiniteDimensional k (aux_sym_1962 k t⁻¹ m) := .of_finrank_pos (by omega)
  have it : IsIntegral (Algebra.adjoin k {t}) t :=
    isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))
  let R := (integralClosure (Algebra.adjoin k {t}) K).toSubmodule.restrictScalars k
  let T := R.mkQ ∘ₗ (aux_sym_1962 k t⁻¹ m).subtype.coprod
    (Fintype.linearCombination k fun i : Fin m => z ^ (i.1 + 1))
  have hr : LinearMap.range T ≤ W.map R.mkQ := by
    rintro _ ⟨⟨f, c⟩, rfl⟩
    obtain ⟨w, hw, h⟩ := aux_sym_7253 (f.1 + ∑ i, c i • z ^ (i.1 + 1)) (by
      rw [add_mul, Finset.sum_mul]
      refine ((hL _).1 f.2).2.add (IsIntegral.sum _ fun i _ => ?_)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt i.2
      rw [smul_mul_assoc, show z ^ (i.1 + 1) * t ^ m = (z * t) ^ (i.1 + 1) * t ^ d by
        rw [congrArg (t ^ ·) hd]; ring]
      exact R.smul_mem _ ((hzt.pow _).mul (it.pow _)))
    exact ⟨w, hw, ((Submodule.Quotient.eq _).2 h).symm⟩
  have hk : LinearMap.ker T ≤ k ∙ (⟨1, (hL 1).2 ⟨isIntegral_one, isIntegral_one.mul (it.pow m)⟩⟩, 0) := by
    rintro ⟨f, c⟩ h
    have h := (alg_hom_iff_lem_61 t (f.1 + ∑ i, c i • z ^ (i.1 + 1))).1 ((Submodule.Quotient.mk_eq_zero R).1 h)
    have hf : laurentAlgHomDef_5 j f.1 := fun P hP hy => (P.mem_or_inv_mem t).elim (fun htP => (add_mem_cancel_right
      (sum_mem fun i _ => (Algebra.smul_def (c i) (z ^ (i.1 + 1))).symm ▸ mul_mem (hP _)
        (pow_mem (h_step_7754 P hP htP hy) _))).1 (h P hP htP)) ((alg_hom_iff_lem_61 _ _).1 ((hL _).1 f.2).1 P hP)
    obtain ⟨a, ha⟩ := alg_hom_mem_lem_51 j (f := f.1) fun P hP => by
      by_cases! hy : ∃ y ∈ P, (j y).order < 0
      exacts [hf P hP hy, (alg_hom_iff_lem_46 j).2 P hP hy _ (hno _ hf)]
    have hk (a : k) : algebraMap k K a ∈ Q := (hQ _).2 (alg_hom_lem_58 j a).ge
    obtain rfl := eq_zero_of_alg_hom_sum_lem_3 hk (z := z) (by rw [hQ]; omega) c
      (by simpa using sub_mem (h Q hk ((hQ _).2 (by omega))) ((hQ _).2 (hno _ hf)))
    exact Submodule.mem_span_singleton.2 ⟨a, Prod.ext (Subtype.ext (by simp [← ha, Algebra.smul_def])) (by simp)⟩
  have e := T.finrank_range_add_finrank_ker
  have h4 := (Submodule.finrank_mono hr).trans (Submodule.finrank_map_le _ _)
  have h5 := (Submodule.finrank_mono hk).trans (finrank_span_le_card _)
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin, Set.toFinset_singleton,
    Finset.card_singleton] at e h5
  omega

end AuxNs2013

open AuxNs2013 in
theorem aux_lem_11490 : auxDef_8521 := by
  intro b k K _ _ _ _ φ j _ ⟨t, ht⟩
  obtain ⟨hr, -⟩ := alg_hom_iff_lem_46 j
  obtain ⟨y, hy, h⟩ := aux_lt_lem_446 j b.closure b.slope (φ := φ) ht
  have aux_sym_6778 := aux_lem_15770 j (y := y) h.ne
  have hfd := aux_lem_3407 (φ := φ) aux_sym_6778
  obtain ⟨-, hD, hF, -, -⟩ := b.closure k K y aux_sym_6778 hfd
  have off := aux_iff_lem_900 hy h
  have aux_sym_4111 : ∀ f, ∃ c ≠ 0, laurentAlgHomDef_5 j c ∧ laurentAlgHomDef_5 j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, laurentAlgHomDef_5 j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := aux_le_lem_6573 j hf; omega⟩
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, laurentAlgHomDef_5 j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, aux_sym_1305, e⟩ ⟨f', hf', h_step_9921, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero aux_sym_1305 h_step_9921, by rw [aux_eq_lem_16077 j aux_sym_1305 h_step_9921, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := aux_sym_4111 t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  have ha' := aux_eq_lem_16077 j c0 t0
  have hfin := aux_lem_16559 S (a := a) ⟨_, hct, mul_ne_zero c0 t0, ha⟩ ⟨c, hc, c0, by omega⟩
  have aux_sym_3898 : {i : ℕ | ∀ z ∈ regularOff_2 j, z.order ≠ -(i : ℤ)} = {i | i ∉ S} := by
    refine Set.ext fun i => ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | aux_sym_1305
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, aux_sym_1305, e⟩
  refine ⟨{i | i ∉ S}.ncard, (b.aux_sym_2536 k K _ j (regularOff_2 j) ⟨fun z hz => ?_, ?_⟩
    (aux_lem_16097 hr hy h inferInstance) ⟨fun z hz => ?_, fun f => ?_⟩).1⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact aux_le_lem_6573 j hf
  · rw [aux_sym_3898, hfin.cast_ncard_eq]
  · obtain ⟨f, -, rfl⟩ := (hr z).1 hz
    exact ⟨f, rfl⟩
  · obtain ⟨c, c0, hc, hcf⟩ := aux_sym_4111 f
    refine ⟨j c, (hr _).2 ⟨c, hc, rfl⟩, (map_ne_zero j).2 c0, ?_⟩
    rw [← map_mul]
    exact (hr _).2 ⟨_, hcf, rfl⟩

end aux_sym_5167.aux_sym_7962.AuxNs1254
