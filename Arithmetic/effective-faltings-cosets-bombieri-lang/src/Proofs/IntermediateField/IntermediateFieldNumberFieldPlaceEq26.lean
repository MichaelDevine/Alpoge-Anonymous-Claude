module
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe39
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly96
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe51

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial

namespace AuxNs5698

section Values
variable {K F : Type} [Field K] [Field F]

private lemma aux_lem_585 (z : aux_sym_5167.V.AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [aux_sym_5167.V.AuxStruct13.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma aux_lem_319 (z : aux_sym_5167.V.AuxStruct13 K F) : z.val 1 = 1 := by
  simp only [aux_sym_5167.V.AuxStruct13.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma aux_lem_253 (z : aux_sym_5167.V.AuxStruct13 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← aux_lem_319 z, ← mul_inv_cancel₀ h0, aux_lem_585 z hx hx', h, zero_mul] : (1 : F) = 0)

private lemma aux_sym_290 (z : aux_sym_5167.V.AuxStruct13 K F) : z.val 0 = 0 := by
  simp only [aux_sym_5167.V.AuxStruct13.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma aux_eq_lem_4 (z : aux_sym_5167.V.AuxStruct13 K F) (n : ℕ) : z.val (n : K) = n := by
  have h : (n : K) ∈ z.A := natCast_mem z.A n
  simp only [aux_sym_5167.V.AuxStruct13.val, h, dite_true]
  rw [show (⟨(n : K), h⟩ : z.A) = (n : z.A) from Subtype.ext (by simp), map_natCast]

private lemma aux_sym_10227 {k σ : Type} [Field k] [Algebra k K] (z : aux_sym_5167.V.AuxStruct13 K F)
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {x : σ → K} (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial σ k) :
    aeval x p ∈ z.A ∧
      z.val (aeval x p) = eval₂ (z.φ.comp ((algebraMap k K).codRestrict z.A hk)) (fun l => z.val (x l)) p := by
  set xA : σ → z.A := fun l => ⟨x l, hx l⟩
  have h1 : ((eval₂ ((algebraMap k K).codRestrict z.A hk) xA p : z.A) : K) = aeval x p := by
    rw [aeval_def]
    exact eval₂_comp_left z.A.subtype _ xA p
  have h2 := eval₂_comp_left z.φ ((algebraMap k K).codRestrict z.A hk) xA p
  have aux_sym_6589 : ∀ y : z.A, z.val y = z.φ y := fun y => by simp [aux_sym_5167.V.AuxStruct13.val]
  refine ⟨h1 ▸ (eval₂ _ xA p).2, ?_⟩
  rw [← h1, aux_sym_6589, h2]
  exact congrArg (fun y => eval₂ _ y p) (funext fun l => (aux_sym_6589 (xA l)).symm)

end Values

private lemma eval_le_of_number_field_place_lem {k F σ : Type} [Field k] [Field F] [NumberField F] (w : FinitePlace F)
    (φ : k →+* F) (p : MvPolynomial σ k) (y : σ → F) (hc : ∀ m, w (φ (p.coeff m)) ≤ 1) (hy : ∀ l, w (y l) ≤ 1) :
    w (eval₂ φ y p) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine AuxNs2516.sum_le_of_place_finset_lem_3 w _ _ zero_le_one fun m _ => ?_
  rw [map_mul]
  have h_step_16576 : w (∏ l ∈ m.support, y l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hy l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) h_step_16576

private lemma lt_of_number_field_finset_lem {k : Type} [Field k] [NumberField k] (S : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ c ∈ S, IsIntegral ℤ ((R : k) * c) := by
  classical
  have aux_sym_1276 : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨R, hR, hRS⟩ := ih
    obtain ⟨d, hd, hda⟩ := AuxNs2516.aux_lem_26279 (F := k) a
    refine ⟨d * R, Nat.mul_pos hd hR, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have e : ((d * R : ℕ) : k) * c = (R : k) * ((d : k) * c) := by push_cast; ring
      rw [e]
      exact (aux_sym_1276 R).mul hda
    · have e : ((d * R : ℕ) : k) * c = (d : k) * ((R : k) * c) := by push_cast; ring
      rw [e]
      exact (aux_sym_1276 d).mul (hRS c hc)

private lemma log_option_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (aux_sym_403 : F) (hf : aux_sym_403 ≠ 0) (g d : ι₀ → F) (hP : ∀ i, g i ≠ 0 → P i) (hg : ∀ i, w (g i) ≤ 1)
    (hgd : ∀ i, w (g i) ≤ w (d i)) (N : ℝ) (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w aux_sym_403) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim aux_sym_403 g)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / aux_sym_403)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => aux_sym_403) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w aux_sym_403 := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim aux_sym_403 g)) := (Set.finite_range _).bddAbove
  have hSM : w aux_sym_403 ≤ ⨆ j : Option ι₀, w (j.elim aux_sym_403 g) := le_ciSup hbdd none
  by_cases hc : ∃ i, w aux_sym_403 < w (g i)
  · obtain ⟨i, hi⟩ := hc
    have h_step_56129 : w (g i) ≤ ⨆ j : Option ι₀, w (j.elim aux_sym_403 g) := le_ciSup hbdd (some i)
    obtain ⟨j₀, aux_sym_1391⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim aux_sym_403 g))
    cases j₀ with
    | none =>
      change w aux_sym_403 = _ at aux_sym_1391
      exact absurd hi (not_lt.2 (h_step_56129.trans aux_sym_1391.ge))
    | some i₀ =>
      change w (g i₀) = _ at aux_sym_1391
      have h_step_52482 : 0 < ⨆ j : Option ι₀, w (j.elim aux_sym_403 g) := hS.trans (hi.trans_le h_step_56129)
      have h_step_33150 : (⨆ j : Option ι₀, w (j.elim aux_sym_403 g)) ≤ w (d i₀) := by rw [← aux_sym_1391]; exact hgd i₀
      have hg0 : g i₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at aux_sym_1391
        linarith
      have aux_sym_6653 : 0 < w (d i₀) := h_step_52482.trans_le h_step_33150
      have aux_sym_8036 : w aux_sym_403 ≠ 1 := by
        have h1 := hi.trans_le h_step_56129
        rw [← aux_sym_1391] at h1
        exact (h1.trans_le (hg i₀)).ne
      refine ⟨some ⟨i₀, hP i₀ hg0⟩, ?_⟩
      have hif : ∃ _ : Unit, w aux_sym_403 ≠ 1 := ⟨(), aux_sym_8036⟩
      simp only [Option.elim_some, hif, if_true, map_div₀]
      rw [Real.log_div aux_sym_6653.ne' hS.ne']
      have := Real.log_le_log h_step_52482 h_step_33150
      linarith
  · push_neg at hc
    have aux_sym_3059 : (⨆ j : Option ι₀, w (j.elim aux_sym_403 g)) ≤ w aux_sym_403 := ciSup_le fun j => by
      cases j with
      | none => exact le_rfl
      | some i => exact hc i
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false, sub_zero,
      zero_add, add_zero]
    rw [le_antisymm aux_sym_3059 hSM]
    linarith

open Classical in
private lemma ideal_log_ne_of_number_field_lem {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    aux_sym_5167.V.aux_sym_5267 j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [aux_sym_5167.V.aux_sym_5267]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra h_step_41654
  apply hw
  simp [hc w h_step_41654, hj, hu]

end AuxNs5698

open AuxNs5698 in
theorem aux_lem_23237 : AuxNs5698 := by
  classical
  intro h_step_6363 h_step_20231 k _ _ r ι ρ hρ ω K _ _ o ξ Φ aux_sym_2720 b hb h_step_29888 s hs h_step_3470
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  obtain ⟨h, hh⟩ := aux_lem_477 Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => derivationMvpolySumDef_2 (h i)
  have hδ : ∀ i y, aeval x (δ i y) = Φ.D i (aeval x y) := fun i y => aeval_eq_of_derivation_mvpoly_lem_3 (Φ.D i) (hh i) y
  obtain ⟨R, h_step_12408, hR⟩ := lt_of_number_field_finset_lem
    (Finset.univ.biUnion fun i => (δ i s).support.image fun m => (δ i s).coeff m)
  have h_step_44942 : ∀ i m, IsIntegral ℤ ((R : k) * (δ i s).coeff m) := by
    intro i m
    by_cases hm : m ∈ (δ i s).support
    · exact hR _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero]
      exact isIntegral_zero
  have h_step_52766 : (R : k) ≠ 0 := by exact_mod_cast h_step_12408.ne'
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => C (R : k) * δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), AuxNs2546 k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n := by
    intro L _ _ x' hx' h0
    refine intermediate_field_le_of_mvpoly_aeval_lem hρ Φ hb h_step_29888 hh hs h_step_3470 L x' hx' (h0 none) fun i => ?_
    have e := h0 (some i)
    simp only [τ, Option.elim_some, map_mul, aeval_C] at e
    exact (mul_eq_zero.1 e).resolve_left ((map_ne_zero (algebraMap k L)).2 h_step_52766)
  have h₁ := h_step_20231 k r ι ρ hρ ω K o ξ Φ aux_sym_2720 b hb h_step_29888 (Option (Fin Φ.n)) τ hcodim
  have h₂ := h_step_6363 k r ι ρ hρ ω K o ξ Φ {i : Fin Φ.n // Φ.D i f ≠ 0} (fun _ => f) Subtype.val fun β => β.2
  refine (h₁.add h₂).mono ({f, f⁻¹} ∪ (Finset.univ.image fun i => Φ.D i f) ∪ Finset.univ.image x) 0
    fun d => ⟨0, fun F _ _ _ z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hfA : f ∈ z.A := hz f (by simp)
  have h_step_44766 : f⁻¹ ∈ z.A := hz f⁻¹ (by simp)
  have hDA : ∀ i, Φ.D i f ∈ z.A := fun i => hz _ (by simp)
  have hxA : ∀ l, x l ∈ z.A := fun l => hz _ (by simp)
  have hfz : z.val f ≠ 0 := aux_lem_253 z hfA h_step_44766 hs
  have hRA : ((R : ℕ) : K) ∈ z.A := natCast_mem z.A R
  have hτ : ∀ i, aeval x (τ (some i)) = (R : K) * Φ.D i f := by
    intro i
    simp only [τ, Option.elim_some, map_mul, aeval_C, map_natCast, hδ, f]
  have hg : ∀ i, z.val (aeval x (τ (some i))) = (R : F) * z.val (Φ.D i f) := by
    intro i
    rw [hτ, aux_lem_585 z hRA (hDA i), aux_eq_lem_4]
  have hinv : z.val f⁻¹ = (z.val f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← aux_lem_585 z hfA h_step_44766, mul_inv_cancel₀ hs, aux_lem_319])
  have h_step_24935 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := by
    intro i
    rw [div_eq_mul_inv, aux_lem_585 z (hDA i) h_step_44766, hinv, div_eq_mul_inv]
  have key : ∀ w ∈ T, ∃ c : Option {i : Fin Φ.n // Φ.D i f ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (c.elim 1 fun β => z.val (Φ.D β.1 f / f))) -
            if ∃ _ : Unit, w (c.elim 1 fun _ => z.val f) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w hw
    have hP : ∀ i, z.val (aeval x (τ (some i))) ≠ 0 → Φ.D i f ≠ 0 := by
      intro i hgi hD
      apply hgi
      rw [hg, hD, aux_sym_290, mul_zero]
    have hg1 : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ 1 := by
      intro i
      rw [(aux_sym_10227 z hk hxA _).2]
      refine eval_le_of_number_field_place_lem w _ _ _ (fun m => ?_) fun l => hT w hw l
      simp only [τ, Option.elim_some, coeff_C_mul]
      refine AuxNs2516.aux_sym_5174 w ?_
      exact (h_step_44942 i m).map (z.φ.comp ((algebraMap k K).codRestrict z.A hk)).toIntAlgHom
    have hgd : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ w (z.val (Φ.D i f)) := by
      intro i
      rw [hg, map_mul]
      have hw1 : w (R : F) ≤ 1 := AuxNs2516.aux_sym_5174 w
        (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
      exact mul_le_of_le_one_left (apply_nonneg w _) hw1
    obtain ⟨c, hc⟩ := log_option_le_of_number_field_lem w (fun i => Φ.D i f ≠ 0) (z.val f) hfz
      (fun i => z.val (aeval x (τ (some i)))) (fun i => z.val (Φ.D i f)) hP hg1 hgd
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c, ?_⟩
    have e1 : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (aeval x (τ (some i)))) := by
      funext j
      cases j <;> rfl
    have e2 : (c.elim 1 fun β => z.val (Φ.D β.1 f / f)) = c.elim 1 fun β => z.val (Φ.D β.1 f) / z.val f := by
      cases c <;> simp [h_step_24935]
    rw [e1, e2]
    exact hc
  choose! c hc using key
  refine ⟨_, ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, fun w => if w ∈ T then c w else none, rfl⟩, le_rfl⟩, ?_⟩
  simp only [zero_mul, add_zero]
  rw [ht, ideal_log_ne_of_number_field_lem _ _ (by simp) (by simp) T _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w hw => by simpa only [hw, if_true] using hc w hw

end AuxNs3019.AuxNs3294
