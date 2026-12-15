import Proofs.AbelianHeights.AbelianHeightsNs320ComplexAnalyticEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial Module CoreArithmeticNs3662 DynamicalSetting Parshin AbelianHeightsNs320 SearchHeights Encodable V.SchemeSetting
open scoped Classical

namespace PolynomialRingsNs268

theorem polynomial_rings_eq_lem_6616 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (le : b ≤ b') : PolynomialRingsNs194 b' R :=
  let ⟨E, v, l, h⟩ := h; ⟨E, v, l.trans le, h⟩

theorem mvpoly_poly_supp_eq_zero_lem_24 {V : Type} (q : Prop) (u : V) : linear_recurrence_exists_of_abs_lem (if q then 0 else X u : MvPolynomial V ℤ) ≤ 2 := by
  split_ifs
  · simp [linear_recurrence_exists_of_abs_lem]
  · simp [linear_recurrence_exists_of_abs_lem, support_X]

theorem polynomial_rings_eq_lem_3872 {k I ι : Type} [Zero k] [Finite I] [Finite ι] (g : k → ℝ) (h0 : g 0 = 0) (hg : ∀ c, 0 ≤ g c)
    (a : ι → k) (e : I → ι) (h : ∀ i ∉ Set.range e, a i = 0) : ⨆ i, g (a i) = ⨆ i, g (a (e i)) := by
  refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => hg _))
    (Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun i => g (a i)) (e i)) (Real.iSup_nonneg fun _ => hg _))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    exact le_ciSup (Finite.bddAbove_range fun i => g (a (e i))) i
  · rw [h i hi, h0]
    exact Real.iSup_nonneg fun _ => hg _

theorem polynomial_rings_eq_lem_1192 {L Ω I ι : Type} [Field L] [Field Ω] [Algebra L Ω] [Finite I] [Finite ι] (τ : Ω) (a : ι → Ω) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) : artinGaloisDef_58 L τ a = artinGaloisDef_58 L τ fun i => a (e i) :=
  congrArg integrable_integral_eq_of_tendsto_lem (funext fun b => congrArg Real.log
    (polynomial_rings_eq_lem_3872 (fun c => (b.1 c : ℝ)) (by simp) (fun _ => NNReal.coe_nonneg _) a e h))

theorem polynomial_rings_eq_lem_6308 (hP : WittSubspaceNs2.WittSubspaceNs188) {I ι : Type} [Finite I] [Finite ι] (a : ι → ArtinGaloisStruct462) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) {s : I → ArtinGaloisStruct462} (hs : ∀ i, a (e i) = s i) (h0 : s ≠ 0) : height_2 a = height_2 s := by
  obtain rfl : (fun i => a (e i)) = s := funext hs
  obtain ⟨E, _, _, _, T, hE⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 hP ι a
  have h1 := ((hP.sum E T ι a hE).1 fun z => h0 (by rw [z]; rfl)).2
  have h2 := ((hP.sum E T I _ fun i => hE (e i)).1 h0).2
  rw [show (fun v : AbsoluteValue ArtinGaloisStruct462 ℝ => Real.log (⨆ i, v (a i))) = fun v => Real.log (⨆ i, v (a (e i))) from
    funext fun v => congrArg Real.log (polynomial_rings_eq_lem_3872 v v.map_zero v.nonneg a e h), h2] at h1
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem polynomial_rings_ne_zero_lem_50 {k I : Type} [Zero k] {r : ℕ} (a : ℕ → k) (e : I → Fin r) (h : ∀ i ∉ Set.range e, a i = 0)
    (h0 : ∃ i < r, a i ≠ 0) : (fun i => a (e i)) ≠ 0 := by
  obtain ⟨i, hi, h0⟩ := h0
  intro z
  refine h0 (by_cases (p := ⟨i, hi⟩ ∈ Set.range e) (fun ⟨j, hj⟩ => ?_) (h ⟨i, hi⟩))
  have := congrFun z j
  rwa [hj] at this

variable {I J : Type} {r : ℕ} (combinatoricsGraphDef_556 : I → Fin r) (h_step_hyp_43616 : J → Fin r)

def abelian_heights_le_lem_14 : I ⊕ J → ℕ := Sum.elim (fun i => 2 * combinatoricsGraphDef_556 i) fun j => 2 * h_step_hyp_43616 j + 1

theorem abs_lt_lem_114 : ∀ v, abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616 v < 2 * r
  | .inl i => by have := (combinatoricsGraphDef_556 i).2; simp only [abelian_heights_le_lem_14, Sum.elim_inl]; omega
  | .inr i => by have := (h_step_hyp_43616 i).2; simp only [abelian_heights_le_lem_14, Sum.elim_inr]; omega

theorem inj_abs_eq_zero_lem (hI : combinatoricsGraphDef_556.Injective) (matrix_eq_zero_lem_168 : h_step_hyp_43616.Injective) : (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616).Injective := by
  rintro (i | i) (j | j) h <;> simp only [abelian_heights_le_lem_14, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hI (Fin.ext (by omega) : combinatoricsGraphDef_556 i = combinatoricsGraphDef_556 j)]
  · omega
  · omega
  · rw [matrix_eq_zero_lem_168 (Fin.ext (by omega) : h_step_hyp_43616 i = h_step_hyp_43616 j)]

theorem IsWittSubspaceLtPred2 {k : Type} [Zero k] {x : ℕ → k} (h : ∀ u < 2 * r, u ∉ Set.range (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616) → x u = 0) :
    (∀ i ∉ Set.range combinatoricsGraphDef_556, x (2 * i) = 0) ∧ ∀ i ∉ Set.range h_step_hyp_43616, x (2 * i + 1) = 0 := by
  refine ⟨fun i hi => h _ (by omega) ?_, fun i hi => h _ (by omega) ?_⟩ <;> rintro ⟨j | j, hj⟩ <;>
    simp only [abelian_heights_le_lem_14, Sum.elim_inl, Sum.elim_inr] at hj
  · exact hi ⟨j, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact hi ⟨j, Fin.ext (by omega)⟩

theorem tensorLiouvilleDef_16 {G : ℕ → ℕ} (hG : CardMvpolyPolyStruct G) {R : (I ⊕ J → ℂ) → Prop} {c : ℕ} (h : PolynomialRingsNs194 c R) : ∃ E : List SearchProcedure,
    encode E ≤ G (G (c + G 2 + (2 * r + 1)) + 2 * r) ∧ ∀ x, Proj E r x ↔ R (x ∘ abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616) ∧
      ∀ u < 2 * r, u ∉ Set.range (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616) → x u = 0 := by
  let e : I ⊕ J → Fin (2 * r) := fun v => ⟨_, abs_lt_lem_114 combinatoricsGraphDef_556 h_step_hyp_43616 v⟩
  have h1 := hG.all (Fin (2 * r)) (Option (Fin (2 * r))) (fun o y => o.elim (R (y ∘ e)) fun u =>
    aeval y (if u.1 ∈ Set.range (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616) then 0 else X u : MvPolynomial _ ℤ) = 0) (c + G 2 + (2 * r + 1))
    (by simp) fun o => by
      cases o with
      | none => exact polynomial_rings_eq_lem_6616 (h.core_arithmetic_eq_lem_22754 e) (by omega)
      | some u => exact polynomial_rings_eq_lem_6616 (hG.zero _ _ 2 (by convert mvpoly_poly_supp_eq_zero_lem_24 _ u)) (by omega)
  obtain ⟨E, le, hE⟩ := hG.order _ _ Fin.val _ (polynomial_rings_eq_lem_6616 h1 (Nat.le_add_right _ (2 * r))) fun v => by omega
  refine ⟨E, le, fun x => ?_⟩
  have e1 (y : ℕ → ℂ) : (fun i => if i < 2 * r then x i else y i) ∘ (Fin.val : Fin (2 * r) → ℕ) = x ∘ Fin.val :=
    funext fun i => ite_eq_left i.2
  simp only [Proj, ← hE, e1, exists_const, Option.forall, Option.elim]
  refine and_congr Iff.rfl ⟨fun h u hu hr => ?_, fun h u => ?_⟩
  · have := h ⟨u, hu⟩
    rwa [ite_eq_right hr, aeval_X] at this
  · split_ifs with hr
    · exact map_zero _
    · rw [aeval_X]
      exact h u u.2 hr

theorem mvpolyPolyDerivDef_2 (I : Type) [Finite I] {r : ℕ} (h : Nat.card I ≤ r) : ∃ e : I → Fin r, e.Injective :=
  ⟨Fin.castLE h ∘ Finite.equivFin I, (Fin.castLE_injective h).comp (Finite.equivFin I).injective⟩

end PolynomialRingsNs268

open PolynomialRingsNs268 in
theorem polynomial_rings_eq_lem_7064 : IsPolynomialRingsEqPred84 := by
  rintro hP ⟨G, tendstoDef_4, hG⟩ - - ⟨W, ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, hB⟩, hW⟩ - hS P _ I J _ _ R m h_eq_hyp_2504 h_step_hyp_39760 ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ tm
  have matrix_linear_le_lem_412 := ArtinGaloisNs2378.polynomial_rings_le_of_computable_lem artinGaloisDef_92
  obtain ⟨r, tr, hr⟩ : ∃ r : P → ℕ, ArtinGaloisNs2378 r ∧ ∀ π, r π = Nat.card (I π) + Nat.card (J π) :=
    ⟨_, h_eq_hyp_2504.2.add h_step_hyp_39760.2, fun _ => rfl⟩
  replace prod_eq_of_matrix_sum_lem : ArtinGaloisNs2378 (α := P) c := prod_eq_of_matrix_sum_lem
  have t2 := (ArtinGaloisNs2378.const 2).mul tr
  refine ⟨fun π => (B (G (G (c π + G 2 + (2 * r π + 1)) + 2 * r π) + r π + (m π + 1)) + 2).factorial,
    ((matrix_linear_le_lem_412.comp (((tendstoDef_4.comp ((tendstoDef_4.comp ((prod_eq_of_matrix_sum_lem.add (.const _)).add (t2.add (.const 1)))).add t2)).add tr).add
      (tm.add (.const 1)))).add (.const 2)).factorial_2.matrix_det_eq_lem_2, fun π hb σ s hs t ht' hR => ?_⟩
  obtain ⟨R', d, hR'⟩ := hc π
  have d' : PolynomialRingsNs194 (c π) (R π) := by
    rcases isEmpty_or_nonempty (I π) with h | h
    · exact absurd (Subsingleton.elim _ _) hs
    have := d.core_arithmetic_eq_lem_22754 (Sum.elim Empty.elim id : Empty ⊕ (I π ⊕ J π) → I π ⊕ J π)
    convert this using 2 with y
    exact hR' (⟨⟩, y) _ ⟨trivial, rfl⟩
  obtain ⟨combinatoricsGraphDef_556, hI⟩ := mvpolyPolyDerivDef_2 (I π) (r := r π) (by rw [hr]; omega)
  obtain ⟨h_step_hyp_43616, matrix_eq_zero_lem_168⟩ := mvpolyPolyDerivDef_2 (J π) (r := r π) (by rw [hr]; omega)
  obtain ⟨E, le, hE⟩ := tensorLiouvilleDef_16 combinatoricsGraphDef_556 h_step_hyp_43616 hG d'
  let y : ℕ → ArtinGaloisStruct462 := Function.extend (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616) (Sum.elim s t) 0
  have core_arithmetic_le_lem_1694 (v) : y (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616 v) = Sum.elim s t v := (inj_abs_eq_zero_lem combinatoricsGraphDef_556 h_step_hyp_43616 hI matrix_eq_zero_lem_168).extend_apply _ _ v
  have sumDef_200 (u) (h : u ∉ Set.range (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616)) : y u = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨p1, p2⟩ := IsWittSubspaceLtPred2 combinatoricsGraphDef_556 h_step_hyp_43616 fun u _ => sumDef_200 u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨j₀, prop_fld_236⟩ := Function.ne_iff.1 ht'
  have l1 : y (2 * combinatoricsGraphDef_556 i₀) ≠ 0 := fun h => hi₀ ((core_arithmetic_le_lem_1694 (.inl i₀)).symm.trans h)
  have sqrtNormIntegralDef : y (2 * h_step_hyp_43616 j₀ + 1) ≠ 0 := fun h => prop_fld_236 ((core_arithmetic_le_lem_1694 (.inr j₀)).symm.trans h)
  obtain ⟨n, hn⟩ := hW E (r π) (m π + 1) (fun L τ b x polynomialRingsDef_452 lx => by
      obtain ⟨hx, polynomial_rings_eq_lem_4492⟩ := (hE x).1 polynomialRingsDef_452
      obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := IsWittSubspaceLtPred2 combinatoricsGraphDef_556 h_step_hyp_43616 polynomial_rings_eq_lem_4492
      rw [polynomial_rings_eq_lem_1192 τ _ combinatoricsGraphDef_556 witt_subspace_eq_lem_336, polynomial_rings_eq_lem_1192 τ _ h_step_hyp_43616 core_arithmetic_exists_lem_182]
      refine hb L τ b _ (polynomial_rings_ne_zero_lem_50 (fun i => x (2 * i)) combinatoricsGraphDef_556 witt_subspace_eq_lem_336 lx.1) _ (polynomial_rings_ne_zero_lem_50 (fun i => x (2 * i + 1)) h_step_hyp_43616 core_arithmetic_exists_lem_182 lx.2) ?_
      convert hx using 1
      funext v
      cases v <;> rfl) (σ ∘ y)
    ((hE _).2 ⟨by rwa [Function.comp_assoc, show y ∘ abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616 = _ from funext core_arithmetic_le_lem_1694],
      fun u _ h => by rw [Function.comp, sumDef_200 u h, map_zero]⟩)
    ⟨⟨_, (combinatoricsGraphDef_556 i₀).2, (map_ne_zero σ).2 l1⟩, _, (h_step_hyp_43616 j₀).2, (map_ne_zero σ).2 sqrtNormIntegralDef⟩
  have key := hS σ _ _ _ _ y ⟨⟨_, (combinatoricsGraphDef_556 i₀).2, l1⟩, _, (h_step_hyp_43616 j₀).2, sqrtNormIntegralDef⟩ hn
  rw [polynomial_rings_eq_lem_6308 hP _ combinatoricsGraphDef_556 p1 (fun i => core_arithmetic_le_lem_1694 (.inl i)) hs, polynomial_rings_eq_lem_6308 hP _ h_step_hyp_43616 p2 (fun i => core_arithmetic_le_lem_1694 (.inr i)) ht'] at key
  have h1 := (hP.part.1 _ _ (Sum.elim s t) (fun i : Fin (2 * r π) => y i) fun u => by
    by_cases h : u.1 ∈ Set.range (abelian_heights_le_lem_14 combinatoricsGraphDef_556 h_step_hyp_43616)
    · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h
      exact .inr (.inr ⟨v, by rw [← core_arithmetic_eq_lem_15176, core_arithmetic_le_lem_1694]⟩)
    · exact .inl (sumDef_200 u h)).2
  refine key.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) ?_)
  exact Nat.cast_le.2 (Nat.factorial_le (Nat.add_le_add_right ((hB _).trans (coreArithmeticDef_2210 (by rw [artin_galois_eq_lem_2354]; omega))) 2))

end Arithmetic2.EffectiveForm
