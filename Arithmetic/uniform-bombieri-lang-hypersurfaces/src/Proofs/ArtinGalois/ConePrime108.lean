import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (Dominates)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def primeDef_108 (A : Subalgebra k K) (q : PrimeSpectrum A) : Subalgebra k K where
  carrier := IsIdealAbsPrimeExistsPred A q
  mul_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
    rw [e]
    exact A.mul_mem h h'
  add_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x + x') = (s' : K) * ((s : K) * x) + (s : K) * ((s' : K) * x') := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem s'.2 h) (A.mul_mem s.2 h')
  algebraMap_mem' r :=
    ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

private lemma artin_galois_mem_of_prime_lem_54 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ primeDef_108 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma ideal_val_eq_of_prime_lem_2 {A : Subalgebra k K} {q : PrimeSpectrum A}
    (hq : q.asIdeal.IsMaximal) :
    ∃ O : ValuationSubring K, (∀ x ∈ A, x ∈ O) ∧ (∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1) ∧
      ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1 := by
  obtain ⟨O, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (q.asIdeal : Ideal A) hq.ne_top
  have hA : ∀ x ∈ A, x ∈ O := fun x hx => hle hx
  have hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff (A := O)).mp (hI ⟨r, hr, rfl⟩)
  refine ⟨O, hA, hlt, fun s hs => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  have h_lt_hyp_516 : O.valuation (s : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hA _ s.2)) coeff_ne_zero_of_val_lem
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hs
  have h1 : O.valuation ((y * s : A) : K) < 1 := by
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (hA _ y.2))) h_lt_hyp_516
  have h2 := Valuation.map_add_lt _ h1 (hlt i hi)
  rw [← Subalgebra.coe_add, hyi] at h2
  simp at h2

private def cardDef_108 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩))).trans (Fintype.equivFin ι).symm
  e.trans (Equiv.swap (e 0) i₀)

private lemma artin_galois_ne_zero_lem_694 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : cardDef_108 i₀ 0 = i₀ := by
  simp [cardDef_108]

private def artinGaloisDef_508 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K) (i₀ : ι) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun i => f i / f i₀) = ⊤) : ArtinGaloisNs80 k K where
  M := Fintype.card ι - 1
  x j := f (cardDef_108 i₀ j) / f i₀
  x_zero := by simp [artin_galois_ne_zero_lem_694, div_self (hf i₀)]
  x_ne j := div_ne_zero (hf _) (hf i₀)
  adjoin_x := by
    rw [← hgen]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(cardDef_108 i₀).symm i, by simp⟩

private lemma prod_eq_lem_532 {m : ℕ} (α : Fin m → K) (hα : ∀ s, α s ≠ 0) (s : Fin m) (t : K) :
    (∏ s', Function.update α s t s') / ∏ s', α s' = t / α s := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp
  · intro s' _ hs'
    rw [Function.update_of_ne hs', div_self (hα s')]
  · simp

private lemma artin_galois_mem_of_ideal_prime_lem_14 {A : Subalgebra k K} {q : PrimeSpectrum A} {O : ValuationSubring K}
    (hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1)
    (hu : ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1) {t : K}
    (ht : t ∈ primeDef_108 A q) (ht' : t⁻¹ ∈ O) (h0 : t ≠ 0) : t⁻¹ ∈ primeDef_108 A q := by
  obtain ⟨s, hs, hst⟩ := ht
  have core_arithmetic_eq_lem_15176 : 1 ≤ O.valuation t := by
    have h1 : O.valuation t * O.valuation t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc (1 : _) = O.valuation t * O.valuation t⁻¹ := h1.symm
      _ ≤ O.valuation t := mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr ht')
  refine ⟨⟨(s : K) * t, hst⟩, fun hq => ?_, ?_⟩
  · have h := hlt _ hq
    simp only [map_mul, hu s hs, one_mul] at h
    exact absurd core_arithmetic_eq_lem_15176 (not_le.mpr h)
  · show (s : K) * t * t⁻¹ ∈ A
    rw [mul_inv_cancel_right₀ h0]
    exact s.2

theorem artin_galois_eq_lem_9122 : IsCoreArithmeticEqPred2412 := by
  intro hG k K _ _ _ _ n P ⟨W⟩ matrix_linear_mem_lem_1702 hP hdom
  classical
  let V : Fin 7 → Finset K := ![Finset.univ.image W.x, (Finset.univ.image (P.w 0)).erase 0,
    (Finset.univ.image (P.w 1)).erase 0, (Finset.univ.image (P.w 2) ∪ Finset.univ.image (P.w 3)).erase 0,
    (Finset.univ.image (P.w 3)).erase 0, (Finset.univ.image (P.w 4)).erase 0,
    insert 1 ((Finset.univ.image (P.w 4)).erase 0)]
  have hV0 : ∀ s, ∀ t ∈ V s, t ≠ 0 := by
    intro s t ht
    fin_cases s <;> simp [V] at ht
    · obtain ⟨a, rfl⟩ := ht; exact W.x_ne a
    all_goals first | exact ht.1 | (rcases ht with rfl | ht; exacts [one_ne_zero, ht.1])
  have mem : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ j, P.w i j ≠ 0 → P.w i j ∈ V s := by
    intro i s h j hj
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [V, hj]
  have back : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (3, 4), (4, 5)] →
      ∀ t ∈ V s, ∃ j, P.w i j = t := by
    intro i s h t ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V] at ht <;> exact ht.2
  have h_mem_hyp_4358 : ∀ t ∈ V 3, (∃ j, P.w 2 j = t) ∨ ∃ j, P.w 3 j = t := fun t ht => by
    simp [V] at ht
    exact ht.2
  have h_mem_hyp_4024 : ∀ t ∈ V 6, t = 1 ∨ ∃ j, P.w 4 j = t := fun t ht => by
    simp [V] at ht
    rcases ht with h | h
    exacts [.inl h, .inr h.2]
  have abelianHeightsDef_340 : (1 : K) ∈ V 6 := by simp [V]
  have coeff_ne_zero_of_val_lem : ∀ s, (V s).Nonempty := by
    intro s
    fin_cases s
    · exact ⟨W.x 0, by simp [V]⟩
    · obtain ⟨j, hj⟩ := hP 0; exact ⟨_, mem 0 1 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 1; exact ⟨_, mem 1 2 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 2; exact ⟨_, mem 2 3 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 3; exact ⟨_, mem 3 4 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 4; exact ⟨_, mem 4 5 (by simp) j hj⟩
    · exact ⟨1, abelianHeightsDef_340⟩
  have h_det_eq_hyp_6 : ∀ α ∈ Fintype.piFinset V, ∀ s t, t ∈ V s → Function.update α s t ∈ Fintype.piFinset V := by
    intro α hα s t ht
    rw [Fintype.mem_piFinset] at hα ⊢
    intro s'
    rcases eq_or_ne s' s with rfl | h
    · simpa using ht
    · rw [Function.update_of_ne h]; exact hα s'
  have h_submodule_mem_hyp_26 : ∀ α ∈ Fintype.piFinset V, ∀ s, α s ≠ 0 := fun α hα s =>
    hV0 s _ (Fintype.mem_piFinset.mp hα s)
  let α₀ : Fin 7 → K := Function.update (fun s => (coeff_ne_zero_of_val_lem s).choose) 0 1
  have hα₀ : α₀ ∈ Fintype.piFinset V :=
    h_det_eq_hyp_6 _ (Fintype.mem_piFinset.mpr fun s => (coeff_ne_zero_of_val_lem s).choose_spec) 0 1 (by simpa [V] using ⟨0, W.x_zero⟩)
  let F : Fintype.piFinset V → K := fun α => ∏ s, α.1 s
  have hF : ∀ α, F α ≠ 0 := fun α => Finset.prod_ne_zero_iff.mpr fun s _ => h_submodule_mem_hyp_26 α.1 α.2 s
  have hgen : IntermediateField.adjoin k (Set.range fun α => F α / F ⟨α₀, hα₀⟩) = ⊤ := by
    rw [eq_top_iff, ← W.adjoin_x, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨⟨Function.update α₀ 0 (W.x a), h_det_eq_hyp_6 _ hα₀ 0 _ (by simp [V])⟩, ?_⟩
    simp only [F]
    rw [prod_eq_lem_532 α₀ (h_submodule_mem_hyp_26 _ hα₀) 0 (W.x a)]
    simp [α₀]
  let Y₀ := artinGaloisDef_508 (k := k) F ⟨α₀, hα₀⟩ hF hgen
  let e := cardDef_108 (⟨α₀, hα₀⟩ : Fintype.piFinset V)
  have hx : ∀ j j', Y₀.x j / Y₀.x j' = F (e j) / F (e j') := fun j j' =>
    div_div_div_cancel_right₀ (hF _) _ _
  let IsMvpolyPolyCardExistsPred10 : Fintype.piFinset V → Prop := fun α => α.1 3 ∈ Finset.univ.image (P.w 3)
  let g : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun j => if IsMvpolyPolyCardExistsPred10 (e j) then X j else 0
  have hg : ∀ j, aeval Y₀.x (g j) = if IsMvpolyPolyCardExistsPred10 (e j) then Y₀.x j else 0 := by
    intro j; simp only [g]; split_ifs <;> simp
  have hhom : ∀ j, (g j).IsHomogeneous 1 := by
    intro j; simp only [g]; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ α (hα : α ∈ Fintype.piFinset V) j (hj : P.w 3 j ≠ 0),
      IsMvpolyPolyCardExistsPred10 (e (e.symm ⟨Function.update α 3 (P.w 3 j), h_det_eq_hyp_6 α hα 3 _ (mem 3 3 (by simp) j hj)⟩)) := by
    intro α hα j hj
    simp [IsMvpolyPolyCardExistsPred10]
  obtain ⟨h_step_hyp_9928, h_log_le_hyp_236⟩ := hP 3
  obtain ⟨Y, hY⟩ := hG.val_fld_3556 k K Y₀ n (Y₀.M + 1) 1 g matrix_linear_mem_lem_1702 hhom
    ⟨e.symm ⟨_, h_det_eq_hyp_6 _ hα₀ 3 _ (mem 3 3 (by simp) h_step_hyp_9928 h_log_le_hyp_236)⟩, by
      convert Y₀.x_ne (e.symm ⟨_, h_det_eq_hyp_6 _ hα₀ 3 _ (mem 3 3 (by simp) h_step_hyp_9928 h_log_le_hyp_236)⟩) using 1
      exact (hg _).trans (ite_eq_left (supp_coeff_le_of_mvpoly_poly_lem_80 _ hα₀ h_step_hyp_9928 h_log_le_hyp_236))⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, a, l, hz, h_mem_hyp_2074, hgl, mvpoly_poly_ideal_exists_lem_42, h_step_hyp_8128⟩ := hb q hq
  let S := primeDef_108 (Y.artin_galois_eq_lem_7100 b) q
  let β : Fin 7 → K := (e b₀).1
  have hβ : ∀ s, β s ∈ V s := Fintype.mem_piFinset.mp (e b₀).2
  have h_ne_zero_hyp_798 : ∀ s, β s ≠ 0 := h_submodule_mem_hyp_26 _ (e b₀).2
  have hsub : ∀ j, F (e j) / F (e b₀) ∈ S := fun j => by
    have h : Y₀.x j / Y₀.x b₀ ∈ S := artin_galois_mem_of_prime_lem_54 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
    convert h using 1
    exact (hx j b₀).symm
  have h_eq_hyp_5580 : ∀ s t, t ∈ V s → t / β s ∈ S := by
    intro s t ht
    have h := hsub (e.symm ⟨Function.update β s t, h_det_eq_hyp_6 β (e b₀).2 s t ht⟩)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β s t, _⟩ / F (e b₀) = t / β s from
      prod_eq_lem_532 β h_ne_zero_hyp_798 s t] at h
  have sumDef_588 : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ c, c = β s → ∀ j, P.w i j / c ∈ S := by
    intro i s hi c hc j
    by_cases h : P.w i j = 0
    · rw [h, zero_div]; exact S.zero_mem
    · rw [hc]; exact h_eq_hyp_5580 s _ (mem i s hi j h)
  obtain ⟨mvpolyPolyDef_950, hj1⟩ := back 0 1 (by simp) _ (hβ 1)
  obtain ⟨core_arithmetic_eq_lem_9840, hj2⟩ := back 1 2 (by simp) _ (hβ 2)
  obtain ⟨core_arithmetic_le_lem_1308, h_log_le_hyp_540⟩ := back 3 4 (by simp) _ (hβ 4)
  obtain ⟨core_arithmetic_le_lem_2090, h_lt_hyp_74⟩ := back 4 5 (by simp) _ (hβ 5)
  have h_le_hyp_7358 : P.w 3 core_arithmetic_le_lem_1308 ≠ 0 := h_log_le_hyp_540 ▸ h_ne_zero_hyp_798 4
  have h_step_hyp_21354 : P.w 4 (core_arithmetic_le_lem_2090) ≠ 0 := h_lt_hyp_74 ▸ h_ne_zero_hyp_798 5
  let m : K := ∏ i, z i ^ a i
  have hm : m ∈ S := Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i).1 _
  have h_step_hyp_56380 : ∀ j, IsMvpolyPolyCardExistsPred10 (e j) → F (e j) / F (e b₀) / m ∈ S := by
    intro j hj
    have e1 : aeval Y₀.x (g j) / Y₀.x b₀ ^ 1 / m = F (e j) / F (e b₀) / m :=
      congrArg (· / m) ((congrArg₂ (· / ·) ((hg j).trans (ite_eq_left hj)) (pow_one _)).trans (hx j b₀))
    exact (congrArg (fun x => x ∈ S) e1).mp (h_step_hyp_8128 j)
  have hD : P.w 3 core_arithmetic_le_lem_1308 / β 3 / m ∈ S := by
    have h := h_step_hyp_56380 _ (supp_coeff_le_of_mvpoly_poly_lem_80 β (e b₀).2 core_arithmetic_le_lem_1308 h_le_hyp_7358)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β 3 (P.w 3 core_arithmetic_le_lem_1308), _⟩ / F (e b₀) = P.w 3 core_arithmetic_le_lem_1308 / β 3 from
      prod_eq_lem_532 β h_ne_zero_hyp_798 3 _] at h
  have hbl : IsMvpolyPolyCardExistsPred10 (e l) := by
    by_contra hn
    exact hgl ((hg l).trans (ite_eq_right hn))
  have hU : m / (P.w 3 core_arithmetic_le_lem_1308 / β 3) ∈ S := by
    have h_eq_hyp_8056 : m / (F (e l) / F (e b₀)) ∈ S := by
      have e1 : m / (aeval Y₀.x (g l) / Y₀.x b₀ ^ 1) = m / (F (e l) / F (e b₀)) :=
        congrArg (m / ·) ((congrArg₂ (· / ·) ((hg l).trans (ite_eq_left hbl)) (pow_one _)).trans (hx l b₀))
      exact (congrArg (fun x => x ∈ S) e1).mp mvpoly_poly_ideal_exists_lem_42
    let γ : Fin 7 → K := (e l).1
    have hγ : ∀ s, γ s ∈ V s := Fintype.mem_piFinset.mp (e l).2
    obtain ⟨j, hj⟩ : ∃ j, P.w 3 j = γ 3 := by simpa [IsMvpolyPolyCardExistsPred10] using hbl
    have hsplit : F (e l) / F (e b₀) = γ 3 / β 3 * ∏ s ∈ Finset.univ.erase 3, γ s / β s := by
      simp only [F]
      rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 3)]
    have hr : ∏ s ∈ Finset.univ.erase 3, γ s / β s ∈ S := Subalgebra.prod_mem _ fun s _ => h_eq_hyp_5580 s _ (hγ s)
    have hr0 : ∏ s ∈ Finset.univ.erase 3, γ s / β s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => div_ne_zero (h_submodule_mem_hyp_26 _ (e l).2 s) (h_ne_zero_hyp_798 s)
    have hj0 : P.w 3 j ≠ 0 := hj ▸ h_submodule_mem_hyp_26 _ (e l).2 3
    have hu := S.mul_mem (sumDef_588 3 4 (by simp) _ h_log_le_hyp_540 j) hr
    have key : m / (P.w 3 core_arithmetic_le_lem_1308 / β 3) =
        m / (F (e l) / F (e b₀)) * (P.w 3 j / P.w 3 core_arithmetic_le_lem_1308 * ∏ s ∈ Finset.univ.erase 3, γ s / β s) := by
      rw [hsplit, ← hj]
      field_simp [h_ne_zero_hyp_798 3]
    rw [key]
    exact S.mul_mem h_eq_hyp_8056 hu
  obtain ⟨sqrtNormIntegralDef, core_arithmetic_exists_lem_718, h_step_hyp_47878, val_fld_5152, polynomial_rings_le_lem_644⟩ : ∃ sqrtNormIntegralDef, P.w 2 sqrtNormIntegralDef ≠ 0 ∧ (∀ j, P.w 2 j / P.w 2 sqrtNormIntegralDef ∈ S) ∧
      P.w 3 core_arithmetic_le_lem_1308 / P.w 2 sqrtNormIntegralDef / m ∈ S ∧ m / (P.w 3 core_arithmetic_le_lem_1308 / P.w 2 sqrtNormIntegralDef) ∈ S := by
    by_cases hB : ∃ ideal_zmod_eventually_lem, P.w 3 ideal_zmod_eventually_lem = β 3
    · obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := hB
      obtain ⟨O, h_step_hyp_57086, h_step_hyp_32604, hOu⟩ := ideal_val_eq_of_prime_lem_2 (A := Y.artin_galois_eq_lem_7100 b) hq
      have hk : ∀ c : k, algebraMap k K c ∈ O := fun c => h_step_hyp_57086 _ ((Y.artin_galois_eq_lem_7100 b).algebraMap_mem c)
      obtain ⟨sqrtNormIntegralDef, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := hdom core_arithmetic_le_lem_1308 O hk
      have core_arithmetic_exists_lem_718 : P.w 2 sqrtNormIntegralDef ≠ 0 := by
        intro h
        rw [h, map_zero] at polynomial_rings_mem_of_mvpoly_poly_lem_170
        exact h_le_hyp_7358 ((Valuation.zero_iff _).mp (le_antisymm polynomial_rings_mem_of_mvpoly_poly_lem_170 zero_le))
      have h_le_hyp_13660 : β 3 / P.w 3 core_arithmetic_le_lem_1308 ∈ S := by
        rw [← hj0]; exact sumDef_588 3 4 (by simp) _ h_log_le_hyp_540 ideal_zmod_eventually_lem
      have ht : P.w 2 sqrtNormIntegralDef / P.w 3 core_arithmetic_le_lem_1308 ∈ S := by
        have h := S.mul_mem (h_eq_hyp_5580 3 _ (mem 2 3 (by simp) sqrtNormIntegralDef core_arithmetic_exists_lem_718)) h_le_hyp_13660
        rwa [show P.w 2 sqrtNormIntegralDef / β 3 * (β 3 / P.w 3 core_arithmetic_le_lem_1308) = P.w 2 sqrtNormIntegralDef / P.w 3 core_arithmetic_le_lem_1308 by field_simp [h_ne_zero_hyp_798 3]] at h
      have ht' : (P.w 2 sqrtNormIntegralDef / P.w 3 core_arithmetic_le_lem_1308)⁻¹ ∈ O := by
        rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ polynomial_rings_mem_of_mvpoly_poly_lem_170 zero_le
      have hc : P.w 3 core_arithmetic_le_lem_1308 / P.w 2 sqrtNormIntegralDef ∈ S := by
        have h := artin_galois_mem_of_ideal_prime_lem_14 h_step_hyp_32604 hOu ht ht' (div_ne_zero core_arithmetic_exists_lem_718 h_le_hyp_7358)
        rwa [inv_div] at h
      have h_eq_hyp_3992 : 1 / m ∈ S := by
        have h := h_step_hyp_56380 b₀ (Finset.mem_image.mpr ⟨ideal_zmod_eventually_lem, Finset.mem_univ _, hj0⟩)
        rwa [div_self (hF _)] at h
      refine ⟨sqrtNormIntegralDef, core_arithmetic_exists_lem_718, fun j => ?_, ?_, ?_⟩
      · by_cases h : P.w 2 j = 0
        · rw [h, zero_div]; exact S.zero_mem
        · have h' := S.mul_mem (S.mul_mem (h_eq_hyp_5580 3 _ (mem 2 3 (by simp) j h)) h_le_hyp_13660) hc
          rwa [show P.w 2 j / β 3 * (β 3 / P.w 3 core_arithmetic_le_lem_1308) * (P.w 3 core_arithmetic_le_lem_1308 / P.w 2 sqrtNormIntegralDef) = P.w 2 j / P.w 2 sqrtNormIntegralDef by
            field_simp [h_ne_zero_hyp_798 3]] at h'
      · rw [div_eq_mul_one_div (P.w 3 core_arithmetic_le_lem_1308 / P.w 2 sqrtNormIntegralDef) m]
        exact S.mul_mem hc h_eq_hyp_3992
      · rw [div_div_eq_mul_div, mul_div_assoc]
        exact S.mul_mem hm ht
    · obtain ⟨sqrtNormIntegralDef, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := (h_mem_hyp_4358 _ (hβ 3)).resolve_right hB
      refine ⟨sqrtNormIntegralDef, polynomial_rings_mem_of_mvpoly_poly_lem_170 ▸ h_ne_zero_hyp_798 3, sumDef_588 2 3 (by simp) _ polynomial_rings_mem_of_mvpoly_poly_lem_170, ?_, ?_⟩
      · rw [polynomial_rings_mem_of_mvpoly_poly_lem_170]; exact hD
      · rw [polynomial_rings_mem_of_mvpoly_poly_lem_170]; exact hU
  refine ⟨z, a, ![mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090], ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, h_mem_hyp_2074, fun i => (hz i).2.2, ?_⟩, ?_⟩
  · have val_fld_2332 : abelian_heights_eq_lem_3072 (fun j : Fin (0 + 2) => (![0, 1] : Fin (0 + 2) → K) j / ![0, 1] 1) = -1 := by
      have h0 : (Finset.univ : Finset (Fin (0 + 2))).erase 0 = {1} := by ext j; fin_cases j <;> simp
      have h1 : (Finset.univ : Finset (Fin (0 + 2))).erase 1 = {0} := by ext j; fin_cases j <;> simp
      rw [abelian_heights_eq_lem_3072, Fin.prod_univ_two, h0, h1]
      simp
    refine ⟨1, by simp, fun j => ?_, ?_, ?_⟩
    · show _ ∈ S
      fin_cases j
      · simp
      · simp
    · show _ ∈ S
      rw [val_fld_2332]
      simp
    · show _ ∈ S
      rw [val_fld_2332]
      simp
  · refine ⟨fun i => ?_, ?_, val_fld_5152, polynomial_rings_le_lem_644⟩
    · fin_cases i
      · exact ⟨hj1 ▸ h_ne_zero_hyp_798 1, sumDef_588 0 1 (by simp) _ hj1⟩
      · exact ⟨hj2 ▸ h_ne_zero_hyp_798 2, sumDef_588 1 2 (by simp) _ hj2⟩
      · exact ⟨core_arithmetic_exists_lem_718, h_step_hyp_47878⟩
      · exact ⟨h_le_hyp_7358, sumDef_588 3 4 (by simp) _ h_log_le_hyp_540⟩
      · exact ⟨h_step_hyp_21354, sumDef_588 4 5 (by simp) _ h_lt_hyp_74⟩
    · show P.w 4 core_arithmetic_le_lem_2090 ∈ S ∨ (P.w 4 core_arithmetic_le_lem_2090)⁻¹ ∈ S
      rcases h_mem_hyp_4024 _ (hβ 6) with core_arithmetic_eq_lem_23628 | ⟨p, hp⟩
      · left
        have h := h_eq_hyp_5580 6 _ (mem 4 6 (by simp) core_arithmetic_le_lem_2090 h_step_hyp_21354)
        rwa [core_arithmetic_eq_lem_23628, div_one] at h
      · right
        have h := S.mul_mem (h_eq_hyp_5580 6 1 abelianHeightsDef_340) (sumDef_588 4 5 (by simp) _ h_lt_hyp_74 p)
        rwa [hp, show 1 / β 6 * (β 6 / P.w 4 core_arithmetic_le_lem_2090) = (P.w 4 core_arithmetic_le_lem_2090)⁻¹ by field_simp [h_ne_zero_hyp_798 6]] at h

end Arithmetic2.MilnorWood.Cone
