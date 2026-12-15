module

public import Proofs.ArtinGalois.PolynomialRingsNs210LawsMvpolyPoly154

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting.PolynomialRingsNs210

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm

section h_step_hyp_38116

lemma supp_mem_of_mvpoly_poly_lem_26 {N : ℕ} (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

lemma polynomial_rings_eq_of_abs_lem_6 {α β : Type} (p : β → α → Bool) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true) :
    ∃ artinGaloisDef_1116 : List β, artinGaloisDef_1116.length = l.length ∧ (artinGaloisDef_1116.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨artinGaloisDef_1116, hlen, core_arithmetic_eq_lem_7230⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: artinGaloisDef_1116, by simp [hlen], by simp [hy, core_arithmetic_eq_lem_7230]⟩

variable (hL : IsMvpolyPolyDerivIffPred)
include hL

lemma polynomial_rings_eq_lem_4510 (p q : List SearchProcedure) :
    mvpolyPolyDef_154 (SearchProcedure.sum_eq_lem_42 p q) = (List.zipWith (fun r s => mvpolyPolyDef_154 r * mvpolyPolyDef_154 s) p q).sum := by
  induction p generalizing q with
  | nil => simp [SearchProcedure.sum_eq_lem_42, SearchProcedure.val]
  | cons r p ih =>
    cases q with
    | nil => simp [SearchProcedure.sum_eq_lem_42, SearchProcedure.val]
    | cons s q =>
      have := ih q
      simp only [SearchProcedure.sum_eq_lem_42] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, artin_galois_eq_lem_1066 hL, deriv_eq_lem_276 hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma sum_eq_lem_730 {m : ℕ} (c d : Fin m → SearchProcedure) :
    mvpolyPolyDef_154 (SearchProcedure.sum_eq_lem_42 (List.ofFn c) (List.ofFn d)) = ∑ i, mvpolyPolyDef_154 (c i) * mvpolyPolyDef_154 (d i) := by
  rw [polynomial_rings_eq_lem_4510 hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma polynomial_rings_prop_of_sum_lem_34 {m : ℕ} (c : Fin m → SearchProcedure) (q : List SearchProcedure) (hq : q.length = m) :
    mvpolyPolyDef_154 (SearchProcedure.sum_eq_lem_42 (List.ofFn c) q) =
      ∑ i : Fin m, mvpolyPolyDef_154 (c i) * mvpolyPolyDef_154 (q[(i : ℕ)]'(by omega)) := by
  rw [polynomial_rings_eq_lem_4510 hL]
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    cases q with
    | nil => simp at hq
    | cons s q =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hq
      rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
        ih (fun i => c i.succ) q hq]
      rfl

lemma polynomial_rings_prop_of_supp_lem_2 {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : SearchProcedure)
    (fr : List (SearchProcedure × SearchProcedure))
    (hD : ∀ d : Fin fr.length, mvpolyPolyDef_154 fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, mvpolyPolyDef_154 fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (h_step_hyp_21540 : ∀ d : Fin fr.length, aeval ζ (mvpolyPolyDef_154 fr[d].1) ≠ 0) (h_prod_ne_zero_hyp_6 : aeval ζ (mvpolyPolyDef_154 W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (mvpolyPolyDef_154 fr[d].1) * ζ (N + 1 + d) = aeval ζ (mvpolyPolyDef_154 fr[d].2))
    (det_exists_lem_30 : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → mvpolyPolyDef_154 W ∣ f)
    (q : SearchProcedure) (hq : mvpolyPolyDef_154 q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (polynomial_rings_eq_lem_1442 : aeval ζ (mvpolyPolyDef_154 q) = 0) :
    ∃ cert : SearchProcedure × List SearchProcedure, cert.1.polynomialRingsDef_24 N = true ∧
      ((cert.1.mul q).core_arithmetic_prop_lem_12 (SearchProcedure.sum_eq_lem_42 cert.2
        (PolynomialRingsNs1712.equations (W, fr, [], [], []) N))).polynomialRingsDef_22 = true := by
  classical
  obtain ⟨E, hE, h_step_hyp_2872, hmem⟩ := artin_galois_exists_of_witt_mvpoly_lem N fr.length ζ (mvpolyPolyDef_154 W)
    (fun d => mvpolyPolyDef_154 fr[d].1) (fun d => mvpolyPolyDef_154 fr[d].2) hD hp h_step_hyp_21540 h_prod_ne_zero_hyp_6 hζ det_exists_lem_30 _ hq polynomial_rings_eq_lem_1442
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨prod_eq_lem_152, h_step_hyp_8888, h_step_hyp_31150⟩ := artin_galois_eq_of_mvpoly_poly_lem_318 hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => core_arithmetic_iff_lem_4 hL (c i)
  refine ⟨(prod_eq_lem_152, List.ofFn rc), ?_, ?_⟩
  · simp only [SearchProcedure.polynomialRingsDef_24, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨h_step_hyp_31150, ?_⟩
    have : ¬ prod_eq_lem_152.polynomialRingsDef_22 = true := by
      rw [mvpoly_poly_iff_lem_180 hL, h_step_hyp_8888]
      rintro rfl
      simp at h_step_hyp_2872
    simpa using this
  · rw [mvpoly_poly_iff_lem_180 hL, artin_galois_eq_lem_5564 hL, deriv_eq_lem_276 hL, sub_eq_zero, h_step_hyp_8888, ← hc]
    rw [polynomial_rings_prop_of_sum_lem_34 hL rc _ (by simp [PolynomialRingsNs1712.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [PolynomialRingsNs1712.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (PolynomialRingsNs1712.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [PolynomialRingsNs1712.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).core_arithmetic_prop_lem_12 fr[d].2 := by
        simp [PolynomialRingsNs1712.equations]
      have hX : mvpolyPolyDef_154 [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [SearchProcedure.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, artin_galois_eq_lem_5564 hL, deriv_eq_lem_276 hL, hX]

lemma supp_le_lem_48 {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (h_step_hyp_15194 : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : SearchProcedure, e.polynomialRingsDef_24 a = true ∧ P.IsAbsLtPred28 a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      mvpolyPolyDef_154 (e.core_arithmetic_prop_lem_12 P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (mvpolyPolyDef_154 (e.core_arithmetic_prop_lem_12 P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, IsSumExistsPred28⟩ := artin_galois_eq_of_deg_lem (fun i : Fin a => ζ i) x
    (fun j => ζ ch[j]) hxz hcov
  set ι : Fin a ⊕ Fin ch.length → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => ch[j]
  have hι : ζ ∘ ι = Sum.elim (fun i : Fin a => ζ i) fun j => ζ ch[j] := by
    funext i
    rcases i with i | i <;> rfl
  have h_mem_hyp_4294 : ∀ i ∈ (rename ι g).vars, i < a ∨ i ∈ ch := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename ι g hi)
    rcases k with k | k
    · exact Or.inl k.2
    · exact Or.inr (List.getElem_mem _)
  obtain ⟨re, core_arithmetic_eq_of_has_deriv_lem_2, h_step_hyp_60972⟩ := artin_galois_eq_of_mvpoly_poly_lem_318 hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨h_eq_hyp_1870, h_poly_hyp_56, h_step_hyp_19320⟩ := core_arithmetic_iff_lem_4 hL (rename ι g)
  have h_step_hyp_13598 : aeval ζ (mvpolyPolyDef_154 re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [core_arithmetic_eq_of_has_deriv_lem_2, aeval_rename]
    rfl
  have h_step_hyp_12616 : aeval ζ (mvpolyPolyDef_154 h_eq_hyp_1870) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [h_poly_hyp_56, aeval_rename, hι, IsSumExistsPred28]
  have h_mem_hyp_2074 : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
    have := Ideal.mem_map_of_mem (rename ι : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ) hg
    rw [Ideal.map_span] at this
    convert this using 2
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_and_eq_and, rename_X]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨re, h_eq_hyp_1870, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SearchProcedure.polynomialRingsDef_24, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨h_step_hyp_60972, ?_⟩
    have : ¬ re.polynomialRingsDef_22 = true := by
      rw [mvpoly_poly_iff_lem_180 hL]
      intro h0
      rw [h0, map_zero] at h_step_hyp_13598
      exact he₀ h_step_hyp_13598.symm
    simpa using this
  · simp only [SearchProcedure.IsAbsLtPred28, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine h_mem_hyp_4294 i ((mem_vars_iff_mem_support i).2 ⟨_, h_step_hyp_19320 m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 h_mem_hyp_2074) _ (h_step_hyp_19320 m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [artin_galois_eq_lem_5564 hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [core_arithmetic_eq_of_has_deriv_lem_2]
      exact supported_mono (Set.Iio_subset_Iio h_step_hyp_15194) (supp_mem_of_mvpoly_poly_lem_26 e₀)
    · rw [h_poly_hyp_56, mem_supported]
      intro i hi
      rcases h_mem_hyp_4294 i hi with h | h
      · exact lt_of_lt_of_le h h_step_hyp_15194
      · exact (hch i h).2
  · rw [artin_galois_eq_lem_5564 hL, map_sub, h_step_hyp_13598, h_step_hyp_12616, sub_self]

end h_step_hyp_38116

end Arithmetic2.V.SchemeSetting.PolynomialRingsNs210
