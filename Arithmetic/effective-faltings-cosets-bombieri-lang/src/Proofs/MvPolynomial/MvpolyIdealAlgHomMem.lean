module

public import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal35

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956.AuxNs722

open MvPolynomial Encodable aux_sym_5167.V.aux_sym_7037

section h_step_33654

lemma mem_of_mvpoly_lem_102 {N : ℕ} (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

lemma list_eq_lem_16 {α β : Type} (p : β → α → Bool) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true) :
    ∃ aux_sym_7479 : List β, aux_sym_7479.length = l.length ∧ (aux_sym_7479.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨aux_sym_7479, hlen, aux_sym_3246⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: aux_sym_7479, by simp [hlen], by simp [hy, aux_sym_3246]⟩

variable (hL : mvpolyCoeffMultisetDef)
include hL

lemma list_sum_eq_lem_10 (p q : List AuxNs44) :
    mvpolyDef_34 (AuxNs44.aux_decl_262 p q) = (List.zipWith (fun r s => mvpolyDef_34 r * mvpolyDef_34 s) p q).sum := by
  induction p generalizing q with
  | nil => simp [AuxNs44.aux_decl_262, AuxNs44.val]
  | cons r p ih =>
    cases q with
    | nil => simp [AuxNs44.aux_decl_262, AuxNs44.val]
    | cons s q =>
      have := ih q
      simp only [AuxNs44.aux_decl_262] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, aux_eq_lem_1834 hL, aux_eq_lem_4656 hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma list_sum_eq_lem_5 {m : ℕ} (c d : Fin m → AuxNs44) :
    mvpolyDef_34 (AuxNs44.aux_decl_262 (List.ofFn c) (List.ofFn d)) = ∑ i, mvpolyDef_34 (c i) * mvpolyDef_34 (d i) := by
  rw [list_sum_eq_lem_10 hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma list_sum_lem {m : ℕ} (c : Fin m → AuxNs44) (q : List AuxNs44) (hq : q.length = m) :
    mvpolyDef_34 (AuxNs44.aux_decl_262 (List.ofFn c) q) =
      ∑ i : Fin m, mvpolyDef_34 (c i) * mvpolyDef_34 (q[(i : ℕ)]'(by omega)) := by
  rw [list_sum_eq_lem_10 hL]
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

lemma list_eq_of_aeval_lem {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : AuxNs44)
    (fr : List (AuxNs44 × AuxNs44))
    (hD : ∀ d : Fin fr.length, mvpolyDef_34 fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, mvpolyDef_34 fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (h_step_19052 : ∀ d : Fin fr.length, aeval ζ (mvpolyDef_34 fr[d].1) ≠ 0) (h_step_30850 : aeval ζ (mvpolyDef_34 W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (mvpolyDef_34 fr[d].1) * ζ (N + 1 + d) = aeval ζ (mvpolyDef_34 fr[d].2))
    (aux_sym_5181 : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → mvpolyDef_34 W ∣ f)
    (q : AuxNs44) (hq : mvpolyDef_34 q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (aux_sym_2439 : aeval ζ (mvpolyDef_34 q) = 0) :
    ∃ cert : AuxNs44 × List AuxNs44, cert.1.auxDef_159 N = true ∧
      ((cert.1.mul q).aux_sym_60 (AuxNs44.aux_decl_262 cert.2
        (AuxNs5049.equations (W, fr, [], [], []) N))).auxDef_130 = true := by
  classical
  obtain ⟨E, hE, h_step_2474, hmem⟩ := ideal_ne_zero_of_mvpoly_lem N fr.length ζ (mvpolyDef_34 W)
    (fun d => mvpolyDef_34 fr[d].1) (fun d => mvpolyDef_34 fr[d].2) hD hp h_step_19052 h_step_30850 hζ aux_sym_5181 _ hq aux_sym_2439
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨aux_sym_3392, h_step_7814, h_step_27485⟩ := eq_of_mvpoly_list_lem_3 hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => aux_lem_172 hL (c i)
  refine ⟨(aux_sym_3392, List.ofFn rc), ?_, ?_⟩
  · simp only [AuxNs44.auxDef_159, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨h_step_27485, ?_⟩
    have : ¬ aux_sym_3392.auxDef_130 = true := by
      rw [aux_iff_lem_2060 hL, h_step_7814]
      rintro rfl
      simp at h_step_2474
    simpa using this
  · rw [aux_iff_lem_2060 hL, aux_eq_lem_8878 hL, aux_eq_lem_4656 hL, sub_eq_zero, h_step_7814, ← hc]
    rw [list_sum_lem hL rc _ (by simp [AuxNs5049.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [AuxNs5049.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (AuxNs5049.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [AuxNs5049.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).aux_sym_60 fr[d].2 := by
        simp [AuxNs5049.equations]
      have hX : mvpolyDef_34 [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [AuxNs44.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, aux_eq_lem_8878 hL, aux_eq_lem_4656 hL, hX]

lemma aeval_eq_zero_of_list_lem_3 {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (h_step_13424 : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : AuxNs44, e.auxDef_159 a = true ∧ P.listDef_72 a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      mvpolyDef_34 (e.aux_sym_60 P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (mvpolyDef_34 (e.aux_sym_60 P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, aux_sym_1561⟩ := aux_lem_3018 (fun i : Fin a => ζ i) x
    (fun j => ζ ch[j]) hxz hcov
  set ι : Fin a ⊕ Fin ch.length → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => ch[j]
  have hι : ζ ∘ ι = Sum.elim (fun i : Fin a => ζ i) fun j => ζ ch[j] := by
    funext i
    rcases i with i | i <;> rfl
  have h_step_55220 : ∀ i ∈ (rename ι g).vars, i < a ∨ i ∈ ch := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename ι g hi)
    rcases k with k | k
    · exact Or.inl k.2
    · exact Or.inr (List.getElem_mem _)
  obtain ⟨re, aux_sym_8919, h_step_53947⟩ := eq_of_mvpoly_list_lem_3 hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨h_step_10668, h_step_29253, h_step_17088⟩ := aux_lem_172 hL (rename ι g)
  have h_step_11998 : aeval ζ (mvpolyDef_34 re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [aux_sym_8919, aeval_rename]
    rfl
  have h_step_11145 : aeval ζ (mvpolyDef_34 h_step_10668) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [h_step_29253, aeval_rename, hι, aux_sym_1561]
  have h_step_26873 : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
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
  refine ⟨re, h_step_10668, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [AuxNs44.auxDef_159, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨h_step_53947, ?_⟩
    have : ¬ re.auxDef_130 = true := by
      rw [aux_iff_lem_2060 hL]
      intro h0
      rw [h0, map_zero] at h_step_11998
      exact he₀ h_step_11998.symm
    simpa using this
  · simp only [AuxNs44.listDef_72, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine h_step_55220 i ((mem_vars_iff_mem_support i).2 ⟨_, h_step_17088 m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 h_step_26873) _ (h_step_17088 m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [aux_eq_lem_8878 hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [aux_sym_8919]
      exact supported_mono (Set.Iio_subset_Iio h_step_13424) (mem_of_mvpoly_lem_102 e₀)
    · rw [h_step_29253, mem_supported]
      intro i hi
      rcases h_step_55220 i hi with h | h
      · exact lt_of_lt_of_le h h_step_13424
      · exact (hch i h).2
  · rw [aux_eq_lem_8878 hL, map_sub, h_step_11998, h_step_11145, sub_self]

end h_step_33654

end aux_sym_5167.V.aux_sym_956.AuxNs722
