import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (AuxNs4911)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def idealSubalgebraDef_3 (A : Subalgebra k K) (q : PrimeSpectrum A) : Subalgebra k K where
  carrier := subalgebraDef_22 A q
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

private lemma mem_of_subalgebra_lem_17 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ idealSubalgebraDef_3 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma lt_of_subalgebra_lem_4 {A : Subalgebra k K} {q : PrimeSpectrum A}
    (hq : q.asIdeal.IsMaximal) :
    ∃ O : ValuationSubring K, (∀ x ∈ A, x ∈ O) ∧ (∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1) ∧
      ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1 := by
  obtain ⟨O, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (q.asIdeal : Ideal A) hq.ne_top
  have hA : ∀ x ∈ A, x ∈ O := fun x hx => hle hx
  have hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff (A := O)).mp (hI ⟨r, hr, rfl⟩)
  refine ⟨O, hA, hlt, fun s hs => ?_⟩
  by_contra aux_sym_8036
  have h_step_13577 : O.valuation (s : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hA _ s.2)) aux_sym_8036
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hs
  have h1 : O.valuation ((y * s : A) : K) < 1 := by
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (hA _ y.2))) h_step_13577
  have h2 := Valuation.map_add_lt _ h1 (hlt i hi)
  rw [← Subalgebra.coe_add, hyi] at h2
  simp at h2

private def aux_sym_9952 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩))).trans (Fintype.equivFin ι).symm
  e.trans (Equiv.swap (e 0) i₀)

private lemma aux_eq_lem_13183 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : aux_sym_9952 i₀ 0 = i₀ := by
  simp [aux_sym_9952]

private def intermediateFieldCardDef {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K) (i₀ : ι) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun i => f i / f i₀) = ⊤) : AuxNs400 k K where
  M := Fintype.card ι - 1
  x j := f (aux_sym_9952 i₀ j) / f i₀
  x_zero := by simp [aux_eq_lem_13183, div_self (hf i₀)]
  x_ne j := div_ne_zero (hf _) (hf i₀)
  intermediate_field_fld_3 := by
    rw [← hgen]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(aux_sym_9952 i₀).symm i, by simp⟩

private lemma prod_eq_lem_152 {m : ℕ} (α : Fin m → K) (hα : ∀ s, α s ≠ 0) (s : Fin m) (t : K) :
    (∏ s', Function.update α s t s') / ∏ s', α s' = t / α s := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp
  · intro s' _ hs'
    rw [Function.update_of_ne hs', div_self (hα s')]
  · simp

private lemma mem_of_subalgebra_lem_13 {A : Subalgebra k K} {q : PrimeSpectrum A} {O : ValuationSubring K}
    (hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1)
    (hu : ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1) {t : K}
    (ht : t ∈ idealSubalgebraDef_3 A q) (ht' : t⁻¹ ∈ O) (h0 : t ≠ 0) : t⁻¹ ∈ idealSubalgebraDef_3 A q := by
  obtain ⟨s, hs, hst⟩ := ht
  have aux_sym_6589 : 1 ≤ O.valuation t := by
    have h1 : O.valuation t * O.valuation t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc (1 : _) = O.valuation t * O.valuation t⁻¹ := h1.symm
      _ ≤ O.valuation t := mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr ht')
  refine ⟨⟨(s : K) * t, hst⟩, fun hq => ?_, ?_⟩
  · have h := hlt _ hq
    simp only [map_mul, hu s hs, one_mul] at h
    exact absurd aux_sym_6589 (not_le.mpr h)
  · show (s : K) * t * t⁻¹ ∈ A
    rw [mul_inv_cancel_right₀ h0]
    exact s.2

theorem aux_lem_28794 : auxDef_11339 := by
  intro hG k K _ _ _ _ n P ⟨W⟩ aux_sym_6778 hP hdom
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
  have h_step_55858 : ∀ t ∈ V 3, (∃ j, P.w 2 j = t) ∨ ∃ j, P.w 3 j = t := fun t ht => by
    simp [V] at ht
    exact ht.2
  have h_step_51796 : ∀ t ∈ V 6, t = 1 ∨ ∃ j, P.w 4 j = t := fun t ht => by
    simp [V] at ht
    rcases ht with h | h
    exacts [.inl h, .inr h.2]
  have aux_sym_3975 : (1 : K) ∈ V 6 := by simp [V]
  have aux_sym_8036 : ∀ s, (V s).Nonempty := by
    intro s
    fin_cases s
    · exact ⟨W.x 0, by simp [V]⟩
    · obtain ⟨j, hj⟩ := hP 0; exact ⟨_, mem 0 1 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 1; exact ⟨_, mem 1 2 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 2; exact ⟨_, mem 2 3 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 3; exact ⟨_, mem 3 4 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 4; exact ⟨_, mem 4 5 (by simp) j hj⟩
    · exact ⟨1, aux_sym_3975⟩
  have h_step_28212 : ∀ α ∈ Fintype.piFinset V, ∀ s t, t ∈ V s → Function.update α s t ∈ Fintype.piFinset V := by
    intro α hα s t ht
    rw [Fintype.mem_piFinset] at hα ⊢
    intro s'
    rcases eq_or_ne s' s with rfl | h
    · simpa using ht
    · rw [Function.update_of_ne h]; exact hα s'
  have h_step_14838 : ∀ α ∈ Fintype.piFinset V, ∀ s, α s ≠ 0 := fun α hα s =>
    hV0 s _ (Fintype.mem_piFinset.mp hα s)
  let α₀ : Fin 7 → K := Function.update (fun s => (aux_sym_8036 s).choose) 0 1
  have hα₀ : α₀ ∈ Fintype.piFinset V :=
    h_step_28212 _ (Fintype.mem_piFinset.mpr fun s => (aux_sym_8036 s).choose_spec) 0 1 (by simpa [V] using ⟨0, W.x_zero⟩)
  let F : Fintype.piFinset V → K := fun α => ∏ s, α.1 s
  have hF : ∀ α, F α ≠ 0 := fun α => Finset.prod_ne_zero_iff.mpr fun s _ => h_step_14838 α.1 α.2 s
  have hgen : IntermediateField.adjoin k (Set.range fun α => F α / F ⟨α₀, hα₀⟩) = ⊤ := by
    rw [eq_top_iff, ← W.intermediate_field_fld_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨⟨Function.update α₀ 0 (W.x a), h_step_28212 _ hα₀ 0 _ (by simp [V])⟩, ?_⟩
    simp only [F]
    rw [prod_eq_lem_152 α₀ (h_step_14838 _ hα₀) 0 (W.x a)]
    simp [α₀]
  let Y₀ := intermediateFieldCardDef (k := k) F ⟨α₀, hα₀⟩ hF hgen
  let e := aux_sym_9952 (⟨α₀, hα₀⟩ : Fintype.piFinset V)
  have hx : ∀ j j', Y₀.x j / Y₀.x j' = F (e j) / F (e j') := fun j j' =>
    div_div_div_cancel_right₀ (hF _) _ _
  let aux_sym_2926 : Fintype.piFinset V → Prop := fun α => α.1 3 ∈ Finset.univ.image (P.w 3)
  let g : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun j => if aux_sym_2926 (e j) then X j else 0
  have hg : ∀ j, aeval Y₀.x (g j) = if aux_sym_2926 (e j) then Y₀.x j else 0 := by
    intro j; simp only [g]; split_ifs <;> simp
  have hhom : ∀ j, (g j).IsHomogeneous 1 := by
    intro j; simp only [g]; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have aux_sym_7917 : ∀ α (hα : α ∈ Fintype.piFinset V) j (hj : P.w 3 j ≠ 0),
      aux_sym_2926 (e (e.symm ⟨Function.update α 3 (P.w 3 j), h_step_28212 α hα 3 _ (mem 3 3 (by simp) j hj)⟩)) := by
    intro α hα j hj
    simp [aux_sym_2926]
  obtain ⟨h_step_8740, h_step_12317⟩ := hP 3
  obtain ⟨Y, hY⟩ := hG.aux_sym_5960 k K Y₀ n (Y₀.M + 1) 1 g aux_sym_6778 hhom
    ⟨e.symm ⟨_, h_step_28212 _ hα₀ 3 _ (mem 3 3 (by simp) h_step_8740 h_step_12317)⟩, by
      convert Y₀.x_ne (e.symm ⟨_, h_step_28212 _ hα₀ 3 _ (mem 3 3 (by simp) h_step_8740 h_step_12317)⟩) using 1
      exact (hg _).trans (ite_eq_left (aux_sym_7917 _ hα₀ h_step_8740 h_step_12317))⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, a, l, hz, h_step_26873, hgl, aux_sym_10764, h_step_7145⟩ := hb q hq
  let S := idealSubalgebraDef_3 (Y.aux_sym_7565 b) q
  let β : Fin 7 → K := (e b₀).1
  have hβ : ∀ s, β s ∈ V s := Fintype.mem_piFinset.mp (e b₀).2
  have h_step_22808 : ∀ s, β s ≠ 0 := h_step_14838 _ (e b₀).2
  have hsub : ∀ j, F (e j) / F (e b₀) ∈ S := fun j => by
    have h : Y₀.x j / Y₀.x b₀ ∈ S := mem_of_subalgebra_lem_17 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
    convert h using 1
    exact (hx j b₀).symm
  have h_step_32090 : ∀ s t, t ∈ V s → t / β s ∈ S := by
    intro s t ht
    have h := hsub (e.symm ⟨Function.update β s t, h_step_28212 β (e b₀).2 s t ht⟩)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β s t, _⟩ / F (e b₀) = t / β s from
      prod_eq_lem_152 β h_step_22808 s t] at h
  have aux_sym_9871 : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ c, c = β s → ∀ j, P.w i j / c ∈ S := by
    intro i s hi c hc j
    by_cases h : P.w i j = 0
    · rw [h, zero_div]; exact S.zero_mem
    · rw [hc]; exact h_step_32090 s _ (mem i s hi j h)
  obtain ⟨aux_sym_7167, hj1⟩ := back 0 1 (by simp) _ (hβ 1)
  obtain ⟨aux_sym_4350, hj2⟩ := back 1 2 (by simp) _ (hβ 2)
  obtain ⟨aux_sym_2187, h_step_27671⟩ := back 3 4 (by simp) _ (hβ 4)
  obtain ⟨aux_sym_3490, h_step_2231⟩ := back 4 5 (by simp) _ (hβ 5)
  have h_step_26305 : P.w 3 aux_sym_2187 ≠ 0 := h_step_27671 ▸ h_step_22808 4
  have h_step_18870 : P.w 4 (aux_sym_3490) ≠ 0 := h_step_2231 ▸ h_step_22808 5
  let m : K := ∏ i, z i ^ a i
  have hm : m ∈ S := Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i).1 _
  have h_step_49894 : ∀ j, aux_sym_2926 (e j) → F (e j) / F (e b₀) / m ∈ S := by
    intro j hj
    have e1 : aeval Y₀.x (g j) / Y₀.x b₀ ^ 1 / m = F (e j) / F (e b₀) / m :=
      congrArg (· / m) ((congrArg₂ (· / ·) ((hg j).trans (ite_eq_left hj)) (pow_one _)).trans (hx j b₀))
    exact (congrArg (fun x => x ∈ S) e1).mp (h_step_7145 j)
  have hD : P.w 3 aux_sym_2187 / β 3 / m ∈ S := by
    have h := h_step_49894 _ (aux_sym_7917 β (e b₀).2 aux_sym_2187 h_step_26305)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β 3 (P.w 3 aux_sym_2187), _⟩ / F (e b₀) = P.w 3 aux_sym_2187 / β 3 from
      prod_eq_lem_152 β h_step_22808 3 _] at h
  have hbl : aux_sym_2926 (e l) := by
    by_contra hn
    exact hgl ((hg l).trans (ite_eq_right hn))
  have hU : m / (P.w 3 aux_sym_2187 / β 3) ∈ S := by
    have h_step_46294 : m / (F (e l) / F (e b₀)) ∈ S := by
      have e1 : m / (aeval Y₀.x (g l) / Y₀.x b₀ ^ 1) = m / (F (e l) / F (e b₀)) :=
        congrArg (m / ·) ((congrArg₂ (· / ·) ((hg l).trans (ite_eq_left hbl)) (pow_one _)).trans (hx l b₀))
      exact (congrArg (fun x => x ∈ S) e1).mp aux_sym_10764
    let γ : Fin 7 → K := (e l).1
    have hγ : ∀ s, γ s ∈ V s := Fintype.mem_piFinset.mp (e l).2
    obtain ⟨j, hj⟩ : ∃ j, P.w 3 j = γ 3 := by simpa [aux_sym_2926] using hbl
    have hsplit : F (e l) / F (e b₀) = γ 3 / β 3 * ∏ s ∈ Finset.univ.erase 3, γ s / β s := by
      simp only [F]
      rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 3)]
    have hr : ∏ s ∈ Finset.univ.erase 3, γ s / β s ∈ S := Subalgebra.prod_mem _ fun s _ => h_step_32090 s _ (hγ s)
    have hr0 : ∏ s ∈ Finset.univ.erase 3, γ s / β s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => div_ne_zero (h_step_14838 _ (e l).2 s) (h_step_22808 s)
    have hj0 : P.w 3 j ≠ 0 := hj ▸ h_step_14838 _ (e l).2 3
    have hu := S.mul_mem (aux_sym_9871 3 4 (by simp) _ h_step_27671 j) hr
    have key : m / (P.w 3 aux_sym_2187 / β 3) =
        m / (F (e l) / F (e b₀)) * (P.w 3 j / P.w 3 aux_sym_2187 * ∏ s ∈ Finset.univ.erase 3, γ s / β s) := by
      rw [hsplit, ← hj]
      field_simp [h_step_22808 3]
    rw [key]
    exact S.mul_mem h_step_46294 hu
  obtain ⟨aux_sym_1247, aux_sym_5848, h_step_42355, aux_sym_8433, aux_sym_3777⟩ : ∃ aux_sym_1247, P.w 2 aux_sym_1247 ≠ 0 ∧ (∀ j, P.w 2 j / P.w 2 aux_sym_1247 ∈ S) ∧
      P.w 3 aux_sym_2187 / P.w 2 aux_sym_1247 / m ∈ S ∧ m / (P.w 3 aux_sym_2187 / P.w 2 aux_sym_1247) ∈ S := by
    by_cases hB : ∃ aux_sym_3336, P.w 3 aux_sym_3336 = β 3
    · obtain ⟨aux_sym_3336, hj0⟩ := hB
      obtain ⟨O, h_step_50526, h_step_28729, hOu⟩ := lt_of_subalgebra_lem_4 (A := Y.aux_sym_7565 b) hq
      have hk : ∀ c : k, algebraMap k K c ∈ O := fun c => h_step_50526 _ ((Y.aux_sym_7565 b).algebraMap_mem c)
      obtain ⟨aux_sym_1247, aux_sym_7560⟩ := hdom aux_sym_2187 O hk
      have aux_sym_5848 : P.w 2 aux_sym_1247 ≠ 0 := by
        intro h
        rw [h, map_zero] at aux_sym_7560
        exact h_step_26305 ((Valuation.zero_iff _).mp (le_antisymm aux_sym_7560 zero_le))
      have h_step_49435 : β 3 / P.w 3 aux_sym_2187 ∈ S := by
        rw [← hj0]; exact aux_sym_9871 3 4 (by simp) _ h_step_27671 aux_sym_3336
      have ht : P.w 2 aux_sym_1247 / P.w 3 aux_sym_2187 ∈ S := by
        have h := S.mul_mem (h_step_32090 3 _ (mem 2 3 (by simp) aux_sym_1247 aux_sym_5848)) h_step_49435
        rwa [show P.w 2 aux_sym_1247 / β 3 * (β 3 / P.w 3 aux_sym_2187) = P.w 2 aux_sym_1247 / P.w 3 aux_sym_2187 by field_simp [h_step_22808 3]] at h
      have ht' : (P.w 2 aux_sym_1247 / P.w 3 aux_sym_2187)⁻¹ ∈ O := by
        rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ aux_sym_7560 zero_le
      have hc : P.w 3 aux_sym_2187 / P.w 2 aux_sym_1247 ∈ S := by
        have h := mem_of_subalgebra_lem_13 h_step_28729 hOu ht ht' (div_ne_zero aux_sym_5848 h_step_26305)
        rwa [inv_div] at h
      have h_step_22576 : 1 / m ∈ S := by
        have h := h_step_49894 b₀ (Finset.mem_image.mpr ⟨aux_sym_3336, Finset.mem_univ _, hj0⟩)
        rwa [div_self (hF _)] at h
      refine ⟨aux_sym_1247, aux_sym_5848, fun j => ?_, ?_, ?_⟩
      · by_cases h : P.w 2 j = 0
        · rw [h, zero_div]; exact S.zero_mem
        · have h' := S.mul_mem (S.mul_mem (h_step_32090 3 _ (mem 2 3 (by simp) j h)) h_step_49435) hc
          rwa [show P.w 2 j / β 3 * (β 3 / P.w 3 aux_sym_2187) * (P.w 3 aux_sym_2187 / P.w 2 aux_sym_1247) = P.w 2 j / P.w 2 aux_sym_1247 by
            field_simp [h_step_22808 3]] at h'
      · rw [div_eq_mul_one_div (P.w 3 aux_sym_2187 / P.w 2 aux_sym_1247) m]
        exact S.mul_mem hc h_step_22576
      · rw [div_div_eq_mul_div, mul_div_assoc]
        exact S.mul_mem hm ht
    · obtain ⟨aux_sym_1247, aux_sym_7560⟩ := (h_step_55858 _ (hβ 3)).resolve_right hB
      refine ⟨aux_sym_1247, aux_sym_7560 ▸ h_step_22808 3, aux_sym_9871 2 3 (by simp) _ aux_sym_7560, ?_, ?_⟩
      · rw [aux_sym_7560]; exact hD
      · rw [aux_sym_7560]; exact hU
  refine ⟨z, a, ![aux_sym_7167, aux_sym_4350, aux_sym_1247, aux_sym_2187, aux_sym_3490], ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, h_step_26873, fun i => (hz i).2.2, ?_⟩, ?_⟩
  · have aux_sym_3898 : aux_sym_10411 (fun j : Fin (0 + 2) => (![0, 1] : Fin (0 + 2) → K) j / ![0, 1] 1) = -1 := by
      have h0 : (Finset.univ : Finset (Fin (0 + 2))).erase 0 = {1} := by ext j; fin_cases j <;> simp
      have h1 : (Finset.univ : Finset (Fin (0 + 2))).erase 1 = {0} := by ext j; fin_cases j <;> simp
      rw [aux_sym_10411, Fin.prod_univ_two, h0, h1]
      simp
    refine ⟨1, by simp, fun j => ?_, ?_, ?_⟩
    · show _ ∈ S
      fin_cases j
      · simp
      · simp
    · show _ ∈ S
      rw [aux_sym_3898]
      simp
    · show _ ∈ S
      rw [aux_sym_3898]
      simp
  · refine ⟨fun i => ?_, ?_, aux_sym_8433, aux_sym_3777⟩
    · fin_cases i
      · exact ⟨hj1 ▸ h_step_22808 1, aux_sym_9871 0 1 (by simp) _ hj1⟩
      · exact ⟨hj2 ▸ h_step_22808 2, aux_sym_9871 1 2 (by simp) _ hj2⟩
      · exact ⟨aux_sym_5848, h_step_42355⟩
      · exact ⟨h_step_26305, aux_sym_9871 3 4 (by simp) _ h_step_27671⟩
      · exact ⟨h_step_18870, aux_sym_9871 4 5 (by simp) _ h_step_2231⟩
    · show P.w 4 aux_sym_3490 ∈ S ∨ (P.w 4 aux_sym_3490)⁻¹ ∈ S
      rcases h_step_51796 _ (hβ 6) with aux_sym_10106 | ⟨p, hp⟩
      · left
        have h := h_step_32090 6 _ (mem 4 6 (by simp) aux_sym_3490 h_step_18870)
        rwa [aux_sym_10106, div_one] at h
      · right
        have h := S.mul_mem (h_step_32090 6 1 aux_sym_3975) (aux_sym_9871 4 5 (by simp) _ h_step_2231 p)
        rwa [hp, show 1 / β 6 * (β 6 / P.w 4 aux_sym_3490) = (P.w 4 aux_sym_3490)⁻¹ by field_simp [h_step_22808 6]] at h

end aux_sym_5167.aux_sym_7962.Cone
