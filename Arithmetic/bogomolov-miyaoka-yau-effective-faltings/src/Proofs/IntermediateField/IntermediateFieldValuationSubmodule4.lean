import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279 aux_sym_5167.V.aux_sym_956
open AuxNs5459 (AuxNs4911)

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem aux_lem_7781 {κ : Type} {g : κ → K} {f : K} (h : AuxNs4911 k g f) (c : K) :
    AuxNs4911 k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem of_submodule_lem_25 {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (aux_sym_6589 : ∀ i, AuxNs4911 k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : AuxNs4911 k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := aux_sym_6589 i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem eq_of_submodule_lem_30 {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    aux_sym_6290 k (Fin.append ζ w) t = aux_sym_6290 k w t := by
  unfold aux_sym_6290
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

private theorem le_of_subalgebra_lem_3 (A : Subalgebra k K) (s : K) : A ≤ aux_decl_45 A s :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private theorem aux_mem_lem_1120 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ aux_decl_45 A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem le_of_subalgebra_lem_6 {A : Subalgebra k K} {s t : K} (ht : t ∈ A) (aux_sym_9449 : t ≠ 0) :
    aux_decl_45 A s ≤ aux_decl_45 A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · have hinv : s⁻¹ = t * (s * t)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ aux_sym_9449, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact Subalgebra.mul_mem _ (le_of_subalgebra_lem_3 A _ ht) (aux_mem_lem_1120 A _)
  · exact le_of_subalgebra_lem_3 A _ hx

private theorem eq_of_subalgebra_lem_9 {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (ht : t ∈ A) (hs0 : s ≠ 0)
    (aux_sym_9449 : t ≠ 0) : aux_decl_45 (aux_decl_45 A s) t = aux_decl_45 A (s * t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [mul_comm]
      exact le_of_subalgebra_lem_6 hs hs0 (aux_mem_lem_1120 A t)
    · exact le_of_subalgebra_lem_6 ht aux_sym_9449 hx
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, mul_inv]
      exact Subalgebra.mul_mem _ (le_of_subalgebra_lem_3 _ _ (aux_mem_lem_1120 A s)) (aux_mem_lem_1120 _ t)
    · exact le_of_subalgebra_lem_3 _ _ (le_of_subalgebra_lem_3 A s hx)

private theorem aux_ne_zero_lem_38 {A : Subalgebra k K} (q : PrimeSpectrum A) {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 := fun h =>
  ht (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private theorem mem_of_subalgebra_lem_27 {A : Subalgebra k K} (q : PrimeSpectrum A) {ι : Type}
    [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ subalgebraDef_22 A q) :
    ∃ t : A, t ∉ q.asIdeal ∧ ∀ i, f i ∈ aux_decl_45 A t := by
  classical
  choose s hs aux_sym_9274 using hf
  have aux_sym_8200 : ∏ i, s i ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hs i hi
  refine ⟨∏ i, s i, aux_sym_8200, fun i => ?_⟩
  have hA : ((∏ j, s j : A) : K) * f i ∈ A := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), MulMemClass.coe_mul,
      mul_comm ((s i : A) : K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subtype.mem _) (aux_sym_9274 i)
  have aux_sym_8036 := aux_ne_zero_lem_38 q aux_sym_8200
  have hfi : f i = ((∏ j, s j : A) : K) * f i * ((∏ j, s j : A) : K)⁻¹ := by
    field_simp
  rw [hfi]
  exact Subalgebra.mul_mem _ (le_of_subalgebra_lem_3 A _ hA) (aux_mem_lem_1120 A _)

private theorem AuxNs28.AuxNs2198.mono {P : AuxNs28 K} {S T : Set K} (hST : S ⊆ T) {n : ℕ}
    {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len} (h : P.AuxNs2198 S z a l) :
    P.AuxNs2198 T z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => ⟨(h1 i).1, fun j => hST ((h1 i).2 j)⟩, h2.imp (fun h => hST h) (fun h => hST h),
    hST h3, hST h4⟩

private theorem AuxNs28.AuxNs2198.aux_lem_385 {A : Subalgebra k K} (q : PrimeSpectrum A)
    {P : AuxNs28 K} {n : ℕ} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len}
    (h : P.AuxNs2198 (subalgebraDef_22 A q) z a l) : ∃ t : A, t ∉ q.asIdeal ∧ P.AuxNs2198 (aux_decl_45 A t) z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, aux_sym_6589, h_step_36671⟩ : ∃ v, (v = P.w 4 (l 4) ∨ v = (P.w 4 (l 4))⁻¹) ∧ v ∈ subalgebraDef_22 A q := by
    rcases h2 with h2 | h2
    · exact ⟨_, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
  obtain ⟨t, ht, hmem⟩ := mem_of_subalgebra_lem_27 q
    (Sum.elim (fun p : Fin 5 × Fin P.len => P.w p.1 p.2 / P.w p.1 (l p.1))
      ![v, P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i, (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2))])
    (by
      rintro (⟨i, j⟩ | m)
      · exact (h1 i).2 j
      · fin_cases m
        · exact h_step_36671
        · exact h3
        · exact h4)
  refine ⟨t, ht, fun i => ⟨(h1 i).1, fun j => hmem (Sum.inl (i, j))⟩, ?_, hmem (Sum.inr 1),
    hmem (Sum.inr 2)⟩
  rcases aux_sym_6589 with rfl | rfl
  · exact Or.inl (hmem (Sum.inr 0))
  · exact Or.inr (hmem (Sum.inr 0))

end

theorem aux_lem_20418 : auxDef_10595 := by
  intro h hloc k K _ _ _ _ n P hY hn hP hdom
  obtain ⟨Y, h_step_46968⟩ := hloc k K n P hY hn hP hdom
  obtain ⟨M, N, w, s, hw0, htop, h_step_25541, hch⟩ := h.aux_sym_10806 k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len),
      AuxStruct170 (![0, 1] : Fin (0 + 2) → K) R z 0 ∧ P.AuxNs2198 R z a l) fun b q hq => by
      obtain ⟨aux_sym_4595, hlocal⟩ := h_step_46968 b
      obtain ⟨z, a, l, hz, h_step_34073⟩ := hlocal q hq
      obtain ⟨u, hu, hzu⟩ := h.aux_sym_10485 k K n (0 + 2) ![0, 1] (Y.aux_sym_7565 b) q z 0
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      obtain ⟨t, ht, hft⟩ := h_step_34073.aux_lem_385 q
      have hu0 := aux_ne_zero_lem_38 q hu
      have aux_sym_9449 := aux_ne_zero_lem_38 q ht
      have hut : ((u * t : Y.aux_sym_7565 b) : K) = u * t := rfl
      refine ⟨u * t, fun hmul => (q.isPrime.mem_or_mem hmul).elim hu ht, z, a, l, ⟨?_, ?_⟩, ?_⟩
      · exact (h.away k K (Y.aux_sym_7565 b) _ (u * t).2 (hut ▸ mul_ne_zero hu0 aux_sym_9449)).2.1 aux_sym_4595
      · rw [hut, ← eq_of_subalgebra_lem_9 u.2 t.2 hu0 aux_sym_9449]
        exact (h.away k K (aux_decl_45 (Y.aux_sym_7565 b) u) t (le_of_subalgebra_lem_3 _ _ t.2) aux_sym_9449).2.2 n (0 + 2) ![0, 1] z 0 hzu
      · rw [hut, mul_comm]
        exact hft.mono fun x hx => le_of_subalgebra_lem_6 u.2 hu0 hx
  obtain ⟨ζ, h_step_22994, aux_sym_4691, h_step_37959, h_step_34431⟩ := h.aux_sym_3263 k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h.aux_sym_1508 k K n).1 _ h_step_37959
  choose z a l hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := h_step_25541 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have h_step_9825 : ∀ i, AuxNs4911 k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using h_step_34431 j
  have h_step_12413 : ∀ i, AuxNs4911 k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine of_submodule_lem_25 h_step_25541 ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using h_step_22994 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, aux_sym_6290 k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = aux_sym_6290 k w (w (s b)) := by
    intro b
    rw [← eq_of_submodule_lem_30 w ζ h_step_22994 (w (s b))]
    unfold aux_sym_6290
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ aux_sym_4691]
  refine ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := fun _ => 0
    D := D
    one := by simp only [Fin.append_left]; exact div_self aux_sym_4691
    basis := by simpa only [Fin.append_left] using h_step_37959
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) aux_sym_4691
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ aux_sym_4691, div_one] at h3
    dom := fun i => ⟨by
        convert aux_lem_7781 (h_step_9825 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert aux_lem_7781 (h_step_12413 i) (ζ 0) using 1
        funext j
        simp⟩
    aux_sym_7565 := fun b => by
      obtain ⟨hc, -⟩ := hza b
      rw [hr b]
      exact hc }, a, l, fun b => ?_⟩
  change P.AuxNs2198 (aux_sym_6290 k (fun i => Fin.append ζ w i / ζ 0)
    (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) : Set K) (z b) (a b) (l b)
  rw [hr b]
  exact (hza b).2

end aux_sym_5167.aux_sym_7962.Cone
