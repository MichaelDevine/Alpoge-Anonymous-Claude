import Proofs.General.AuxLemmas941

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open aux_sym_5167.V.aux_sym_956

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma aux_mem_lem_2414 {A : Subalgebra k K} (q : PrimeSpectrum A) {x : K} (hx : x ∈ A) :
    x ∈ subalgebraDef_22 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

private lemma aux_mem_lem_943 {A : Subalgebra k K} (q : PrimeSpectrum A) {x y : K}
    (hx : x ∈ subalgebraDef_22 A q) (hy : y ∈ subalgebraDef_22 A q) : x + y ∈ subalgebraDef_22 A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, h_step_40749⟩ := hy
  refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  have h : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast
    ring
  rw [h]
  exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 h_step_40749)

private lemma aux_mem_lem_218 {A : Subalgebra k K} (q : PrimeSpectrum A) {a x : K} (ha : a ∈ A)
    (hx : x ∈ subalgebraDef_22 A q) : a * x ∈ subalgebraDef_22 A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  exact ⟨s, hs, by rw [mul_left_comm]; exact A.mul_mem ha hsx⟩

private lemma aux_ne_zero_lem_38 {A : Subalgebra k K} (q : PrimeSpectrum A) {s : A}
    (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 := fun h =>
  hs (by rw [show s = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private lemma mem_of_subalgebra_lem_31 (hA : subalgebraDef_9) {A : Subalgebra k K}
    (q : PrimeSpectrum A) {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ subalgebraDef_22 A q) :
    ∃ s : A, s ∉ q.asIdeal ∧ ∀ i, f i ∈ aux_decl_45 A s := by
  classical
  choose b hb hbf using hf
  have aux_sym_8200 : (∏ i, b i) ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hb i hi
  refine ⟨∏ i, b i, aux_sym_8200, fun i => ?_⟩
  refine ((hA k K A _ (∏ i, b i).2 (aux_ne_zero_lem_38 q aux_sym_8200)).1 (f i)).2 ⟨1, ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Subalgebra.coe_mul,
    mul_comm ((b i : A) : K), mul_assoc]
  exact A.mul_mem (SetLike.coe_mem _) (hbf i)

private lemma kaehler_sum_eq_of_subalgebra_lem_3 {S : Subalgebra k K} {n : ℕ} (z : Fin n → K)
    {T : Set K} (hTS : Algebra.adjoin k T ≤ S)
    (hT : ∀ t ∈ T, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K t = ∑ i, c i • KaehlerDifferential.D k K (z i))
    {x : K} (hx : x ∈ Algebra.adjoin k T) : ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K x = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => exact ⟨0, fun _ => S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, h_step_36264⟩ := hx
    obtain ⟨c', hc', h_step_26003⟩ := hy
    exact ⟨c + c', fun i => S.add_mem (hc i) (hc' i), by
      simp [h_step_36264, h_step_26003, add_smul, Finset.sum_add_distrib]⟩
  | mul x y hxm h_step_50446 hx hy =>
    obtain ⟨c, hc, h_step_36264⟩ := hx
    obtain ⟨c', hc', h_step_26003⟩ := hy
    refine ⟨fun i => x * c' i + y * c i,
      fun i => S.add_mem (S.mul_mem (hTS hxm) (hc' i)) (S.mul_mem (hTS h_step_50446) (hc i)), ?_⟩
    rw [Derivation.leibniz, h_step_36264, h_step_26003, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

theorem AuxNs2499 : auxDef_4048 := by
  intro hA k K _ _ _ n d y A q z a hfg hL
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := hfg
  have h_step_42221 : ∀ x ∈ A, x ∈ subalgebraDef_22 A q := fun x hx => aux_mem_lem_2414 q hx
  have h_step_5078 : ∀ g : G, (g : K) ∈ A := fun g => hG ▸ Algebra.subset_adjoin g.2
  choose c aux_sym_10160 h_step_36264 using fun g : G => hL.span g (h_step_42221 _ (h_step_5078 g))
  let m : Fin n → K := fun i => (∏ j ∈ Finset.univ.erase i, z j) / z i
  let J : Fin n → Ideal A := fun i =>
    { carrier := {x | (x : K) * m i ∈ subalgebraDef_22 A q}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] using aux_mem_lem_943 q hx hy
      zero_mem' := by simpa using h_step_42221 0 A.zero_mem
      smul_mem' := fun r x hx => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] using
          aux_mem_lem_218 q r.2 hx }
  choose aux_sym_1281 h_step_27057 using fun i => IsNoetherian.noetherian (J i)
  have h_step_27623 : ∀ i, ∀ g ∈ aux_sym_1281 i, (g : K) / z i ∈ subalgebraDef_22 A q := fun i g hg => by
    have h_step_31856 : g ∈ J i := h_step_27057 i ▸ Ideal.subset_span hg
    exact hL.coprime i g (h_step_42221 _ g.2) (by rw [mul_div_assoc]; exact h_step_31856)
  obtain ⟨l, hl, aux_sym_4173, aux_sym_3898, hmono⟩ := hL.monomial
  let f : Fin n ⊕ (G × Fin n) ⊕ (Σ i, aux_sym_1281 i) ⊕ Fin d ⊕ Bool → K :=
    Sum.elim z (Sum.elim (fun p => c p.1 p.2) (Sum.elim (fun p => (p.2 : K) / z p.1)
      (Sum.elim (fun j => y j / y l) fun b => cond b
        (aux_sym_10411 (fun j => y j / y l) / ∏ i, z i ^ a i) ((∏ i, z i ^ a i) / aux_sym_10411 fun j => y j / y l))))
  have hf : ∀ x, f x ∈ subalgebraDef_22 A q := by
    rintro (i | ⟨g, i⟩ | ⟨i, g⟩ | j | (_ | _))
    · exact (hL.mem i).1
    · exact aux_sym_10160 g i
    · exact h_step_27623 i g g.2
    · exact aux_sym_4173 j
    · exact hmono
    · exact aux_sym_3898
  obtain ⟨s, hsq, hs⟩ := mem_of_subalgebra_lem_31 hA q f hf
  have hs0 : (s : K) ≠ 0 := aux_ne_zero_lem_38 q hsq
  have h_step_4910 := (hA k K A s s.2 hs0).1
  have h_step_109 : ∀ x ∈ A, x ∈ aux_decl_45 A s := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hinv : (s : K)⁻¹ ∈ aux_decl_45 A s := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_step_18948 : ∀ x ∈ A, ∃ e : Fin n → K, (∀ i, e i ∈ aux_decl_45 A s) ∧
      KaehlerDifferential.D k K x = ∑ i, e i • KaehlerDifferential.D k K (z i) := by
    intro x hx
    rw [← hG] at hx
    refine kaehler_sum_eq_of_subalgebra_lem_3 z (by rw [hG]; exact fun x hx => h_step_109 x hx)
      (fun t ht => ⟨c ⟨t, ht⟩, fun i => hs (.inr (.inl (⟨t, ht⟩, i))), h_step_36264 ⟨t, ht⟩⟩) hx
  refine ⟨s, hsq, ⟨fun i => ⟨hs (.inl i), (hL.mem i).2⟩, fun w hw => ?_, fun i w hw h_step_31256 => ?_,
    ⟨l, hl, fun j => hs (.inr (.inr (.inr (.inl j)))), hs (.inr (.inr (.inr (.inr true)))),
      hs (.inr (.inr (.inr (.inr false))))⟩⟩⟩
  · refine kaehler_sum_eq_of_subalgebra_lem_3 z le_rfl ?_ hw
    rintro t (rfl | ht)
    · obtain ⟨e, he, h_step_21329⟩ := h_step_18948 s s.2
      refine ⟨fun i => -((s : K)⁻¹ ^ 2) * e i,
        fun i => mul_mem (neg_mem (pow_mem hinv 2)) (he i), ?_⟩
      rw [Derivation.leibniz_inv, h_step_21329, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · exact h_step_18948 t ht
  · obtain ⟨e, he⟩ := (h_step_4910 w).1 hw
    obtain ⟨e', aux_sym_7719⟩ := (h_step_4910 _).1 h_step_31256
    have h_step_33724 : (s : K) ^ (e + e') * w ∈ A := by
      rw [pow_add, mul_comm ((s : K) ^ e), mul_assoc]
      exact A.mul_mem (A.pow_mem s.2 e') he
    let u : A := ⟨(s : K) ^ (e + e') * w, h_step_33724⟩
    have hu : u ∈ J i := by
      show (s : K) ^ (e + e') * w * m i ∈ subalgebraDef_22 A q
      refine h_step_42221 _ ?_
      have h : (s : K) ^ (e + e') * w * m i =
          (s : K) ^ e * ((s : K) ^ e' * (w * (∏ j ∈ Finset.univ.erase i, z j) / z i)) := by
        simp only [m]
        ring
      rw [h]
      exact A.mul_mem (A.pow_mem s.2 e) aux_sym_7719
    rw [← h_step_27057 i] at hu
    have key : ∀ x ∈ Ideal.span (aux_sym_1281 i : Set A), (x : K) / z i ∈ aux_decl_45 A s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hs (.inr (.inr (.inl ⟨i, x, hx⟩)))
      | zero => simp
      | add x y _ _ hx hy => simpa only [Subalgebra.coe_add, add_div] using add_mem hx hy
      | smul r x _ hx =>
        simpa only [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] using mul_mem (h_step_109 _ r.2) hx
    have hw' : w / z i = ((s : K)⁻¹) ^ (e + e') * ((u : K) / z i) := by
      show w / z i = ((s : K)⁻¹) ^ (e + e') * ((s : K) ^ (e + e') * w / z i)
      rw [mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [hw']
    exact mul_mem (pow_mem hinv _) (key u hu)

end aux_sym_5167.aux_sym_7962.aux_sym_279
