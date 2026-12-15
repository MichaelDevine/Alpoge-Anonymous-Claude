import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open Arithmetic2.V.SchemeSetting

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma schemes_curves_mem_of_prime_lem_18 {A : Subalgebra k K} (q : PrimeSpectrum A) {x : K} (hx : x ∈ A) :
    x ∈ IsIdealAbsPrimeExistsPred A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

private lemma schemes_curves_mem_of_prime_lem_8 {A : Subalgebra k K} (q : PrimeSpectrum A) {x y : K}
    (hx : x ∈ IsIdealAbsPrimeExistsPred A q) (hy : y ∈ IsIdealAbsPrimeExistsPred A q) : x + y ∈ IsIdealAbsPrimeExistsPred A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, h_step_hyp_46168⟩ := hy
  refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  have h : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast
    ring
  rw [h]
  exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 h_step_hyp_46168)

private lemma schemes_curves_mem_of_prime_lem {A : Subalgebra k K} (q : PrimeSpectrum A) {a x : K} (ha : a ∈ A)
    (hx : x ∈ IsIdealAbsPrimeExistsPred A q) : a * x ∈ IsIdealAbsPrimeExistsPred A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  exact ⟨s, hs, by rw [mul_left_comm]; exact A.mul_mem ha hsx⟩

private lemma artin_galois_ne_zero_of_ideal_prime_lem_2 {A : Subalgebra k K} (q : PrimeSpectrum A) {s : A}
    (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 := fun h =>
  hs (by rw [show s = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private lemma ideal_mem_of_prime_lem_30 (hA : PolynomialRingsStruct190) {A : Subalgebra k K}
    (q : PrimeSpectrum A) {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ IsIdealAbsPrimeExistsPred A q) :
    ∃ s : A, s ∉ q.asIdeal ∧ ∀ i, f i ∈ matrixLinearDef_4 A s := by
  classical
  choose b hb hbf using hf
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, b i) ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hb i hi
  refine ⟨∏ i, b i, mvpoly_poly_tot_deg_le_lem_206, fun i => ?_⟩
  refine ((hA k K A _ (∏ i, b i).2 (artin_galois_ne_zero_of_ideal_prime_lem_2 q mvpoly_poly_tot_deg_le_lem_206)).1 (f i)).2 ⟨1, ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Subalgebra.coe_mul,
    mul_comm ((b i : A) : K), mul_assoc]
  exact A.mul_mem (SetLike.coe_mem _) (hbf i)

private lemma sum_mem_lem_1482 {S : Subalgebra k K} {n : ℕ} (z : Fin n → K)
    {T : Set K} (hTS : Algebra.adjoin k T ≤ S)
    (hT : ∀ t ∈ T, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K t = ∑ i, c i • KaehlerDifferential.D k K (z i))
    {x : K} (hx : x ∈ Algebra.adjoin k T) : ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K x = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => exact ⟨0, fun _ => S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, h_step_hyp_41072⟩ := hx
    obtain ⟨c', hc', h_step_hyp_29436⟩ := hy
    exact ⟨c + c', fun i => S.add_mem (hc i) (hc' i), by
      simp [h_step_hyp_41072, h_step_hyp_29436, add_smul, Finset.sum_add_distrib]⟩
  | mul x y hxm h_step_hyp_56996 hx hy =>
    obtain ⟨c, hc, h_step_hyp_41072⟩ := hx
    obtain ⟨c', hc', h_step_hyp_29436⟩ := hy
    refine ⟨fun i => x * c' i + y * c i,
      fun i => S.add_mem (S.mul_mem (hTS hxm) (hc' i)) (S.mul_mem (hTS h_step_hyp_56996) (hc i)), ?_⟩
    rw [Derivation.leibniz, h_step_hyp_41072, h_step_hyp_29436, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

theorem ArtinGaloisNs1102 : IsCoreArithmeticEqPred862 := by
  intro hA k K _ _ _ n d y A q z a hfg hL
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := hfg
  have h_le_hyp_11758 : ∀ x ∈ A, x ∈ IsIdealAbsPrimeExistsPred A q := fun x hx => schemes_curves_mem_of_prime_lem_18 q hx
  have h_mem_hyp_440 : ∀ g : G, (g : K) ∈ A := fun g => hG ▸ Algebra.subset_adjoin g.2
  choose c prop_fld_2202 h_step_hyp_41072 using fun g : G => hL.span g (h_le_hyp_11758 _ (h_mem_hyp_440 g))
  let m : Fin n → K := fun i => (∏ j ∈ Finset.univ.erase i, z j) / z i
  let J : Fin n → Ideal A := fun i =>
    { carrier := {x | (x : K) * m i ∈ IsIdealAbsPrimeExistsPred A q}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] using schemes_curves_mem_of_prime_lem_8 q hx hy
      zero_mem' := by simpa using h_le_hyp_11758 0 A.zero_mem
      smul_mem' := fun r x hx => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] using
          schemes_curves_mem_of_prime_lem q r.2 hx }
  choose complex_analytic_eq_lem_98 h_ideal_mem_hyp_38 using fun i => IsNoetherian.noetherian (J i)
  have h_mem_hyp_2130 : ∀ i, ∀ g ∈ complex_analytic_eq_lem_98 i, (g : K) / z i ∈ IsIdealAbsPrimeExistsPred A q := fun i g hg => by
    have h_step_hyp_36114 : g ∈ J i := h_ideal_mem_hyp_38 i ▸ Ideal.subset_span hg
    exact hL.coprime i g (h_le_hyp_11758 _ g.2) (by rw [mul_div_assoc]; exact h_step_hyp_36114)
  obtain ⟨l, hl, artin_galois_eq_lem_3756, val_fld_2332, hmono⟩ := hL.monomial
  let f : Fin n ⊕ (G × Fin n) ⊕ (Σ i, complex_analytic_eq_lem_98 i) ⊕ Fin d ⊕ Bool → K :=
    Sum.elim z (Sum.elim (fun p => c p.1 p.2) (Sum.elim (fun p => (p.2 : K) / z p.1)
      (Sum.elim (fun j => y j / y l) fun b => cond b
        (abelian_heights_eq_lem_3072 (fun j => y j / y l) / ∏ i, z i ^ a i) ((∏ i, z i ^ a i) / abelian_heights_eq_lem_3072 fun j => y j / y l))))
  have hf : ∀ x, f x ∈ IsIdealAbsPrimeExistsPred A q := by
    rintro (i | ⟨g, i⟩ | ⟨i, g⟩ | j | (_ | _))
    · exact (hL.mem i).1
    · exact prop_fld_2202 g i
    · exact h_mem_hyp_2130 i g g.2
    · exact artin_galois_eq_lem_3756 j
    · exact hmono
    · exact val_fld_2332
  obtain ⟨s, hsq, hs⟩ := ideal_mem_of_prime_lem_30 hA q f hf
  have hs0 : (s : K) ≠ 0 := artin_galois_ne_zero_of_ideal_prime_lem_2 q hsq
  have h_eq_hyp_822 := (hA k K A s s.2 hs0).1
  have h_step_hyp_146 : ∀ x ∈ A, x ∈ matrixLinearDef_4 A s := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hinv : (s : K)⁻¹ ∈ matrixLinearDef_4 A s := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_ideal_hyp_60 : ∀ x ∈ A, ∃ e : Fin n → K, (∀ i, e i ∈ matrixLinearDef_4 A s) ∧
      KaehlerDifferential.D k K x = ∑ i, e i • KaehlerDifferential.D k K (z i) := by
    intro x hx
    rw [← hG] at hx
    refine sum_mem_lem_1482 z (by rw [hG]; exact fun x hx => h_step_hyp_146 x hx)
      (fun t ht => ⟨c ⟨t, ht⟩, fun i => hs (.inr (.inl (⟨t, ht⟩, i))), h_step_hyp_41072 ⟨t, ht⟩⟩) hx
  refine ⟨s, hsq, ⟨fun i => ⟨hs (.inl i), (hL.mem i).2⟩, fun w hw => ?_, fun i w hw h_lt_hyp_1256 => ?_,
    ⟨l, hl, fun j => hs (.inr (.inr (.inr (.inl j)))), hs (.inr (.inr (.inr (.inr true)))),
      hs (.inr (.inr (.inr (.inr false))))⟩⟩⟩
  · refine sum_mem_lem_1482 z le_rfl ?_ hw
    rintro t (rfl | ht)
    · obtain ⟨e, he, h_le_hyp_5946⟩ := h_ideal_hyp_60 s s.2
      refine ⟨fun i => -((s : K)⁻¹ ^ 2) * e i,
        fun i => mul_mem (neg_mem (pow_mem hinv 2)) (he i), ?_⟩
      rw [Derivation.leibniz_inv, h_le_hyp_5946, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · exact h_ideal_hyp_60 t ht
  · obtain ⟨e, he⟩ := (h_eq_hyp_822 w).1 hw
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := (h_eq_hyp_822 _).1 h_lt_hyp_1256
    have h_abs_le_hyp_170 : (s : K) ^ (e + e') * w ∈ A := by
      rw [pow_add, mul_comm ((s : K) ^ e), mul_assoc]
      exact A.mul_mem (A.pow_mem s.2 e') he
    let u : A := ⟨(s : K) ^ (e + e') * w, h_abs_le_hyp_170⟩
    have hu : u ∈ J i := by
      show (s : K) ^ (e + e') * w * m i ∈ IsIdealAbsPrimeExistsPred A q
      refine h_le_hyp_11758 _ ?_
      have h : (s : K) ^ (e + e') * w * m i =
          (s : K) ^ e * ((s : K) ^ e' * (w * (∏ j ∈ Finset.univ.erase i, z j) / z i)) := by
        simp only [m]
        ring
      rw [h]
      exact A.mul_mem (A.pow_mem s.2 e) matrix_linear_eq_zero_lem_1192
    rw [← h_ideal_mem_hyp_38 i] at hu
    have key : ∀ x ∈ Ideal.span (complex_analytic_eq_lem_98 i : Set A), (x : K) / z i ∈ matrixLinearDef_4 A s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hs (.inr (.inr (.inl ⟨i, x, hx⟩)))
      | zero => simp
      | add x y _ _ hx hy => simpa only [Subalgebra.coe_add, add_div] using add_mem hx hy
      | smul r x _ hx =>
        simpa only [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] using mul_mem (h_step_hyp_146 _ r.2) hx
    have hw' : w / z i = ((s : K)⁻¹) ^ (e + e') * ((u : K) / z i) := by
      show w / z i = ((s : K)⁻¹) ^ (e + e') * ((s : K) ^ (e + e') * w / z i)
      rw [mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [hw']
    exact mul_mem (pow_mem hinv _) (key u hu)

end Arithmetic2.MilnorWood.MatrixLinearNs110
