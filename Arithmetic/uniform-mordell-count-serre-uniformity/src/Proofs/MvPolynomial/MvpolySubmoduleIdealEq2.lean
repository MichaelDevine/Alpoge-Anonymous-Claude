module
public import Proofs.NumberField.NumberFieldPlaceMvpoly32

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 MvPolynomial

namespace AuxNs1857

variable (P : Pair)

theorem eq_of_mvpoly_lem_45 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aux_decl_909 P b (p * p') = aux_decl_909 P b p * aux_decl_909 P b p' := map_mul _ _ _

theorem eq_of_mvpoly_lem_187 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    aux_decl_909 P b (p ^ e) = aux_decl_909 P b p ^ e := map_pow _ _ _

theorem eq_of_mvpoly_lem_86 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aux_decl_909 P b (p + p') = aux_decl_909 P b p + aux_decl_909 P b p' := map_add _ _ _

theorem aux_eq_lem_2256 (b : Fin (P.M + 1)) (z : ℤ) : aux_decl_909 P b (C z) = z := by
  simp [aux_decl_909]

theorem mem_of_mvpoly_lem_54 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : aux_decl_909 P b p ∈ P.aux_sym_7565 b := by
  have h : aux_decl_909 P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.aux_sym_7565, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem mvpoly_lt_lem_11 (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.aux_sym_7565 b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, aux_decl_909 P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, aux_decl_909 P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [eq_of_mvpoly_lem_45, hp, hp']
        push_cast
        ring
      add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [eq_of_mvpoly_lem_86, eq_of_mvpoly_lem_45, eq_of_mvpoly_lem_45, aux_eq_lem_2256, aux_eq_lem_2256, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [aux_eq_lem_2256, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.aux_sym_7565 b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [aux_decl_909]⟩)
  exact hle hy

theorem mvpoly_lt_lem_3 {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.aux_sym_7565 (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, aux_decl_909 P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => mvpoly_lt_lem_11 P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [eq_of_mvpoly_lem_45, aux_eq_lem_2256, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem aux_lem_13679 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.aux_sym_7565 b)) : P.AuxNs2595 b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.aux_sym_7565 b).zero_mem⟩

theorem aux_mem_lem_2275 {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.aux_sym_7565 b))
    (y : ι → P.K) (hy : ∀ i, P.AuxNs2595 b q (y i)) :
    ∃ s : P.aux_sym_7565 b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.aux_sym_7565 b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.aux_sym_7565 b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem sum_eq_lem_661 {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem aux_sym_4632 {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.prodDef_20 m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.aux_sym_7565 b)) :
    ∃ s : P.aux_sym_7565 b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, aux_decl_909 P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, aux_decl_909 P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', aux_decl_909 P b (C i a) * ∏ l, P.aux_sym_10671 (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          aux_decl_909 P b (S * P.g j ^ n) * U a l i = aux_decl_909 P b p ∧
          aux_decl_909 P b (S * P.g j ^ n) * (U a l i)⁻¹ = aux_decl_909 P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.AuxNs2595 b q (aux_decl_909 P b (P.g j) ^ n * u i a e i') ∧
      P.AuxNs2595 b q (aux_decl_909 P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose aux_sym_8036 n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => aux_decl_909 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => aux_decl_909 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.AuxNs2595 b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.AuxNs2595 b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, aux_lem_13679 P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, h_step_40187⟩ := aux_mem_lem_2275 P b q y hy
  obtain ⟨E, hE, p, hp⟩ := mvpoly_lt_lem_3 P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, h_step_40187 z])
  have hS : aux_decl_909 P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, aux_decl_909 P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let aux_sym_2554 : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let aux_sym_10153 : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let aux_sym_10328 : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then aux_sym_10153 (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, mem_of_mvpoly_lem_54 P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, aux_sym_2554, aux_sym_10328, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, mem_of_mvpoly_lem_54 P b (p none)⟩ : P.aux_sym_7565 b) = (E : P.aux_sym_7565 b) * s₀ :=
      Subtype.ext (by show aux_decl_909 P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have h_step_50981 : IsUnit (E : P.aux_sym_7565 b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.aux_sym_7565 b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h h_step_50981)
    · exact hs₀ h
  · intro T' hT' i
    have aux_sym_6647 : ∀ a, Fintype.card ι ≤ a → aux_decl_909 P b (aux_sym_2554 i a) * ∏ l, P.aux_sym_10671 (aux_sym_10328 a l) = 0 := by
      intro a ha
      simp [aux_sym_2554, not_lt.2 ha, aux_decl_909]
    rw [sum_eq_lem_661 hT' (fun a => aux_decl_909 P b (aux_sym_2554 i a) * ∏ l, P.aux_sym_10671 (aux_sym_10328 a l)) aux_sym_6647]
    calc aux_decl_909 P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.aux_sym_10671 (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.aux_sym_10671 (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), aux_decl_909 P b (aux_sym_2554 i a) * ∏ l, P.aux_sym_10671 (aux_sym_10328 a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : aux_sym_2554 i (e x) = p (some (Sum.inl (i, x))) := by simp only [aux_sym_2554, dif_pos hlt, hx]
          have hU : aux_sym_10328 (e x) = aux_sym_10153 x := by simp only [aux_sym_10328, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, aux_sym_10153, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : aux_sym_10328 a = aux_sym_10153 (e.symm ⟨a, h⟩) := by simp only [aux_sym_10328, dif_pos h]
      rw [hU]
      refine ⟨aux_sym_8036 _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, eq_of_mvpoly_lem_45, eq_of_mvpoly_lem_187, hS]
        simp only [y, aux_sym_10153, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, eq_of_mvpoly_lem_45, eq_of_mvpoly_lem_187, hS]
        simp only [y, aux_sym_10153, Sum.elim_inr]
        ring
    · have hU : aux_sym_10328 a = fun _ _ => 1 := by simp only [aux_sym_10328, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end AuxNs1857

open AuxNs1857 in
theorem aux_lem_26020 : AuxNs1857 := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U aux_sym_4200 hunit using fun b q => aux_sym_4632 P hf b q
  have aux_sym_3753 : ∀ b, ∃ c : PrimeSpectrum (P.aux_sym_7565 b) →₀ P.aux_sym_7565 b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra aux_sym_8036
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.aux_sym_7565 b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using aux_sym_3753
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := mvpoly_lt_lem_3 P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ aux_sym_5798 := Fintype.card ι
            aux_sym_10853 := Finset.univ.sup fun x : ι => T x.1 x.2
            aux_sym_7565 := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then aux_decl_909 P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.aux_sym_7565 b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, aux_decl_909 P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have h_step_32443 : aux_decl_909 P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [eq_of_mvpoly_lem_45, h_step_32443, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact aux_sym_4200 _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end aux_sym_5167.V.AuxNs6103
