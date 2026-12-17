module
public import Proofs.Polynomial.PolyPrimeFinset5

@[expose] public section

namespace AuxNs3019

open Polynomial AuxNs5030

private lemma aux_lem_25629 {a : ℤ} (ha : primeDef_10 2 a) :
    Squarefree a.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  apply ha.2 x hx
  have : ((x * x : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hdvd
  simpa [pow_two] using this

private lemma aux_eq_lem_9938 {a b : ℤ} (ha : primeDef_10 2 a)
    (hb : primeDef_10 2 b) (hab : IsSquare (a * b)) : a = b := by
  obtain ⟨r, hr⟩ := hab
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.1
  have aux_sym_989 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.1
  have hr0 : r.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, mul_zero] at hr
    exact mul_ne_zero ha.1 hb.1 hr
  have aux_sym_1276 : a.natAbs * b.natAbs = r.natAbs * r.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hr]
  have hsa := aux_lem_25629 ha
  have aux_sym_8090 := aux_lem_25629 hb
  have habs : a.natAbs = b.natAbs := by
    apply Nat.eq_of_factorization_eq ha0 aux_sym_989
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) aux_sym_1276
    simp only [Nat.factorization_mul ha0 aux_sym_989, Nat.factorization_mul hr0 hr0,
      Finsupp.add_apply] at h
    have h1 := hsa.natFactorization_le_one p
    have h2 := aux_sym_8090.natFactorization_le_one p
    omega
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    have aux_sym_2555 : 0 ≤ a * b := hr ▸ mul_self_nonneg r
    have hpos : 0 < b * b := mul_self_pos.mpr hb.1
    rw [h] at aux_sym_2555
    linarith [neg_mul b b]

private lemma poly_card_le_of_finset_lem_3 {f : ℤ[X]} (aux_sym_8921 : 1 ≤ f.natDegree)
    (A : Finset ℕ) (v : ℤ) :
    (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card ≤ f.natDegree := by
  classical
  have aux_sym_8036 : f - C v ≠ 0 := by
    intro h
    have : (f - C v).natDegree = f.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at this
    omega
  calc (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card
      = ((A.filter fun m : ℕ => f.eval (m : ℤ) = v).image (fun m : ℕ => (m : ℤ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ (f - C v).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
        have h_step_27897 := (Finset.mem_filter.mp hm).2
        rw [Multiset.mem_toFinset, mem_roots aux_sym_8036, IsRoot.def, eval_sub, eval_C, h_step_27897, sub_self]
    _ ≤ (f - C v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - C v).natDegree := card_roots' _
    _ = f.natDegree := natDegree_sub_C

private lemma card_le_of_finset_lem_9 {T : Finset ℕ} {g : ℕ → ℤ} {D : ℕ}
    (h_step_23817 : ∀ v : ℤ, (T.filter fun m => g m = v).card ≤ D) :
    T.card ≤ D * (T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m).card := by
  classical
  set s := T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m
  have hsub : T ⊆ s.biUnion fun n => T.filter fun m => g m = g n := by
    intro m hm
    set F := T.filter fun k => g k = g m
    have hF : F.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
    have hk := Finset.min'_mem F hF
    have h_step_33949 := (Finset.mem_filter.mp hk).1
    have h_step_5822 := (Finset.mem_filter.mp hk).2
    refine Finset.mem_biUnion.mpr ⟨F.min' hF, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨h_step_33949, fun m' hm' hg => ?_⟩
      exact Finset.min'_le F m' (Finset.mem_filter.mpr ⟨hm', hg.trans h_step_5822⟩)
    · exact Finset.mem_filter.mpr ⟨hm, h_step_5822.symm⟩
  calc T.card ≤ (s.biUnion fun n => T.filter fun m => g m = g n).card :=
        Finset.card_le_card hsub
    _ ≤ s.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun n _ => h_step_23817 (g n)
    _ = D * s.card := Nat.mul_comm _ _

open scoped Classical in
theorem aux_lem_28461 : auxDef_5777 := by
  intro N₀ D hL f hsep aux_sym_8921 H hH hfix N hN₀
  set T := (Finset.Icc 1 N).filter fun n : ℕ => primeDef_10 2 (f.eval (n : ℤ))
  set s : Finset ℕ :=
    T.filter fun n : ℕ => ∀ m : ℕ, m ∈ T → f.eval (m : ℤ) = f.eval (n : ℤ) → n ≤ m
  have h_step_53037 : s ⊆ T := Finset.filter_subset _ _
  have h_step_45446 : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have h_step_31574 : ∀ n : ℕ, n ∈ s → primeDef_10 2 (f.eval (n : ℤ)) := fun n hn =>
    (Finset.mem_filter.mp (h_step_53037 hn)).2
  have hcard : T.card ≤ f.natDegree * s.card :=
    card_le_of_finset_lem_9 fun v => poly_card_le_of_finset_lem_3 aux_sym_8921 T v
  refine ⟨s, h_step_53037.trans h_step_45446, ?_, fun n hn => (h_step_31574 n hn).1, ?_⟩
  · have hd : (0 : ℝ) < f.natDegree := by exact_mod_cast aux_sym_8921
    have h1 : (N : ℝ) / D f.natDegree H ≤ T.card := hL f hsep H hH hfix N hN₀
    have h2 : (T.card : ℝ) ≤ f.natDegree * s.card := by exact_mod_cast hcard
    change ((N : ℝ) / ((f.natDegree * D f.natDegree H : ℕ) : ℝ)) ≤ s.card
    rw [Nat.cast_mul, mul_comm, ← div_div, div_le_iff₀ hd]
    linarith
  · intro m hm n hn hmn hsq
    have heq := aux_eq_lem_9938 (h_step_31574 m hm) (h_step_31574 n hn) hsq
    have aux_sym_2099 := (Finset.mem_filter.mp hm).2
    have h_step_27946 := (Finset.mem_filter.mp hn).2
    exact hmn (le_antisymm (aux_sym_2099 n (h_step_53037 hn) heq.symm) (h_step_27946 m (h_step_53037 hm) heq))

end AuxNs3019
