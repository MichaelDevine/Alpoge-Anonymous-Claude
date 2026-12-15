import Proofs.CoreArithmetic.ArtinGaloisNs1116ArtinGaloisEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1116
open ArtinGaloisNs1868.V IntermediateField Module

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_eq_lem_6460 (D : CoreArithmeticNs1746 k F) (P : CoreArithmeticNs226 k F) : D⁺ P = max (D P) 0 := by
  show (D ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_lt_lem (D : CoreArithmeticNs1746 k F) (P : CoreArithmeticNs226 k F) : D⁻ P = max (-D P) 0 := by
  show ((-D) ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_lt_lem_324 {x : F} {P : CoreArithmeticNs226 k F} (h : 1 < P.1 x) (a : k) : P.nat_deg_exists_lem (x - algebraMap k F a) = P.nat_deg_exists_lem x := by
  have c : P.1 (-algebraMap k F a) < P.1 x := by rw [Valuation.map_neg]; exact (abs_le_lem_1042 P a).trans_lt h
  simp only [CoreArithmeticNs226.nat_deg_exists_lem, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ c]

omit [CharZero k] in
theorem artin_galois_eq_zero_lem_374 {x : F} {P : CoreArithmeticNs226 k F} (h : P.1 x ≤ 1) {a : k} (ha : P.ev x ≠ a) :
    P.nat_deg_exists_lem (x - algebraMap k F a) = 0 := by
  have e : x - algebraMap k F a = (x - algebraMap k F (P.ev x)) + algebraMap k F (P.ev x - a) := by
    rw [map_sub]; ring
  have one : P.1 (algebraMap k F (P.ev x - a)) = 1 := P.2.2 _ (sub_ne_zero.2 ha)
  have lt : P.1 (x - algebraMap k F (P.ev x)) < P.1 (algebraMap k F (P.ev x - a)) := by rw [one]; exact P.schemes_curves_le_lem_178 h
  rw [CoreArithmeticNs226.nat_deg_exists_lem, e, Valuation.map_add_eq_of_lt_right _ lt, one]
  simp

omit [CharZero k] in
theorem artin_galois_ne_zero_lem_160 {x : F} (tr : Transcendental k x) {P : CoreArithmeticNs226 k F} (h : P.1 x ≤ 1) : 0 < polynomial_rings_exists_lem_684 x P := by
  have sumDef_200 : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
    tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
  exact (P.val_lt_lem_2 sumDef_200).2 (P.schemes_curves_le_lem_178 h)

omit [CharZero k] in
theorem sum_mem_lem_2122 {x : F} (tr : Transcendental k x) (T : Finset k) (P : CoreArithmeticNs226 k F) (hP : 1 < P.1 x ∨ P.ev x ∈ T) :
    polynomial_rings_exists_lem_684 x P = ∑ a ∈ T, (val_iff_lem_160 k (x - algebraMap k F a))⁺ P - (val_iff_lem_160 k x)⁻ P := by
  simp only [artin_galois_eq_lem_6460, artin_galois_lt_lem, supp_eq_lem_4]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have hT : P.ev x ∈ T := hP.resolve_left (not_lt.2 h)
    rw [Finset.sum_eq_single (P.ev x) (fun b _ hb => by rw [artin_galois_eq_zero_lem_374 h (Ne.symm hb)]; simp)
      (fun h' => absurd hT h')]
    have h1 : 0 ≤ P.nat_deg_exists_lem x := (P.val_eq_zero_lem_16 x).2 h
    have h2 := artin_galois_ne_zero_lem_160 tr h
    rw [polynomial_rings_exists_lem_684] at h2 ⊢
    rw [max_eq_left h2.le, max_eq_right (by omega)]
    ring
  · have h1 : P.nat_deg_exists_lem x < 0 := lt_of_not_ge fun c => (not_le.2 h) ((P.val_eq_zero_lem_16 x).1 c)
    rw [Finset.sum_eq_zero (fun b _ => by rw [artin_galois_lt_lem_324 h]; exact max_eq_right h1.le), polynomial_rings_exists_lem_684, P.artin_galois_iff_lem_592 h,
      map_zero, sub_zero, max_eq_left (by omega)]
    ring

omit [CharZero k] in
theorem supp_subset_lem_40 {x : F} (T : Finset k) (A : Finset (CoreArithmeticNs226 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T)
    {a : k} (ha : a ∈ T) : (val_iff_lem_160 k (x - algebraMap k F a))⁺.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, artin_galois_eq_lem_6460, supp_eq_lem_4, artin_galois_eq_zero_lem_374 c.1 (fun e => c.2 (e ▸ ha))] at hP
  simp at hP

omit [CharZero k] in
theorem supp_subset_lem_78 {x : F} (T : Finset k) (A : Finset (CoreArithmeticNs226 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    (val_iff_lem_160 k x)⁻.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, artin_galois_lt_lem, supp_eq_lem_4, max_eq_right (by linarith [(P.val_eq_zero_lem_16 x).2 c.1])] at hP
  exact hP rfl

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem supp_tot_deg_le_lem_2 {D : CoreArithmeticNs1746 k F} {A : Finset (CoreArithmeticNs226 k F)} (h : D.support ⊆ A) : D.degree = ∑ P ∈ A, D P :=
  (Finsupp.degree_apply D).trans (Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.1 hP)

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_eq_lem_3514 (x : F) (a : k) : k⟮x - algebraMap k F a⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self k (x - algebraMap k F a))
      (IntermediateField.algebraMap_mem k⟮x - algebraMap k F a⟯ a)
    rwa [sub_add_cancel] at this

theorem finrank_card_sum_mem_lem {x : F} (tr : Transcendental k x) {d : Derivation k F F} (hd : d ≠ 0) (hx : d x = 1) {C : CoreArithmeticNs1746 k F}
    (hC : SchemesCurvesNs732 d C) (T : Finset k) (A : Finset (CoreArithmeticNs226 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    ∑ P ∈ A, C P = finrank k⟮x⟯ F * ((T.card : ℤ) - 1) - A.card := by
  have core_arithmetic_eq_lem_2118 : ∀ a : k, Transcendental k (x - algebraMap k F a) := fun a c =>
    tr (by simpa using c.add (isAlgebraic_algebraMap (R := k) (A := F) a))
  have e1 : ∑ P ∈ A, C P = ∑ P ∈ A, (polynomial_rings_exists_lem_684 x P - 1) := Finset.sum_congr rfl fun P _ => core_arithmetic_eq_lem_20298 hd hx tr hC P
  have e2 : ∑ P ∈ A, polynomial_rings_exists_lem_684 x P = ∑ P ∈ A, (∑ a ∈ T, (val_iff_lem_160 k (x - algebraMap k F a))⁺ P - (val_iff_lem_160 k x)⁻ P) :=
    Finset.sum_congr rfl fun P hP => sum_mem_lem_2122 tr T P ((hA P).1 hP)
  have matrix_linear_eq_lem_9940 : ∀ a ∈ T, ∑ P ∈ A, (val_iff_lem_160 k (x - algebraMap k F a))⁺ P = finrank k⟮x⟯ F := fun a ha => by
    rw [← supp_tot_deg_le_lem_2 (supp_subset_lem_40 T A hA ha), finrank_deg_eq_lem_6 (core_arithmetic_eq_lem_2118 a), artin_galois_eq_lem_3514]
  have matrix_linear_eq_lem_662 : ∑ P ∈ A, (val_iff_lem_160 k x)⁻ P = finrank k⟮x⟯ F := by rw [← supp_tot_deg_le_lem_2 (supp_subset_lem_78 T A hA), finrank_deg_eq_lem_2 tr]
  rw [e1, Finset.sum_sub_distrib, e2, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  simp
  ring

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1116
