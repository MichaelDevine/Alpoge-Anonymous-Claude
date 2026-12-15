module
public import Foundations.WittJets.WittJetPolynomialsIdealEq354
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace WittSubspaceNs692
def mvpolyPolyDef_1248 (k : Type*) [Field k] (n m : ℕ) : FilteredRingGrading (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem supp_abs_iff_of_mvpoly_poly_lem {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (mvpolyPolyDef_1248 k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem mvpoly_poly_mono_mem_lem_4 (m : ℕ) : Monotone (mvpolyPolyDef_1248 k n m).F := fun _ _ _ => le_rfl

theorem mvpoly_poly_supp_le_lem_118 (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (mvpolyPolyDef_1248 k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem mvpoly_poly_mem_lem_172 {m : ℕ} {v : V n} (core_arithmetic_eq_lem_15176 : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (mvpolyPolyDef_1248 k n m).F x :=
  supp_abs_iff_of_mvpoly_poly_lem.2 (X_mem_supported.2 core_arithmetic_eq_lem_15176)

theorem mvpoly_poly_eq_lem_110 (m : ℕ) (i : Fin n) :
    LinearRecurrenceNs54 (mvpolyPolyDef_1248 k n m) 0 m (core_arithmetic_eq_lem_7168 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, h, if_true]
    exact (mvpolyPolyDef_1248 k n m).one |> fun h1 => by simpa using h1
  · simp only [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, h, if_false]
    exact mvpoly_poly_mem_lem_172 hj _

theorem mvpoly_poly_prop_lem_226 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    LinearRecurrenceNs54 (mvpolyPolyDef_1248 k n m) 0 m (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : LinearRecurrenceNs54 (mvpolyPolyDef_1248 k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (mvpoly_poly_mem_lem_172 (Nat.zero_le m) 0)
  have h2 := LinearRecurrenceNs54.pow (mvpoly_poly_eq_lem_110 (p := p) (k := k) m i0) (e i)
  have h3 : LinearRecurrenceNs54 (mvpolyPolyDef_1248 k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else core_arithmetic_eq_lem_7168 p fun j => X (i, j)) := by
    split_ifs
    · exact LinearRecurrenceNs54.mvpoly_poly_eq_lem
    · exact mvpoly_poly_eq_lem_110 m i
  have := LinearRecurrenceNs54.mul (LinearRecurrenceNs54.mul h1 h2) h3
  simpa [artin_galois_eq_lem_7100] using this

end WittSubspaceNs692

open WittSubspaceNs692 in
theorem supp_abs_le_of_witt_mvpoly_lem {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (arithmeticAction B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, LinearRecurrenceNs54 (mvpolyPolyDef_1248 k n m) 0 m (z i) := fun i j hj => supp_abs_iff_of_mvpoly_poly_lem.2 (hz i j hj)
  have hact := fun i => LinearRecurrenceNs54.arithmeticAction (mvpoly_poly_supp_le_lem_118 m) B hz' i
  have : ev k (arithmeticAction B z) P ∈ (mvpolyPolyDef_1248 k n m).F 0 := by
    refine FilteredRingGrading.mvpoly_poly_supp_le_lem_80 (mvpolyPolyDef_1248 k n m) (mvpoly_poly_mono_mem_lem_4 m) (mvpoly_poly_supp_le_lem_118 m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v core_arithmetic_eq_lem_15176
      have matrix_linear_eq_lem_4296 : v.2 ≤ m := (mem_supported.1 hP) core_arithmetic_eq_lem_15176
      exact supp_abs_iff_of_mvpoly_poly_lem.2 (supp_abs_iff_of_mvpoly_poly_lem.1 (hact v.1 v.2 matrix_linear_eq_lem_4296))
    · intro a _; simp [Finsupp.weight_apply]
  exact supp_abs_iff_of_mvpoly_poly_lem.1 this

theorem supp_coeff_abs_le_lem_16 (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (threeSiteGhzOrWittVar p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open WittSubspaceNs692 in
theorem mvpoly_poly_supp_le_lem_114 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  supp_abs_iff_of_mvpoly_poly_lem.1 (mvpoly_poly_prop_lem_226 m e i0 i j hj)

namespace WittSubspaceNs692
variable {s : ℕ}

theorem witt_subspace_mem_of_witt_mvpoly_lem_4 (Φ : FilteredRingGrading (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, WittSubspaceNs982 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : PolynomialRingsNs1934 (wittSubspaceDef_598 p) s P) :
    ev k (arithmeticAction B z) P ∈ Φ.F s := by
  refine FilteredRingGrading.mvpoly_poly_supp_le_lem_80 Φ hm hk (fun v => (wittSubspaceDef_598 p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := WittSubspaceNs982.arithmeticAction hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [wittSubspaceDef_598]; push_cast; ring
  · intro a ha
    rw [supp_sum_mem_lem_52 (w := wittSubspaceDef_598 p)]
    exact_mod_cast hP a ha

theorem mvpoly_poly_mem_lem_178 (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvpolyPolyDef_300 k u).F 0 := by
  rw [algebraMap_eq]; exact polynomial_rings_mem_lem_514 u c

theorem mvpoly_poly_eq_lem_2542 (m : ℕ) (i : Fin n) :
    WittSubspaceNs982 (mvpolyPolyDef_300 k fun v : V n => (wittSubspaceDef_308 p v : ℤ)) 0 m
      (core_arithmetic_eq_lem_7168 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, if_true]
    simpa using (mvpolyPolyDef_300 k fun v : V n => (wittSubspaceDef_308 p v : ℤ)).one
  · simp only [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, h, if_false]
    convert polynomial_rings_mem_lem_580 (R := k) (fun v : V n => (wittSubspaceDef_308 p v : ℤ)) (i, j) using 2
    simp [wittSubspaceDef_308, h]

theorem mvpoly_poly_eq_lem_2012 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    WittSubspaceNs982 (mvpolyPolyDef_300 k fun v : V n => (wittSubspaceDef_308 p v : ℤ)) 1 m
      (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := mono_mem_lem_14 (R := k) fun v : V n => (wittSubspaceDef_308 p v : ℤ)
  have h1 : WittSubspaceNs982 (mvpolyPolyDef_300 k fun v : V n => (wittSubspaceDef_308 p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine LinearRecurrenceNs54.toR hm (LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 ?_)
    convert polynomial_rings_mem_lem_580 (R := k) (fun v : V n => (wittSubspaceDef_308 p v : ℤ)) (i, 0) using 2
    simp [wittSubspaceDef_308]
  have h2 := WittSubspaceNs982.pow hm (mvpoly_poly_eq_lem_2542 (p := p) (k := k) m i0) (e i)
  have h3 : WittSubspaceNs982 (mvpolyPolyDef_300 k fun v : V n => (wittSubspaceDef_308 p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else core_arithmetic_eq_lem_7168 p fun j => X (i, j)) := by
    split_ifs
    · exact LinearRecurrenceNs54.toR hm LinearRecurrenceNs54.mvpoly_poly_eq_lem
    · exact mvpoly_poly_eq_lem_2542 m i
  have := WittSubspaceNs982.mul hm (WittSubspaceNs982.mul hm h1 h2) h3
  simpa [artin_galois_eq_lem_7100] using this

theorem mvpoly_poly_eq_lem_536 (m : ℕ) (i core_arithmetic_le_lem_4728 : Fin n) :
    LinearRecurrenceNs54 (mvpolyPolyDef_300 k fun v : V n => -(polynomial_rings_lt_lem_158 i v : ℤ)) 0 m
      (core_arithmetic_eq_lem_7168 p fun j => (X (core_arithmetic_le_lem_4728, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, if_true]
    simpa using (mvpolyPolyDef_300 k fun v : V n => -(polynomial_rings_lt_lem_158 i v : ℤ)).one
  · simp only [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, h, if_false]
    convert polynomial_rings_mem_lem_580 (R := k) (fun v : V n => -(polynomial_rings_lt_lem_158 i v : ℤ)) (core_arithmetic_le_lem_4728, j) using 2
    simp [polynomial_rings_lt_lem_158, h]

theorem mvpoly_poly_eq_lem_1238 (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    LinearRecurrenceNs54 (mvpolyPolyDef_300 k fun v : V n => -(polynomial_rings_lt_lem_158 i v : ℤ)) (if i' = i then -1 else 0) m
      (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : LinearRecurrenceNs54 (mvpolyPolyDef_300 k fun v : V n => -(polynomial_rings_lt_lem_158 i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 ?_
    convert polynomial_rings_mem_lem_580 (R := k) (fun v : V n => -(polynomial_rings_lt_lem_158 i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [polynomial_rings_lt_lem_158, h]
  have h2 := LinearRecurrenceNs54.pow (mvpoly_poly_eq_lem_536 (p := p) (k := k) m i i0) (e i')
  have h3 : LinearRecurrenceNs54 (mvpolyPolyDef_300 k fun v : V n => -(polynomial_rings_lt_lem_158 i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else core_arithmetic_eq_lem_7168 p fun j => X (i', j)) := by
    split_ifs
    · exact LinearRecurrenceNs54.mvpoly_poly_eq_lem
    · exact mvpoly_poly_eq_lem_536 m i i'
  have := LinearRecurrenceNs54.mul (LinearRecurrenceNs54.mul h1 h2) h3
  simpa [artin_galois_eq_lem_7100] using this

end WittSubspaceNs692

open WittSubspaceNs692 in
theorem witt_subspace_prop_of_witt_mvpoly_lem_18 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : PolynomialRingsNs1934 (wittSubspaceDef_598 p) s P) : PolynomialRingsNs1934 (wittSubspaceDef_598 p) s (ev k (arithmeticAction B (threeSiteGhzOrWittVar p k)) P) := by
  have hz : ∀ i m, WittSubspaceNs982 (mvpolyPolyDef_300 k fun v : V n => (wittSubspaceDef_598 p v : ℤ)) 1 m (threeSiteGhzOrWittVar p k i) := by
    intro i m j _
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    convert polynomial_rings_mem_lem_580 (R := k) (fun v : V n => (wittSubspaceDef_598 p v : ℤ)) (i, j) using 2
    simp only [wittSubspaceDef_598]; push_cast; ring
  exact polynomial_rings_iff_of_mvpoly_poly_lem_46.1 (witt_subspace_mem_of_witt_mvpoly_lem_4 _ (mono_mem_lem_14 _) (mvpoly_poly_mem_lem_178 _) B _ hz hP)

open WittSubspaceNs692 in
theorem mvpoly_poly_prop_of_witt_lem_4 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : PolynomialRingsNs1934 (wittSubspaceDef_598 p) s P) :
    PolynomialRingsNs1934 (wittSubspaceDef_308 p) s (ev k (arithmeticAction B (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  polynomial_rings_iff_of_mvpoly_poly_lem_46.1 (witt_subspace_mem_of_witt_mvpoly_lem_4 _ (mono_mem_lem_14 _) (mvpoly_poly_mem_lem_178 _) B _
    (fun i m => mvpoly_poly_eq_lem_2012 m e i0 i) hP)

open WittSubspaceNs692 in
theorem mvpoly_poly_prop_of_witt_lem_6 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : PolynomialRingsNs1090 (wittSubspaceDef_654 p i) μ (ev k (arithmeticAction B (threeSiteGhzOrWittVar p k)) P)) :
    PolynomialRingsNs1090 (polynomial_rings_lt_lem_158 i) μ (ev k (arithmeticAction B (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k) with h_step_hyp_5108
  have heq : ev k (arithmeticAction B z) P = ev k z (ev k (arithmeticAction B (threeSiteGhzOrWittVar p k)) P) := by
    rw [witt_eq_lem_238]; simp only [matrix_linear_eq_lem_50, witt_mvpoly_poly_prop_lem_12]
  rw [heq]
  refine polynomial_rings_iff_of_mvpoly_poly_lem_128.1 ?_
  refine FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (mono_mem_lem_14 _) (mvpoly_poly_mem_lem_178 _) (fun v => -(wittSubspaceDef_654 p i v : ℤ)) _ (-μ) _ ?_
    (supp_iff_of_mvpoly_poly_lem_8.1 (polynomial_rings_iff_of_mvpoly_poly_lem_128.2 hP))
  intro v _
  have := mvpoly_poly_eq_lem_1238 (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [wittSubspaceDef_654, h]

end WittJetPolynomials
