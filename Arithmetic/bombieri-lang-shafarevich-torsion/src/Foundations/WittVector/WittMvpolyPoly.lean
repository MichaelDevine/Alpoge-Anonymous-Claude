module
public import Foundations.WittVector.WittMvpolyPolyEq3
public import Foundations.WittVector.WittMvpolyPoly4

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace WittMvpolyNs15
def mvpolySubalgebraDef_6 (k : Type*) [Field k] (n m : ℕ) : aux_sym_6440 (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem iff_of_mvpoly_lem_20 {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (mvpolySubalgebraDef_6 k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem aux_mono_lem_82 (m : ℕ) : Monotone (mvpolySubalgebraDef_6 k n m).F := fun _ _ _ => le_rfl

theorem mvpoly_alg_hom_mem_lem_7 (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (mvpolySubalgebraDef_6 k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem mvpoly_mem_lem_21 {m : ℕ} {v : V n} (aux_sym_6589 : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (mvpolySubalgebraDef_6 k n m).F x :=
  iff_of_mvpoly_lem_20.2 (X_mem_supported.2 aux_sym_6589)

theorem mvpoly_lem_12 (m : ℕ) (i : Fin n) :
    aux_sym_3264 (mvpolySubalgebraDef_6 k n m) 0 m (aux_sym_3211 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [aux_sym_3211, WittVector.coeff_mk, h, if_true]
    exact (mvpolySubalgebraDef_6 k n m).one |> fun h1 => by simpa using h1
  · simp only [aux_sym_3211, WittVector.coeff_mk, h, if_false]
    exact mvpoly_mem_lem_21 hj _

theorem mvpoly_lem_182 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    aux_sym_3264 (mvpolySubalgebraDef_6 k n m) 0 m (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : aux_sym_3264 (mvpolySubalgebraDef_6 k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    aux_sym_3264.aux_sym_8355 (mvpoly_mem_lem_21 (Nat.zero_le m) 0)
  have h2 := aux_sym_3264.pow (mvpoly_lem_12 (p := p) (k := k) m i0) (e i)
  have h3 : aux_sym_3264 (mvpolySubalgebraDef_6 k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else aux_sym_3211 p fun j => X (i, j)) := by
    split_ifs
    · exact aux_sym_3264.aux_sym_62
    · exact mvpoly_lem_12 m i
  have := aux_sym_3264.mul (aux_sym_3264.mul h1 h2) h3
  simpa [aux_sym_7565] using this

end WittMvpolyNs15

open WittMvpolyNs15 in
theorem le_of_witt_mvpoly_lem_2 {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (aux_sym_47 B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, aux_sym_3264 (mvpolySubalgebraDef_6 k n m) 0 m (z i) := fun i j hj => iff_of_mvpoly_lem_20.2 (hz i j hj)
  have hact := fun i => aux_sym_3264.aux_sym_47 (mvpoly_alg_hom_mem_lem_7 m) B hz' i
  have : ev k (aux_sym_47 B z) P ∈ (mvpolySubalgebraDef_6 k n m).F 0 := by
    refine aux_sym_6440.aeval_of_mvpoly_alg_hom_lem (mvpolySubalgebraDef_6 k n m) (aux_mono_lem_82 m) (mvpoly_alg_hom_mem_lem_7 m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v aux_sym_6589
      have aux_sym_3543 : v.2 ≤ m := (mem_supported.1 hP) aux_sym_6589
      exact iff_of_mvpoly_lem_20.2 (iff_of_mvpoly_lem_20.1 (hact v.1 v.2 aux_sym_3543))
    · intro a _; simp [Finsupp.weight_apply]
  exact iff_of_mvpoly_lem_20.1 this

theorem coeff_le_lem_49 (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (aux_sym_3790 p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [aux_sym_3790, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open WittMvpolyNs15 in
theorem mvpoly_coeff_le_lem_36 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  iff_of_mvpoly_lem_20.1 (mvpoly_lem_182 m e i0 i j hj)

namespace WittMvpolyNs15
variable {s : ℕ}

theorem mem_of_witt_mvpoly_lem_9 (Φ : aux_sym_6440 (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, AuxNs5581 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : AuxNs5760 (aux_sym_6277 p) s P) :
    ev k (aux_sym_47 B z) P ∈ Φ.F s := by
  refine aux_sym_6440.aeval_of_mvpoly_alg_hom_lem Φ hm hk (fun v => (aux_sym_6277 p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := AuxNs5581.aux_sym_47 hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [aux_sym_6277]; push_cast; ring
  · intro a ha
    rw [finsupp_eq_lem_164 (w := aux_sym_6277 p)]
    exact_mod_cast hP a ha

theorem mvpoly_alg_hom_mem_lem_6 (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvpolyFinsetFinsuppDef_3 k u).F 0 := by
  rw [algebraMap_eq]; exact aux_mem_lem_2219 u c

theorem mvpoly_lem_311 (m : ℕ) (i : Fin n) :
    AuxNs5581 (mvpolyFinsetFinsuppDef_3 k fun v : V n => (aux_sym_3039 p v : ℤ)) 0 m
      (aux_sym_3211 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [aux_sym_3211, WittVector.coeff_mk, if_true]
    simpa using (mvpolyFinsetFinsuppDef_3 k fun v : V n => (aux_sym_3039 p v : ℤ)).one
  · simp only [aux_sym_3211, WittVector.coeff_mk, h, if_false]
    convert aux_mem_lem_2527 (R := k) (fun v : V n => (aux_sym_3039 p v : ℤ)) (i, j) using 2
    simp [aux_sym_3039, h]

theorem mvpoly_lem_241 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    AuxNs5581 (mvpolyFinsetFinsuppDef_3 k fun v : V n => (aux_sym_3039 p v : ℤ)) 1 m
      (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := aux_mono_lem_153 (R := k) fun v : V n => (aux_sym_3039 p v : ℤ)
  have h1 : AuxNs5581 (mvpolyFinsetFinsuppDef_3 k fun v : V n => (aux_sym_3039 p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine aux_sym_3264.toR hm (aux_sym_3264.aux_sym_8355 ?_)
    convert aux_mem_lem_2527 (R := k) (fun v : V n => (aux_sym_3039 p v : ℤ)) (i, 0) using 2
    simp [aux_sym_3039]
  have h2 := AuxNs5581.pow hm (mvpoly_lem_311 (p := p) (k := k) m i0) (e i)
  have h3 : AuxNs5581 (mvpolyFinsetFinsuppDef_3 k fun v : V n => (aux_sym_3039 p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else aux_sym_3211 p fun j => X (i, j)) := by
    split_ifs
    · exact aux_sym_3264.toR hm aux_sym_3264.aux_sym_62
    · exact mvpoly_lem_311 m i
  have := AuxNs5581.mul hm (AuxNs5581.mul hm h1 h2) h3
  simpa [aux_sym_7565] using this

theorem mvpoly_lem_67 (m : ℕ) (i aux_sym_7635 : Fin n) :
    aux_sym_3264 (mvpolyFinsetFinsuppDef_3 k fun v : V n => -(aux_sym_6643 i v : ℤ)) 0 m
      (aux_sym_3211 p fun j => (X (aux_sym_7635, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [aux_sym_3211, WittVector.coeff_mk, if_true]
    simpa using (mvpolyFinsetFinsuppDef_3 k fun v : V n => -(aux_sym_6643 i v : ℤ)).one
  · simp only [aux_sym_3211, WittVector.coeff_mk, h, if_false]
    convert aux_mem_lem_2527 (R := k) (fun v : V n => -(aux_sym_6643 i v : ℤ)) (aux_sym_7635, j) using 2
    simp [aux_sym_6643, h]

theorem mvpoly_eq_lem_105 (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    aux_sym_3264 (mvpolyFinsetFinsuppDef_3 k fun v : V n => -(aux_sym_6643 i v : ℤ)) (if i' = i then -1 else 0) m
      (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : aux_sym_3264 (mvpolyFinsetFinsuppDef_3 k fun v : V n => -(aux_sym_6643 i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine aux_sym_3264.aux_sym_8355 ?_
    convert aux_mem_lem_2527 (R := k) (fun v : V n => -(aux_sym_6643 i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [aux_sym_6643, h]
  have h2 := aux_sym_3264.pow (mvpoly_lem_67 (p := p) (k := k) m i i0) (e i')
  have h3 : aux_sym_3264 (mvpolyFinsetFinsuppDef_3 k fun v : V n => -(aux_sym_6643 i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else aux_sym_3211 p fun j => X (i', j)) := by
    split_ifs
    · exact aux_sym_3264.aux_sym_62
    · exact mvpoly_lem_67 m i i'
  have := aux_sym_3264.mul (aux_sym_3264.mul h1 h2) h3
  simpa [aux_sym_7565] using this

end WittMvpolyNs15

open WittMvpolyNs15 in
theorem of_witt_mvpoly_lem_5 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : AuxNs5760 (aux_sym_6277 p) s P) : AuxNs5760 (aux_sym_6277 p) s (ev k (aux_sym_47 B (aux_sym_3790 p k)) P) := by
  have hz : ∀ i m, AuxNs5581 (mvpolyFinsetFinsuppDef_3 k fun v : V n => (aux_sym_6277 p v : ℤ)) 1 m (aux_sym_3790 p k i) := by
    intro i m j _
    simp only [aux_sym_3790, WittVector.coeff_mk]
    convert aux_mem_lem_2527 (R := k) (fun v : V n => (aux_sym_6277 p v : ℤ)) (i, j) using 2
    simp only [aux_sym_6277]; push_cast; ring
  exact iff_of_mvpoly_lem_13.1 (mem_of_witt_mvpoly_lem_9 _ (aux_mono_lem_153 _) (mvpoly_alg_hom_mem_lem_6 _) B _ hz hP)

open WittMvpolyNs15 in
theorem mvpoly_of_witt_matrix_lem (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : AuxNs5760 (aux_sym_6277 p) s P) :
    AuxNs5760 (aux_sym_3039 p) s (ev k (aux_sym_47 B (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  iff_of_mvpoly_lem_13.1 (mem_of_witt_mvpoly_lem_9 _ (aux_mono_lem_153 _) (mvpoly_alg_hom_mem_lem_6 _) B _
    (fun i m => mvpoly_lem_241 m e i0 i) hP)

open WittMvpolyNs15 in
theorem mvpoly_of_witt_matrix_lem_2 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : AuxNs3256 (aux_sym_6729 p i) μ (ev k (aux_sym_47 B (aux_sym_3790 p k)) P)) :
    AuxNs3256 (aux_sym_6643 i) μ (ev k (aux_sym_47 B (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k) with h_step_4499
  have heq : ev k (aux_sym_47 B z) P = ev k z (ev k (aux_sym_47 B (aux_sym_3790 p k)) P) := by
    rw [aux_eq_lem_16167]; simp only [aux_lem_148, witt_lem_55]
  rw [heq]
  refine iff_of_mvpoly_lem_40.1 ?_
  refine aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ (aux_mono_lem_153 _) (mvpoly_alg_hom_mem_lem_6 _) (fun v => -(aux_sym_6729 p i v : ℤ)) _ (-μ) _ ?_
    (finsupp_iff_of_mvpoly_lem_3.1 (iff_of_mvpoly_lem_40.2 hP))
  intro v _
  have := mvpoly_eq_lem_105 (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [aux_sym_6729, h]

end aux_sym_6310
