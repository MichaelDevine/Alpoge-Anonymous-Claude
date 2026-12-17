import Proofs.MvPolynomial.MvpolySubmoduleAlgHom8
import Proofs.WittVector.WittMvpolyAlgHom12
import Proofs.NumberField.NumberFieldMvpolyMatrix6

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

namespace WittMvpolyNs9

section aux_sym_3264
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}

theorem witt_lem_18 (c : ℤ) : aux_sym_6310.aux_sym_3264 Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact aux_sym_6310.aux_sym_3264.aux_sym_256
  | succ i ih => push_cast; exact ih.add aux_sym_6310.aux_sym_3264.aux_sym_62
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add aux_sym_6310.aux_sym_3264.aux_sym_62.aux_sym_191

theorem prod_mem_of_witt_finset_lem_2 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, aux_sym_6310.aux_sym_3264 Φ (γ i) m (c i)) : aux_sym_6310.aux_sym_3264 Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact aux_sym_6310.aux_sym_3264.aux_sym_62
  | insert i t aux_sym_4367 ih =>
    rw [Finset.prod_insert aux_sym_4367, Finset.sum_insert aux_sym_4367]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem aeval_of_witt_mvpoly_lem_2 (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, aux_sym_6310.aux_sym_3264 Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    aux_sym_6310.aux_sym_3264 Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : aux_sym_6310.aux_sym_3264 Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    prod_mem_of_witt_finset_lem_2 _ fun n _ => (hU n).pow (a n)
  have h2 := (witt_lem_18 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine aux_sym_6310.aux_sym_3264.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem aeval_of_mvpoly_lem_11 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end aux_sym_3264

section aux_sym_7939
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def aux_sym_9791 : aux_sym_3628 p (AuxStruct24 r) (AuxStruct4 K (auxDef_994 r m)) := fun y => if y = AuxStruct24.aux_decl_275 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_275 + aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_163 r)
    else if y = AuxStruct24.aux_sym_3389 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_3389 + aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_45 r) else aux_sym_3790 p (auxDef_994 r m) K y
def aux_sym_10683 : aux_sym_3628 p (AuxStruct24 r) (AuxStruct4 K (auxDef_994 r m)) := fun y => if y = AuxStruct24.aux_decl_275 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_275 - aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_163 r)
    else if y = AuxStruct24.aux_sym_3389 then aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_3389 - aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_45 r) else aux_sym_3790 p (auxDef_994 r m) K y

theorem aux_eq_lem_3176 : aux_decl_629 p K r m = ev (p := p) K (auxDef_994 r m) (aux_sym_9791 p K r m) := rfl
theorem aux_eq_lem_15507 : auxDef_696 p K r m = ev (p := p) K (auxDef_994 r m) (aux_sym_10683 p K r m) := rfl
end aux_sym_7939

theorem aux_sym_2024 (r : ℕ) : rel r 0 = X AuxStruct24.aux_decl_275 - mvpolyDef_163 r := rfl
theorem aux_eq_lem_7630 (r : ℕ) : rel r 1 = X AuxStruct24.aux_sym_3389 - mvpolyDef_45 r := rfl

theorem aeval_eq_lem_5 {r : ℕ} {A : Type} [CommRing A] {f f' : AuxStruct24 r → A}
    (h : ∀ y, y ≠ AuxStruct24.aux_decl_275 → y ≠ AuxStruct24.aux_sym_3389 → f y = f' y) : aeval f (mvpolyDef_163 r) = aeval f' (mvpolyDef_163 r) ∧ aeval f (mvpolyDef_45 r) = aeval f' (mvpolyDef_45 r) := by
  have hu : ∀ v j, f (AuxStruct24.u v j) = f' (AuxStruct24.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (AuxStruct24.q i) = f' (AuxStruct24.q i) := fun i => h _ (by simp) (by simp)
  have aux_sym_8854 : f AuxStruct24.aux_decl_274 = f' AuxStruct24.aux_decl_274 := h _ (by simp) (by simp)
  have hbe : f AuxStruct24.aux_sym_246 = f' AuxStruct24.aux_sym_246 := h _ (by simp) (by simp)
  constructor <;> simp [mvpolyDef_163, mvpolyDef_45, aux_sym_9569, map_prod, hu, hq, aux_sym_8854, hbe]

end WittMvpolyNs9


namespace WittMvpolyNs9
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def finsetDef_347 (r : ℕ) : Finset (AuxStruct24 r) := {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}
def auxDef_12504 (r : ℕ) (l : AuxStruct24 r) : ℕ := if l ∈ finsetDef_347 r then 1 + 6 * r ^ 4 else 1
def auxDef_3021 (r : ℕ) (l : AuxStruct24 r) : ℕ := if l ∈ finsetDef_347 r then 1 else 0

theorem aux_ne_lem_202 : (AuxStruct24.aux_sym_3389 : AuxStruct24 r) ≠ AuxStruct24.aux_decl_275 := by simp

theorem aux_eq_lem_2074 {y : AuxStruct24 r} (ha : y ≠ AuxStruct24.aux_decl_275) (hb : y ≠ AuxStruct24.aux_sym_3389) : aux_sym_10683 p K r m y = aux_sym_3790 p (auxDef_994 r m) K y := by
  simp [aux_sym_10683, ha, hb]
theorem aux_eq_lem_1188 {y : AuxStruct24 r} (ha : y ≠ AuxStruct24.aux_decl_275) (hb : y ≠ AuxStruct24.aux_sym_3389) : aux_sym_9791 p K r m y = aux_sym_3790 p (auxDef_994 r m) K y := by
  simp [aux_sym_9791, ha, hb]
theorem aeval_eq_lem_51 : aux_sym_10683 p K r m AuxStruct24.aux_decl_275 = aeval (aux_sym_3790 p (auxDef_994 r m) K) (rel r 0) := by
  simp [aux_sym_10683, aux_sym_2024, map_sub]
theorem aeval_eq_lem_62 : aux_sym_10683 p K r m AuxStruct24.aux_sym_3389 = aeval (aux_sym_3790 p (auxDef_994 r m) K) (rel r 1) := by
  simp [aux_sym_10683, aux_eq_lem_7630, map_sub, aux_ne_lem_202]
theorem aeval_eq_lem_67 : aux_sym_9791 p K r m AuxStruct24.aux_decl_275 = aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_decl_275 + aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_163 r) := by
  simp [aux_sym_9791]
theorem aeval_eq_lem_162 : aux_sym_9791 p K r m AuxStruct24.aux_sym_3389 = aux_sym_3790 p (auxDef_994 r m) K AuxStruct24.aux_sym_3389 + aeval (aux_sym_3790 p (auxDef_994 r m) K) (mvpolyDef_45 r) := by
  simp [aux_sym_9791, aux_ne_lem_202]

theorem aux_eq_lem_12381 (Q : AuxStruct4 K (auxDef_994 r m)) : auxDef_696 p K r m (aux_decl_629 p K r m Q) = Q := by
  set φ : AuxStruct4 K (auxDef_994 r m) →+* AuxStruct4 K (auxDef_994 r m) := (auxDef_696 p K r m : AuxStruct4 K (auxDef_994 r m) →+* AuxStruct4 K (auxDef_994 r m)) with hφ
  set U := aux_sym_3790 p (auxDef_994 r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (aux_sym_10683 p K r m l) := fun l => witt_lem_63 (K := K) (dep := auxDef_994 r m) (aux_sym_10683 p K r m) l
  have hR : ∀ R : MvPolynomial (AuxStruct24 r) ℤ, aeval (aux_sym_10683 p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_step_10338
    rw [aeval_of_mvpoly_lem_11 (WittVector.map φ) U R, aeval_of_mvpoly_lem_11 (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← aeval_of_mvpoly_lem_11 (WittVector.truncate (m + 1)) (aux_sym_10683 p K r m) R, h_step_10338]
  have h_step_30107 := (aeval_eq_lem_5 (f := aux_sym_10683 p K r m) (f' := U) fun y ha hb => aux_eq_lem_2074 ha hb)
  have h : ∀ l, WittVector.truncate (auxDef_994 r m l) (aux_sym_3628.map φ (aux_sym_9791 p K r m) l) =
      WittVector.truncate (auxDef_994 r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (aux_sym_9791 p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = AuxStruct24.aux_decl_275
    · subst ha
      rw [aeval_eq_lem_67, map_add, map_add, hR _ h_step_30107.1, hT]
      rw [show aux_sym_10683 p K r m AuxStruct24.aux_decl_275 = U AuxStruct24.aux_decl_275 - aeval U (mvpolyDef_163 r) by simp [aux_sym_10683, U], map_sub, sub_add_cancel]
    by_cases hb : l = AuxStruct24.aux_sym_3389
    · subst hb
      rw [aeval_eq_lem_162, map_add, map_add, hR _ h_step_30107.2, hT]
      rw [show aux_sym_10683 p K r m AuxStruct24.aux_sym_3389 = U AuxStruct24.aux_sym_3389 - aeval U (mvpolyDef_45 r) by simp [aux_sym_10683, U, aux_ne_lem_202], map_sub, sub_add_cancel]
    rw [aux_eq_lem_1188 ha hb, hT, aux_eq_lem_2074 ha hb]
  calc auxDef_696 p K r m (aux_decl_629 p K r m Q) = ev K (auxDef_994 r m) (aux_sym_3628.map φ (aux_sym_9791 p K r m)) Q := by
        rw [aux_eq_lem_3176]; exact aux_eq_lem_16167 _ _ _
    _ = ev K (auxDef_994 r m) U Q := by rw [aux_eq_lem_8218 h]
    _ = Q := aux_eq_lem_5603 Q

theorem coeff_eq_lem_132 (j : ℕ) (hj : j < m + 1) :
    auxDef_696 p K r m (X ⟨(AuxStruct24.aux_decl_275, j), hj⟩) = (auxDef_7047 p K r m 0).coeff j := by
  rw [aux_eq_lem_15507]
  refine (aux_lem_23598 (p := p) (K := K) (dep := auxDef_994 r m) (aux_sym_10683 p K r m) ⟨(AuxStruct24.aux_decl_275, j), hj⟩).trans ?_
  show (aux_sym_10683 p K r m AuxStruct24.aux_decl_275).coeff j = _
  rw [aeval_eq_lem_51]; rfl

theorem coeff_eq_lem_12 (j : ℕ) (hj : j < m + 1) :
    auxDef_696 p K r m (X ⟨(AuxStruct24.aux_sym_3389, j), hj⟩) = (auxDef_7047 p K r m 1).coeff j := by
  rw [aux_eq_lem_15507]
  refine (aux_lem_23598 (p := p) (K := K) (dep := auxDef_994 r m) (aux_sym_10683 p K r m) ⟨(AuxStruct24.aux_sym_3389, j), hj⟩).trans ?_
  show (aux_sym_10683 p K r m AuxStruct24.aux_sym_3389).coeff j = _
  rw [aeval_eq_lem_62]; rfl

theorem aux_eq_lem_1842 (y : AuxStruct24 r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ AuxStruct24.aux_decl_275) (hb : y ≠ AuxStruct24.aux_sym_3389) :
    auxDef_696 p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [aux_eq_lem_15507]
  refine (aux_lem_23598 (p := p) (K := K) (dep := auxDef_994 r m) (aux_sym_10683 p K r m) ⟨(y, j), hj⟩).trans ?_
  show (aux_sym_10683 p K r m y).coeff j = _
  rw [aux_eq_lem_2074 ha hb]
  exact aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079.coeff_eq_lem_45 (p := p) (K := K) (dep := auxDef_994 r m) (l := y) hj

end Main
end WittMvpolyNs9

namespace WittMvpolyNs9
section AuxNs6552
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem mem_of_finset_lem_114 {T : Finset (AuxStruct24 r)} {g : AuxStruct24 r → ℕ} {z : aux_sym_3628 p (AuxStruct24 r) (AuxStruct4 K (auxDef_994 r m))}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) T) (g l) m (z l))
    {A : AuxStruct4 K (auxDef_994 r m)} {γ : ℝ} (hA : A ∈ submoduleDef_45 p (auxDef_994 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (auxDef_994 r m) z A ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := mem_of_alg_hom_coeff_lem_2 (Q := A) (auxDef_1737 p (auxDef_994 r m) K (m + 1) T) AuxNs2270.aux_mono_lem_158 AuxNs2270.alg_hom_mem_lem_33 (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := aux_sym_6919.1 hA a ha
      rw [sum_eq_lem_677] at h2
      have e : ∑ l, (g l : ℝ) * ((aux_sym_8248 p a l : ℝ) * p / (p : ℝ) ^ (auxDef_994 r m l)) =
          (∑ l, (g l : ℝ) * (aux_sym_8248 p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [auxDef_994]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := AuxNs2270.aux_mem_lem_2684 (fun _ => le_rfl) h1
  refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem aux_lem_25494 (T : Finset (AuxStruct24 r)) (l : AuxStruct24 r) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (aux_sym_3790 p (auxDef_994 r m) K l) :=
  (mem_of_finset_lem_39 (p := p) (dep := auxDef_994 r m) (K := K) (n := m + 1) T l m).aux_lem_439 (by split_ifs <;> simp)

theorem finset_lem_84 (l : AuxStruct24 r) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) Finset.univ) 1 m (aux_sym_3790 p (auxDef_994 r m) K l) :=
  (aux_lem_25494 (p := p) (K := K) Finset.univ l).aux_lem_439 (by simp)

theorem mvpoly_le_lem_290 (hr : 2 ≤ r) : (mvpolyDef_163 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvpolyDef_45 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have aux_sym_10896 : mvpolyDef_163 r = X AuxStruct24.aux_decl_275 - rel r 0 := by rw [aux_sym_2024]; ring
  have aux_sym_8738 : mvpolyDef_45 r = X AuxStruct24.aux_sym_3389 - rel r 1 := by rw [aux_eq_lem_7630]; ring
  constructor
  · rw [aux_sym_10896]; refine (totalDegree_sub _ _).trans (max_le ?_ (aux_lem_13069 hr 0).1); rw [totalDegree_X]; exact h1
  · rw [aux_sym_8738]; refine (totalDegree_sub _ _).trans (max_le ?_ (aux_lem_13069 hr 1).1); rw [totalDegree_X]; exact h1

theorem finset_aeval_of_mvpoly_lem (f : MvPolynomial (AuxStruct24 r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (aux_sym_3790 p (auxDef_994 r m) K) f) :=
  (aeval_of_witt_mvpoly_lem_2 AuxNs2270.aux_mono_lem_158 zero_le_one finset_lem_84 f).mono AuxNs2270.aux_mono_lem_158
    (by rw [mul_one]; exact_mod_cast hf)

theorem aux_mem_lem_1059 (hr : 2 ≤ r) (x : ℝ) (Q : AuxStruct4 K (auxDef_994 r m)) (hQ : Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 x) :
    auxDef_696 p K r m Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (aux_sym_10683 p K r m l) := by
    intro l
    by_cases ha : l = AuxStruct24.aux_decl_275
    · subst ha; rw [aeval_eq_lem_51]; exact finset_aeval_of_mvpoly_lem _ (aux_lem_13069 hr 0).1
    by_cases hb : l = AuxStruct24.aux_sym_3389
    · subst hb; rw [aeval_eq_lem_62]; exact finset_aeval_of_mvpoly_lem _ (aux_lem_13069 hr 1).1
    rw [aux_eq_lem_2074 ha hb]
    exact (finset_lem_84 l).mono AuxNs2270.aux_mono_lem_158 h1
  have := AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hz hQ
  rw [aux_eq_lem_15507]
  convert this using 2
  push_cast; ring

theorem aux_lem_31502 (hr : 2 ≤ r) (x y : ℝ) (Q : AuxStruct4 K (auxDef_994 r m)) (hy : 0 ≤ y) (hx : Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 x)
    (hab : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) y) :
    aux_decl_629 p K r m Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (x + 6 * r ^ 4 * y) ∧
      aux_decl_629 p K r m Q ∈ submoduleDef_45 p (auxDef_994 r m) K (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) y := by
  set U := aux_sym_3790 p (auxDef_994 r m) K
  obtain ⟨h_step_30107, hRb⟩ := mvpoly_le_lem_290 hr
  have aux_sym_10106 : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) Finset.univ) (auxDef_12504 r l) m (aux_sym_9791 p K r m l) := by
      intro l
      by_cases ha : l = AuxStruct24.aux_decl_275
      · subst ha
        have hg : ((auxDef_12504 r AuxStruct24.aux_decl_275 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [auxDef_12504, finsetDef_347]
        rw [hg, aeval_eq_lem_67]
        refine ((finset_lem_84 _).mono AuxNs2270.aux_mono_lem_158 (by linarith)).add
          ((finset_aeval_of_mvpoly_lem (mvpolyDef_163 r) h_step_30107).mono AuxNs2270.aux_mono_lem_158 (by push_cast; linarith))
      by_cases hb : l = AuxStruct24.aux_sym_3389
      · subst hb
        have hg : ((auxDef_12504 r AuxStruct24.aux_sym_3389 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [auxDef_12504, finsetDef_347]
        rw [hg, aeval_eq_lem_162]
        refine ((finset_lem_84 _).mono AuxNs2270.aux_mono_lem_158 (by linarith)).add
          ((finset_aeval_of_mvpoly_lem (mvpolyDef_45 r) hRb).mono AuxNs2270.aux_mono_lem_158 (by push_cast; linarith))
      have hg : ((auxDef_12504 r l : ℕ) : ℤ) = 1 := by simp [auxDef_12504, finsetDef_347, ha, hb]
      rw [hg, aux_eq_lem_1188 ha hb]
      exact finset_lem_84 l
    have hA : Q ∈ submoduleDef_45 p (auxDef_994 r m) K (fun l => ((auxDef_12504 r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine aux_sym_6919.2 fun a ha => ?_
      have h1 := aux_sym_6919.1 hx a ha
      have h2 := aux_sym_6919.1 hab a ha
      have e : aux_sym_377 p (fun l => ((auxDef_12504 r l : ℕ) : ℝ)) a = aux_sym_377 p 1 a + 6 * (r : ℝ) ^ 4 * aux_sym_377 p (aux_sym_5845 {AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389}) a := by
        rw [sum_eq_lem_677, sum_eq_lem_677, sum_eq_lem_677, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) <;> simp [auxDef_12504, finsetDef_347, aux_sym_5845, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := mem_of_finset_lem_114 hz hA
    rw [AuxNs2270.finset_eq_lem_42] at this
    rw [aux_eq_lem_3176]; exact this
  · set U' : AuxStruct24 r → WittVector p (AuxStruct4 K (auxDef_994 r m)) := fun s => if s ∈ finsetDef_347 r then 0 else U s
    have hU' : ∀ s, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) (finsetDef_347 r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ finsetDef_347 r
      · simp only [U', if_pos hs]; exact aux_sym_6310.aux_sym_3264.aux_sym_256
      · simp only [U', if_neg hs]; exact (aux_lem_25494 (finsetDef_347 r) s).aux_lem_439 (by simp [hs])
    have hcong : ∀ y, y ≠ AuxStruct24.aux_decl_275 → y ≠ AuxStruct24.aux_sym_3389 → U y = U' y := fun y ha hb => by simp [U', finsetDef_347, ha, hb]
    have h0 : ∀ R : MvPolynomial (AuxStruct24 r) ℤ, aeval U R = aeval U' R →
        aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) (finsetDef_347 r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (aeval_of_witt_mvpoly_lem_2 AuxNs2270.aux_mono_lem_158 le_rfl hU' R).mono AuxNs2270.aux_mono_lem_158 (by simp)
    have hc := aeval_eq_lem_5 hcong
    have hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_994 r m) K (m + 1) (finsetDef_347 r)) (auxDef_3021 r l) m (aux_sym_9791 p K r m l) := by
      intro l
      by_cases ha : l = AuxStruct24.aux_decl_275
      · subst ha
        have hg : ((auxDef_3021 r AuxStruct24.aux_decl_275 : ℕ) : ℤ) = 1 := by simp [auxDef_3021, finsetDef_347]
        rw [hg, aeval_eq_lem_67]
        exact ((aux_lem_25494 (finsetDef_347 r) _).aux_lem_439 (by simp [finsetDef_347])).add (h0 _ hc.1)
      by_cases hb : l = AuxStruct24.aux_sym_3389
      · subst hb
        have hg : ((auxDef_3021 r AuxStruct24.aux_sym_3389 : ℕ) : ℤ) = 1 := by simp [auxDef_3021, finsetDef_347]
        rw [hg, aeval_eq_lem_162]
        exact ((aux_lem_25494 (finsetDef_347 r) _).aux_lem_439 (by simp [finsetDef_347])).add (h0 _ hc.2)
      rw [aux_eq_lem_1188 ha hb]
      exact (aux_lem_25494 (finsetDef_347 r) l).aux_lem_439 (by simp [auxDef_3021])
    have hw : (fun l => ((auxDef_3021 r l : ℕ) : ℝ)) = aux_sym_5845 (finsetDef_347 r) := by
      funext l; simp only [auxDef_3021, aux_sym_5845]; split_ifs <;> simp
    have := mem_of_finset_lem_114 hz (hw ▸ hab)
    rw [aux_eq_lem_3176]; exact this

end AuxNs6552
end WittMvpolyNs9

theorem aux_lem_19929 : primeCoeffDef_8 := by
  intro p _ r m hr
  refine ⟨fun Q => WittMvpolyNs9.aux_eq_lem_12381 Q, fun j hj => ⟨WittMvpolyNs9.coeff_eq_lem_132 j hj, WittMvpolyNs9.coeff_eq_lem_12 j hj⟩,
    fun y j hj ha hb => WittMvpolyNs9.aux_eq_lem_1842 y j hj ha hb, fun x Q _ hQ => WittMvpolyNs9.aux_mem_lem_1059 hr x Q hQ,
    fun x y Q hy hx hab => WittMvpolyNs9.aux_lem_31502 hr x y Q hy hx hab⟩

end aux_sym_5167.A
