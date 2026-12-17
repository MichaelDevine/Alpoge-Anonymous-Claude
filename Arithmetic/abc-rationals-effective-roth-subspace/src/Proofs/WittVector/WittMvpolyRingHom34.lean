import Proofs.MvPolynomial.MvpolySubmoduleAlgHom13
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.MvPolynomial.MvpolyMatrixFinset13

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section h_step_20493

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}

private theorem witt_lem_18 (c : ℤ) : aux_sym_6310.aux_sym_3264 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using aux_sym_6310.aux_sym_3264.aux_sym_256
  | succ i ih => push_cast; exact ih.add aux_sym_6310.aux_sym_3264.aux_sym_62
  | pred i ih => simpa [sub_eq_add_neg] using ih.add aux_sym_6310.aux_sym_3264.aux_sym_62.aux_sym_191

private theorem prod_mem_of_witt_finset_lem_2 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, aux_sym_6310.aux_sym_3264 Φ (γ i) m (c i)) : aux_sym_6310.aux_sym_3264 Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_sym_6310.aux_sym_3264.aux_sym_62
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem aeval_of_witt_mvpoly_lem_2 (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, aux_sym_6310.aux_sym_3264 Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    aux_sym_6310.aux_sym_3264 Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : aux_sym_6310.aux_sym_3264 Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    prod_mem_of_witt_finset_lem_2 _ fun n _ => (hU n).pow (a n)
  have h2 := (witt_lem_18 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact aux_sym_6310.aux_sym_3264.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end h_step_20493

private theorem aeval_of_mvpoly_lem_11 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def aevalDef_36 : aux_sym_3628 p (aux_sym_5167.aux_sym_349.AuxStruct24 r) (AuxStruct4 K (auxDef_10575 r m)) := fun y =>
  if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 then
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 + aeval (aux_sym_3790 p (auxDef_10575 r m) K) (mvpolyDef_78
            r)
  else if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 then
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 + aeval (aux_sym_3790 p (auxDef_10575 r m) K) (mvpolyDef_289
            r)
  else aux_sym_3790 p (auxDef_10575 r m) K y

private def aevalDef_4 : aux_sym_3628 p (aux_sym_5167.aux_sym_349.AuxStruct24 r) (AuxStruct4 K (auxDef_10575 r m)) := fun y =>
  if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 then
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 - aeval (aux_sym_3790 p (auxDef_10575 r m) K) (mvpolyDef_78
            r)
  else if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 then
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 - aeval (aux_sym_3790 p (auxDef_10575 r m) K) (mvpolyDef_289
            r)
  else aux_sym_3790 p (auxDef_10575 r m) K y

private theorem aux_eq_lem_5432 :
    aux_decl_629 p K r m = ev (p := p) K (auxDef_10575 r m) (aevalDef_36 p K r m) := rfl

private theorem aux_eq_lem_13035 :
    algHomAevalDef_3 p K r m = ev (p := p) K (auxDef_10575 r m) (aevalDef_4 p K r m) := rfl

end Points

private theorem aux_sym_1075 (r : ℕ) : aux_sym_5167.aux_sym_349.rel r 0 = X aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 - mvpolyDef_78 r := rfl

private theorem aux_lem_32056 (r : ℕ) : aux_sym_5167.aux_sym_349.rel r 1 = X aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 - mvpolyDef_289 r := rfl

private theorem aeval_eq_lem_33 {r : ℕ} {A : Type} [CommRing A] {f f' : aux_sym_5167.aux_sym_349.AuxStruct24 r → A}
    (h : ∀ y, y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 → y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 → f y = f' y) :
    aeval f (mvpolyDef_78 r) = aeval f' (mvpolyDef_78 r) ∧
      aeval f (mvpolyDef_289 r) = aeval f' (mvpolyDef_289 r) := by
  have hu : ∀ v j, f (aux_sym_5167.aux_sym_349.AuxStruct24.u v j) = f' (aux_sym_5167.aux_sym_349.AuxStruct24.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (aux_sym_5167.aux_sym_349.AuxStruct24.q i) = f' (aux_sym_5167.aux_sym_349.AuxStruct24.q i) :=
      fun i => h _ (by simp) (by simp)
  have aux_sym_8854 : f aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 = f' aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 := h _ (by simp) (by simp)
  have hbe : f aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 = f' aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 := h _ (by simp) (by simp)
  constructor <;> simp [mvpolyDef_78, mvpolyDef_289, aux_sym_5167.aux_sym_349.aux_sym_9569, map_prod, hu, hq, aux_sym_8854, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem aux_eq_lem_10934 {y : aux_sym_5167.aux_sym_349.AuxStruct24 r} (ha : y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275) (hb : y ≠
    aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389) :
    aevalDef_36 p K r m y = aux_sym_3790 p (auxDef_10575 r m) K y ∧
      aevalDef_4 p K r m y = aux_sym_3790 p (auxDef_10575 r m) K y := by
  simp [aevalDef_36, aevalDef_4, ha, hb]

private theorem aux_eq_lem_4585 :
    aevalDef_4 p K r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 = aevalDef_23 p K r m 0 := by
  simp [aevalDef_4, aevalDef_23, aux_sym_1075, map_sub]

private theorem aux_eq_lem_13334 :
    aevalDef_4 p K r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 = aevalDef_23 p K r m 1 := by
  simp [aevalDef_4, aevalDef_23, aux_lem_32056, map_sub]

end Points

theorem eq_of_prime_lem_127 (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)) :
    algHomAevalDef_3 p (aux_sym_7932 p) r m (aux_decl_629 p (aux_sym_7932 p) r m Q) = Q := by
  set K := aux_sym_7932 p
  set φ : AuxStruct4 K (auxDef_10575 r m) →+* AuxStruct4 K (auxDef_10575 r m) := (algHomAevalDef_3 p K r m).toRingHom
  set U := aux_sym_3790 p (auxDef_10575 r m) K
  set z := aevalDef_4 p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := witt_lem_63 (K := K) z
  have hR : ∀ R : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_step_10338
    rw [aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11 (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← aeval_of_mvpoly_lem_11 (WittVector.truncate (m + 1)) z R, h_step_10338]
  have hc := aeval_eq_lem_33 (f := z) (f' := U) fun y ha hb =>
    (aux_eq_lem_10934 ha hb).2
  have h : ∀ l, WittVector.truncate (auxDef_10575 r m l) (aux_sym_3628.map φ (aevalDef_36 p K r m) l) =
      WittVector.truncate (auxDef_10575 r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (aevalDef_36 p K r m l)) = _
    by_cases ha : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275
    · subst ha
      rw [show aevalDef_36 p K r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 = U aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 + aeval U
          (mvpolyDef_78 r) by simp [aevalDef_36, U],
        map_add, map_add, hR _ hc.1, hT,
        show z aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 = U aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 - aeval U (mvpolyDef_78 r)
            by simp [z, aevalDef_4, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389
    · subst hb
      rw [show aevalDef_36 p K r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 = U aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 + aeval U
          (mvpolyDef_289 r) by
          simp [aevalDef_36, U],
        map_add, map_add, hR _ hc.2, hT,
        show z aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 = U aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 - aeval U (mvpolyDef_289 r)
            by simp [z, aevalDef_4, U],
        map_sub, sub_add_cancel]
    rw [(aux_eq_lem_10934 ha hb).1, hT]
    exact congrArg _ (aux_eq_lem_10934 ha hb).2
  calc algHomAevalDef_3 p K r m (aux_decl_629 p K r m Q)
      = ev K (auxDef_10575 r m) (aux_sym_3628.map φ (aevalDef_36 p K r m)) Q := by
        rw [aux_eq_lem_5432]; exact aux_eq_lem_16167 _ _ _
    _ = ev K (auxDef_10575 r m) U Q := by rw [aux_eq_lem_8218 h]
    _ = Q := aux_eq_lem_5603 Q

theorem coeff_eq_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    algHomAevalDef_3 p (aux_sym_7932 p) r m (X ⟨(aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, j), hj⟩) = (aevalDef_23 p _ r m 0).coeff
        j := by
  refine (aux_lem_23598 (p := p) (K := aux_sym_7932 p) (dep := auxDef_10575 r m) _ ⟨(aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, j),
      hj⟩).trans ?_
  change (aevalDef_4 p (aux_sym_7932 p) r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275).coeff j = _
  rw [aux_eq_lem_4585]

theorem coeff_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    algHomAevalDef_3 p (aux_sym_7932 p) r m (X ⟨(aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, j), hj⟩) = (aevalDef_23 p _ r m 1).coeff
        j := by
  refine (aux_lem_23598 (p := p) (K := aux_sym_7932 p) (dep := auxDef_10575 r m) _ ⟨(aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, j),
      hj⟩).trans ?_
  change (aevalDef_4 p (aux_sym_7932 p) r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389).coeff j = _
  rw [aux_eq_lem_13334]

theorem eq_of_prime_lem_55 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275) (hb : y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389) :
    algHomAevalDef_3 p (aux_sym_7932 p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (aux_lem_23598 (p := p) (K := aux_sym_7932 p) (dep := auxDef_10575 r m) _ ⟨(y, j), hj⟩).trans ?_
  change (aevalDef_4 p (aux_sym_7932 p) r m y).coeff j = _
  rw [(aux_eq_lem_10934 ha hb).2]
  exact AuxNs5079.coeff_eq_lem_45 (p := p) (K := aux_sym_7932 p) (dep := auxDef_10575 r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem mem_of_finset_lem_53 {T : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)} {g : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℕ}
    {z : aux_sym_3628 p (aux_sym_5167.aux_sym_349.AuxStruct24 r) (AuxStruct4 K (auxDef_10575 r m))}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) T) (g l) m (z l))
    {A : AuxStruct4 K (auxDef_10575 r m)} {γ : ℝ}
    (hA : A ∈ submoduleDef_45 p (auxDef_10575 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (auxDef_10575 r m) z A ∈ submoduleDef_45 p (auxDef_10575 r m) K (aux_sym_5845 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := mem_of_alg_hom_coeff_lem_2 (Q := A) (auxDef_1737 p (auxDef_10575 r m) K (m + 1) T)
    AuxNs2270.aux_mono_lem_158 AuxNs2270.alg_hom_mem_lem_33 (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := aux_sym_6919.1 hA a ha
      rw [sum_eq_lem_677] at h2
      have e : ∑ l, (g l : ℝ) * ((aux_sym_8248 p a l : ℝ) * p / (p : ℝ) ^ (auxDef_10575 r m l)) =
          (∑ l, (g l : ℝ) * (aux_sym_8248 p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine aux_sym_6919.2 fun a ha =>
    (aux_sym_6919.1 (AuxNs2270.aux_mem_lem_2684 (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem aux_lem_25494 (T : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) (l : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (aux_sym_3790 p (auxDef_10575 r m) K l) :=
  (mem_of_finset_lem_39 (p := p) (K := K) T l m).aux_lem_439 (by split_ifs <;> simp)

private theorem finset_lem_84 (l : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (auxDef_10575 r m) K l) := by
  simpa using aux_lem_25494 (p := p) (K := K) (m := m) Finset.univ l

private theorem finset_aeval_of_mvpoly_lem_2 (f : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) Finset.univ) c m
      (aeval (aux_sym_3790 p (auxDef_10575 r m) K) f) :=
  (aeval_of_witt_mvpoly_lem_2 AuxNs2270.aux_mono_lem_158 zero_le_one finset_lem_84 f).mono
    AuxNs2270.aux_mono_lem_158 (by rw [mul_one]; exact_mod_cast hf)

private theorem mvpoly_le_lem_259 (hr : 2 ≤ r) :
    (mvpolyDef_78 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvpolyDef_289 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show mvpolyDef_78 r = X aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 - aux_sym_5167.aux_sym_349.rel r 0 by rw [aux_sym_1075]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (aux_lem_19341 hr 0).1)
  · rw [show mvpolyDef_289 r = X aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 - aux_sym_5167.aux_sym_349.rel r 1 by rw [aux_lem_32056]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (aux_lem_19341 hr 1).1)

end Degrees

theorem mem_of_prime_lem_36 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)) (hQ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ 1 x) :
    algHomAevalDef_3 p (aux_sym_7932 p) r m Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) (aux_sym_7932 p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (aevalDef_4 p (aux_sym_7932 p) r m l) := by
    intro l
    by_cases ha : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275
    · subst ha; rw [aux_eq_lem_4585]; exact finset_aeval_of_mvpoly_lem_2 _ (aux_lem_19341 hr 0).1
    by_cases hb : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389
    · subst hb; rw [aux_eq_lem_13334]; exact finset_aeval_of_mvpoly_lem_2 _ (aux_lem_19341 hr 1).1
    rw [(aux_eq_lem_10934 ha hb).2]
    exact finset_lem_84 l |>.mono AuxNs2270.aux_mono_lem_158 h1
  have := AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hz hQ
  rw [aux_eq_lem_13035]
  convert this using 2
  push_cast; ring

theorem mem_of_prime_lem_73 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)) (hy : 0 ≤ y) (hx : Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ 1 x)
    (hQ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) y) :
    aux_decl_629 p (aux_sym_7932 p) r m Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      aux_decl_629 p (aux_sym_7932 p) r m Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275,
          aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) y := by
  set K := aux_sym_7932 p
  set T : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r) := {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}
  set U := aux_sym_3790 p (auxDef_10575 r m) K
  set z := aevalDef_36 p K r m
  obtain ⟨hA, hB⟩ := mvpoly_le_lem_259 hr
  rw [aux_eq_lem_5432]
  constructor
  ·
    set g : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := finset_lem_84 (p := p) (K := K) (m := m) l
      by_cases ha : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275
      · subst ha
        simp only [g, z, aevalDef_36, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono AuxNs2270.aux_mono_lem_158 (by simp)).add
          ((finset_aeval_of_mvpoly_lem_2 _ hA).mono AuxNs2270.aux_mono_lem_158 (by simp))
      by_cases hb : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389
      · subst hb
        simp only [g, z, aevalDef_36, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono AuxNs2270.aux_mono_lem_158 (by simp)).add
          ((finset_aeval_of_mvpoly_lem_2 _ hB).mono AuxNs2270.aux_mono_lem_158 (by simp))
      simpa [g, z, T, ha, hb, (aux_eq_lem_10934 ha hb).1] using hU
    have hg : Q ∈ submoduleDef_45 p (auxDef_10575 r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine aux_sym_6919.2 fun a ha => ?_
      have e : aux_sym_377 p (fun l => (g l : ℝ)) a = aux_sym_377 p 1 a + 6 * (r : ℝ) ^ 4 * aux_sym_377 p (aux_sym_5845 T) a := by
        rw [sum_eq_lem_677, sum_eq_lem_677, sum_eq_lem_677, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, aux_sym_5845, hl]; ring
        · simp [g, aux_sym_5845, hl]
      rw [e]
      have := aux_sym_6919.1 hx a ha
      have := aux_sym_6919.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [AuxNs2270.finset_eq_lem_42] using mem_of_finset_lem_53 hz hg
  ·
    set U' : aux_sym_5167.aux_sym_349.AuxStruct24 r → WittVector p (AuxStruct4 K (auxDef_10575 r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using aux_sym_6310.aux_sym_3264.aux_sym_256
      · simpa [U', hs] using aux_lem_25494 (p := p) (K := K) (m := m) T s
    have hc := aeval_eq_lem_33 (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) ℤ, aeval U R = aeval U' R →
        aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (aeval_of_witt_mvpoly_lem_2 AuxNs2270.aux_mono_lem_158 le_rfl hU' R).mono AuxNs2270.aux_mono_lem_158 (by simp)
    set w : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275
      · subst ha
        simpa [w, z, aevalDef_36, T] using
          (aux_lem_25494 (p := p) (K := K) (m := m) T aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275).add (h0 _ hc.1)
      by_cases hb : l = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389
      · subst hb
        simpa [w, z, aevalDef_36, T, ha] using
          (aux_lem_25494 (p := p) (K := K) (m := m) T aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389).add (h0 _ hc.2)
      simpa [w, z, (aux_eq_lem_10934 ha hb).1] using aux_lem_25494 (p := p) (K := K) (m := m) T l
    refine mem_of_finset_lem_53 (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, aux_sym_5845]
    split_ifs <;> simp

end aux_sym_4781.AuxNs2318
