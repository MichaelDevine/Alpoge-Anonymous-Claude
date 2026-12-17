import Proofs.MvPolynomial.MvpolyPrimeCoeff2
import Proofs.WittVector.WittMvpolyAlgHom5

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_step_5712 : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem sum_eq_lem_862 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem aux_eq_lem_15864 (c : ℝ) (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun l => c * ω l) a = c * aux_sym_377 p ω a := by
  rw [sum_eq_lem_862, sum_eq_lem_862, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem aux_mem_lem_1244 (ω : ι → ℝ) (x : K) : (C x : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω 0 := by
  classical
  refine aux_iff_lem_956.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [aux_sym_377]
  · exact absurd rfl hb

theorem aux_mem_lem_1791 (ω : ι → ℝ) (a : aux_sym_87 dep) (x : K) :
    (monomial a x : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (aux_sym_377 p ω a) :=
  aux_iff_lem_956.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem aux_mem_lem_1521 {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_85 p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ submoduleDef_52 p dep K ω γ' :=
  aux_iff_lem_1923.2 fun b hb => by rw [aux_iff_lem_956.1 hQ b hb]; exact h

theorem aux_mem_lem_2085 {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_85 p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun b hb => by rw [aux_iff_lem_956.1 hQ b hb]; exact h

theorem aux_sym_3449 {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans h

theorem aux_mem_lem_1886 {ω ω' : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω' γ :=
  aux_sym_6919.2 fun b hb => (aux_lem_31732 hω b).trans (aux_sym_6919.1 hQ b hb)

theorem sum_prod_mem_of_finset_lem_20 {β : Type} (s : Finset β) (f : β → AuxStruct4 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ submoduleDef_85 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ submoduleDef_85 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact aux_mem_lem_1244 ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact aux_mem_lem_745 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem prod_mem_lem_31 {β : Type} (s : Finset β) (f : β → AuxStruct4 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ submoduleDef_45 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ submoduleDef_45 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact aux_mem_lem_2085 (aux_mem_lem_1244 ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact aux_sym_3570 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem aeval_mem_lem_12 (φ : aux_sym_384 dep → AuxStruct4 K h_step_5712) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDef_85 p h_step_5712 K ω (c v.1.1 * aux_sym_3308 p v)) (a : aux_sym_87 dep) (x : K) :
    aeval φ (monomial a x) ∈ submoduleDef_85 p h_step_5712 K ω (aux_sym_377 p c a) := by
  rw [aeval_monomial, sum_eq_lem_862, Finsupp.prod, algebraMap_eq]
  have h := aux_mem_lem_745 (aux_mem_lem_1244 (p := p) ω x) (sum_prod_mem_of_finset_lem_20 a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * aux_sym_3308 p v)) fun v _ => aux_mem_lem_1686 (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_mem_lem (φ : aux_sym_384 dep → AuxStruct4 K h_step_5712) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDef_45 p h_step_5712 K ω (c v.1.1 * aux_sym_3308 p v)) (a : aux_sym_87 dep) (x : K) :
    aeval φ (monomial a x) ∈ submoduleDef_45 p h_step_5712 K ω (aux_sym_377 p c a) := by
  rw [aeval_monomial, sum_eq_lem_862, Finsupp.prod, algebraMap_eq]
  have h := aux_sym_3570 (aux_mem_lem_2085 (aux_mem_lem_1244 (p := p) ω x) le_rfl) (prod_mem_lem_31 a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * aux_sym_3308 p v)) fun v _ => aux_mem_lem_1507 (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_mem_lem_15 (φ : aux_sym_384 dep → AuxStruct4 K h_step_5712) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDef_85 p h_step_5712 K ω (c v.1.1 * aux_sym_3308 p v)) {Q : AuxStruct4 K dep} {γ : ℝ}
        (hQ : Q ∈ submoduleDef_85 p dep K c γ) :
    aeval φ Q ∈ submoduleDef_85 p h_step_5712 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← aux_iff_lem_956.1 hQ a ha]
  exact aeval_mem_lem_12 φ c hφ a _

theorem aeval_mem_lem_5 (φ : aux_sym_384 dep → AuxStruct4 K h_step_5712) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleDef_85 p h_step_5712 K ω (c v.1.1 * aux_sym_3308 p v)) {Q : AuxStruct4 K dep} {γ : ℝ}
        (hQ : Q ∈ submoduleDef_52 p dep K c γ) :
    aeval φ Q ∈ submoduleDef_52 p h_step_5712 K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    aux_mem_lem_1521 (aeval_mem_lem_12 φ c hφ a _) (aux_iff_lem_1923.1 hQ a ha)

omit [Fact p.Prime] in
theorem aux_mem_lem_2688 {κ : Type} {h_step_17055 : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, h_step_17055 k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : AuxStruct4 K h_step_17055} (hQ : Q ∈ submoduleDef_85 p h_step_17055 K c γ) :
    rename (AuxNs2270.aux_decl_674 φ h) Q ∈ submoduleDef_85 p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show aux_sym_377 p ω _ = γ
  rw [AuxNs2270.aux_eq_lem_12973, hc]
  exact hQ (mem_support_iff.2 hb)

theorem aux_eq_zero_lem_420 {ω : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_85 p dep K ω γ)
    (aux_sym_8036 : ∀ b ∈ Q.support, aux_sym_377 p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact aux_sym_8036 b (mem_support_iff.2 hb) (aux_iff_lem_956.1 hQ b (mem_support_iff.2 hb))

theorem aeval_eq_lem_26 {σ : Type} (φ₁ φ₂ : σ → AuxStruct4 K h_step_5712) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section aux_decl_826
variable {p : ℕ} [Fact p.Prime]

theorem coeff_of_witt_lem_8 {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem witt_aeval_eq_of_mvpoly_lem_8 {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem mvpoly_lem_33 (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end aux_decl_826

abbrev optionDef_129 (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def optionDef_14 (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def auxDef_13499 (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def auxDef_5342 (p n : ℕ) (a : aux_sym_87 (optionDef_129 n)) (o : Option (Fin 3)) : ℝ := (aux_sym_8248 p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem le_of_option_lem_7 (p n : ℕ) (a : aux_sym_87 (optionDef_129 n)) (o : Option (Fin
    3)) : 0 ≤ auxDef_5342 p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : aux_sym_87 (optionDef_129
    n)) :
    aux_sym_377 p (optionDef_14 ω c) a = ω 0 * auxDef_5342 p n a (some 0) + ω 1 * auxDef_5342 p n a (some
            1) + ω 2 * auxDef_5342 p n a
            (some 2) +
      c * auxDef_5342 p n a none := by
  rw [sum_eq_lem_677, Fintype.sum_option, Fin.sum_univ_three]
  simp only [optionDef_14, Option.elim_none, Option.elim_some, auxDef_5342]
  ring

theorem aux_eq_lem_6361 (a b : ℝ) : auxDef_13499 a b 0 = a := if_neg (by decide)
theorem aux_eq_lem_6716 (a b : ℝ) : auxDef_13499 a b 1 = a := if_neg (by decide)
theorem aux_eq_lem_8840 (a b : ℝ) : auxDef_13499 a b 2 = b := if_pos rfl

theorem le_of_option_lem {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ optionDef_14 ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem aux_le_lem_4183 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ auxDef_13499 a b l := by
  unfold auxDef_13499
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def algHomDef_97 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (optionDef_129
    n) :=
  rename (AuxNs2270.aux_decl_674 (dep := optionDef_129 n) (h_step_5712 := auxDef_9200 n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def algHomDef_118 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 2 => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932
    p)
    (optionDef_129 n) :=
  rename (AuxNs2270.aux_decl_674 (dep := optionDef_129 n) (h_step_5712 := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def wittDef_15 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 2 => n)) :=
  aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 0 - aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 1

def wittDef_25 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (optionDef_129 n)) :=
  aux_sym_3790 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) (some 2) - aux_sym_3790 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) none

def wittDef_33 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n) :=
  WittVector.map (algHomPrimeDef p n).toRingHom (wittMvpolyPrimeDef_30 p n F)

def auxDef_11618 (v : aux_sym_384 (optionDef_129 n)) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def auxDef_767 (v : aux_sym_384 (optionDef_129 n)) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def auxDef_6558 (v : aux_sym_384 (optionDef_129 n)) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n :=
  ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (mvpolyDef_215 p n F) (auxDef_11618 p n v) * auxDef_767 p n v

def algHomAevalDef_10 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (optionDef_129 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4
    (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n :=
  aeval (auxDef_6558 p n F)

def algHomCoeffAevalDef : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 2 => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4
    (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (wittDef_33 p n F).coeff v.1.2

theorem coeff_lem_30 (j : ℕ) (hj : j < n) : auxDef_6558 p n F ⟨(none, j), hj⟩ =
    (mvpolyDef_215 p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem aux_eq_lem_3394 (l : Fin 3) (j : ℕ) (hj : j < n) : auxDef_6558 p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem aux_lem_12805 (v : aux_sym_384 (auxDef_9200 n)) :
    algHomPrimeDef p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem aux_eq_lem_2776 (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) : algHomAevalDef_10 p n F
    (algHomDef_97 p n q) = algHomPrimeDef p n q := by
  have h : (algHomAevalDef_10 p n F).comp (algHomDef_97 p n) = algHomPrimeDef p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, algHomDef_97, rename_X, algHomAevalDef_10, aeval_X, aux_lem_12805]
    exact aux_eq_lem_3394 p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem witt_lem_49 (i : Fin 2) :
    WittVector.map (algHomPrimeDef p n).toRingHom (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) i) =
      aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (Fin.castSucc i) :=
  AuxNs2270.witt_alg_hom_lem (dep := fun _ : Fin 3 => n) (h_step_5712 := auxDef_9200 n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem aux_eq_lem_8708 : mvpolyDef_215 p n F () = aux_sym_3790 p (fun _ : Fin 3 => n)
    (aux_sym_1256.aux_sym_7932 p) 2 - wittDef_33 p n F := by
  simp only
      [mvpolyDef_215, mvpolyDef_72, wittDef_33, wittMvpolyPrimeDef_30, witt_aeval_eq_of_mvpoly_lem_8, witt_lem_49, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem coeff_eq_lem_85 {j : ℕ} (hj : j < n) :
    algHomAevalDef_10 p n F ((wittDef_25 p n).coeff j) = (wittDef_33 p n F).coeff j := by
  have hm : WittVector.map (algHomAevalDef_10 p n F).toRingHom (aux_sym_3790 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) (some
      2)) =
      aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (auxDef_6558 p n F) _).trans (aux_eq_lem_3394 p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (algHomAevalDef_10 p n F).toRingHom (aux_sym_3790 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p)
          none)).coeff i =
      (mvpolyDef_215 p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (auxDef_6558 p n F) _).trans (coeff_lem_30 p n F i hi)
  calc algHomAevalDef_10 p n F ((wittDef_25 p n).coeff j)
      = (WittVector.map (algHomAevalDef_10 p n F).toRingHom (wittDef_25 p n)).coeff j :=
        (WittVector.map_coeff (algHomAevalDef_10 p n F).toRingHom (wittDef_25 p n) j).symm
    _ = (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 2 -
          WittVector.map (algHomAevalDef_10 p n F).toRingHom (aux_sym_3790 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) none)).coeff
              j := by
        rw [wittDef_25, map_sub, hm]
    _ = (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 2 - mvpolyDef_215 p n F ()).coeff j :=
        coeff_of_witt_lem_8 _ _ _ hg hj
    _ = (wittDef_33 p n F).coeff j := by rw [aux_eq_lem_8708, sub_sub_cancel]

variable {p n F}

theorem coeff_mem_lem_18 (hW : mvpolyPrimeCoeffDef_19) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (mvpolyDef_215 p n F ()).coeff j ∈
      submoduleDef_85 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_13499 1 d)
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (mvpoly_lem_33 d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (algHomCoeffAevalDef p n F).toRingHom (aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p)
      0) =
      aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (algHomCoeffAevalDef p n F).toRingHom
      (aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 1)).coeff i =
      (wittDef_33 p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (mvpolyDef_215 p n F ()).coeff j = algHomCoeffAevalDef p n F
      ((aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 0 -
      aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 1).coeff j) := by
    calc (mvpolyDef_215 p n F ()).coeff j
        = (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 2 - wittDef_33 p n F).coeff j :=
            by rw [aux_eq_lem_8708]
      _ = (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 2 -
            WittVector.map (algHomCoeffAevalDef p n F).toRingHom
                (aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 1)).coeff j :=
          (coeff_of_witt_lem_8 _ _ _ h1 hj).symm
      _ = (WittVector.map (algHomCoeffAevalDef p n F).toRingHom (aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 0 -
            aux_sym_3790 p (fun _ : Fin 2 => n) (aux_sym_1256.aux_sym_7932 p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, algHomCoeffAevalDef]
  refine aeval_mem_lem_15 _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := AuxNs2270.aux_mem_lem_684 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Fin 3 => n)
        (ω := auxDef_13499 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, aux_eq_lem_8840] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, auxDef_13499 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [auxDef_13499, Fin.ext_iff]
    have he := aux_mem_lem_2688 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : Fin 3 => n)
        (h_step_17055 := auxDef_9200 n)
      (φ := Fin.castSucc) (ω := auxDef_13499 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, wittDef_33, WittVector.map_coeff]
    exact he

theorem coeff_mem_of_option_lem (hW : mvpolyPrimeCoeffDef_19) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (wittDef_25 p n).coeff j ∈ submoduleDef_85 p (optionDef_129 n) (aux_sym_1256.aux_sym_7932 p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (mvpoly_lem_33 e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have aux_sym_5060 : WittVector.map (algHomDef_118 p n).toRingHom (wittDef_15 p n) = wittDef_25 p n := by
    rw [wittDef_15, map_sub, algHomDef_118, AuxNs2270.witt_alg_hom_lem,
        AuxNs2270.witt_alg_hom_lem] <;> rfl
  rw [← aux_sym_5060, WittVector.map_coeff]
  exact aux_mem_lem_2688 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := optionDef_129 n) (h_step_17055 := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end aux_sym_4781.AuxNs6450

end
