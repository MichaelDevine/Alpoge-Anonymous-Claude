import Proofs.WittVector.WittMvpolySubmodule115
import Foundations.WittVector.WittMvpolyPoly2

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section h_step_15172
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem aux_mem_lem_1404 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 :=
  aux_sym_6919.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [aux_sym_6310.MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 ha]
    simp [aux_sym_377]

theorem aux_mem_lem_761 (ω : ι → ℝ) (x : K) : (C x : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω 0 :=
  aux_iff_lem_956.2 fun a ha => by
    rw [aux_sym_6310.MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 ha]
    simp [aux_sym_377]

theorem aux_mem_lem_440 [Nontrivial K] (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 (aux_sym_3308 p v) :=
  aux_iff_lem_956.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [aux_sym_377, Finsupp.weight_single]

theorem mvpoly_coeff_mem_lem_2 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (AuxStruct4 K dep)).coeff a ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact aux_mem_lem_1404 ω
  · exact zero_mem _

variable (p K dep) in
def mvpolyCoeffDef_8 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (AuxStruct4 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ submoduleDef_45 p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (AuxStruct4 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem coeff_iff_of_mvpoly_lem_2 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (AuxStruct4 K dep)} :
    P ∈ mvpolyCoeffDef_8 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ submoduleDef_45 p dep K ω t := Iff.rfl

variable (p K dep) in
def mvpolyDef_273 (σ : Type) (ω : ι → ℝ) (c : ℝ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ (AuxStruct4 K dep)) where
  F k := mvpolyCoeffDef_8 p K dep σ ω (c * k)
  one := coeff_iff_of_mvpoly_lem_2.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using aux_mem_lem_1404 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coeff_iff_of_mvpoly_lem_2.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := aux_sym_3570 (coeff_iff_of_mvpoly_lem_2.1 hP b.1) (coeff_iff_of_mvpoly_lem_2.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def mvpolySubmoduleDef_4 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 R dep) where
  F k := (submoduleDef_85 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact aux_mem_lem_761 1 1
  mul := by
    intro x y P Q hP hQ
    have h := aux_mem_lem_745 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem aux_iff_lem_771 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : AuxStruct4 R dep} :
    P ∈ (mvpolySubmoduleDef_4 p R dep c).F k ↔ P ∈ submoduleDef_85 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end h_step_15172

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem aux_lem_26847 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_273 p K dep (aux_sym_384 fun _ : κ => N) ω c) 0 m
        (aux_sym_3790 p (fun _ : κ => N) (AuxStruct4 K dep) i) := by
  intro k _
  refine coeff_iff_of_mvpoly_lem_2.2 fun a => ?_
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · simpa using mvpoly_coeff_mem_lem_2 (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (aux_sym_384 fun _ : κ => N) (AuxStruct4 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem aux_lem_30316 [Nontrivial K] (N m : ℕ) (i : κ) :
    aux_sym_6310.aux_sym_3264 (mvpolySubmoduleDef_4 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (aux_sym_3790 p (fun _ : κ => N) K i) := by
  intro k _
  rw [aux_iff_lem_771]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · have e : aux_sym_3308 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [aux_sym_3308]; push_cast; ring
    rw [← e]
    exact aux_mem_lem_440 _
  · exact zero_mem _

theorem witt_ring_hom_lem_26 {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    aux_sym_6310.aux_sym_3264 (mvpolySubmoduleDef_4 p R dep c) 0 m (WittVector.map (C : R →+* AuxStruct4 R dep) Z) := by
  intro k _
  rw [aux_iff_lem_771, WittVector.map_coeff]
  simpa using aux_mem_lem_761 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem witt_mvpoly_of_coeff_lem_2 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (AuxNs536 K (m + 1) ι))
    (aux_sym_5944 : ∀ k < m + 1, Z.coeff k ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_273 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : AuxNs536 K (m + 1) ι →+* MvPolynomial σ (AuxNs536 K (m + 1) ι)) Z) := by
  intro k hk
  refine coeff_iff_of_mvpoly_lem_2.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact aux_sym_5944 k (by omega)
  · exact zero_mem _

theorem mvpoly_coeff_mem_lem_4 {n : ℕ} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : AuxStruct4 (AuxNs536 K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ submoduleDef_45 p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ submoduleDef_85 p (fun _ : κ => n) (AuxNs536 K n ι) 1 w) :
    MvPolynomial.eval (fun v : aux_sym_384 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      submoduleDef_112 p K n w r * submoduleDef_45 p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, aux_iff_lem_956.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact aux_iff_lem_956.1 h2 a ha
  · show MvPolynomial.aeval (fun v : aux_sym_384 (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem witt_mvpoly_lem_15 {m : ℕ} (r : aux_sym_3628 p κ (AuxNs536 K (m + 1) ι)) (i : κ)
    (Z : WittVector p (AuxNs536 K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aux_sym_3790 p (fun _ : κ => m + 1) (AuxNs536 K (m + 1) ι) i *
        WittVector.map (C : AuxNs536 K (m + 1) ι →+* AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have aux_sym_5944 : WittVector.map (MvPolynomial.eval fun v : aux_sym_384 (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : AuxNs536 K (m + 1) ι →+* AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (aux_sym_3790 p (fun _ : κ => m + 1) (AuxNs536 K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : aux_sym_384 fun _ : κ => m + 1) : AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : aux_sym_384 fun _ : κ => m + 1)).symm
  rw [aux_sym_5944]
  refine aux_sym_6310.witt_coeff_iff_lem_4.1 ?_ j hj
  rw [map_mul, map_mul, aux_sym_6310.witt_coeff_iff_lem_4.2 hY]

end Evaluation

theorem aux_lem_32422 : wittPrimeCoeffDef_3 := by
  intro p _ K _ _ n ι κ r i Z ω γ aux_sym_5944 j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (aux_lem_26847 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_mvpoly_of_coeff_lem_2 m (aux_sym_384 fun _ : κ => m + 1) ω γ Z aux_sym_5944) j hj'
  have h2 := (aux_lem_30316 (p := p) (K := AuxNs536 K (m + 1) ι) (m + 1) m i).mul
    (witt_ring_hom_lem_26 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [witt_mvpoly_lem_15 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [aux_iff_lem_771, e2] at h2
  have h_step_48525 := coeff_iff_of_mvpoly_lem_2.1 h1
  rw [e1] at h_step_48525
  exact mvpoly_coeff_mem_lem_4 r ω _ _ _ h_step_48525 h2

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem aux_eq_lem_8550 {n : ℕ} {ι : Type} (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a = (aux_sym_8158 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem aux_le_lem_6004 {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : aux_sym_87 fun _ : ι => n} {b : ℕ}
    (h : aux_sym_377 p 1 a ≤ b) : aux_sym_8158 p a ≤ p ^ (n - 1) * b := by
  rw [aux_eq_lem_8550] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (aux_sym_8158 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (aux_sym_8158 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (aux_sym_8158 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem witt_lem_8 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : aux_sym_3628 p ι S) (a : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ aux_sym_8158 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, aux_sym_6310.witt_coeff_eq_lem_31, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_ring_hom_of_mvpoly_lem_6 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    wittMvpolyRingHomDef p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (wittMvpolyRingHomDef p K z P) := by
  have h : wittMvpolyRingHomDef p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (wittMvpolyRingHomDef p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [wittMvpolyRingHomDef]
  exact RingHom.congr_fun h P

private theorem witt_eq_of_ring_hom_lem_15 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittPrimeFinsetDef_7 m D) = wittPrimeFinsetDef_7 m (WittVector.map f D) := by
  simp [wittPrimeFinsetDef_7, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem coeff_eq_of_witt_lem_40 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : AuxNs4661 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem witt_ring_hom_of_alg_hom_lem (hE : wittPrimeCoeffDef) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : AuxNs536 K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den) * y =
      WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S)
          (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((auxDef_224 p K n den num (.inr l)).coeff j) =
      (φ ((wittDef_19 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (aux_sym_3790 p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (auxDef_224 p K n den num (.inr l)) =
      (y - WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (aux_sym_3790 p _ K (.inr l))) *
        (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den) *
          wittPrimeFinsetDef_7 n (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S)
              (wittDef_19 p K n (β := β) den))) := by
    simp only [auxDef_224, Sum.elim_inr, rel, map_mul, map_neg, map_sub, witt_eq_of_ring_hom_lem_15]
    rw [← hy]
    simp only [wittDef_19]
    ring
  have h_step_42058 := hE p S n (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den))
  have hc : φ ((auxDef_224 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (auxDef_224 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeff_eq_of_witt_lem_40 h_step_42058 _ hj, ← map_pow, mul_comm, aux_sym_6310.witt_coeff_eq_lem_31,
      WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem aux_subset_lem_138 {b : ℕ} {A : AuxNs536 K n (α ⊕ β)} (hA : A ∈ submoduleDef_45 p _ K 1 b) :
    (aux_sym_1175 p _ K A).support ⊆ auxDef_1441 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold auxDef_1441
  rw [Set.Finite.mem_toFinset]
  show aux_sym_377 p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra aux_sym_8036
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp aux_sym_8036
  have h1 := (aux_sym_6919.1 (aux_mem_lem_2196 I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ aux_sym_377 p (1 : α ⊕ β → ℝ) a := aux_le_lem_931 (fun _ => by simp) a
  linarith

private theorem coeff_sum_eq_zero_of_alg_hom_lem (hE : wittPrimeCoeffDef) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : AuxNs536 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : AuxNs536 K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : aux_sym_5221 p K n (β := β) den ≠ 0) (hA : A ∈ submoduleDef_45 p _ K 1 b)
    (hV : auxDef_2247 p K n den num A) :
    ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_19 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) * ev K _ (auxDef_224 p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (wittDef_19 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (wittDef_19 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, aux_sym_6653⟩ : ∃ d0, φ ((wittDef_19 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have h_step_15423 : d0 ≠ 0 := fun h => hc0 (hφ (by rw [aux_sym_6653, h, map_zero]))
  let X : aux_sym_3628 p (α ⊕ β) S := aux_sym_3628.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (aux_sym_3790 p _ K)
  let aux_sym_9049 : WittVector p S := WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den)
  have h_step_3262 : aux_sym_9049.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact aux_sym_6653
  have hU : IsUnit aux_sym_9049 := WittVector.isUnit_of_coeff_zero_ne_zero aux_sym_9049 (by rw [h_step_3262]; exact h_step_15423)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S)
        (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, aux_sym_9049 * y l =
      WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S)
          (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) := fun l => by
    show aux_sym_9049 * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : aux_sym_3628 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (aux_sym_3790 p _ K (.inl a)) := by
    funext a
    simp [η, X, aux_sym_3628.map]
  have h_step_33510 : wittMvpolyRingHomDef p K ((X + η) ∘ Sum.inl) den = aux_sym_9049 := by
    rw [hxl, witt_ring_hom_of_mvpoly_lem_6]
    all_goals rfl
  have h_step_45989 : ∀ l, wittMvpolyRingHomDef p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S)
          (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, witt_ring_hom_of_mvpoly_lem_6]
  have h_step_17180 : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [h_step_33510, h_step_3262]; exact h_step_15423) fun l => by
    rw [h_step_33510, h_step_45989, ← hy l]
    simp [η]
  have h_step_12764 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := aux_eq_lem_16167 (p := p) φ (aux_sym_3790 p (fun _ : α ⊕ β => n) K) Q
    rwa [aux_eq_lem_5603] at h
  have h_step_55774 : ∀ I : aux_sym_87 fun _ : α ⊕ β => n, φ (ev K _ (auxDef_224 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ aux_sym_8158 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [aux_eq_lem_16167, ← witt_lem_8 (d0 ^ n) η I]
    congr 1
    refine aux_eq_lem_8218 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [auxDef_224, aux_sym_3628.map, η]
    · rw [show (aux_sym_3628.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (auxDef_224 p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((auxDef_224 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        witt_ring_hom_of_alg_hom_lem den num hE φ l (y l) (hy l) i.2, aux_sym_6310.witt_coeff_eq_lem_31, aux_sym_6653]
      all_goals rfl
  have hP : ∀ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, aux_sym_8158 p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold auxDef_1441 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact aux_le_lem_6004 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((wittDef_19 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) * ev K _ (auxDef_224 p K n den num)
            (monomial I 1)))
      = ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, h_step_55774 I, h_step_12764 (D p K I A), aux_sym_6653]
        have e : n * (p ^ (n - 1) * b - aux_sym_8158 p I) + n * aux_sym_8158 p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (aux_sym_8158 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, aux_decl_174 X η A (aux_subset_lem_138 hA)]
    _ = 0 := by rw [h_step_17180, mul_zero]

end

end aux_sym_5167.aux_sym_10678.AuxNs2322

theorem aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_15033 : aux_sym_5167.aux_sym_10678.AuxNs2322.auxDef_2854 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs536 K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs536 K n (α ⊕ β)))).injective p
  exact aux_sym_5167.aux_sym_10678.AuxNs2322.coeff_sum_eq_zero_of_alg_hom_lem den num hE
    (IsScalarTower.toAlgHom K (aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs536 K n (α ⊕ β))
        (FractionRing (aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs536 K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV

end

end
