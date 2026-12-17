module
public import Proofs.WittVector.WittMvpolyPrime23

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345
open MvPolynomial aux_sym_6310

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section aux_decl_826
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : aux_sym_6440 S} {m : ℕ} {σ : Type}

theorem witt_lem_18 (c : ℤ) : aux_sym_3264 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using aux_sym_3264.aux_sym_256
  | succ k ih => simpa using ih.add aux_sym_3264.aux_sym_62
  | pred k ih => simpa [sub_eq_add_neg] using ih.add aux_sym_3264.aux_sym_62.aux_sym_191

theorem aeval_of_witt_mvpoly_lem_2 (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ)
    (hu : ∀ i, aux_sym_3264 Φ γ m (u i)) {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
    aux_sym_3264 Φ (e₀ * γ) m (aeval u P) := by
  classical
  rw [P.as_sum, map_sum]
  refine aux_sym_3264.aux_sym_39 fun a ha => ?_
  have key (s : Finset σ) : aux_sym_3264 Φ ((∑ i ∈ s, a i : ℕ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    refine Finset.induction_on s (by simpa using aux_sym_3264.aux_sym_62) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
    exact ((hu i).pow _).mul ih
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, Finsupp.prod]
  exact ((witt_lem_18 _).mul (key _)).mono hm <| (zero_add _).trans_le <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree ha).trans hP) hγ

theorem aeval_of_witt_mvpoly_lem (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, aux_sym_3264 Φ 0 m (c i)) (hu : ∀ i, aux_sym_3264 Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    aux_sym_3264 Φ γ m (aeval u P - aeval c P) := by
  have hu0 (i : σ) : aux_sym_3264 Φ 0 m (u i) := by simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using aux_sym_3264.aux_sym_256
  | add P Q hP hQ => simpa only [map_add, add_sub_add_comm] using hP.add hQ
  | mul_X P i hP =>
    have h_step_48520 := (aeval_of_witt_mvpoly_lem_2 hm le_rfl hc (le_refl P.totalDegree)).aux_lem_439 (mul_zero _)
    have h := ((hP.mul (hu0 i)).aux_lem_439 (add_zero γ)).add ((h_step_48520.mul (hu i)).aux_lem_439 (zero_add γ))
    convert h using 1
    simp only [map_mul, aeval_X]; ring

theorem aeval_of_mvpoly_lem_11 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A)
    (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

theorem witt_aeval_eq_of_mvpoly_lem_2 (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (wittDef_21 p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  rw [← eq_intCast (Int.castRingHom (WittVector p S)), ← aeval_eq_eval, aeval_of_mvpoly_lem_11]
  rfl

theorem aux_eq_lem_8872 {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : aux_sym_3628.aux_decl_111 k (wittDef_21 p S z) = wittDef_21 p S z :=
  funext fun l => Function.iterate_fixed (map_intCast _ (z l)) (k l)

theorem aux_eq_lem_14314 {ι : Type} (k : ι → ℕ) (x y : aux_sym_3628 p ι S) :
    aux_sym_3628.aux_decl_111 k (x - y) = aux_sym_3628.aux_decl_111 k x - aux_sym_3628.aux_decl_111 k y :=
  funext fun l => iterate_map_sub _ (k l) (x l) (y l)

theorem coeff_eq_lem_150 [CharP S p] {ι : Type} (k : ι → ℕ) (x : aux_sym_3628 p ι S) (l : ι) (j : ℕ) :
    (aux_sym_3628.aux_decl_111 k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff (x l) (k l) j

theorem coeff_mem_lem_24 [CharP S p] {ι : Type} (k : ι → ℕ) (x : aux_sym_3628 p ι S) (l : ι) {γ : ℤ}
    (h : aux_sym_3264 Φ γ m (x l)) {j : ℕ} (hj : j ≤ m) :
    (aux_sym_3628.aux_decl_111 k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [coeff_eq_lem_150, show γ * (p : ℤ) ^ k l * (p : ℤ) ^ j = ((p ^ k l : ℕ) : ℤ) * (γ * (p : ℤ) ^ j) by
    push_cast; ring]
  exact Φ.pow (h j hj) _
end aux_decl_826

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def aux_sym_6817 (Ξ : ι → MvPolynomial (Fin d) ℤ) : aux_sym_3628 p ι (AuxStruct4 K fun _ : Fin d => n) :=
  aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => aeval (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem eval_lem_8 (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : AuxStruct4 K dep) :
    ev K _ (wittDef_21 p K z) (ev K dep (aux_sym_6817 p n K dep Ξ) R) =
      ev K dep (wittDef_21 p K fun l => eval z (Ξ l)) R := by
  have h_step_53136 (l : ι) : WittVector.truncate n
      (WittVector.map (ev K (fun _ : Fin d => n) (wittDef_21 p K z) : _ →+* K)
        (aeval (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l))) =
      WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K) := by
    rw [aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11, ← witt_aeval_eq_of_mvpoly_lem_2, aeval_of_mvpoly_lem_11]
    congr 2
    funext i
    exact witt_lem_63 (K := K) (dep := fun _ : Fin d => n) (wittDef_21 p K z) i
  rw [aux_eq_lem_16167, ← aux_eq_lem_8872 fun l => n - dep l]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => TruncatedWittVector.ext fun j => ?_) R
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) (h_step_53136 l)
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittDef_21] at hj
  simp only [WittVector.coeff_truncate, aux_sym_6817, aux_sym_3628.map, WittVector.map_coeff, coeff_eq_lem_150, map_pow,
    wittDef_21, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem sum_eq_lem_609 (hn : ∀ l, dep l ≤ n) (a : aux_sym_87 dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (aux_sym_8248 p a l : ℤ) : ℤ) : ℝ) * p = aux_sym_377 p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_eq_lem_677]
  push_cast
  simp only [Finset.sum_mul, Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [pow_sub₀ _ hp (hn l)]; field_simp

theorem finset_finsupp_eq_lem (a : aux_sym_87 fun _ : Fin d => n) :
    ((Finsupp.weight (aux_sym_6278 p n Finset.univ) a : ℕ) : ℝ) * p = aux_sym_377 p 1 a * (p : ℝ) ^ n := by
  simpa [finset_eq_lem_42] using
    finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : Fin d => n) (fun _ => le_rfl) Finset.univ a

theorem mem_of_mvpoly_lem_35 (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (h_step_53136 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ}
    {R : AuxStruct4 K dep} (hR : R ∈ submoduleDef_45 p dep K 1 N) :
    ev K dep (aux_sym_6817 p n K dep Ξ) R ∈ submoduleDef_45 p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (auxDef_1737 p (fun _ : Fin d => n) K n Finset.univ).F := aux_mono_lem_153 _
  have hw (j : ℕ) (i : Fin d) : aux_sym_3264 (auxDef_1737 p (fun _ : Fin d => n) K n Finset.univ) 1 j
      (aux_sym_3790 p (fun _ : Fin d => n) K i) := by
    simpa using mem_of_finset_lem_39 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
  have hΦ : ev K dep (aux_sym_6817 p n K dep Ξ) R ∈
      (auxDef_1737 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine mem_of_alg_hom_coeff_lem_2 _ hm (fun c => aux_mem_lem_2219 _ c)
      (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => coeff_mem_lem_24 (fun l => n - dep l) (fun l => aeval (aux_sym_3790 p _ K) (Ξ l)) l
        (aeval_of_witt_mvpoly_lem_2 hm zero_le_one (hw j) (h_step_53136 l)) le_rfl) fun a ha => ?_
    have e : ((∑ l, (e₀ : ℤ) * 1 * (p : ℤ) ^ (n - dep l) * (aux_sym_8248 p a l : ℤ) : ℤ) : ℝ) * p =
        e₀ * (aux_sym_377 p 1 a * (p : ℝ) ^ n) := by
      rw [← sum_eq_lem_609 hn a]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Int.le_floor, le_div_iff₀ hp, e, mul_assoc]
    gcongr
    exact aux_sym_6919.1 hR a ha
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := finsupp_iff_of_mvpoly_lem_3.1 hΦ a ha
  rw [finsupp_eq_lem_164, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finset_finsupp_eq_lem] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem mem_of_eval_lem (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : AuxStruct4 K dep}
    (hR : R ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (aux_sym_6817 p n K dep Ξ) R ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := ringHomFinsetComapDef (fun _ : Fin d => n) K n Finset.univ (wittDef_21 p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => aux_mono_lem_153 _ hxy hQ
  have hK (c : K) : algebraMap K _ c ∈ Φ.F 0 := by
    change aux_sym_79 _ K (wittDef_21 p K ω) (algebraMap K _ c) ∈ (mvpolyFinsetFinsuppDef_3 K _).F 0
    rw [AlgHom.commutes]; exact aux_mem_lem_2219 _ c
  set η : aux_sym_3628 p ι (AuxStruct4 K fun _ : Fin d => n) := aux_sym_3628.aux_decl_111 (fun l => n - dep l)
    ((fun l => aeval (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l)) - wittDef_21 p _ fun l => eval ω (Ξ l))
    with hη
  have e : aux_sym_6817 p n K dep Ξ = aux_sym_3628.map (algebraMap K _) (wittDef_21 p K fun l => eval ω (Ξ l)) + η := by
    rw [aux_sym_6817, hη, aux_eq_lem_14314, aux_eq_lem_8872, aux_sym_3628.eq_of_ring_hom_lem_69, add_sub_cancel]
  have h : ev K dep η (aux_sym_79 dep K (wittDef_21 p K fun l => eval ω (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine mem_of_alg_hom_coeff_lem_2 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l)) (fun l j hj => ?_)
      fun a ha => ?_
    · rw [hη]
      refine coeff_mem_lem_24 (fun l => n - dep l) _ l ?_ le_rfl
      rw [Pi.sub_apply, wittDef_21, ← witt_aeval_eq_of_mvpoly_lem_2]
      refine aeval_of_witt_mvpoly_lem hm (by norm_num) (fun i => witt_lem_18 _) (fun i => ?_) _
      have hi := ring_hom_mem_of_finset_lem (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n)
        Finset.univ (wittDef_21 p K ω) i (hj.trans_le (hn l))
      rwa [aux_sym_3628.eq_of_ring_hom_lem_69, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at hi
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_eq_lem_609 hn]
      gcongr
      exact aux_iff_lem_549.1 hR a ha
  rw [alg_hom_eq_lem_264, ← e] at h
  refine aux_iff_lem_549.2 fun a ha => ?_
  have h1 := finsupp_iff_of_mvpoly_lem_3.1 h a ha
  have h2 : Finsupp.weight (fun v => -(aux_sym_6278 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (aux_sym_6278 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsupp_eq_lem_164]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
    finset_finsupp_eq_lem] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345
