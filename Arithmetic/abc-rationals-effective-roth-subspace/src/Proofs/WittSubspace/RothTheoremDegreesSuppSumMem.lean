import Proofs.WittSubspace.RothTheoremMvpolyPolyWeighted
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem supp_sum_mem_lem_56 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_3420 (c : ℝ) (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => c * ω l) a = c * deg_ne_lem p ω a := by
  rw [supp_sum_mem_lem_56, supp_sum_mem_lem_56, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem supp_mem_lem_42 (ω : ι → ℝ) (x : K) : (C x : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω 0 := by
  classical
  refine supp_iff_lem_32.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [deg_ne_lem]
  · exact absurd rfl hb

theorem supp_mem_lem_64 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) (x : K) :
    (monomial a x : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (deg_ne_lem p ω a) :=
  supp_iff_lem_32.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem witt_subspace_mem_lem_360 {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ' :=
  supp_iff_lem_72.2 fun b hb => by rw [supp_iff_lem_32.1 hQ b hb]; exact h

theorem artin_galois_mem_lem_1048 {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun b hb => by rw [supp_iff_lem_32.1 hQ b hb]; exact h

theorem witt_subspace_mem_lem_182 {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans h

theorem witt_subspace_mem_lem_458 {ω ω' : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω' γ :=
  supp_iff_lem_50.2 fun b hb => (sum_le_lem_1482 hω b).trans (supp_iff_lem_50.1 hQ b hb)

theorem sum_prod_mem_lem_84 {β : Type} (s : Finset β) (f : β → CoreArithmeticNs16 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ submoduleAbsDef_16 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ submoduleAbsDef_16 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact supp_mem_lem_42 ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact witt_subspace_mem_lem_150 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem sum_prod_mem_lem_224 {β : Type} (s : Finset β) (f : β → CoreArithmeticNs16 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ IsSubmoduleAbsLePred p dep K ω (g b)) : ∏ b ∈ s, f b ∈ IsSubmoduleAbsLePred p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact artin_galois_mem_lem_1048 (supp_mem_lem_42 ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact witt_subspace_mem_lem_190 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem witt_subspace_mem_lem_330 (φ : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω (c v.1.1 * val_iff_lem_160 p v)) (a : CombinatoricsGraphNs4 dep) (x : K) :
    aeval φ (monomial a x) ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω (deg_ne_lem p c a) := by
  rw [aeval_monomial, supp_sum_mem_lem_56, Finsupp.prod, algebraMap_eq]
  have h := witt_subspace_mem_lem_150 (supp_mem_lem_42 (p := p) ω x) (sum_prod_mem_lem_84 a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * val_iff_lem_160 p v)) fun v _ => supp_abs_exists_lem_4 (hφ v) (a v))
  rwa [zero_add] at h

theorem witt_subspace_mem_lem_18 (φ : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω (c v.1.1 * val_iff_lem_160 p v)) (a : CombinatoricsGraphNs4 dep) (x : K) :
    aeval φ (monomial a x) ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω (deg_ne_lem p c a) := by
  rw [aeval_monomial, supp_sum_mem_lem_56, Finsupp.prod, algebraMap_eq]
  have h := witt_subspace_mem_lem_190 (artin_galois_mem_lem_1048 (supp_mem_lem_42 (p := p) ω x) le_rfl) (sum_prod_mem_lem_224 a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * val_iff_lem_160 p v)) fun v _ => abs_mem_lem_232 (hφ v) (a v))
  rwa [zero_add] at h

theorem witt_subspace_mem_lem_414 (φ : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω (c v.1.1 * val_iff_lem_160 p v)) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
        (hQ : Q ∈ submoduleAbsDef_16 p dep K c γ) :
    aeval φ Q ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← supp_iff_lem_32.1 hQ a ha]
  exact witt_subspace_mem_lem_330 φ c hφ a _

theorem witt_subspace_mem_lem_112 (φ : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω (c v.1.1 * val_iff_lem_160 p v)) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
        (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K c γ) :
    aeval φ Q ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    witt_subspace_mem_lem_360 (witt_subspace_mem_lem_330 φ c hφ a _) (supp_iff_lem_72.1 hQ a ha)

omit [Fact p.Prime] in
theorem witt_subspace_mem_of_prime_inj_lem_2 {κ : Type} {h_step_hyp_19286 : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, h_step_hyp_19286 k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : CoreArithmeticNs16 K h_step_hyp_19286} (hQ : Q ∈ submoduleAbsDef_16 p h_step_hyp_19286 K c γ) :
    rename (WittSubspaceNs372.IsPrimeEqPred54 φ h) Q ∈ submoduleAbsDef_16 p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show deg_ne_lem p ω _ = γ
  rw [WittSubspaceNs372.matrix_linear_eq_lem_11036, hc]
  exact hQ (mem_support_iff.2 hb)

theorem witt_subspace_eq_zero_of_supp_lem_8 {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ)
    (coeff_ne_zero_of_val_lem : ∀ b ∈ Q.support, deg_ne_lem p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact coeff_ne_zero_of_val_lem b (mem_support_iff.2 hb) (supp_iff_lem_32.1 hQ b (mem_support_iff.2 hb))

theorem witt_subspace_eq_lem_650 {σ : Type} (φ₁ φ₂ : σ → CoreArithmeticNs16 K h_step_hyp_6540) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section primeDef_188
variable {p : ℕ} [Fact p.Prime]

theorem coeff_eq_of_witt_lem_48 {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem witt_eq_of_mvpoly_lem_72 {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem mvpoly_poly_weighted_homog_eq_lem_2 (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end primeDef_188

abbrev wittSubspaceDef_920 (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def wittSubspaceDef_160 (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def wittSubspaceDef_1000 (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def IsWittSubspaceLePred88 (p n : ℕ) (a : CombinatoricsGraphNs4 (wittSubspaceDef_920 n)) (o : Option (Fin 3)) : ℝ := (absDef_436 p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem witt_subspace_le_lem_494 (p n : ℕ) (a : CombinatoricsGraphNs4 (wittSubspaceDef_920 n)) (o : Option (Fin
    3)) : 0 ≤ IsWittSubspaceLePred88 p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem witt_subspace_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : CombinatoricsGraphNs4 (wittSubspaceDef_920
    n)) :
    deg_ne_lem p (wittSubspaceDef_160 ω c) a = ω 0 * IsWittSubspaceLePred88 p n a (some 0) + ω 1 * IsWittSubspaceLePred88 p n a (some
            1) + ω 2 * IsWittSubspaceLePred88 p n a
            (some 2) +
      c * IsWittSubspaceLePred88 p n a none := by
  rw [sum_eq_lem_1924, Fintype.sum_option, Fin.sum_univ_three]
  simp only [wittSubspaceDef_160, Option.elim_none, Option.elim_some, IsWittSubspaceLePred88]
  ring

theorem witt_subspace_eq_lem_1336 (a b : ℝ) : wittSubspaceDef_1000 a b 0 = a := if_neg (by decide)
theorem witt_subspace_eq_lem_1438 (a b : ℝ) : wittSubspaceDef_1000 a b 1 = a := if_neg (by decide)
theorem witt_subspace_le_lem_708 (a b : ℝ) : wittSubspaceDef_1000 a b 2 = b := if_pos rfl

theorem witt_subspace_le_lem_26 {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ wittSubspaceDef_160 ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem witt_subspace_le_lem_526 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ wittSubspaceDef_1000 a b l := by
  unfold wittSubspaceDef_1000
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def wittSubspaceDef_440 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_920
    n) :=
  rename (WittSubspaceNs372.IsPrimeEqPred54 (dep := wittSubspaceDef_920 n) (h_step_hyp_6540 := wittPrimeDef_20 n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def wittSubspaceDef_496 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 2 => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6
    p)
    (wittSubspaceDef_920 n) :=
  rename (WittSubspaceNs372.IsPrimeEqPred54 (dep := wittSubspaceDef_920 n) (h_step_hyp_6540 := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def wittDef_52 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 2 => n)) :=
  threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 0 - threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1

def wittDef_92 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_920 n)) :=
  threeSiteGhzOrWittVar p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) (some 2) - threeSiteGhzOrWittVar p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) none

def wittDef_110 : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n) :=
  WittVector.map (primeDef_38 p n).toRingHom (wittIdealPrimeDef p n F)

def wittSubspaceDef_862 (v : ConvexMeasureNs106 (wittSubspaceDef_920 n)) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def IsPrimeSuppMemPred (v : ConvexMeasureNs106 (wittSubspaceDef_920 n)) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def wittSubspaceDef_516 (v : ConvexMeasureNs106 (wittSubspaceDef_920 n)) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n :=
  ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (mvpolyPolyMvpolyDef_270 p n F) (wittSubspaceDef_862 p n v) * IsPrimeSuppMemPred p n v

def wittSubspaceDef_1008 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_920 n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16
    (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n :=
  aeval (wittSubspaceDef_516 p n F)

def wittSubspaceDef_240 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 2 => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16
    (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (wittDef_110 p n F).coeff v.1.2

theorem coeff_eq_lem_392 (j : ℕ) (hj : j < n) : wittSubspaceDef_516 p n F ⟨(none, j), hj⟩ =
    (mvpolyPolyMvpolyDef_270 p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem witt_subspace_eq_lem_682 (l : Fin 3) (j : ℕ) (hj : j < n) : wittSubspaceDef_516 p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem witt_subspace_eq_lem_1340 (v : ConvexMeasureNs106 (wittPrimeDef_20 n)) :
    primeDef_38 p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem witt_subspace_eq_lem_542 (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) : wittSubspaceDef_1008 p n F
    (wittSubspaceDef_440 p n q) = primeDef_38 p n q := by
  have h : (wittSubspaceDef_1008 p n F).comp (wittSubspaceDef_440 p n) = primeDef_38 p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, wittSubspaceDef_440, rename_X, wittSubspaceDef_1008, aeval_X, witt_subspace_eq_lem_1340]
    exact witt_subspace_eq_lem_682 p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem witt_eq_lem_186 (i : Fin 2) :
    WittVector.map (primeDef_38 p n).toRingHom (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) i) =
      threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Fin.castSucc i) :=
  WittSubspaceNs372.witt_eq_lem_10 (dep := fun _ : Fin 3 => n) (h_step_hyp_6540 := wittPrimeDef_20 n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem witt_subspace_eq_lem_1860 : mvpolyPolyMvpolyDef_270 p n F () = threeSiteGhzOrWittVar p (fun _ : Fin 3 => n)
    (MatrixLinearNs370.AlgClosureLoc6 p) 2 - wittDef_110 p n F := by
  simp only
      [mvpolyPolyMvpolyDef_270, mvpolyPolyMvpolyDef_88, wittDef_110, wittIdealPrimeDef, witt_eq_of_mvpoly_lem_72, witt_eq_lem_186, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem coeff_eq_lem_436 {j : ℕ} (hj : j < n) :
    wittSubspaceDef_1008 p n F ((wittDef_92 p n).coeff j) = (wittDef_110 p n F).coeff j := by
  have hm : WittVector.map (wittSubspaceDef_1008 p n F).toRingHom (threeSiteGhzOrWittVar p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) (some
      2)) =
      threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (wittSubspaceDef_516 p n F) _).trans (witt_subspace_eq_lem_682 p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (wittSubspaceDef_1008 p n F).toRingHom (threeSiteGhzOrWittVar p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p)
          none)).coeff i =
      (mvpolyPolyMvpolyDef_270 p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (wittSubspaceDef_516 p n F) _).trans (coeff_eq_lem_392 p n F i hi)
  calc wittSubspaceDef_1008 p n F ((wittDef_92 p n).coeff j)
      = (WittVector.map (wittSubspaceDef_1008 p n F).toRingHom (wittDef_92 p n)).coeff j :=
        (WittVector.map_coeff (wittSubspaceDef_1008 p n F).toRingHom (wittDef_92 p n) j).symm
    _ = (threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 2 -
          WittVector.map (wittSubspaceDef_1008 p n F).toRingHom (threeSiteGhzOrWittVar p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) none)).coeff
              j := by
        rw [wittDef_92, map_sub, hm]
    _ = (threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 2 - mvpolyPolyMvpolyDef_270 p n F ()).coeff j :=
        coeff_eq_of_witt_lem_48 _ _ _ hg hj
    _ = (wittDef_110 p n F).coeff j := by rw [witt_subspace_eq_lem_1860, sub_sub_cancel]

variable {p n F}

theorem coeff_mem_lem_50 (hW : IsMvpolyPolyWeightedHomogLtPred) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (mvpolyPolyMvpolyDef_270 p n F ()).coeff j ∈
      submoduleAbsDef_16 p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_1000 1 d)
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (mvpoly_poly_weighted_homog_eq_lem_2 d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (wittSubspaceDef_240 p n F).toRingHom (threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p)
      0) =
      threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (wittSubspaceDef_240 p n F).toRingHom
      (threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1)).coeff i =
      (wittDef_110 p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (mvpolyPolyMvpolyDef_270 p n F ()).coeff j = wittSubspaceDef_240 p n F
      ((threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 0 -
      threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1).coeff j) := by
    calc (mvpolyPolyMvpolyDef_270 p n F ()).coeff j
        = (threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 2 - wittDef_110 p n F).coeff j :=
            by rw [witt_subspace_eq_lem_1860]
      _ = (threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 2 -
            WittVector.map (wittSubspaceDef_240 p n F).toRingHom
                (threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1)).coeff j :=
          (coeff_eq_of_witt_lem_48 _ _ _ h1 hj).symm
      _ = (WittVector.map (wittSubspaceDef_240 p n F).toRingHom (threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 0 -
            threeSiteGhzOrWittVar p (fun _ : Fin 2 => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, wittSubspaceDef_240]
  refine witt_subspace_mem_lem_414 _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Fin 3 => n)
        (ω := wittSubspaceDef_1000 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, witt_subspace_le_lem_708] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, wittSubspaceDef_1000 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [wittSubspaceDef_1000, Fin.ext_iff]
    have he := witt_subspace_mem_of_prime_inj_lem_2 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : Fin 3 => n)
        (h_step_hyp_19286 := wittPrimeDef_20 n)
      (φ := Fin.castSucc) (ω := wittSubspaceDef_1000 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, wittDef_110, WittVector.map_coeff]
    exact he

theorem coeff_mem_lem_206 (hW : IsMvpolyPolyWeightedHomogLtPred) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (wittDef_92 p n).coeff j ∈ submoduleAbsDef_16 p (wittSubspaceDef_920 n) (MatrixLinearNs370.AlgClosureLoc6 p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (mvpoly_poly_weighted_homog_eq_lem_2 e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have mvpoly_poly_coeff_eq_lem_106 : WittVector.map (wittSubspaceDef_496 p n).toRingHom (wittDef_52 p n) = wittDef_92 p n := by
    rw [wittDef_52, map_sub, wittSubspaceDef_496, WittSubspaceNs372.witt_eq_lem_10,
        WittSubspaceNs372.witt_eq_lem_10] <;> rfl
  rw [← mvpoly_poly_coeff_eq_lem_106, WittVector.map_coeff]
  exact witt_subspace_mem_of_prime_inj_lem_2 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := wittSubspaceDef_920 n) (h_step_hyp_19286 := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end ExplicitBounds.RothTheorem

end
