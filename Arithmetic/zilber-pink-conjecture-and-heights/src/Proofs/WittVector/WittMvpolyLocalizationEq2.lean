module
public import Proofs.WittVector.WittMvpolyPrime12
public import Foundations.WittVector.WittMvpolyPoly8

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem aux_eq_lem_8550 {n : ℕ} {ι : Type} (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a = (aux_sym_8158 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem aux_le_lem_6004 {n : ℕ} {ι : Type} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n} {b : ℕ}
    (h : aux_sym_377 p 1 a ≤ b) : aux_sym_8158 p a ≤ p ^ (n - 1) * b := by
  rw [aux_eq_lem_8550] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (aux_sym_8158 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (aux_sym_8158 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (aux_sym_8158 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem witt_lem_8 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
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

private theorem coeff_eq_of_witt_lem_40 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : AuxNs4661 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem witt_ring_hom_of_alg_hom_lem (hE : wittPrimeCoeffDef) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : AuxNs536 K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den) * y =
      WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((auxDef_224 p K n den num (.inr l)).coeff j) =
      (φ ((wittDef_19 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (aux_sym_3790 p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (auxDef_224 p K n den num (.inr l)) =
      (y - WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (aux_sym_3790 p _ K (.inr l))) *
        (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den) *
          wittPrimeFinsetDef_7 n (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den))) := by
    simp only [auxDef_224, Sum.elim_inr, rel, map_mul, map_neg, map_sub, witt_eq_of_ring_hom_lem_15]
    rw [← hy]
    simp only [wittDef_19]
    ring
  have h_step_42058 := hE p S n (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittDef_19 p K n (β := β) den))
  have hc : φ ((auxDef_224 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (auxDef_224 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeff_eq_of_witt_lem_40 h_step_42058 _ hj, ← map_pow, mul_comm, aux_sym_6310.witt_coeff_eq_lem_31, WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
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

private theorem coeff_sum_eq_zero_of_alg_hom_lem (hE : wittPrimeCoeffDef) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : AuxNs536 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : AuxNs536 K n (α ⊕ β)} (hn : 0 < n)
    (hden : aux_sym_5221 p K n (β := β) den ≠ 0) (hA : A ∈ submoduleDef_45 p _ K 1 b) (hV : auxDef_2247 p K n den num A) :
    ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_19 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) * ev K _ (auxDef_224 p K n den num) (monomial I 1)) = 0 := by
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
    WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, aux_sym_9049 * y l =
      WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) := fun l => by
    show aux_sym_9049 * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : aux_sym_3628 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (aux_sym_3790 p _ K (.inl a)) := by
    funext a
    simp [η, X, aux_sym_3628.map]
  have h_step_33510 : wittMvpolyRingHomDef p K ((X + η) ∘ Sum.inl) den = aux_sym_9049 := by
    rw [hxl, witt_ring_hom_of_mvpoly_lem_6]
    all_goals rfl
  have h_step_45989 : ∀ l, wittMvpolyRingHomDef p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, witt_ring_hom_of_mvpoly_lem_6]
  have h_step_17180 : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [h_step_33510, h_step_3262]; exact h_step_15423) fun l => by
    rw [h_step_33510, h_step_45989, ← hy l]
    congr 1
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
    · rw [show (aux_sym_3628.map (φ : AuxNs536 K n (α ⊕ β) →+* S) (auxDef_224 p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((auxDef_224 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        witt_ring_hom_of_alg_hom_lem den num hE φ l (y l) (hy l) i.2, aux_sym_6310.witt_coeff_eq_lem_31, aux_sym_6653]
      all_goals rfl
  have hP : ∀ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, aux_sym_8158 p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold auxDef_1441 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact aux_le_lem_6004 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((wittDef_19 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) * ev K _ (auxDef_224 p K n den num) (monomial I 1)))
      = ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, h_step_55774 I, h_step_12764 (D p K I A), aux_sym_6653]
        have e : n * (p ^ (n - 1) * b - aux_sym_8158 p I) + n * aux_sym_8158 p I = n * (p ^ (n - 1) * b) := by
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
    charP_of_injective_algebraMap (algebraMap K (FractionRing (aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs536 K n (α ⊕ β)))).injective p
  exact aux_sym_5167.aux_sym_10678.AuxNs2322.coeff_sum_eq_zero_of_alg_hom_lem den num hE
    (IsScalarTower.toAlgHom K (aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs536 K n (α ⊕ β)) (FractionRing (aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs536 K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
