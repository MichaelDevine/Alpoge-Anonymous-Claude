import Proofs.WittVector.WittMvpolySubmodule79

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_lem_4 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : aux_sym_3628 p ι S) (I : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ aux_sym_8158 p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, aux_sym_6310.witt_coeff_eq_lem_31, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_ring_hom_of_mvpoly_lem_6 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    aux_sym_8528.wittMvpolyRingHomDef p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (aux_sym_8528.wittMvpolyRingHomDef p K z P) := by
  have h : aux_sym_8528.wittMvpolyRingHomDef p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (aux_sym_8528.wittMvpolyRingHomDef p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [aux_sym_8528.wittMvpolyRingHomDef, WittVector.map_coeff]
    · simp [aux_sym_8528.wittMvpolyRingHomDef]
  exact RingHom.congr_fun h P

private theorem witt_coeff_lem_11 {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * wittFinsetCoeffDef_5 n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (witt_coeff_lem_4 n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem coeff_sum_eq_zero_of_witt_lem {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : aux_sym_8528.auxDef_4972 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : aux_sym_8528.auxDef_4972 K n (α ⊕ β)} (hn : 0 < n) (h_step_36098 : aux_sym_8528.coeffDef_10 p K n
        (β := β) den ≠ 0)
    (hA : A ∈ submoduleDef_45 p _ K 1 b) (hV : aux_sym_8528.coeffDef_44 p K n den num A) :
    ∑ I ∈ primeFinsetDef_4 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((wittDef_5 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) *
        ev K _ (auxDef_224 p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : aux_sym_8528.auxDef_4972 K n (α ⊕ β) →+* S := (φ : aux_sym_8528.auxDef_4972 K n (α ⊕ β) →+* S)
  set aux_sym_6867 := wittDef_5 p K n (β := β) den
  set d₀ := φ (aux_sym_6867.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => h_step_36098 ?_
    have h0 : aux_sym_6867.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change aux_sym_6867.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ aux_sym_6867) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : aux_sym_3628 p (α ⊕ β) S := aux_sym_3628.map ψ (aux_sym_3790 p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (aux_sym_8528.wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ aux_sym_6867 * y l =
      WittVector.map ψ (aux_sym_8528.wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : aux_sym_3628 p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (aux_sym_3790 p _ K (.inl a)) := by
    funext a
    simp [η, X, aux_sym_3628.map]
  have hden : aux_sym_8528.wittMvpolyRingHomDef p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ aux_sym_6867 := by
    rw [hxl, witt_ring_hom_of_mvpoly_lem_6]
    rfl
  have h_step_17180 : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, witt_ring_hom_of_mvpoly_lem_6, ← hy l]
      simp [η]
  have h_step_55774 : ∀ I : aux_sym_87 fun _ : α ⊕ β => n, φ (ev K _ (auxDef_224 p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ aux_sym_8158 p I * ev K _ η (monomial I 1) := fun I => by
    rw [aux_eq_lem_16167, ← witt_lem_4]
    congr 1
    refine aux_eq_lem_8218 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [auxDef_224, aux_sym_3628.map, η]
    · have key : aux_sym_3628.map ψ (auxDef_224 p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ aux_sym_6867 * wittFinsetCoeffDef_5 n (WittVector.map ψ aux_sym_6867)) := by
        simp only [aux_sym_3628.map, auxDef_224, Sum.elim_inr, aux_sym_8528.auxDef_402, map_mul, map_neg,
            map_sub,
          witt_eq_of_ring_hom_lem_19, ← hy l, X, aux_sym_6867, wittDef_5]
        ring
      rw [key, witt_coeff_lem_11 i.2, ← map_pow, mul_comm, aux_sym_6310.witt_coeff_eq_lem_31,
        WittVector.map_coeff, aux_sym_6310.witt_coeff_eq_lem_31]
      rfl
  have hsupp : (aux_sym_1175 p _ K A).support ⊆ primeFinsetDef_4 p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => aux_iff_lem_1524.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := aux_sym_6919.1 (aux_mem_lem_2196 I hA) a (mem_support_iff.mpr ha)
    linarith [aux_le_lem_931 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ primeFinsetDef_4 p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := aux_le_lem_6004 hn (aux_iff_lem_1524.1 hI)
        rw [map_mul, map_mul, map_pow, h_step_55774 I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [aux_eq_lem_5603] using aux_eq_lem_16167 φ (aux_sym_3790 p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, aux_decl_174 X η A hsupp]
    _ = 0 := by rw [h_step_17180, mul_zero]

theorem coeff_sum_eq_zero_of_witt_lem_2 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : aux_sym_8528.auxDef_4972 K n (α ⊕ β)} (hn
        : 0 < n)
    (h_step_36098 : aux_sym_8528.coeffDef_10 p K n (β := β) den ≠ 0) (hA : A ∈ submoduleDef_45 p _ K 1 b)
    (hV : aux_sym_8528.coeffDef_44 p K n den num A) :
    ∑ I ∈ primeFinsetDef_4 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((wittDef_5 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) *
        ev K _ (auxDef_224 p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (aux_sym_8528.auxDef_4972 K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact coeff_sum_eq_zero_of_witt_lem (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn h_step_36098 hA hV

end aux_sym_4781.AuxNs5543
