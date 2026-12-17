import Proofs.WittVector.WittMvpolyMatrix62
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def wittMvpolyDef_10 {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (AuxStruct4 K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem witt_sum_of_mvpoly_lem {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (AuxStruct4 K fun _ : ι => m + 1) →+* S) (e : AuxStruct4 K (fun _ : ι => m +
        1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (aux_sym_3790 p (fun _ : ι => m + 1) K (y
          b i)) := by
  simp only [wittMvpolyRingHomDef_8, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [wittMvpolyDef_10, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem coeff_mem_of_witt_submodule_lem [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : AuxStruct4 K fun _ : Fin N
    => m + 1)
    (aux_sym_8611 : Submodule K (AuxStruct4 K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittRingHomSumDef_2 p K m N y a)
        Q ∈ aux_sym_8611)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m))
        Q).coeff α ∈ aux_sym_8611 := by
  set G := ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K
      m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := AuxStruct4 K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (wittRingHomSumDef_2 p K m N y fun b => WittVector.mk p fun k => x (b,
            k)) Q := by
    intro x
    have h := aux_eq_lem_16167 (K := K)
      ((aeval (R := AuxStruct4 K fun _ : ι => m + 1) fun v => (C (x v) : AuxStruct4 K fun _ : ι => m +
          1)).restrictScalars K)
      (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have aux_sym_2202 : aux_sym_3628.map (((aeval (R := AuxStruct4 K fun _ : ι => m + 1) fun v => (C (x v) : AuxStruct4 K fun _ : ι =>
        m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (AuxStruct4 K fun _ : ι => m + 1) →ₐ[K] AuxStruct4 K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (AuxStruct4 K fun _ : ι => m + 1) →+* AuxStruct4 K fun _ : ι => m + 1)
        (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m)) =
          wittRingHomSumDef_2 p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [aux_sym_3628.map, witt_sum_of_mvpoly_lem p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v =>
          by simp)
        (fun u => by simp)]
      simp only [wittRingHomSumDef_2]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, aux_sym_2202]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff aux_sym_8611 (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have aux_sym_398 : ∀ x, eval x H = φ (aeval (R := AuxStruct4 K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have aux_sym_8200 : (∏ i ∈ d.support, (C (x i) : AuxStruct4 K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support,
        x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, aux_sym_8200, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ←
        smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have h_step_8519 : H = 0 := MvPolynomial.funext fun x => by
    rw [aux_sym_398, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, h_step_8519]
  simp

theorem finsupp_le_lem_23 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : AuxStruct4 K fun _ : Fin N => m + 1) (γ :
    ℝ)
    (hQ : Q ∈ submoduleDef_45 p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p
        K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (AuxStruct4 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2
      : ℕ) : ℤ)) 1 m
      (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m) i) := by
    intro i
    unfold wittMvpolyRingHomDef_8
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun b _ => (aux_sym_6310.aux_sym_3264.mul (δ := 0) ?_ ?_).aux_lem_439 (add_zero 1)
    · intro j _
      simp only [wittMvpolyDef_10, WittVector.coeff_mk]
      convert aux_sym_6310.aux_mem_lem_2527 (R := AuxStruct4 K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact aux_sym_6310.aux_mem_lem_2219 _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := mem_of_alg_hom_coeff_lem_2 (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (AuxStruct4 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) :
        ℤ)) (aux_sym_6310.aux_mono_lem_153 _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact aux_sym_6310.aux_mem_lem_2219 _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (aux_sym_6919.1 hQ) a ha
      rw [sum_eq_lem_677] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (aux_sym_8248 p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((aux_sym_8248 p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hmem) α hα
  rw [aux_sym_6310.finsupp_eq_lem_164] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section auxDef_10291
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def mvpolyDef_273 (σ : Type) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ (AuxStruct4 K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem aux_mono_lem_109 (σ : Type) : Monotone (mvpolyDef_273 p K ι m σ).F :=
  fun _ _ hxy _ hP β => aux_sym_6310.aux_mono_lem_153 (R := K) _ hxy (hP β)

theorem finsupp_prod_mem_of_mvpoly_lem_2 {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (AuxStruct4 K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (mvpolyDef_273 p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀
        ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (mvpolyDef_273 p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α
          : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (AuxStruct4 K fun _ : ι => m + 1)) r ∈ (mvpolyDef_273 p K ι
      m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact aux_sym_6310.aux_mem_lem_2219 _ _
    · exact zero_mem _
  have h := aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem (R := K) (mvpolyDef_273 p K ι m σ) (aux_mono_lem_109 p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p
        ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
          Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem mem_of_finset_lem_101 {P : AuxStruct4 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p :
        ℝ) ^ m) :
    P ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 γ := by
  refine aux_sym_6919.2 fun μ hμ => ?_
  have h1 := (aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hP) μ hμ
  rw [aux_sym_6310.finsupp_eq_lem_164] at h1
  have h2 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ μ
  have hind : (aux_sym_5845 (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [aux_sym_5845]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : aux_sym_377 p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end auxDef_10291

theorem aux_lem_26396 : wittMvpolySubmoduleDef_6 := by
  intro p _ K _ _ ι _ _ N m y Q γ aux_sym_8611 hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (AuxStruct4 K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have aux_sym_6778 : ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K σ m N y fun b => WittVector.mk p fun k => f
          (b, k)) Q := by
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) Q
    simp only [wittMvpolyRingHomDef_8, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K σ m N y fun b => WittVector.mk p fun k
      => f (b, k)) Q =
      aeval (R := AuxStruct4 K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m))
            Q) := by
    have h := aux_eq_lem_16167 (K := K) ((aeval (R := AuxStruct4 K fun _ : ι => m + 1) f).restrictScalars K)
      (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have aux_sym_2202 : aux_sym_3628.map (((aeval (R := AuxStruct4 K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (AuxStruct4 K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (AuxStruct4 K fun _ :
            ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (AuxStruct4 K fun _ : ι => m + 1) →+* MvPolynomial σ (AuxStruct4 K fun _ :
              ι => m + 1))
        (wittMvpolyRingHomDef_8 p K (Fin (N - 1) × ℕ) m N y (wittMvpolyDef_10 p K m)) =
          wittMvpolyRingHomDef_8 p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [aux_sym_3628.map, witt_sum_of_mvpoly_lem p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, aux_sym_2202]
  have h_step_20863 : ∀ v, f v ∈ (mvpolyDef_273 p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with aux_sym_6589
    · exact ha v.1 v.2 aux_sym_6589 β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [aux_sym_6778, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (coeff_mem_of_witt_submodule_lem p K m y Q aux_sym_8611 hNN α) ?_
  refine mem_of_finset_lem_101 p K ι m (finsupp_prod_mem_of_mvpoly_lem_2 p K ι m σ c f h_step_20863 α β) ?_
  have hw := finsupp_le_lem_23 p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end aux_sym_4781.AuxNs4098
