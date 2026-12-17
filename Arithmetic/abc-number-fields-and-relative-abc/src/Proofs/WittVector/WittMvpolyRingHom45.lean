import Proofs.WittVector.WittMvpolySubmodule107
import Foundations.WittVector.WittMvpolyPoly2

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem finsupp_lem_55 {σ : Type} (c : σ → ℕ) (a : aux_sym_87 (fun _ : σ => n)) :
    aux_sym_377 p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : aux_sym_384 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb =>
    simp only [aux_sym_377, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [aux_sym_377, Finsupp.weight_single, aux_sym_3308, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem aux_mem_lem_2335 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : AuxStruct4 K (fun _ : σ => n)}
    (h : Q ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ submoduleDef_45 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
  rw [aux_sym_6310.finsupp_eq_lem_164] at h1
  have h2 : ((Finsupp.weight (fun v : aux_sym_384 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), finsupp_lem_55]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem finsupp_eq_lem_57 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem finsupp_eq_zero_lem_3 {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem finsupp_eq_lem_30 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def aux_sym_1406 : auxDef_1121 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem witt_lem_41 (u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    aux_sym_6310.aux_sym_3264 (p := p) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m (c : WittVector p (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))]
  exact aux_sym_6310.aux_mem_lem_2219 u _

theorem aux_lem_28243 (u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ m (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with hj
  · exact aux_sym_6310.aux_mono_lem_153 u (h j hj) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

theorem aux_lem_21168 (u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(aux_sym_6521, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ m (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittDef_24, WittVector.coeff_mk]
  split_ifs with hj
  · exact aux_sym_6310.aux_mono_lem_153 u (h j hj) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

theorem aux_lem_15224 (u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (aux_sym_2730 m : ℕ)
    (hν : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ m (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n)) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) (((n : ℤ) - 1) * γ) m (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p K n aux_sym_2730) := by
  unfold aux_sym_9925
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((witt_lem_41 u m _).mul (hν.pow i)).aux_lem_439 (zero_add _)).mono (aux_sym_6310.aux_mono_lem_153 u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem coeff_mem_lem_54 (u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ) (h_step_53729 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (aux_sym_2730 j : ℕ) (hx : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) h_step_53729 j (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l)))
    (hν : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ j (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l) * aux_sym_9925 p K n aux_sym_2730).coeff j ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F ((h_step_53729 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (aux_lem_15224 u hγ aux_sym_2730 j hν)) j le_rfl

theorem coeff_aeval_eq_lem_2 (k : ℕ) (τ : ι → ℝ) :
    algHomDef_25 (s := s) (φ := φ) p K n k τ = aeval fun v : aux_sym_384 (fun _ : ι => n) =>
      (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl v.1.1) * aux_sym_9925 p K n (aux_sym_10288 n k τ v.1.1)).coeff
          v.1.2 := rfl

theorem coeff_lem_15 (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    algHomDef_25 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : aux_sym_384 (fun _ : ι => n))) =
      (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l) * aux_sym_9925 p K n (aux_sym_10288 n k τ l)).coeff j :=
  aeval_X _ _

theorem finsupp_mem_of_coeff_lem_2 (k : ℕ) (τ : ι → ℝ) (u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ)
    (G : aux_sym_384 (fun _ : ι => n) → ℤ)
    (hG : ∀ v : aux_sym_384 (fun _ : ι => n), (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl v.1.1) *
      aux_sym_9925 p K n (aux_sym_10288 n k τ v.1.1)).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (G v))
    (a : aux_sym_87 (fun _ : ι => n)) (c : K) :
    algHomDef_25 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (Finsupp.weight G a) := by
  rw [coeff_aeval_eq_lem_2]
  have hC : ∀ c : K, algebraMap K (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) c ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact aux_sym_6310.aux_mem_lem_2219 u c
  exact aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) (aux_sym_6310.aux_mono_lem_153 u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem aux_mem_lem_1286 (k : ℕ) (τ : ι → ℝ) (u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(aux_sym_6521, j), hj.2⟩ ≤ 0) (P : AuxStruct4 K (fun _ : ι => n)) :
    algHomDef_25 (s := s) (φ := φ) p K n k τ P ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : aux_sym_384 (fun _ : ι => n), (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl v.1.1) *
      aux_sym_9925 p K n (aux_sym_10288 n k τ v.1.1)).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F ((fun _ => 0) v) := fun v =>
    aux_sym_6310.aux_mono_lem_153 u (le_of_eq (by simp))
      (coeff_mem_lem_54 u 0 le_rfl v.1.1 _ v.1.2
        (aux_lem_28243 u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (aux_lem_21168 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := finsupp_mem_of_coeff_lem_2 k τ u _ hG a (P.coeff a)
  rwa [finsupp_eq_zero_lem_3] at h

theorem aux_mem_lem_481 (k : ℕ) (τ : ι → ℝ) (aux_sym_4323 : auxDef_1121 ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, aux_sym_4323 (Sum.inl l) ≤ c l) (hg : aux_sym_4323 aux_sym_6521 ≤ g) (a : aux_sym_87 (fun _ : ι => n)) (c₀ : K) :
    algHomDef_25 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ submoduleDef_45 p _ K (fun l => (aux_sym_4323 l : ℝ))
      (aux_sym_377 p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * aux_sym_377 p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) → ℤ := fun v => ((aux_sym_4323 v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : aux_sym_384 (fun _ : ι => n), (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl v.1.1) *
      aux_sym_9925 p K n (aux_sym_10288 n k τ v.1.1)).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F
        ((fun v : aux_sym_384 (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    aux_sym_6310.aux_mono_lem_153 u (le_of_eq (by push_cast; ring))
      (coeff_mem_lem_54 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aux_lem_28243 u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (aux_lem_21168 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := aux_mem_lem_2335 aux_sym_4323 (finsupp_mem_of_coeff_lem_2 k τ u _ hG a c₀)
  rw [finsupp_eq_lem_57, aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164] at h
  refine aux_sym_6919.2 fun b hb => (aux_sym_6919.1 h b hb).trans (le_of_eq ?_)
  have aux_sym_3322 := finsupp_lem_55 (p := p) c a
  have aux_sym_4126 := finsupp_lem_55 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -aux_sym_3322 - ((n : ℝ) - 1) * aux_sym_4126

theorem coeff_eq_lem_36 (hn : 0 < n) (aux_sym_2730 : ℕ) :
    (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p K n aux_sym_2730).coeff 0 = 1 := by
  let c₀ : WittVector p (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) →+* AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (wittDef_24 p K n) = 0 := by simp [c₀, wittDef_24]
  have e : (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p K n aux_sym_2730).coeff 0 = c₀ (aux_sym_9925 p K n aux_sym_2730) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, aux_sym_9925, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem coeff_eq_lem_159 {σ : Type} (hn : 0 < n) (l : σ) :
    (aux_sym_3790 p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : aux_sym_384 (fun _ : σ => n)) := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  exact dif_pos hn

theorem aux_lem_4556 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (algHomDef_25 (s := s) (φ := φ) p K n k τ).comp (aux_sym_2528 p (fun _ : ι => n) K) =
      (aux_sym_2528 p (fun _ : auxDef_1121 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : algHomDef_25 (s := s) (φ := φ) p K n k τ ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) =
      (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (coeff_eq_lem_159 hn l)).trans (coeff_lem_15 k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, coeff_eq_lem_36 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem aux_lem_26110 : mvpolyPrimeDef_26 := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := aux_mem_lem_1286 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = aux_decl_148 n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h b hb
    rw [finsupp_eq_lem_30] at h1
    show b (aux_decl_148 n hn) = 0
    omega
  ·
    have h := aux_mem_lem_1286 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((aux_sym_1406 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [aux_sym_1406])
      (fun j hj => by simp [aux_sym_1406, aux_sym_6521]) P
    have h' := aux_mem_lem_2335 aux_sym_1406 h
    have hω : ∀ l, aux_sym_1220 (ι := ι) (φ := φ) (s := s) l ≤ (aux_sym_1406 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [aux_sym_1220, aux_sym_1406]
    refine aux_sym_6919.2 fun b hb => (aux_lem_31732 hω b).trans
        ((aux_sym_6919.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, aux_sym_2376 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (aux_sym_6459 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [aux_sym_2376, aux_sym_6459]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : algHomDef_25 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ submoduleDef_45 p _ K
        (fun l => (aux_sym_6459 n k τ l : ℝ))
        (aux_sym_377 p (fun l => (aux_sym_10288 n k τ l : ℝ)) a + ((n : ℝ) - 1) * aux_sym_377 p 1 a) := by
      have := aux_mem_lem_481 (s := s) (φ := φ) (p := p) (K := K) k τ (aux_sym_6459 n k τ)
          (aux_sym_10288 n k τ) 1
        (fun l => le_rfl) (by simp [aux_sym_6459, aux_sym_6521]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine aux_sym_6919.2 fun b hb => (aux_lem_31732 hω b).trans ((aux_sym_6919.1 h b hb).trans ?_)
    exact add_le_add (aux_sym_6919.1 he a ha) (mul_le_mul_of_nonneg_left (aux_sym_6919.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : algHomDef_25 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ submoduleDef_45 p _ K 1
        (aux_sym_377 p 1 a + ((n : ℝ) - 1) * aux_sym_377 p 1 a) := by
      have := aux_mem_lem_481 (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine aux_sym_6919.2 fun b hb => (aux_sym_6919.1 h b hb).trans ?_
    calc aux_sym_377 p 1 a + ((n : ℝ) - 1) * aux_sym_377 p 1 a = n * aux_sym_377 p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (aux_sym_6919.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (aux_lem_4556 hn k τ) _

end aux_sym_5167.E.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs6853

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def aux_sym_6405 (v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n)) : ℤ := ((aux_sym_6459 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def aux_sym_3532 : aux_sym_6310.aux_sym_6440 (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (aux_sym_6405 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : AuxStruct4 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem finsupp_eq_lem_76 (a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) :
    Finsupp.weight (aux_sym_6405 p n k τ) a = (aux_sym_6278 p n k τ a : ℤ) := by
  rw [aux_sym_6278, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [aux_sym_6405]

theorem aux_mem_lem_454 {F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)} {N : ℕ}
    (h : F ∈ (aux_sym_3532 p K n k τ).F N) : F ∈ submoduleDef_14 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submoduleDef_14, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsupp_eq_lem_76] at h'
  exact_mod_cast h'

theorem aux_lem_10328 (l : auxDef_1121 ι φ s) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_3532 p K n k τ) (aux_sym_6459 n k τ l) m (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K l) := by
  intro j _
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (aux_sym_6405 p n k τ) (⟨(l, j), h⟩ : aux_sym_384 (fun _ : auxDef_1121 ι φ s =>
      n)) using 1
    simp [aux_sym_6405]
  · exact zero_mem _

theorem finsupp_eq_lem_48 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (aux_sym_10288 n k τ) a ≤ E) :
    Finsupp.weight (aux_sym_6459 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι φ s)
          (E - Finsupp.weight (aux_sym_10288 n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • aux_sym_10288 n k τ l) + (E - Finsupp.weight (aux_sym_10288 n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem finsupp_sum_eq_lem_9 (S : auxDef_1121 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (aux_sym_6459 n k τ v : ℤ) = (Finsupp.weight (aux_sym_6459 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}

theorem prod_of_witt_lem_2 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, aux_sym_6310.aux_sym_3264 Φ (γ v) m (f v)) :
    aux_sym_6310.aux_sym_3264 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact aux_sym_6310.aux_sym_3264.aux_sym_62
  | insert v t aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end AuxNs6853

end aux_sym_5167.E.AuxNs5223

end

end
