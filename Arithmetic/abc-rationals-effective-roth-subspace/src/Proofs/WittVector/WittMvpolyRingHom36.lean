import Proofs.WittVector.WittMvpolySubmodule93
import Foundations.WittVector.WittMvpolyPoly2

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem finsupp_lem_55 {σ : Type} (c : σ → ℕ) (a : aux_sym_87 (fun _ : σ => n)) :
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

private theorem aux_mem_lem_2335 {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : AuxStruct4 K (fun _ : σ => n)}
    (h : Q ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ submoduleDef_45 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
  rw [aux_sym_6310.finsupp_eq_lem_164] at h1
  have h2 : ((Finsupp.weight (fun v : aux_sym_384 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), finsupp_lem_55]
  exact mul_le_mul_of_nonneg_right h2 hp.le

private theorem finsupp_eq_lem_57 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

private theorem finsupp_eq_lem_97 {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

private def aux_sym_3517 : auxDef_6520 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

private theorem witt_lem_41 (u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    aux_sym_6310.aux_sym_3264 (p := p) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m
      (c : WittVector p (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n))]
  exact aux_sym_6310.aux_mem_lem_2219 u _

omit [Fact p.Prime] in
private theorem aux_lem_28243 (u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ m (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with hj
  · exact aux_sym_6310.aux_mono_lem_153 u (h j hj) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

omit [Fact p.Prime] in
private theorem aux_lem_9324 (u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(auxDef_3010, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ m (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittDef_9, WittVector.coeff_mk]
  split_ifs with hj
  · exact aux_sym_6310.aux_mono_lem_153 u (h j hj) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

private theorem aux_lem_2069 (u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ j (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n)) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) (((n : ℤ) - 1) * γ) j
      (wittFinsetSumDef (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((witt_lem_41 u j _).mul (hν.pow i)).aux_lem_439 (zero_add _)).mono (aux_sym_6310.aux_mono_lem_153 u)
    (mul_le_mul_of_nonneg_right hi' hγ)

private theorem coeff_mem_lem_34
    (u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ) (h_step_53729 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) h_step_53729 j (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl l)))
    (hν : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) γ j (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl l) * wittFinsetSumDef p K n m).coeff j ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F ((h_step_53729 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (aux_lem_2069 u hγ m j hν)) j le_rfl

private theorem finsupp_mem_of_coeff_lem (k : ℕ) (τ : ι → ℝ)
    (u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ) (G : aux_sym_384 (fun _ : ι => n) → ℤ)
    (hG : ∀ v : aux_sym_384 (fun _ : ι => n), (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl v.1.1) *
      wittFinsetSumDef p K n (aux_sym_5226 n k τ v.1.1)).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (G v))
    (a : aux_sym_87 (fun _ : ι => n)) (c : K) :
    aux_sym_9237 (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) c ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact aux_sym_6310.aux_mem_lem_2219 u c
  exact aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) (aux_sym_6310.aux_mono_lem_153 u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

private theorem aux_mem_lem_2586 (k : ℕ) (τ : ι → ℝ)
    (u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(auxDef_3010, j), hj.2⟩ ≤ 0) (P : AuxStruct4 K (fun _ : ι => n)) :
    aux_sym_9237 (s := s) (φ := φ) p K n k τ P ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := finsupp_mem_of_coeff_lem (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    aux_sym_6310.aux_mono_lem_153 u (le_of_eq (by simp))
      (coeff_mem_lem_34 u 0 le_rfl v.1.1 _ v.1.2
        (aux_lem_28243 u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (aux_lem_9324 u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : aux_sym_384 (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

private theorem aux_mem_lem_2204 (k : ℕ) (τ : ι → ℝ) (aux_sym_4323 : auxDef_6520 ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, aux_sym_4323 (Sum.inl l) ≤ c l) (hg : aux_sym_4323 auxDef_3010 ≤ g)
    (a : aux_sym_87 (fun _ : ι => n)) (c₀ : K) :
    aux_sym_9237 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ submoduleDef_45 p _ K (fun l => (aux_sym_4323 l : ℝ))
      (aux_sym_377 p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * aux_sym_377 p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) → ℤ := fun v => ((aux_sym_4323 v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : aux_sym_384 (fun _ : ι => n),
      (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl v.1.1) *
        wittFinsetSumDef p K n (aux_sym_5226 n k τ v.1.1)).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    aux_sym_6310.aux_mono_lem_153 u (le_of_eq (by push_cast; ring))
      (coeff_mem_lem_34 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aux_lem_28243 u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (aux_lem_9324 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := aux_mem_lem_2335 aux_sym_4323 (finsupp_mem_of_coeff_lem k τ u _ hG a c₀)
  rw [finsupp_eq_lem_57, aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164] at h
  refine aux_sym_6919.2 fun b hb => (aux_sym_6919.1 h b hb).trans (le_of_eq ?_)
  have aux_sym_3322 := finsupp_lem_55 (p := p) c a
  have aux_sym_4126 := finsupp_lem_55 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -aux_sym_3322 - ((n : ℝ) - 1) * aux_sym_4126

private theorem coeff_eq_lem_161 (hn : 0 < n) (m : ℕ) :
    (wittFinsetSumDef (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [wittDef_9]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, wittFinsetSumDef, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

private theorem aux_lem_18766 (k : ℕ) (τ : ι → ℝ) :
    (aux_sym_9237 (s := s) (φ := φ) p K n k τ).comp (aux_sym_2528 p (fun _ : ι => n) K) =
      (aux_sym_2528 p (fun _ : auxDef_6520 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : aux_sym_9237 (s := s) (φ := φ) p K n k τ ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) =
      (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (aux_sym_3790 p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [aux_sym_3790]
      rw [h0, h0, map_zero]
    · calc aux_sym_9237 (s := s) (φ := φ) p K n k τ ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0)
          _ = aux_sym_9237 (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [aux_sym_3790, hn]]
          _ = (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl l) *
              wittFinsetSumDef p K n (aux_sym_5226 n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, coeff_eq_lem_161 hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

theorem aux_eq_zero_lem_1849 (hn : 0 < n) (P : AuxStruct4 K (fun _ : ι => n)) :
    aux_sym_9237 (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (auxDef_10509 n hn) = 0} := by
  have h := aux_mem_lem_2586 (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (auxDef_10509 n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h b hb
  rw [finsupp_eq_lem_97] at h1
  change b (auxDef_10509 n hn) = 0
  omega

theorem aux_mem_lem_597 (P : AuxStruct4 K (fun _ : ι => n)) :
    aux_sym_9237 (s := s) (φ := φ) p K n k τ P ∈ submoduleDef_45 p _ K aux_sym_4783 0 := by
  have h := aux_mem_lem_2335 (p := p) aux_sym_3517
    (aux_mem_lem_2586 (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [aux_sym_3517])
      (fun j hj => by simp [aux_sym_3517, auxDef_3010]) P)
  have hω : ∀ l, aux_sym_4783 (ι := ι) (φ := φ) (s := s) l ≤ (aux_sym_3517 l : ℝ) := by
    rintro (l | _ | _) <;> simp [aux_sym_4783, aux_sym_3517]
  exact aux_sym_6919.2 fun b hb => (aux_lem_31732 hω b).trans ((aux_sym_6919.1 h b hb).trans (by simp))

theorem aux_mem_lem_1149 {P : AuxStruct4 K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ submoduleDef_45 p _ K 1 d) (he : P ∈ submoduleDef_45 p _ K (fun l => (aux_sym_5226 n k τ l : ℝ)) e) :
    aux_sym_9237 (s := s) (φ := φ) p K n k τ P ∈ submoduleDef_45 p _ K (aux_sym_7156 n k τ) (e + (n - 1) * d) ∧
      aux_sym_9237 (s := s) (φ := φ) p K n k τ P ∈ submoduleDef_45 p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := aux_mem_lem_2204 (s := s) (φ := φ) (p := p) (K := K) k τ
      (aux_sym_10334 n k τ) (aux_sym_5226 n k τ) 1 (fun l => le_rfl)
      (by simp [aux_sym_10334, auxDef_3010]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, aux_sym_7156 (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (aux_sym_10334 n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [aux_sym_7156, aux_sym_10334]
    refine aux_sym_6919.2 fun b hb => (aux_lem_31732 hω b).trans ((aux_sym_6919.1 h b hb).trans ?_)
    exact add_le_add (aux_sym_6919.1 he a ha) (mul_le_mul_of_nonneg_left (aux_sym_6919.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := aux_mem_lem_2204 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine aux_sym_6919.2 fun b hb => (aux_sym_6919.1 h b hb).trans ?_
    calc aux_sym_377 p 1 a + ((n : ℝ) - 1) * aux_sym_377 p 1 a = n * aux_sym_377 p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (aux_sym_6919.1 hd a ha) n.cast_nonneg

theorem mvpoly_lem_31 (U : MvPolynomial ι ℤ) :
    aux_sym_9237 (s := s) (φ := φ) p K n k τ (aux_sym_2528 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      aux_sym_2528 p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → auxDef_6520 ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (aux_lem_18766 k τ) _

end

end aux_sym_4781.AuxNs1107
