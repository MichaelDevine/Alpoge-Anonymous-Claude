import Proofs.WittVector.WittMvpolySubmodule99
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (mvpoly_eq_lem_134)

namespace AuxNs629

variable {K : Type} [Field K] {d r : ℕ}

theorem mvpoly_le_lem_90 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem mvpoly_sum_le_of_finset_lem_5 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem mvpoly_eq_zero_lem_5 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def auxDef_2471 (r : ℕ) (i : Fin d) : Fin 2 → AuxNs4792 r × Fin d :=
  ![(AuxNs4792.aux_decl_84, i), (AuxNs4792.aux_sym_1845, i)]

def aux_sym_6942 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h

theorem ne_zero_of_mvpoly_lem_19 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : aux_sym_6942 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem of_mvpoly_lem_399 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (aux_sym_6942 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem eq_of_mvpoly_lem_6 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (auxDef_2471 r i) (aux_sym_6942 (h i)) = aux_sym_4367 K d r h i := by
  have e : (rename (auxDef_2471 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (AuxNs4792.aux_sym_1845, i), X (AuxNs4792.aux_decl_84, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [auxDef_2471]
  exact DFunLike.congr_fun e (h i)

def aux_sym_2463 (r : ℕ) (i : Fin d) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1180, i) * X (AuxNs4792.aux_sym_1845, i) + X (AuxNs4792.aux_sym_2686, i) * X (AuxNs4792.aux_decl_84, i)

def mvpolyDef_112 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1180, i) ^ k * X (AuxNs4792.aux_sym_2686, i) ^ (G - k) *
      (G.choose k : MvPolynomial (AuxNs4792 r × Fin d) K)

def mvpolyFinsetSumDef_9 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  ∑ j ∈ Finset.range G, aux_sym_2463 r i ^ j * C c ^ (G - 1 - j)

theorem mvpoly_le_lem_70 (i : Fin d) :
    (aux_sym_2463 (K := K) r i).totalDegree ≤ 2 := by
  unfold aux_sym_2463
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem mvpoly_le_lem_212 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvpolyDef_112 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvpolyDef_112
  have h1 := totalDegree_mul (X (AuxNs4792.aux_sym_1180, i) ^ k * X (AuxNs4792.aux_sym_2686, i) ^ (G - k) :
    MvPolynomial (AuxNs4792 r × Fin d) K) (G.choose k : MvPolynomial (AuxNs4792 r × Fin d) K)
  have h2 := totalDegree_mul (X (AuxNs4792.aux_sym_1180, i) ^ k : MvPolynomial (AuxNs4792 r × Fin d) K)
    (X (AuxNs4792.aux_sym_2686, i) ^ (G - k))
  rw [mvpoly_eq_zero_lem_5] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvpoly_le_lem_304 (i : Fin d) (c : K) (G : ℕ) :
    (mvpolyFinsetSumDef_9 r i c G).totalDegree ≤ 2 * G := by
  refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (aux_sym_2463 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (aux_sym_2463 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (mvpoly_le_lem_70 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (AuxNs4792 r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem mvpoly_le_lem_122 (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (AuxNs4792 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      aux_sym_4367 K d r h i * Q₁ + X (AuxNs4792.aux_sym_1845, i) ^ G * Q₂ =
        X (AuxNs4792.aux_sym_1845, i) ^ δ * aux_sym_2463 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = aux_sym_6942 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := mvpoly_eq_lem_134 (ne_zero_of_mvpoly_lem_19 h0) (of_mvpoly_lem_399 hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvpolyDef_112 r i G k * rename (auxDef_2471 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvpolyDef_112 r i G k * rename (auxDef_2471 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_212 i hk')
      ((totalDegree_rename_le _ _).trans (mvpoly_le_lem_90 (h₁ k)))).trans
          (by omega))
  · refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_212 i hk')
      ((totalDegree_rename_le _ _).trans (mvpoly_le_lem_90 (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, aux_sym_2463, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have aux_sym_6527 := congrArg (rename (auxDef_2471 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have aux_sym_1305 : auxDef_2471 r i 0 = (AuxNs4792.aux_decl_84, i) := rfl
    have f1 : auxDef_2471 r i 1 = (AuxNs4792.aux_sym_1845, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, eq_of_mvpoly_lem_6, aux_sym_1305, f1] at aux_sym_6527
    unfold mvpolyDef_112
    simp only [mul_pow]
    linear_combination (-(X (AuxNs4792.aux_sym_1180, i) ^ k * X (AuxNs4792.aux_sym_2686, i) ^ (G - k) *
      (G.choose k : MvPolynomial (AuxNs4792 r × Fin d) K))) * aux_sym_6527

end AuxNs629

open AuxNs629 in
theorem aux_lem_7237 : AuxNs629 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_le_lem_122 (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (AuxNs4792.aux_sym_1845, i) ^ δ i * mvpolyFinsetSumDef_9 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (AuxNs4792.aux_sym_1845, i) ^ δ i : MvPolynomial (AuxNs4792 r × Fin d) K)
      (mvpolyFinsetSumDef_9 r i c G)
    have := mvpoly_le_lem_304 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvpolyFinsetSumDef_9 r i c G * (aux_sym_2463 r i - C c) = aux_sym_2463 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvpolyDef_27 K d r c i = aux_sym_2463 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (AuxNs4792 r × Fin d) K) * hsum + X
        (AuxNs4792.aux_sym_1845, i) ^ δ i * hg

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs1871

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def auxDef_6818 (v : aux_sym_384 (auxDef_2553 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem aux_lem_25494 (σ : ℤ) (t : Fin 3) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) (if t = 1 then 0 else σ) m
        (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < auxDef_2553 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : aux_sym_384 (auxDef_2553 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K t).coeff j = X w := by
    rw [aux_sym_3790, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * auxDef_6818 p m w := by
    by_cases ht : t = 1 <;> simp [auxDef_6818, w, ht]
  rw [hc, hw]
  exact aux_sym_6310.aux_mem_lem_2527 (R := K) (fun v => σ * auxDef_6818 p m v) w

private theorem witt_ring_hom_lem_2 (σ : ℤ) (θ : WittVector p K) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) 0 m
        (WittVector.map (C : K →+* AuxStruct4 K (auxDef_2553 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact aux_sym_6310.aux_mem_lem_2219 _ _

private theorem of_witt_lem_52 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v) σ m (auxDef_10120 p K m θ e i) := by
  have h0 := aux_lem_25494 (p := p) (K := K) (m := m) σ 0
  have h1 := aux_lem_25494 (p := p) (K := K) (m := m) σ 1
  have h2 := aux_lem_25494 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((witt_ring_hom_lem_2 σ θ).mul h0).aux_lem_439 (zero_add σ)
  have hl := ((h1.pow e).mul h2).aux_lem_439 (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem finsupp_sum_eq_of_witt_lem {θ : WittVector p K} {e : ℕ} {a : aux_sym_87 (auxDef_2553 2 (m + 1))} {c : K}
    {b : aux_sym_87 (auxDef_2553 3 (m + 1))} (hb : b ∈ (ev K _ (auxDef_10120 p K m θ e) (monomial a c)).support) :
    Finsupp.weight (auxDef_6818 p m) b = ∑ i, (aux_sym_8248 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (auxDef_6818 p m) b ≤ σ * ∑ i, (aux_sym_8248 p a i : ℤ) := by
    intro σ
    have aux_sym_398 : ev K _ (auxDef_10120 p K m θ e) (monomial a c) ∈
        (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v).F (σ * ∑ i, (aux_sym_8248 p a i : ℤ)) := by
      refine mem_of_alg_hom_coeff_lem_2 (K := K) (dep := auxDef_2553 2 (m + 1)) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => σ * auxDef_6818 p m v)
          (aux_sym_6310.aux_mono_lem_153 _)
        (fun c => ?_) (z := auxDef_10120 p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ c
      · exact of_witt_lem_52 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 aux_sym_398 b hb
    have hσ : Finsupp.weight (fun v => σ * auxDef_6818 p m v) b = σ * Finsupp.weight (auxDef_6818 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem finsupp_sum_eq_lem_18 (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = ∑ i, aux_sym_8248 p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_8248]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [aux_sym_8248]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [aux_sym_8248, aux_sym_8158, Finsupp.weight_single]
    · intro i _ hi
      simp [aux_sym_8248, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem finsupp_mem_of_witt_lem {θ : WittVector p K} {e : ℕ} {I : aux_sym_87 (auxDef_2553 2 (m + 1))}
    {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} {b : aux_sym_87 (auxDef_2553 3 (m + 1))}
    (hb : b ∈ (ev K _ (auxDef_10120 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a : ℤ) =
      Finsupp.weight (auxDef_6818 p m) b + Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_step_50472⟩ := aux_eq_lem_3130 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsupp_sum_eq_of_witt_lem hb', finsupp_sum_eq_lem_18, finsupp_sum_eq_lem_18, h_step_50472]
  simp [Finset.sum_add_distrib]

private theorem mem_of_witt_lem_21 {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : AuxStruct4 K (auxDef_2553 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ wittSubmoduleComapDef p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a ≠ N) :
    P ∈ wittSubmoduleComapDef p K m θ e g := by
  simp only [wittSubmoduleComapDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (auxDef_10120 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (b (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (auxDef_10120 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ (b (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (auxDef_10120 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsupp_mem_of_witt_lem hb
    obtain ⟨a', ha', hd'⟩ := finsupp_mem_of_witt_lem hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end AuxNs1871

open AuxNs1871 in
theorem aux_lem_22338 : AuxNs1871 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have h_step_12352 : ∀ a ∈ (P - P₁).support, Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [wittSubmoduleIInfDef, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨aux_sym_6919.2 fun a ha => aux_sym_6919.1 h.1 a (hsupp a ha).2, fun v e he aux_sym_3326 => ?_⟩
  refine mem_of_witt_lem_21 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_step_12352
  rw [add_sub_cancel]
  exact h.2 v e he aux_sym_3326

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end
