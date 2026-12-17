import Proofs.MvPolynomial.MvpolyMatrixDetLt3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs5875.aux_sym_8996
open aux_sym_2832.aux_sym_5475 (complexFinsetProdDef_5 aux_sym_8103)
open MvPolynomial in
theorem mvpoly_complex_iff_of_finset_lem_3 {A κ : Type} (Y : Set A) (θ : A → κ → ℂ) {𝒰 : Finset κ} {c₀} (c0 : c₀ ∈ 𝒰) {f : MvPolynomial (Option κ) ℂ} {c}
    (d : f.totalDegree ≤ c) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous ((1 + 𝒰.card) * (c + 1)) ∧ ∀ T ∈ Y,
      (eval (θ T) Q ≠ 0 ↔ T ∈ complexFinsetProdDef_5 Y θ 𝒰 ∧ eval (aux_sym_8103 θ c₀ 𝒰 T) f ≠ 0) := by
  have p : ∀ j, (X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous (1 + 𝒰.card) := fun j => (isHomogeneous_X ℂ j).mul (by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i)
  let q := fun o : Option κ => o.elim (X c₀ ^ (1 + 𝒰.card)) fun j => X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)
  refine ⟨∑ i ∈ .range (f.totalDegree + 1), q (some c₀) ^ (c - i + 1) * aeval q (homogeneousComponent i f), .sum _ _ _ fun i u => ?_,
    fun T m => ?_⟩
  · rw [show c + 1 = c - i + 1 + i by have := Finset.mem_range.1 u; omega, mul_add]
    exact ((p c₀).pow _).mul ((homogeneousComponent_isHomogeneous i f).aeval q (Option.rec (isHomogeneous_X_pow _ _) p))
  by_cases z : ∏ k ∈ 𝒰, θ T k = 0
  · exact iff_of_false (by simp [q, z]) fun u => u.1.2 z
  have n := Finset.prod_ne_zero_iff.1 z _ c0
  have e : (fun o => eval (θ T) (q o)) = eval (θ T) (q (some c₀)) • aux_sym_8103 θ c₀ 𝒰 T := funext fun o => by
    cases o <;> simp [q, aux_sym_8103, aux_sym_9078.F.aux_sym_138] <;> field_simp
    ring
  rw [and_iff_right ⟨m, z⟩, map_sum, Finset.sum_congr rfl fun i u => show _ = eval (θ T) (q (some c₀)) ^ (c + 1) *
    eval (aux_sym_8103 θ c₀ 𝒰 T) (homogeneousComponent i f) by
      rw [map_mul, map_pow, aeval_eq_bind₁, aux_sym_2832.eval_eq_lem_132, e, aux_sym_2832.aux_lem_5346 (homogeneousComponent_isHomogeneous i f), ← mul_assoc, ← pow_add]
      rw [Finset.mem_range] at u
      congr 2; omega, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]
  simp [q, n, z]

open Matrix Complex aux_sym_6671 AuxNs1671 Filter Topology AuxNs1671.AuxNs6218 AuxNs1671.L AuxNs1671.aux_sym_1764
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_2832 (co aux_sym_9323)
variable {n g r M : ℕ} {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {𝔲 : aux_sym_2832.Sub r}
  (aux_sym_1524 : auxDef_11238) (fx : auxDef_13417) (im : linearMapComplexNormDef) (h₀ : μ₀ ∈ aux_sym_8060 D) (e : AuxNs79 D μ₀ r B 𝔲)
include aux_sym_1524 fx im h₀
theorem aux_sym_6532 : ∃ (F' : aux_sym_3583 n ℂ → aux_sym_2504 D μ₀) (η : aux_sym_3583 n ℚ → aux_sym_3583 n ℂ → ℝ), (∀ μ ∈ aux_sym_94 D μ₀, AuxNs564 D μ₀ μ (F' μ)) ∧ 0 ≤ η ∧
    (∀ Λ k χ f, AuxNs2025 D μ₀ Λ k χ f → ∃ C : ℝ, ∀ μ ∈ aux_sym_94 D μ₀, ‖f (F' μ)‖ ≤ η χ μ * C) ∧ ∀ ν : ℂ → aux_sym_3583 n ℂ, (∀ u ∈ AuxNs14, ν u ∈ aux_sym_94 D μ₀) →
      (aux_sym_9292 (ex aux_sym_212) fun u => (aux_sym_2832.aux_sym_8744 (e.σ (ν u)).1, aux_sym_135 (e.σ (ν u)).2)) → (∀ i j, (fun u => (Real.exp |(aux_sym_9323 (e.σ (ν u)).1 i j).im| : ℂ)) ∈ ex aux_sym_212) →
        (∀ i j, (fun u => F' (ν u) i j) ∈ ex aux_sym_212) ∧ ∀ χ, (fun u => (η χ (ν u) : ℂ)) ∈ ex aux_sym_212 := by
  have m₀ : μ₀ ∈ aux_sym_94 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, AuxNs564 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! A t a1 a2 a3 aux_sym_6438 aux_sym_6135 using fun μ m => (hi μ m).2
  obtain ⟨g1, g2, -⟩ := aux_sym_1524 n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  refine ⟨_, fun χ μ => ‖aux_sym_2832.aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ -(I • aux_sym_135 (t μ)))‖, fun μ m => (aux_sym_6135 μ m _ f1).2, fun _ _ => norm_nonneg _, fun Λ k χ f h =>
    (h.bdd _ _ f1).imp fun c' b' μ m => ((congrArg norm (h.index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.AuxNs378 (a2 μ m)))) _ _
      (aux_sym_6135 μ m _ f1).1)).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left (b' _ (g1 _ _ (a1 μ m) (a1 μ m)).2) (norm_nonneg _)),
    fun ν n1 t1 t2 => ?_⟩
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ AuxNs14, ‖φ u‖ ≤ Real.exp (c * ‖t (ν u)‖)) → φ ∈ ex aux_sym_212 := fun c φ h => by
    refine aux_lem_7908 (pow_mem ((ex aux_sym_212).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact ((mul_le_mul (le_abs_self c) (aux_sym_6438 _ (n1 u m)) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have aux_sym_9368 : aux_sym_9292 (ex aux_sym_212) fun u => I • aux_sym_135 (t (ν u)) := .smul (.aux_decl_151 fun i => .aux_decl_157 (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t (ν u)‖)]))) I
  have aux_sym_9616 : aux_sym_9292 (ex aux_sym_212) fun u => (A (ν u)).map ofReal *ᵥ μ₀ := ((t1.aux_sym_378 l).aux_sym_60 aux_sym_9368).aux_sym_3986 fun u m => by
    rw [← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 _ (n1 u m)).symm
  replace aux_sym_9616 : (fun u => (‖(A (ν u)).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex aux_sym_212 := complex_norm_iff_lem_2.2 fun i => aux_sym_9616 (LinearMap.proj i)
  replace aux_sym_9616 : (fun u => ((C' * (1 + ‖(A (ν u)).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex aux_sym_212 := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex aux_sym_212).smul_mem (pow_mem (add_mem (one_mem _) aux_sym_9616) N) (C' : ℂ)
  have aux_sym_647 : aux_sym_9292 (ex aux_sym_212) fun u => (A (ν u))⁻¹.map ofReal := .aux_decl_68 fun i j => mem_of_complex_norm_lem_6 aux_sym_9616 fun u _ m =>
    (norm_real ((A (ν u))⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 _ (n1 u m)) i j))
  have aux_sym_3929 : aux_sym_9292 (ex aux_sym_212) fun u => ad D.L ℂ (-(I • aux_sym_135 (t (ν u)))) := aux_sym_9368.aux_sym_378 (aux_sym_6671.L.aux_sym_5248 D.L ℂ ∘ₗ (-LinearMap.id))
  refine ⟨(((aux_sym_9292.const 1).add aux_sym_3929).aux_sym_79.mul (aux_sym_647.aux_sym_79.mul (.const (of F)))).aux_sym_6188, fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖aux_decl_221 ℂ χ i‖) _ fun u _ =>
    ((norm_real _).trans (norm_norm _)).trans_le ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))⟩
  rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [aux_sym_135] using norm_le_pi_norm (t (ν u)) i) (norm_nonneg _)
variable (a : AuxStruct182) (y : AuxStruct44) (aux_sym_9054 : auxDef_4243) {Γ} (gp : e.subgroupDef_3 M Γ) {c h_step_4764 h_step_6179} (aux_sym_1573 : aux_sym_2832.aux_sym_8606 g M c h_step_4764) (b : B.D.Base M θ h_step_6179) (k : ℕ)
  (s : Finset (aux_sym_3583 n ℚ)) {G : aux_sym_298.AuxStruct92} {Φ π} (h : aux_sym_1905 M (e.σ '' aux_sym_94 D μ₀) G Φ π)
include a y aux_sym_9054 gp aux_sym_1573 b h
theorem complex_norm_iff_of_finset_lem {c₀ : aux_sym_2832.aux_sym_3063 g r M × κ} {𝒰 : Finset _} {U} (c : c₀ ∈ 𝒰) (o : Loc θ Φ c₀ 𝒰 U) : ∃ Ψ : _ → ℂ, aux_sym_298.AuxNs5212 U Ψ ∧ ∀ f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ,
    (∀ χ ∈ s, AuxNs2025 D μ₀ Γ k χ (f χ)) → ∃ φ : _ → ℂ, (AnalyticOnNhd ℂ φ U.Ω ∧ (∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ v' = φ v) ∧
      ∃ C : ℝ, ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * ‖Ψ v‖) ∧ ∀ v ∈ U.Ω, ∀ μ F, AuxNs564 D μ₀ μ F → Φ v = e.σ μ →
      (φ v = 0 ↔ ∑ χ ∈ s, f χ F = 0) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := aux_sym_9054 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, aux_sym_5432, hE⟩ := aux_lem_8436 a (a.b.aux_sym_9596 g r M _ h_step_4764 aux_sym_1573)
  obtain ⟨j, aux_sym_3336, hj⟩ := b.full
  obtain ⟨F₁, η, f1, aux_sym_5940, f2, aux_sym_2616⟩ := aux_sym_6532 aux_sym_1524 fx im h₀ e
  have X : ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' aux_sym_94 D μ₀ := fun v m => h.im.1.le ⟨v, (o.om.le m).1, rfl⟩
  choose! ν n1 aux_sym_6544 using id w'
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v => ((∑ χ ∈ s, (η χ (ν v) : ℂ)) ^ q * aux_sym_8367 σ (of (F₁ (ν v))) ^ k) ^ (E * j) *
    ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)), fun β xl => ?_, fun f hf => ?_⟩
  · obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := o.aux_sym_9921 β xl
    obtain ⟨aux_sym_3541, aux_sym_8301⟩ := aux_sym_2616 _ (fun u m => n1 _ (xl.2.1 m)) (t1.aux_sym_3986 fun u m => by rw [aux_sym_6544 _ (xl.2.1 m)])
      fun i j => aux_lem_7908 (t2 i j) fun u _ m => by rw [aux_sym_6544 _ (xl.2.1 m)]
    have aux_sym_651 := sum_mem fun χ (_ : χ ∈ s) => aux_sym_8301 χ
    rw [Finset.sum_fn] at aux_sym_651
    exact aux_iff_lem_1872.1 (mul_mem (pow_mem (mul_mem (pow_mem aux_sym_651 q) (pow_mem (eval_lem_7 (a := fun u (x : _ × _) => F₁ (ν (β u)) x.1 x.2)
      (fun x => aux_sym_3541 x.1 x.2) σ) k)) _) (mul_mem (pow_mem aux_sym_9222 _) (pow_mem aux_sym_8421 _)))
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, AuxNs564 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * aux_sym_8367 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (aux_sym_2832.aux_sym_8744 z.1, aux_sym_135 z.2)))) ^ q * aux_sym_8367 σ (of (F₁ (l (aux_sym_2832.aux_sym_8744 z.1, aux_sym_135 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  choose! t ht using fun χ m => f2 _ _ _ _ (hf χ m)
  refine ⟨fun v => ψ (Φ v) ^ (E * j) * ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)),
    ⟨fun v m => ((complex_analytic_of_eventually_lem fx h₀ hf p (h.aux_sym_5420 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')).pow _).mul
      (((((o.aux_sym_5420 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul ((((o.aux_sym_5420 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)),
    fun v m v' m' i => ?_, ((∑ χ ∈ s, |t χ|) ^ q) ^ (E * j), fun v m => ?_⟩, fun v m μ F u w => ?_⟩
  · obtain ⟨μ, m₁, e1⟩ := w' v m
    obtain ⟨μ', m₂, e2⟩ := w' v' m'
    obtain ⟨γ, u, z, z0, rfl⟩ := (gp.2.2 μ m₁ μ' m₂).1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : z = 0 := S.eq_zero_of_linear_map_lem_18 fun φ => (Submodule.mem_bot ℚ).1 (aux_sym_6671.L.aux_sym_4674.1 z0 φ)
    rw [aux_sym_6671.L.aux_eq_zero_lem_1359, add_zero, mul_one] at m₂ e2
    obtain ⟨β, u1, δ, aux_sym_8753, aux_sym_10939, u4⟩ := gp.2.1 γ u
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m₂)
    obtain ⟨v1, v2⟩ := v γ β δ (aux_sym_2832.aux_sym_9218 a.l u1) (((y.lv _ M).1 δ).1 aux_sym_8753).1 aux_sym_10939 u4 μ m₁ rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ aux_sym_8753 _ (X μ m₁).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [← e1, ← e2, p _ _ (f1 _ m₂), p _ _ ((aux_lem_13783 (gp.1.1 γ u) m₁).2 (f1 _ m₂))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m₂), ← v2, v1, show θ (aux_sym_192 β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact aux_decl_3 v0.1.2 v0.2 (hE β u1 _ (X μ m₁).1 _)
  · simp only [show ψ (Φ v) = _ from aux_sym_6544 v m ▸ p _ _ (f1 _ (n1 v m)), ← ofReal_sum, norm_mul, norm_pow]
    rw [← mul_assoc (_ ^ (E * j)) (_ ^ (E * j)), ← mul_pow, ← mul_assoc (_ ^ q), ← mul_pow]
    gcongr
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun χ _ => aux_sym_5940 χ _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => (ht χ u _ (n1 v m)).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (t ψ)) u)) (aux_sym_5940 χ _))))
  · simp [show ψ (Φ v) = _ from w ▸ p μ F u, (d2 μ F u).1, (c' v m).1, (c' v m).2, q0.ne', aux_sym_5432.ne', aux_sym_3336.ne']
end AuxNs5875.aux_sym_8996
