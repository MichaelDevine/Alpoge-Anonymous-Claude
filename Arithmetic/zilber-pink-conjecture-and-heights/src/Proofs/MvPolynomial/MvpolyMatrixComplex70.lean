import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.MvPolynomial.MvpolyComplexNormEq4
import Proofs.MvPolynomial.MvpolyMatrixDetLt3
import Proofs.Matrix.MatrixSubmoduleLinearMap124
import Proofs.Matrix.MatrixDetSubmodule51
import Proofs.Matrix.MatrixFinsetCardIff2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex MvPolynomial aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_1764 AuxNs1671.S AuxNs6218
open aux_sym_2832 (co aux_sym_9323 aux_sym_267)
open aux_sym_6671.aux_sym_10665 (aux_decl_156)
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {e : AuxNs79 D μ₀ r B 𝔲} {W : Set (B.P r)}

theorem aux_lem_11905 (a : AuxStruct182) (w : W ⊆ B.X r) (M : ℕ) (k) : aux_sym_10665 W fun z => co M z.1 k := fun _ _ Φ v h m =>
  (((a.b.hB1 g r).1 _ (w m.self_of_nhds).1).2.2.1 _).comp (f := fun v i j => (Φ v).1 i j)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inl (i, j)))
theorem aux_lem_14525 (y : AuxStruct44) (w : W ⊆ B.X r) {f} (hf : B.D.aux_sym_8435 f) : aux_sym_10665 W fun z => f z.2 := fun _ _ Φ v h m =>
  let ⟨_, p, q⟩ := ((y.aux_lem_9062 B.D).2.1 f hf).2.1
  ((p _ ⟨_, (w m.self_of_nhds).2, rfl⟩).comp (f := fun v => B.D.co B.D.y₀ (Φ v).2)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 h (.inr i))).congr (m.mono fun _ m => (q _ (w m).2).symm)
def aux_sym_10448 (T : aux_sym_9078.aux_sym_3628 (g + r)) : ℝ := ∑ p : Fin r × Fin r, |(aux_sym_9323 T p.1 p.2).im|
theorem norm_exp_le_of_complex_lem_53 (a : AuxStruct182) (aux_sym_1524 : auxDef_11238) (fx : auxDef_13417) (im : linearMapComplexNormDef) (h₀ : μ₀ ∈ aux_sym_8060 D) {q σ} (N : AuxNs5404 e q σ) {b δ k : ℕ} (sr : aux_sym_4890 e b) {Γ}
    {s : Finset (aux_sym_3583 n ℚ)} {f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ} (hf : ∀ χ ∈ s, aux_sym_4554 δ χ ∧ AuxNs2025 D μ₀ Γ k χ (f χ)) : ∃ C c : ℝ, ∀ μ ∈ aux_sym_94 D μ₀, ∃ F,
      AuxNs564 D μ₀ μ F ∧ ‖∑ χ ∈ s, f χ F‖ ≤ C * Real.exp (aux_sym_10448 (e.σ μ).1) ^ (8 * b * δ * b) ∧
        ‖aux_sym_8367 σ (of F)‖ ^ 2 * (aux_sym_5730 (e.σ μ).1 * aux_decl_156 B.D (e.σ μ).2 ^ q) = c := by
  have m₀ : μ₀ ∈ aux_sym_94 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨_, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, AuxNs564 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! C hC using fun χ m => (hf χ m).2.bdd _ _ f1
  refine ⟨(∑ χ ∈ s, C χ) * Real.exp (aux_sym_10448 (e.σ μ₀).1) ^ (8 * b * δ * b), ‖aux_sym_8367 σ (of F)‖ ^ 2 * (aux_sym_5730 (e.σ μ₀).1 * aux_decl_156 B.D (e.σ μ₀).2 ^ q),
    fun μ m => ?_⟩
  obtain ⟨A, t, a1, a2, a3, -, aux_sym_6135⟩ := (hi μ m).2
  obtain ⟨aux_sym_6438, aux_sym_6135⟩ := aux_sym_6135 F f1
  have c := (G D ℂ 2).smul_mem I (AuxNs378 a2)
  have sh := aux_sym_2591.shift e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 aux_sym_1524 h₀ aux_sym_6438.1 c
  rw [add_mulVec, one_mulVec, aux_sym_6671.L.aux_eq_lem_10312, AuxNs5249.aux_decl_131 e a.l.aux_sym_8447 aux_sym_6438.1 a.l.aux_sym_1008 a.G.f.fld_267 c, neg_neg, ← a3] at sh
  obtain ⟨s1, s2, -, aux_sym_7098⟩ := sh
  refine ⟨_, aux_sym_6135, ?_, ?_⟩
  swap
  · erw [N.idx _ _ aux_sym_6438 _ (neg_mem c), aux_sym_5730, s1, s2]
    exact N.nm _ _ f1 _ (aux_lem_273 a1) _ aux_sym_6438.1 (by erw [mulVec_mulVec, mul_eq_one_comm.1 (aux_sym_2591.aux_sym_2239 a1).2, one_mulVec])
  have p : ∀ T : aux_sym_9078.aux_sym_3628 (g + r), 0 ≤ aux_sym_10448 T := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p' : ∀ (T : aux_sym_9078.aux_sym_3628 (g + r)) i j, |(aux_sym_9323 T i j).im| ≤ aux_sym_10448 T := fun T i j =>
    Finset.single_le_sum (f := fun p : Fin r × Fin r => |(aux_sym_9323 T p.1 p.2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  have tb := sr.2.2.2 t a2 _ (add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)) fun i j => by
    have k : ∀ i j, |aux_sym_2591.aux_sym_6682 (aux_sym_2591.aux_sym_8154 e ℝ t) i j| ≤ aux_sym_10448 (e.σ μ₀).1 + aux_sym_10448 (e.σ μ).1 := fun i j => by
      have u := congrArg Complex.im (congrFun₂ aux_sym_7098 i j)
      have v := congrFun₂ (aux_sym_2591.aux_lem_32327 e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 a1 m₀) i j
      rw [map_smul, show aux_sym_2591.aux_sym_8154 e ℂ (aux_sym_135 t) = _ from (aux_sym_2591.aux_eq_lem_15335 e ofRealHom.toAddMonoidHom t).symm] at u
      rw [show aux_sym_2591.aux_sym_6682 (aux_sym_2591.aux_sym_8154 e ℝ t) i j = (aux_sym_9323 (e.σ μ).1 i j).im - (aux_sym_9323 (e.σ μ₀).1 i j).im by
        rw [u, ← show _ = (aux_sym_9323 (e.σ μ₀).1 i j).im from v]; simp [aux_sym_2591.aux_sym_6682, aux_sym_267]]
      exact (abs_sub _ _).trans ((add_le_add (p' _ i j) (p' _ i j)).trans_eq (add_comm _ _))
    rw [show ∑ l, _ = aux_sym_2591.aux_sym_8154 e ℝ t i j by simp [aux_sym_2591.aux_sym_8154, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_3042],
      aux_sym_2591.aux_sym_92.1 ((aux_sym_2591.aux_eq_lem_14013 e t).symm.trans ((congrArg _ a2).trans (map_smul _ _ _)))]
    have := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
    obtain ⟨i | i | i, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective j <;>
      simp [aux_sym_2832.aux_sym_241, aux_sym_2832.aux_sym_7739, k, this]
  rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => ?_)
  erw [(hf χ u).2.index _ (neg_mem c) _ _ aux_sym_6438, norm_mul, mul_comm]
  refine mul_le_mul (hC χ u _ (aux_lem_273 a1)) ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC χ u _ a1))
  have S0 := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
  generalize aux_sym_10448 (e.σ μ₀).1 + aux_sym_10448 (e.σ μ).1 = S at tb S0
  rw [norm_mul, show ((8 * b * δ * b : ℕ) : ℝ) * S = 8 * (b * (δ * (b * S))) by push_cast; ring]
  have z : ∀ i, ‖AuxNs1671.aux_decl_221 ℂ χ i * (-(I • aux_sym_135 t)) i‖ ≤ δ * (b * S) := fun i => by
    rw [norm_mul]
    refine mul_le_mul ?_ (by simpa [aux_sym_135] using tb i) (norm_nonneg _) δ.cast_nonneg
    rw [AuxNs1671.aux_decl_221, norm_ratCast]
    exact_mod_cast aux_sym_4729.B.aux_le_lem_797 ((hf χ u).1 i)
  refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four]) ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => z i).trans ?_)) (norm_nonneg _) (by norm_num)
  rw [nsmul_eq_mul, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 sr.1) (by positivity)

theorem aux_sym_5037 (a : AuxStruct182) (y : AuxStruct44) (aux_sym_1524 : auxDef_11238) (fx : auxDef_13417) (im : linearMapComplexNormDef) (aux_sym_10648 : AuxNs6120) : AuxNs5946 := by
  intro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 aux_sym_8675 l1 aux_sym_1247 aux_sym_2187 sr fs sc lw sp δ F ⟨k, kl, s, f, aux_sym_1305, f2⟩ μ₁ m₁ aux_sym_849
  obtain ⟨q, σ, N⟩ := aux_sym_10648 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨f, hf, f2⟩ : ∃ f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ, (∀ χ ∈ s, aux_sym_4554 δ χ ∧ AuxNs2025 D μ₀ Γ k χ (f χ)) ∧
      ∀ μ F', AuxNs564 D μ₀ μ F' → (F μ = 0 ↔ ∑ χ ∈ s, f χ F' = 0) :=
    ⟨f, fun χ m => let ⟨u, v, _⟩ := aux_sym_1305 χ m; ⟨u, v.1, v.2, v.3, v.4, v.5⟩, f2⟩
  obtain ⟨l, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨C₀, c₀, fb⟩ := norm_exp_le_of_complex_lem_53 a aux_sym_1524 fx im h₀ N sr hf
  choose! F₁ f1 aux_sym_2616 aux_sym_9157 using fb
  have X : ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, AuxNs564 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * aux_sym_8367 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (aux_sym_2832.aux_sym_8744 z.1, aux_sym_135 z.2)))) ^ q * aux_sym_8367 σ (of (F₁ (l (aux_sym_2832.aux_sym_8744 z.1, aux_sym_135 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).2.wt μ F h u u0, ← Finset.sum_mul, u1, N.wt, show F₁ μ = (of F * u :) from u1]
    ring
  obtain ⟨k₁, aux_sym_5336, h, h1, h2, C₁, h3⟩ := fs.aux_sym_6938 _ (X _ m₁).1
  obtain ⟨⟨C₂, aux_sym_3055⟩, C₃, aux_sym_2416⟩ := And.intro fs.low sc.low
  obtain ⟨a2, aux_sym_3336, aux_sym_5952, ht⟩ := sc.aux_sym_5811
  have a1 := fs.law.1
  have n0 : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ t z.2 ≠ 0 ∧ 𝒥 z.2 ≠ 0 := fun z m => ⟨fun o => (aux_sym_3055 _ m.1).not_gt (by simp [o]),
    fun o => (aux_sym_2416 _ m.2).not_gt (by simp [o, a2.ne']), fun o => (aux_sym_2416 _ m.2).not_gt (by simp [o])⟩
  have n1 : ∀ z ∈ B.X r, aux_sym_2838 (co M) t z ≠ 0 := fun z m => norm_pos_iff.1
    ((mul_pos (norm_pos_iff.2 (n0 z m).1) (norm_pos_iff.2 (n0 z m).2.1)).trans_le (norm_le_of_complex_lem_121 _ _))
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (n1 _ (X _ m₁))
  replace c0 := mul_ne_zero_iff.1 c0
  have w : e.σ '' aux_sym_94 D μ₀ ⊆ B.X r := Set.image_subset_iff.2 X
  obtain ⟨N₀, aux_sym_3759⟩ : ∃ N, N = 8 * b * δ * b * (q * (a₁ * j)) := ⟨_, rfl⟩
  obtain ⟨d₁, d1⟩ : ∃ N, N = 2 * (k * a₁ * j) + k₁ * (r * r * N₀) := ⟨_, rfl⟩
  obtain ⟨d₂, d2⟩ : ∃ N, N = a₂ * (q * (k * a₁)) := ⟨_, rfl⟩
  refine ⟨d₁ + d₂ + 1, fun z => ψ z ^ (a₁ * j) / 𝒥 z.2 ^ (q * (k * a₁)) *
    (eval (co M z.1) h ^ (r * r * N₀) * (co M z.1 c.1 ^ (d₂ + 1) * t z.2 c.2 ^ (d₁ + 1))), Nat.succ_pos _, ?_, fun ι _ Φ v u m => ?_,
    ⟨?_, C₀ ^ (q * (a₁ * j)) * C₁ ^ (r * r * N₀) * √((c₀ * C₂) ^ (k * a₁ * j) * C₃ ^ (q * (k * a₁))), ?_⟩, ?_, fun μ m o => ?_⟩
  · have aux_sym_8407 : ∀ {x i}, x ≤ b → aux_sym_3620.Le i (δ + b) x := fun h => .aux_decl_256 (h.trans le_add_self)
    have aux_sym_6691 : ∀ {x i}, x ≤ δ → aux_sym_3620.Le i (δ + b) x := fun h => .aux_decl_256 (h.trans le_self_add)
    have aux_sym_5404 : ∀ {i}, aux_sym_3620.Le (i + 1) (δ + b) q := ((aux_sym_8407 sr.2.1).add .aux_sym_373).aux_sym_224 N.le.2
    rw [d1, d2, aux_sym_3759]
    exact aux_sym_3620.aux_sym_10407 (aux_sym_8675.mono le_add_self) (.add (.add (.add (.mul .aux_sym_373 (.mul (.mul (aux_sym_6691 kl) (aux_sym_8407 l1)) (aux_sym_8407 aux_sym_2187))) (.mul (aux_sym_8407 aux_sym_5336) (.mul
      (.mul (aux_sym_8407 sr.2.1) (aux_sym_8407 sr.2.1)) (.mul (.mul (.mul (.mul .aux_sym_373 (aux_sym_8407 le_rfl)) (aux_sym_6691 le_rfl)) (aux_sym_8407 le_rfl)) (.mul aux_sym_5404 (.mul (aux_sym_8407 l1) (aux_sym_8407 aux_sym_2187)))))))
        (.mul (aux_sym_8407 aux_sym_1247) (.mul aux_sym_5404 (.mul (aux_sym_6691 kl) (aux_sym_8407 l1))))) .aux_sym_373)
  · exact (((complex_analytic_of_eventually_lem fx h₀ (fun χ m => (hf χ m).2) p u m).pow _).div ((aux_lem_14525 y w aux_sym_5952 ι Φ v u m).pow _)
      (pow_ne_zero _ (n0 _ (w m.self_of_nhds)).2.2)).mul (((aux_sym_2832.aux_sym_5475.P.complex_analytic_of_mvpoly_lem_9 (analyticAt_pi_iff.2 fun k => aux_lem_11905 a w M k ι Φ v u m) h).pow _).mul
        (((aux_lem_11905 a w M _ ι Φ v u m).pow _).mul ((aux_lem_14525 y w (ht _) ι Φ v u m).pow _)))
  · rintro _ ⟨μ, m, rfl⟩ _ ⟨μ', m', rfl⟩ s₀ o
    obtain ⟨γ, u, rfl⟩ := sp μ m μ' m' ⟨s₀, fun z => n1 _ (X _ m') (by rw [o, z, zero_smul]), o⟩
    obtain ⟨u0, β, u1, δ, aux_sym_8753, aux_sym_10939, u4⟩ := lw γ u
    obtain ⟨v1, v2⟩ := N.law _ _ (f1 _ m') γ β δ (fs.law.2 β u1).1 (sc.law δ aux_sym_8753).1 aux_sym_10939 u4 μ m rfl
    obtain ⟨s₁, e1, e2⟩ := (fs.law.2 β u1).2 _ (X μ m).1
    obtain ⟨s₂, aux_sym_7858, aux_sym_755⟩ := (sc.law δ aux_sym_8753).2 _ (X μ m).2
    have aux_sym_9461 := (n0 _ (X _ m')).2.2
    simp only [p _ _ (f1 _ m'), p _ _ ((aux_lem_13783 u0 m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).2.inv γ u _ _ (f1 _ m'), ← v2]
    rw [v1] at o aux_sym_9461 ⊢
    obtain rfl : s₀ = s₁ * s₂ := smul_left_injective ℂ (n1 _ (X μ m)) (o.symm.trans (funext fun i => by
      simp only [aux_sym_2838, aux_sym_192, e1, aux_sym_7858, Pi.smul_apply, smul_eq_mul]; ring))
    simp only [aux_sym_192, e1, aux_sym_7858, aux_decl_721 h1, Pi.smul_apply, smul_eq_mul] at aux_sym_9461 ⊢
    rw [← mul_assoc (_ ^ (d₁ + d₂ + 1)), ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ aux_sym_9461) (pow_ne_zero _ (n0 _ (X μ m)).2.2)]
    have : ∀ A S d J x x' H U V : ℂ, s₁ ^ (2 * a₁) = d ^ a₁ → s₂ ^ a₂ * x' = J ^ j * x →
        (A ^ q * (S * d * J ^ q) ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) * x ^ (q * (k * a₁)) =
        (s₁ * s₂) ^ (d₁ + d₂ + 1) * (A ^ q * S ^ k) ^ (a₁ * j) * (H ^ (r * r * N₀) * (U ^ (d₂ + 1) * V ^ (d₁ + 1))) * x' ^ (q * (k * a₁)) :=
      fun A S d J x x' H U V e2 aux_sym_755 => calc
        _ = (A ^ q * S ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) *
          ((d ^ a₁) ^ (k * j) * (J ^ j * x) ^ (q * (k * a₁))) := by ring
        _ = _ := by rw [← e2, ← aux_sym_755, d1, d2]; ring
    exact this _ _ _ _ _ _ _ _ _ e2 aux_sym_755
  · rintro _ ⟨μ, m, rfl⟩
    have x := X μ m
    have aux_sym_8407 := aux_sym_373 (x := k * a₁) (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 (n0 _ x).2.2) (aux_sym_9157 μ m) (aux_sym_3055 _ x.1) (aux_sym_2416 _ x.2)
    have aux_sym_6691 := pow_le_pow_left₀ (norm_nonneg _) (aux_sym_2616 μ m) (q * (a₁ * j))
    have aux_sym_5404 := Finset.prod_le_prod₀ (s := .univ) (fun (p : Fin r × Fin r) _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun p _ => h3 _ x.1 p.1 p.2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← aux_sym_10448, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at aux_sym_5404
    have aux_sym_9087 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (co M (e.σ μ).1) c.1) (d₂ + 1))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (t (e.σ μ).2) c.2) (d₁ + 1)) (by positivity) (by positivity)
    have aux_sym_7089 := pow_le_pow_left₀ (by positivity) (norm_le_of_complex_lem_121 (co M (e.σ μ).1) (t (e.σ μ).2)) (d₁ + d₂ + 1)
    have p0 : 0 ≤ C₀ := le_of_mul_le_mul_right ((zero_mul _).trans_le ((norm_nonneg _).trans (aux_sym_2616 μ m))) (pow_pos (Real.exp_pos _) _)
    have aux_sym_2105 := norm_pos_iff.2 (n0 _ x).1
    rw [mul_pow, ← pow_mul (Real.exp _), ← aux_sym_3759] at aux_sym_6691
    simp only [p _ _ (f1 μ m), norm_mul, norm_div, norm_pow]
    generalize aux_sym_10448 (e.σ μ).1 = S, eval (co M (e.σ μ).1) h = H, aux_sym_8367 σ (of (F₁ μ)) = V, ∑ χ ∈ s, f χ (F₁ μ) = φ at aux_sym_8407 aux_sym_6691 aux_sym_5404 ⊢
    replace aux_sym_5404 := pow_le_pow_left₀ (by positivity) aux_sym_5404 N₀
    have p1 : 0 ≤ C₁ ^ (r * r * N₀) := le_of_mul_le_mul_right ((zero_mul _).trans_le (le_of_le_of_eq (le_trans (by positivity) aux_sym_5404)
      (by rw [← pow_mul, mul_pow]))) (pow_pos (pow_pos aux_sym_2105 k₁) (r * r * N₀))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left aux_sym_7089 (by positivity))
    refine le_of_eq_of_le ?_ ((mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right aux_sym_6691 (pow_nonneg (norm_nonneg H) (r * r * N₀))).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left aux_sym_5404 (pow_nonneg p0 (q * (a₁ * j)))))) aux_sym_8407 (by positivity) ?_) aux_sym_9087 (by positivity) ?_).trans_eq ?_)
    · ring
    · ring
    · rw [← pow_mul, mul_pow]; positivity
    · rw [← pow_mul, mul_pow C₁]; positivity
    · rw [d1, d2]; ring
  · simp [p _ _ (f1 _ m₁), ← f2 _ _ (f1 _ m₁), aux_sym_849, N.ne _ _ (f1 _ m₁), (n0 _ (X _ m₁)).2.2, h2, c0.1, c0.2]
  · simp [p _ _ (f1 _ m), (f2 _ _ (f1 _ m)).1 o, N.le.1.ne', a1.ne', aux_sym_3336.ne']
end AuxNs5875.AuxNs399
