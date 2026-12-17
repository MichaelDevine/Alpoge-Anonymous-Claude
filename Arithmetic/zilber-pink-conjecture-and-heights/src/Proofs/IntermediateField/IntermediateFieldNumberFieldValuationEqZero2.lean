import Proofs.Complex.ComplexMod17
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation43
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation52

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.R.C
open Matrix Complex aux_sym_6671 aux_sym_6671.H aux_sym_6671.H.U aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 aux_sym_68)
open aux_sym_2832.aux_sym_7288 (aux_sym_638 ht aux_sym_7418 complexDef_221 aux_sym_10314 numberFieldRingHomAlgHomDef_14)
open scoped IntermediateField
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable {D : AuxStruct54} (C : D.AuxNs171) {ζ : ℂ}
theorem aux_lem_716 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (h_step_34477 : intermediateFieldMvpolyFinrankDef_3) (hST : auxDef_13006) (h_step_11193 : aux_sym_9078.aux_sym_6091.auxDef_9282) (h_step_3885 : aux_sym_9078.aux_sym_6091.auxDef_663) (hW : aux_sym_10314) (h_step_18106 : numberFieldRingHomAlgHomDef_14) (aux_sym_4629 : intermediateFieldRingHomAlgHomDef_4) (aux_sym_6922 : auxDef_5028)
    (aut : aux_sym_9078.F.auxDef_11238) (aux_sym_822 : auxDef_12089) (aux_sym_1814 : auxDef_2716 C) (z : aux_sym_2361 C ζ) (m₀ m c₁ n : ℕ) (aux_sym_3389 : m₀ ≤ aux_sym_6930) (aux_sym_8407 : m ≤ aux_sym_6930) (aux_sym_6691 : c₁ ≤ aux_sym_6930) (aux_sym_5404 : n ≤ aux_sym_6930)
    (h_step_47016 : ∃ c ≤ aux_sym_4729.A 260 aux_sym_6930, AuxNs5875.R.auxDef_3564 C ζ m n c) (aux_sym_10448 : ∃ c ≤ aux_sym_6930, aux_sym_4729.H.auxDef_11365 C ζ m₀ c) : ∃ c ≤ aux_sym_4729.A 261 aux_sym_6930,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : AuxStruct7 C m) x (k : AuxStruct297) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : aux_sym_360), AuxStruct249 I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    auxDef_4041 D U (x false) → D.AuxNs244 U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    algHomPrimeComplexDef I ζ m₀ c₁ P x y 𝒬 → aux_sym_270 D (x false) (X ^ c) ∨ aux_sym_7418 k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, aux_sym_1492, h_step_47016⟩ := h_step_47016
  obtain ⟨aux_sym_10146, aux_sym_4257, hH⟩ := le_of_complex_lem_92 aux_sym_6922 aut D C ζ z m n
  obtain ⟨aux_sym_4544, aux_sym_4065, h_step_34477⟩ := aux_sym_4729.H.aux_decl_580 (h_step_34477 n aux_sym_6930 aux_sym_8675 aux_sym_5404)
  obtain ⟨aux_sym_6327, aux_sym_3922, aux_sym_10448⟩ := aux_sym_10448
  obtain ⟨aux_sym_6317, h_step_35026, h7⟩ := aux_sym_3620.aux_sym_1315.ex <| (((aux_sym_3620.aux_sym_1315.aux_decl_6.add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow aux_sym_6327)).pow c₁).add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow aux_sym_6327)).add
    ((aux_sym_3620.aux_sym_1315.const m).add ((aux_sym_3620.aux_sym_1315.const 2).mul ((aux_sym_3620.aux_sym_1315.const m₀).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.pow aux_sym_6327))))
  obtain ⟨c, q, hc⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 261) (aux_sym_4729.H.aux_decl_580 (aux_le_lem_6471 n c2 (aux_sym_10146 + 1) 3 aux_sym_4544 aux_sym_6317 (aux_sym_4729.A 260 aux_sym_6930) (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (aux_sym_4729.AuxNs4961.aux_sym_151 aux_sym_5404) aux_sym_1492 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by omega))
    (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) (aux_sym_4729.AuxNs4961.up aux_sym_4065) (by
      subst h_step_35026
      exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd aux_sym_5944 aux_sym_5150 hpr aux_sym_4627 rel hQ => ?_⟩
  clear q aux_sym_1492 aux_sym_4257 aux_sym_4065 aux_sym_3922 h_step_35026 aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_5404
  have aux_sym_5471 := hd.two
  have aux_sym_514 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X aux_sym_5471 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_47016 L I x _ X Z T ξ ev N U N₀ v (aux_sym_4889 n c2 X) hd (aux_sym_514.trans aux_sym_5944) aux_sym_5150 hpr with h | ⟨J, aux_sym_2733, aux_sym_5952, h_step_27322, h_step_12163, h_step_16038, hl⟩
  · exact .inl (aux_lem_9130 h (by exact_mod_cast aux_sym_514))
  right
  have aux_sym_5868 : X ≤ aux_sym_4598 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, aux_sym_6285, aux_sym_4378, aux_sym_9989, ⟨Λ⟩⟩ := aux_sym_10448 (aux_sym_4598 n c2 X) aux_sym_2733 (aux_sym_5471.trans aux_sym_5868) h_step_12163
    (h_step_16038.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (aux_sym_5471.trans aux_sym_5868)
  replace hc := fun N => hc X aux_sym_5471 _ N le_rfl
  beta_reduce at h7
  generalize aux_sym_4598 n c2 X ^ aux_sym_6327 = Y at aux_sym_4378 Λ h7
  generalize aux_sym_4598 n c2 X ^ aux_sym_6317 = b at h7 hc
  obtain ⟨w, hw, G, aux_sym_6025, O, hd', ok, hto, sep, aux_sym_7136, hex, hB⟩ := hl m₀ l Y Λ lp aux_sym_9989 (by omega)
  obtain ⟨M, M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  obtain ⟨v', hM⟩ := hM w (aux_lem_6308 C aux_sym_822 (fun σ u m => aux_sym_1814 σ _ u U N₀ v m aux_sym_5150 hpr) hw)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ aux_sym_4598 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z aux_sym_6025 N m₀ l Y Λ G hd'.mod aux_sym_5471 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have aux_sym_3759 : 0 < Module.finrank (AuxNs187 T) (G.K T ξ) := Module.finrank_pos
  have aux_sym_5737 : 0 < (X + b) ^ (aux_sym_10146 + 1) := pow_pos (by omega) _
  have aux_sym_4170 : X + b ≤ (X + b) ^ (aux_sym_10146 + 1) := Nat.le_self_pow (by omega) _
  have aux_sym_10278 : (X + Y) ^ aux_sym_10146 ≤ (X + b) ^ (aux_sym_10146 + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (AuxNs187 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have aux_sym_6682 := IntermediateField.subset_adjoin (AuxNs187 T) (E := L)
  obtain ⟨ψ, aux_sym_2052, hψ, h_step_13476⟩ := h_step_34477 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (aux_sym_10146 + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (aux_sym_6682 _ ⟨.inl i, rfl⟩), (un _ Y _).1 (aux_sym_6682 _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (aux_sym_6682 _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (aux_sym_6682 _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (aux_sym_6682 _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (aux_sym_6682 _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono aux_sym_10278 (pow_le_pow_right₀ one_le_two aux_sym_10278)) aux_sym_5952 h_step_27322 sep aux_sym_7136 sat (aux_lt_lem_703 aux_sym_3759 aux_sym_5737 hBc)
  clear hc aux_sym_4170 aux_sym_10278
  have aux_sym_8921 : aux_sym_377 T (ψ : L) ≤ Module.finrank (AuxNs187 T) (G.K T ξ) := aux_sym_2988 _ ψ
  generalize Module.finrank (AuxNs187 T) (G.K T ξ) = N₁ at hF aux_sym_3759 hψ h_step_13476 aux_sym_8921
  generalize (X + b) ^ (aux_sym_10146 + 1) = W at hF aux_sym_5737 hψ h_step_13476
  have aux_sym_1682 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have aux_sym_8077 : N₁ * W * aux_sym_10732 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold aux_sym_10732; ring
  rw [aux_sym_1682] at hψ
  change aux_sym_4240 T (ψ : L) _ (2 ^ aux_sym_9634 n aux_sym_4544 X W N₁) at hψ
  rw [aux_sym_8077] at h_step_13476
  unfold aux_sym_5389 at hF
  have aux_sym_1531 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_13476 aux_sym_1531
  generalize aux_sym_9634 n aux_sym_4544 X W N₁ = E at hF hψ
  have x0 : val aux_sym_6025 (ψ : L) ≠ 0 := fun e => aux_sym_2052 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ aux_sym_6025 ψ D E N₁ Z hd'.mod.indep hψ aux_sym_8921 (by omega) (by omega) e))
  have aux_sym_10729 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_3885 m _ L _ X Z T ξ aux_sym_6025 N ψ D _ hd'.mod aux_sym_10729 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_step_7897 : 0 < X * D := Nat.mul_pos (by omega) aux_sym_1531
  have p0 : 0 < N * M := Nat.mul_pos hd'.mod.pos M0
  refine aux_lem_11278 (aux_lem_12440 hW ((hW k).2.1 _ p0) (h_step_18106 k (Fin m) y (y I.z) (val aux_sym_6025 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le aux_sym_10729 (one_le_pow₀ one_le_two)) (Nat.mul_pos h_step_7897 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · intro h_step_47882 hp q hn
    obtain ⟨aux_sym_10634, wz⟩ := hQ.1 h_step_47882 q
    have u : ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = h_step_47882.comap (algebraMap k ℂ) →
        ∀ a : ℕ, a ∣ N * M → O'.valuation (a : ℂ) = 1 := by
      rintro O' e a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (N * M : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← comap_iff_of_ring_hom_lem_22, e, comap_iff_of_ring_hom_lem_22, map_natCast] at this
    refine ⟨wz, fun O' e => ?_⟩
    have h_step_36111 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ aux_sym_10634 i)
    have aux_sym_8466 := u O' e N (Dvd.intro _ rfl)
    obtain ⟨F, _, le, hE⟩ := aux_lem_31812 aux_sym_4629 hd'.mod ok hto aux_sym_8466 (fun f a => rel f (a.mono aux_sym_4627 (pow_le_pow_right₀ one_le_two aux_sym_4627))) _
      (hM h_step_47882 O' q hp (u h_step_47882 rfl M (Dvd.intro_left _ rfl)) e)
    refine h_step_11193 m n L _ X Z T ξ aux_sym_6025 N I.z Q F O O' ψ _ hd'.mod hT (le (aux_sym_6682 _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 aux_sym_7136 aux_sym_8466 h_step_36111
      fun σ h1 h2 => h_step_13476 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
    simpa [aux_sym_1037] using (of_alg_hom_lem_118 aux_sym_7136 σ (MvPolynomial.X i)).1
  have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_5417 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_1247
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_step_7897
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := aux_le_lem_10673 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    (b := (E + X * D : ℕ)) a1 a2 (Nat.cast_nonneg _) (by
      rw [Nat.cast_mul (X * D) X, mul_div_cancel₀ _ (by positivity)]; linarith)
  have aux_sym_7098 := log_le_lem_728 (a := X + b) p0 (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have aux_sym_9858 : ((E + X * D : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have := Nat.le_mul_of_pos_left (E + X * D) (show 0 < X by omega)
    have : E + X * D + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem aux_lem_21200 (h2 : mvpolyRingHomAevalDef_8) (h_step_34477 : intermediateFieldMvpolyFinrankDef_3) (hST : auxDef_13006) (h_step_25021 : aux_sym_9078.aux_sym_6091.auxDef_10561) (h_step_11193 : aux_sym_9078.aux_sym_6091.auxDef_9282) (h_step_3885 : aux_sym_9078.aux_sym_6091.auxDef_663) (aux_sym_4629 : intermediateFieldRingHomAlgHomDef_4) (aux_sym_6922 : auxDef_5028)
    (aut : aux_sym_9078.F.auxDef_11238) (aux_sym_10256 : F.aux_sym_3740) (hW : aux_sym_10314) (h_step_18106 : numberFieldRingHomAlgHomDef_14) (aux_sym_822 : auxDef_12089) (h_step_47016 : AuxNs5875.R.auxDef_11346) : AuxNs5875.R.auxDef_12792 := by
  intro D K ζ aux_sym_6930 m₀ m c₁ aux_sym_7755 aux_sym_1814 aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_10448
  have aux_sym_8675 := aux_sym_7755.aux_sym_9322.aux_sym_7269
  choose! cn hC aux_sym_7077 using fun n (h : n < m) => aux_lem_716 K aux_sym_8675 h_step_34477 hST h_step_11193 h_step_3885 hW h_step_18106 aux_sym_4629 aux_sym_6922 aut aux_sym_822 aux_sym_1814 aux_sym_7755.aux_sym_9820 m₀ m c₁ n aux_sym_3389 aux_sym_8407 aux_sym_6691 (h.le.trans aux_sym_8407)
    (h_step_47016 D K ζ aux_sym_6930 m n aux_sym_7755 aux_sym_8407 (h.le.trans aux_sym_8407)) aux_sym_10448
  obtain ⟨c1, aux_sym_1323, hR⟩ := aux_lem_32968 K aux_sym_8675 h_step_25021 m aux_sym_8407 (le_self_add.trans aux_sym_7755.aux_sym_7755.2.1)
  obtain ⟨C, q, aux_sym_9197, hC⟩ : ∃ C ≤ aux_sym_4729.A 261 aux_sym_6930, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, aux_sym_4729.AuxNs4961.up aux_sym_1323, hC⟩
  obtain ⟨C', q', h2⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 266) (aux_sym_4729.H.aux_decl_580 (h2 m C _ (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (aux_sym_4729.AuxNs4961.aux_sym_151 aux_sym_8407) q))
  refine ⟨C' * (C + 1), by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun I x k _ y P 𝒬 hat his hz aux_sym_3199 hQ => ?_⟩
  obtain ⟨U, N, v, aux_sym_5150, hpr⟩ := aux_exists_lem_76 aux_sym_10256 (hat.2 false).1
  have h0 := aux_sym_6339 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) aux_sym_3199 with ⟨G, Q, aux_sym_4746, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, aux_sym_4627, aux_sym_8566, mod, aux_sym_2075⟩
  · right
    have aux_sym_10825 : 0 < G.natAbs := Int.natAbs_pos.2 aux_sym_4746
    refine aux_lem_11278 ((hW k).2.1 _ aux_sym_10825) (fun O q => ?_) ?_
    · obtain ⟨aux_sym_10634, wz⟩ := hQ.1 O q
      have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aux_sym_8037 O aux_sym_10634 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;>
        simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using a2
    have s2 := log_le_lem_728 (a := P ^ C') aux_sym_10825 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have aux_sym_7098 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have aux_sym_5471 : 2 ≤ X := aux_sym_3199.trans aux_sym_4627
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left aux_sym_8566 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod aux_sym_5471 (up _ aux_sym_9197)
  rcases aux_sym_7077 n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨aux_sym_5471, mod, aux_sym_2075, hat, r2 (aux_sym_8552 (algebraMap k ℂ) his aux_sym_4627)⟩
    (up _ (hC n nm)) aux_sym_5150 hpr aux_sym_4627 r1 hQ with h | h
  · exact .inl (aux_lem_9130 h top)
  · exact .inr (aux_lem_11278 h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 aux_sym_4627)) top))
theorem aux_lem_27667 (hW : aux_sym_10314) (cls : AuxNs5875.R.auxDef_12792) (s1 : AuxNs5875.R.auxDef_6252 true) (s2 : AuxNs5875.R.auxDef_6252 false) : AuxNs5875.R.auxDef_4405 := by
  intro S D ζ aux_sym_6930 m₀ aux_sym_7755 aux_sym_1814 aux_sym_3389 aux_sym_10448
  have aux_sym_8675 := aux_sym_7755.aux_sym_9322.aux_sym_7269
  choose m c aux_sym_7848 qc sp using fun t => (show AuxNs5875.R.auxDef_6252 t by cases t; exacts [s2, s1]) D _ ζ aux_sym_7755.aux_sym_9820 m₀ aux_sym_6930 aux_sym_7755.aux_sym_7755 aux_sym_3389
  choose e aux_sym_8398 he using fun t => aux_sym_4729.AuxNs4961.aux_decl_311 (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (aux_sym_7755.up (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl)) aux_sym_1814 (aux_sym_4729.AuxNs4961.aux_sym_151 aux_sym_3389) (aux_sym_7848 t) (qc t) (aux_sym_4729.AuxNs4961.aux_sym_7933 aux_sym_10448))
  choose d aux_sym_10135 hd using fun t => aux_sym_3620.aux_sym_1315.ex <| ((aux_sym_3620.aux_sym_1315.aux_decl_6.pow (c t)).add (aux_sym_3620.aux_sym_1315.const 1)).add
    (((aux_sym_3620.aux_sym_1315.aux_decl_6.pow (c t)).pow 2).mul ((((aux_sym_3620.aux_sym_1315.aux_decl_6.pow (c t)).pow 3).mul aux_sym_3620.aux_sym_1315.aux_decl_6).pow (e t)))
  replace aux_sym_10135 : ∀ t, d t ≤ aux_sym_4729.A 340 aux_sym_6930 := fun t => by
    rw [aux_sym_10135]
    have := qc t
    have := aux_sym_8398 t
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := aux_sym_10135 true
    have := aux_sym_10135 false
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun aux_sym_1793 => ?_⟩
  have aux_sym_5940 := aux_sym_6339 ξ
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two hA 3
    nlinarith⟩
  have aux_sym_3199 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key : ∀ t : Bool, aux_sym_7418 k (fun O => (aux_sym_9380 (S.C D) y O ↔ ¬ t) ∧ (t → complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y')) O ∧
      y' ∉ aux_sym_1032 (D.aux_sym_5807 3) {y})) (2 * (ht ξ / P) + A ^ (4 * (d false + d true))) := fun t => by
    obtain ⟨ℱ, f1, f2, aux_sym_2616⟩ := sp t y y' k ξ P pt hy' aux_sym_3199
    have hd := hd t P aux_sym_3199
    have aux_sym_4884 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at f2 aux_sym_2616
    beta_reduce at hd
    generalize P ^ c t = Q at f1 f2 aux_sym_2616 hd aux_sym_4884
    have u1 : P ≤ Q ^ 3 * P := Nat.le_mul_of_pos_left P (pow_pos aux_sym_4884 3)
    have aux_sym_8753 : Q ≤ Q ^ 3 * P := (Nat.le_self_pow (by omega) Q).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : (Q : ℝ) + 1 + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have aux_sym_6486 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 aux_sym_4884
    have aux_sym_10036 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ aux_sym_6486
    have aux_sym_6643 : (0 : ℝ) ≤ ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by positivity
    have o := (hW k).1 aux_sym_360 ℱ (fun q => q) (fun _ => Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t))
      (fun O => ∃ q ∈ ℱ, q O) (fun q hq => by
        obtain ⟨I, x, k', _, η, le, rfl, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aux_sym_2616 q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 aux_sym_5404 (aux_lem_11278 ((he t I x k' η _ q aux_sym_8407 (aux_sym_7089 _ aux_sym_8753).1 aux_sym_6691 (aux_sym_3199.trans u1)
          (aux_sym_7089 _ aux_sym_8753).2).resolve_left fun h => aux_sym_1793 (aux_lem_9130 h ?_)) (fun _ h => h) (by gcongr))
        rw [pow_succ A]; nlinarith [top t, mul_le_mul_of_nonneg_right aux_sym_10036 aux_sym_6643]) fun _ _ h => h
    refine aux_lem_11278 (aux_lem_12440 hW o f2 fun O _ a b => ⟨a.1, a.2, fun q hq h => b ⟨q, hq, h⟩⟩) (fun _ h => h) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 f1)
      (show 0 ≤ (Q : ℝ) * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t) by positivity)
    have e1 : (Q : ℝ) * (Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t)) =
        ht ξ / P + 1 / P + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by
      generalize ((Q ^ 3 * P : ℕ) : ℝ) ^ e t = w
      push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    linarith [top t]
  have aux_sym_7858 : 4 * (ht ξ / P) ≤ ht ξ / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  refine aux_lem_11278 (aux_lem_12440 hW (key false) (key true) fun O _ a b => ?_) (fun _ h => h) (by rw [pow_succ A]; nlinarith)
  have nb : ¬ aux_sym_9380 (S.C D) y O := fun h => b ⟨by simpa using h, by simp⟩
  exact ⟨by simpa using nb, fun _ => Or.resolve_left a nb⟩
end AuxNs1671.R.C
