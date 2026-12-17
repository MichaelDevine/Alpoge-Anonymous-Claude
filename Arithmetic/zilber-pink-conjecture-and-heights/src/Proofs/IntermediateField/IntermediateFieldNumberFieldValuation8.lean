import Proofs.MvPolynomial.MvpolyMatrixRingHom16
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5345
open Matrix Complex
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)

def aux_sym_10732 (n X : ℕ) : ℕ := (n + 3) * X * X
def aux_sym_4889 (n c X : ℕ) : ℕ := c * (aux_sym_10732 n X * (n + 4 + (X ^ c + 1) * aux_sym_10732 n X) ^ n) + 1
def aux_sym_4598 (n c X : ℕ) : ℕ := (X + aux_sym_4889 n c X) ^ c + X ^ c + X
def aux_sym_9634 (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * aux_sym_10732 n X + 2) ^ c
def aux_sym_5389 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (aux_sym_9634 n c' X W N + 1) +
  (X * (aux_sym_9634 n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem aux_le_lem_1668 (n c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ aux_sym_4598 n c2 X ^ aux_sym_6327 → N ≤ (X + l) ^ aux_sym_10046 →
    aux_sym_5389 n c2 aux_sym_4544 X l ((X + l) ^ aux_sym_10146) N ≤ X ^ c := by
  have hR : aux_sym_5800 (aux_sym_10732 n) := ((aux_sym_5800.const _).mul aux_sym_5800.aux_decl_6).mul aux_sym_5800.aux_decl_6
  have hK : aux_sym_5800 (aux_sym_4889 n c2) := ((aux_sym_5800.const _).mul (hR.mul (((aux_sym_5800.const (n + 4)).add
    (((aux_sym_5800.aux_decl_6.pow c2).add (aux_sym_5800.const 1)).mul hR)).pow n))).add (aux_sym_5800.const 1)
  have hY : aux_sym_5800 (aux_sym_4598 n c2) := (((aux_sym_5800.aux_decl_6.add hK).pow c2).add (aux_sym_5800.aux_decl_6.pow c2)).add aux_sym_5800.aux_decl_6
  have hl : aux_sym_5800 fun X => aux_sym_4598 n c2 X ^ aux_sym_6327 := hY.pow aux_sym_6327
  have hW := (aux_sym_5800.aux_decl_6.add hl).pow aux_sym_10146
  have hN := (aux_sym_5800.aux_decl_6.add hl).pow aux_sym_10046
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (aux_sym_5800.const 2)).pow aux_sym_4544
  have hD := (aux_sym_5800.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (aux_sym_5800.const 1)))).add
    (((aux_sym_5800.aux_decl_6.mul (hE.add (aux_sym_5800.aux_decl_6.mul hD))).add aux_sym_5800.aux_decl_6).add hl)).add (aux_sym_5800.aux_decl_6.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + aux_sym_4598 n c2 X ^ aux_sym_6327) ^ aux_sym_10046 := h2.trans (by gcongr)
  have h4 : (X + l) ^ aux_sym_10146 ≤ (X + aux_sym_4598 n c2 X ^ aux_sym_6327) ^ aux_sym_10146 := by gcongr
  generalize (X + l) ^ aux_sym_10146 = W at h4
  unfold aux_sym_5389 aux_sym_9634
  beta_reduce
  gcongr

theorem aux_lt_lem_703 {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have aux_sym_1531 : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos aux_sym_1531 _)

theorem aux_le_lem_10673 {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have aux_sym_2679 : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem aux_sym_2988 {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem aux_sym_216 (h_step_34477 : aux_sym_3096.algHomCardDef_3) (hST : aux_sym_3096.auxDef_13006) (h_step_47016 : aux_sym_3085) (hH : intermediateFieldComplexCardDef) (hD : auxDef_13858) (h_step_30684 : mvpolyPrimeComplexDef_2) (h_step_11193 : auxDef_9282) (h_step_3885 : auxDef_663)
    (h_step_12279 : numberFieldFinrankRingHomDef_47) (hP : auxDef_9964) (g M m n : ℕ) (lv : AuxNs34 g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_6522 g M) (τ τ' : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : aux_decl_822 g ℤ)
    (v' : ℕ → aux_decl_822 g ℤ) (𝒬 : Finset ℕ), AuxStruct249 I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    auxDef_4041 𝔥 τ → AuxNs244 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → aux_sym_10006 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') O t) →
    aux_sym_270 τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, h_step_47016⟩ := h_step_47016 g M m n lv
  obtain ⟨aux_sym_10146, hH⟩ := hH g M m n lv.1 (aux_lt_lem_1122 lv)
  obtain ⟨aux_sym_10046, hD⟩ := hD g M m n lv
  obtain ⟨aux_sym_4544, h_step_34477⟩ := h_step_34477 n
  obtain ⟨aux_sym_6327, hP⟩ := hP
  obtain ⟨c, hc⟩ := aux_le_lem_1668 n c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd aux_sym_5944 hz aux_sym_5150 hpr hk hN₀ hQ => ?_⟩
  have aux_sym_5471 := hd.two
  have aux_sym_514 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X aux_sym_5471 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_47016 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (aux_sym_4889 n c2 X) hd (aux_sym_514.trans aux_sym_5944) aux_sym_5150 hpr hN₀ with
    h | ⟨J, aux_sym_2733, aux_sym_5952, h_step_27322, h_step_12163, h_step_16038, hl⟩
  · exact .inl (aux_lem_30828 h (by exact_mod_cast aux_sym_514))
  right
  obtain ⟨l, lp, aux_sym_6285, aux_sym_4378, aux_sym_9989⟩ := hP (aux_sym_4598 n c2 X) aux_sym_2733 (aux_sym_5471.trans (Nat.le_add_left _ _)) h_step_12163
    (h_step_16038.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have aux_sym_1614 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) aux_sym_6285
  obtain ⟨G, aux_sym_6025, O, hd', ok, hto, sep, aux_sym_7136, hex, hB⟩ := hl l lp aux_sym_9989
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) aux_sym_6285)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ aux_sym_6025 N l G hd'.mod aux_sym_5471 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ aux_sym_6025 N l G hd'.mod aux_sym_5471 lp.pos ok
  have hF := hc X aux_sym_5471 l _ aux_sym_4378 hN
  have aux_sym_3759 : 0 < Module.finrank (AuxNs187 T) (G.K T ξ) := Module.finrank_pos
  have aux_sym_5737 : 0 < (X + l) ^ aux_sym_10146 := pow_pos (by omega) _
  have aux_sym_6308 : X ^ aux_sym_10146 ≤ (X + l) ^ aux_sym_10146 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, aux_sym_2052, hψ, h_step_13476⟩ := h_step_34477 L T hd'.mod.basis κ x ((X + l) ^ aux_sym_10146) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono aux_sym_6308 (pow_le_pow_right₀ one_le_two aux_sym_6308)) aux_sym_5952 h_step_27322 sep aux_sym_7136 sat
    (aux_lt_lem_703 aux_sym_3759 aux_sym_5737 hBc)
  have aux_sym_8921 : aux_sym_3096.aux_sym_377 T (ψ : L) ≤ Module.finrank (AuxNs187 T) (G.K T ξ) := aux_sym_2988 _ ψ
  generalize Module.finrank (AuxNs187 T) (G.K T ξ) = N₁ at hF aux_sym_3759 hψ h_step_13476 aux_sym_8921
  generalize (X + l) ^ aux_sym_10146 = W at hF aux_sym_5737 hψ h_step_13476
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
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_step_12279 k (Fin m) y (y I.z) (val aux_sym_6025 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le aux_sym_10729 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, aux_sym_1137⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, aux_sym_10634, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (comap_iff_of_ring_hom_lem_22 _ O' _).1 wp
      have h_step_44937 : ¬ p ∣ N := fun h => aux_sym_1137 (h.mul_right _)
      have aux_sym_8466 := aux_eq_lem_14526 O' vp pp h_step_44937
      have h_step_55485 : O'.valuation (2 * N : ℂ) = 1 := by
        have := aux_eq_lem_14526 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_step_44937
        simpa using this
      have hM' := hM O' rfl l lp aux_sym_1614 (by rintro rfl; exact aux_sym_1137 (Dvd.intro_left _ rfl))
      refine h_step_11193 m n L _ X Z T ξ aux_sym_6025 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 aux_sym_7136 aux_sym_8466 aux_sym_10634 fun σ h1 h2 => ?_
      exact h_step_13476 _ (hB σ h1 (h_step_30684 g M m n lv L I c₀ t τ τ' _ X Z T ξ aux_sym_6025 N l G v (v' l) O' (aux_sym_68 O σ) hd' lp odd ok hto
        hz' h_step_55485 aux_sym_10634 hM' (of_alg_hom_lem_118 aux_sym_7136 σ) ((comap_iff_of_ring_hom_lem_22 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_5417 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_1247
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := aux_le_lem_10673 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) aux_sym_1531)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := log_sum_le_lem_75 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have aux_sym_7098 := log_le_lem_728 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have aux_sym_9858 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem aux_lem_26005 : auxDef_12563 := by
  intro h2 h_step_34477 hST h_step_25021 h_step_47016 hH hD h_step_30684 h_step_11193 h_step_3885 h_step_12279 hP g M m lv
  choose cn aux_sym_7077 using fun n => aux_sym_216 h_step_34477 hST h_step_47016 hH hD h_step_30684 h_step_11193 h_step_3885 h_step_12279 hP g M m n lv
  obtain ⟨c1, hR⟩ := h_step_25021 g M m
  obtain ⟨C, aux_sym_9197, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz aux_sym_5150 hpr aux_sym_3199 hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) aux_sym_3199 with ⟨G, Q, aux_sym_4746, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, aux_sym_4627, aux_sym_8566, mod, aux_sym_2075⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have aux_sym_10825 : 0 < G.natAbs := Int.natAbs_pos.2 aux_sym_4746
    have s1 := log_sum_le_lem_75 𝒬 aux_sym_10825 fun p hp => by
      obtain ⟨pp, -, w, wp, aux_sym_10634, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := aux_eq_lem_14526 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aux_sym_3096.aux_sym_8037 w aux_sym_10634 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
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
  rcases aux_sym_7077 n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨aux_sym_5471, mod, aux_sym_2075, hat, hR _ L _ X _ T ξ ev N' I t mod aux_sym_5471 (up _ aux_sym_9197) (aux_sym_6694 (algebraMap k ℂ) his aux_sym_4627)⟩
    (up _ (hC n nm)) hz aux_sym_5150 hpr (hk.trans aux_sym_4627) (hN.trans (Nat.pow_le_pow_right two_pos aux_sym_4627)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, aux_sym_10634, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, aux_sym_10634, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt aux_sym_4627 hl)⟩) with h | h
  · exact .inl (aux_lem_30828 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 aux_sym_4627)) top))
end aux_sym_9078.aux_sym_6091.aux_sym_5345
