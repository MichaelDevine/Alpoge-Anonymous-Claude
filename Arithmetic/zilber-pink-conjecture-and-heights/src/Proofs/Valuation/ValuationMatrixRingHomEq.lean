import Proofs.Valuation.ValuationMatrixLocalRingIff
import Proofs.Polynomial.PolyMatrixRingHomEq3

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_9078.aux_sym_6397 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10109 aux_sym_10798 AuxNs369 aux_sym_4569)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma eq_of_ring_hom_complex_lem_48 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {ω : ℂ} {n : ℕ} (aux_sym_7789 : O.valuation (n : ℂ) = 1)
    (e : ω ^ n = 1) : σ ω = ω := AuxNs2418.eq_of_ring_hom_complex_lem_53 h aux_sym_7789 e
lemma aux_eq_lem_5110 {M : ℕ} (M0 : M ≠ 0) : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := by
  have := (aux_lem_30912 (n := 8 * M ^ 2) (by positivity)).pow_eq_one
  rw [← this, aux_sym_7288.aux_sym_9820]; push_cast; rfl
lemma aux_sym_5807 {M L : ℕ} (hM : 64 ∣ M) {O : ValuationSubring ℂ} (v1 : O.valuation (M * L : ℂ) = 1) : ∃ k, k ≠ 0 ∧ M = 4 * k ∧
    O.valuation 2 = 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation (L : ℂ) = 1 := by
  obtain ⟨h_step_51333, aux_sym_5601⟩ := aux_sym_6978 O.valuation (aux_sym_7145 _ M) (aux_sym_7145 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  exact ⟨k, by rintro rfl; simp [hk] at h_step_51333, hk, (aux_sym_6978 O.valuation (by simpa using aux_sym_7145 O.valuation 2)
    (aux_sym_7145 _ (2 * k)) (by rw [← h_step_51333, hk]; congr 1; push_cast; ring)).1, h_step_51333, aux_sym_5601⟩
lemma aux_eq_lem_15992 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {L : ℕ} (v2 : O.valuation 2 = 1)
    (aux_sym_5601 : O.valuation (L : ℂ) = 1) : σ (aux_sym_7288.aux_sym_9820 L) = aux_sym_7288.aux_sym_9820 L ∧ σ (aux_sym_10798 (2 * L) 1) = aux_sym_10798 (2 * L) 1 := by
  have k : ∀ L : ℕ, O.valuation (L : ℂ) = 1 → σ (aux_sym_7288.aux_sym_9820 L) = aux_sym_7288.aux_sym_9820 L := fun L aux_sym_5601 =>
    eq_of_ring_hom_complex_lem_48 h (by push_cast; rw [show (8 : ℂ) = 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, aux_sym_5601]; simp)
      (aux_eq_lem_5110 (by rintro rfl; simp at aux_sym_5601))
  refine ⟨k L aux_sym_5601, ?_⟩
  have := k (2 * L) (by push_cast; rw [map_mul, v2, aux_sym_5601, one_mul])
  simpa only [aux_sym_7288.aux_sym_9820, aux_sym_10798, Int.cast_one] using this
lemma aux_lem_27593 {G L : ℕ} {𝔥 h_step_36266 : Lie G} {u u' : AuxNs196 G ℤ} (c : AuxNs1940 L u u') (h : aux_sym_7490 L 𝔥 h_step_36266 u) : aux_sym_7490 L 𝔥 h_step_36266 u' := by
  simp only [aux_sym_7490, zmod_iff_lem_20, map_mul] at *
  rwa [← c]
lemma aux_lem_18111 {G L : ℕ} {𝔥 : Lie G} {u : AuxNs196 G ℤ} (h : aux_sym_7490 L 𝔥 𝔥 u) (n : ℕ) : aux_sym_7490 L 𝔥 𝔥 (u ^ n) := by
  induction n with
  | zero => exact fun A hA => ⟨A, hA, by simp [zmod_iff_lem_20]⟩
  | succ n ih =>
    intro A hA
    obtain ⟨B, hB, e⟩ := h A hA
    obtain ⟨C, hC, e'⟩ := ih B hB
    refine ⟨C, hC, ?_⟩
    simp only [zmod_iff_lem_20, map_mul, pow_succ] at *
    rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]
lemma aux_lem_32239 {M : ℕ} {c₀ : aux_sym_6119 g M} {T : aux_sym_3628 (g + r)} {O : ValuationSubring ℂ} {U : Finset (aux_sym_3063 g r M)} (hU : finsetDef_90 U)
    {x : aux_sym_3063 g r M → ℂ} {χ : ℂ} (e : χ * ∏ c ∈ U, x c = 1) (hχ : χ ∈ O) (hx : ∀ c, x c ∈ O)
    (ex : ∀ c, x c = complexDef_371 c₀ T c) : AuxStruct77 c₀ T O := by
  classical
  refine ⟨fun c => by have := hx c; rwa [ex] at this, U, hU, fun c hc => ?_⟩
  rw [← Finset.mul_prod_erase U x hc, mul_left_comm] at e
  have := (aux_sym_6978 O.valuation ((O.valuation_le_one_iff _).2 (hx c)) ((O.valuation_le_one_iff _).2
    (mul_mem hχ (prod_mem fun c _ => hx c))) (by rw [e, map_one])).1
  rwa [ex] at this

theorem aux_lem_30282 (sys : auxDef_1105) (aux_sym_6922 : ringHomComplexDef_50) (act : auxDef_5434) (aux_sym_1814 : finrankDef_41) : complexDef_368 := by
  rintro g r M m lw I c₀ ⟨U, c₁⟩ T T' S C X 𝔲 L O σ ⟨hT, hT', n0, -, h_step_6212, rat⟩ ⟨aux_sym_2787, h_step_41719, h_step_26876, -⟩ alg aux_sym_4960 hL v1 hS aux_sym_8025 hσ
    γ st ⟨k', hk'⟩
  obtain ⟨k, aux_sym_5270, hk, v2, h_step_51333, aux_sym_5601⟩ := aux_sym_5807 lw.1 v1
  have h_step_43083 := hL.pos
  have G := aux_lem_32239 aux_sym_2787 h_step_41719 (hS _) (fun c => hS _) fun c => (rat c).1
  have G' := aux_lem_32239 aux_sym_2787 h_step_26876 (hS _) (fun c => hS _) fun c => (rat c).2
  obtain ⟨u, mk, e, he⟩ := aux_sym_6922 g r M lw σ c₀ T hT T' hT' n0 (aux_eq_lem_15992 aux_sym_8025 v2 h_step_51333).1 fun c => by
    rw [← (rat c).1, ← (rat c).2, hσ]
  have aux_sym_1102 : 0 < 32 * L ^ 2 := by positivity
  obtain ⟨pm, hu⟩ := he L _ aux_sym_1102 dvd_rfl
  have aux_sym_6534 : O.valuation (aux_sym_7288.aux_sym_9820 M) = 1 := aux_eq_lem_12235 _ (by rw [hk]; positivity) (aux_eq_lem_5110 (by omega))
  have z0 : aux_sym_7288.aux_sym_9820 M ≠ 0 := fun c => by simp [c] at aux_sym_6534
  have := (aux_lem_26890 sys g r M L c₀ lw.1 hL T' hT' (aux_sym_7288.aux_sym_9820 M ^ e / aux_sym_7288.aux_sym_9820 M ^ k') O γ.1 _ v1 (by simp [aux_sym_6534]) G'
    ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) (pm (aux_eq_lem_15992 aux_sym_8025 v2 aux_sym_5601).2)
    fun x hx => by
      have h1 := hk' x hx
      have h2 := aux_sym_8025 _ (aux_lem_6723 sys hT n0 hk aux_sym_5270 (fun c => by have := alg (I.u c); rwa [(rat c).1] at this) h_step_43083.ne' x)
        ((O.valuation_le_one_iff _).1 (le_of_complex_lem_18 sys hT hk aux_sym_5270 v2 G h_step_43083.ne' x).1)
      have h3 := O.valuation.map_add_lt h2 h1
      rw [hu, h_step_6212, sub_add_sub_cancel] at h3
      rwa [Valuation.map_sub_swap, show aux_sym_7288.aux_sym_9820 M ^ e / aux_sym_7288.aux_sym_9820 M ^ k' * aux_sym_2578 L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
        aux_sym_2578 L c₀ T' (γ.1 *ᵥ x) = (aux_sym_7288.aux_sym_9820 M ^ e * aux_sym_2578 L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
          aux_sym_7288.aux_sym_9820 M ^ k' * aux_sym_2578 L c₀ T' (γ.1 *ᵥ x)) / aux_sym_7288.aux_sym_9820 M ^ k' by field_simp, map_div₀, map_pow, aux_sym_6534, one_pow, div_one]).1
  exact aux_lem_27593 (zmod_iff_lem_20.2 ((zmod_iff_lem_20.1 (mk.aux_sym_6375 L _ aux_sym_1102 ⟨32 * L, by ring⟩)).trans (zmod_iff_lem_20.1 this).symm))
    ((aux_sym_1814 g r σ T T' u 𝔲 mk aux_sym_4960).2 L h_step_43083)

lemma eq_of_ring_hom_prime_lem_3 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {l : ℕ} (lp : l.Prime)
    (aux_sym_2124 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D f : ℕ} {q c : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (aux_sym_7638 : IsAlgebraic ℚ U) (hω : ω ^ l ^ (f + 1) = 1) (hi : (ω ^ i) ^ l ^ f ≠ 1) (ht : σ t = ω ^ i * t)
    (hU : σ^[n] U = ω ^ q * U) (aux_sym_1531 : 0 < D) (aux_sym_6589 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l ^ (f + 1) * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd aux_sym_1531.ne' l lp.ne_one
  have aux_sym_9551 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t aux_sym_9551
  have aux_sym_6612 : ρ ≠ 0 := by rintro rfl; exact t0 (zero_pow aux_sym_9551.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ ρ = μ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ aux_sym_6612).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have aux_sym_1112 : μ ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, m1, pow_right_comm, hω, one_pow]
  have aux_sym_9946 : ω ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul', hω, one_pow]
  have aux_sym_3731 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at aux_sym_1112
  have aux_sym_4032 : O.valuation ((l ^ (e + f + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, aux_sym_2124, one_pow]
  have v1 : O.valuation (U ^ s / ρ ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (zpow_ne_zero _ aux_sym_6612)),
      ← pow_left_inj₀ zero_le' zero_le' aux_sym_9551.ne', map_pow, map_zpow₀, ← pow_mul, mul_comm, aux_sym_6589, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have al : IsAlgebraic ℚ (U ^ s / ρ ^ c) := mem_algebraicClosure_iff.1 (div_mem
    (mem_algebraicClosure_iff.2 (aux_sym_7638.pow s)) (zpow_mem (mem_algebraicClosure_iff.2 (ta.of_pow aux_sym_9551)) c))
  have aux_sym_7635 := (AuxNs2418.lt_of_ring_hom_complex_lem_3 h al ((O.valuation_le_one_iff _).1 v1.le) n).2
  have hm : σ^[n] (U ^ s / ρ ^ c) = σ^[n] U ^ s / σ^[n] ρ ^ c := by
    clear hU aux_sym_7635
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀, map_zpow₀, map_pow]
  rw [hm, hU, AuxNs2418.eq_of_ring_hom_complex_lem_60 (eq_of_ring_hom_complex_lem_48 h aux_sym_4032 aux_sym_1112) hμ, mul_pow, mul_zpow, mul_div_mul_comm, ← sub_one_mul, map_mul, v1,
    mul_one] at aux_sym_7635
  have zp : ∀ (x : ℂ) (N : ℕ) (a : ℤ), x ^ N = 1 → (x ^ a) ^ N = 1 := fun x N a e => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
  have aux_sym_4725 := aux_eq_lem_4209 O.valuation aux_sym_4032 (by
    rw [div_pow, pow_right_comm, zp _ _ q aux_sym_9946, zp _ _ c (by rw [pow_right_comm, aux_sym_1112, one_pow]), one_pow, div_one]) aux_sym_7635
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (pow_ne_zero _ aux_sym_3731))] at aux_sym_4725
  have pr : IsPrimitiveRoot μ (l ^ (e + f + 1)) :=
    orderOf_eq_prime_pow (by rwa [pow_add, pow_mul, m1]) aux_sym_1112 ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ aux_sym_3731, div_eq_one_iff_eq (zpow_ne_zero _ aux_sym_3731)]
    calc _ = ((μ ^ n) ^ c) ^ i := by simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = (ω ^ i) ^ (s * q) := by rw [← aux_sym_4725]; simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = _ := by rw [← m1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

lemma aux_lem_27164 {G l m : ℕ} {h : AuxNs196 G ℤ} (c : AuxNs1940 l (h ^ (m * l)) 1) (n : ℕ) : AuxNs1940 (l ^ n) (h ^ (m * l ^ n)) 1 := by
  have aux_sym_8121 : ∀ (q : ℤ) (X : AuxNs196 G ℤ) (k : ℕ), ∃ Y : AuxNs196 G ℤ, (1 + q • X) ^ k = 1 + (k * q) • X + (q * q) • Y :=
    fun q X k => by
      induction k with
      | zero => exact ⟨0, by rw [pow_zero]; module⟩
      | succ k ih =>
        obtain ⟨Y, hY⟩ := ih
        refine ⟨Y + (k : ℤ) • (X * X) + q • (Y * X), ?_⟩
        simp only [pow_succ, hY, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
  rcases n with _ | n
  · exact fun i j => by simp
  induction n with
  | zero => simpa using c
  | succ n ih =>
    obtain ⟨X, hX⟩ := aux_sym_4059.1 ih
    obtain ⟨Y, hY⟩ := aux_sym_8121 ((l ^ (n + 1) : ℕ) : ℤ) X l
    refine aux_sym_4059.2 ⟨X + ((l : ℤ) ^ n) • Y, ?_⟩
    rw [pow_succ l (n + 1), ← mul_assoc, pow_mul, hX, hY]
    module
lemma aux_lem_31220 {L : ℕ} {a : AuxNs196 (g + r) ℤ} (h : AuxNs51 L a) (n : ℕ) : (∀ x, wt (a ^ n *ᵥ x) = wt x) ∧
    (∀ x i, (16 : ℤ) ∣ pp (a ^ n *ᵥ x - x) i) ∧
    ∀ j, ∃ z : AuxStruct24 (g + r), a ^ n *ᵥ low ℤ g j - low ℤ g j = ((32 * L ^ 2 : ℕ) : ℤ) • z := by
  induction n with
  | zero => exact ⟨by simp, by simp, fun j => ⟨0, by simp⟩⟩
  | succ n ih =>
    simp only [pow_succ' a, ← mulVec_mulVec]
    refine ⟨fun x => by rw [aux_eq_lem_1607 h, ih.1], fun x i => ?_, fun j => ?_⟩
    · have := dvd_add (aux_lem_8891 h (a ^ n *ᵥ x) i) (ih.2.1 x i)
      rwa [← Pi.add_apply, ← map_add, sub_add_sub_cancel] at this
    · obtain ⟨z, hz⟩ := ih.2.2 j
      obtain ⟨z', hz'⟩ := aux_lem_22942 (aux_lem_2368 h j)
      exact ⟨a *ᵥ z + z', by rw [eq_add_of_sub_eq hz, mulVec_add, mulVec_smul, add_sub_assoc, hz', smul_add]⟩
lemma aux_eq_lem_8133 {G : ℕ} (k : ℤ) (A : AuxNs196 G ℤ) : aux_sym_345 (k • A) = (k : ℚ) • aux_sym_345 A := by
  ext i j; simp only [aux_sym_345, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
lemma aux_eq_lem_7101 {G : ℕ} (A B : AuxNs196 G ℤ) : aux_sym_345 (A + B) = aux_sym_345 A + aux_sym_345 B := by
  ext i j; simp only [aux_sym_345, map_apply, Matrix.add_apply, Int.cast_add]
lemma aux_lem_24728 {G L : ℕ} (h_step_43083 : L ≠ 0) {𝔥 : Lie G} {N : AuxNs196 G ℤ} (h : aux_sym_7490 (L ^ 2) 𝔥 𝔥 (1 + (L : ℤ) • N)) (k : ℤ) :
    AuxNs5404 L 𝔥 (k • N) := fun A hA => by
  obtain ⟨B, hB, e⟩ := h A hA
  obtain ⟨Z, aux_sym_5944⟩ := aux_sym_4059.1 e
  obtain ⟨C, hC⟩ : ∃ C, C = N * A - B * N - (L : ℤ) • Z := ⟨_, rfl⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at aux_sym_5944
  have eB : B = A + (L : ℤ) • C := by rw [hC]; linear_combination (norm := module) (-1 : ℤ) • aux_sym_5944
  have aux_sym_10237 : aux_sym_345 C ∈ 𝔥 := by
    have := 𝔥.smul_mem (L : ℚ)⁻¹ (sub_mem hB hA)
    rwa [eB, aux_eq_lem_7101, aux_eq_lem_8133, add_sub_cancel_left, Int.cast_natCast, inv_smul_smul₀ (by exact_mod_cast h_step_43083)] at this
  refine ⟨k • C, aux_eq_lem_8133 k C ▸ 𝔥.smul_mem _ aux_sym_10237, aux_sym_4059.2 ⟨k • (C * N + Z), ?_⟩⟩
  have : B * N = A * N + (L : ℤ) • (C * N) := by rw [← smul_mul_assoc, ← add_mul, ← eB]
  rw [this] at hC
  rw [smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (-k) • hC

theorem aux_lem_23076 (sys : auxDef_1105) (aux_sym_6922 : ringHomComplexDef_50) (aux_sym_1814 : finrankDef_41) (aut : F.auxDef_11238) : numberFieldPrimeComplexDef_2 := by
  rintro g r M lw c₀ T k _ y 𝔲 l n a₁ O z π ⟨hT, h_step_36945, hy⟩ n0 aux_sym_4960 lp lt v1 h_step_18391 h_step_47251 h_step_36118 aux_sym_4537 aux_sym_6534 la
  obtain ⟨κ, h_step_15108, hκ, v2, h_step_51333, aux_sym_2124⟩ := aux_sym_5807 lw.1 v1
  have aux_sym_7933 := lp.pos
  have rk : ∀ c, complexDef_371 c₀ T c ∈ k := fun c => by have := (y (c, (none, c₀))).2; rwa [hy] at this
  have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
  have aux_sym_5601 : O.valuation ((l ^ n : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, aux_sym_2124, one_pow]
  have aux_sym_1175 : ∀ s : ℤ, ¬ (l : ℤ) ∣ s → IsCoprime s ((l ^ n : ℕ) : ℤ) := fun s hs => by
    rw [Nat.cast_pow]; exact ((Nat.prime_iff_prime_int.1 lp).irreducible.coprime_iff_not_dvd.2 hs).symm.pow_right
  have p1 : 0 < l ^ (n + 1) := pow_pos aux_sym_7933 _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p1
  have t0 : t ≠ 0 := by rintro rfl; exact h_step_47251 (zero_pow p1.ne')
  have ta := (of_complex_lem_325 k h_step_18391).of_pow p1
  obtain ⟨q, q0, aux_sym_10744⟩ := aux_ne_zero_lem_712 O (of_complex_lem_325 k h_step_18391) h_step_47251 h_step_36118
  obtain ⟨σ, fx, aux_sym_8025, ne⟩ := aux_sym_4978 k (aux_lem_11536 aut) O q0 aux_sym_10744 (ta.pow (l ^ n)) fun b hb e => by
    rw [pow_succ, pow_mul, map_pow] at h_step_36118 aux_sym_4537
    have aux_sym_3879 := (pow_lt_one_iff_of_nonneg zero_le' aux_sym_7933.ne').1 h_step_36118
    exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ t0))) aux_sym_3879
      lp.one_lt).not_ge (e.symm.le.trans (aux_sym_4537 b hb (e.trans_lt aux_sym_3879)))
  have pr := aux_lem_30912 p1.ne'
  have : NeZero (l ^ (n + 1)) := ⟨p1.ne'⟩
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by rw [div_pow, ← map_pow, fx _ h_step_18391, div_self h_step_47251])
  have hi1 : (ex (1 / (l ^ (n + 1) : ℕ)) ^ i) ^ l ^ n ≠ 1 := fun e => ne (by
    rwa [hi, div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ t0)] at e)
  have li : ¬ l ∣ i := by
    rintro ⟨j, rfl⟩
    exact hi1 (by rw [← pow_mul, mul_right_comm, ← pow_succ', pow_mul, pr.pow_eq_one, one_pow])
  have om : ex (1 / (l ^ n : ℕ)) = ex (1 / (l ^ (n + 1) : ℕ)) ^ (l : ℤ) := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast aux_sym_7933.ne'
    rw [← aux_lem_5761]; congr 1; push_cast; field_simp; ring
  obtain ⟨u, mk, e, he⟩ := aux_sym_6922 g r M lw σ c₀ T hT T hT n0 (fx _ h_step_36945) fun c => fx _ (rk c)
  have aux_sym_8751 : ∀ N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∃ m, ¬ l ∣ m ∧ AuxNs1940 (l ^ n) (u N ^ (m * l ^ n)) 1 := fun N aux_sym_3759 d => by
    obtain ⟨h', aux_sym_4725⟩ := aux_exists_lem_544 (N := l) fun i j => dvd_trans ⟨32 * l, by push_cast; ring⟩
      (((he l N aux_sym_3759 d).1 (aux_eq_lem_15992 aux_sym_8025 v2 aux_sym_2124).2).2.1 i j)
    rw [zmod_iff_lem_20, map_mul, map_one] at aux_sym_4725
    obtain ⟨m, lm, hm⟩ := AuxNs2418.eq_of_matrix_zmod_lem_23 lp (by simp; omega) (IsUnit.of_mul_eq_one _ aux_sym_4725)
    exact ⟨m, lm, aux_lem_27164 (by rw [zmod_iff_lem_20, map_pow, hm, map_one]) n⟩
  have eL : (l : ℤ) ^ (n + 1) = (l ^ n : ℕ) * l := by push_cast; ring
  have ha := fun x => aux_lem_6723 sys hT n0 hκ h_step_15108 (fun c => of_complex_lem_325 k (rk c)) lo.pos.ne' x
  have tm := fun (U : ℂ) (ν D : ℕ) (q c : ℤ) aux_sym_7638 => eq_of_ring_hom_prime_lem_3 (U := U) (n := ν) (D := D) (q := q) (c := c) aux_sym_8025 lp aux_sym_2124 t0 ta aux_sym_7638
    pr.pow_eq_one hi1 (by rw [hi, div_mul_cancel₀ _ t0])
  rw [map_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_pow, eL] at aux_sym_6534
  rw [eL] at tm
  generalize ex (1 / (l ^ (n + 1) : ℕ)) = ω at tm om
  generalize l ^ n = L at lo aux_sym_5601 aux_sym_1175 om aux_sym_8751 ha tm aux_sym_6534 ⊢
  have h_step_43083 := lo.pos
  have h_step_42342 : (L : ℤ) ≠ 0 := by omega
  have aux_sym_1102 : 0 < 32 * L ^ 2 * l ^ 2 := by positivity
  obtain ⟨m, lm, hm⟩ := aux_sym_8751 _ aux_sym_1102 ⟨L ^ 2, by ring⟩
  obtain ⟨pm, hu⟩ := he L _ aux_sym_1102 (Dvd.intro _ rfl)
  replace pm := pm (aux_eq_lem_15992 aux_sym_8025 v2 aux_sym_5601).2
  have cr := aux_lem_18111 (aux_lem_27593 (mk.aux_sym_6375 (L ^ 2) _ aux_sym_1102 ⟨32 * l ^ 2, by ring⟩)
    ((aux_sym_1814 g r σ T T u 𝔲 mk aux_sym_4960).2 _ (by positivity))) (m * L)
  generalize u (32 * L ^ 2 * l ^ 2) = h at hm pm hu cr
  obtain ⟨N, hN⟩ := aux_sym_4059.1 hm
  obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_lem_31220 pm (m * L)
  obtain ⟨Z, aux_sym_5944⟩ := aux_sym_4059.1 (AuxNs2418.aux_lem_19458 pm.2.1 (m * L))
  have it : ∀ ν x, σ^[ν] (aux_sym_2578 L c₀ T x ^ (8 * M ^ 2)) = aux_sym_2578 L c₀ T (h ^ ν *ᵥ x) ^ (8 * M ^ 2) := fun ν x => by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hu, mul_pow, pow_right_comm, aux_eq_lem_5110 (by omega), one_pow, one_mul,
        mulVec_mulVec, ← pow_succ']
  have e1 : ∀ x, h ^ (m * L) *ᵥ x = x + (L : ℤ) • N *ᵥ x := fun x => by rw [hN, add_mulVec, one_mulVec, smul_mulVec]
  simp only [e1, add_sub_cancel_left] at aux_sym_3055 aux_sym_2416 aux_sym_9490
  rw [hN] at cr aux_sym_5944
  refine ⟨(64 * κ ^ 2 : ℤ) • N, (i * m * (8 * M ^ 2) * a₁ : ℕ), aux_sym_1175 _ fun c => ?_, ⟨fun a b => ?_, fun j a => ?_⟩,
    aux_lem_24728 h_step_43083.ne' cr _, fun a η D j ⟨aux_sym_1531, aux_sym_6589⟩ => ?_⟩
  · have aux_sym_2908 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have h_step_23250 : ¬ l ∣ 8 := fun e => aux_sym_2908 (e.trans (Dvd.dvd.trans (by norm_num) lw.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (lp.not_dvd_mul li lm)
      (lp.not_dvd_mul h_step_23250 fun e => aux_sym_2908 (lp.dvd_of_dvd_pow e))) la (Int.natCast_dvd_natCast.1 c)
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at aux_sym_5944
    have : Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N = (L : ℤ) • ((32 : ℤ) • Z - Nᵀ * J (Fin (g + r)) ℤ * N) :=
      smul_right_injective _ h_step_42342 (by beta_reduce; linear_combination (norm := module) aux_sym_5944)
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨w, hw⟩ := aux_sym_9490 j
    have : N *ᵥ low ℤ g j = (L : ℤ) • (32 : ℤ) • w :=
      smul_right_injective _ h_step_42342 (by beta_reduce; linear_combination (norm := module) hw)
    rw [smul_mulVec, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨x, hx⟩ : ∃ x, x = (4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η := ⟨_, rfl⟩
    rw [← hx] at aux_sym_6589
    have S := (aux_lem_32302 sys h_step_43083.ne' hT n0).1
    have h_step_19698 : IsCoprime (16 : ℤ) L := by
      obtain ⟨k, hk⟩ := lo
      simpa using (show IsCoprime (2 : ℤ) L from ⟨-k, 1, by rw [hk]; push_cast; ring⟩).pow_left (m := 4)
    obtain ⟨w, hw⟩ : ∃ w, pp (N *ᵥ x) = (16 : ℤ) • w := aux_lem_22942 fun i => h_step_19698.dvd_of_dvd_mul_left (by
      have := aux_sym_2416 x i
      rwa [map_smul] at this)
    obtain ⟨b, s, hs, e⟩ := tm (aux_sym_2578 L c₀ T x ^ (8 * M ^ 2)) (m * L) D (l * (4 * κ ^ 2 * aux_sym_251 (N *ᵥ x) x))
      (L * l * a₁ * j * (8 * M ^ 2 : ℕ)) ((ha x).pow _) (by
        rw [it, e1, S.aux_sym_110 x ((2 : ℤ) • w) (by rw [map_smul, hw]; module) (by simpa only [map_add, add_eq_left] using aux_sym_3055 x),
          mul_pow, _root_.zpow_mul, ← om, ← aux_eq_lem_7273 h_step_43083.ne', ← aux_eq_lem_6015 S.pure, aux_eq_lem_6916]
        congr 2; rw [hκ]; push_cast; ring) aux_sym_1531 (by
        rw [map_pow, pow_right_comm, aux_sym_6589, aux_sym_6534, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc _ j])
    refine ⟨b + s * (4 * κ ^ 2 * (8 * aux_sym_251 (N *ᵥ a) (aux_decl_220 η) + 8 * aux_sym_251 (N *ᵥ aux_decl_220 η) a + 4 * L * aux_sym_251 (N *ᵥ aux_decl_220 η) (aux_decl_220 η))), s,
      aux_sym_1175 s hs, mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) ?_⟩
    simp only [hx, mulVec_add, mulVec_smul, smul_mulVec, aux_eq_lem_9358, aux_eq_lem_2747, aux_eq_lem_6916, aux_eq_lem_12349] at e ⊢
    push_cast at e ⊢
    linear_combination e

end aux_sym_2832.aux_sym_6397
