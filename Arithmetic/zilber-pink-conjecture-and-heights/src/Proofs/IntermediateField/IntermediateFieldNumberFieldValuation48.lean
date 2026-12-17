import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation8
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs8

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_6091.aux_sym_5345 MvPolynomial
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091.I (prod_mem_lem_28)
variable {g r M m : ℕ}

theorem aux_lem_13950 {𝔲 : Sub r} {Y Y' : ℝ} {B B' : ℕ} {T T' : aux_sym_3628 (g + r)} {t : aux_sym_7292 g r M} (h : AuxStruct21 𝔲 Y B T T' t)
    (hY : Y ≤ Y') (hB : B ≤ B') : AuxStruct21 𝔲 Y' B' T T' t := by
  rcases t with a | a
  · obtain ⟨⟨q, N, h1, h2⟩, 𝔫, a1, a2, ⟨γ, aux_sym_8407, aux_sym_6691⟩, a3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, 𝔫, a1, a2, ⟨γ, aux_sym_8407, aux_sym_6691.trans (Submodule.span_mono fun A ⟨c1, B₀, c2, aux_sym_10146⟩ =>
      ⟨c1, B₀, fun i j => (c2 i j).trans (by exact_mod_cast hB), aux_sym_10146⟩)⟩, a3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

theorem aux_sym_6694 {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : aux_sym_6957 g r M m} {C C' X X' : ℕ}
    {ξ : Fin m → E} {t : aux_sym_7292 g r M} (h : Is I C X ξ t) (hC : C' ≤ C) (hX : X ≤ X') :
    Is I C' X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, N₀, h0⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, h_step_21241, h_step_256, N₀, fun c hc =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hC) (abs_nonneg _)).trans (h0 c hc)⟩
    · simpa using congrArg φ (aux_sym_10106 c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem aux_lem_27108 (h : aux_sym_9078.aux_sym_6091.auxDef_3761) (g r M m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : aux_sym_6957 g r M m) t, AuxNs400 S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, H⟩ := h m
  obtain ⟨c', hc⟩ := ((aux_sym_5800.aux_decl_6.add (aux_sym_5800.const (Fintype.card (aux_sym_3063 g r M) + 1))).pow c)
  refine ⟨c', fun σ _ L _ _ _ S C X Z T ξ ev N I t h aux_sym_9368 aux_sym_5944 => ?_⟩
  obtain ⟨Y, aux_sym_2778, h_step_28263⟩ : ∃ Y, Y = X + (Fintype.card (aux_sym_3063 g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X aux_sym_9368).trans aux_sym_5944⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, aux_sym_4958 f D B → aux_sym_4958 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_step_28263 _ (((p.mono d le_rfl).aux_sym_60 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := aux_sym_4958.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (prod_mem_lem_28 T I.u)) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (prod_mem_lem_28 T I.u')) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).aux_sym_60 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).aux_sym_60 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, h1, h2, h3, h4, q⟩
    refine ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (aux_sym_4958.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := aux_sym_4257 c
      have := aux_sym_4257 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) aux_sym_4958.aux_sym_62 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

theorem aux_lem_11278 {k : AuxStruct297} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ} (h : aux_sym_7418 k P s)
    (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : aux_sym_7418 k Q t := fun S hS =>
  (h S fun v aux_sym_6589 => (hS v aux_sym_6589).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem aux_lem_12440 (hW : aux_sym_10314) {k : AuxStruct297} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ} (h : aux_sym_7418 k P s)
    (h' : aux_sym_7418 k P' s') (h1 : ∀ O, Q O → ¬ P O → P' O) : aux_sym_7418 k Q (s + s') := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s s') Q
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O q p⟩]

theorem aux_sym_6339 {k : AuxStruct297} [NumberField k] {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)

def aux_sym_8570 (n c X : ℕ) : ℕ := X ^ c * (aux_sym_10732 n X * (n + 4 + (X ^ c + 1) * aux_sym_10732 n X) ^ n) + 1
def aux_sym_2423 (n c X : ℕ) : ℕ := (X + aux_sym_8570 n c X) ^ c + X ^ c + X
def aux_sym_10862 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (aux_sym_9634 n c' X W N + 1) +
  (aux_sym_9634 n c' X W N + X * ((n + 3) * (N * W)) + 2 * X + l) + X ^ c

theorem aux_le_lem_5592 (n c2 aux_sym_10146 aux_sym_4544 aux_sym_6327 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ aux_sym_2423 n c2 X ^ aux_sym_6327 → N ≤ (X + l) ^ aux_sym_10146 →
    aux_sym_10862 n c2 aux_sym_4544 X l ((X + l) ^ aux_sym_10146) N ≤ X ^ c := by
  have hR : aux_sym_5800 (aux_sym_10732 n) := ((aux_sym_5800.const _).mul aux_sym_5800.aux_decl_6).mul aux_sym_5800.aux_decl_6
  have hK : aux_sym_5800 (aux_sym_8570 n c2) := ((aux_sym_5800.aux_decl_6.pow c2).mul (hR.mul (((aux_sym_5800.const (n + 4)).add
    (((aux_sym_5800.aux_decl_6.pow c2).add (aux_sym_5800.const 1)).mul hR)).pow n))).add (aux_sym_5800.const 1)
  have hY : aux_sym_5800 (aux_sym_2423 n c2) := (((aux_sym_5800.aux_decl_6.add hK).pow c2).add (aux_sym_5800.aux_decl_6.pow c2)).add aux_sym_5800.aux_decl_6
  have hl : aux_sym_5800 fun X => aux_sym_2423 n c2 X ^ aux_sym_6327 := hY.pow aux_sym_6327
  have hW := (aux_sym_5800.aux_decl_6.add hl).pow aux_sym_10146
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (aux_sym_5800.const 2)).pow aux_sym_4544
  have hD := (aux_sym_5800.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hc⟩ := (((hW.mul hD).add (hW.mul (hE.add (aux_sym_5800.const 1)))).add
    (((hE.add (aux_sym_5800.aux_decl_6.mul hD)).add ((aux_sym_5800.const 2).mul aux_sym_5800.aux_decl_6)).add hl)).add (aux_sym_5800.aux_decl_6.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ aux_sym_10146 ≤ (X + aux_sym_2423 n c2 X ^ aux_sym_6327) ^ aux_sym_10146 := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ aux_sym_10146 = W at h4
  unfold aux_sym_10862 aux_sym_9634
  beta_reduce
  gcongr

theorem aux_sym_216 (h_step_34477 : aux_sym_3096.algHomCardDef_3) (hST : aux_sym_3096.auxDef_13006) (h_step_47016 : mvpolyFinrankRingHomDef) (hH : intermediateFieldFinrankCardDef_2) (h_step_30684 : mvpolyComplexDef_5) (h_step_11193 : aux_sym_9078.aux_sym_6091.auxDef_9282) (h_step_3885 : aux_sym_9078.aux_sym_6091.auxDef_663)
    (h_step_18106 : numberFieldRingHomAlgHomDef_14) (hW : aux_sym_10314) (hP : aux_sym_9078.aux_sym_6091.auxDef_9964) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M) : ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : aux_sym_6957 g r M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_7292 g r M)
    (T₁ T₂ : aux_sym_3628 (g + r)) (𝔲 : Sub r) (k : AuxStruct297) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ) (N : ℕ), AuxStruct54 I C t (fun i => y i) X Z T ξ ev N → aux_sym_6738 I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → aux_sym_9860 𝔲 → Module.finrank ℚ (aux_sym_10014 𝔲 T₁) = Module.finrank ℚ (aux_sym_10014 𝔲 T₂) → AuxStruct21 𝔲 (X ^ c) B T₁ T₂ t ∨
    aux_sym_7418 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → aux_sym_10006 (l ^ n) (aux_decl_241 (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (aux_sym_2578 (l ^ n) c₀ T₁)
          (aux_sym_2578 (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_step_47016⟩ := h_step_47016 g r M m n lv
  obtain ⟨aux_sym_10146, hH⟩ := hH g r M m n lv
  obtain ⟨aux_sym_4544, h_step_34477⟩ := h_step_34477 n
  obtain ⟨aux_sym_6327, hP⟩ := hP
  obtain ⟨c, hc⟩ := aux_le_lem_5592 n c2 aux_sym_10146 aux_sym_4544 aux_sym_6327
  refine ⟨C, c, fun X => ?_⟩
  obtain ⟨B₀, h_step_47016⟩ := h_step_47016 X
  refine ⟨B₀, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat aux_sym_5944 MX aux_sym_4960 rk => ?_⟩
  have aux_sym_5471 := hd.two
  have aux_sym_514 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X aux_sym_5471 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_47016 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (aux_sym_8570 n c2 X) hd hat (aux_sym_514.trans aux_sym_5944) aux_sym_4960 rk with h | ⟨J, aux_sym_2733, aux_sym_5952, h_step_27322, h_step_12163, h_step_16038, hl⟩
  · exact .inl (aux_lem_13950 h (by exact_mod_cast aux_sym_514) le_rfl)
  right
  obtain ⟨l, lp, aux_sym_6285, aux_sym_4378, aux_sym_9989⟩ := hP (aux_sym_2423 n c2 X) aux_sym_2733 (aux_sym_5471.trans (Nat.le_add_left _ _)) h_step_12163
    (h_step_16038.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have aux_sym_1614 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) aux_sym_6285
  obtain ⟨n₀, e, G, aux_sym_6025, O, B, n0, hd', ok, hto, hU, sep, aux_sym_7136, hBc, sat, hB⟩ := hl l lp aux_sym_9989
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) aux_sym_6285)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ aux_sym_6025 N G l hd' odd ok
  obtain ⟨-, -, h_step_28277, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ aux_sym_6025 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X aux_sym_5471 l _ aux_sym_4378 hN
  have aux_sym_3759 : 0 < Module.finrank (AuxNs187 T) (G.K l T ξ) := Module.finrank_pos
  have aux_sym_5737 : 0 < (X + l) ^ aux_sym_10146 := pow_pos (by omega) _
  have aux_sym_6308 : X ^ aux_sym_10146 ≤ (X + l) ^ aux_sym_10146 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, aux_sym_2052, hψ, h_step_13476⟩ := h_step_34477 L T hd'.mod.basis κ x ((X + l) ^ aux_sym_10146) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono aux_sym_6308 (pow_le_pow_right₀ one_le_two aux_sym_6308)) aux_sym_5952 h_step_27322 sep aux_sym_7136 sat
    (aux_lt_lem_703 aux_sym_3759 aux_sym_5737 hBc)
  have aux_sym_8921 : aux_sym_3096.aux_sym_377 T (ψ : L) ≤ Module.finrank (AuxNs187 T) (G.K l T ξ) := aux_sym_2988 _ ψ
  generalize Module.finrank (AuxNs187 T) (G.K l T ξ) = N₁ at hF aux_sym_3759 hψ h_step_13476 aux_sym_8921
  generalize (X + l) ^ aux_sym_10146 = W at hF aux_sym_5737 hψ h_step_13476
  have aux_sym_1682 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have aux_sym_8077 : N₁ * W * aux_sym_10732 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold aux_sym_10732; ring
  rw [aux_sym_1682] at hψ
  change aux_sym_4240 T (ψ : L) _ (2 ^ aux_sym_9634 n aux_sym_4544 X W N₁) at hψ
  rw [aux_sym_8077] at h_step_13476
  unfold aux_sym_10862 at hF
  have aux_sym_1531 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_13476 aux_sym_1531
  generalize aux_sym_9634 n aux_sym_4544 X W N₁ = E at hF hψ
  have x0 : val aux_sym_6025 (ψ : L) ≠ 0 := fun e => aux_sym_2052 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ aux_sym_6025 ψ D E N₁ Z hd'.mod.indep hψ aux_sym_8921 (by omega) (by omega) e))
  have z0 : val aux_sym_6025 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((aux_sym_4958.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have aux_sym_10729 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_3885 m _ L _ X Z T ξ aux_sym_6025 N ψ D _ hd'.mod aux_sym_10729 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_step_7897 : 0 < X * D := Nat.mul_pos (by omega) aux_sym_1531
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine aux_lem_11278 (aux_lem_12440 hW ((hW k).2.1 _ p0) (h_step_18106 k (Fin m) y (y I.z) (val aux_sym_6025 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le aux_sym_10729 (one_le_pow₀ one_le_two)) (Nat.mul_pos h_step_7897 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_step_47882 ⟨aux_sym_10634, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← comap_iff_of_ring_hom_lem_22, e, comap_iff_of_ring_hom_lem_22, map_natCast] at this
    have h_step_36111 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ aux_sym_10634 i)
    refine h_step_11193 m n L _ X Z T ξ aux_sym_6025 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 aux_sym_7136
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_step_36111 fun σ h1 h2 => ?_
    exact h_step_13476 _ ((hB σ h1).2 (h_step_30684 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ aux_sym_6025 N (l ^ n₀) _ G _ O' (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_step_36111
      (hM O' e l n₀ lp aux_sym_1614 n0 (u l (Dvd.intro_left _ rfl))) (of_alg_hom_lem_118 aux_sym_7136 σ) ((comap_iff_of_ring_hom_lem_22 _ O _).2 h1) h2 (hB σ h1).1))
  have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_5417 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_1247
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_step_7897
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := aux_le_lem_10673 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have aux_sym_7098 := log_le_lem_728 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have aux_sym_9858 : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith

theorem aux_lem_24528 (pos : ∀ g M, Lw g M → 0 < M) : auxDef_3919 := by
  intro h2 h_step_34477 hST h_step_25021 h_step_47016 hH h_step_30684 h_step_11193 h_step_3885 h_step_18106 hW hP g r M m lv
  choose aux_sym_10149 cn aux_sym_8252 aux_sym_7077 using fun n => aux_sym_216 h_step_34477 hST h_step_47016 hH h_step_30684 h_step_11193 h_step_3885 h_step_18106 hW hP g r M m n lv (pos g M lv)
  obtain ⟨c1, hR⟩ := aux_lem_27108 h_step_25021 g r M m
  obtain ⟨C, aux_sym_9197, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  obtain ⟨c, hc⟩ := (((aux_sym_5800.aux_decl_6.add (aux_sym_5800.const M)).add (aux_sym_5800.const (2 * (g + r)))).pow C').pow (C + 1)
  refine ⟨(Finset.range m).sup aux_sym_10149, c, fun P aux_sym_3199 => ⟨(Finset.range m ×ˢ Finset.range ((P + M + 2 * (g + r)) ^ C' + 1)).sup
    fun p => aux_sym_8252 p.1 p.2, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz aux_sym_4960 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P aux_sym_3199
  have h0 := aux_sym_6339 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, aux_sym_4746, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, aux_sym_4627, aux_sym_8566, mod, aux_sym_2075⟩
  · have aux_sym_10825 : 0 < G.natAbs := Int.natAbs_pos.2 aux_sym_4746
    refine .inr (aux_lem_11278 ((hW k).2.1 _ aux_sym_10825) (fun O ⟨aux_sym_10634, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aux_sym_3096.aux_sym_8037 O aux_sym_10634 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_lem_728 (a := P ^ c) aux_sym_10825 (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have aux_sym_5471 : 2 ≤ X := by omega
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left aux_sym_8566 _)).trans hc
  rcases aux_sym_7077 n X L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨aux_sym_5471, mod, aux_sym_2075, hR _ L _ _ X _ T ξ ev N' I t mod aux_sym_5471 (up _ aux_sym_9197)
    (aux_sym_6694 (algebraMap k ℂ) his (Finset.le_sup (f := aux_sym_10149) (Finset.mem_range.2 nm)) (by omega)), z0⟩ hat
    (up _ (hC n nm)) (by omega) aux_sym_4960 rk with h | h
  · exact .inl (aux_lem_13950 h top (Finset.le_sup (f := fun p : ℕ × ℕ => aux_sym_8252 p.1 p.2) (b := (n, X))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 nm, Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_8566)⟩)))
  · exact .inr (aux_lem_11278 h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt aux_sym_4627 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))

theorem aux_lt_lem_882 {g M : ℕ} (h : Lw g M) : 0 < M := by
  obtain ⟨c, 𝒯, G, -⟩ := h.2.1 g (.inl rfl)
  exact G.aux_sym_5190.1

theorem aux_lem_2762 : auxDef_3919 := aux_lem_24528 fun _ _ => aux_lt_lem_882

end aux_sym_2832.aux_sym_7288.K
