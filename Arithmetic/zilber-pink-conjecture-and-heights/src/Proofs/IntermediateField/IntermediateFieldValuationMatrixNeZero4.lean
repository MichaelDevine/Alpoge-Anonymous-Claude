import Proofs.Valuation.ValuationMatrixRingHomEq
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly36

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_9078.aux_sym_6397 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 auxDef_9977 aux_sym_81)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400)
variable {g r : ℕ}

lemma aux_lem_23837 {F Λ : Type} [Field F] (R : Subring F) [IsLocalRing R] {z : F} (z0 : z ≠ 0) (x : Λ → F)
    (key : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧
      (∀ m', V.valuation (x m') ≤ V.valuation (x m)) ∧ V.valuation (x m) ^ D = V.valuation z ^ k)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1)
    (hR : ∀ m (D : ℕ) (k : ℤ), (∀ i, x m ^ D / z ^ k ∈ O i) → x m ^ D / z ^ k ∈ R) :
    ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = x m ^ D := by
  have aux_sym_6534 : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  choose m D k aux_sym_1531 top eq using fun i => key (O i) (hO i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have mem : ∀ m', x m' ^ D j / z ^ k j ∈ R := fun m' => hR _ _ _ fun i => by
    have := hj i
    rw [div_le_div_iff₀ (by exact_mod_cast aux_sym_1531 j) (by exact_mod_cast aux_sym_1531 i)] at this
    have le : k j * D i ≤ k i * D j := by exact_mod_cast this
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_zpow₀, div_le_one₀ (zpow_pos (aux_sym_6534 _) _)]
    refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
      ((pow_le_pow_iff_left₀ zero_le' zero_le' (aux_sym_1531 i).ne').1 ?_)
    rw [pow_right_comm, eq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    exact zpow_le_zpow_right_of_le_one₀ (aux_sym_6534 _) (hz i).le le
  obtain ⟨V, hV, h_step_34579, hl⟩ := le_of_local_ring_subring_lem R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV
  have e1 : (O j).valuation (x m') = (O j).valuation (x (m j)) := le_antisymm (top j m') (aux_lem_32103 h_step_34579 (top' _))
  have e2 : (O j).valuation (x m') ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_zpow₀] at eq' ⊢
    exact le_antisymm (aux_lem_32103 h_step_34579 eq'.le) (aux_lem_32103 h_step_34579 eq'.ge)
  have aux_sym_7858 : k' * D j = k j * D' := zpow_right_injective₀ (aux_sym_6534 _) (hz j).ne (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [_root_.zpow_mul, _root_.zpow_mul, ← e2, ← eq, e1, zpow_natCast, zpow_natCast, pow_right_comm])
  have aux_sym_755 : V.valuation (x m') ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by
      rw [pow_right_comm, eq', ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, aux_sym_7858])
  have aux_sym_6595 : V.valuation (x m' ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, aux_sym_755, div_self (zpow_pos (aux_sym_6534 V) _).ne']
  refine ⟨m', D j, k j, aux_sym_1531 j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ (zpow_ne_zero _ z0)⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, aux_sym_6595, inv_one]
  · rw [c, map_zero] at aux_sym_6595; exact zero_ne_one aux_sym_6595

theorem aux_decl_969 (sys : auxDef_1105) (act : auxDef_5434) (aux_sym_10045 : intermediateFieldFinrankCardDef_2) (H : aux_sym_3096.auxDef_12188) : mvpolyComplexDef_5 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C t T₁ T₂ S X Z T ξ ev N L e G 𝓗 w O D _ hL ok gt aux_sym_6480 t0 v1 hw mm hO hz aux_sym_5344 ex
  have h := D.mod
  obtain ⟨κ, h_step_15108, hκ, v2, -, aux_sym_8466⟩ := aux_sym_5807 lw.1 v1
  obtain ⟨c, hs⟩ := aux_sym_10045 g r M m n lw
  obtain ⟨-, hU, fd, -⟩ := hs 𝕃 I c₀ C t S X Z T ξ ev N G L D hL ok
  have h_step_43083 := hL.pos
  have aux_sym_9042 : w.valuation (((2 * N) ^ X ^ c : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, Nat.cast_ofNat, v2, aux_sym_8466, one_mul, one_pow]
  have aux_sym_6713 : (2 * N) ^ X ^ c ≠ 0 := by have := h.pos; positivity
  have aux_sym_7755 : ∀ {b y : 𝕃}, (2 * N) ^ X ^ c * b * y ∈ aux_decl_700 T → ((2 * N) ^ X ^ c : ℕ) * (b * y) ∈ aux_decl_700 T := fun hy => by
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  have x : ∀ i, ξ i ∈ aux_sym_7723 (G.K L T ξ) ev w := fun i => mem_of_complex_lem_133 aux_sym_8466 (h.hs i).1
  have h_step_15380 : ∀ i, ξ i ∈ G.K L T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, aux_sym_8115 L a → G.U L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, b, rfl⟩))
  have e2 : ∀ a, aux_sym_8115 L a → G.U' L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inr ⟨a, b, rfl⟩)
  have aux_sym_10624 := aux_mem_lem_2338 h
  have aux_sym_2003 := aux_sym_3096.aux_sym_1568 T 0
  rcases t with ⟨U, c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, st, k, hk⟩ := ex rfl
    refine ⟨γ, st, ⟨k, hk⟩, mm γ st ⟨k, fun y hy => ?_⟩⟩
    have hy' := aux_lem_13282 hy (aux_eq_lem_1607 ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) y)
    have a1 := aux_sym_7755 (hU y hy 0 (.inl rfl)).1
    have a2 := aux_sym_7755 (hU _ hy' 0 (.inl rfl)).2
    rw [pow_zero, one_mul] at a1 a2
    have aux_sym_1323 := aux_mem_lem_694 aux_sym_6713 a1
    have aux_sym_1492 := aux_mem_lem_694 aux_sym_6713 a2
    have aux_sym_8407 := (gt.2 y hy).1
    have aux_sym_6691 := (gt.2 _ hy').2
    rw [aux_sym_3096.aux_lem_585 _ (pow_mem aux_sym_2003 e) aux_sym_1323, aux_sym_3096.aux_lem_531 _ aux_sym_2003, mul_right_inj' (pow_ne_zero e t0)] at aux_sym_8407
    rw [aux_sym_3096.aux_lem_585 _ (pow_mem aux_sym_2003 e) aux_sym_1492, aux_sym_3096.aux_lem_531 _ aux_sym_2003, mul_right_inj' (pow_ne_zero e t0)] at aux_sym_6691
    have := aux_lt_lem_467 (aux_sym_6431 hO) aux_sym_5344 (sub_mem (mem_of_complex_lem_133 aux_sym_9042 a1) (mul_mem (pow_mem (x _) k) (mem_of_complex_lem_133 aux_sym_9042 a2)))
      (sub_mem (e1 y hy) (mul_mem (pow_mem (h_step_15380 _) k) (e2 _ hy'))) (sub_mem aux_sym_1323 (mul_mem (pow_mem (aux_sym_10624 _) k) aux_sym_1492)) (hk y hy)
    rwa [aux_sym_3096.aux_lem_432 _ aux_sym_1323 (mul_mem (pow_mem (aux_sym_10624 _) k) aux_sym_1492), aux_sym_3096.aux_lem_585 _ (pow_mem (aux_sym_10624 _) k) aux_sym_1492,
      aux_sym_3096.aux_lem_531 _ (aux_sym_10624 _), h.aux_sym_4299, aux_sym_8407, aux_sym_6691] at this
  · obtain ⟨N', s, hs, aux_sym_1545, hH, hq⟩ := mm
    refine ⟨N', s, hs, aux_sym_1545, hH, fun a ha => ?_⟩
    obtain ⟨-, a0, -, -, aux_sym_10153, aux_sym_5944, hρ, -⟩ := D.ty
    obtain ⟨Q, -, aux_sym_1855⟩ := D.div
    obtain ⟨⟨-, hT, -, n0, -, rat⟩, ok⟩ := ok
    obtain ⟨root, aux_sym_4960⟩ := ok L hL
    obtain ⟨S0, aux_sym_3759⟩ := aux_lem_32302 sys h_step_43083.ne' hT n0
    have S1 : aux_sym_10453 (2 * L) (G.ζ L) (G.U' L) := aux_sym_10453.aux_sym_254 G.j G.j.injective (by
      simpa only [root, fun a => (aux_sym_4960 a).2] using S0)
    have aux_sym_10678 : aux_sym_6166 (2 * L) (G.U' L) := fun a => (aux_sym_3759 a).imp fun m hm c => hm (by rw [← (aux_sym_4960 _).2, c, map_zero])
    have aux_sym_10856 : ξ I.z ≠ 0 := fun c => D.ne (by rw [← h.aux_sym_4299, c, aux_sym_3096.aux_sym_290])
    have aux_sym_9087 : aux_sym_8115 L ((4 : ℤ) • a) := ⟨a, ha, fun j => rfl⟩
    have h_step_10700 : ∀ η, aux_sym_8115 L ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η) := fun η =>
      aux_lem_13282 aux_sym_9087 (by rw [map_add, map_smul wt (2 * L : ℤ), aux_eq_zero_lem_1434, smul_zero, add_zero])
    obtain ⟨o, μ, hμ, aux_sym_4203⟩ := aux_iff_lem_2078.1 aux_sym_9087
    have := local_ring_lem_6 (E := G.K L T ξ) h hw
    have key : ∀ V : ValuationSubring 𝕃, aux_sym_7723 (G.K L T ξ) ev w ⊓ (G.K L T ξ).toSubring ≤ V.toSubring →
        ∃ (η : AuxStruct24 g) (D : ℕ) (k : ℤ), 0 < D ∧ (∀ η', V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η')) ≤
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η))) ∧
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η)) ^ D = V.valuation (ξ I.z) ^ k := fun V hV => by
      obtain ⟨ψ, t⟩ := S1.aux_decl_176 V.valuation aux_sym_10678 (by omega) (aux_eq_lem_5464 V (ofNat_mem V 2)
        (hV ⟨mem_of_complex_lem_133 (k := 2) (by simpa using v2) (by simpa using one_mem (aux_decl_700 T)), (G.K L T ξ).inv_mem (ofNat_mem _ 2)⟩)
        (mul_inv_cancel₀ two_ne_zero))
      have base : ∀ o c, ∃ n : ℤ, ψ ((L : ℤ) • aux_decl_220 c + (L : ℤ) • (4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o)) ^ a' (none, c₁) =
          V.valuation (ξ I.z) ^ n := fun o c => by
        obtain ⟨η, hη⟩ := t.ex ((L : ℤ) • aux_decl_220 c + (L : ℤ) • (4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o))
        obtain ⟨c', k, aux_sym_5270, hk⟩ := aux_ne_zero_lem_1147 sys hT n0 hκ h_step_43083.ne' h_step_15108 o (c + (2 : ℤ) • η)
        have eq : V.valuation (G.U' L ((L : ℤ) • aux_decl_220 (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o))) =
            V.valuation (ξ (I.u (o, c'))) := eq_of_valuation_lem_108 _ aux_sym_5270 (G.j.injective (by
          rw [map_pow, map_pow, (aux_sym_4960 _).2, hk, ← aux_sym_10153]; exact congrArg (· ^ k) (rat _).2.symm))
        rw [show (L : ℤ) • aux_decl_220 c + (L : ℤ) • (4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o) + (2 * L : ℤ) • aux_decl_220 η =
          (L : ℤ) • aux_decl_220 (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o) by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]) <;> module, eq] at hη
        have nz : (o, c') ∉ Z' := fun m => t.ne _ (by rw [← hη, aux_sym_5944 _ m, map_zero])
        refine ⟨a' (o, c'), ?_⟩
        rw [← hη, ← map_pow, (hρ _ nz).1, map_mul, map_pow,
          aux_eq_lem_5464 V (hV ⟨x _, h_step_15380 _⟩) (hV ⟨x _, h_step_15380 _⟩) (hρ _ nz).2, mul_one, zpow_natCast]
      obtain ⟨D', aux_sym_1531, hD⟩ := t.aux_decl_369 (by exact_mod_cast hL) (by omega) ((4 : ℤ) • -aux_sym_8790 g (aux_sym_6534 o))
        ((Valuation.ne_zero_iff _).2 aux_sym_10856) _ fun c => ⟨by
          simpa only [aux_eq_zero_lem_67, neg_zero, smul_zero, add_zero] using base none c, base o c⟩
      obtain ⟨k, hk⟩ := hD (pp ((4 : ℤ) • a)) (-μ) (by rwa [abs_neg])
      rw [t.congr (b := (4 : ℤ) • a)
        (by simp only [map_add, map_smul, map_neg, aux_eq_lem_9220, aux_eq_zero_lem_1591, neg_zero, smul_zero, add_zero])
        (by rw [aux_sym_4203]; simp only [map_add, map_smul, map_neg, aux_eq_zero_lem_1434, aux_eq_lem_13966]; module)] at hk
      obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • a)
      exact ⟨η, _, k, Nat.mul_pos aux_sym_1531 a0, fun η' => (t.le _ η').trans hη.ge, by rw [hη, hk]⟩
    let ι := {φ : G.K L T ξ →ₐ[AuxNs187 T] 𝕃 // ∃ σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, aux_sym_81 (G.K L T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      auxDef_9977 T (G.K L T ξ) ev w (aux_sym_6091.aux_sym_68 O σ)}
    choose σ s1 s2 aux_sym_7098 using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, aux_sym_5344⟩⟩
    obtain ⟨η, D', k, aux_sym_1531, f, f1, f2, aux_sym_1305, aux_sym_2110⟩ := aux_lem_23837 _ aux_sym_10856 _ key (fun i : ι => aux_sym_6091.aux_sym_68 O (σ i))
      (fun i => le_trans inf_le_left (aux_le_lem_7698 (mem_of_mvpoly_alg_hom_lem_6 hO _) (aux_sym_7098 i))) (fun i => (comap_iff_of_ring_hom_lem_22 O _ _).2 (s2 i)) fun η D k hi => by
        have aux_sym_9634 := (G.K L T ξ).div_mem (pow_mem (e2 _ (h_step_10700 η)) D) (zpow_mem (h_step_15380 I.z) k)
        have u1 : T 0 ^ X ^ c * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η) ∈ aux_sym_7723 (G.K L T ξ) ev w :=
          mem_of_complex_lem_133 aux_sym_9042 (aux_sym_7755 (hU _ (h_step_10700 η) _ (.inr le_rfl)).2)
        obtain ⟨j, hj⟩ : ∃ j : ℕ, T 0 ^ j / ξ I.z ^ k ∈ aux_sym_7723 (G.K L T ξ) ev w := by
          obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · refine ⟨j, ?_⟩
            rw [zpow_natCast, ← div_pow, div_eq_of_eq_mul aux_sym_10856 (aux_sym_1855.trans (mul_comm _ _))]
            exact pow_mem (aux_sym_3096.aux_sym_8037 _ x Q) j
          · refine ⟨0, ?_⟩
            rw [_root_.zpow_neg, zpow_natCast, pow_zero, div_inv_eq_mul, one_mul]; exact pow_mem (x _) j
        refine ⟨aux_lem_1556 H h hw hO aux_sym_9634 (k := X ^ c * D + j) ?_ fun ρ t => ?_, aux_sym_9634⟩
        · have := mul_mem (pow_mem u1 D) hj
          rw [mul_pow, ← pow_mul] at this
          rw [pow_add]; convert this using 1; ring
        · have le := aux_le_lem_7698 (mem_of_mvpoly_alg_hom_lem_6 hO ρ) t
          rcases (((aux_sym_6091.aux_sym_68 O ρ).valuation_le_one_iff _).2 (le (x I.z))).eq_or_lt with c | c
          · obtain ⟨η', D', k', D1, top, eq⟩ := key _ (le_trans inf_le_left le)
            rw [c, _root_.one_zpow, pow_eq_one_iff_of_nonneg zero_le' D1.ne'] at eq
            refine ((aux_sym_6091.aux_sym_68 O ρ).valuation_le_one_iff _).1 ?_
            rw [map_div₀, map_zpow₀, c, _root_.one_zpow, div_one, map_pow]
            exact pow_le_one' ((top η).trans eq.le) D
          · have c' := (comap_iff_of_ring_hom_lem_22 O _ _).1 c
            have e := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c', t⟩) ⟨_, aux_sym_9634⟩
            exact (congrArg (· ∈ O) e).mp (hi ⟨_, ρ, rfl, c', t⟩)
    have le := aux_le_lem_7698 (aux_sym_6431 hO) aux_sym_5344
    refine ⟨η, D', k, ⟨aux_sym_1531, ?_⟩, hq a η D' k ha ⟨aux_sym_1531, ?_⟩⟩
    · rw [← map_pow, ← aux_sym_2110, map_mul, map_zpow₀, aux_eq_lem_5464 O (le f1.1) (le f2.1) (mul_inv_cancel₀ aux_sym_1305), one_mul]
    · obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, k = i - j := ⟨k.toNat, (-k).toNat, (Int.toNat_sub_toNat_neg k).symm⟩
      have aux_sym_3147 := mul_mem (pow_mem (aux_sym_6480 _ (h_step_10700 η)).2 D') (pow_mem (aux_sym_10624 I.z) j)
      have aux_sym_9753 := mul_mem (pow_mem (pow_mem aux_sym_2003 e) D') (pow_mem (aux_sym_10624 I.z) i)
      have e' : f * ((T 0 ^ e) ^ D' * ξ I.z ^ i) =
          (T 0 ^ e * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η)) ^ D' * ξ I.z ^ j := by
        rw [mul_pow, ← aux_sym_2110, zpow_sub₀ aux_sym_10856, zpow_natCast, zpow_natCast]; field_simp
      have := le_antisymm (aux_le_lem_3276 h hw f1.1 aux_sym_3147 aux_sym_9753 e') (aux_le_lem_3276 h hw f2.1 aux_sym_9753 aux_sym_3147 (by rw [← e', inv_mul_cancel_left₀ aux_sym_1305]))
      rw [aux_sym_3096.aux_lem_585 _ (pow_mem (aux_sym_6480 _ (h_step_10700 η)).2 D') (pow_mem (aux_sym_10624 I.z) j),
        aux_sym_3096.aux_lem_585 _ (pow_mem (pow_mem aux_sym_2003 e) D') (pow_mem (aux_sym_10624 I.z) i), aux_sym_3096.aux_lem_531 _ (aux_sym_6480 _ (h_step_10700 η)).2,
        aux_sym_3096.aux_lem_531 _ (pow_mem aux_sym_2003 e), aux_sym_3096.aux_lem_531 _ aux_sym_2003, aux_sym_3096.aux_lem_531 _ (aux_sym_10624 _), aux_sym_3096.aux_lem_531 _ (aux_sym_10624 _), h.aux_sym_4299,
        (gt.2 _ (h_step_10700 η)).2, mul_pow, mul_assoc, map_mul, map_mul w.valuation (_ ^ D') (_ ^ i),
        mul_right_inj' ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ (pow_ne_zero _ t0))), map_mul, map_pow, map_pow,
        map_pow] at this
      have s0 := (Valuation.ne_zero_iff w.valuation).2 D.ne
      rw [zpow_sub₀ s0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ s0), this]

end aux_sym_2832.aux_sym_6397
