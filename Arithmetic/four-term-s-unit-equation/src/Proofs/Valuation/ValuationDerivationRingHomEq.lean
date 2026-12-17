import Proofs.Valuation.ValuationDerivationPolyEq13

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem eq_of_derivation_lem_185 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (e : S.Dir)
    {g : F} (h : aux_sym_9748 (S.w e g) = 0) : S.w e g = S.aux_sym_6643 g := by
  rcases eq_or_ne g 0 with rfl | aux_sym_6713
  · simp
  · have aux_sym_8407 := (S.w e).ne_zero_iff.2 aux_sym_6713
    have aux_sym_6691 := S.aux_sym_6643.ne_zero_iff.2 aux_sym_6713
    exact le_antisymm ((aux_sym_2097 aux_sym_8407 aux_sym_6691).2 (Or.inr ⟨S.size _ _, by rw [h, S.aux_sym_4058]⟩))
      ((aux_sym_2097 aux_sym_6691 aux_sym_8407).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.aux_sym_4058]⟩))

theorem aux_lem_4787 : AuxNs6628.aux_sym_8606 := by
  rintro K F _ _ _ _ _ D S G aux_sym_4746 ⟨d0⟩
  by_contra h
  have aux_sym_8494 : ∀ d, ∃ g ∈ G, aux_sym_9748 (S.w d g) ≠ 0 := fun d => by_contra fun b =>
    h ⟨d, fun g hg => by_contra fun z => b ⟨g, hg, z⟩⟩
  haveI : Finite S.Dir := Set.finite_univ_iff.1 ((G.finite_toSet.biUnion fun g _ => S.fin g).subset fun d _ => by
    obtain ⟨g, hg, b⟩ := aux_sym_8494 d
    exact Set.mem_biUnion hg b)
  haveI := Fintype.ofFinite S.Dir
  have cc : ∀ d (c : K), S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := fun d c => eq_of_derivation_lem_185 S d (S.const d c)
  have aux_sym_6833 : ∀ f, S.aux_sym_6643 f = 1 → S.w d0 f ≠ 1 → ∃ d, 1 < S.w d f := fun f f1 f2 => by_contra fun b => by
    obtain ⟨c, hc⟩ := S.regular f fun d => le_of_not_gt fun z => b ⟨d, z⟩
    have c1 : S.w d0 (algebraMap K F c) = 1 := by
      rw [cc, ← f1]; exact S.aux_sym_6643.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, f1])
    exact f2 (((S.w d0).map_eq_of_sub_lt ((aux_lt_lem_684 S d0 hc).trans_eq c1.symm)).trans c1)
  obtain ⟨r, r1, r2⟩ : ∃ r, S.aux_sym_6643 r = 1 ∧ S.w d0 r ≠ 1 := by
    obtain ⟨g, hg, b⟩ := aux_sym_8494 d0
    obtain ⟨c, hc⟩ := S.scale g
    have c0 : S.aux_sym_6643 (algebraMap K F c) ≠ 0 := hc ▸ S.aux_sym_6643.ne_zero_iff.2 fun z => aux_sym_4746 (z ▸ hg)
    refine ⟨g / algebraMap K F c, by rw [map_div₀, hc, div_self c0], fun z => b ?_⟩
    rw [map_div₀, div_eq_one_iff_eq ((cc d0 c).trans_ne c0)] at z
    rw [z, S.const]
  obtain ⟨d1, h1⟩ := aux_sym_6833 r r1 r2
  obtain ⟨d2, h2⟩ := aux_sym_6833 r⁻¹ (by rw [map_inv₀, r1, inv_one]) (by rw [map_inv₀]; exact fun z => r2 (inv_eq_one.1 z))
  rw [map_inv₀] at h2
  replace h2 : S.w d2 r ≤ 1 := le_of_not_gt fun z => h2.not_ge (inv_le_one_of_one_le₀ z.le)
  obtain ⟨c, c1, aux_sym_10146⟩ : ∃ c : S.Dir → K, (∀ d e, S.w e (algebraMap K F (c d)) ≤ 1) ∧
      ∀ d, S.w d r ≤ 1 → S.w d (r - algebraMap K F (c d)) < 1 := by
    have : ∀ d, ∃ c : K, S.aux_sym_6643 (algebraMap K F c) ≤ 1 ∧ (S.w d r ≤ 1 → S.w d (r - algebraMap K F c) < 1) := fun d => by
      by_cases b : S.w d r ≤ 1
      · obtain ⟨c, hc⟩ := S.value d r b
        refine ⟨c, ?_, fun _ => hc⟩
        have := (S.w d).map_sub_le b hc.le
        rwa [sub_sub_cancel, cc] at this
      · exact ⟨0, by simp, fun z => (b z).elim⟩
    choose c a1 a2 using this
    exact ⟨c, fun d e => (cc e _).trans_le (a1 d), a2⟩
  obtain ⟨P, lo, hi⟩ : ∃ P, (∀ d, S.w d r ≤ 1 → S.w d P < 1) ∧ ∀ d, 1 < S.w d r → 1 < S.w d P := by
    refine ⟨∏ e, (r - algebraMap K F (c e)), fun d b => ?_, fun d b => ?_⟩ <;>
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    · exact mul_lt_one_of_lt_of_le (aux_sym_10146 d b) (Finset.prod_le_one' fun e _ => (S.w d).map_sub_le b (c1 e d))
    · have : ∀ e, 1 < S.w d (r - algebraMap K F (c e)) := fun e =>
        b.trans_eq ((S.w d).map_sub_eq_of_lt_left ((c1 e d).trans_lt b)).symm
      exact (this d).trans_le (le_mul_of_one_le_right' (Finset.one_le_prod' fun e _ => (this e).le))
  have lo' : ∀ d, S.w d r ≤ 1 → S.w d (1 + P)⁻¹ = 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_one_add_of_lt (lo d b), inv_one]
  have hi' : ∀ d, 1 < S.w d r → S.w d (1 + P)⁻¹ < 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_add_eq_of_lt_right ((map_one _).trans_lt (hi d b))]
    exact inv_lt_one_of_one_lt₀ (hi d b)
  obtain ⟨k, hk⟩ := S.regular (1 + P)⁻¹ fun d => (le_or_gt (S.w d r) 1).elim (fun b => (lo' d b).le) fun b => (hi' d b).le
  have aux_sym_8407 := (S.w d1).map_sub_lt (hi' d1 h1) (aux_lt_lem_684 S d1 hk)
  rw [sub_sub_cancel, cc, ← cc d2] at aux_sym_8407
  have aux_sym_6691 := (S.w d2).map_add_lt (aux_lt_lem_684 S d2 hk) aux_sym_8407
  rw [sub_add_cancel, lo' d2 h2] at aux_sym_6691
  exact aux_sym_6691.false

theorem eq_of_valuation_lem_257 {F : Type} [Field F] {w : Valuation F Γ} {a : Fin 4 → F} {ζ : F} (h_step_38197 : ζ ^ 8 = -1)
    (aux_sym_6833 : ∀ q, ¬ aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ q) < 1) (i j : Fin 4) (h : i ≠ j) : max (w (a i)) (w (a j)) = aux_sym_4 w a := by
  have wz : ∀ x, w (ζ * x) = w x := fun x => by
    rw [map_mul, (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (show w ζ ^ 8 = 1 by
      rw [← map_pow, h_step_38197, Valuation.map_neg, map_one]), one_mul]
  have key : ∀ i j, (∀ k, w (a k) ≤ max (w (a i)) (w (a j))) → max (w (a i)) (w (a j)) = aux_sym_4 w a ∧
      max (w (a j)) (w (a i)) = aux_sym_4 w a := fun i j b => by
    obtain ⟨k, hk⟩ := aux_eq_lem_4931 w a
    have := le_antisymm (max_le (aux_sym_4695 w a i) (aux_sym_4695 w a j)) (hk ▸ b k)
    exact ⟨this, (max_comm _ _).trans this⟩
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  have g := fun q => le_of_valuation_lem_19 (aux_sym_6833 q)
  have h_step_6830 := key 0 1 (g (0, false))
  have h_step_31089 := key 2 3 (four (g (0, true) 2) (g (0, true) 3) (g (0, true) 0) (g (0, true) 1))
  have h_step_43414 := key 0 2 (four (g (1, false) 0) (g (1, false) 2) (g (1, false) 1) (g (1, false) 3))
  have h_step_38335 := key 1 3 (four (g (1, true) 2) (g (1, true) 0) (g (1, true) 3) (g (1, true) 1))
  have aux_sym_8407 : w (ζ * a 1) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 3
  have aux_sym_6691 : w (a 2) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 2
  have aux_sym_5404 : w (a 0) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 2
  have aux_sym_9087 : w (ζ * a 3) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 3
  simp only [wz] at aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087
  have h_step_2715 := key 0 3 (four (le_max_left _ _) aux_sym_8407 aux_sym_6691 (le_max_right _ _))
  have h_step_30990 := key 2 1 (four aux_sym_5404 (le_max_right _ _) (le_max_left _ _) aux_sym_9087)
  revert i j
  exact four (four (fun h => (h rfl).elim) (fun _ => h_step_6830.1) (fun _ => h_step_43414.1) fun _ => h_step_2715.1)
    (four (fun _ => h_step_6830.2) (fun h => (h rfl).elim) (fun _ => h_step_30990.2) fun _ => h_step_38335.1)
    (four (fun _ => h_step_43414.2) (fun _ => h_step_30990.1) (fun h => (h rfl).elim) fun _ => h_step_31089.1)
    (four (fun _ => h_step_2715.2) (fun _ => h_step_38335.2) (fun _ => h_step_31089.2) fun h => (h rfl).elim)

theorem aux_lem_5251 (p1 : AuxNs6628.aux_sym_918) (p2 : AuxNs6628.aux_sym_3199) : AuxNs6628.derivationAlgHomNormDef_2 := by
  rintro K F _ _ _ _ _ _ D S a ζ X aux_sym_5270 h2 hζ hs - hN hd hO hk
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_step_38197 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  rcases eq_or_ne (algebraMap K F aux_sym_5270) 0 with h_step_16733 | h_step_16733
  · exact ⟨0, rfl, by simp, by simp, fun i j _ _ => by simp [h_step_16733], fun d i j _ _ => by simp [h_step_16733]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 4 → F, ∀ i j, la D a i j / algebraMap K F aux_sym_5270 = θ j - θ i :=
    ⟨fun i => D (a i) / (a i * algebraMap K F aux_sym_5270), fun i j => by
      have := hs.ne i; have := hs.ne j
      rw [la, aux_sym_68]; field_simp⟩
  have up : ∀ d i, S.w d (a i) = aux_sym_4 (S.w d) a → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := fun d i h => by
    obtain ⟨k, hk⟩ := aux_eq_lem_4931 S.aux_sym_6643 a
    exact le_antisymm (aux_sym_4695 _ _ _) (hk ▸ aux_le_lem_10689 S d (h ▸ aux_sym_4695 _ _ _))
  have P := fun d => p1 K F D _ _ a _ X (aux_lt_lem_684 S d aux_sym_7395) h_step_38197 hs (hO d)
  have aux_sym_395 : ∀ d m, S.w d (a m) ≠ aux_sym_4 (S.w d) a → ∀ i, i ≠ m → S.w d (a i) = aux_sym_4 (S.w d) a := fun d m h i hi => by
    have := eq_of_valuation_lem_257 h_step_38197 (P d).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (b.symm.trans this)).elim
  have le : ∀ d i j, S.w d (a i) = aux_sym_4 (S.w d) a → S.w d (a j) = aux_sym_4 (S.w d) a → S.w d (θ j - θ i) ≤ 1 :=
    fun d i j hi hj => by
      have b := (P d).2
      rw [← hk, ← eq_of_derivation_lem_185 S d (S.const d aux_sym_5270), pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero] at b
      rw [← hθ, map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 h_step_16733)), la, map_div₀, map_mul, hi, hj,
        ← pow_two]
      refine le_trans ?_ b
      rw [aux_sym_2, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (i, j))) le_rfl
  have reg : ∀ f, (∀ d, S.w d f ≤ 1) → ∃ c : K, ‖c‖ ≤ 1 ∧ S.aux_sym_6643 (f - algebraMap K F c) < 1 := fun f h => by
    obtain ⟨c, hc⟩ := S.regular f h
    obtain ⟨d⟩ := hd
    have := S.aux_sym_6643.map_sub_le ((aux_le_lem_10689 S (h := 1) d ((h d).trans (map_one _).ge)).trans (map_one _).le) hc.le
    rw [sub_sub_cancel] at this
    exact ⟨c, by simpa using (hN c 1).1 (by simpa using this), hc⟩
  have fin : ∀ (b : Fin 4) (x y : K), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a →
      S.aux_sym_6643 (θ i - θ b - algebraMap K F (![x + y, x, y, 0] i - ![x + y, x, y, 0] b)) < 1) →
      ∃ aux_sym_5344 : Fin 4 → K, aux_sym_5344 3 = 0 ∧ aux_sym_5344 0 = aux_sym_5344 1 + aux_sym_5344 2 ∧ (∀ i, ‖aux_sym_5344 i‖ ≤ 1) ∧ valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_5344 S.aux_sym_6643 ∧
        ∀ d, valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_5344 (S.w d) := fun b x y hx hy h => by
    have s0 : valuationDerivationAlgHomDef D a aux_sym_5270 ![x + y, x, y, 0] S.aux_sym_6643 := fun i j hi hj => by
      rw [hθ]
      convert S.aux_sym_6643.map_sub_lt (h j hj) (h i hi) using 2
      simp only [map_sub]; ring
    refine ⟨_, rfl, rfl, fun i => ?_, s0, fun d i j hi hj => aux_lt_lem_684 S d (s0 i j (up d i hi) (up d j hj))⟩
    fin_cases i
    exacts [(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy), hx, hy, norm_zero.trans_le zero_le_one]
  have aux_sym_3742 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have aux_sym_5923 : ∀ m, S.aux_sym_6643 (a m) ≠ aux_sym_4 S.aux_sym_6643 a → ∀ i j, i ≠ m → j ≠ m →
      ∃ c : K, ‖c‖ ≤ 1 ∧ S.aux_sym_6643 (θ j - θ i - algebraMap K F c) < 1 := fun m h i j hi hj =>
    reg _ fun d => le d i j (aux_sym_395 d m (fun z => h (up d m z)) i hi) (aux_sym_395 d m (fun z => h (up d m z)) j hj)
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  by_cases h0 : S.aux_sym_6643 (a 0) = aux_sym_4 S.aux_sym_6643 a
  swap
  · obtain ⟨x, hx, e1⟩ := aux_sym_5923 0 h0 3 1 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := aux_sym_5923 0 h0 3 2 (by decide) (by decide)
    exact fin 3 x y hx hy (four (fun z => (h0 z).elim) (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      fun _ => by simp)
  by_cases h1 : S.aux_sym_6643 (a 1) = aux_sym_4 S.aux_sym_6643 a
  swap
  · obtain ⟨x, hx, e1⟩ := aux_sym_5923 1 h1 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := aux_sym_5923 1 h1 3 2 (by decide) (by decide)
    exact fin 3 (x - y) y (aux_sym_3742 hx hy) hy (four (fun _ => by simpa using e1) (fun z => (h1 z).elim)
      (fun _ => by simpa using e2) fun _ => by simp)
  by_cases h2' : S.aux_sym_6643 (a 2) = aux_sym_4 S.aux_sym_6643 a
  swap
  · obtain ⟨x, hx, e1⟩ := aux_sym_5923 2 h2' 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := aux_sym_5923 2 h2' 3 1 (by decide) (by decide)
    exact fin 3 y (x - y) hy (aux_sym_3742 hx hy) (four (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      (fun z => (h2' z).elim) fun _ => by simp)
  by_cases h3 : S.aux_sym_6643 (a 3) = aux_sym_4 S.aux_sym_6643 a
  swap
  · obtain ⟨x, hx, e1⟩ := aux_sym_5923 3 h3 0 2 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := aux_sym_5923 3 h3 0 1 (by decide) (by decide)
    refine fin 0 (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg]) (four (fun _ => by simp) (fun _ => ?_) (fun _ => ?_)
      fun z => (h3 z).elim)
    · exact (congrArg (fun c => S.aux_sym_6643 (θ 1 - θ 0 - algebraMap K F c)) (show -x - (-x + -y) = y by ring)).trans_lt e2
    · exact (congrArg (fun c => S.aux_sym_6643 (θ 2 - θ 0 - algebraMap K F c)) (show -y - (-x + -y) = x by ring)).trans_lt e1
  have ga : S.aux_sym_6643 (θ 1 - θ 0 + (θ 3 - θ 2)) < 1 := by
    obtain ⟨e, he⟩ := aux_lem_4787 K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have al : ∀ i, S.w e (a i) = aux_sym_4 (S.w e) a := fun i => by
      obtain ⟨k, hk⟩ := aux_eq_lem_4931 (S.w e) a
      rw [← hk, eq_of_derivation_lem_185 S e (he (a i) (by simp)), eq_of_derivation_lem_185 S e (he (a k) (by simp)),
        four (P := fun i => S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) h0 h1 h2' h3 i,
        four (P := fun i => S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) h0 h1 h2' h3 k]
    have b := (p2 K F D _ _ a _ X (aux_lt_lem_684 S e aux_sym_7395) h_step_38197 hs (hO e) al).2.2
    rw [← hk, ← eq_of_derivation_lem_185 S e (S.const e aux_sym_5270), ← map_pow, ← map_mul] at b
    replace b := aux_le_lem_10689 S e b
    have q := zero_lt_iff.2 (S.aux_sym_6643.ne_zero_iff.2 (pow_ne_zero 2 h_step_16733))
    rw [map_mul, ← div_le_iff₀ q, ← map_div₀, ← div_pow, add_div, hθ, hθ, map_pow] at b
    exact (pow_lt_one_iff_of_nonneg zero_le' two_ne_zero).1 (b.trans_lt aux_sym_7395)
  have both : ∀ d, S.w d (θ 1 - θ 3) ≤ 1 ∧ S.w d (θ 2 - θ 3) ≤ 1 := fun d => by
    have g := (aux_lt_lem_684 S d ga).le
    have h_step_27012 : S.w d (θ 1 - θ 0) ≤ 1 → S.w d (θ 2 - θ 3) ≤ 1 := fun z =>
      (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_sub_le z g)
    by_cases aux_sym_5404 : S.w d (a 3) = aux_sym_4 (S.w d) a
    swap
    · have o := aux_sym_395 d 3 aux_sym_5404
      have := h_step_27012 (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))
      exact ⟨(congrArg (S.w d) (by ring)).trans_le
        ((S.w d).map_add_le (le d 2 1 (o 2 (by decide)) (o 1 (by decide))) this), this⟩
    by_cases aux_sym_6691 : S.w d (a 2) = aux_sym_4 (S.w d) a
    swap
    · have o := aux_sym_395 d 2 aux_sym_6691
      exact ⟨le d 3 1 aux_sym_5404 (o 1 (by decide)), h_step_27012 (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))⟩
    refine ⟨?_, le d 3 2 aux_sym_5404 aux_sym_6691⟩
    by_cases aux_sym_8407 : S.w d (a 1) = aux_sym_4 (S.w d) a
    · exact le d 3 1 aux_sym_5404 aux_sym_8407
    · exact (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_add_le
        ((S.w d).map_add_le g (le d 3 0 aux_sym_5404 (aux_sym_395 d 1 aux_sym_8407 0 (by decide)))) (le d 3 2 aux_sym_5404 aux_sym_6691))
  obtain ⟨x, hx, e1⟩ := reg _ fun d => (both d).1
  obtain ⟨y, hy, e2⟩ := reg _ fun d => (both d).2
  refine fin 3 x y hx hy (four (fun _ => ?_) (fun _ => by simpa using e1) (fun _ => by simpa using e2) fun _ => by simp)
  have aux_sym_2778 : S.aux_sym_6643 (algebraMap K F y) ≤ 1 := by simpa using (hN y 1).2 (by simpa using hy)
  refine (congrArg S.aux_sym_6643 ?_).trans_lt (S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt e1 e2) ga) (aux_lem_23811 aux_sym_7395 aux_sym_2778))
  show θ 0 - θ 3 - algebraMap K F (x + y - 0) = _
  rw [sub_zero, map_add]; ring

end aux_sym_5167.AuxNs1900
