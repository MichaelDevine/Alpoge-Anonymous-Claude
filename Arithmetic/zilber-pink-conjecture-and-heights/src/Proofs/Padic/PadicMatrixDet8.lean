import Proofs.Padic.PadicMatrixSubgroup2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_3631
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Finset
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 AuxNs34)
open E (aux_sym_274)
open aux_sym_2639 (aux_sym_8252 aux_sym_5717 aux_sym_9275 aux_sym_251)
open aux_sym_6929 (aux_sym_7730 aux_sym_5566 aux_sym_9710 aux_sym_8265 aux_sym_9587)
open aux_sym_6929.Ab (aux_sym_4730)
open A (aux_sym_8874 norm_le_lem_24 aux_sym_6326 aux_sym_3742 aux_decl_65 norm_iff_lem_30)
open aux_sym_2249 (aux_sym_5690 norm_le_lem_229 norm_le_lem_183 aux_sym_6996)

theorem aux_sym_1032 (ta : aux_sym_9778) (aux_sym_2003 : aux_sym_8900) (aux_sym_6407 : detNormExpDef) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (S : aux_sym_10109) : auxDef_2633 S := fun aux_sym_6198 ty D => by
  classical
  obtain ⟨c₁, ta⟩ := aux_sym_2249.tor ta D
  obtain ⟨c₂, aux_sym_2003⟩ := aux_sym_2003 D
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (aux_sym_9261 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ aux_sym_4233 h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ta h
  have nm := (aux_sym_2249.aux_eq_lem_157 st G h).2 _ ((ta.ker _).1.2 (aux_sym_6513 _))
  obtain ⟨aux_sym_838, r₀, γ, c, e', δ, mk, h_step_24051, aux_sym_6786⟩ := h
  rw [aux_sym_4233] at mk
  obtain ⟨d₂, d2, d3, aux_sym_2003⟩ := aux_sym_2003 𝔱 x _ z f d₁ h_step_24051.tor.1 ta
  obtain ⟨N₁, n1, aux_sym_9054⟩ := G.aux_sym_3986.2
  obtain ⟨tg, ce, -⟩ := st D U y G.aux_sym_3986.1.1
  have aux_sym_7367 : ∀ M, AuxNs34 p M → aux_sym_9587 (w M) ∈ aux_sym_4730 D := fun M q => ((aux_lem_8125 D 3).2 _ (((aux_lem_8125 D 3).1 _).1 (h_step_24051.aux_sym_6375 M q).1).1).2.2
  have h1 : ∀ M, AuxNs34 p M → ∀ a ∈ aux_sym_251 D U, aux_sym_3395 (w M).1 *ᵥ a ∈ aux_sym_251 D U := fun M q => by
    rw [← ((aux_sym_10007 D).choose_spec y U t B G (ty D U y G.aux_sym_3986.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.aux_sym_1508 _).comap (aux_sym_3395 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (aux_sym_6786.2.2.1 M q).2 a i, _, (aux_sym_6786.2.2.1 M q).2 b j, aux_sym_10576.aux_sym_1028 (aux_sym_7367 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (aux_sym_5566 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ aux_sym_4730 D ∧ g.1 *ᵥ aux_sym_7755 t = aux_sym_7755 t :=
    ⟨⟨⟨{g | g ∈ aux_sym_4730 D ∧ g.1 *ᵥ aux_sym_7755 t = aux_sym_7755 t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set aux_sym_7730, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, aux_sym_1633 p w W ∧
    ¬ aux_sym_3505 (2 * D.n) (aux_sym_1211 l (aux_sym_251 D U)) ((aux_sym_1211 l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have aux_sym_7269 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : aux_sym_9710 D.n l, (aux_sym_5777 u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * aux_sym_8265 l α ∈ aux_sym_2706 D.n l ∧
        ∀ l' : aux_sym_7730, l' ≠ l → aux_sym_8265 l' α ∈ aux_sym_2706 D.n l' ∧ ‖(aux_sym_8265 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ aux_sym_4730 D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ aux_sym_10647 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • aux_sym_3395 A ∧
        ¬ ‖(u⁻¹ * aux_sym_8265 l s * u).1‖ ≤ 1) ∧ ∀ N, AuxNs34 p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((aux_sym_8265 l (aux_sym_9587 (w N)))⁻¹.1 * aux_sym_274 (aux_sym_3395 (γ N)) * (aux_sym_8265 l (aux_sym_9587 (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 aux_sym_3979 => by
    obtain ⟨nd, W, aux_sym_3055, aux_sym_1168⟩ := (hB l).1 m
    obtain ⟨W', h_step_32168, aux_sym_2416, -, -, aux_sym_9490⟩ := aux_sym_3262 D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ aux_sym_838 mk h_step_24051 l (aux_sym_7269 l m).2
    obtain rfl := aux_eq_lem_3732 aux_sym_3055 h_step_32168 v.hp.1 aux_sym_838 (aux_sym_7269 l m).2
    have aux_sym_4648 := aux_sym_2249.aux_mem_lem_996 aux_sym_3055 v.hp.1 aux_sym_838 (aux_sym_7269 l m).2 _ fun M q => aux_sym_2249.aux_mem_lem_355 (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_sym_2003 l M nd.1.1.1.2 M0 aux_sym_3979
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 aux_sym_9858.2.1.isUnit
    have aux_sym_6329 := aux_sym_2730.1 (aux_mem_lem_1321 aux_sym_9858 (l.2.coprime_iff_not_dvd.1 (aux_sym_7098.of_dvd_right (dvd_mul_right _ _)).symm))
    obtain ⟨π, pj⟩ := aux_sym_2249.aux_decl_188 (l := l) tg.1.2.1 aux_sym_9054 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_6407 _ D.L l ⟨_, D.mem⟩ (by have := (aux_sym_7269 l m).1; omega) (by
        rw [← aux_eq_lem_6327 (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (aux_sym_8265 l s).1 (aux_sym_2249.aux_sym_8463 ta nd.1.1.1.1) pj (aux_sym_2249.aux_mem_lem_855 nm) (aux_sym_2249.aux_lem_15787 (aux_sym_2249.aux_lem_15787 (aux_sym_2249.aux_lem_17792 aux_sym_2416) r1) aux_sym_2416)
      (norm_iff_lem_30.2 ⟨of_ring_hom_lem_115 (Rat.castHom ℚ_[l]) s1.1, aux_sym_6329.1, _, (aux_sym_8265 l s).mul_inv, aux_sym_6329.2⟩)
      (aux_sym_2249.aux_sym_2826 (l := l) ta ▸ aux_sym_2249.aux_le_lem_10121 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ aux_sym_9275 b = aux_sym_9275 b by rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_9490 b a, mulVec_mulVec, (aux_sym_6996 aux_sym_2416.1.1).2, one_mulVec],
          (aux_sym_2249.aux_sym_3727 _ b).trans (congrArg aux_sym_9275 (s2 b a))⟩) (aux_sym_2249.aux_sym_2826 (l := l) ta ▸ aux_sym_2697) fun a => aux_sym_1168 fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict aux_sym_4648) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 aux_sym_2416.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, aux_sym_8407, aux_sym_6691⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨aux_sym_4648 _ aux_sym_8407.1, _, aux_sym_2249.aux_sym_2826 (l := l) ta ▸ aux_sym_8407.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_le_lem_24 (norm_le_lem_183 aux_sym_2416).1 _).trans (aux_sym_6691.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_le_lem_24 (norm_le_lem_183 aux_sym_2416).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (aux_sym_6996 aux_sym_2416.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := aux_sym_619.isUnit_exp
    simp only [← hu, ← coe_units_inv, aux_sym_8874 zero_le_one, aux_sym_8874 (pow_nonneg l.1.cast_nonneg D.n)] at aux_sym_2634
    refine ⟨u, ⟨⟨aux_sym_2634.1, aux_sym_2634.2.1⟩, fun M M0 aux_sym_3979 => ?_⟩, ⟨s, s1, q, A, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2634.2.2.2⟩, fun N lv aux_sym_3308 => ?_⟩
    · have aux_sym_7933 : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, aux_sym_6438, -, aux_sym_6135⟩ := aux_sym_6198 D _ y l M Z tg M0 aux_sym_3979 aux_sym_7014 aux_sym_619 _ (inv_pos.2 aux_sym_7933)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : aux_sym_7730, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, aux_sym_6438 _ (ce ▸ G.aux_sym_6069.1.1)⟩, aux_sym_3679 ?_, fun l' a => ⟨aux_mem_lem_1321 a2 (nd l' a j), aux_sym_8639 (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le aux_sym_2634.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ aux_sym_7933).1 (by rw [mul_one]; exact (aux_sym_580 (inv_pos.2 aux_sym_7933)).2 aux_sym_6135))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = aux_sym_8265 l (aux_sym_9587 (w N)) := ⟨_, rfl⟩
      have aux_sym_9003 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨aux_sym_5690 _, aux_sym_5690 _, (aux_sym_8874 (norm_nonneg _)).1 (aux_sym_3055 N lv)⟩
      rw [← o, show ω⁻¹.1 * aux_sym_274 (aux_sym_3395 (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - aux_sym_274 (aux_sym_3395 (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (aux_sym_6996 aux_sym_2416.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact aux_sym_6326 aux_sym_2634.2.2.1 (norm_le_lem_325 ⟨aux_sym_2634.1, aux_sym_2634.2.1⟩ (((aux_sym_1545 aux_sym_9003.2.1 _).trans (aux_sym_3742 ((aux_sym_10648 (norm_le_lem_183 aux_sym_2416).1 _).trans ((aux_sym_10648 (norm_le_lem_183 r1).1 _).trans
        ((aux_sym_10648 (norm_le_lem_183 aux_sym_2416).2 _).trans aux_sym_9003.2.2))) (aux_sym_6326 ((aux_sym_1545 (norm_le_lem_183 r1).1 _).trans aux_sym_9003.2.2) ((aux_sym_10648 aux_sym_9003.1 _).trans
          ((aux_sym_8874 (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_lem_229 aux_sym_3308).trans_eq (mul_one _).symm)))
  have aux_sym_4293 : ∀ T : Finset aux_sym_7730, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 aux_sym_8753 aux_sym_10939 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (aux_sym_7269 l (hT m)).1; omega)).mul_left (aux_sym_1175 (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : AuxNs34 p N := hN ▸ aux_sym_2249.aux_sym_862 v.hp.1 aux_sym_838 (v.hp.1.coprime_iff_not_dvd.1 (aux_sym_1175 (l := ⟨p, v.hp.1⟩) (fun a => (aux_sym_7269 _ (hT a)).2 rfl) _).symm)
    have h_step_14353 : AuxNs34 p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have aux_sym_2809 : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : aux_sym_7730 => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := aux_sym_229 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (aux_sym_5566 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ aux_sym_4730 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ aux_sym_10647 d s.1 :=
      ⟨⟨⟨{s | s ∈ aux_sym_4730 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ aux_sym_10647 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', aux_lem_16410 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [aux_sym_3395], by simp [aux_sym_3395]⟩, fun _ => Iff.rfl⟩
    have aux_sym_6281 := aux_decl_413 𝒮 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_sym_8753 l m
      have aux_sym_3308 : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : aux_sym_7730 => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have aux_sym_8218 : ∀ a ∈ T, q.Coprime a := fun a b => aux_sym_7098.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (aux_sym_3308 a b c)).mul_left _)
      exact ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (aux_sym_7098.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (aux_sym_8218 a b).pow_right _), aux_sym_9858⟩, aux_sym_2697, fun a b c =>
          mem_of_norm_lem_3 (u1 a b).1 (aux_sym_3308 a b c) (aux_sym_8639 aux_sym_4813 (a.2.coprime_iff_not_dvd.1 (aux_sym_8218 a b).symm))⟩
    clear aux_sym_8753 hB aux_sym_3262 aux_sym_2003 ta aux_sym_10007 st aux_sym_6407
    obtain ⟨ω, o⟩ : ∃ ω, ω = aux_sym_9587 (w (N ^ 2)) := ⟨_, rfl⟩
    have aux_sym_9003 : ∀ l : aux_sym_7730, aux_sym_8265 l ω ∈ aux_sym_2706 D.n l := fun l => o ▸ aux_sym_2730.2 ⟨aux_sym_5690 _, aux_sym_5690 _⟩
    have aux_sym_8244 := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨aux_sym_7367 _ h_step_14353, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg aux_sym_7755 (aux_sym_6786.2.2.1 _ h_step_14353).1)⟩)) g1)
    have aux_sym_10718 : ∀ l : aux_sym_7730, ‖(N : ℚ_[l])‖ * ‖(aux_sym_8265 l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(aux_sym_8265 l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_lem_229 (aux_sym_2809 l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (aux_sym_130 (inv_mem (aux_sym_9003 l)) (aux_sym_2468 (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (aux_sym_2468 (aux_sym_9003 l) (aux_sym_130 ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (aux_sym_2730.1 (mul_mem (aux_sym_9003 l) ((g2 l).2 m))).imp (mul_le_one₀ (aux_sym_6929.AuxNs1318.aux_lem_18451 N) (norm_nonneg _)) (mul_le_one₀ (aux_sym_6929.AuxNs1318.aux_lem_18451 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := eq_of_norm_lem_10 fun l => (norm_eq_lem_75 N (ω * g).1).trans_le (aux_sym_10718 l).1
    obtain ⟨A₂, e2⟩ := eq_of_norm_lem_10 fun l => (norm_eq_lem_75 N (ω * g)⁻¹.1).trans_le (aux_sym_10718 l).2
    obtain ⟨A₃, aux_sym_7858⟩ := eq_of_norm_lem_10 (X := (ω * g)⁻¹.1 * aux_sym_3395 (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [aux_eq_lem_6871, map_mul]
      by_cases m : l ∈ T
      · have := (aux_sym_10648 (aux_sym_2730.1 ((g2 l).1 m)).1 _).trans ((aux_sym_1545 (aux_sym_2730.1 ((g2 l).1 m)).2 _).trans (aux_sym_10939 l m _ h_step_14353 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (aux_sym_2809 l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := aux_sym_2730.1 (mul_mem (aux_sym_9003 l) ((g2 l).2 m))
        exact (aux_sym_10648 this.1 _).trans ((aux_sym_1545 this.2 _).trans (aux_sym_5690 _))
    have := aux_sym_6786.2.2.2 N _ lv aux_sym_8244.1 aux_sym_8244.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [aux_sym_7858, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (aux_sym_5046 D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * aux_sym_274 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := aux_sym_6281 J (mem_powerset.1 m)
    obtain ⟨aux_sym_7098, aux_sym_9858, d, aux_sym_4813, aux_sym_2697⟩ := (hS s).1 s1
    have aux_sym_755 : s.1 * aux_sym_3395 (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s * (aux_sym_9587 (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [← o, mul_assoc, inv_mul_cancel_left])
    have aux_sym_6595 : ∀ l, (u l)⁻¹.1 * aux_sym_274 (s * g).1 = ((u l)⁻¹ * aux_sym_8265 l s * u l * ((u l)⁻¹ * aux_sym_8265 l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * aux_sym_8265 l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s.1, d, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (aux_sym_2468 ((g2 l).1 (mem_powerset.1 m a)) (aux_sym_6595 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [aux_sym_755]; simp [aux_sym_3395]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (aux_sym_10707 zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (aux_sym_10648 (aux_sym_5690 A) _).trans (aux_sym_2730.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← aux_sym_6595, mul_assoc, show aux_sym_274 _ * aux_sym_274 _ = _ from (map_mul (aux_decl_38 ℚ_[l]) _ _).symm, ← aux_sym_755, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, aux_sym_2249.aux_sym_9727 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (aux_sym_2809 l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (aux_sym_4293 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have aux_sym_2778 : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.aux_sym_6495.1 d2) aux_sym_9054.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (aux_sym_4293 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.aux_sym_6495.2.1.trans aux_sym_2778) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end aux_sym_6671.aux_sym_3065.aux_sym_3631
