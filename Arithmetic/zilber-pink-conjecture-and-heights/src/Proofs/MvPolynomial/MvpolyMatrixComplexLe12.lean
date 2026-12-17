import Proofs.MvPolynomial.MvpolyMatrixDet228

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z.aux_sym_360
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.Z.aux_sym_360 Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.Z.AuxNs34
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560)
variable {s : ℕ} {w : aux_sym_8737 s} {D : AuxStruct54} {c : AuxStruct68 D} {k : ℕ}
section
variable {G x y z t u v j R : ℕ}
lemma aux_sym_1186 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) : x + y + z * t ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul c d, Nat.zero_le (G ^ 3)]
lemma aux_decl_242 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + z ≤ (G + 3) ^ 3 := by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]
lemma aux_sym_6544 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : 2 * (x * (1 + 2 * y) + z) ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]
lemma aux_sym_9071 (a : x ≤ G) : 8 * x ^ 2 ≤ (G + 3) ^ 3 := by nlinarith [Nat.pow_le_pow_left a 2, Nat.zero_le (G ^ 3)]
lemma aux_sym_9878 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) (e : u ≤ G) : x * y * z + t + u * z ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.mul_le_mul e c]
lemma aux_sym_6223 (a : x ≤ G + 3) (b : y ≤ G) (c : z ≤ G) : x * (y * z) ≤ (G + 3) ^ 3 :=
  (Nat.mul_le_mul a (Nat.mul_le_mul (b.trans le_self_add) (c.trans le_self_add))).trans_eq (pow_three _).symm
lemma aux_sym_10311 (h : x ≤ (A j R + 3) ^ 3) : x ≤ A (j + 1) R := (aux_sym_1134 h).trans_eq (aux_eq_lem_3028 j R).symm
lemma aux_sym_6738 {k : ℕ} (h : x ≤ A j y) (l : y ≤ A k R) : x ≤ A (j + k) R := h.trans ((aux_lem_23026 j l).trans_eq (aux_eq_lem_9196 j k R))
lemma aux_decl_230 {F : ℕ → ℕ} (g : AuxStruct114 F) (h : x ≤ (F^[j] R + 3) ^ 3) : x ≤ F^[j + 1] R := aux_le_lem_8945 g ((aux_sym_1134 h).trans (aux_le_lem_6523 (by omega) _))
end
attribute [local irreducible] A
lemma aux_sym_373 {F : ℕ → ℕ} (g : AuxStruct114 F) {R X n s ρ m k e e₁ τ : ℕ} (hn : n ≤ R) (hs : s ≤ R) (hk : k ≤ R) (he : e ≤ R) (hτ : τ ≤ R) (hρ : ρ ≤ A 1 n)
    (hm : m ≤ A 1 (s + ρ)) (h1 : e₁ ≤ A 2 (s + ρ + n)) {q e' : ℕ} (hq : q + e' ≤ F^[3] (R + ρ + e₁ * (k * (1 + 2 * τ) + e))) :
    F (R + q) ≤ F^[9] R ∧ ∀ j, j ≤ 8 * (2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) ^ 2 →
      m * (2 * (k * (1 + 2 * τ) + e)) * j + ρ + e' * j ≤ F^[9] (R + X) := by
  have a1 : ρ ≤ A 1 R := hρ.trans (aux_lem_23026 1 hn)
  have a2 : s + ρ + n ≤ A 2 R := aux_sym_10311 (aux_decl_242 (hs.trans (aux_le_lem_2368 1 R)) a1 (hn.trans (aux_le_lem_2368 1 R)))
  have aux_sym_6438 : m ≤ A 3 R := aux_sym_6738 hm (le_self_add.trans a2)
  have aux_sym_6135 : 2 * (k * (1 + 2 * τ) + e) ≤ A 1 R := aux_sym_1134 (aux_sym_6544 hk hτ he)
  have aux_sym_1912 : A 1 R ≤ A 4 R := aux_le_lem_6523 (by omega) R
  have a7 : q + e' ≤ F^[4] R := hq.trans (g.mono.iterate 3 ((aux_sym_10311 (aux_sym_1186 (aux_le_lem_2368 4 R) (a1.trans aux_sym_1912) (aux_sym_6738 h1 a2)
    (((Nat.le_mul_of_pos_left _ two_pos).trans aux_sym_6135).trans aux_sym_1912))).trans (aux_le_lem_302 g (by omega) R)))
  refine ⟨(g.mono (aux_decl_230 g (aux_decl_242 (aux_lem_14776 g (Nat.zero_le 4) R) (le_self_add.trans a7) (Nat.zero_le _)))).trans
    ((Function.iterate_succ_apply' F 5 R).ge.trans (aux_lem_14776 g (by omega) R)), fun j hj => ?_⟩
  have y : ∀ j, R ≤ A j (R + X) := fun j => le_self_add.trans (aux_le_lem_2368 j _)
  have aux_sym_6691 : (X + 2) * (R * (X + 2) ^ R) ≤ A 2 (R + X) :=
    aux_sym_10311 (aux_sym_6223 (Nat.add_le_add (le_add_self.trans (aux_le_lem_2368 1 _)) (by omega)) (y 1) (aux_sym_9569 (by omega) (by omega)))
  have aux_sym_9087 : 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R ≤ A 4 (R + X) := (mul_assoc _ _ _).trans_le (aux_sym_10311 (aux_sym_6223 (by omega) (y 3)
    ((aux_sym_9569 (aux_sym_6691.trans le_self_add) ((y 2).trans le_self_add)).trans_eq (aux_eq_lem_3028 2 _).symm)))
  have up : ∀ {a j}, j ≤ 9 → a ≤ A j (R + X) → a ≤ F^[4] (R + X) := fun h l => l.trans ((aux_le_lem_302 g h _).trans (aux_lem_14776 (j := 1) g (by omega) _))
  exact (aux_decl_230 g (aux_sym_9878 (up (by omega) (aux_sym_6438.trans (aux_lem_23026 3 le_self_add))) (up (by omega) (aux_sym_6135.trans (aux_lem_23026 1 le_self_add)))
    (up (by omega) (hj.trans (aux_sym_10311 (aux_sym_9071 aux_sym_9087)))) (up (by omega) (a1.trans (aux_lem_23026 1 le_self_add)))
    (le_add_self.trans (a7.trans (g.mono.iterate 4 le_self_add))))).trans (aux_lem_14776 g (by omega) _)

theorem aux_decl_306 (aux_sym_5355 : aux_sym_298.auxDef_229) (cn : auxDef_10560) (aux_sym_5457 : auxDef_1268) (aux_sym_7063 : AuxNs3713) (aux_sym_5929 : complexAnalyticEventuallyDef_7) (aux_sym_5807 : AuxNs4880) : auxDef_1196 := by
  intro pow wn aux_sym_1733 tb aux_sym_7230 D C c F R aux_sym_8744 aux_sym_4897 p₁ hp₁ c₁ s X I n₁ aux_sym_8729 h_step_8412
  obtain ⟨-, sz, k, h_step_2713, aux_sym_4243⟩ := aux_sym_4897.sz
  have ex : ∀ {p}, p ∈ D.X → C.θ 3 p c₁ ≠ 0 → AuxNs2654 (aux_sym_138 (C.θ 3) c₁ p) I → ∀ {M a} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ}, AuxNs5727 M 𝒜 → 𝒜 0 = 1 →
      ∃ c₀, C.θ M p c₀ ≠ 0 ∧ ∃ β z, AnalyticAt ℂ β (aux_sym_138 (C.θ 3) c₁ p ∘ I) ∧ aux_sym_10258 c z 𝒜 c₀ β (aux_sym_138 (C.θ 3) c₁ p ∘ I) ∧
        aux_sym_10325 c (C.θ 3) c₁ p I z := fun {p} hp p1 bas {M a 𝒜} L aux_sym_2105 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((aux_decl_259 L C).model.ne p hp)
    have b : AuxNs2654 (aux_sym_36 C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [AuxNs2654, show (aux_sym_36 C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (aux_eq_lem_5447 aux_sym_2105 c₁ p)]
      exact ⟨bas.1, fun j => ((aux_sym_5807 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, aux_sym_1305, hf⟩ := aux_sym_6671.Z.A.aux_decl_349 s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ aux_lem_25322 aux_sym_1305
    obtain ⟨e, z, l, r⟩ := aux_lem_15551 (c := c) aux_sym_7063 aux_sym_5807 L aux_sym_2105 hp p0 h (v.self_of_nhds aux_lem_25322).symm
    rw [e] at h l
    exact ⟨c₀, p0, β, z, h.1, l, r⟩
  obtain ⟨_, _, _, l1, -⟩ := aux_sym_4897.fin 1 one_pos
  obtain ⟨-, -, -, z, -, -, aux_sym_1028⟩ := ex hp₁ n₁ h_step_8412 l1.lv.1 l1.lv.2
  obtain ⟨v1, v2, -⟩ := c.bij.2 p₁ hp₁
  have aux_sym_7081 : z (aux_sym_138 (C.θ 3) c₁ p₁ ∘ I) ∈ c.Ω := aux_sym_1028.2.1 ▸ v1
  obtain ⟨U, aux_sym_9307, h_step_28469, aux_sym_9054⟩ := aux_sym_5929 D 3 _ _ _ three_pos dvd_rfl (aux_sym_5404 C) c s _ I z c₁ p₁ hp₁ h_step_8412 aux_sym_1028.1 aux_sym_1028.2.1 n₁ aux_sym_1028.2.2
  obtain ⟨ρ, hρ, g, ind, tb⟩ := tb D c U p₁ aux_sym_9307
  have good : ∀ᶠ w in 𝓝 (aux_sym_138 (C.θ 3) c₁ p₁ ∘ I), AnalyticAt ℂ z w ∧ z w ∈ c.Ω ∧ (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.aux_sym_179 U p₁) ∧
      aux_sym_4509 (aux_sym_138 (C.θ 3) c₁ p₁) I (fun w => aux_sym_138 (C.θ 3) c₁ (c.pt (z w))) w ∧ C.θ 3 (c.pt (z w)) c₁ ≠ 0 ∧ ‖c.pt (z w)‖ ≤ X + 1 :=
    aux_sym_1028.1.eventually_analyticAt.and ((aux_sym_1028.1.continuousAt.eventually (c.op.1.mem_nhds aux_sym_7081)).and (h_step_28469.eventually_nhds.and (aux_sym_1028.2.2.ev.and
      (((complex_analytic_lem_110 aux_sym_5355 ((aux_sym_5404 C).aux_sym_5811 c₁) aux_sym_1028.1 aux_sym_7081).continuousAt.eventually_ne (by simpa only [aux_sym_1028.2.1, v2] using n₁)).and
        (((c.aux_sym_5420.1 _ aux_sym_7081).continuousAt.comp aux_sym_1028.1.continuousAt).norm.eventually_le_const (by
          simpa only [Function.comp_apply, aux_sym_1028.2.1, v2] using aux_sym_8729.trans_lt (lt_add_one _)))))))
  obtain ⟨q₀, ⟨ρ', σ, P, aux_sym_6643⟩, aux_sym_5088⟩ := ((wn s c.N ρ (fun a w => D.aux_sym_9256 (g a) (c.pt (z w))) z _
    (fun a => complex_analytic_lem_110 aux_sym_5355 (aux_sym_10665.P.mem_of_complex_lem_2 cn _) aux_sym_1028.1 aux_sym_7081) aux_sym_1028.1 (complex_deriv_injective_lem_2 aux_sym_5355 (aux_sym_5404 C) hp₁ n₁ aux_sym_1028) fun b h => ind b (aux_sym_9054 ρ g b h)).and_eventually
      good.eventually_nhds).exists
  obtain ⟨w, ⟨⟨aux_sym_3384, aux_sym_7081, h_step_28469, sc, p1, aux_sym_5471⟩, aux_sym_6643⟩, aux_sym_5892⟩ := den h_step_8412.1 (aux_sym_5088.and ((complex_analytic_lem_82 analyticAt_const
    (complex_analytic_lem_9 (g := g) (P := P) (σ := σ) aux_sym_5355 cn aux_sym_5088.self_of_nhds.1 aux_sym_5088.self_of_nhds.2.1)).continuousAt.eventually_ne aux_sym_6643))
  obtain ⟨p, aux_sym_2⟩ : ∃ p, c.pt (z w) = p := ⟨_, rfl⟩
  obtain ⟨aux_sym_2778, aux_sym_8790⟩ := sc.2.self_of_nhds
  have hp := aux_mem_lem_2605 aux_sym_7081
  have aux_sym_2275 := (c.bij.1 _ aux_sym_7081).2.symm
  have aux_sym_5994 := h_step_28469.self_of_nhds
  beta_reduce at aux_sym_2778 aux_sym_8790
  rw [aux_sym_2] at aux_sym_2778 aux_sym_8790 hp aux_sym_2275 aux_sym_5994 p1 aux_sym_5471
  subst aux_sym_8790
  obtain ⟨y2, bas⟩ := gen h_step_8412 aux_sym_2778 aux_sym_5892
  have re := aux_lem_343 aux_sym_2778 y2
  have aux_sym_1028 : aux_sym_10325 c (C.θ 3) c₁ p I z := ⟨aux_sym_3384, aux_sym_2275, by rw [aux_sym_4509, aux_sym_3093, re]; exact sc⟩
  have h_step_35953 : D.aux_sym_179 U p₁ = D.aux_sym_179 U p := Set.ext fun y => and_congr_right fun _ =>
    ⟨fun h => sub_sub_sub_cancel_right y p p₁ ▸ sub_mem h aux_sym_5994.2, fun h => sub_add_sub_cancel y p p₁ ▸ add_mem h aux_sym_5994.2⟩
  obtain ⟨C₁, e₁, h1, tb⟩ := tb p aux_sym_5994 s ρ ρ' σ P
  rw [h_step_35953] at tb h_step_28469
  obtain ⟨T, hT, t0⟩ := (aux_sym_5404 C).model.aux_sym_4076 p hp
  obtain ⟨e, he, u₀, aux_sym_6786, hs, hu⟩ := aux_sym_4897.mul
  obtain ⟨m, hm, aux_sym_1733⟩ := aux_sym_1733 s ρ
  obtain ⟨q, e', C', q0, hq, aux_sym_7230⟩ := aux_sym_7230 D C c F R aux_sym_8744 aux_sym_4897 _ (c.bij.2 p hp).1 ρ (e₁ * (k * (1 + 2 * T.card) + e))
  have K := aux_sym_1352 (c₁ := c₁) aux_sym_5355 cn (aux_sym_5404 C) hp hT aux_sym_1733 tb aux_sym_7230
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_373 (X := X) aux_sym_8744 (le_self_add.trans sz) (by
    simpa using (Fintype.card_le_of_injective I (.of_comp aux_sym_5892.injective)).trans ((Fintype.card_fin _).trans_le (le_add_self.trans sz)))
    h_step_2713 he ((card_finset_fin_le T).trans (le_add_self.trans sz)) hρ hm h1 hq
  obtain ⟨u, J⟩ := aux_sym_4182 cn aux_sym_5457 aux_sym_4243 aux_sym_6786 hu (1 + 2 * T.card) (|C₁| ^ (k * (1 + 2 * T.card) + e) * |C'|) (by positivity)
  generalize |C₁| ^ (k * (1 + 2 * T.card) + e) * |C'| = C₀, 2 * (k * (1 + 2 * T.card) + e) = n at K J aux_sym_6544
  obtain ⟨M, a, 𝒜, aux_sym_5109, aux_sym_5928⟩ := aux_sym_4897.fin q q0
  obtain ⟨L, aux_sym_2105⟩ := aux_sym_5109.lv
  obtain ⟨c₀, p0, β, z', h, l, b⟩ := ex hp p1 bas L aux_sym_2105
  have f1 := eq_of_nhds_lem_9 (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have aux_sym_1626 := fun z' (b : aux_sym_10325 c (C.θ 3) c₁ p I z') γ => eq_of_nhds_lem_2 (W := D.aux_sym_179 U p) f1
    ((nhds_lem_11 aux_sym_6671.Z.A.aux_decl_349 aux_sym_7063 (aux_sym_5404 C) hp p1 bas aux_sym_1028 b).fun_comp fun v => c.cd (aux_sym_47 γ (c.pt v)))
  have aux_sym_874 : ∀ z', aux_sym_10325 c (C.θ 3) c₁ p I z' → c.pt (z' (aux_sym_138 (C.θ 3) c₁ p ∘ I)) = p := fun z' b => b.2.1 ▸ (c.bij.2 p hp).2.1
  obtain ⟨_, _, gp, -⟩ := (cn D).2.2.2.2
  have mu : ∀ δ ∈ D.aux_sym_5807 M, ∀ y ∈ D.X, aux_decl_156 D y ^ e * ‖(D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D δ) y)⁻¹ ^ (2 * e)‖ = aux_decl_156 D (aux_sym_47 δ y) ^ e := fun δ d y o => by
    obtain ⟨aux_sym_3336, -, aux_sym_7167⟩ := aux_sym_10665.P.aux_sym_8275 cn (aux_sym_9554.aux_decl_416 d) o
    rw [← aux_sym_7167, norm_pow, norm_inv, pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 aux_sym_3336), one_pow, mul_one]
  have inj : Function.Injective fun γ : D.aux_sym_5807 M => (⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩ : D.aux_sym_5807 3) := fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have aux_sym_6713 := fun γ : D.aux_sym_5807 M => pow_pos (gp _ (aux_sym_3705 γ.2 hp)).1 e
  have s1 := (aux_sym_6786.comp_injective inj).hasSum.mul_left ((1 + ‖p‖) ^ e)
  have s2 := Summable.of_nonneg_of_le (fun γ => (aux_sym_6713 γ).le) (fun γ => hu p hp ⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩) s1.summable
  obtain ⟨x, x1, aux_sym_6384⟩ := eventually_nhds_le_of_complex_lem_5 h ρ
  obtain ⟨δ, j, hj, nz⟩ := aux_sym_267 pow (a := fun γ : D.aux_sym_5807 M => aux_sym_8752 c (D.aux_sym_179 U p) (aux_sym_9571 (C.θ 3) g P σ T c₁ n) (aux_decl_833 c γ z) (aux_sym_138 (C.θ 3) c₁ p ∘ I))
    (μ := fun δ γ => (D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D δ⁻¹.1) (aux_sym_47 γ.1 p))⁻¹ ^ (2 * e)) (B := x ^ e' * (C₀ * aux_sym_3475 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) p))
    (S := 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) aux_sym_6713 (fun γ => by
      have := aux_sym_386 K J.1 L aux_sym_2105 aux_sym_5928 l (A := aux_sym_8325 s) analyticAt_const x1 (fun j _ => aux_sym_6384.self_of_nhds j) c₁ γ.2
      rw [← l.self_of_nhds.2.2.2, show aux_sym_36 C M 𝒜 c₀ _ _ = _ from congrFun (aux_eq_lem_5447 aux_sym_2105 c₁ _) c₁, aux_sym_874 z' b, aux_sym_138, div_self p1,
        show of (aux_sym_8325 s _) = 1 from Matrix.ext fun a b => by simp [aux_sym_8325, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
        one_mul, mul_one, aux_eq_lem_9506 cn (aux_sym_5404 C) aux_sym_4243 (aux_sym_10111 (aux_sym_162 L) γ.2) hp, ← mul_assoc] at this
      exact (congrArg norm (aux_sym_1626 z' b γ).symm).trans_le this) (by
      beta_reduce
      rw [eq_of_nhds_lem_2 (z := aux_decl_833 c (1 : D.aux_sym_5807 M) z) (z' := z) f1 ((aux_sym_3384.continuousAt.eventually (c.op.1.mem_nhds aux_sym_7081)).mono fun w h =>
        (congrArg c.cd (aux_sym_10665.P.aux_sym_324 _)).trans (c.bij.1 _ h).2), aux_sym_8752, if_pos h_step_28469, aux_sym_9571, aux_sym_2]
      exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n aux_sym_6643))
    (fun δ γ => (mu _ δ⁻¹.2 _ (aux_sym_3705 γ.2 hp)).trans (by rw [← aux_sym_10665.P.aux_sym_10662]; rfl)) s2 (by
      have u0 : ∀ γ, 0 ≤ u₀ γ := fun γ => nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) e).trans (hu p hp γ)) (by positivity)
      have c1 := (hasSum_le (fun γ : D.aux_sym_5807 M => hu p hp ⟨γ, aux_sym_10111 (aux_sym_162 L) γ.2⟩) s2.hasSum s1).trans
        (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj aux_sym_6786 u0 inj).trans hs) (by positivity))
      have c2 : 1 + ‖p‖ ≤ X + 2 := by linarith
      have aux_sym_10146 := (gp p hp).1.le
      have aux_sym_10046 : (1 + ‖p‖) * 1 ≤ (X + 2) * (R * (X + 2) ^ R * aux_decl_156 D p) := mul_le_mul c2 ((aux_sym_4897.con p hp).1.trans (by gcongr)) one_pos.le
        (by positivity)
      have aux_sym_4544 := (pow_le_pow_right₀ (aux_sym_10665.P.aux_sym_95 p) he).trans (pow_le_pow_left₀ (by positivity) ((mul_one _).ge.trans aux_sym_10046) R)
      rw [← mul_assoc, mul_pow] at aux_sym_4544
      have aux_sym_6327 := aux_sym_4544.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one aux_sym_10146 (gp p hp).2.1 he) (by positivity))
      rw [show aux_sym_47 (1 : D.aux_sym_5807 M).1 p = p from aux_sym_10665.P.aux_sym_324 p]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_6327 (Nat.cast_nonneg (α := ℝ) R)])
  obtain ⟨J', aux_sym_8407⟩ := sum_le_lem_68 J ⟨_, aux_sym_10111 (aux_sym_162 L) δ⁻¹.2⟩ (pow_nonneg (tsum_nonneg J.2.2.1) j)
  refine ⟨p, hp, p1, re, M, a, 𝒜, c₀, aux_sym_5109.mono n1, p0, aux_sym_3187 (of_complex_norm_lem_25 K (ν := fun y => (D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D δ⁻¹.1) y)⁻¹ ^ (2 * e))
    (Ψ₁ := fun y => C₀ * aux_sym_3475 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) (aux_sym_47 δ⁻¹.1 y) * aux_decl_156 D (aux_sym_47 δ⁻¹.1 y) ^ e) (fun y o =>
    ⟨?_, J.1 _, aux_sym_8407 y o⟩) j) J' L aux_sym_2105 aux_sym_5928 p1 (aux_sym_6544 _ hj) aux_sym_7063 aux_sym_5807 hp p0 (fun z z' w e => by rw [f1 z z' w e, e.self_of_nhds])
    (fun z w a o => ((complex_analytic_lem_139 aux_sym_5355 cn (aux_sym_5404 C) n z w a o).mul (((complex_analytic_lem_110 aux_sym_5355 (aux_sym_10665.P.mem_of_complex_lem_2 cn _) a o).inv
      (aux_sym_10665.P.aux_sym_8275 cn (aux_sym_9554.aux_decl_416 δ⁻¹.2) (aux_mem_lem_2605 o)).1).pow _)).pow _) fun z' b' => (tsum_congr fun γ : D.aux_sym_5807 M => ?_).trans_ne nz⟩
  · rw [mul_assoc, mu _ δ⁻¹.2 y o, aux_eq_lem_9506 cn (aux_sym_5404 C) aux_sym_4243 (aux_sym_10111 (aux_sym_162 L) δ⁻¹.2) o]
  · refine Eq.trans ?_ (congrArg (fun t => (t * _) ^ (j + 1)) (aux_sym_1626 z' b' γ))
    change aux_sym_8752 _ _ _ (aux_decl_833 c γ z') _ = (aux_sym_8752 _ _ _ (aux_decl_833 c γ z') _ * _) ^ _
    unfold aux_sym_8752
    split_ifs
    · beta_reduce
      rw [(aux_eq_lem_9066 γ.2 (b'.2.1 ▸ (c.bij.2 p hp).1)).2, aux_sym_874 z' b']
    · rw [zero_mul, zero_pow j.succ_ne_zero]
end aux_sym_4729.Z.aux_sym_360
