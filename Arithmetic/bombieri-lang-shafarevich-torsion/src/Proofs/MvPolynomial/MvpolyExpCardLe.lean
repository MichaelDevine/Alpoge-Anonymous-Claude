import Proofs.MvPolynomial.MvpolyAevalEval2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D aux_sym_10583.aux_sym_9015 Set
variable {N L W c₀ p₀ : ℕ}
theorem aux_le_lem_2576 {W G U H u x : ℝ} (w : 2 ≤ W) (g : 1 ≤ G) (aux_sym_4540 : 1 ≤ U) (h : U ≤ H) (x0 : 0 ≤ x) (aux_sym_9368 : x ≤ 2) (hu : u ≤ W * H) :
    x * U + G * (U + u) ≤ G * W ^ 3 * H := by
  have a : H ≤ W * H := le_mul_of_one_le_left (by linarith) (by linarith)
  have b : W * H ≤ G * (W * H) := le_mul_of_one_le_left (by linarith) g
  have c : G * (U + u) ≤ G * (W * H + W * H) := by gcongr; linarith
  have d : 4 * (G * (W * H)) ≤ W ^ 2 * (G * (W * H)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  nlinarith
theorem aux_lem_805 {R n : ℕ} (r : 2 ≤ R) (h : n ≤ R + 1) : (1 + 1 / (R : ℝ)) ^ n * (n + 1) ≤ 16 * R := by
  have r' : (2 : ℝ) ≤ R := by exact_mod_cast r
  have h' : (n : ℝ) ≤ R + 1 := by exact_mod_cast h
  have a : (1 + 1 / (R : ℝ)) ^ n ≤ Real.exp 1 ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast; linarith
  have b : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul (a.trans b) (show (n : ℝ) + 1 ≤ 2 * R by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
theorem aux_le_lem_614 (aux_sym_9439 : finrankDef_43) {E D θ} (μ : AuxNs4953 E p₀ D θ) (c ψ) (a b a' b' : Fin N → aux_sym_7787) :
    μ.aux_sym_246 c ψ a b' ≤ μ.aux_sym_246 c ψ a b + μ.aux_sym_246 c ψ a' b + μ.aux_sym_246 c ψ a' b' := by
  obtain ⟨d1, d2, -⟩ := aux_sym_9439 E p₀ D θ μ
  exact (d2 _ _ _).trans (add_le_add ((d2 _ _ _).trans (add_le_add le_rfl (d1 _ _).le)) le_rfl)
def aux_sym_6736 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (P : aux_sym_3505 N) (k : ℕ) (ξ η : Fin N → Ω) : Prop :=
  AuxNs292 ξ ∧ AuxNs292 η ∧ aux_sym_7508 (AuxNs6466 P k) (Sum.elim ξ η)
def aux_sym_1065 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (P : aux_sym_3505 N) (k : ℕ) (η η' : Fin N → Ω) : Prop := ∃ ξ, aux_sym_6736 P k ξ η ∧ aux_sym_6736 P k ξ η'
theorem aux_sym_338 (int : mvpolyAevalEvalDef_3) (hq : aux_sym_7776) (aux_sym_9439 : finrankDef_43) (aux_sym_3986 : auxDef_11769) (aux_sym_8430 : auxDef_13383) (N n₀ ρ σ : ℕ) (h_step_16186 : 1 ≤ ρ) : ∃ L k₁ k₂ : ℕ, n₀ ≤ L ∧
    ∀ W c₀ p₀ (w : AuxNs6111 N L W c₀ p₀) (J : Type) [Fintype J] (aux_sym_2291 : J → w.μ.X → aux_sym_7787) (ψ : J → _) (P₀ : aux_sym_3505 N) (T k : ℕ)
    (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω], N ≤ W → aux_sym_2788 w.f L W w.U → aux_sym_2788 w.f' L W w.U → c₀ ≤ σ → T ≤ W ^ ρ →
    aux_sym_774 (AuxNs6466 P₀ T) N → Fintype.card J ≤ W ^ σ → (∀ j, ∃ B, AuxNs790 w.E (W ^ σ) (ψ j) B ∧ B ≠ 0) →
    (∀ a b, w.Dg a b → ∀ j, w.μ.aux_sym_246 (aux_sym_2291 j) (ψ j) a b ≤ 0) → (∀ a b, (∃ b₀, w.Dg a b₀) → AuxNs149 w.f' 0 n₀ b →
      aux_decl_307 (aux_sym_1032 w.f' 0 b n₀) ≤ w.U + w.U → (∀ j, w.μ.aux_sym_246 (aux_sym_2291 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ)) → P₀ a b) →
    (∀ q : aux_sym_918 N, q ≠ 0 → q.totalDegree ≤ W ^ k₂ → ∃ a, (∃ b, w.Dg a b) ∧ eval a q ≠ 0) →
    (∀ ξ η : Fin N → Ω, aux_sym_6736 w.Dg k ξ η → AuxNs4233 ξ η (W ^ k₁) w.Dg) → ∀ n ≤ W ^ ρ, ∀ ξ h_step_565 η : Fin N → Ω, aux_sym_6736 w.Dg k ξ h_step_565 →
      aux_sym_3464 (aux_sym_1065 w.Dg k) n h_step_565 η → AuxNs292 η ∧ aux_sym_7508 (AuxNs6466 P₀ T) (Sum.elim ξ η) ∧ aux_sym_4509 ξ η (W ^ k₁) fun a b => (∃ b₀, w.Dg a b₀) →
        aux_decl_307 b ≤ w.U + w.U ∧ ∀ j, w.μ.aux_sym_246 (aux_sym_2291 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ) := by
  obtain ⟨c₃, aux_sym_3986⟩ := mvpoly_finrank_ne_zero_lem aux_sym_3986 N
  obtain ⟨h_step_17870, aux_sym_8430⟩ := aux_le_lem_6532 aux_sym_8430 N
  obtain ⟨c₆, path⟩ := aux_lem_553 int N
  obtain ⟨n', en⟩ : ∃ a, a = (σ + ρ + 2) * c₃ + n₀ := ⟨_, rfl⟩
  obtain ⟨c', aux_sym_4538⟩ : ∃ a, a = ρ + 4 + (ρ * h_step_17870 + 3) * 3 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ a, a = n' + (c' + 1) := ⟨_, rfl⟩
  obtain ⟨k₁, aux_sym_6527⟩ : ∃ a, a = 2 * L * h_step_17870 + 3 * L + 2 * n' * c₃ + σ + 3 := ⟨_, rfl⟩
  refine ⟨L, k₁, (k₁ + 3) * c₆, by omega, fun W c₀ p₀ w J _ aux_sym_2291 ψ P₀ T k Ω _ _ _ hN s s' hσ hT aux_sym_6589 cd aux_sym_8307 aux_sym_8928 bas gen r1 => ?_⟩
  haveI := w.fin
  have h := s.two
  have aux_sym_4540 := s.one
  have aux_sym_2416 : (2 : ℝ) ≤ W := by exact_mod_cast h
  have aux_sym_8429 : ∀ {t}, ρ ≤ t → AuxNs6552 (AuxNs6466 P₀ T) (W ^ t) := fun l _ p => p.1.trans (hT.trans (aux_sym_2354 h l))
  have hx : ∀ (a : Fin N → aux_sym_7787) (H : ℝ), w.U ≤ H → (∀ l, aux_decl_69 (a l) ≤ H) → aux_decl_307 a ≤ W * H := fun a H u l =>
    ((hq.2.1 N a).2.2 H l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by linarith))
  have aux_sym_9054 : ∀ {f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N}, aux_sym_2788 f L W w.U → ∀ a, AuxNs149 f 0 L a → aux_decl_307 (aux_sym_1032 f 0 a L) ≤ W * (W ^ c' * w.U) →
      aux_decl_307 (aux_sym_1032 f 0 a n') ≤ w.U + w.U := fun s a o e => s.aux_sym_9054 (c' + 1) (by omega) (o.le eL.ge) (by
        rw [← eL, pow_succ', mul_assoc]; linarith)
  have l' : 0 + n' ≤ L := by omega
  have aux_sym_10448 : ∀ {f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N}, aux_sym_2788 f L W w.U → ∀ a, AuxNs149 f 0 L a → aux_decl_307 (aux_sym_1032 f 0 a L) ≤ W * (W ^ c' * w.U) →
      aux_sym_10453 (aux_sym_333 f 0 n') (w.U + w.U) a := fun s a o e => s.aux_sym_10448 l' (o.le (by omega)) (aux_sym_9054 s a o e)
  have dl : ∀ a, (∃ b, w.Dg a b) → AuxNs149 w.f 0 L a ∧ aux_decl_307 (aux_sym_1032 w.f 0 a L) ≤ w.U := fun a ⟨b, d⟩ =>
    ⟨(w.dg a b d).1, ((w.dg a b d).2.2 L le_rfl).1⟩
  obtain ⟨x, ex⟩ : ∃ x : ℝ, x = 1 + 1 / (W ^ ρ : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, h_step_18751⟩ : ∃ x : ℝ, x = 1 / (W ^ (σ + ρ + 2) : ℕ) := ⟨_, rfl⟩
  obtain ⟨G, h_step_37178⟩ : ∃ x : ℝ, x = W ^ (ρ * h_step_17870) := ⟨_, rfl⟩
  have aux_sym_10825 : 1 ≤ G := h_step_37178 ▸ one_le_pow₀ (by linarith)
  have aux_sym_7689 : (2 : ℝ) ≤ (W ^ ρ : ℕ) := by exact_mod_cast aux_le_lem_6725 h h_step_16186
  have x1 : 1 ≤ x := ex ▸ le_add_of_nonneg_right (by positivity)
  have aux_sym_9368 : x ≤ 2 := by have := (div_le_one (by linarith)).2 (one_le_two.trans aux_sym_7689); linarith
  have δ0 : 0 ≤ δ := by rw [h_step_18751]; positivity
  have h_step_52365 : ∀ n ≤ W ^ ρ, 3 * n * δ + δ ≤ 1 / (W ^ σ : ℕ) := fun n hn => by
    have : 3 * n + 1 ≤ W ^ (ρ + 2) := by have := aux_le_lem_6725 h h_step_16186; rw [pow_add]; nlinarith [Nat.mul_le_mul h h]
    rw [← add_one_mul, h_step_18751, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast aux_sym_611 h this le_rfl (by omega)
  have n1 := fun H u => aux_le_lem_2576 (H := H) (u := u) aux_sym_2416 aux_sym_10825 aux_sym_4540 (x := x)
  have aux_sym_4884 : 1 ≤ G * W ^ 3 := one_le_mul_of_one_le_of_one_le aux_sym_10825 (one_le_pow₀ (by linarith))
  have aux_sym_6544 : ∀ n ≤ W ^ ρ + 1, x ^ n * (n + 1) * (G * W ^ 3 * (G * W ^ 3 * (G * W ^ 3 * w.U))) ≤ W ^ c' * w.U := fun n hn => by
    have : (2 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) aux_sym_2416 4
    refine (mul_le_mul_of_nonneg_right ((ex ▸ aux_lem_805 (aux_le_lem_6725 h h_step_16186) hn).trans (mul_le_mul_of_nonneg_right
      (show (16 : ℝ) ≤ W ^ 4 by linarith) (by positivity))) (by positivity)).trans_eq ?_
    rw [aux_sym_4538, h_step_37178]; push_cast; ring
  generalize G * W ^ 3 = Q at n1 aux_sym_4884 aux_sym_6544
  have u1 : w.U ≤ Q * w.U := le_mul_of_one_le_left (by linarith) aux_sym_4884
  have aux_sym_8753 : Q * w.U ≤ Q * (Q * w.U) := le_mul_of_one_le_left (by linarith) aux_sym_4884
  have aux_sym_10939 : Q * (Q * w.U) ≤ Q * (Q * (Q * w.U)) := le_mul_of_one_le_left (by linarith) aux_sym_4884
  have u4 : w.U ≤ W * w.U := le_mul_of_one_le_left (by linarith) (by linarith)
  have aux_sym_8594 : 0 ≤ x * w.U := by positivity
  have aux_sym_1186 := n1 _ _ (u1.trans aux_sym_8753) (by linarith) aux_sym_9368 le_rfl
  obtain ⟨H, H0, H1, H2⟩ : ∃ H : ℕ → ℝ, (∀ n, Q * (Q * (Q * w.U)) ≤ H n) ∧ (∀ n ≤ W ^ ρ + 1, H n ≤ W ^ c' * w.U) ∧
      ∀ n, x * H n + Q * (Q * (Q * w.U)) ≤ H (n + 1) := ⟨_, fun n => le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (by simp)), aux_sym_6544, fun n => by
      have := le_mul_of_one_le_left (show 0 ≤ Q * (Q * (Q * w.U)) by linarith) (one_le_pow₀ x1 (n := n + 1))
      push_cast; rw [pow_succ] at this ⊢; linarith⟩
  have h_step_45198 := (H0 0).trans (H1 0 (by omega))
  clear aux_sym_6544
  generalize (W : ℝ) ^ c' * w.U = M at aux_sym_9054 aux_sym_10448 H1 h_step_45198
  have h_step_16111 : W * (Q * (Q * w.U)) ≤ W * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_49931 : W * w.U ≤ W * (Q * (Q * w.U)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have aux_sym_5587 : ∀ n u, u ≤ W * (Q * (Q * w.U)) → x * H n + G * (w.U + u) ≤ H (n + 1) := fun n u hu => by
    linarith [H2 n, mul_le_mul_of_nonneg_left (add_le_add (le_refl w.U) hu) (zero_le_one.trans aux_sym_10825)]
  let aux_sym_3628 : ℝ → ℝ → aux_sym_3505 N := fun t β a b => (∃ b₀, w.Dg a b₀) ∧ AuxNs149 w.f' 0 L b ∧ (∀ l, aux_decl_69 (aux_sym_1032 w.f' 0 b L l) ≤ t) ∧
    ∀ j, w.μ.aux_sym_246 (aux_sym_2291 j) (ψ j) a b ≤ β
  have d := s.aux_le_lem_6814 l'
  have d' := aux_lem_31648 h d.2 (b := c₃) le_rfl
  have exs : ∀ (ξ η : Fin N → Ω) (t β : ℝ), w.U ≤ t → t ≤ M → β ≤ 1 / (W ^ σ : ℕ) → AuxNs292 ξ → AuxNs292 η → AuxNs4233 ξ η (W ^ k₁) (aux_sym_3628 t β) →
      aux_sym_7508 (AuxNs6466 P₀ T) (Sum.elim ξ η) ∧ aux_sym_4509 ξ η (W ^ k₁) fun a b => AuxNs149 w.f' 0 L b ∧
        (∀ l, aux_decl_69 (aux_sym_1032 w.f' 0 b L l) ≤ x * t + G * (w.U + aux_decl_307 (aux_sym_1032 w.f 0 a L))) ∧ (aux_decl_307 (aux_sym_1032 w.f 0 a L) ≤ W * M →
          (∀ l, aux_decl_69 (aux_sym_1032 w.f' 0 b L l) ≤ M) → ∀ j, w.μ.aux_sym_246 (aux_sym_2291 j) (ψ j) a b ≤ β + δ) := fun ξ η t β t1 t2 aux_sym_8407 i i' g => by
    have aux_sym_6682 : ∀ a b, aux_sym_3628 t β a b → aux_decl_307 (aux_sym_1032 w.f' 0 b L) ≤ W * M := fun a b p => hx _ M (t1.trans t2) fun l => (p.2.2.1 l).trans t2
    have o := (g.mono (fun a b p => bas a b p.1 (p.2.1.le (by omega)) (s'.aux_sym_5037 (by linarith) l' (p.2.1.le (by omega))
      (aux_sym_9054 s' b p.2.1 (aux_sym_6682 a b p)) (by omega)) fun j => (p.2.2.2 j).trans aux_sym_8407) (hT.trans (aux_sym_2354 h (by omega)))).on
    refine ⟨o, ((aux_sym_8430 _ _ _ L W L ρ w.U t Ω ξ η s s' (w.aux_eq_lem_13393 (by omega)) le_rfl h_step_16186 (by omega) (by linarith) (aux_sym_8429 le_rfl)
      (aux_sym_6589.aux_sym_1534 i o) i (aux_sym_6589.eq i i' o ▸ aux_lem_17425 _) (g.mono (fun a b p => ⟨(dl a p.1).1, p.2.1, (dl a p.1).2, p.2.2.1⟩)
        (aux_sym_2354 h (by omega)))).aux_decl_400 (aux_sym_3986 _ _ _ _ w.μ _ _ Ω ξ η (W ^ (σ + ρ + 2)) _ β J aux_sym_2291 ψ (aux_le_lem_6725 h (by omega))
      ((aux_lem_31648 h le_rfl (by omega)).trans d.1) (w.aux_eq_lem_13393 l') (w.finrank_fld_4.1.trans (Nat.le_self_pow (by omega) W)) (by linarith)
      (w.aux_sym_3777 h (by omega)) i (fun j => (aux_sym_8307 j).imp fun B ⟨⟨A, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩, n⟩ => ⟨⟨A, a1, a2,
        a3.trans (aux_sym_2354 h (by omega)), aux_sym_6438.trans (aux_sym_2354 h (by omega)), aux_sym_6135⟩, mt (algebraicIndependent_iff.1 i' B) n⟩)
      (g.mono (fun a b p => ⟨aux_sym_10448 s a (dl a p.1).1 (by linarith [(dl a p.1).2]), aux_sym_10448 s' b p.2.1 (aux_sym_6682 a b p), p.2.2.2⟩)
        (d'.trans (aux_sym_2354 h (by omega)))))).mono (fun a b ⟨p, q⟩ => ⟨p.2.1, by rw [ex, h_step_37178]; exact p.2.2, fun y z =>
          h_step_18751 ▸ q (aux_sym_10448 s a p.1 y) (aux_sym_10448 s' b p.2.1 (hx _ M (t1.trans t2) z))⟩) (aux_lem_19528 h le_rfl (aux_sym_611 h cd d' le_rfl) (by omega))⟩
  have aux_sym_6713 : ∀ (ξ η : Fin N → Ω) t β, w.U ≤ t → 0 ≤ β → aux_sym_6736 w.Dg k ξ η → AuxNs4233 ξ η (W ^ k₁) (aux_sym_3628 t β) := fun ξ η t β a b r =>
    (r1 ξ η r).mono (fun x y p => ⟨⟨y, p⟩, (w.dg _ _ p).2.1, fun l => ((hq.2.1 N _).2.1 l).trans
      (((w.dg _ _ p).2.2 L le_rfl).2.1.trans a), fun j => (aux_sym_8928 _ _ p j).trans b⟩) le_rfl
  have e0 := fun (ξ η : Fin N → Ω) (r : aux_sym_6736 w.Dg k ξ η) => exs ξ η w.U 0 le_rfl (by linarith) (by positivity) r.1 r.2.1
    (aux_sym_6713 ξ η _ _ le_rfl le_rfl r)
  have main : ∀ n ≤ W ^ ρ, ∀ ξ h_step_565 η : Fin N → Ω, aux_sym_6736 w.Dg k ξ h_step_565 → aux_sym_3464 (aux_sym_1065 w.Dg k) n h_step_565 η →
      AuxNs292 η ∧ AuxNs4233 ξ η (W ^ k₁) (aux_sym_3628 (H n) (3 * n * δ)) := fun n => by
    have base : ∀ n (ξ η : Fin N → Ω), aux_sym_6736 w.Dg k ξ η → AuxNs292 η ∧ AuxNs4233 ξ η (W ^ k₁) (aux_sym_3628 (H n) (3 * n * δ)) := fun n ξ η r =>
      ⟨r.2.1, aux_sym_6713 ξ η _ _ (by linarith [H0 n]) (by positivity) r⟩
    induction n with
    | zero => rintro - ξ η _ r rfl; exact base 0 ξ η r
    | succ n ih =>
      rintro hn ξ h_step_565 η r (rfl | ⟨η₁, ⟨aux_sym_444, r', r''⟩, p⟩)
      · exact base _ ξ h_step_565 r
      obtain ⟨i, g⟩ := ih (by omega) aux_sym_444 η₁ η r'' p
      obtain ⟨aux_sym_9003, s1⟩ := e0 ξ h_step_565 r
      obtain ⟨aux_sym_6212, s2⟩ := e0 aux_sym_444 h_step_565 r'
      obtain ⟨aux_sym_2337, aux_sym_7098⟩ := exs aux_sym_444 η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [h_step_52365 n (by omega)]) r'.1 i g
      have aux_sym_9858 := (aux_sym_8430 _ _ _ L W L ρ w.U w.U Ω h_step_565 aux_sym_444 s' s (w.aux_eq_lem_13393 (by omega)).symm le_rfl h_step_16186 (by omega) (by linarith)
        (by rintro _ ⟨q, hq, rfl⟩; exact (totalDegree_rename_le _ _).trans (aux_sym_8429 le_rfl q hq)) (aux_sym_6589.aux_sym_1534 r'.1 aux_sym_6212).swap r.2.1
        (aux_sym_6589.eq r'.1 r.2.1 aux_sym_6212 ▸ aux_lem_17425 _) ((r1 _ _ r').swap.mono (fun b a p => ⟨(w.dg _ _ p).2.1, (w.dg _ _ p).1,
          ((w.dg _ _ p).2.2 L le_rfl).2.1, fun l => ((hq.2.1 N _).2.1 l).trans (dl a ⟨b, p⟩).2⟩) (aux_sym_2354 h (by omega)))).swap
      rw [← ex, ← h_step_37178] at aux_sym_9858
      have aux_sym_2730 : W ^ k₁ ≤ W ^ (k₁ + 1) := aux_sym_2354 h (by omega)
      refine ⟨i, (path (W ^ (k₁ + 3)) (W ^ (k₁ + 1)) _ _ Ω ξ h_step_565 aux_sym_444 η _ _ _ _ (aux_le_lem_6725 h (by omega)) (aux_sym_8429 (by omega))
        ((add_assoc _ _ _).trans_le (aux_lem_19528 h (aux_lem_19528 h le_rfl le_rfl (c := k₁ + 2) (by omega))
          (aux_lem_19528 h le_rfl le_rfl (c := k₁ + 2) (by omega)) (by omega))) aux_sym_6589 r.1 r.2.1 r'.1 i aux_sym_9003 aux_sym_6212 aux_sym_2337
        (s1.mono (fun _ _ p => p) aux_sym_2730) ((s2.aux_decl_400 aux_sym_9858).mono (fun _ _ p => p) (aux_lem_19528 h le_rfl le_rfl (by omega)))
        (aux_sym_7098.mono (fun _ _ p => p) aux_sym_2730) fun q a b => gen q a (b.trans_eq (pow_mul _ _ _).symm)).mono
        (fun a b' ⟨D, b, a', p1, ⟨p2, aux_sym_2364⟩, aux_sym_838⟩ => ?_) le_rfl⟩
      have aux_sym_3129 := (dl a D).2
      have aux_sym_2778 := fun l => (p1.2.1 l).trans (n1 _ _ le_rfl (by linarith) aux_sym_9368 (aux_sym_3129.trans u4))
      have y2 := hx _ _ (u1.trans aux_sym_8753) fun l => (aux_sym_2364.2.2 l).trans (n1 _ _ u1 (by linarith) aux_sym_9368 (hx _ _ u1 aux_sym_2778))
      have h_step_28263 := fun l => (aux_sym_838.2.1 l).trans (aux_sym_5587 n _ y2)
      have aux_sym_9215 := fun l => (aux_sym_2778 l).trans (show _ ≤ M by linarith)
      refine ⟨D, aux_sym_838.1, h_step_28263, fun j => (aux_le_lem_614 aux_sym_9439 _ _ _ a b a' b').trans ?_⟩
      have := p1.2.2 (by linarith) aux_sym_9215 j
      have := p2.2.2 (by linarith) aux_sym_9215 j
      have := aux_sym_838.2.2 (by linarith) (fun l => (h_step_28263 l).trans (H1 _ (by omega))) j
      push_cast; linarith
  intro n hn ξ h_step_565 η r p
  obtain ⟨i, g⟩ := main n hn ξ h_step_565 η r p
  obtain ⟨o, t⟩ := exs ξ η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [h_step_52365 n hn]) r.1 i g
  refine ⟨i, o, t.mono (fun a b p D => ?_) le_rfl⟩
  have aux_sym_3129 := (dl a D).2
  have h_step_28263 := fun l => (p.2.1 l).trans ((aux_sym_5587 n _ (by linarith)).trans (H1 _ (by omega)))
  exact ⟨(aux_sym_10448 s' b p.1 (hx _ M (by linarith) h_step_28263)).2.1, fun j => (p.2.2 (by linarith) h_step_28263 j).trans (h_step_52365 n hn)⟩

end aux_sym_10004.K
