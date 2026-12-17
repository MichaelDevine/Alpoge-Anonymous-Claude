import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix61
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixExists3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F
open aux_sym_6671 aux_sym_4729.aux_sym_6412 MvPolynomial Filter

theorem complex_eval_iff_of_mvpoly_lem_3 (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (ch : AuxStruct23.auxDef_11976) (nu : AuxStruct23.AuxNs1720) (aux_sym_6886 : AuxStruct23.auxDef_11677) {D : AuxStruct54} {M k n c R : ℕ}
    {θ : aux_sym_3583 D.n ℝ → Fin n → ℂ} {ζ' : ℂ} (M0 : 0 < M) (bs : aux_sym_2962.AuxStruct50 M k θ) (c2 : 2 ≤ c) (aux_sym_1252 : n * n ≤ R) (aux_sym_1726 : k * 2 ≤ R)
    (al : aux_sym_1701 R ζ') (aux_sym_1009 : ∀ r (G : MvPolynomial (Fin r) ℂ), AuxNs30 c G → ∃ H : MvPolynomial (Option (Fin r)) ℤ, aux_sym_1601 R H ∧
      ∀ x, aeval (fun o => o.elim ζ' x) H = 0 ↔ eval x G = 0)
    (g2 : ∀ u, (∀ G, AuxNs30 c G → (∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0) →
      ∀ k (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous k → (∀ y ∈ D.X, eval (θ y) P = 0) → eval u P = 0) :
    ∃ (r : ℕ) (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ), AuxNs400 D.L D.y₀ θ' M R ζ' ∧ aux_sym_6157 D θ θ' ζ' 2 ∧ ∃ (ι : Type) (g : ι → Fin n → Fin r),
      (∀ p, Function.Injective (g p)) ∧ ∀ y ∈ D.X, ∀ P, (∀ s : ℂ, eval (s • θ y) P = 0) ↔
        ∀ p, ∀ x ∈ aux_decl_194 D.L D.y₀ θ' {y}, eval x (rename (g p) P) = 0 := by
  classical
  have le : D.aux_sym_5807 M ≤ D.aux_sym_5807 1 := fun _ u => AuxStruct23.aux_mem_lem_1826 lv (AuxStruct23.aux_decl_416 lv u)
  obtain ⟨d, d0, aux_sym_3501, up, aux_sym_9054⟩ := AuxStruct23.aux_sym_6412.aux_sym_7086 lv fr ho le
  obtain ⟨⟨𝒯, b, one⟩, aux_sym_5270, aux_sym_1305, -, full⟩ := bs
  obtain ⟨m, hm⟩ : ∃ m : {t : Fin n // {t} ∈ 𝒯} → MvPolynomial (Fin n) ℂ, ∀ p, m p = X p.1 := ⟨_, fun _ => rfl⟩
  have aux_sym_4537 : ∀ y ∈ D.X, ∃ p, eval (θ y) (m p) ≠ 0 := fun y u => by
    obtain ⟨T, a, z⟩ := b.model.aux_sym_4076 y u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa [hm] using z⟩
  have mp : ∀ p, (m p).IsHomogeneous 1 ∧ (∀ K, m p ∈ aux_sym_9773 (Fin n) K) ∧
      (∃ Q, ∀ u, eval u (m p) = (∏ i ∈ {p.1}, u i) * eval u Q) ∧ ∀ u, eval u (m p) ≠ 0 → u ≠ 0 := fun p => by
    rw [hm]
    exact ⟨isHomogeneous_X _ _, fun _ => aux_mem_lem_548 _, ⟨1, by simp⟩, fun u h z => h (by simp [z])⟩
  obtain ⟨r, aux_sym_8663, ⟨e⟩⟩ : ∃ r ≤ R, Nonempty (Fin r ≃ {t : Fin n // {t} ∈ 𝒯} × Fin n) := ⟨_, (Fintype.card_prod _ _).le.trans
    ((Nat.mul_le_mul ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) (Fintype.card_fin n).le).trans aux_sym_1252),
    ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → MvPolynomial (Fin n) ℂ, ∀ s, μ s = m (e s).1 * X (e s).2 := ⟨_, fun _ => rfl⟩
  have h_step_42990 : ∀ s, (μ s).IsHomogeneous 2 := fun s => by rw [hμ]; exact (mp _).1.mul (isHomogeneous_X _ _)
  have h_step_6225 : ∀ K s, μ s ∈ aux_sym_9773 (Fin n) K := fun K s => by rw [hμ]; exact mul_mem ((mp _).2.1 K) (aux_mem_lem_548 _)
  obtain ⟨g, hg⟩ : ∃ g : {t : Fin n // {t} ∈ 𝒯} → Fin n → Fin r, ∀ p i, e (g p i) = (p, i) := ⟨fun p i => e.symm (p, i), fun _ _ => e.apply_symm_apply _⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : aux_sym_3583 D.n ℝ → Fin r → ℂ, ∀ y s, Θ y s = eval (θ y) (μ s) := ⟨_, fun _ _ => rfl⟩
  have res : ∀ y (t : ℂ) p, (t • Θ y) ∘ g p = (t * eval (θ y) (m p)) • θ y := fun y t p => funext fun i => by
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, hΘ, hμ, hg, map_mul, eval_X, mul_assoc]
  have aux_sym_9758 : ∀ y (t : ℂ) p {j} {P : MvPolynomial (Fin n) ℂ}, P.IsHomogeneous j →
      eval (t • Θ y) (rename (g p) P) = (t * eval (θ y) (m p)) ^ j * eval (θ y) P := fun y t p j P h => by
    rw [eval_rename, res, aux_sym_2832.aux_lem_5346 h]
  have aux_sym_2926 : ∀ y P, eval (θ y) (bind₁ μ P) = eval (Θ y) P := fun y P =>
    (aux_sym_2832.eval_eq_lem_132 _ _ _).trans (congrArg (eval · P) (funext fun s => (hΘ y s).symm))
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p, eval (t • Θ y) (rename (g p) (m p)) ≠ 0 := fun y u t t0 => (aux_sym_4537 y u).imp fun p n =>
    (aux_sym_9758 y t p (mp p).1).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero t0 n)) n)
  have : ∀ s, ∃ f, AuxNs2025 D.L D.y₀ (D.aux_sym_5807 M) (k * 2) f ∧
      ∀ y F, AuxNs564 D.L D.y₀ y F → f F = Θ y s / d F ^ (k * 2) := fun s => by
    have aux_sym_4243 : D.AuxStruct153 M (k * 2) (Θ · s) := by
      simp only [hΘ]
      exact ⟨AuxStruct23.mvpoly_eval_mem_of_complex_lem_3 b.aux_sym_5811 _, fun γ u y v => (congrArg (eval · (μ s)) (funext fun i => (aux_sym_1305 i).2 γ u y v)).trans
        ((aux_sym_2832.aux_lem_5346 (h_step_42990 s) _ (θ y)).trans (congrArg (· * _) (pow_mul _ _ _).symm))⟩
    obtain ⟨Q, hQ⟩ := (mp (e s).1).2.2.1
    exact aux_sym_9054 _ _ aux_sym_4243.1.1 aux_sym_4243.2 (AuxStruct23.aux_sym_6412.aux_sym_554 lv ch nu M0 b (e s).1.2 (AuxStruct23.mvpoly_eval_mem_of_complex_lem_3 b.aux_sym_5811 (Q * X (e s).2)).2 aux_sym_4243.2 fun y => by
      simp only [hΘ, hμ, map_mul, hQ, mul_assoc])
  choose θ' f1 f2 using this
  have aux_sym_6643 := fun y F h => pow_ne_zero (k * 2) (d0 y F h)
  have aux_sym_2616 : ∀ y F, AuxNs564 D.L D.y₀ y F → (θ' · F) = (d F ^ (k * 2))⁻¹ • Θ y := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ aux_decl_194 D.L D.y₀ θ' W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Θ y := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (aux_sym_6643 y F h)), by rw [mul_smul, ← aux_sym_2616 y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (aux_sym_3501 y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (aux_sym_6643 y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (aux_sym_6643 y F h)]; rfl⟩⟩
  have c1 : ∀ J ∈ D.X, ∀ P, (∀ x ∈ aux_decl_194 D.L D.y₀ θ' {J}, eval x P = 0) ↔ ∀ t : ℂ, t ≠ 0 → eval (t • Θ J) P = 0 := fun J u P =>
    ⟨fun h t t0 => h _ ((cn _ _).2 ⟨J, rfl, u, t, t0, rfl⟩), fun h x hx => by
      obtain ⟨_, rfl, -, t, t0, rfl⟩ := (cn _ _).1 hx
      exact h t t0⟩
  have gi : ∀ p, Function.Injective (g p) := fun p i j h => (Prod.ext_iff.1 ((hg p i).symm.trans ((congrArg e h).trans (hg p j)))).2
  choose H2 r2 h2 using fun p => aux_sym_1009 _ (rename (g p) (m p)) (by rw [hm, rename_X]; exact aux_sym_10128 (one_le_two.trans c2) _)
  refine ⟨r, θ', ⟨aux_sym_8663, ⟨_, mul_pos aux_sym_5270 two_pos, aux_sym_1726, f1, fun j f hf x hx => ?_⟩, fun h => ?_, fun J a J' a' h => ?_, aux_sym_8209 al,
    {H | aux_sym_1601 R H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ' (t • Θ y)) H = 0}, Set.range H2, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun K _ δ V => ⟨?_, ?_⟩, _, g, gi, fun y u P => ⟨fun h p => (c1 y u _).2 fun t _ => by
      rw [eval_rename, res, h], fun h => eval_eq_zero_of_mvpoly_complex_lem_9 fun s s0 => (aux_sym_4537 y u).elim fun p q => by
        have := (c1 y u _).1 (h p) _ (div_ne_zero s0 q)
        rwa [eval_rename, res, div_mul_cancel₀ _ q] at this⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨p, n⟩ := nz y u t t0
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨P, h, aux_sym_2418⟩ := full (1 * j + j) φ ⟨(aux_sym_6886 D _ le).1 ⟨_, a⟩, by
      rw [show k * (1 * j + j) = k * 2 * j by ring]; exact a.2.1⟩
    refine ⟨1 * j, rename (g p) P, rename (g p) (m p) ^ j, h.rename_isHomogeneous, (mp p).1.rename_isHomogeneous.pow j,
      by rw [map_pow]; exact pow_ne_zero _ n, fun J F hF => ?_⟩
    rw [aux_sym_2616 J F hF, map_pow, aux_sym_9758 _ _ _ h, aux_sym_9758 _ _ _ (mp p).1, ← aux_sym_2418 J hF.1, ← c J F hF, pow_mul (d F) (k * 2) j]
    have w := aux_sym_6643 J F hF
    generalize d F ^ (k * 2) = v at w ⊢
    generalize eval (θ J) (m p) = a
    obtain ⟨b, rfl⟩ : ∃ b, a = v * b := ⟨_, (mul_inv_cancel_left₀ w a).symm⟩
    rw [inv_mul_cancel_left₀ w]
    ring
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, n⟩ := nz y u t t0
    rw [eval_rename, ← e0] at n
    exact (mp p).2.2.2 _ n rfl
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    obtain ⟨p, n⟩ := aux_sym_4537 J' a'
    have q := (res J' 1 p).symm.trans ((congrArg (· ∘ g p) e1).trans (res J t p))
    rw [one_mul] at q
    exact (b.sep J a J' a').1 ⟨_, mul_ne_zero (inv_ne_zero n) (left_ne_zero_of_smul
      (q.symm.trans_ne (smul_ne_zero n (b.model.ne J' a')))), by rw [mul_smul, ← q, inv_smul_smul₀ n]⟩
  · rintro _ (h | ⟨i, rfl⟩)
    exacts [h.1, r2 i]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, rfl⟩, (h2 p _).not.2 n⟩⟩
  · rintro ⟨h, _, ⟨p, rfl⟩, n⟩
    replace n : eval (x ∘ g p) (m p) ≠ 0 := (eval_rename _ _ _).symm.trans_ne ((h2 p _).not.1 n)
    replace h : ∀ G, AuxNs30 c G → (∀ y ∈ D.X, ∀ t : ℂ, eval (t • Θ y) G = 0) → eval x G = 0 := fun G a v =>
      let ⟨H, s, e⟩ := aux_sym_1009 _ G a
      (e x).1 (h H ⟨s, fun y u t _ => (e _).2 (v y u t)⟩)
    obtain ⟨Q, hQ⟩ := (mp p).2.2.1
    obtain ⟨y, u, l, aux_sym_7933, el⟩ := b.model.image (x ∘ g p) ((mp p).2.2.2 _ n) ⟨_, p.2, left_ne_zero_of_mul ((hQ _).symm.trans_ne n)⟩
      (g2 _ fun G a v => (eval_rename _ _ _).symm.trans (h _ (aux_lem_27216 (one_le_two.trans c2) (gi p) a) fun y u t => by
        rw [eval_rename, res]; exact eval_eq_zero_of_mvpoly_complex_lem_9 (v y u) _))
    refine ⟨y, u, u, _, div_ne_zero (pow_ne_zero 2 aux_sym_7933) n, funext fun s => ?_⟩
    have : eval x (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0 := h _
      (by simp only [hμ, hm, map_mul, rename_X]; exact mvpoly_lem_288 c2 _ _ _ _) fun y u t => by
        rw [map_sub, map_mul, eval_X, aux_sym_9758 _ _ _ (mp p).1, aux_sym_9758 _ _ _ (h_step_42990 s), ← hΘ, Pi.smul_apply, smul_eq_mul]
        ring
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, this, el, aux_sym_2832.aux_lem_5346 (h_step_42990 s), hΘ]
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, Q = bind₁ μ (homogeneousComponent n P)}, ?_, Set.ext fun J => and_congr_right fun u =>
      ⟨fun w => ?_, fun w P a => (c1 J u P).2 ((aux_sym_215 P _).2 fun n l => (aux_sym_2926 J _).symm.trans (w _ ⟨P, a, n, l, rfl⟩))⟩⟩ <;>
      rintro _ ⟨P, a, n, l, rfl⟩
    · exact ⟨⟨_, Nat.mul_le_mul_left _ (l.trans (Nat.cast_le.1 (h P a).1)), (homogeneousComponent_isHomogeneous n P).aeval _ h_step_42990⟩,
        aux_iff_lem_728.1 (of_mvpoly_lem_41 (aux_mem_lem_1587 n (aux_iff_lem_728.2 (h P a).2)) (h_step_6225 K))⟩
    · exact (aux_sym_2926 J _).trans ((aux_sym_215 P _).1 ((c1 J u P).1 (w P a)) n l)
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ p, Q = rename (g p) P}, ?_, Set.ext fun J => and_congr_right fun u => ⟨fun w => ?_, fun w P a => ?_⟩⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, l, v⟩, o⟩ := h P a
      exact ⟨Nat.cast_le.2 (v.rename_isHomogeneous.totalDegree_le.trans (l.trans (Nat.le_mul_of_pos_left δ two_pos))),
        aux_iff_lem_728.1 (aux_lem_13773 _ (aux_iff_lem_728.2 o))⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      exact (c1 J u _).2 fun t _ => (aux_sym_9758 _ _ _ v).trans (mul_eq_zero_of_right _ (w P a))
    · obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      obtain ⟨p, q⟩ := aux_sym_4537 J u
      exact (mul_eq_zero.1 ((aux_sym_9758 J 1 p v).symm.trans ((c1 J u _).1 (w _ ⟨P, a, p, rfl⟩) 1 one_ne_zero))).resolve_left
        (pow_ne_zero _ (mul_ne_zero one_ne_zero q))

attribute [local irreducible] A
theorem of_complex_lem_294 (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (ch : AuxStruct23.auxDef_11976) (nu : AuxStruct23.AuxNs1720) (aux_sym_6886 : AuxStruct23.auxDef_11677) (aux_sym_1298 : K.ringHomComplexNormDef) (fl : K.auxDef_9620)
    (aux_sym_6979 : K.auxDef_4762 ℂ) (aux_sym_407 : K.auxDef_9569) (F : ℕ → ℕ) (g : aux_decl_957 F) : aux_sym_4729.Q.auxDef_13442 (aux_sym_8270 F) := fun D C M R sd aux_sym_6833 l => by
  obtain ⟨S, nm, rfl, -⟩ := aux_sym_6833.aux_sym_376 aux_sym_6833
  obtain ⟨r1, ⟨k, aux_sym_5336, bs⟩, -, aux_sym_7014, -⟩ := nm.nm D M R sd l
  have d := aux_sym_5732 nm sd l
  have f := g.aux_sym_1305 R
  have B : aux_sym_6058 (F R) := le_trans (AuxNs4961.aux_sym_7269 (j := 9) sd.1) (g.le R)
  have N : A (15 + 1) (F R) ≤ aux_sym_8270 F R := AuxNs4961.aux_le_lem_6760 g.toAuxStruct114 (by decide)
  generalize aux_sym_849 R = b₀ at d f r1 aux_sym_5336 aux_sym_7014
  generalize aux_sym_8270 F R = R' at N ⊢
  generalize F R = b at f B N
  replace r1 := r1.trans f
  obtain ⟨-, -, ζ', a1, -, a2, a3, -⟩ := fl (A 11 b) {z | aux_sym_1701 (A 11 b) z} (AuxNs4961.aux_sym_7269 B) fun _ h => h
  have e : A 1 (A 11 b) ≤ A 14 b := AuxNs4961.aux_eq_lem_6854.le.trans (AuxNs4961.aux_le_lem_8047 (by decide))
  obtain ⟨r, θ', h, t, ι, p, i, w⟩ := complex_eval_iff_of_mvpoly_lem_3 lv fr ho ch nu aux_sym_6886 l.1 bs (AuxNs4961.aux_sym_2745 (j := 11) B (by decide)) ((AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 r1) (AuxNs4961.aux_sym_151 r1)).trans N)
    ((AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 (aux_sym_5336.trans f)) (AuxNs4961.aux_sym_2745 B (by decide))).trans N) (aux_lem_7231 a1 ((AuxNs4961.up e).trans N))
    (fun _ _ => aux_sym_1009 aux_sym_1298 a3 ((AuxNs4961.ad B (AuxNs4961.up e) (AuxNs4961.aux_le_lem_8047 (by decide))).trans N) ((AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_3081 B e) (AuxNs4961.up e)).trans N))
    (aux_sym_5444 aux_sym_6979 aux_sym_407 B f r1 d)
  refine ⟨_, (AuxNs4961.aux_sym_2745 B (by decide)).trans N, r, θ', ζ', a2.ge (IntermediateField.subset_adjoin _ _ (aux_lem_7231 aux_sym_7014 (AuxNs4961.aux_sym_151 f))), h, t, ?_⟩
  rintro c _ B ⟨𝒢, g1, rfl⟩
  obtain ⟨-, -, η, a1, -, -, a3, -⟩ := fl c {z | aux_sym_1701 c z} B fun _ h => h
  have e : A 1 c ≤ A 1 c := le_rfl
  choose H h1 h2 using fun q : 𝒢 × ι => aux_sym_1009 aux_sym_1298 a3 (R := A 9 c) (AuxNs4961.up (AuxNs4961.ad B e (AuxNs4961.aux_sym_151 le_rfl))) (AuxNs4961.up (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_3081 B e) (AuxNs4961.up e)))
    (aux_lem_27216 (le_trans (by decide) B) (i q.2) (g1 _ q.1.2))
  refine ⟨η, aux_sym_8209 (aux_lem_7231 a1 (AuxNs4961.up e)), Set.range H, Set.forall_mem_range.2 h1, Set.ext fun y => and_congr_right fun u => ?_⟩
  simp only [Set.forall_mem_range, h2, w y u, Prod.forall, Subtype.forall]
end aux_sym_4729.F
