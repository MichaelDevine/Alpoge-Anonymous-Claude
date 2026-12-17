import Proofs.Derivation.DerivationMvpolySubmoduleEq3
import Proofs.MvPolynomial.MvpolyRingHomComplex15
import Proofs.MvPolynomial.MvpolySubgroupComplexExists
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe10

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6415.AuxNs2754
open aux_sym_6671 MvPolynomial AuxNs6332 aux_sym_4729.aux_sym_6412 aux_sym_4729.K AuxNs4961 Q.H
open AuxNs6211.AuxNs2935 (eq_of_ring_hom_complex_lem_30 aux_decl_338)

theorem mvpoly_le_of_complex_lem_12 {σ τ : Type} {R : ℕ} {P : σ → MvPolynomial τ ℂ} (h : ∀ i, (P i).totalDegree ≤ R) (H : MvPolynomial σ ℂ) :
    (bind₁ P H).totalDegree ≤ R * H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d m => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))) ?_)
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree m)
theorem aux_sym_4428 (x : ℕ) : A 9 (aux_sym_10288 x) ≤ aux_sym_10288 (x + 1) := by
  have : ∀ j m y, ack m (y + j) ≤ ack (m + j) y := fun j => j.rec (fun _ _ => le_rfl) fun j i m y =>
    (ack_succ_right_le_ack_succ_left m (y + j)).trans ((i _ y).trans_eq (by rw [Nat.add_right_comm, Nat.add_assoc m j]))
  exact (J.aux_le_lem_4610 6 9 _).trans ((this 9 7 _).trans ((ack_mono_left _ (by decide)).trans_eq (ack_succ_succ 19 (x + 9)).symm))
theorem aux_sym_130 {x y : ℕ} (h : x < y) : aux_sym_10288 x + 1 ≤ aux_sym_10288 y := ack_strictMono_right 20 (Nat.add_lt_add_right h 9)
attribute [local irreducible] A aux_sym_10288
variable (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : B.aux_sym_7322) (n1 : aux_sym_9078.F.aux_sym_10678)
include lv fr ho
theorem aux_decl_292 {D : AuxStruct54} {r k : ℕ} {θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {Γ} (le : Γ ≤ D.aux_sym_5807 1) (h : ∀ i, AuxNs2025 D.L D.y₀ Γ k (θ i)) :
    ∃ φ, ∀ y ∈ D.X, aux_decl_194 D.L D.y₀ θ {y} = AuxNs6332.aux_sym_10149 {y} φ := by
  obtain ⟨d, d0, aux_sym_3501, up', -⟩ := AuxStruct23.aux_sym_6412.aux_sym_7086 lv fr ho le
  choose φ _ p2 using fun i => up' _ _ (h i)
  have aux_sym_6643 := fun y F h => pow_ne_zero k (d0 y F h)
  have aux_sym_2616 : ∀ y F, AuxNs564 D.L D.y₀ y F → (φ · y) = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  refine ⟨fun y i => φ i y, fun y u => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, rfl, F, h, s, s0, e⟩
    exact ⟨_, rfl, _, div_ne_zero s0 (aux_sym_6643 _ F h), by beta_reduce; rw [aux_sym_2616 _ F h, smul_smul, div_mul_cancel₀ _ (aux_sym_6643 _ F h)]; exact e⟩
  · rintro ⟨_, rfl, s, s0, e⟩
    exact (aux_sym_3501 _ u).elim fun F h => ⟨_, rfl, F, h, _, mul_ne_zero s0 (aux_sym_6643 _ F h), by beta_reduce at e; rw [e, aux_sym_2616 _ F h, smul_smul]; rfl⟩
include aux_sym_4243 aux_sym_1793 n1
theorem fin : auxDef_5734 := fun aux_sym_1945 aux_sym_8248 aux_sym_2767 n L J M s m sl M0 aux_sym_7414 l Γ aux_sym_9982 r' Θ h_step_10285 m₀ => by
  obtain ⟨R, aux_sym_6736, k, B, r, θ, ζ, 𝒬, aux_sym_9945, aux_sym_1403, aux_sym_1323, aux_sym_1492⟩ := aux_sym_8248 n L J M s m sl M0 aux_sym_7414 l Γ aux_sym_9982 r' Θ h_step_10285 m₀
  obtain ⟨aux_sym_3452, el⟩ := aux_sym_2767 n L J M R m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 aux_sym_7414 (l.trans k) r θ ζ aux_sym_1403
  have m1 : aux_sym_5807 L J M ≤ aux_sym_5807 L J 1 := fun _ u => AuxStruct23.aux_mem_lem_1826 (D := ⟨n, L, J, m⟩) lv (AuxStruct23.aux_decl_416 (M := M) lv u)
  obtain ⟨φ, c1⟩ := aux_sym_1403.form.elim fun _ u => aux_decl_292 (D := ⟨n, L, J, m⟩) lv fr ho m1 u.2.2.1
  obtain ⟨Z, c2⟩ := aux_sym_9945.form.elim fun _ u => aux_decl_292 (D := ⟨n, L, J, m⟩) lv fr ho (inf_le_right.trans m1) u.2.2.1
  have aux_sym_7014 : ∀ y ∈ aux_sym_94 L J, Z y ∈ aux_decl_194 L J Θ {y} := fun y u => (c2 y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
  have aux_sym_4257 : ∀ y ∈ aux_sym_94 L J, ∀ x ∈ aux_decl_194 L J Θ {y}, ∀ P ∈ 𝒬, ∃ t : ℂ, AuxNs283 P x = t • φ y := fun y u x w P p =>
    ((aux_sym_1492 y u x w).1 P p).elim (fun e => ⟨0, e.trans (zero_smul _ _).symm⟩) fun e => by
      obtain ⟨_, rfl, t, -, e⟩ := (c1 y u).le e
      exact ⟨t, e⟩
  have hc : ∀ j (G : MvPolynomial (Fin r) ℂ), (homogeneousComponent j G).IsHomogeneous j := homogeneousComponent_isHomogeneous
  have im : ∀ y ∈ aux_sym_94 L J, ∀ G, (∀ x ∈ aux_decl_194 L J θ {y}, eval x G = 0) ↔
      ∀ P ∈ 𝒬, ∀ j ≤ G.totalDegree, ∀ x ∈ aux_decl_194 L J Θ {y}, eval (AuxNs283 P x) (homogeneousComponent j G) = 0 := fun y u G => by
    refine ⟨fun h P p j o x w => (aux_sym_4257 y u x w P p).elim fun t e => ?_, fun h x w => ?_⟩
    · rw [e, aux_sym_2832.aux_lem_5346 (hc j G), (aux_sym_215 G _).1 (fun s z => h _ ((c1 y u).ge ⟨y, rfl, s, z, rfl⟩)) j o, mul_zero]
    obtain ⟨P, p, a⟩ := (aux_sym_1492 y u _ (aux_sym_7014 y u)).2
    obtain ⟨t, e⟩ := aux_sym_4257 y u _ (aux_sym_7014 y u) P p
    obtain ⟨_, rfl, s, z, rfl⟩ := (c1 y u).le w
    refine (aux_sym_215 G _).2 (fun j o => ?_) s z
    have := h P p j o _ (aux_sym_7014 _ u)
    rw [e, aux_sym_2832.aux_lem_5346 (hc j G)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (e ▸ a)))
  have aux_sym_3031 : MvpolyComplexCardStruct2 L J Θ (Γ ⊓ aux_sym_5807 L J M) (aux_sym_10288 s) ζ := ⟨aux_sym_9945.card.trans aux_sym_6736.le, aux_sym_9945.form.imp fun _ u => ⟨u.1, u.2.1.trans aux_sym_6736.le, u.2.2⟩, aux_sym_9945.ne,
    aux_sym_9945.sep, aux_sym_9945.alg.imp fun _ u => ⟨u.1, aux_lem_3444 u.2.1 aux_sym_6736.le, u.2.2⟩, aux_sym_9945.eqn.imp fun _ => Exists.imp fun _ u => ⟨fun P p => aux_lem_3444 (u.1 P p) aux_sym_6736.le, u.2⟩⟩
  suffices h : _ ∧ _ from ⟨ζ, aux_sym_3031, h.1, h.2, aux_lem_15866 (D := ⟨n, L, J, m⟩) lv fr ho aux_sym_4243 aux_sym_1793 n1 aux_sym_1945 sl.1 M0 aux_sym_9982 aux_sym_3031 h.1 h.2⟩
  have aux_sym_3389 : 65536 ≤ R := B
  refine ⟨fun V c => ⟨aux_sym_1945 n L J r' Θ _ _ ζ Γ V aux_sym_9945 inf_le_left c, fun δ d e K e0 f z aux_sym_3549 => ?_⟩, fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have aux_sym_2730 := fun P p i d => IntermediateField.adjoin_simple_le_iff.2 z ((aux_sym_1323 P p i).2 d)
    have aux_sym_3836 : aux_sym_280 L J θ (Γ ⊓ aux_sym_5807 L J M) Θ K R := ⟨aux_sym_9945.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, aux_sym_9945.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := aux_sym_9945.eqn
      have w := fun P x => aux_decl_338 (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := aux_sym_7014 y u
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ aux_decl_194 L J Θ (aux_sym_94 L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ AuxNs6332.aux_sym_10149 {y'} Z := (c2 y' u').le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      obtain ⟨P, p, o⟩ := (aux_sym_1492 y u _ (aux_sym_7014 y u)).2
      obtain ⟨a, e1⟩ := aux_sym_4257 y u _ (aux_sym_7014 y u) P p
      obtain ⟨b, e2⟩ := aux_sym_4257 y' u' _ ⟨y', rfl, b'⟩ P p
      have aux_sym_7858 : AuxNs283 P (σ ∘ Z y) = σ ∘ AuxNs283 P (Z y) := funext fun i => by
        have : MvPolynomial.map σ.toRingHom (P i) = P i := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (fx _ (aux_sym_2730 P p i d))
        exact (congrArg (eval (σ ∘ Z y)) this.symm).trans ((eval_map _ _ _).trans (eval₂_comp σ.toRingHom (Z y) (P i)).symm)
      have a0 := (map_ne_zero σ).2 (left_ne_zero_of_smul (e1 ▸ o))
      have aux_sym_3389 : b ≠ 0 := fun v => o (_root_.funext fun i => σ.injective ((congrFun (aux_sym_7858.symm.trans e2) i).trans (by simp [v])))
      refine ⟨_, u', (congrArg _ (c1 _ u)).trans ((eq_of_ring_hom_complex_lem_30 σ (div_ne_zero aux_sym_3389 a0) (_root_.funext fun i => ?_)).trans (c1 _ u').symm),
        (congrArg _ (c2 _ u)).trans ((eq_of_ring_hom_complex_lem_30 σ t0 e).trans (c2 _ u').symm)⟩
      have := congrFun (aux_sym_7858.symm.trans e2) i
      rw [e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]
      exact (map_mul σ _ _).symm.trans this⟩
    obtain ⟨a1, a2, a3⟩ := AuxNs6148.AuxNs2935.aux_lem_19794 aux_sym_3452 (lt_of_lt_of_le (by omega) (aux_le_lem_151 R)) (aux_sym_3824.mono aux_sym_6736.le) Γ
      ⟨aux_sym_9982.1, aux_sym_9982.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z aux_sym_3836 aux_sym_3549
    have aux_sym_9003 : ∀ e, (R : ℝ) * aux_sym_1797 n (aux_sym_10288 R) δ e ≤ aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s)) δ e := fun e => by
      exact_mod_cast AuxNs6148.AuxNs2935.aux_le_lem_9793 n δ e (aux_le_lem_151 R) le_rfl (aux_sym_130 aux_sym_6736)
    have aux_sym_6212 : ∀ e, (aux_sym_1797 n (aux_sym_10288 R) δ e : ℝ) ≤ aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s)) δ e := fun e =>
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))).trans (aux_sym_9003 e)
    have d0 := Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right (aux_sym_6212 e) d0), fun W o => ⟨?_, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q =>
      ⟨fun x m i => (q.1 x m i).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d.cast_nonneg) (mul_le_mul_of_nonneg_right (aux_sym_6212 1) d.cast_nonneg) _), q.2⟩⟩⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨{H | ∃ G ∈ 𝒢, ∃ P ∈ 𝒬, ∃ j ≤ G.totalDegree, H = bind₁ P (homogeneousComponent j G)}, ?_, g2.trans (Set.ext fun y =>
      and_congr_right fun u => ⟨fun h => ?_, fun h G g => (im y u G).2 fun P p j o x w =>
        (aux_sym_2832.eval_eq_lem_132 _ _ _).symm.trans (h _ ⟨G, g, P, p, j, o, rfl⟩ x w)⟩)⟩, c⟩ <;> rintro _ ⟨G, g, P, p, j, o, rfl⟩
    · refine ⟨(Nat.cast_le.2 ((mvpoly_le_of_complex_lem_12 (fun i => (aux_sym_1323 P p i).1.1) _).trans (Nat.mul_le_mul_left _ ((hc j G).totalDegree_le.trans o)))).trans ?_,
        aux_iff_lem_728.1 (of_mvpoly_lem_41 (aux_mem_lem_1587 j (aux_iff_lem_728.2 (g1 G g).2)) fun i => aux_iff_lem_728.2 (aux_sym_2730 P p i))⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (g1 G g).1 R.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (aux_sym_9003 e) d0))
    · exact fun x w => (aux_sym_2832.eval_eq_lem_132 _ _ _).trans ((im y u G).1 (h G g) P p j o x w)
  obtain ⟨η, ⟨P₀, p⟩, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  have E : A 9 (aux_sym_10288 (ω + R)) ≤ aux_sym_10288 (ω + aux_sym_10288 s) := (aux_sym_4428 _).trans (aux_sym_3824.mono (by omega))
  have aux_sym_5720 : R ≤ aux_sym_10288 (ω + R) := le_add_self.trans (aux_le_lem_151 _)
  beta_reduce at p x ⊢
  generalize aux_sym_10288 (ω + R) = N, aux_sym_10288 (ω + aux_sym_10288 s) = E' at E aux_sym_5720 p x ⊢
  have BN : aux_sym_6058 N := B.trans aux_sym_5720
  have B' := aux_sym_7269 (j := 4) BN
  obtain ⟨-, -, ξ, a1, -, -, a3, -⟩ := AuxNs366.aux_sym_4696 _ {z | aux_sym_1701 (A 4 N) z} B' fun _ h => h
  have e : A 1 (A 4 N) ≤ A 1 (A 4 N) := le_rfl
  have e' : A 5 (A 4 N) ≤ E' := aux_eq_lem_6854.le.trans E
  refine ⟨ξ, aux_sym_8209 (AuxNs924.aux_sym_8505 a1 ((AuxNs4961.up e).trans e')), {H | aux_sym_1601 E' H ∧ ∀ v ∈ aux_sym_1032 (aux_sym_5807 L J M) S, ∀ x ∈ aux_decl_194 L J Θ {v},
    aeval (fun o => o.elim ξ x) H = 0}, fun _ => And.left, Set.ext fun v => ⟨fun h => ⟨(y.le h).1, fun H g => g.2 v h⟩, fun h =>
      y.ge ⟨h.1, fun G g => ?_⟩⟩⟩
  obtain ⟨G', g1, g2⟩ := aux_sym_238 BN (aux_sym_1403.card.trans aux_sym_5720) (AuxNs6332.AuxNs5707.of_mvpoly_aeval_lem_12 BN p.1 p.2.1 p.2.2) (x G g)
  refine fun x₁ o₁ => (g2 x₁).symm.trans ((im v h.1 G').2 (fun P p' j o w w' => ?_) x₁ o₁)
  obtain ⟨Q, s1, s2⟩ := aux_lem_18279 (aux_sym_7269 (j := 3) BN) ((Fintype.card_fin r').trans_le (aux_sym_151 (aux_sym_9945.card.trans aux_sym_5720)))
    ((Fintype.card_fin r).trans_le (aux_sym_151 (aux_sym_1403.card.trans aux_sym_5720))) (fun i => of_mvpoly_lem_194 (aux_sym_1323 P p' i).1 (aux_sym_151 aux_sym_5720)) (H := homogeneousComponent j G')
    ⟨(hc j G').totalDegree_le.trans (o.trans g1.1), fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [g1.2 d, AuxNs924.aux_sym_738 (aux_sym_2745 BN (by decide))]⟩
  obtain ⟨H, h1, h2⟩ := aux_sym_1009 AuxNs366.aux_sym_1298 a3 (R := E') ((AuxNs4961.up (AuxNs4961.ad B' e (aux_sym_151 le_rfl))).trans e') ((AuxNs4961.up (aux_sym_255 B' (aux_sym_3081 B' e) (AuxNs4961.up e))).trans e')
    (of_mvpoly_lem_194 s1 aux_eq_lem_6854.le)
  exact (s2 w).symm.trans ((h2 w).1 (h.2 H ⟨h1, fun t u z z' => (h2 z).2 ((s2 z).trans ((im t (y.le u).1 G').1
    (fun x o => (g2 x).trans ((y.le u).2 G g x o)) P p' j o z z'))⟩ w w'))
end aux_sym_4729.AuxNs6415.AuxNs2754
