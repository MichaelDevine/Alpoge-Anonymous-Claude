import Proofs.Padic.PadicPolyMatrix5
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe25
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly104
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix Finset aux_sym_6671.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : MatrixSumStruct n} {h : aux_sym_3583 n ℚ_[q]} {E : ℤ → aux_sym_5046 n ℚ_[q]} {τ τ' κ κ' : aux_sym_5046 n ℚ_[q]}
variable (H : aux_sym_4159 L c h E)
include H
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p N N' : ℕ} {a b g : aux_sym_5046 D.n (aux_sym_1633 p)} {𝔱 : aux_sym_5898 D.n} {π : aux_sym_5046 D.n ℚ}
theorem aux_le_lem_2276 (s c₁ c₂ : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 s).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 c₁).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 c₂))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (K : ℕ) => ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.aux_sym_10535 s).aux_sym_2268 (Le.c a.1 1)).aux_sym_225 ((((((Le.c a.1 3).aux_sym_225 N).aux_sym_225 p).aux_sym_10535 c₁).aux_sym_2268
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
omit [Fact p.Prime] in
theorem aux_lem_7164 (grp : coprimeDef_27) (aux_sym_9570 : auxDef_2518) (aux_sym_6291 : finsetCardDef_35) (rat : auxDef_14024) (wr : polyFinrankDef_3) (aux_sym_1524 : AuxNs5964.detNormAevalDef) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853)
    (aux_sym_6495 : aux_sym_4729.AuxNs5718.AuxNs242) (ch : aux_sym_3416 → E.galoisNumberFieldFinrankDef_5) : polyCoprimeLogDef_2 := fun aux_sym_8275 D C g aux_sym_10991 => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c1, -, aux_sym_9570⟩ := aux_sym_9570 D C g aux_sym_10991
  obtain ⟨c2, -, aux_sym_6291⟩ := aux_sym_6291 D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, rat⟩ := rat D C g aux_sym_10991
  obtain ⟨c, c', aux_sym_923⟩ := aux_sym_923 wr aux_sym_1524 f1 aux_sym_5212 aux_sym_6495 (ch aux_sym_8275) D
  obtain ⟨K₀, hK⟩ := aux_le_lem_2276 (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + aux_sym_10146 + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy h_step_13194
    ⟨aux_sym_5702, ⟨x, mt⟩, tg⟩ i f aux_sym_3759 aux_sym_6690 aux_sym_9054 => ?_⟩
  obtain ⟨aux_sym_10825, G2, aux_sym_8878, -, aux_sym_6404⟩ := grp p e he (by omega)
  obtain ⟨aux_sym_403, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace aux_sym_9570 := (aux_sym_9570 p e he (by omega)).2
  replace aux_sym_6291 := aux_sym_6291 p e he (by omega) 3 N γ (aux_sym_4055 p θ)
  subst he
  have h3 : 3 < p := by omega
  have aux_sym_1319 := of_coprime_lem_7 aux_sym_8878
  have I := (aux_sym_10825 e.aux_sym_6952 (.inl (.inr rfl))).2
  obtain ⟨π, pj, aux_sym_923⟩ := aux_sym_923 𝔱 x δ N₀ j mt i f aux_sym_3759 aux_sym_6690 aux_sym_9054
  have a0 := log_natCast_nonneg N₀
  have aux_sym_7014 : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have aux_sym_619 : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have aux_sym_2634 : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have aux_sym_6603 := K₀.cast_nonneg (α := ℝ)
  generalize aux_sym_5944 : N * p + log N₀ = Z
  have aux_sym_8426 : 2 ≤ Z := by linarith
  have aux_sym_6754 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := aux_decl_413 (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 aux_sym_6754 aux_sym_923 (hK Z _ _ N p ⟨aux_sym_8426, a0, by linarith⟩
    ⟨aux_sym_8426, log_nonneg aux_sym_6754, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨aux_sym_8426, by linarith, by linarith⟩ ⟨aux_sym_8426, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, aux_sym_8813, hQ⟩ : ∃ Q : _ × _ → auxDef_9580 p, Function.Injective Q ∧ ∀ t, AuxNs4126 D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta aux_sym_9054 lc using fun t => aux_sym_358 h3 G2 (fun g u => (aux_sym_9570 g u).1) c0 (Q t) (aux_sym_6404 _) aux_sym_5702 pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, h_step_45020, -⟩ := id bs
  have h_step_33397 : aux_sym_22 P (P.aux_decl_212 (aux_sym_4055 p θ)) := aux_lem_19898 aux_sym_10607.aux_sym_169 (aux_sym_10607.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.aux_mem_lem_2615) (aux_sym_7579.aux_sym_169 ok.1)
  have aux_sym_4629 : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.aux_eq_lem_16587 h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ h_step_36973 h_step_17050 h_step_25330 h_step_31012 aux_sym_2271 using fun k => aux_sym_6291 _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.aux_sym_10146 h3⟩
    (by simp) (K.aux_mem_lem_2260 hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨aux_sym_403, h_step_33397, G2 (m _), by rw [aux_sym_4629 _ _ u.1]; exact aux_lem_25683 h3 h_step_45020, by rw [aux_sym_4629 _ _ u.2]; exact aux_lem_28631 hθ⟩
  choose aux_sym_4775 st using fun k => r2 _ (h_step_17050 k) (aux_lem_6399 h3 (aux_sym_2271 k))
  have w := fun k => (r1 _ _ (st k)).2 (h_step_25330 k)
  have h_step_40852 : ∀ g ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, e.I g := fun g h => aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 (by omega)) h
  obtain ⟨F, hF⟩ := e.aux_sym_205 e.s.N
  obtain ⟨k₁, k₂, aux_sym_2375, aux_sym_6527⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (aux_sym_4775 k)) (by simp)
  have h_step_53960 := fun k => aux_lem_1190 (aux_lem_1190 (aux_sym_9054 (k, i₁ k)) (aux_lem_25683 h3 (h_step_36973 k))) (aux_lem_1763 (aux_sym_9054 (k, i₂ k)))
  have aux_sym_10744 : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (aux_sym_8813.ne (a₁ := (k₂, i₂ k₂)) fun u => aux_sym_2375 (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.aux_eq_lem_4967 h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (aux_sym_8813.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.aux_sym_10535 ⟨aux_sym_8426, Nat.cast_nonneg _, (hQ t).2⟩ _
  have aux_sym_4684 := aux_lem_1190 (aux_lem_1763 (h_step_53960 k₂)) (h_step_53960 k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → aux_sym_5046 D.n (aux_sym_1633 p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at h_step_17050 h_step_25330 h_step_31012 aux_sym_2271 st aux_sym_10744 aux_sym_4684
  have aux_sym_3428 := K.aux_eq_lem_16587 h3 (G2 (h_step_17050 k₂))
  have ir := K.aux_eq_lem_4967 h3 (G2 (h_step_17050 k₂))
  have g1 := (I _ (h_step_17050 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (h_step_17050 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← aux_sym_3428, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have aux_sym_6736 := aux_lem_7399 h3 aux_sym_1319 (aux_sym_2271 k₂) (G2 g2)
  rw [aux_eq_lem_12382, ← mul_assoc, ir, one_mul] at aux_sym_6736
  obtain ⟨j', s'⟩ := r2 _ g2 (aux_lem_15017 h3 (aux_lem_6399 h3 (aux_sym_2271 k₁)) aux_sym_6736)
  have e1 : aux_sym_4775 k₂ * j' = aux_sym_4775 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := aux_lem_26682 e.hH.1 (w k₂).1
  have aux_sym_10448 := Loc.S.mul (h_step_40852 _ gi.1) (hF _ _ (h_step_40852 _ (w k₁).1) (h_step_40852 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 aux_sym_6527)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at aux_sym_10448
  have t' := (tg _ g2).1.1 ⟨cm _ h_step_25330, cm _ h_step_31012⟩
  refine ⟨_, j', _, _, ⟨s', cm _ h_step_25330, fun i => ?_⟩, t', aux_sym_4684, ?_, lc _ _ _ (K.aux_lem_15787 (K.aux_lem_17792 h3 (h_step_36973 k₂)) (h_step_36973 k₁)) aux_sym_10744 t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (aux_sym_10448.i.pow _) aux_sym_10448 i
  · rw [mul_one, mul_one]
    exact (((L _).aux_sym_225 (L _)).aux_sym_225 ((L _).aux_sym_225 (L _))).up (by omega)
end aux_sym_6671.aux_sym_4504.A
