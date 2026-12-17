import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq19
import Proofs.Valuation.ValuationMvpolyMatrix6
import Proofs.Valuation.ValuationPadicMatrix
import Proofs.Polynomial.PolyMatrixDetEq56

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix Finset aux_sym_6671.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : MatrixSumStruct n} {h : aux_sym_3583 n ℚ_[q]} {E : ℤ → aux_sym_5046 n ℚ_[q]} {τ τ' κ κ' : aux_sym_5046 n ℚ_[q]}
abbrev aux_sym_6222 (q : ℕ) [Fact q.Prime] : Subring ℚ_[q] := (NormedField.valuation (K := ℚ_[q])).integer
theorem aux_decl_244 : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
variable (H : aux_sym_4159 L c h E)
include H
theorem aux_lem_17400 (i : ∀ i, AuxStruct101 (aux_sym_6222 q) (E i)) {s : ℤ} (hs : |s| ≤ c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ (s * i) • E i) :
    AuxStruct101 (aux_sym_6222 q) (((q ^ (c₀ * c) : ℕ) : ℚ_[q]) • τ) := fun a b => by
  rw [← mul_one τ, ← H.sum, mul_sum, smul_sum, Matrix.sum_apply]
  refine sum_mem fun k m => ?_
  obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((c₀ * c : ℕ) : ℤ) + s * k by
    have := mul_le_mul hs (abs_le.2 (mem_Icc.1 m)) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at this
    rw [Nat.cast_mul]
    linarith [neg_abs_le (s * k)])
  rw [t, smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ aux_decl_244, e, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ q) l) (i k a b)
theorem poly_eq_zero_lem_11 (c0 : 0 < c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ ((c₀ : ℤ) * i) • E i) (u : IsUnit τ) (a : aux_sym_10576 L κ) (e : κ' * κ = 1)
    (i : AuxStruct101 (aux_sym_6222 q) κ) (i' : AuxStruct101 (aux_sym_6222 q) κ') (z : τ * κ * E 0 = E 0) :
    (∀ m, 0 < m → ∀ a b, (τ * κ) ^ m *ᵥ a = a → (τ * κ) ^ m *ᵥ b = b → ad L _ a *ᵥ b = 0) ∧
      (τ * κ - 1).rank ≤ (minpoly ℚ_[q] (τ * κ)).natDegree - 1 := by
  have z' : κ * E 0 = E 0 := u.mul_left_cancel (by rw [← mul_assoc, z, t, mul_zero, zpow_zero, one_smul])
  obtain ⟨w, aux_sym_6643, hw⟩ := H.aux_sym_303 _ ((a h).trans (by rw [show κ *ᵥ h = h by
    simpa only [← mulVec_mulVec, H.self] using congrArg    (· *ᵥ h) z'])) e i i' z'
  have N : ∀ k : ℤ, ‖w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)‖ = ‖(q : ℚ_[q])‖ ^ ((c₀ : ℤ) * k) := fun k => by
    rw [norm_mul, norm_zpow, show ‖w k‖ = 1 from congrArg NNReal.toReal (hw k).1, one_mul]
  have J := zpow_right_injective₀ (norm_pos_iff.2 (aux_decl_244 (q := q))) Padic.norm_p_lt_one.ne
  have c1 : (c₀ : ℤ) ≠ 0 := by omega
  refine H.aux_sym_5505 (s := fun k => w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)) (fun k => by
    rw [mul_assoc, (hw k).2, mul_smul_comm, t, smul_smul]) (by simp [aux_sym_6643]) (fun k l e => mul_left_cancel₀ c1
      (J ((N k).symm.trans ((congrArg norm e).trans (N l))))) fun k aux_sym_5270 m m0 e => mul_ne_zero c1 aux_sym_5270 (J ?_)
  have := congrArg norm e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne', N] at this
  exact this.trans (zpow_zero _).symm
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p N N' : ℕ} {a b g : aux_sym_5046 D.n (aux_sym_1633 p)} {𝔱 : aux_sym_5898 D.n} {π : aux_sym_5046 D.n ℚ}
abbrev ev (q : auxDef_9580 p) : aux_sym_5046 D.n (aux_sym_1633 p) →+* aux_sym_5046 D.n ℚ_[q.1.1] := (Pi.evalRingHom _ q).mapMatrix
theorem aux_eq_lem_11073 (h : ∀ q, ev q a = ev q b) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem aux_lem_11197 {q : auxDef_9580 p} (h : aux_sym_2031 q 1 a) : AuxStruct101 (aux_sym_6222 q.1.1) (ev q a) := h
theorem aux_lem_1190 (h : AuxNs3969 N a) (h' : AuxNs3969 N' b) : AuxNs3969 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  aux_iff_lem_186.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (aux_iff_lem_186.1 h.2.2.1 q).aux_lem_3202 (aux_iff_lem_186.1 h'.2.2.1 q), aux_iff_lem_186.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (aux_iff_lem_186.1 h'.2.2.2 q).aux_lem_3202 (aux_iff_lem_186.1 h.2.2.2 q)⟩
theorem aux_lem_1763 (h : AuxNs3969 N a) : AuxNs3969 N a⁻¹ := ⟨h.1, isUnit_nonsing_inv_iff.2 h.2.1, h.2.2.2, by
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.1)]; exact h.2.2.1⟩
theorem aux_lem_28631 {θ : aux_sym_5046 D.n ℚ} (h : AuxNs6498.aux_sym_10430 D D N θ) : AuxNs3969 N (aux_sym_4055 p θ) := by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, B, e'⟩ := K.aux_iff_lem_2089.1 h
  exact ⟨h0, .of_mul_eq_one _ (K.aux_eq_lem_12394 h), aux_iff_lem_186.2 fun q => by rw [← aux_eq_lem_9471, ← e]; exact aux_lem_23385 A,
    aux_iff_lem_186.2 fun q => by rw [K.aux_eq_lem_13502 h, ← aux_eq_lem_9471, ← e']; exact aux_lem_23385 B⟩
theorem aux_iff_lem_242 (j : aux_sym_1158 𝔱 π) (e : a * a⁻¹ = 1) : aux_sym_9778 a 𝔱 g ↔ g * (a⁻¹ * aux_sym_4055 p π * a) = a⁻¹ * aux_sym_4055 p π * a := by
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · have : a * g * (a⁻¹ * aux_sym_4055 p π) = aux_sym_4055 p π := Matrix.ext fun i k => by
      have := congrFun (h _ (j.1 (Pi.single k 1))) i
      rwa [mulVec_single_one, mulVec_mulVec, ← mul_assoc] at *
    conv_rhs => rw [← this, ← mul_assoc, ← mul_assoc a⁻¹, mul_eq_one_comm.1 e, one_mul, mul_assoc]
  · have := congrArg (a * · * a⁻¹) h
    simp only [← mul_assoc, e, one_mul] at this
    rw [mul_assoc _ a, mul_assoc _ a, e, mul_one, mul_one] at this
    rw [← j.2.1 x m, ← aux_eq_lem_14197, mulVec_mulVec, mulVec_mulVec, this]
theorem aux_lem_805 (s c₁ c₂ : ℕ) : ∃ K : ℕ, ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.aux_sym_10535 s).aux_sym_2268 (Le.c a.1 1)).aux_sym_225 ((((((Le.c a.1 3).aux_sym_225 N).aux_sym_225 p).aux_sym_10535 c₁).aux_sym_2268
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
theorem aux_lem_25683 (h3 : 3 < p) (h : a ∈ aux_sym_8795 D p 3) : AuxNs3969 1 a := ⟨one_pos, .of_mul_eq_one _ (K.aux_eq_lem_4967 h3 h.1),
  aux_iff_lem_186.2 fun q => by rw [Nat.cast_one, one_smul]; exact K.aux_lem_12701 h, by rw [Nat.cast_one, one_smul]; exact h.2.2⟩
theorem aux_sym_358 (h3 : 3 < p) {G : Set (aux_sym_5046 D.n (aux_sym_1633 p))} (G2 : G ⊆ aux_sym_2902 D p) (aux_sym_1524 : ∀ g ∈ aux_sym_2902 D p, Lie.AuxNs120 D.L g) {c c₀ : ℕ} (c0 : 0 < c₀)
    (q : auxDef_9580 p) (aux_sym_6404 : ∀ h, AuxNs2521.aux_sym_9732 D q.1.1 h → ∃ τ ∈ G, (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : aux_sym_3583 D.n ℚ_[q.1.1]) (i : ℤ),
      ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • x)
    (k : a ∈ aux_sym_8795 D p 3) (j : aux_sym_1158 𝔱 π) (s : AuxNs4126 D c π q.1.1) : ∃ τ ∈ G, (∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1) ∧ aux_sym_9778 a 𝔱 τ ∧
      AuxNs3969 (q.1.1 ^ (c₀ * c)) τ ∧ ∀ η, ∀ κ ∈ aux_sym_8795 D p 3, ev q η = ev q τ * ev q κ → aux_sym_9778 a 𝔱 η → AuxNs2335 D q η ∧
        ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1 := by
  classical
  obtain ⟨_, h, E, H, e0, h_step_38355⟩ := s
  have r := K.aux_eq_lem_4967 h3 k.1
  have hm := fun g (m : g ∈ aux_sym_2902 D p) => B.aux_lem_29620 (Pi.evalRingHom _ q) (aux_sym_1524 g m).2
  have l : ∀ g ∈ aux_sym_2902 D p, ∀ q, ev q g⁻¹ * ev q g = 1 := fun g m q => by rw [← map_mul, K.aux_eq_lem_16587 h3 m, map_one]
  have H' := H.conj (g := ev q a⁻¹) (hm _ (K.aux_lem_17792 h3 k).1) (mul_eq_one_comm.1 (l a k.1 q))
  have aux_sym_8671 : ∀ i, AuxStruct101 (aux_sym_6222 q.1.1) (ev q a⁻¹ * E i * ev q a) := fun i => ((aux_lem_11197 (aux_lem_12701 k q).2).mul (h_step_38355 i)).mul (aux_lem_11197 (aux_lem_12701 k q).1)
  have e1 : ev q a⁻¹ * E 0 * ev q a = ev q (a⁻¹ * aux_sym_4055 p π * a) := by rw [map_mul, map_mul, e0]; rfl
  obtain ⟨τ, m, t1, t2⟩ := aux_sym_6404 _ ⟨_, H'.aux_sym_1289⟩
  have t : ∀ i, ev q τ * (ev q a⁻¹ * E i * ev q a) = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • _ := fun i =>
    mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, smul_mulVec]; exact t2 _ i (by rw [mulVec_mulVec, H'.le, smul_mulVec]))
  have aux_sym_9222 : ∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1 := fun q' z => ⟨t1 q' z, by
    rw [← l τ (G2 m) q', show ev q' τ = 1 from t1 q' z, mul_one]⟩
  have d : ∀ (g : aux_sym_5046 D.n (aux_sym_1633 p)) (N : ℕ), (∀ q', q' ≠ q → ev q' g = 1) → AuxStruct101 (aux_sym_6222 q.1.1) ((N : ℚ_[q.1.1]) • ev q g) →
      normDef_41 1 ((N : aux_sym_1633 p) • g) 0 := fun g N o i => aux_iff_lem_186.2 fun q' a b => by
    rcases eq_or_ne q' q with rfl | z
    · exact i a b
    · exact (norm_mul_le (N : ℚ_[q'.1.1]) (g a b q')).trans (mul_le_one₀ (aux_sym_10707 q' N) (norm_nonneg _)
        ((congrArg norm (congrFun₂ ((o q' z).trans (map_one (ev q')).symm) a b)).trans_le (aux_lem_23791 a b)))
  refine ⟨τ, m, aux_sym_9222, (aux_iff_lem_242 j r).2 (aux_eq_lem_11073 fun q' => ?_), ⟨pow_pos q.1.2.pos _, (aux_sym_1524 τ (G2 m)).1,
    d _ _ t1 (aux_lem_17400 H' aux_sym_8671 (Nat.abs_cast c₀).le t), d _ _ (fun q' z => (aux_sym_9222 q' z).2) (aux_lem_17400 H' aux_sym_8671 (s := -c₀)
      ((abs_neg _).trans (Nat.abs_cast c₀)).le fun i => ?_)⟩, fun η κ k' e ta => ?_⟩
  · rw [map_mul]
    rcases eq_or_ne q' q with rfl | z
    · rw [← e1, t, mul_zero, zpow_zero, one_smul]
    · rw [(aux_sym_9222 q' z).1, one_mul]
  · rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ aux_decl_244), ← mul_smul_comm, ← t, ← mul_assoc, l τ (G2 m), one_mul]
  have := poly_eq_zero_lem_11 H' c0 t ((aux_sym_1524 τ (G2 m)).1.map (ev q)) (κ := ev q κ) (hm κ k'.1) (l κ k'.1 q) (aux_lem_11197 (aux_lem_12701 k' q).1)
    (aux_lem_11197 (aux_lem_12701 k' q).2) (by
    rw [← e, e1, ← map_mul, (aux_iff_lem_242 j r).1 ta])
  rw [← e] at this
  refine ⟨fun m m0 a b u v => this.1 m m0 a b (map_pow (ev q) η m ▸ u) (map_pow (ev q) η m ▸ v), ?_⟩
  rw [show (η - 1).map (· q) = ev q η - 1 from (map_sub (ev q) η 1).trans (by rw [map_one])]
  exact this.2
omit [Fact p.Prime] in
theorem small (grp : auxDef_14198) (aux_sym_9570 : auxDef_4023) (aux_sym_6291 : auxDef_1768) (rat : auxDef_4220) (wr : polyFinrankDef_3) (aux_sym_1524 : AuxNs5964.detNormAevalDef) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853)
    (aux_sym_6495 : aux_sym_9078.aux_sym_6091.auxDef_2625) (ch : aux_sym_3416 → E.aux_sym_8136) : polyCoprimeLogDef := fun aux_sym_8275 D C g aux_sym_10991 => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c1, -, aux_sym_9570⟩ := aux_sym_9570 D C g aux_sym_10991
  obtain ⟨c2, -, aux_sym_6291⟩ := aux_sym_6291 D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, rat⟩ := rat D C g aux_sym_10991
  obtain ⟨c, c', aux_sym_2003⟩ := aux_sym_2003 wr aux_sym_1524 f1 aux_sym_5212 aux_sym_6495 (ch aux_sym_8275) D
  obtain ⟨K₀, hK⟩ := aux_lem_805 (g.s.N * g.s.N) c2 c'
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
  obtain ⟨π, pj, aux_sym_2003⟩ := aux_sym_2003 𝔱 x δ N₀ j mt i f aux_sym_3759 aux_sym_6690 aux_sym_9054
  have a0 := log_natCast_nonneg N₀
  have aux_sym_7014 : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have aux_sym_619 : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have aux_sym_2634 : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have aux_sym_6603 := K₀.cast_nonneg (α := ℝ)
  generalize aux_sym_5944 : N * p + log N₀ = Z
  have aux_sym_8426 : 2 ≤ Z := by linarith
  have aux_sym_6754 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := aux_decl_413 (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 aux_sym_6754 aux_sym_2003 (hK Z _ _ N p ⟨aux_sym_8426, a0, by linarith⟩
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
