import Proofs.MvPolynomial.MvpolyMatrixComplex62
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.MvPolynomial.MvpolyMatrixComplexLe8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 aux_mem_lem_199 aux_le_lem_7719)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
variable {D : AuxStruct54} {g : AuxStruct92} {d e : Type} [Fintype d] [Fintype e]

structure AuxStruct28 (c₀ : ℕ) (R : aux_sym_7730 D g) (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) (A : Set Γ) (a : aux_sym_10005 g)
    (Y : ℝ) : Prop where
  two : 2 ≤ Y
  aux_sym_5928 : MvpolySubgroupComplexStruct6 h S Γ ∧ IsConnected S
  four : ∀ γ ∈ Γ, ∀ j, aux_sym_2711 4 (R.ρ j γ).1.1 1
  gen : Submonoid.closure A = ⊤
  base : a.aux_decl_7 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, ∃ p ∈ S, p.2.1 = a.β t
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, AuxNs1675 AuxStruct17 k a (a.aux_sym_192 γ.1)
  eq : ∀ γ ∈ A, ∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) (aux_sym_47 (R.ρ j γ).1 (R.pt j (a.β 0)))
  aux_sym_6827 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.AuxStruct232 (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀

theorem aux_eq_lem_6565 (α γ : D.aux_sym_5807 3) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (α * γ * α⁻¹).1 (aux_sym_47 α.1 y) = aux_sym_47 α.1 (aux_sym_47 γ.1 y) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, aux_sym_10662, aux_sym_10662, Subgroup.coe_inv, aux_sym_3653]
theorem aux_decl_416 (γ : D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ.1 := (((L.aux_lem_8125 D 3).1 γ.1).1 γ.2).1

def aux_decl_975 (α : Bool → D.aux_sym_5807 3) (R : aux_sym_7730 D g) : aux_sym_7730 D g where
  pt j v := aux_sym_47 (α j).1 (R.pt j v)
  ρ j := (MulAut.conj (α j)).toMonoidHom.comp (R.ρ j)
  mem j v h := ⟨aux_sym_9938 _ (R.mem j v h).1, fun γ => by rw [(R.mem j v h).2]; exact (aux_eq_lem_6565 _ _ _).symm⟩
  aux_sym_5420 j := by
    obtain ⟨c⟩ := aux_sym_6753 D
    obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c
    refine AnalyticOnNhd.congr g.op (fun v h => (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 c.B.mulVecLin _).comp ((c.aux_sym_5811 _ (aux_decl_416 (α j)) _
      (c.bij.2 _ (R.mem j v h).1).1).comp_of_eq ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 F _).comp (R.aux_sym_5420 j v h)) (hF _ (R.mem j v h).1))) fun v h => ?_
    simp only [Function.comp_apply, hF _ (R.mem j v h).1, (c.bij.2 _ (R.mem j v h).1).2.1]
    exact (c.bij.2 _ (aux_sym_9938 _ (R.mem j v h).1)).2.2

theorem aux_lem_24915 {n : ℕ} {x : aux_sym_5046 n ℤ} : aux_sym_2711 4 x 1 ↔ ∃ z : aux_sym_5046 n ℤ, x = 1 + 4 • z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i j => ⟨z i j, by rw [e, add_sub_cancel_left]; simp⟩⟩
  choose z hz using h
  exact ⟨of z, eq_add_of_sub_eq' (Matrix.ext fun a b => by rw [hz]; simp)⟩

variable {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} {Y : ℝ}
theorem aux_sym_6849 (γ : D.aux_sym_5807 3) (h : D.aux_sym_5787 U y) : D.aux_sym_5787 (U.map (aux_sym_5088 γ.1).mulVecLin) (aux_sym_47 γ.1 y) ∧
    D.aux_decl_364 (aux_sym_47 γ.1 y) = (D.aux_decl_364 y).map (aux_sym_5088 γ.1).mulVecLin ∧ (D.AuxNs458 U y → D.AuxNs458 (U.map (aux_sym_5088 γ.1).mulVecLin) (aux_sym_47 γ.1 y)) := by
  have := L.aux_lem_25332 D D _ U y ((L.aux_lem_8125 D 3).2 _ (aux_decl_416 γ)) h
  rw [aux_sym_122.aux_eq_lem_9447] at this
  exact ⟨this.1, this.2.2.2⟩
theorem aux_lem_4935 (γ : D.aux_sym_5807 3) (h : auxDef_4041 D U y) : auxDef_4041 D (U.map (aux_sym_5088 γ.1).mulVecLin) (aux_sym_47 γ.1 y) := by
  obtain ⟨a, b, -⟩ := aux_sym_6849 γ (L.aux_lem_4423 h.1)
  refine ⟨⟨a.1, a.2.1, aux_sym_122.aux_mem_lem_127 h.1.2.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact b ▸ ⟨_, h.2 x hx x' hx', L.aux_sym_10576.aux_sym_1028 (L.aux_eq_lem_13218 (aux_decl_416 γ)) x x'⟩
theorem aux_lem_28701 (γ : D.aux_sym_5807 3) : aux_sym_270 D y Y → aux_sym_270 D (aux_sym_47 γ.1 y) Y := fun ⟨U, X, h1, h2, h3, h4, h5⟩ =>
  let ⟨_, b, c⟩ := aux_sym_6849 γ h2.1
  ⟨_, X, fun e => h1 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have := congrArg (L.aux_sym_7426 ℚ γ.1⁻¹ *ᵥ ·) (show L.aux_sym_7426 ℚ γ.1 *ᵥ x = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩)
    simpa only [mulVec_mulVec, (L.aux_eq_lem_10532 γ.1).2, one_mulVec, mulVec_zero] using this), c h2, b ▸ Submodule.map_mono h3,
    aux_sym_122.aux_lem_17073 (aux_decl_416 γ) h4, h5⟩

variable {c₀ : ℕ} {R : aux_sym_7730 D g} {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)} {A : Set Γ} {a : aux_sym_10005 g}
theorem AuxStruct28.aux_sym_192 (P : AuxStruct28 c₀ R h S Γ A a Y) (α : Bool → D.aux_sym_5807 3) : AuxStruct28 c₀ (aux_decl_975 α R) h S Γ A a Y :=
  ⟨P.two, P.aux_sym_5928, fun γ m j => (aux_lem_24915.1 (P.four γ m j)).elim fun z e => aux_lem_24915.2 ⟨(α j).1.1 * z * (α j).1⁻¹.1,
      (congrArg ((α j).1.1 * · * (α j).1⁻¹.1) e).trans (by
        simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc])⟩,
    P.gen, P.base, P.ch, fun γ m j => (congrArg (Eqv D _ _) (aux_eq_lem_6565 _ _ _)).mpr (aux_lem_27914 (α j) (P.eq γ m j)),
    fun m Q a1 a2 a3 => (P.aux_sym_6827 m Q a1 a2 a3).imp fun _ ⟨⟨_, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩, aux_sym_9087⟩ =>
      ⟨⟨_, (aux_lem_4935 (α false) ⟨aux_sym_8407, aux_sym_6691⟩).1, (aux_lem_4935 (α false) ⟨aux_sym_8407, aux_sym_6691⟩).2, aux_sym_122.aux_lem_17073 (aux_decl_416 _) aux_sym_5404⟩, aux_sym_9087⟩⟩
theorem aux_mem_lem_1889 (c : MvpolySubgroupComplexStruct6 h S Γ) {p : aux_sym_953 g d e} (m : p ∈ S) : (R.pt · p.2.1) ∈ aux_sym_9687 R S :=
  ⟨subset_closure ⟨p, m, rfl⟩, fun j => (R.mem j _ (of_mvpoly_subgroup_lem c p m)).1⟩
theorem AuxStruct28.aux_sym_1573 (P : AuxStruct28 c₀ R h S Γ A a Y) (aux_sym_425 : auxDef_4949) : AuxStruct77 c₀ R Γ (aux_sym_9687 R S) A a Y :=
  ⟨P.two, aux_sym_425 D g R d e h S Γ P.aux_sym_5928.1 P.aux_sym_5928.2 P.four, P.gen, ⟨P.base.1, P.base.2.1, P.base.2.2.1, fun t m =>
    let ⟨_, a, b⟩ := P.base.2.2.2 t m; b ▸ aux_mem_lem_1889 P.aux_sym_5928.1 a⟩, P.ch, P.aux_sym_6827⟩

theorem aux_sym_3679 (c : MvpolySubgroupComplexStruct6 h S Γ) {b : d → ℂ} (hb : eval b h ≠ 0) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ (q' : AuxNs473 g e) (a : aux_sym_10005 g), (b, q') ∈ S ∧ a.aux_decl_7 ∧ a.β a.c = q'.1 ∧ ∃ t ∈ closedBall a.c (a.R / 2), a.β t = q.1 := by
  obtain ⟨r, hr, h1⟩ := complex_dist_eq_of_mvpoly_lem c (of_mvpoly_subgroup_lem c) hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, aux_sym_7472, e0⟩ := h1 _ hq (ball_subset_ball (by linarith) hw)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  exact ⟨σ b, ⟨0, 2, fun t => (σ (b + t • (w - b))).1⟩, aux_sym_7472 b (mem_ball_self hr), ⟨two_pos, complex_lem_293 (han.comp
    (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl), fun t ht => of_mvpoly_subgroup_lem c _ (aux_sym_7472 _ (hl t ht))⟩,
    by simp, 1, by simp, by simpa using congrArg Prod.fst e0⟩

theorem aux_le_lem_9885 {x V : ℝ} {n : ℕ} (x0 : 0 ≤ x) (h : n * x ≤ V) : (x + 1) ^ n ≤ Real.exp V :=
  (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h)

def mvpolySubgroupExpDef : Prop := ∀ (D : AuxStruct54) (c₀ : ℕ), ∃ c : ℕ, ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 g (Option d) e)) (Γ : Subgroup (aux_sym_5458 g)), 2 ≤ X → AuxNs32 X h →
  MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, aux_sym_2711 4 (R.ρ j γ).1.1 1) → subgroupFinsetCardDef X S Γ →
  expDef_74 R c₀ X S → ∃ r y n β aux_sym_5201 T A a, MvpolySubgroupComplexStruct3 R (mvpolyComplexDef_27 h) S Γ X r y n β aux_sym_5201 T ∧ AuxStruct28 c₀ R (mvpolyComplexDef_27 h) S Γ A a (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : D.aux_sym_5807 3, ‖aux_sym_47 α.1 (R.pt false (a.β 0))‖ ≤ Real.exp (X ^ c)) ∧
    ∀ i j, Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) (aux_sym_47 (R.ρ j (T i)).1 (R.pt j (a.β 0))) ∧
      ∀ b, AuxNs6770 D (fun u => R.pt j (β i u).1) b → Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) b

theorem aux_sym_6178 (aux_sym_3181 : aux_sym_298.auxDef_1825) (bp : aux_sym_9078.aux_sym_6091.aux_sym_4503) (ind : aux_sym_9078.aux_sym_6091.auxDef_3543) (us : auxDef_8825) (aux_sym_6766 : mvpolySubgroupSubmonoidDef_4) (aux_sym_1028 : aux_sym_5368) (aux_sym_10044 : complexDef_431) (ch : aux_sym_8136) : mvpolySubgroupExpDef := by
  classical
  intro D c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := aux_sym_6766
  obtain ⟨c₂, ch⟩ := ch D
  obtain ⟨c₃, hf⟩ := aux_sym_8482 us D
  obtain ⟨c₄, aux_sym_10044⟩ := aux_sym_10044 D
  obtain ⟨c, hc⟩ := aux_le_lem_7719 c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀
  refine ⟨c, fun g R d e _ _ X h S Γ hX aux_sym_2965 hz hS hcon h4 hO hA => ?_⟩
  have hH := of_mvpoly_subgroup_lem hS
  obtain ⟨n1, aux_sym_6544⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, aux_sym_8036, hD, ho, hfin, hnon, hcard, hsep, aux_sym_8683⟩ :=
    bp d h X hX aux_sym_2965 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := aux_sym_8036 a (mem_ball_self hε) I aux_mem_lem_199
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_step_40752 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_6258, hc0, hR, hk, h_step_39849, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_step_40752))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (aux_sym_3181 _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_step_35208 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_step_43665, hV2, hV4, h_step_5869⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_step_35208 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have aux_sym_838 : 0 ≤ c₄ * (2 * Z) := by positivity
    have aux_sym_2364 : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 aux_sym_6544 ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_37071 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have aux_sym_9068 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact aux_le_lem_9885 zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (auxDef_2809 γ p.2.1) = aux_sym_47 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', AuxNs1675 AuxStruct17 k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_step_6258).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_step_6258).1 a' s).1.1).le) j
  obtain ⟨h_step_30717, h₀⟩ := h_step_39849 0 (mem_ball_self h_step_6258.1)
  obtain ⟨ε', hε', h_step_42453⟩ := aux_sym_3679 hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_step_26692 := aux_sym_8036 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : aux_sym_7026 r y I ∈ ball (aux_sym_7026 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_step_16030, h_step_42392⟩ := aux_sym_1028 _ d e _ S Γ X r y hS hO h_step_26692
  obtain ⟨T₀, hT₀, hTS, h_step_44808⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AuxNs364 S r y β ∧ β I = aux_sym_5466 γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', aux_sym_8407, aux_sym_6691, t, aux_sym_5404, aux_sym_9087⟩ := h_step_42453 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_step_16030 I aux_mem_lem_199 _ (hS.aux_sym_940 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have aux_sym_755 := aux_lem_27914 (R.ρ j γ) (hf g R a'' aux_sym_8407 t aux_sym_5404 j)
    rw [aux_sym_6691, aux_sym_9087, ← hact _ hq', ← hact _ hq, ← e0] at aux_sym_755
    rw [e1]
    exact aux_sym_3812 (hm _ h₀ j) (hm _ (hS.aux_sym_940 γ hγ _ hq) j) aux_sym_9068 (aux_lem_5444 (by positivity) (by positivity) e2 aux_sym_755)
  choose β γ hγ hβ h_step_45110 h_step_8540 using h1
  have h2 := fun i => (h_step_42392 _ (hβ i)).2
  choose aux_sym_5201 T hT hp0 hpX hper using h2
  have hM := fun i j => aux_sym_10044 (aux_sym_5201 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.aux_sym_5420 j).comp (complex_lem_293 (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, aux_sym_5201, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, h_step_26692, hT₀, hβ, fun β' hβ' => ?_, h_step_16030, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_step_6258, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (h_step_39849 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_step_40041 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I aux_mem_lem_199
    obtain ⟨δ, hδ, hmem⟩ := h_step_44808 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_42392 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_step_45110, Equiv.symm_apply_apply, ← aux_eq_lem_9531 _ _ _ (hH _ hq), aux_eq_lem_6990 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (auxDef_2809 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact aux_sym_3812 (hs₀ j) (aux_sym_9938 _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (aux_sym_9068.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := h_step_39849 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (aux_sym_8683 m Q hQ h_step_40041)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := aux_sym_8683 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 aux_sym_6544)⟩
  · have h_step_52889 := hm _ ((hβ i).2 I aux_mem_lem_199) j
    have hp : ((aux_sym_5201 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact aux_le_lem_9885 (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨aux_sym_3812 (hs₀ j) (aux_sym_9938 _ (hs₀ j)) hVW (aux_lem_5444 (by positivity) hV0 (aux_lem_5444 hV0 hV0 (h_step_8540 i j) (aux_sym_3812 h_step_52889
      (aux_sym_9938 _ h_step_52889) hp (hM i j).2.2.2.1)) (aux_lem_27914 _ (aux_lem_7241 (h_step_8540 i j)))), fun b hb => aux_sym_3812 (hs₀ j) hb.1 h_step_37071
      (aux_lem_5444 hV0 hV0 (h_step_8540 i j) (aux_sym_3812 h_step_52889 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩

end aux_sym_6671.aux_sym_4730.aux_sym_5800
