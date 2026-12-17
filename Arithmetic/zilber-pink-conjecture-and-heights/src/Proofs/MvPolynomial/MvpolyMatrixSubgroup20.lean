import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs3
import Proofs.Matrix.MatrixSubmonoidPrimeEq
import Proofs.MvPolynomial.MvpolyMatrixPrimeEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 prime_exp_le_lem_3)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.G (aux_lem_26520 exp_le_lem_26)
variable {D : AuxStruct54}

theorem aux_lem_4494 {n : ℕ} {A : aux_sym_5046 n ℤ} {B B' : ℝ} (h : aux_sym_5701 B A) (l : B ≤ B') : aux_sym_5701 B' A := fun i j => (h i j).trans l
theorem aux_le_lem_10351 {B : ℝ} (h : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (one_le_two.trans h) c.succ_ne_zero
theorem aux_lem_30828 {y : aux_sym_3583 D.n ℝ} {Y Y' : ℝ} (h : Y ≤ Y') : aux_sym_270 D y Y → aux_sym_270 D y Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem aux_eq_lem_5339 {n : ℕ} (l : ℕ) (a b : aux_sym_5046 n ℤ) : aux_sym_3555 l (a * b) = aux_sym_3555 l a * aux_sym_3555 l b := Matrix.map_mul (f := Int.castRingHom (ZMod l))
theorem eq_of_zmod_lem_54 (l : ℕ) (α δ x : D.aux_sym_5807 3) {v : aux_sym_5046 D.n ℤ} {w : aux_sym_5046 D.n (ZMod l)} (h : aux_sym_3555 l x.1.1 * aux_sym_3555 l v = w * aux_sym_3555 l x.1.1) :
    aux_sym_3555 l (δ * x * α⁻¹).1.1 * aux_sym_3555 l (α.1.1 * v * α.1⁻¹.1) = aux_sym_3555 l δ.1.1 * w * aux_sym_3555 l δ.1⁻¹.1 * aux_sym_3555 l (δ * x * α⁻¹).1.1 := by
  have k : ∀ (γ : D.aux_sym_5807 3) (z : aux_sym_5046 D.n (ZMod l)), aux_sym_3555 l γ.1⁻¹.1 * (aux_sym_3555 l γ.1.1 * z) = z := fun γ z => by
    rw [← mul_assoc, show aux_sym_3555 l γ.1⁻¹.1 * aux_sym_3555 l γ.1.1 = 1 from (L.aux_eq_lem_10532 γ.1).2, one_mul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, aux_eq_lem_5339, mul_assoc, k]
  rw [← mul_assoc (aux_sym_3555 l x.1.1), h, mul_assoc]

theorem aux_decl_635 {G : Type} [Group G] (σ σ' : G →* D.aux_sym_5807 3) (h : ∀ γ, aux_sym_2711 4 (σ γ).1.1 1) (h' : ∀ γ, aux_sym_2711 4 (σ' γ).1.1 1)
    (y : aux_sym_5046 D.n ℤ) : auxDef_8998 fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 := fun γ => by
  obtain ⟨p, hp⟩ := aux_lem_24915.1 (h γ)
  obtain ⟨q, hq⟩ := aux_lem_24915.1 (h' γ⁻¹)
  rw [map_inv] at hq
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (aux_sym_4680 : auxDef_12405) (gp : auxDef_144) (D : AuxStruct54) (c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.aux_sym_5807 3) (A : Set G)
    (y : aux_sym_5046 D.n ℤ) (o : G → aux_sym_5046 D.n ℤ) (Y B : ℝ) (K m : ℕ), (∀ γ, o γ = (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) → B = Real.exp Y ^ c₁ →
    Submonoid.closure A = ⊤ → (∀ γ, aux_sym_2711 4 (σ γ).1.1 1) → (∀ γ, aux_sym_2711 4 (σ' γ).1.1 1) → 2 ≤ Y → 2 ≤ B → aux_sym_5701 B y → AuxStruct242 σ A B →
    AuxStruct242 σ' A B → 0 < m → (m : ℝ) ≤ B ^ c₂ → ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ aux_sym_2733 → ∀ v v' : aux_sym_5046 D.n (ZMod l), ((∀ γ, aux_sym_3555 l (o γ) * v = v' * aux_sym_3555 l (o γ)) → l ∣ m) →
        aux_sym_907 K c fun γ => aux_sym_3555 l (o γ) * v = v' * aux_sym_3555 l (o γ) := by
  obtain ⟨c₃, aux_sym_4680⟩ := aux_sym_4680 D
  obtain ⟨c₄, gp⟩ := gp D.n
  obtain ⟨c, hc⟩ := aux_sym_9569 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 aux_sym_1112 => ?_⟩
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := aux_sym_4680 G σ σ' A y _ hB hy s s'
  obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (aux_decl_635 σ σ' f f' y) (hB.trans (aux_le_lem_10351 hB _))
    fun k γ hw => aux_lem_4494 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * aux_sym_2733, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul aux_sym_1112 aux_sym_6544 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · exact (aux_sym_1186 l hl (fun k => hd (k.mul_left _)) ((AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v').comp
      (Int.castRingHom (ZMod l)).mapMatrix.toAddMonoidHom)).elim (fun k => (hd ((h fun γ => sub_eq_zero.1 (k γ)).mul_right _)).elim)
      (aux_lem_26520 (fun _ k => sub_eq_zero.2 k) (by omega))

def aux_sym_10349 (W : ℝ) (p : ℕ → Prop) : Prop := ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp W ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → p l
theorem aux_sym_10349.mono {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, p l → p' l) : aux_sym_10349 W p → aux_sym_10349 W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l (c l x y)⟩
theorem aux_sym_10349.aux_lem_508 {W : ℝ} {q : Prop} {p : ℕ → Prop} (l : 0 ≤ W) (h : q → aux_sym_10349 W p) : aux_sym_10349 W fun l => q → p l := by
  by_cases k : q
  exacts [(h k).mono le_rfl fun _ a _ => a, ⟨1, one_pos, Nat.cast_one.trans_le (Real.one_le_exp l), fun _ _ _ a => absurd a k⟩]

theorem aux_sym_62 (aux_sym_2347 : aux_sym_2883) (aux_sym_425 : auxDef_4949) (gp : auxDef_144) (aux_sym_4680 : auxDef_12405) (aux_sym_10700 : AuxNs2308) (en : auxDef_11421) (aux_sym_10007 : aux_sym_7279) (D : AuxStruct54) (c₀ : ℕ) : ∃ c : ℕ,
    ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (aux_sym_953 g d e)) Γ A a Y, AuxStruct28 c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), auxDef_4041 D U (R.pt false s.2.1) → D.AuxNs244 U N v →
    (N : ℝ) ≤ Real.exp Y → ¬ aux_sym_270 D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ aux_sym_9687 R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      aux_sym_10349 ((Y + K) ^ c) fun l => ∀ v', aux_sym_907 K c fun γ : Γ =>
        aux_sym_3555 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * aux_sym_3555 l v = v' * aux_sym_3555 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (aux_sym_47 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      aux_sym_10349 ((Y + K) ^ c) fun l => aux_sym_907 K c fun γ : Γ => Commute (aux_sym_3555 l (R.ρ false (γ * T * γ⁻¹)).1.1) (aux_sym_3555 l v) := by
  obtain ⟨c₁, aux_sym_2347⟩ := aux_sym_2347 D
  obtain ⟨c₂, aux_sym_10700⟩ := aux_sym_10700 D
  obtain ⟨c₃, fin⟩ := fin aux_sym_4680 gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := en D
  obtain ⟨h_step_17870, aux_sym_10007⟩ := aux_sym_10007 D c₀
  refine ⟨c₃ + (h_step_17870 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN aux_sym_10448 => ?_⟩
  have G := P.aux_sym_1573 aux_sym_425
  have hY := P.two
  have ms := aux_mem_lem_1889 (R := R) P.aux_sym_5928.1 hs
  have aux_sym_6833 : ¬ Core (aux_sym_74 R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := aux_sym_10007 g R Γ _ A a Y G hb
    refine aux_sym_10448 (aux_lem_30828 ?_ (en Γ _ _ A _ G.aux_sym_425 G.gen (hY.trans (aux_le_lem_10351 hY h_step_17870)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_step_17870.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := exp_le_lem_26 hY
  have l1 := aux_le_lem_10351 e0 c₁
  have aux_sym_1247 := l1.trans (aux_le_lem_10351 (e0.trans l1) c₁)
  have aux_sym_2187 := aux_sym_1247.trans (aux_le_lem_10351 (e0.trans aux_sym_1247) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((aux_sym_2347 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have aux_sym_2926 := fun j (γ : D.aux_sym_5807 3) q n => ((sz _ (m0 j) _ (aux_sym_9938 γ (m0 j)) q _ aux_sym_1247 n).2 _ γ.2 rfl).imp (aux_lem_4494 · (up aux_sym_1247))
    (aux_lem_4494 · (up aux_sym_1247))
  have s0 : AuxStruct242 (aux_sym_74 R Γ false) A _ := fun γ m => aux_sym_2926 false _ (P.eq γ m false) (hb.trans aux_sym_1247)
  obtain ⟨r1, r2⟩ := aux_sym_10700 Γ _ _ A _ G.aux_sym_425 G.gen (e0.trans aux_sym_2187) _ ms U N v (L.aux_lem_4423 ha.1) hp (hN.trans aux_sym_2187) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_step_17870 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b aux_sym_9404 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : AuxStruct242 (aux_sym_74 R Γ true) A _ := fun γ m => aux_sym_2926 true _ (P.eq γ m true) ((sz _ (aux_sym_9404.2 true) _ (m0 true) (aux_lem_7241 (q true)) _ l1
      ((sz _ (m0 false) _ (aux_sym_9404.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (r1 s1 ⟨b, aux_sym_9404⟩ ne).resolve_left aux_sym_6833
    exact aux_sym_10349.mono w (fun l k v' => aux_lem_26520 (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (aux_sym_3657 l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.aux_sym_425.four true) (G.aux_sym_425.four false) hY (e0.trans aux_sym_2187) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans aux_sym_2187)) s1 s0 aux_sym_5336 aux_sym_5555)
  · have aux_sym_1120 := (aux_sym_2926 false _ q (hb.trans aux_sym_1247)).1
    obtain ⟨m, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (r2 T aux_sym_1120 ne).resolve_left aux_sym_6833
    exact aux_sym_10349.mono w (fun l k => aux_lem_26520 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (aux_sym_3657 l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.aux_sym_425.four false) (G.aux_sym_425.four false) hY (e0.trans aux_sym_2187) aux_sym_1120 s0 s0 aux_sym_5336 aux_sym_5555)

theorem aux_sym_522 : auxDef_2002 := by
  intro _ _ _ aux_sym_3181 bp ind us aux_sym_6766 aux_sym_1028 aux_sym_2347 aux_sym_10044 aux_sym_425 gp aux_sym_4680 aux_sym_3763 aux_sym_10700 en ch aux_sym_10007 D c₀ d _
  obtain ⟨c1, h1⟩ := aux_sym_6178 aux_sym_3181 bp ind us aux_sym_6766 aux_sym_1028 aux_sym_10044 ch D c₀
  obtain ⟨c2, h2⟩ := aux_sym_62 aux_sym_2347 aux_sym_425 gp aux_sym_4680 aux_sym_10700 en aux_sym_10007 D c₀
  obtain ⟨_, aux_sym_3763⟩ := aux_sym_3763 D
  refine ⟨(c1 + 2) * c2 + 2, fun g R e _ X h S Γ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 => ?_⟩
  obtain ⟨r, y, n, β, aux_sym_5201, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7
  refine ⟨r, y, n, β, aux_sym_5201, T, hP, fun s hs U N v K κ aux_sym_8407 aux_sym_6691 aux_sym_5404 => or_iff_not_imp_left.2 fun aux_sym_4595 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have aux_sym_6200 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ aux_sym_6200 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ aux_sym_6200 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 2 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.aux_sym_192 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (aux_lem_4935 α aux_sym_8407)
    ((aux_sym_3763 U _ N v (L.aux_lem_4423 aux_sym_8407.1) aux_sym_6691).2.2 _ α.2) (aux_sym_5404.trans (Real.exp_le_exp.2 hXY)) fun k => aux_sym_4595 (aux_lem_30828 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (aux_sym_3653 α.1 (R.pt false s.2.1) ▸ aux_lem_28701 α⁻¹ k))
  have aux_sym_8738 : ∀ i z, aux_sym_47 (α * (κ i)⁻¹).1 (aux_sym_47 (κ i).1 z) = aux_sym_47 α.1 z := fun i z => (aux_sym_10662 _ _ _).trans (congrArg _ (aux_sym_3653 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, aux_sym_10349 ((X ^ c1 + K) ^ c2) fun l => (∃ b, AuxNs6770 D (fun u => R.pt false (β i u).1) b ∧
      AuxNs6770 D (fun u => R.pt true (β i u).1) (aux_sym_47 (κ i).1 b)) → R.pt true s.2.1 ≠ aux_sym_47 (κ i).1 (R.pt false s.2.1) →
      ∀ v', aux_sym_907 K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (aux_sym_3555 l v) v' (κ i) (T i) γ true := fun i => by
    refine aux_sym_10349.aux_lem_508 p0 fun ⟨b, l1, aux_sym_1247⟩ => aux_sym_10349.aux_lem_508 p0 fun ne => aux_sym_10349.mono le_rfl (fun l k v' => ?_)
      ((H i).1 (aux_sym_47 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine aux_lem_26520 (fun γ q => ?_) cc (k (aux_sym_3555 l (α * (κ i)⁻¹).1.1 * v' * aux_sym_3555 l (α * (κ i)⁻¹).1⁻¹.1))
      have := eq_of_zmod_lem_54 l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have aux_sym_1771 : ∀ γ : D.aux_sym_5807 3, Continuous (aux_sym_47 γ.1) := fun γ => (L.aux_sym_7426 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => aux_sym_47 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.aux_sym_1028 i).2 (t * I) (by simpa [AuxNs14] using ht), rfl⟩), fun _ => aux_sym_9938 α l1.1⟩
      cases j
      · exact ((aux_sym_1771 α).tendsto _).comp l1.2
      · have := ((aux_sym_1771 (α * (κ i)⁻¹)).tendsto _).comp aux_sym_1247.2
        rw [aux_sym_8738] at this
        exact this
    · rintro (_ | _)
      · exact aux_lem_27914 α ((hE i false).2 b l1)
      · have := aux_lem_27914 (α * (κ i)⁻¹) ((hE i true).2 _ aux_sym_1247)
        rw [aux_sym_8738] at this
        exact this
    · exact (aux_sym_3653 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (aux_sym_8738 i _).symm)).trans (aux_sym_3653 _ _))
  have A2 : ∀ i, aux_sym_10349 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 →
      ∀ v', aux_sym_907 K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (aux_sym_3555 l v) v' (κ i) (T i) γ false := fun i => by
    refine aux_sym_10349.aux_lem_508 p0 fun ne => aux_sym_10349.mono le_rfl (fun l k _ => aux_lem_26520 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (aux_eq_lem_6565 α _ _)).mpr (aux_lem_27914 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := eq_of_zmod_lem_54 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← aux_eq_lem_5339 l α.1.1, ← aux_eq_lem_5339 l (α.1.1 * v)] at this
    exact this
  refine aux_sym_10349.mono ?_ (fun l k i v' => ⟨fun x z => (k i).1 x z v', fun x => (k i).2 x v'⟩) (prime_exp_le_lem_3 _ _ A1 A2)
  have := hP.card
  calc (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr <;> linarith
    _ = _ := by rw [← pow_mul]; ring

end aux_sym_6671.aux_sym_4730.aux_sym_5800
