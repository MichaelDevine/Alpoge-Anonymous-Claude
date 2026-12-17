import Proofs.NumberField.NumberFieldMvpolyMatrix127
import Proofs.Matrix.MatrixSubmoduleSubmonoidNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.AuxNs1340
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric aux_sym_6671.aux_sym_4730.aux_sym_5800
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 prime_exp_le_lem_3)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.G (aux_lem_26520 exp_le_lem_26)
open AuxNs1671 (sumDef_94)

theorem of_prime_lem_113 {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, l.Prime → p l → p' l) : aux_sym_10349 W p → aux_sym_10349 W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l x (c l x y)⟩
theorem aux_lt_lem_718 {W : ℝ} {p : ℕ → Prop} (k : ℕ) : aux_sym_10349 W p → aux_sym_10349 (W + k * k) fun l => k < l ∧ p l := fun ⟨N, a, b, c⟩ =>
  ⟨N * k.factorial, Nat.mul_pos a k.factorial_pos, by
    rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul b (le_trans (by exact_mod_cast k.factorial_le_pow) (pow_le_pow_left₀ k.cast_nonneg
      (by linarith [Real.add_one_le_exp (k : ℝ)]) k)) (by positivity) (by positivity),
    fun l x y => ⟨not_le.1 fun z => y ((x.dvd_factorial.2 z).mul_left _), c l x fun z => y (z.mul_right _)⟩⟩
theorem aux_lem_10240 {n l m : ℕ} {G : Type} [Group G] {C : Set (aux_sym_5046 n ℤ)} {w} (c : w ∈ C) (o : G → aux_sym_5046 n ℤ) {P : aux_sym_5046 n ℤ → Prop}
    (h : (∀ γ, Commute (aux_sym_3555 l (o γ)) (aux_sym_3555 l w)) → l ∣ m) (k : ∀ u, ((∀ γ, Commute (aux_sym_3555 l (o γ)) (aux_sym_3555 l u)) → l ∣ m) → P u) : aux_sym_3574 C l P := by
  by_cases d : l ∣ m
  · exact .inl fun u => k u fun _ => d
  · exact .inr ⟨⨅ γ, LinearMap.eqLocus (LinearMap.mulLeft _ (aux_sym_3555 l (o γ))) (LinearMap.mulRight _ (aux_sym_3555 l (o γ))),
      ⟨w, c, fun z => d (h ((Submodule.mem_iInf _).1 z))⟩, fun u z => k u fun a => absurd ((Submodule.mem_iInf _).2 a) z⟩

theorem aux_sym_62 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_407 : auxDef_9569) (aux_sym_2347 : aux_sym_2883) (aux_sym_425 : auxDef_4949) (gp : auxDef_144) (aux_sym_4680 : auxDef_12405) (aux_sym_10700 : primeDef_73) (aux_sym_10007 : aux_sym_7279) (D : AuxStruct54) (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (aux_sym_953 g d e)) Γ A a Y, AuxStruct28 c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), auxDef_4041 D U (R.pt false s.2.1) → D.AuxNs244 U N v →
    ¬ aux_sym_270 D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ aux_sym_9687 R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      aux_sym_10349 ((Y + K) ^ c) fun l => aux_sym_3574 {w | sumDef_94 D (R.pt false s.2.1) v w} l fun w => ∀ v', aux_sym_907 K c fun γ : Γ =>
        aux_sym_3555 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * aux_sym_3555 l w = v' * aux_sym_3555 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (aux_sym_47 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      aux_sym_10349 ((Y + K) ^ c) fun l => aux_sym_3574 {w | sumDef_94 D (R.pt false s.2.1) v w} l fun w =>
        aux_sym_907 K c fun γ : Γ => Commute (aux_sym_3555 l (R.ρ false (γ * T * γ⁻¹)).1.1) (aux_sym_3555 l w) := by
  obtain ⟨c₁, aux_sym_2347⟩ := aux_sym_2347 D
  obtain ⟨c₂, aux_sym_10700⟩ := aux_sym_10700 D
  obtain ⟨c₃, fin⟩ := fin aux_sym_4680 gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := aux_le_lem_6685 aux_sym_5791 aux_sym_5655 aux_sym_407 D
  obtain ⟨h_step_17870, aux_sym_10007⟩ := aux_sym_10007 D c₀
  refine ⟨c₃ + (h_step_17870 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp aux_sym_10448 => ?_⟩
  have G := P.aux_sym_1573 aux_sym_425
  have hY := P.two
  have ms := aux_mem_lem_1889 (R := R) P.aux_sym_5928.1 hs
  have aux_sym_6833 : ¬ aux_sym_2857 (aux_sym_9687 R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := aux_sym_10007 g R Γ _ A a Y G hb
    refine aux_sym_10448 (aux_lem_30828 ?_ (en _ _ (hY.trans (aux_le_lem_10351 hY h_step_17870)) _ ms τ hτ U N v U' N' ha hp k h1 h2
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
  obtain ⟨r1, r2⟩ := aux_sym_10700 Γ _ _ A _ G.aux_sym_425 G.gen (e0.trans aux_sym_2187) _ ms U N v (L.aux_lem_4423 ha.1) hp s0 aux_sym_6833
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_step_17870 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b aux_sym_9404 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : AuxStruct242 (aux_sym_74 R Γ true) A _ := fun γ m => aux_sym_2926 true _ (P.eq γ m true) ((sz _ (aux_sym_9404.2 true) _ (m0 true) (aux_lem_7241 (q true)) _ l1
      ((sz _ (m0 false) _ (aux_sym_9404.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := r1 s1 ⟨b, aux_sym_9404⟩ ne
    refine of_prime_lem_113 w (fun l p k => aux_lem_10240 (G := Γ) aux_sym_5270 _ (aux_sym_3657 l p) fun u z v' => aux_lem_26520 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.aux_sym_425.four true) (G.aux_sym_425.four false) hY (e0.trans aux_sym_2187) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans aux_sym_2187)) s1 s0 aux_sym_5336 aux_sym_5555)
    obtain rfl : aux_sym_3555 l u = v' := by simpa using a 1
    exact a
  · have aux_sym_1120 := (aux_sym_2926 false _ q (hb.trans aux_sym_1247)).1
    obtain ⟨u, m, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := r2 T aux_sym_1120 ne
    exact of_prime_lem_113 w (fun l p k => aux_lem_10240 (G := Γ) aux_sym_5270 _ (aux_sym_3657 l p) fun u z => aux_lem_26520 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.aux_sym_425.four false) (G.aux_sym_425.four false) hY (e0.trans aux_sym_2187) aux_sym_1120 s0 s0 aux_sym_5336 aux_sym_5555)

theorem _root_.AuxNs1671.R.aux_lem_8878 (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_407 : auxDef_9569) (aux_sym_3181 : aux_sym_298.auxDef_1825) (bp : aux_sym_9078.aux_sym_6091.aux_sym_4503) (ind : aux_sym_9078.aux_sym_6091.auxDef_3543) (us : auxDef_8825)
    (aux_sym_6766 : mvpolySubgroupSubmonoidDef_4) (aux_sym_1028 : aux_sym_5368) (aux_sym_2347 : aux_sym_2883) (un : auxDef_10752) (aux_sym_10044 : complexDef_431) (aux_sym_425 : auxDef_4949) (gp : auxDef_144) (aux_sym_4680 : auxDef_12405) (ch : aux_sym_8136) (aux_sym_10007 : aux_sym_7279) : AuxNs1671.R.auxDef_11621 := by
  intro cg D c₀ d _
  obtain ⟨c1, h1⟩ := aux_sym_6178 aux_sym_3181 bp ind us aux_sym_6766 aux_sym_1028 aux_sym_10044 ch D c₀
  obtain ⟨c2, h2⟩ := aux_sym_62 aux_sym_5791 aux_sym_5655 aux_sym_407 aux_sym_2347 aux_sym_425 gp aux_sym_4680 (aux_sym_10700 lv aux_sym_2347 un aux_sym_4680 cg) aux_sym_10007 D c₀
  refine ⟨(c1 + 2) * c2 + 5, fun g R e _ X h S Γ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 => ?_⟩
  obtain ⟨r, y, n, β, aux_sym_5201, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7
  refine ⟨r, y, n, β, aux_sym_5201, T, hP, fun s hs U N v K κ aux_sym_8407 aux_sym_6691 => or_iff_not_imp_left.2 fun aux_sym_4595 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have aux_sym_6200 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ aux_sym_6200 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ aux_sym_6200 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.aux_sym_192 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (aux_lem_4935 α aux_sym_8407)
    (Ab.aux_lem_212 (aux_decl_416 α) aux_sym_6691) fun k => aux_sym_4595 (aux_lem_30828 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (aux_sym_3653 α.1 (R.pt false s.2.1) ▸ aux_lem_28701 α⁻¹ k))
  have aux_sym_8738 : ∀ i z, aux_sym_47 (α * (κ i)⁻¹).1 (aux_sym_47 (κ i).1 z) = aux_sym_47 α.1 z := fun i z => (aux_sym_10662 _ _ _).trans (congrArg _ (aux_sym_3653 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, aux_sym_10349 ((X ^ c1 + K) ^ c2) fun l => (∃ b, AuxNs6770 D (fun u => R.pt false (β i u).1) b ∧
      AuxNs6770 D (fun u => R.pt true (β i u).1) (aux_sym_47 (κ i).1 b)) → R.pt true s.2.1 ≠ aux_sym_47 (κ i).1 (R.pt false s.2.1) →
      aux_sym_3574 {w | sumDef_94 D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', aux_sym_907 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (aux_sym_3555 l w) v' (κ i) (T i) γ true := fun i => by
    refine aux_sym_10349.aux_lem_508 p0 fun ⟨b, l1, aux_sym_1247⟩ => aux_sym_10349.aux_lem_508 p0 fun ne => aux_sym_10349.mono le_rfl (fun l => aux_lem_23433 α fun w k v' => ?_)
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
  have A2 : ∀ i, aux_sym_10349 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → aux_sym_3574 {w | sumDef_94 D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', aux_sym_907 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (aux_sym_3555 l w) v' (κ i) (T i) γ false := fun i => by
    refine aux_sym_10349.aux_lem_508 p0 fun ne => aux_sym_10349.mono le_rfl (fun l => aux_lem_23433 α fun w k _ => aux_lem_26520 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (aux_eq_lem_6565 α _ _)).mpr (aux_lem_27914 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := eq_of_zmod_lem_54 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← aux_eq_lem_5339 l α.1.1, ← aux_eq_lem_5339 l (α.1.1 * w)] at this
    exact this
  refine of_prime_lem_113 ?_ (fun l p k => ?_) (aux_lt_lem_718 (n + n) (prime_exp_le_lem_3 _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ aux_sym_6200 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have aux_sym_7858 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) aux_sym_6200))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := aux_lem_117 (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => aux_lem_21005 fun a => aux_lem_21005 ((k.2 i).1 a), fun i => aux_lem_21005 (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩

end aux_sym_6671.aux_sym_4730.AuxNs1340
