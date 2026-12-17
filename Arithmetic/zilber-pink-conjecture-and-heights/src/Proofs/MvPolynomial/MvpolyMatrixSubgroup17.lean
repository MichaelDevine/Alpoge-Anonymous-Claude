import Proofs.MvPolynomial.MvpolyMatrixSubgroup7
import Proofs.MvPolynomial.MvpolyMatrixSubgroup20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 aux_sym_8690 aux_sym_8070 AuxNs1120 aux_sym_6607 aux_iff_lem_1861 mem_of_complex_lem_128 aux_mem_lem_199 aux_le_lem_7719 prime_exp_le_lem_3)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_4729.AuxNs4961 (aux_sym_2926)
variable {D : AuxStruct54} {c c₀ c₁ c₂ c₃ c₄ h_step_17870 C : ℕ}
open aux_sym_9078.aux_sym_6091.G (aux_lem_26520 exp_le_lem_26)
def auxDef_2767 (D : AuxStruct54) (c₁ c₂ : ℕ) := aux_sym_2926 fun h : auxDef_12405 ∧ auxDef_144 => fin h.1 h.2 D c₁ c₂
def auxDef_9421 (D : AuxStruct54) (c₀ : ℕ) := aux_sym_2926 fun h : (aux_sym_2883 ∧ auxDef_4949 ∧ auxDef_144) ∧ auxDef_12405 ∧ AuxNs2308 ∧ auxDef_11421 ∧ aux_sym_7279 =>
  aux_sym_62 h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 D c₀

theorem aux_sym_6191 (aux_sym_4680 : aux_sym_4729.H.auxDef_9814 D c₃) (gp : aux_sym_4729.H.auxDef_9881 D.n c₄) : auxDef_2767 D c₁ c₂ (c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) + c₄) := by
  have hc := aux_sym_4729.H.aux_decl_80 (K := c₁ * c₂ + c₁ * (c₃ + 1)) (a := c₁ * c₂ + c₁ * (c₃ + 1)) (by push_cast; exact le_rfl) (c₄ + 1)
  generalize c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) = c at hc ⊢
  refine fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 aux_sym_1112 => ?_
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
theorem aux_lem_5119 (aux_sym_425 : auxDef_4949) (aux_sym_2347 : aux_sym_4729.H.auxDef_3109 D c₁) (aux_sym_10700 : aux_sym_4729.H.auxDef_2323 D c₂) (fin : auxDef_2767 D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : aux_sym_4729.H.auxDef_7555 D c₄) (aux_sym_10007 : aux_sym_4729.H.auxDef_11606 D c₀ h_step_17870) : auxDef_9421 D c₀ (c₃ + (h_step_17870 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN aux_sym_10448 => ?_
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
theorem aux_lem_32178 {c1 c2 : ℕ} (h1 : auxDef_1072 D c₀ c1) (h2 : auxDef_9421 D c₀ c2) (d : Type) [Fintype d] :
    aux_sym_4729.H.auxDef_12266 D c₀ d ((c1 + 2) * c2 + 2) := by
  obtain ⟨_, aux_sym_3763⟩ := Ab.aux_sym_3763 L.aux_lem_8125 D
  refine fun g R e _ X h S Γ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 => ?_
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
theorem aux_lem_8878 : aux_sym_4729.H.auxDef_11621 := fun aux_sym_3181 bp two ind aux_sym_425 g1 D R c₀ d _ z aux_sym_7933 => by
  have aux_sym_8675 := z.aux_sym_7269
  obtain ⟨⟨_, l1, eq⟩, ⟨_, aux_sym_1247, aux_sym_4680⟩, ⟨_, aux_sym_2187, gp⟩, ⟨_, aux_sym_3490, aux_sym_10700⟩, ⟨_, aux_sym_10256, en⟩, ⟨_, aux_sym_6523, ch⟩, _, aux_sym_2344, aux_sym_10007⟩ := g1 D R c₀ z aux_sym_7933
  obtain ⟨_, h_step_23250, bp⟩ := aux_sym_4729.H.aux_decl_580 (bp R aux_sym_8675)
  obtain ⟨_, aux_sym_5791, two⟩ := aux_sym_4729.H.aux_decl_580 (two R aux_sym_8675)
  obtain ⟨_, aux_sym_5655, us⟩ := z.us
  refine ⟨_, ?_, aux_lem_32178 (aux_lem_29939 aux_sym_3181 ind bp (aux_lem_4140 two) ch (aux_lem_1312 us) (aux_lem_18192 us) (aux_lem_25059 _ _ _))
    (aux_lem_5119 aux_sym_425 eq aux_sym_10700 (aux_sym_6191 aux_sym_4680 gp) en aux_sym_10007) d⟩
  clear eq aux_sym_4680 gp aux_sym_10700 en ch aux_sym_10007 bp two us
  repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675
end aux_sym_6671.aux_sym_4730.aux_sym_5800
