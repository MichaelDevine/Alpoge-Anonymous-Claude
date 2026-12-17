import Proofs.MvPolynomial.MvpolyPolyMatrix3
import Proofs.MvPolynomial.MvpolyMatrixComplexLe15
import Proofs.MvPolynomial.MvpolyMatrixSubmodule75
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly158
import Proofs.MvPolynomial.MvpolyMatrixComplex90
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)

theorem aux_lem_1950 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (uniq : mvpolySubgroupComplexDef_8) (aux_sym_7063 : aux_sym_6091.auxDef_13956) (move : auxDef_899) (two : auxDef_4554) (aux_sym_10448 : aux_sym_5618) (ch : aux_sym_8136)
    (R₀ : ℕ) (hR₀ : aux_sym_3620.aux_sym_6058 R₀) : ∃ C : ℕ, C ≤ aux_sym_3620.E 2 R₀ ∧ ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (aux_sym_953 G d e)) (Γ : Subgroup (aux_sym_5458 G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : complexDef_360 G → complexDef_360 G') (π : Γ →* aux_sym_5458 G'),
    MvpolySubgroupComplexStruct6 h S Γ → SubgroupComplexNormStruct2 S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (aux_sym_1389 h b o).Finite → (aux_sym_1389 h b o).Nonempty →
    complexNormDef_29 (aux_sym_1389 h b o) ρ → 1 ≤ Y → ((aux_sym_1389 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → subgroupFinsetCardDef Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → AuxNs473 G e) (a : aux_sym_10005 G') (k : ℕ), a.aux_decl_7 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', AuxNs1675 AuxStruct17 k a a' ∧ a'.β a'.c = auxDef_2809 (π γ) (f q.1) := by
  classical
  obtain ⟨C, k₁, two⟩ := two R₀ hR₀
  refine ⟨6 * C + 11, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 1) k₁)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_step_55190 hρ h_step_9405 ⟨q₀, hq₀⟩ hj => ?_⟩
  clear k₁ hR₀
  have aux_sym_3836 : aux_sym_6091.aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := complex_exists_lem_14 h_step_14905 hc uniq aux_sym_7063 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ aux_sym_7136 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [aux_sym_7136]
  let act := complexDef_652 h_step_14905 hc b o
  let el : aux_sym_7136 S b o Set.univ → aux_sym_10005 G' := fun p => ⟨p.1.1, infDist p.1.1 (aux_sym_1389 h b o), fun t => f (σ p.1 t).1⟩
  let r : aux_sym_7136 S b o Set.univ → aux_sym_7136 S b o Set.univ → Prop := fun p q =>
    AuxNs1120 (aux_sym_1389 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : aux_sym_7136 S b o Set.univ) s, AuxNs1675 (AuxNs1120 (aux_sym_1389 h b o)) k x.1.1 s →
      ∃ y : aux_sym_7136 S b o Set.univ, y.1.1 = s ∧ AuxNs1675 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, aux_sym_6607.1 hs, aux_sym_6607.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := aux_iff_lem_1861.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.aux_lem_556 hP hn)⟩, rfl, aux_iff_lem_1861.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, aux_sym_9572, -, aux_sym_9278⟩ := h_step_9405 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (aux_sym_7136 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : aux_sym_7136 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) aux_sym_9572, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : aux_sym_7136 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := aux_sym_10448 Γ (aux_sym_7136 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ aux_sym_8070 (aux_sym_1389 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_step_55190 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' aux_sym_3836 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := aux_sym_9278 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have aux_sym_6438 : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨aux_sym_10825, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (aux_sym_1389 h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have aux_sym_3759 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (aux_sym_1389 h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : aux_sym_7136 S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).aux_decl_7 := fun x hx =>
    ⟨lt_of_complex_lem_31 hP hn (H1 _ x.2).1.1.1, hf.aux_sym_5420.comp (complex_lem_293 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, AuxNs1675 r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ AuxNs1675 AuxStruct17 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← aux_sym_6607.1 hy]; exact ⟨by simpa using aux_sym_3759, aux_sym_6607.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := aux_iff_lem_1861.1 hy
      obtain ⟨a3, aux_sym_6438⟩ := ih (by omega) x a1
      have aux_sym_6135 := (lipschitz_infDist_pt (aux_sym_1389 h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at aux_sym_6135
      have aux_sym_1912 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have aux_sym_8407 := a2.1.2.2
        have aux_sym_6691 := min_le_left (infDist x.1.1 (aux_sym_1389 h b o)) (infDist y.1.1 (aux_sym_1389 h b o))
        have aux_sym_5404 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at aux_sym_5404
        have aux_sym_9087 : 0 ≤ infDist x.1.1 (aux_sym_1389 h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 aux_sym_6135).1, norm_nonneg x.1.1]
      exact ⟨aux_sym_1912, aux_iff_lem_1861.2 ⟨_, aux_sym_6438, ok x (a3.trans (up k (by omega))), ok y (aux_sym_1912.trans (up _ hk)), a2.1.2.2, aux_sym_6135,
        fun t ht => congrArg (fun q : AuxNs473 G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, AuxNs1675 r K f₀ (γ • x) → AuxNs1675 AuxStruct17 (K + 1) (el f₀) ((el x).map (auxDef_2809 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine aux_iff_lem_1861.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.aux_sym_2144 γ _ ((H1 _ x.2).2.1 t ht)
    have aux_sym_6438 : σ (x.1.1, aux_sym_5466 γ.1 x.1.2) t = aux_sym_5466 γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, aux_sym_5466 γ.1 x.1.2) t).1 = auxDef_2809 (π γ) (f (σ x.1 t).1)
    rw [aux_sym_6438]
    exact a3
  have aux_sym_10678 : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := aux_sym_3759.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ aux_sym_10678, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ aux_sym_10678 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (aux_sym_10825.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : AuxNs473 G e => auxDef_2809 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

theorem aux_lem_18624 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_3181 : aux_sym_5475.auxDef_1825) (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (aux_sym_7749 : aux_sym_5475.mvpolySubgroupComplexDef_14) (uniq : mvpolySubgroupComplexDef_8) (aux_sym_7063 : aux_sym_6091.auxDef_13956)
    (move : auxDef_899) (two : auxDef_4554) (aux_sym_10448 : aux_sym_5618) (h_step_25615 : mvpolyComplexEvalDef_7) (h_step_23970 : mvpolyComplexDistDef_7) (h_step_14660 : mvpolyComplexEventuallyDef_9) (aux_sym_2090 : distNormDef) (aux_sym_2347 : aux_sym_2883) (ch : aux_sym_8136)
    (ind : auxDef_3543) (bp : mvpolyComplexDistDef_8) : mvpolySubgroupSubmonoidDef_3 := by
  classical
  intro R₀ hR₀
  obtain ⟨c₁, k₁, bp⟩ := bp R₀ hR₀
  obtain ⟨C, k₂, short⟩ := aux_lem_1950 h_step_14905 aux_sym_10084 uniq aux_sym_7063 move two aux_sym_10448 ch R₀ hR₀
  obtain ⟨c, k₃, hc⟩ := aux_le_lem_5013 c₁ C 0
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) k₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G G' d e _ _ X h S Γ f π hX aux_sym_2965 hz hS hcon hO hf => ?_⟩
  clear k₁ k₂ k₃ hR₀
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, aux_sym_8036, hD, ho, hfin, hnon, hcard, hsep, aux_sym_8683⟩ :=
    bp d h X hX aux_sym_2965 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := aux_sym_8036 a (mem_ball_self hε) I aux_mem_lem_199
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_step_40752 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_step_35208 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have aux_sym_2909 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_step_40752 h_step_35208 aux_sym_2909 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖aux_sym_7026 r a I‖ ≤ Real.exp Y := by
    have := norm_exp_le_of_complex_lem_6 (aux_sym_8683 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_step_40752)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_exp_le_of_complex_lem_6 (aux_sym_8683 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (aux_sym_7026 r a I + o) (aux_sym_7026 r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_step_40752]
  have aux_sym_2778 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp aux_sym_2909
  have h_step_28263 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have aux_sym_9215 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_step_20990 : ‖aux_sym_7026 r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_step_6258, hc0, hR, hk, h_step_16590, h_step_39849, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_step_40752))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (aux_sym_3181 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (of_mvpoly_complex_lem_59 h_step_14905 hS aux_sym_10084 h_step_25615 h_step_23970 h_step_14660 hcon.isPreconnected hD ho)
  have h_step_10441 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have aux_sym_9068 := (exp_le_lem_339 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ aux_sym_7103 G' := h_step_6258.2.2 (by rw [hc0]; exact mem_ball_self h_step_6258.1)
  obtain ⟨ε', hε', h_step_42453⟩ := aux_sym_5040 h_step_14905 hS aux_sym_2090 hf hb h_step_20990
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have h_step_26692 := aux_sym_8036 y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : aux_sym_7026 r y I ∈ ball (aux_sym_7026 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have h_step_45986 : ∀ u ∈ AuxNs14, ‖aux_sym_7026 r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (aux_sym_7026 r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, aux_lem_1349, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖aux_sym_7026 r a I‖ := norm_le_pi_norm (aux_sym_7026 r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_step_16030, h_step_42392⟩ := aux_sym_2103 h_step_14905 aux_sym_7749 uniq hS hO h_step_26692
  obtain ⟨T₀, hT₀, hTS, h_step_44808⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AuxNs364 S r y β ∧ β I = aux_sym_5466 γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : complexDef_360 G' → complexDef_360 G''), AnalyticOnNhd ℂ F (aux_sym_7103 G') → Set.MapsTo F (aux_sym_7103 G') (aux_sym_7103 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', aux_sym_7858⟩ := h_step_42453 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_step_16030 I aux_mem_lem_199 _ (hS.aux_sym_940 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := aux_sym_2347 G''
    have m1 : f (aux_sym_5466 γ.1 q').1 ∈ aux_sym_7103 G' :=
      hf.mem (aux_sym_7026 r a I, aux_sym_5466 γ.1 q') (hS.aux_sym_940 γ.1 γ.2 _ hq') (show ‖aux_sym_7026 r a I‖ ≤ _ by linarith)
    have aux_sym_1112 : f (β I).1 ∈ aux_sym_7103 G' := hf.mem _ (hβ.2 I aux_mem_lem_199) (h_step_45986 I aux_mem_lem_199)
    obtain ⟨aux_sym_9003, aux_sym_6212⟩ := ((ch _ k a₀ h_step_6258).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ aux_sym_9003).1 _ aux_sym_6212).2.1
    have aux_sym_8197 : f (aux_sym_5466 γ.1 q').1 = auxDef_2809 (π γ) (f q'.1) := hf.aux_sym_2144 γ (aux_sym_7026 r a I, q') hq'
    rw [hc0, e0, ← aux_sym_8197] at e2
    have aux_sym_755 := aux_sym_7858 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at aux_sym_755
    have aux_sym_6595 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ h_step_10441 e2).2.2.1 3 _ zero_le_three aux_sym_755
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' aux_sym_1112)).2 _ (by linarith) aux_sym_6595).2.1 _ aux_sym_9068
  choose β γ hγ hβ h_step_45110 h_step_8540 using h1
  have h2 := fun i => (h_step_42392 _ (hβ i)).2
  choose aux_sym_5201 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, aux_sym_5201, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, h_step_26692, hT₀, hβ, fun β' hβ' => ?_, h_step_16030, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, h_step_45986, by linarith, h_step_6258, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_step_16590, h_step_39849,
    fun m Q hQ hm => aux_lem_32701 (aux_sym_8683 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_step_8540⟩
  have hq := hβ'.2 I aux_mem_lem_199
  obtain ⟨δ, hδ, hmem⟩ := h_step_44808 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (h_step_42392 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_step_45110, Equiv.symm_apply_apply, ← eq_of_complex_lem_116 h_step_14905 hS _ hδ hq, eq_of_complex_lem_419 h_step_14905 hS (Γ.mul_mem (hγ _) hδ) hq]

open aux_sym_9078.aux_sym_10572
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (aux_decl_967 SubmoduleSubmonoidComplexStruct expDef_67)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_25055 {g r R₀ : ℕ} (hR₀ : aux_sym_3620.aux_sym_6058 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) : AuxStruct153 (g + g + (r + r)) (aux_sym_3620.E 1 R₀) :=
  ⟨hR₀.E 1, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hr)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hg)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hr)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))⟩

set_option maxHeartbeats 1000000 in
theorem aux_lem_29939 (en : auxDef_8332) (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_3338 : complexDef_123) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (ht : auxDef_4982)
    (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) (aux_sym_2347 : aux_sym_2883) (ch : aux_sym_8136) (aux_sym_10044 : complexDef_431) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251)
    (aux_sym_629 : auxDef_5463) (aux_sym_7003 : mvpolySubgroupSubmonoidDef_3) (h_step_48867 : mvpolySubgroupComplexDef_2) (aux_sym_10007 : expDef_67) : mvpolySubmonoidCardDef := by
  intro g r c₀ d _ R₀ hR₀ hg₀ hr₀ k₀ _
  have hF₀ := aux_lem_25055 hR₀ hg₀ hr₀
  obtain ⟨c₁, k₁, aux_sym_7003⟩ := aux_sym_7003 R₀ hR₀
  obtain ⟨c₂, k₂, g2⟩ := N.aux_le_lem_10167 l1 aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_3185 g r _ (hF₀.mono (by omega))
  obtain ⟨c₃, k₃, aux_sym_8244⟩ := N.aux_le_lem_10167 l1 aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_3185 (g + g) (r + r) _ hF₀
  obtain ⟨c₄, k₄, aux_sym_10007⟩ := aux_sym_10007 (g + g) (r + r) c₀ _ hF₀ (aux_sym_3620.aux_sym_8093 1 k₀)
  obtain ⟨C, h_step_22847, hC, aux_sym_6869⟩ := N.aux_le_lem_9161 aux_sym_1247 en (g + r) _ (hF₀.mono (by omega))
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_22847
  obtain ⟨c, h_step_1136, hc⟩ := N.aux_le_lem_5357 c₀ c₁ (c₂ + c₃ + 1) c₄ C (aux_sym_3620.E 31 R₀) (hR₀.E 31) (aux_sym_3620.aux_sym_8093 31 k₀) (aux_sym_3620.up k₁) (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) (aux_sym_8258 k₂))
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) (aux_sym_8258 k₃))
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))
    (aux_sym_3620.up (aux_sym_8258 k₄)) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 h_step_22847)
  refine ⟨c, aux_sym_3620.up (aux_sym_8258 h_step_1136), fun X e _ h S Γ ρ hX hz aux_sym_3836 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h_step_22847 h_step_1136 hF₀ hg₀ hr₀ hR₀
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_step_16576⟩ := complex_lem_81 aux_sym_3836 aux_sym_1247 aux_sym_10256 aux_sym_4350 aux_sym_725 h_step_14905 aux_sym_3338 aux_sym_5150 ht aux_sym_9236 mon aux_sym_4147 aux_sym_1112 aux_sym_9946 aux_sym_629 h_step_48867
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, aux_sym_6910⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have aux_sym_10764 := fun p (hp : p ∈ S) => mem_of_norm_exp_lem aux_sym_3836 aux_sym_9946 aux_sym_629 hp hW
  obtain ⟨s, y, n, β, aux_sym_5201, T, A, b, o, σ, a, k, P0, h_step_45986, h_step_16836, h_step_6258, hc0, hR, h_step_16590, h_step_39849, aux_sym_8683, hgen, hk, hch, hE⟩ :=
    aux_sym_7003 _ _ d e X h S Γ (aux_sym_2184 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' aux_sym_3836.size hz aux_sym_3836.aux_sym_5928 aux_sym_3836.conn aux_sym_3836.fld_984
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ aux_sym_5808 _ by
        rw [aux_eq_lem_6991, aux_sym_6910]; exact aux_lem_25358 (aux_sym_3836.aux_sym_7739 p hp).1 (aux_lem_7791 (aux_sym_10764 p hp h2).1), fun γ p hp => by
        show _ = aux_sym_1184 (aux_sym_47 γ.1.1 (sym (aux_sym_2184 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [aux_eq_lem_6991, up, (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 (aux_lem_23150 aux_sym_3836 aux_sym_629 γ) (aux_sym_3836.aux_sym_7739 p hp).1).2.2 _ (of_complex_lem_378 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← aux_sym_6910] at aux_sym_10764 hY
  have aux_sym_7933 : 0 ≤ lam := by rw [aux_sym_6910]; positivity
  clear aux_sym_6910
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have aux_sym_3129 : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have aux_sym_6691 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have aux_sym_3452 : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have aux_sym_5336 : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have aux_sym_5270 : 0 ≤ K := by linarith
  have aux_sym_5555 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le aux_sym_5336 aux_sym_5336
  have h_step_17002 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le aux_sym_5555 aux_sym_5555
  have aux_sym_6175 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (aux_lem_14521 (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → complexDef_360 (aux_sym_4202 g r) → complexDef_360 (g + r) := fun j v => aux_decl_508 (aux_sym_9982 j) (aux_sym_2184 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (aux_sym_2646 j v) := fun j v => by
    simp only [F]; rw [aux_eq_lem_1417, aux_eq_lem_6991, aux_eq_lem_9682]; rfl
  have cF : ∀ j v, F j v = aux_sym_1184 (up (lam + 1) (aux_sym_2646 j v)) := fun j v => by rw [← sF, ((aux_sym_4350 _).2.1 _).1]
  have aux_sym_624 : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (complex_analytic_lem_134 _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (aux_sym_2646 j p.2.1) ∈ aux_sym_5808 (g + r) := fun p hp h2 j =>
    aux_lem_25358 (aux_sym_9624 aux_sym_3836 aux_sym_629 hp j) (aux_lem_7791 ((aux_sym_10764 p hp h2).2 j))
  have aux_sym_8653 : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (aux_sym_2646 j (auxDef_2809 γ.1 p.2.1)) = aux_sym_47 (ρ j γ).1 (up (lam + 1) (aux_sym_2646 j p.2.1)) :=
    fun p hp γ j => by
      rw [aux_eq_lem_6409 aux_sym_3836 h_step_14905 aux_sym_629 γ hp, up, up, (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 ((aux_sym_3836.grp γ).2.2 j) (aux_sym_9624 aux_sym_3836 aux_sym_629 hp j)).2.2 _ (of_complex_lem_378 _)]
  have h_step_13205 : ∀ i, ∀ u ∈ AuxNs14, (aux_sym_7026 s y u, β i u) ∈ S := fun i => (P0.aux_sym_1028 i).2
  have hM := fun i j => aux_sym_10044 (g + r) (aux_sym_5201 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (aux_sym_624 j _).comp (complex_lem_293 (P0.aux_sym_1028 i).1 u hu))
    (fun u hu => show sym _ ∈ aux_sym_5808 _ by rw [sF]; exact mF _ (h_step_13205 i u hu) (h_step_45986 u hu) j) (P0.aux_sym_5201 i).1 (aux_lem_16054 aux_sym_3836 j _)
    fun u hu => by
      rw [(P0.aux_sym_5201 i).2.2 u hu, auxDef_2809, sF, cF]
      exact congrArg aux_sym_1184 (aux_sym_8653 _ (h_step_13205 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := h_step_39849 0 (mem_ball_self h_step_6258.1)
  have r₀ := aux_sym_8683 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα h_step_54163 using (aux_sym_3836.aux_sym_4329 W (by linarith) _ h₀ r₀).2
  replace h_step_54163 : ∀ j, aux_sym_5701 (Real.exp V₀) (aux_sym_8744 (aux_sym_47 (α j).1 (aux_sym_2646 j (σ 0).1))) := fun j =>
    aux_lem_804 (h_step_54163 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, aux_sym_2646 j (σ 0).1 ∈ aux_sym_10858 g r := aux_sym_9624 aux_sym_3836 aux_sym_629 h₀
  have s₀ : ∀ j, up (lam + 1) (aux_sym_2646 j (σ 0).1) ∈ aux_sym_5808 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) aux_sym_6691 aux_sym_3452 ((aux_sym_10764 _ h₀ n₀).2 j) (h_step_54163 j)
  have h_step_16094 : ∀ i j (κ : aux_sym_5458 (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (aux_sym_2646 j (σ 0).1))
      (aux_sym_47 κ.1 (up (lam + 1) (aux_sym_2646 i (σ 0).1))) → aux_sym_5701 (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    aux_lem_804 (aux_sym_6869 _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_step_17002 (f₀ i) (f₀ j) a) fin
  have h_step_13270 : ∀ i j, up (lam + 1) (aux_sym_2646 j (β i I).1) ∈ aux_sym_5808 (g + r) := fun i => mF _ (h_step_13205 i I aux_mem_lem_199) (h_step_45986 I aux_mem_lem_199)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (aux_sym_2646 j (σ 0).1)) (up (lam + 1) (aux_sym_2646 j (β i I).1)) := fun i j => by
    have := hE i _ (aux_decl_508 (aux_sym_9982 j)) (fun v _ => complex_analytic_lem_134 _ v) (aux_lem_1065 (aux_injective_lem_331 j))
    rw [h_step_16590] at this
    refine aux_lem_18997 ?_ (s₀ j) (h_step_13270 i j) aux_sym_6175
    rw [← sF, ← sF]; exact this
  have aux_sym_4428 : ∀ i, (aux_sym_5201 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (exp_le_lem_339 0 (aux_sym_5201 i) _ (by push_cast; linarith) (by linarith [(P0.aux_sym_5201 i).2.1])).2
  have e2 : ∀ i j b, complexTendstoNhdsDef (fun u => aux_sym_2646 j (β i u).1) b → up (lam + 1) b ∈ aux_sym_5808 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (aux_sym_2646 j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := tendsto_nhds_mem_of_complex_lem lam hb fun u hu => (aux_sym_10764 _ (h_step_13205 i u hu) (h_step_45986 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (aux_sym_1184 (up (lam + 1) b)) ⟨show sym _ ∈ aux_sym_5808 _ by rwa [aux_eq_lem_13595 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, aux_eq_lem_13595 a1.1] at this
    exact ⟨a1, aux_lem_4045 (e1 i j) (aux_lem_18997 this (h_step_13270 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((aux_sym_5201 i : ℝ) - 2)]) (aux_sym_4428 i))) aux_sym_5270 aux_sym_5270⟩
  obtain ⟨δ, hδ, -, h_step_48822⟩ := (aux_sym_629 g r g r).2.1 _ _ (hα false) (hα true)
  have aux_sym_8429 : ∀ p ∈ S, aux_sym_47 δ.1 (sym p.2.1) = aux_sym_2836 (aux_sym_47 (α false).1 (aux_sym_2646 false p.2.1)) (aux_sym_47 (α true).1 (aux_sym_2646 true p.2.1)) :=
    fun p hp => by rw [← h_step_48822 _ (aux_sym_9624 aux_sym_3836 aux_sym_629 hp false) _ (aux_sym_9624 aux_sym_3836 aux_sym_629 hp true), ← (aux_sym_3836.aux_sym_7739 p hp).2]
  have sh : ∀ t, aux_decl_967 (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_step_16590, aux_decl_967, aux_eq_lem_6991, aux_eq_lem_180]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := aux_sym_10007 Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, aux_sym_3452.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (aux_sym_3836.aux_sym_7739 p hp).1,
      fun γ => ⟨aux_lem_23150 aux_sym_3836 aux_sym_629 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, aux_sym_3836.aux_sym_5928.aux_sym_940 γ.1 γ.2 p hp, aux_sym_7254 aux_sym_3836 h_step_14905 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_step_16576 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_step_6258, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := h_step_39849 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (aux_sym_3836.aux_sym_4329 _ (by linarith) _ hξ (aux_sym_8683 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hδ (aux_sym_3836.aux_sym_7739 _ h₀).1).1
      have a2 := aux_sym_8244 _ (aux_sym_3836.aux_sym_7739 _ h₀).1 lam _ δ hδ aux_sym_6691 aux_sym_3452 (aux_sym_10764 _ h₀ n₀).1 (by
        rw [aux_sym_8429 _ h₀] at a1 ⊢
        rw [((aux_sym_629 g r g r).1 _ _).2.2 a1]
        exact of_complex_lem_539 (Real.exp_pos _).le (h_step_54163 false) (h_step_54163 true))
      show aux_sym_5701 _ (aux_sym_822 (sym (auxDef_2809 δ (a.β 0))))
      rw [aux_eq_lem_10794 aux_sym_4350 δ _ (h_step_6258.2.2 (by rw [hc0]; exact mem_ball_self h_step_6258.1)), h_step_16590, aux_eq_lem_6991]
      refine aux_lem_804 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, aux_sym_5201, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.aux_sym_1028, P0.all, P0.aux_sym_7575, P0.aux_sym_5201,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_step_16094 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, aux_sym_8407, aux_sym_5404⟩ := key
      refine ⟨aux_decl_967 (lam + 1) b, aux_mem_lem_1515 (aux_mem_lem_1075 aux_sym_8407) (of_complex_lem_378 _), ?_⟩
      refine (((continuous_lem_28.add continuous_const).tendsto b).comp aux_sym_5404).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, aux_eq_lem_180]
    · have hu : (t : ℂ) * I ∈ AuxNs14 := by simpa [AuxNs14] using ht
      show aux_sym_5701 _ (aux_sym_822 (sym (auxDef_2809 γ (F j (β i (t * I)).1))))
      rw [aux_eq_lem_10794 aux_sym_4350 γ _ (show sym _ ∈  aux_sym_5808 _ by rw [sF]; exact mF _ (h_step_13205 i _ hu) (h_step_45986 _ hu) j), sF]
      exact g2 _ (aux_sym_9624 aux_sym_3836 aux_sym_629 (h_step_13205 i _ hu) j) lam _ γ hγ (le_max_of_le_right aux_sym_6691) (le_max_of_le_right aux_sym_3452)
        ((aux_sym_10764 _ (h_step_13205 i _ hu) (h_step_45986 _ hu)).2 j) (aux_lem_804 a1 (le_max_left _ _))
  · have aux_sym_8803 : ∀ v : complexDef_360 (aux_sym_4202 g r), sym (aux_decl_508 (aux_sym_9982 j ∘ Fin.castAdd r) v) = aux_sym_358 (aux_sym_2646 j v) := fun v => aux_eq_lem_1417 _ v
    obtain ⟨b, aux_sym_8407, aux_sym_5404⟩ := (aux_sym_10044 g (aux_sym_5201 i) (fun u => aux_decl_508 (aux_sym_9982 j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (complex_analytic_lem_134 _ _).comp (complex_lem_293 (P0.aux_sym_1028 i).1 u hu))
      (fun u hu => show sym _ ∈ aux_sym_5808 _ by rw [aux_sym_8803]; exact (aux_sym_9624 aux_sym_3836 aux_sym_629 (h_step_13205 i u hu) j).2) (P0.aux_sym_5201 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg aux_sym_358 (aux_eq_lem_6409 aux_sym_3836 h_step_14905 aux_sym_629 (T i) (h_step_13205 i u hu) j)
        rw [(aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 ((aux_sym_3836.grp _).2.2 j) (aux_sym_9624 aux_sym_3836 aux_sym_629 (h_step_13205 i u hu) j)).2.1, h1] at a1
        rw [(P0.aux_sym_5201 i).2.2 u hu, auxDef_2809, aux_sym_8803]
        exact congrArg aux_sym_1184 a1).2.2.1 rfl
    exact ⟨sym b, aux_sym_8407, ((continuous_lem_28.tendsto b).comp aux_sym_5404).congr fun t => aux_sym_8803 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (aux_sym_2646 j (σ 0).1)) (aux_sym_47 (ρ j γ).1 (up (lam + 1) (aux_sym_2646 j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨aux_sym_9003, aux_sym_6212⟩ := ((ch _ k a h_step_6258).1 _ (hch γ hγ)).2.2 _ (aux_decl_508 (aux_sym_9982 j)) (fun v _ => complex_analytic_lem_134 _ v)
          (aux_lem_1065 (aux_injective_lem_331 j))
        have a2 : Eqv (2 ^ k) (sym (aux_decl_508 (aux_sym_9982 j) (a.β a.c))) (sym (aux_decl_508 (aux_sym_9982 j) (auxDef_2809 γ.1 (a.β a.c)))) :=
          ((ch _ k _ aux_sym_9003).1 _ aux_sym_6212).2.1
        rw [aux_eq_lem_1417, aux_eq_lem_1417, aux_eq_lem_10794 aux_sym_4350 _ _ (h_step_6258.2.2 (mem_ball_self h_step_6258.1)), hc0, h_step_16590, aux_eq_lem_6991, aux_eq_lem_9682] at a2
        have a3 : aux_sym_47 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (auxDef_2809 γ.1 (σ 0).1)) := by
          rw [aux_sym_7254 aux_sym_3836 h_step_14905 γ h₀]
          exact (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 (aux_lem_23150 aux_sym_3836 aux_sym_629 γ) (aux_sym_3836.aux_sym_7739 _ h₀).1).2.2 _ (of_complex_lem_378 _)
        rw [a3, aux_eq_lem_9682] at a2
        have aux_sym_6438 := (exp_le_lem_339 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have aux_sym_6135 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine aux_lem_18997 (κ := 2 ^ k) ?_ (s₀ j) (aux_eq_lem_14648 aux_sym_1247 _ (s₀ j)).1 (by nlinarith)
        rw [← aux_sym_8653 _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact aux_lem_4045 (aux_lem_4045 (e1 i j) (aux_lem_18997 a2 (h_step_13270 i j) (aux_eq_lem_14648 aux_sym_1247 _ (h_step_13270 i j)).1 (aux_sym_4428 i)) aux_sym_5270 aux_sym_5270)
          (aux_lem_6981 aux_sym_2347 (aux_lem_18997 (aux_lem_5075 (e1 i j)) (h_step_13270 i j) (s₀ j) (by nlinarith)) (h_step_13270 i j) (s₀ j) aux_sym_5555 _)
          (by linarith) (by linarith)
    refine ⟨h_step_16094 j j _ a1, h_step_16094 j j _ (aux_lem_5075 ?_)⟩
    have a2 := aux_lem_6981 aux_sym_2347 a1 (s₀ j) (aux_eq_lem_14648 aux_sym_1247 _ (s₀ j)).1 h_step_17002 (ρ j γ)⁻¹
    rwa [(aux_eq_lem_14648 aux_sym_1247 _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (aux_sym_47 κ.1 b) = aux_sym_47 κ.1 (up (lam + 1) b) from
      ((aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hκ h1.1).2.2 _ (of_complex_lem_378 _)).symm] at a3
    exact aux_lem_4045 a3 (aux_lem_6981 aux_sym_2347 (aux_lem_5075 a2) a1 (s₀ false) aux_sym_5555 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := aux_sym_1186
    simp only [← (aux_sym_3836.aux_sym_7739 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, aux_sym_6438, aux_sym_6135⟩ =>
      ⟨a3, B, fun i j => (aux_sym_6438 i j).trans (Nat.cast_le.2 this), aux_sym_6135⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast aux_sym_6544.trans (aux_lem_14521 (n := X ^ c) (by push_cast; linarith))
    simp only [← aux_sym_8429 p hp]
    exact le_trans aux_sym_9071 (Submodule.span_mono fun _ ⟨a3, B, aux_sym_6438, aux_sym_6135⟩ =>
      ⟨a3, B, fun i j => (aux_sym_6438 i j).trans (Nat.cast_le.2 this), aux_sym_6135⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (aux_sym_3836.aux_sym_7739 p hp).2, ← (aux_sym_3836.aux_sym_7739 q hq).2]
    exact aux_sym_9878 _ ⟨q, hq, rfl⟩

end aux_sym_2832.aux_sym_7288
