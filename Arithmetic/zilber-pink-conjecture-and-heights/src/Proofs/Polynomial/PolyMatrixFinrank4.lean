import Proofs.General.AuxLemmas1463
import Proofs.Matrix.MatrixFinrankRingHomExists
import Proofs.Polynomial.PolyMatrixCoprime

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Asymptotics aux_sym_6671.Z.AuxNs34
open aux_sym_7836 (aux_sym_83 aux_sym_10647 aux_sym_3395 aux_sym_225)
open W (Le AuxNs173 aux_sym_816)
open E (AuxStruct297)
open aux_sym_6671.aux_sym_2902 (aux_lem_30736 aux_lem_4726 aux_sym_6933 aux_sym_6724 aux_lem_21845)
theorem aux_lem_5256 (S : aux_sym_10109) (pf : aux_sym_7729) (aux_sym_2141 : aux_sym_8139) (aux_sym_10475 : complexDef_552) (aux_sym_10011 : auxDef_10340) (cls : auxDef_6581) (aux_sym_8472 : auxDef_5913) {D : AuxStruct54} {c : ℕ} (hc : aux_sym_4729.AuxNs301.C.auxDef_12875 S D c) :
    aux_sym_4729.AuxNs301.C.auxDef_11321 S D (2 * D.n ^ 2 + 2 * c + 4) := by
  replace hc := fun y a => hc y a
  refine fun X B N k x y p v E n w m ψ lv aux_sym_9982 h_step_42991 ho hX aux_sym_9577 st h o aux_sym_7269 => by_contra fun ne => ?_
  generalize S.C D = C at hc aux_sym_9982 h_step_42991 ho st h o
  obtain ⟨aux_sym_3759, aux_sym_5246, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (aux_sym_5404 C).full
  have aux_sym_6746 : ∀ i, D.AuxStruct153 N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(aux_sym_5404 C).aux_sym_5811 i, fun γ g => (aux_sym_7103.P.of_complex_lem_817 wt i).2 γ (aux_sym_2902.aux_sym_10111 aux_sym_5246 g)⟩
  obtain ⟨r, aux_sym_6612, aux_sym_4629⟩ := aux_sym_10475 D C N k₀ aux_sym_3759 aux_sym_5246 wt
  obtain ⟨e, f, e0, aux_sym_4243, hf⟩ := aux_sym_10011 D _ (C.θ 3) N k₀ w n B ψ aux_sym_6746 h r aux_sym_6612
  obtain ⟨cl, s, s1, s2, aux_sym_7098⟩ := cls D p E N v.hp.1 cp
  have nz := (aux_sym_5404 C).model.ne
  have aux_sym_1718 : ∀ g ∈ aux_sym_995 D p E N, aux_sym_816 g y ∈ D.X := fun g q => q.1.2 y h_step_42991.1
  have ac : ∀ (γ : aux_sym_5527 D.n) g, aux_sym_816 (aux_sym_3395 γ.1 * g) y = aux_sym_47 γ (aux_sym_816 g y) := fun γ g => (aux_lem_29333 (aux_sym_5088 γ) g y).trans (aux_eq_lem_7574 γ _)
  obtain ⟨-, j, -, aux_sym_10280, -⟩ := st 0 0 0 ⟨(aux_sym_10665.P.aux_sym_10006 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have aux_sym_5432 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le aux_sym_10280)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_2679 := ho.1
  have := pf p v k _ _ s (fun g => f (aux_sym_816 g y)) (fun g => C.θ 3 (aux_sym_816 g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) h_step_42991.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (aux_sym_1718 g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (aux_sym_373 (ρ := r * e) (by positivity) aux_sym_5432 n.cast_nonneg w.cast_nonneg aux_sym_9577 d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ aux_sym_5432.le (by linarith) _))) ?_).not_gt aux_sym_7269
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (aux_sym_1718 g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (aux_sym_2902.aux_sym_10111 aux_sym_5246 a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y h_step_42991.1 X g _ aux_sym_2679 ⟨nz y h_step_42991.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.aux_sym_3091.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := aux_sym_6215 C h_step_42991 hσ
  obtain ⟨u₀, h_step_48375⟩ := aux_sym_6215 C aux_sym_9982 hσ
  have aux_sym_2634 := hσ _ h_step_42991.2.2.1
  obtain ⟨f', h_step_34112, hf'⟩ := aux_sym_4629 σ y y u _ _ f aux_sym_2634 mu aux_sym_4243 fun x q => (hf x q).1
  generalize r * (e * n * w) = K at aux_sym_4243 h_step_34112 hf hf' ⊢
  obtain ⟨x', aux_sym_1372⟩ := aux_sym_1139 C aux_sym_3759 aux_sym_5246 mu x aux_sym_9982.1
  obtain ⟨γ, g, rfl, cg⟩ := aux_sym_7916 C aux_sym_3759 aux_sym_1372 h_step_48375
  obtain ⟨v', h_step_56152, aux_sym_3836⟩ := aux_sym_1372
  obtain ⟨α, j, a1, a2, a3, aux_sym_6438, l⟩ := st K _ f' ⟨h_step_34112.1, fun x q => by
      obtain ⟨x₁, aux_sym_1372⟩ := aux_sym_1139 C aux_sym_3759 aux_sym_5246 mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ aux_sym_1372
      exact aux_le_lem_9233 v ((congrArg₂ (Le _ K) t2 t1).mpr (aux_lem_6993 (of_ring_hom_complex_lem_24 (hf _ (C.wf _ _ _ _ aux_sym_1372.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [h_step_34112.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.aux_sym_9554.aux_lem_12720 aux_sym_6746 a q))]; rfl⟩
    (aux_sym_2141 D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      aux_sym_3759 aux_sym_5246 aux_sym_2634 h_step_56152 (fun i => by cases i; exacts [⟨aux_sym_4243, h_step_34112⟩, ⟨aux_sym_7250 (aux_sym_6746 _) K, aux_sym_7250 (aux_sym_6746 _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, aux_lem_30736 b aux_sym_3836⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (aux_sym_3705 g aux_sym_9982.1)).2.2 m fun δ a => by
        rw [← aux_sym_10665.P.aux_sym_10662]
        refine o _ (mul_mem (aux_sym_2902.aux_sym_10111 aux_sym_5246 a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, h_step_48375⟩ (aux_lem_30736 (aux_sym_6724 aux_sym_6933 ?_) cg)
        simpa using aux_sym_6724 (aux_sym_8451 a) (aux_sym_6933 (A := γ.1))))
  obtain ⟨g', q, aux_sym_1372⟩ := aux_sym_8472 D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, aux_sym_6438⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := aux_sym_7098 g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ aux_sym_1372
  have n1 := nz _ (aux_sym_1718 _ q)
  rw [ac, Z.aux_sym_9554.aux_lem_12720 aux_sym_6746 a (aux_sym_1718 _ (s2 q₀))] at t1 n1
  rw [ac, aux_sym_4243.2 δ a _ (aux_sym_1718 _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm
end aux_sym_6671.aux_sym_6966.Q
namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex aux_sym_6671.Z.AuxNs34
open aux_sym_7836 (AuxNs5604 AuxNs34 aux_sym_83 AuxNs57 aux_sym_3395)
open W (aux_sym_816 AuxNs173)
open aux_sym_2639 (aux_sym_3340 AuxNs3832 AuxNs5672)
theorem aux_le_lem_2905 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (S : aux_sym_10109) (aux_sym_10691 : aux_sym_9728.primeCoprimeFinsetDef) (h_step_50843 : aux_sym_9728.auxDef_1462) (pl : auxDef_1957) (cls : auxDef_6581) (aux_sym_6987 : aux_sym_10278.complexDef_477) {D₀ : AuxStruct54} (cr : aux_sym_10278.AuxNs363 D₀)
    {n c₁ c₂ c₃ : ℕ} (_ : D₀.n ≤ aux_sym_6930) (_ : c₁ ≤ aux_sym_6930) (_ : c₂ ≤ aux_sym_6930) (_ : c₃ ≤ aux_sym_6930) (aux_sym_6602 : aux_sym_4729.AuxNs301.C.auxDef_10854 S D₀ n c₁) (aux : aux_sym_4729.AuxNs301.C.auxDef_4108 S n c₂)
    (lp : aux_sym_4729.AuxNs301.C.auxDef_11321 S D₀ c₃) : ∃ c ≤ aux_sym_4729.A 30 aux_sym_6930, aux_sym_4729.AuxNs301.C.auxDef_3047 S D₀ n c := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_step_13067, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, _, he⟩ : ∃ e ≤ aux_sym_4729.A 20 aux_sym_6930, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + aux_sym_6060 U (aux_sym_6520 c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (aux_sym_4729.AuxNs4961.aeval_eval_le_lem ((4 * .X ^ 2 + .X + aux_sym_6060 .X (aux_sym_6520 c₂ .X + 1)) ^ c₂)).imp fun e h => ⟨h.1.trans (by
      simp only [aux_sym_6060, aux_sym_6520, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 (by with_reducible assumption) | exact aux_sym_4729.AuxNs4961.up (by with_reducible assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675), fun U q => le_of_eq_of_le ?_ (h.2 U q)⟩
    simp only [aux_sym_6060, aux_sym_6520, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  have aux_sym_10261 : 2 * D₀.n ^ 2 ≤ aux_sym_4729.A 2 aux_sym_6930 := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  generalize 2 * D₀.n ^ 2 = a at cls aux_sym_10261
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 aux_sym_5353 aux_sym_3843 aux_sym_10818 h_step_14252 _ cp hX st st' aux_sym_1303 aux_sym_1704
  obtain ⟨h_step_31792, aux_sym_9054, lv, aux_sym_5471, aux_sym_2908, aux_sym_966, ι, Y₀, h_step_15062, aux_sym_4378, hA⟩ := id s0
  have aux_sym_2163 : ∀ q, M.Coprime q → AuxNs34 q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have aux_sym_7466 := aux_sym_2163 p (Nat.coprime_mul_iff_right.1 cp).1
  have h_step_14353 := aux_sym_2163 p' (Nat.coprime_mul_iff_right.1 cp).2
  have aux_sym_5432 := aux_lt_lem_1317 st
  obtain ⟨aux_sym_9697, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨aux_sym_8969, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 aux_sym_7466.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 h_step_14353.2.2
  have fin : ∀ Q : aux_sym_3583 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (aux_sym_816 (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ AuxNs3832 D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ aux_sym_8060 A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (aux_sym_1704 (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [aux_sym_5657 (m₁ (a α i)) (m₂ (a' α i)), aux_sym_5657 (aux_lem_10156 aux_sym_5432) (aux_lem_10156 aux_sym_5432)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, aux_lem_8533.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! aux_sym_7269
  have aux_sym_10153 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (aux_sym_1023 aux_sym_5471 (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans aux_sym_5471)) l')
  rw [pow_mul, pow_mul] at aux_sym_7269
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at aux_sym_7269 aux_sym_10153
  push_cast at aux_sym_10153
  have aux_sym_4521 : 0 ≤ a * X := by positivity
  have aux_sym_7238 : X ≤ U := (pow_one X).symm.trans_le (aux_sym_10153 X 1 (by linarith) (by linarith) (by omega))
  have aux_sym_9513 := aux_sym_5471.trans aux_sym_7238
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, aux_sym_9445, ch, w₁, w₂, lw, pb⟩ := aux_sym_6602 D ι Y₀ h_step_31792 aux_sym_9054 h_step_15062
  have aux_sym_6170 : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (aux_sym_10153 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have aux_sym_7998 := aux_sym_6170 w (le_self_add.trans em.pos.2.2.2.2)
  have aux_sym_6430 := aux_sym_6170 r (le_add_self.trans em.pos.2.2.2.2)
  have h_step_23976 := aux_sym_6170 w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ aux_sym_995 D₀ p E (M ^ 3), aux_sym_5800 ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_lem_16920 (hA α i).1 lv.1 (hA α i).2.1 (aux_lem_15139 q) dg
    obtain ⟨p1, p2, aux_sym_838, -, f, aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := pb _ _ aux_sym_8407 aux_sym_6691 (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, aux_sym_838, by linarith, f, aux_sym_2364, aux_sym_7726, fun i => aux_lem_11839 (aux_sym_8279 i) (aux_sym_10153 _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have aux_sym_861 : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ aux_sym_995 D₀ p E (M ^ 3) → ↑t ⊆ aux_sym_995 D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(aux_sym_8060 A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := aux_lem_8533.1 m
    rw [aux_eq_lem_8987]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have aux_sym_9003 : ↑({1} : Finset (aux_sym_5046 D₀.n ℚ)) ⊆ aux_sym_995 D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ aux_lem_10156 aux_sym_5432
  obtain ⟨Ξ, h_step_47680, i0, aux_sym_7635, aux_sym_4725, h_step_36382⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (aux_sym_816 · x) ⊆ Ξ ∧ aux_sym_8060 A {1} s₁ y ⊆ Ξ ∧ aux_sym_8060 A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (aux_sym_816 · x) ∪ aux_sym_8060 A {1} s₁ y ∪ aux_sym_8060 A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x aux_sym_3843.1.1) fun m => aux_sym_861 aux_sym_9003 m₁ aux_sym_10818.1.1 m) fun m => aux_sym_861 m₁ m₂ h_step_14252.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, log_le_lem_196 aux_sym_5471 aux_sym_966 aux_sym_9697 n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (card_le_of_finset_lem_55 _ _ _ _))) (card_le_of_finset_lem_55 _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, aux_sym_1771, wr⟩ := ch Ξ h_step_47680
  have aux_sym_7933 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at h_step_36382
  replace aux_sym_1771 := of_complex_lem_932 aux_sym_1771 (aux_sym_10153 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := mem_of_complex_lem_187 aux_sym_1771
  have hp : ∀ b ∈ A.image (aux_sym_816 · x), AuxNs173 (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (aux_lem_10156 aux_sym_5432))).1 x aux_sym_3843.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact of_complex_lem_275 (hs _ (h_step_47680 (i0 m)) _ (this (aux_lem_28492 em (h_step_47680 (i0 m))) (aux_lem_29198 aux_sym_3843.1.1 aux_sym_3843.2.1)))
      (by nlinarith [mul_le_mul h_step_23976 aux_sym_7238 (by linarith) (by linarith)])
  obtain ⟨K, K0, F, aux_sym_5389, aux_sym_543, aux_sym_3399, aux_sym_1508, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h aux_sym_9054 ⟨⟨r, _, z, (aux_sym_6170 _ le_rfl).trans UY, em, aux_sym_9445,
    of_complex_lem_932 aux_sym_1771 UY⟩, wr, lv, by linarith, by linarith, h_step_47680, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (aux_sym_8060 A s₁ s₂ x') d Z R (aux_sym_6060 w (⌊aux_sym_6520 c₂ U⌋₊ + 1)) 0 hp
    (aux_sym_1303.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ aux_sym_6520 c₂ U by rw [aux_sym_6520]; positivity)
        have := ZX.trans aux_sym_7238
        have : 0 ≤ aux_sym_6520 c₂ U := by rw [aux_sym_6520]; positivity
        simp only [aux_sym_6060]
        push_cast
        gcongr) (he U aux_sym_9513)) d.cast_nonneg) aux_sym_7269)
  have aux_sym_6249 : ∀ α ∈ A, ∀ δ ∈ D₀.aux_sym_5807 (M ^ 3), ∃ γ ∈ Γ, ∀ (g : aux_sym_5046 D₀.n ℚ) u, aux_sym_816 (α * (aux_sym_3395 δ.1 * g)) u = aux_sym_47 γ (aux_sym_816 (α * g) u) :=
    fun α i δ q => ((aux_sym_10691 D₀ D n X Γ M A h_step_13067 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, aux_eq_lem_8987, aux_eq_lem_5900]⟩
  have aux_sym_3172 := (h_step_50843 D).2.2 Γ lv.2.2.2 _ F aux_sym_5389
  have aux_sym_4865 : ∀ {q} (u : AuxNs5604 q) (t₀ t₁ : Finset (aux_sym_5046 D₀.n ℚ)) u₀ u₁ (j : ℕ), AuxNs34 q (M ^ 3) → AuxNs5672 S M 𝒢 k X u₀ → AuxNs5672 S M 𝒢 k X u₁ →
      AuxNs57 (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ aux_sym_995 D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.aux_sym_5807 3,
        ∃ δ ∈ D₀.aux_sym_5807 (M ^ 3), ∃ g' ∈ t₀, aux_sym_3395 γ.1 * g * aux_sym_3395 γ⁻¹.1 = aux_sym_3395 δ.1 * g') →
      (∀ g ∈ aux_sym_995 D₀ q E (M ^ 3), ∃ δ ∈ D₀.aux_sym_5807 (M ^ 3), ∃ g' ∈ t₁, g = aux_sym_3395 δ.1 * g') → aux_sym_8060 A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, aux_sym_83 D F (aux_sym_816 (α * g) u₀) ((K + j) * (⌊aux_sym_6520 c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, aux_sym_83 D F (aux_sym_816 (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 aux_sym_4629 aux_sym_5381 sub o α i
    by_contra! no
    obtain ⟨k', G, aux_sym_3262, aux_sym_6904, aux_sym_3888, h_step_2443, h_step_15509⟩ := aux_sym_1508 j (aux_sym_8060 {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := aux_lem_8533.1 m
      sub (aux_lem_8533.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := aux_lem_8533.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G aux_sym_6904.1.1
      ((aux_sym_6987 _ _ _ _ _ _ _ _ _ _ z one_pos aux_sym_3888).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊aux_sym_6520 c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.aux_sym_3091.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, aux_sym_1850⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := aux_sym_5353 γ c (aux_mem_lem_1651 lq.1 𝒢 (aux_sym_1850 _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := aux_sym_4629 g m γ c
        obtain ⟨γ₁, c2, e1⟩ := aux_sym_6249 α i δ c1
        have aux_sym_1718 := (pb α i g' (m0 m')).1.2 _ (aux_sym_3705 c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (aux_sym_3705 c p0.1.1)).2 _ (h_step_15509 _ aux_sym_1718 _ ((aux_sym_3172 γ₁ c2 _ aux_sym_1718 _).1 ?_))
        have := (aux_sym_3172 γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change aux_sym_83 D F (aux_sym_47 γ₁ (aux_sym_816 (α * g') _)) _
        change aux_sym_83 D F (aux_sym_47 γ' (aux_sym_816 (β * g) _)) _ at this
        rwa [← e1, ← e', ← aux_eq_lem_5900, ← aux_eq_lem_8987, Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_12538, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, aux_eq_lem_8987, aux_eq_lem_5900]) (by
        push_cast
        simp only [mul_one]
        exact aux_lem_805 aux_sym_9513 (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (aux_sym_10153 _ _ E.cast_nonneg (by linarith) (by omega)))) aux_sym_3262
          (aux_sym_6170 w₁ (le_self_add.trans lw)) h_step_23976 (aux_sym_10153 _ _ (by positivity) (by linarith) (by omega)) aux_sym_6430)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := aux_sym_5381 g c
    obtain ⟨δ', c2, g', m', e'⟩ := aux_sym_4629 g₀ m δ⁻¹ (aux_sym_2902.aux_sym_10111 lq.2.1 (inv_mem c1))
    obtain ⟨γ, aux_sym_10146, e1⟩ := aux_sym_6249 α i _ (mul_mem c1 c2)
    have mm := aux_lem_8533.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := aux_sym_816 (α * g' * g₁) u₁)⟩
    have e2 : aux_sym_816 (α * g₀) (aux_sym_816 (aux_sym_3395 δ.1 * g₁) u₁) = aux_sym_47 γ (aux_sym_816 (α * g' * g₁) u₁) := by
      rw [aux_eq_lem_8987 (α * g'), ← e1, aux_eq_lem_7136, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (aux_sym_3395 δ.1),
        ← Matrix.mul_assoc (aux_sym_3395 δ.1), show aux_sym_3395 δ.1 * aux_sym_3395 δ⁻¹.1 = 1 from aux_eq_lem_11171 δ, Matrix.one_mul, aux_eq_lem_8987 (aux_sym_3395 δ.1), ← aux_eq_lem_8987,
        Matrix.mul_assoc]
    have := aux_sym_6904.2 γ⁻¹ (inv_mem aux_sym_10146) _ (aux_sym_3705 (lv.2.2.2 aux_sym_10146) (h_step_47680 (sub (aux_lem_8533.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [aux_sym_2902.aux_sym_3653, ← e2, show G (aux_sym_816 (α * g₀) (aux_sym_816 (aux_sym_3395 δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact h_step_2443 _ mm this
  obtain ⟨h_step_14826, l, fr, q⟩ := fin (aux_sym_83 D F · (w * K)) (aux_sym_4865 v' s₁ s₂ y x' _ h_step_14353 aux_sym_10818 h_step_14252 st' m₁ n₁
    (fun g m γ c => e₁ _ (aux_sym_8969 g (m₁ m) γ c).1) e₂ aux_sym_4725 fun α i => by
      obtain ⟨_, m, o⟩ := aux_sym_4865 v {1} s₁ x y ((K + w * K) * (⌊aux_sym_6520 c₂ U⌋₊ + 1) + w * K) aux_sym_7466 aux_sym_3843 aux_sym_10818 st aux_sym_9003 (Nat.one_le_pow _ _ aux_sym_5432)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← aux_eq_lem_7136, mul_inv_cancel, Matrix.mul_one]⟩) e₁ aux_sym_7635
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [aux_sym_6060]; ring)).mp (aux_sym_543 _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := aux_sym_3399 h_step_14826 (fun b m => ⟨1, one_mem _, b, (q b m).2, (aux_sym_10665.P.aux_sym_324 b).symm⟩) l fr
  exact o (q b m).1
end aux_sym_6671.aux_sym_6966.Q
