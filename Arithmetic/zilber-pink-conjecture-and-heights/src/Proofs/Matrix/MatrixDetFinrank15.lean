import Proofs.Matrix.MatrixDetTraceDefs6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs188
open Matrix Finset aux_sym_8460 aux_sym_5898
open L (aux_sym_10576 aux_eq_lem_10312 aux_sym_8511 aux_eq_lem_3627)
open LinearMap (range)
variable {n n' : ℕ} {L : MatrixSumStruct n} (L' : MatrixSumStruct n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T)
  (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : aux_sym_3583 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}
variable {L' v R e ψ B S}
variable [CharZero K]
variable (h : aux_sym_11009 L' v R e ψ B S)
include h
omit h
set_option maxHeartbeats 600000 in
theorem aux_lem_10130 [aux_sym_4729.T.Sc] (aux_sym_8633 : aux_sym_4436) (aux_sym_10007 : aux_sym_6671.aux_sym_6929.T.aux_sym_7279) (fa : aux_sym_6671.aux_sym_6929.T.aux_sym_4146) (un : aux_sym_6671.aux_sym_6929.T.auxDef_14023) (aux_sym_2719 : aux_sym_6671.aux_sym_6929.T.auxDef_9297) : aux_sym_6671.aux_sym_6929.T.linearMapDef_97 := by
  intro n n'
  obtain ⟨c₀, aux_sym_10007⟩ := aux_sym_10007 n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, aux_sym_10007⟩ := aux_sym_10007 c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, aux_sym_2719⟩ := aux_sym_2719 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨aux_sym_3389, d, ok⟩ := aux_sym_8407 pd.ok.1
  replace ok := ok C₃
  have aux_sym_5718 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ aux_sym_3389 C₃.succ_ne_zero
  have aux_sym_10347 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ aux_sym_3389 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have aux_sym_10729 := aux_sym_3389.trans aux_sym_5718
  have aux_sym_9569 : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ aux_sym_10729
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have AuxStruct50 : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ aux_sym_10729).trans_lt AuxStruct50).le
  obtain ⟨k, kl, gp⟩ := aux_sym_10411 (Sum.elim (fun k => aux_sym_225 v (ψ *ᵥ R.z k) / aux_sym_225 v (R.z k)) fun k => aux_sym_225 v (ψ *ᵥ R'.z k) / aux_sym_225 v (R'.z k)) s1
  have aux_sym_9301 : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := aux_sym_5898.card R; have := aux_sym_5898.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have aux_sym_8567 : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace AuxStruct50 := AuxStruct50.trans_le aux_sym_8567
  have aux_sym_2288 : B < S := (le_self_pow₀ aux_sym_10729 (by omega)).trans_lt AuxStruct50
  have S1 := aux_sym_10729.trans_lt aux_sym_2288
  have aux_sym_10448 := pd.aux_sym_6886.1.1
  have G : ∀ T T' (R : AuxNs2394 L T) (R' : AuxNs2394 L T'), aux_sym_6279 L' R v R' c b e e' ψ → (∀ k, S < aux_sym_225 v (ψ *ᵥ R.z k) / aux_sym_225 v (R.z k) →
      S ^ 3 ≤ aux_sym_225 v (ψ *ᵥ R.z k) / aux_sym_225 v (R.z k)) → aux_sym_11009 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (aux_sym_8633 n n' L L' K T R e e' ψ d (aux_sym_8407 pd.ok.2).2.1 pd.aux_sym_6886.1 pd.aux_sym_6886.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.aux_sym_9917 v e φ (b ^ C₃) → R.aux_sym_9917 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans aux_sym_10347, fun s t r p q => aux_sym_5843 (a.2 s t r p q) (by gcongr)⟩
    have := aux_sym_10007 L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨aux_sym_10448, pd.aux_sym_6886.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.aux_sym_6886.1.2.2.1, pd.aux_sym_6886.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => aux_sym_5843 (pd.aux_sym_2926.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => aux_lem_9735 (pd.aux_sym_2926.2.2.1 k) aux_sym_5718⟩, ⟨aux_sym_10729, aux_sym_2288, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (aux_lem_9971 (R.aux_sym_3763 k).1)).1 (gp k ((lt_div_iff₀ (aux_lem_9971 (R.aux_sym_3763 k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (aux_sym_4990.aux_sym_3266 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.aux_sym_6886.1, pd.aux_sym_6886.2.2, pd.aux_sym_6886.2.1⟩, pd.aux_sym_2926.1, pd.aux_sym_2926.2.1, pd.aux_sym_2926.2.2.2.1, pd.aux_sym_2926.2.2.1, pd.aux_sym_2926.2.2.2.2.2,
    pd.aux_sym_2926.2.2.2.2.1⟩ fun k => gp (.inr k)
  have aux_sym_3384 : aux_sym_9732 L c (aux_sym_1895 v R ψ S) := aux_sym_4990.aux_lem_25887 aux_decl_318 (by omega)
  have la := aux_sym_5843 ((aux_sym_10007 L L' K T T' R R' v b e e' ψ pd).2.2 _ aux_sym_6784 aux_sym_3384) aux_sym_10347
  have la' := aux_sym_5843 la (le_self_pow₀ aux_sym_10729 (Nat.succ_ne_zero 1))
  replace aux_sym_2719 := (aux_sym_2719 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (aux_sym_6617 aux_sym_10448).2 (aux_sym_1028 aux_sym_10448 ((aux_sym_6617 aux_sym_10448).1 p) ((aux_sym_6617 aux_sym_10448).1 q))
  have aux_sym_9279 := (aux_sym_6617 aux_sym_10448).2 h.aux_decl_338
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have aux_sym_9080 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (aux_sym_9569 (by omega)).trans AuxStruct50.le
  have aux_sym_4540 := (un n L K v _ ((aux_sym_8407 ok).2.2 1) _ _ S⁻¹ aux_sym_3384 la' sub aux_sym_9279 (by positivity) (r1.le.trans (one_le_pow₀ aux_sym_10729))).2
  have aux_sym_9513 := (un n L K v _ ((aux_sym_8407 ok).2.2 1) _ _ _ (aux_lem_30676 aux_sym_3384) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem aux_sym_9279)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} aux_sym_3384 la sub aux_sym_9279 (sq_nonneg _) (aux_sym_9080.trans_lt r1) rfl
  clear aux_sym_10007 un G gp aux_sym_8633
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (aux_sym_9301.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, aux_sym_3254 L v c (range e.mulVecLin) (aux_sym_1895 v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → AuxNs34 v s y → AuxNs34 v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((aux_lem_9735 (aux_sym_4540 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((aux_sym_9569 (by omega)).trans AuxStruct50.le))
      (by positivity))).add aux_lem_25994).aux_sym_317 t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → AuxNs34 v s y →
      AuxNs34 v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ AuxNs4327 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ AuxNs34 v B (u.1 *ᵥ aux_sym_1895 v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, AuxNs34 v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ aux_sym_1895 v R ψ S - a') ⬝ᵥ aux_sym_9261 L K *ᵥ y = 0) →
        ∃ u u', aux_sym_3254 L v c (range e.mulVecLin) (aux_sym_1895 v R ψ S) S⁻¹ u ∧ aux_sym_3254 L v c (range e.mulVecLin) (-aux_sym_1895 v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ aux_sym_1895 v R ψ S := fun Q a1 a2 a3 aux_sym_6438 => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.aux_sym_3679 a1 a3).1, aux_sym_6438⟩
    replace p := aux_lem_1206 p aux_sym_9080
    have p' := (aux_sym_4540 u p).2.2.1
    have t : u ∈ AuxNs4327 L (range e.mulVecLin) := ⟨aux_sym_2719 (aux_sym_4540 u p).1, fun y m => (aux_sym_4540 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (aux_sym_4540 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : aux_sym_1895 v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem aux_sym_9279 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := aux_sym_9513 _ ⟨m', h.aux_sym_8427 d m' fun x o => by
      rw [← aux_sym_9338 t.1, mulVec_sub, aux_sym_6371]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (aux_lem_18774 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, aux_lem_1206 p' ?_, by rw [aux_sym_255, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, aux_sym_6371]⟩
    rw [← pow_mul, ← pow_add]
    exact aux_sym_9569 ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear aux_sym_4540 aux_sym_9513 fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.aux_decl_421 m)
  refine ⟨aux_sym_1895 v R ψ S, S⁻¹, ⟨aux_sym_6784, fun z => ((h.aux_sym_6061.2 β (h.aux_sym_6061.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((aux_sym_7835 β).symm.trans (by
    rw [z, map_zero]))), h.aux_decl_338, aux_sym_3384, fun σ i _ => aux_sym_7594 σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 aux_sym_8567 _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ aux_sym_10729)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (aux_mem_lem_1118 aux_sym_10448 a).2) (fun y m s => h'.low (h'.aux_decl_421 m))
      (h'.aux_sym_3679 inf_le_left lw).2
    have h_step_20920 : u.1 *ᵥ aux_sym_1895 v R ψ S ∈ range e.mulVecLin := t.2.1 _ aux_sym_9279
    have := h'.aux_sym_5862 h_step_20920 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (aux_sym_4990.aux_iff_lem_718.1 t.1).1.aux_sym_1028]
      exact (aux_sym_9338 t.1 _ _).trans ((h.aux_decl_336 m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_step_20920 this.1) (sum_lem_266 h'.aux_sym_10007.2.2.2 aux_sym_10729 (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have h_step_43406 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (aux_sym_6617 aux_sym_10448).2 (by
    rw [mulVec_mulVec, aux_sym_4990.aux_iff_lem_1168.1 (is.1 m).2, ← mulVec_mulVec, (aux_sym_6617 aux_sym_10448).1 p])
  have aux_sym_1876 : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact h_step_43406 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (aux_mem_lem_1118 aux_sym_10448 a).2 y a', (aux_sym_4990.aux_iff_lem_718.1 aux_sym_1876).1.aux_sym_1028 x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (aux_sym_1850 g y ▸ (aux_lem_7195 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (aux_sym_1850 g)) _).finrank_eq.le
  refine f _ (h_step_43406 g o _ aux_sym_9279) (aux_lem_7195 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [aux_sym_255, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, aux_sym_1850]
  rw [mulVecLin_apply, sub_dotProduct, aux_sym_9338 aux_sym_1876, ← aux_sym_6371 u (g.1 *ᵥ y), aux_sym_9338 t.1, ← aux_sym_255, sub_eq_zero]
  exact (h.aux_decl_336 m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨aux_sym_1876, h_step_43406 g o, h_step_43406 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) aux_sym_1876, c u g q.ge, c g u q.le⟩
end aux_sym_6671.aux_sym_6929.AuxNs188
