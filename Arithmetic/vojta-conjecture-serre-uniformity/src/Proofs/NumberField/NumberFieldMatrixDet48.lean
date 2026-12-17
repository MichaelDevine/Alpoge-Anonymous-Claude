module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly80
public import Proofs.Matrix.MatrixDetRingHomNeZero3

@[expose] public section

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix Real NumberField Module
open scoped Classical

namespace AuxNs3512.J
open H

theorem of_exp_log_lem_2 {B A p k d h ϖ l : ℝ} {E D : ℕ} (hB : 10 ^ 80 ≤ B) (aux_sym_2105 : 0 ≤ A) (AB : A ≤ B) (EB : E ≤ B)
    (hp : B ^ (10 ^ 10 * (E + 4)) ≤ p) (aux_sym_5336 : p ^ (1 / 4 : ℝ) ≤ k) (aux_sym_5555 : k ^ 2 ≤ p) (hd : B ^ 3 * d ≤ k) (aux_sym_1531 : 0 < D)
    (aux_sym_4596 : D ≤ 360 * d) (h0 : 0 ≤ h) (h_step_15856 : 0 ≤ ϖ) (hϖ : p * ϖ ≤ 120 * d * h)
    (h1 : D ≤ p → l ≤ 10 ^ 50 * (D / k + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) * (h + log p ^ 3 + ϖ) +
      10 * log p ^ 2 * (1 + ϖ)) (h2 : h ≤ 12 / 11 * (log p + 7 / 8 * h + ϖ) + A * (l + (1 + log D) ^ E) + 10 ^ 4)
    (h3 : k ^ 2 ≤ 10 ^ 50 * (D + k * √D) * (h + log p ^ 3 + ϖ) + 100 * l) : False := by
  obtain ⟨L1, t1, t2⟩ := aux_decl_373 hB (by omega) (by push_cast; linarith) hp
  have aux_sym_10729 : 1 ≤ B := by linarith
  have p1 := (one_le_pow₀ aux_sym_10729).trans hp
  have aux_sym_5270 := (one_le_rpow p1 (by norm_num)).trans aux_sym_5336
  have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 aux_sym_1531
  have d0 : 0 < d := by linarith
  have aux_sym_4884 : 1 ≤ (1 + log p) ^ (E + 4) := one_le_pow₀ (by linarith)
  have e : p ^ (1 / 80 : ℝ) = (p ^ (1 / 160 : ℝ)) ^ 2 := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have aux_sym_9222 := (rpow_le_rpow_of_exponent_le p1 (by norm_num : (1 / 80 : ℝ) ≤ 1 / 4)).trans aux_sym_5336
  rw [e] at aux_sym_9222 h1
  generalize p ^ (1 / 160 : ℝ) = T at *
  have aux_sym_7296 : B ≤ B ^ 2 := le_self_pow₀ aux_sym_10729 two_ne_zero
  have a1 : B ^ 2 * D ≤ k := le_trans (by
    rw [pow_succ B 2, mul_assoc]; gcongr; exact aux_sym_4596.trans (by gcongr; linarith)) hd
  have a2 : D ≤ k := (le_mul_of_one_le_left (by linarith) (by linarith)).trans a1
  have a3 : D ≤ p := a2.trans ((le_self_pow₀ aux_sym_5270 two_ne_zero).trans aux_sym_5555)
  have aux_sym_6438 : B ^ 2 ≤ T := le_trans (by rw [sq]; gcongr; exact le_mul_of_one_le_right (by linarith) aux_sym_4884) t1
  have T1 : 1 ≤ T := by linarith
  have s := sq_sqrt (zero_le_one.trans aux_sym_5270)
  refine aux_lem_358 (r := √k) (D := D) hB aux_sym_2105 AB L1 ((pow_le_pow_left₀ (by linarith) (by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith) (by omega))) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (log_le_log (by linarith) a3) 1) E).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (t1.trans (le_sqrt_of_sq_le aux_sym_9222)) h0 h_step_15856 (by positivity) ?_ ?_ (s.symm ▸ a2) (h1 a3) h2
    (by rwa [show 4 = 2 * 2 from rfl, pow_mul, s])
  · have aux_sym_8407 : D / k ≤ 1 / B ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have aux_sym_6691 : exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / T ^ 2 ≤ 1 / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity)   (by linarith), one_mul, sq T]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add aux_sym_8407 aux_sym_6691) (by norm_num))
      (by linarith)).trans ?_
    rw [show B * (10 ^ 50 * (1 / B ^ 2      + 1 / B ^ 2)) = 2 * 10 ^ 50 / B by field_simp; norm_num,
      div_le_iff₀ (by linarith)]
    linarith
  · have aux_sym_8407 : B * (1 + log p) ^ (E + 4) ≤ k := (le_mul_of_one_le_left (by positivity) aux_sym_10729).trans
      (t1.trans ((le_self_pow₀ T1 two_ne_zero).trans aux_sym_9222))
    have aux_sym_6691 : 10 ^ 80 * d ≤ k := le_trans (by gcongr; exact hB.trans (le_self_pow₀ aux_sym_10729 three_ne_zero)) hd
    have aux_sym_5404 := mul_le_mul_of_nonneg_right aux_sym_6691 h0
    have aux_sym_9087 := mul_le_mul_of_nonneg_right aux_sym_5555 h_step_15856
    refine (mul_le_mul_of_nonneg_right aux_sym_8407 h_step_15856).trans (le_of_mul_le_mul_left ?_ (one_pos.trans_le aux_sym_5270))
    linarith [mul_nonneg d0.le h0]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {τ : ℍ} {φ : matrixZmodDef_42 p}

theorem aux_eq_lem_3100 (hE : Ext) (S : AuxNs3011 ι τ φ) : ∃ j, ι j = aux_sym_10519 τ := (hE K ι).2 _ fun σ h => by
  obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
  rw [aux_sym_1468 r, a]

theorem aux_sym_216 (hW : AuxNs6595) (hE : Ext) (hS : AuxNs163) (hC : AuxNs39) (hA : numberFieldFinrankRingHomDef_37) (hI : aux_sym_340) {A E d : ℕ}
    (H : GaloisImagesInternal.aux_sym_4781 A E) (h_step_50943 : 37 ≤ p) (hp : (A + E + 10 ^ 80 : ℝ) ^ (10 ^ 10 * (E + 4)) ≤ p)
    (hd : (A + E + 10 ^ 80) ^ 3 * d ≤ aux_sym_8905 φ) (hK : finrank ℚ K ≤ 60 * d) (S : AuxNs3011 ι τ φ) (ce : auxDef_1821 p τ) {j : K}
    (hj : ι j = aux_sym_10519 τ) (hϖ : p * aux_sym_5331 p j ≤ finrank ℚ K * (ht j + ht j)) : False := by
  obtain ⟨P, rfl⟩ := aux_lem_6651 τ
  obtain ⟨K₁, _, _, ι₁, f₁, a, ha, e₁, d₁⟩ := number_field_finrank_le_lem_25 ι (a := j) three_ne_zero ((aux_eq_lem_175 P).symm.trans hj.symm)
  obtain ⟨K₂, _, _, ι₂, f₂, b, hb, e₂, d₂⟩ := number_field_finrank_le_lem_25 ι₁ (a := f₁ j - 1728) two_ne_zero
    ((aux_eq_lem_10285 P).symm.trans (by rw [map_sub, e₁, hj, map_ofNat]))
  obtain ⟨L, hL⟩ := aux_decl_66 ι₂ hE (fun σ => AuxNs5938 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) (fun σ ρ u v => by
    obtain ⟨M, r, -⟩ := ((hC σ P).2 P S.cm u.2.1 u.2.2).2 p Fact.out
    obtain ⟨M', r', -⟩ := ((hC ρ P).2 P S.cm v.2.1 v.2.2).2 p Fact.out
    obtain ⟨c, k⟩ := of_prime_lem_13 hS S.cm u.1 r
    obtain ⟨c', k'⟩ := of_prime_lem_13 hS S.cm v.1 r'
    have t := aux_lem_2665 r r'
    exact ⟨⟨P, P, _, c * c', rfl, rfl, t, by rw [Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, k',
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]⟩, t.1, t.2.1⟩)
    fun σ h => ⟨S.fix σ fun x => by rw [← e₁, ← e₂, h], by rw [← ha, ← e₂, h], by rw [← hb, h]⟩
  have S' : AuxNs3011 (ι₂.comp L.subtype) P.τ φ := ⟨S.cm, S.ne, S.tr, fun σ h => ((hL σ).1 h).1⟩
  obtain ⟨i, hi⟩ := aux_eq_lem_3100 hE S'
  obtain ⟨u, hu⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₄ fun σ h => ((hL σ).1 h).2.1
  obtain ⟨v, aux_sym_6589⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₆ fun σ h => ((hL σ).1 h).2.2
  have inj := (ι₂.comp L.subtype).injective
  have aux_sym_6253 : i = u ^ 3 := inj (by rw [map_pow, hi, hu, aux_eq_lem_175])
  have aux_sym_1850 : i - 1728 = v ^ 2 := inj (by rw [map_pow, map_sub, hi, aux_sym_6589, ← aux_eq_lem_10285, map_ofNat])
  have e : L.subtype i = f₂.comp f₁ j := ι₂.injective (hi.trans (by rw [RingHom.comp_apply, e₂, e₁, hj]))
  rw [← (hW K₂).2.2.1 K (f₂.comp f₁), ← aux_eq_lem_6672 (f₂.comp f₁), ← e, (hW K₂).2.2.1, aux_eq_lem_6672] at hϖ
  have aux_sym_5214 := LinearMap.finrank_le_finrank_of_injective (f := L.subtype.toRatAlgHom.toLinearMap) L.subtype.injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have h0 := aux_sym_6339 i
  refine of_exp_log_lem_2 (d := d) (k := aux_sym_8905 φ) (le_add_of_nonneg_left (by positivity)) A.cast_nonneg
    (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) hp
    (rpow_le_rpow_of_exponent_le p1 (by split_ifs <;> norm_num)) ?_ hd finrank_pos (by norm_cast; omega) h0
    (aux_le_lem_6633 hW p 1 i).1 (hϖ.trans ?_) (fun h => hA p L _ P φ i h_step_50943 hi S' ce (Nat.cast_le.1 h) hL)
    (finrank_log_le_lem_13 hW H (by omega) aux_sym_6253 aux_sym_1850 (aux_sym_6253 ▸ pow_ne_zero _ fun z => (aux_sym_5045 S.cm).1 (by rw [← hu, z, map_zero]))
      (sub_ne_zero.1 (aux_sym_1850 ▸ pow_ne_zero _ fun z => (aux_sym_5045 S.cm).2 (by rw [← aux_sym_6589, z, map_zero]))))
    (hI p L _ _ φ i h_step_50943 hi S' ce)
  · rw [aux_sym_8905, ← rpow_mul_natCast (by positivity)]
    exact rpow_le_self_of_one_le p1 (by split_ifs <;> norm_num)
  · have : (finrank ℚ K : ℝ) ≤ 60 * d := by exact_mod_cast hK
    nlinarith

theorem aux_lem_7004 (hW : AuxNs6595) (hE : Ext) (hS : AuxNs163) (hC : AuxNs39) (hT : auxDef_10779) (hM : AuxNs4442) (hD : Dual) (hP : AuxNs6116)
    (hA : numberFieldFinrankRingHomDef_37) (hI : aux_sym_340) : GaloisImagesInternal.aux_decl_146 := fun A E H F _ _ W _ cm p hp => by
  have := Fact.mk hp
  have d1 : 1 ≤ finrank ℚ F := finrank_pos
  have aux_sym_10729 : 1 ≤ A + E + 10 ^ 80 := by omega
  have key : ∀ n, 2 ≤ n → n ≤ 4 → (A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)) * finrank ℚ F ^ n < p → 37 ≤ p ∧
      ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_42 p), finrank ℚ K ≤ 60 * finrank ℚ F →
        AuxNs3011 ι τ φ → φ.det = 0 ∧ n ≠ 4 := fun n aux_sym_6544 aux_sym_9071 h => by
    have c := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.le
    have h_step_50943 : 37 ≤ p := le_trans (by omega) ((Nat.le_self_pow (by omega) _).trans c)
    refine ⟨h_step_50943, fun K _ _ ι τ ψ hK S₀ => by_contra fun z => ?_⟩
    obtain ⟨τ, φ, S, e, ce⟩ := hM p K ι τ ψ h_step_50943 S₀
    have k : ∀ φ : matrixZmodDef_42 p, φ.det = ψ.det → (A + E + 10 ^ 80) ^ 3 * finrank ℚ F ≤ aux_sym_8905 φ := fun φ e => by
      have : ((A + E + 10 ^ 80) ^ 3 * finrank ℚ F) ^ n ≤ p := le_trans (by
        rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_10729 (by omega))) h.le
      refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by unfold aux_sym_8905; positivity) 
        (le_trans (b := (p : ℝ)) (by exact_mod_cast this) ?_)
      rw [aux_sym_8905, ← rpow_mul_natCast (by positivity), e]
      refine self_le_rpow_of_one_le (Nat.one_le_cast.2 hp.pos) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast aux_sym_6544
      split_ifs with y
      · rw [not_not.1 fun w => z ⟨y, w⟩]; norm_num
      · linarith
    have q := fun τ φ e => @aux_sym_216 p _ K _ _ ι τ φ hW hE hS hC hA hI A E _ H h_step_50943 (by exact_mod_cast c) (k φ e) hK
    obtain ⟨j, hj⟩ := aux_eq_lem_3100 hE S
    by_cases y : φ.det = 0
    · obtain ⟨τ', φ', X, S', e', h_step_50143, x, d⟩ := hD p K ι τ φ h_step_50943 S y ce
      obtain ⟨j', hj'⟩ := aux_eq_lem_3100 hE S'
      rcases le_total (ht j') (ht j) with l | l
      · exact q τ φ e S ce hj (((hP p K ι τ j h_step_50943 hj).2 τ' j' X hj' x d).trans (by gcongr))
      · exact q τ' φ' (e'.trans (y.symm.trans e)) S' h_step_50143 hj' (((hP p K ι τ' j' h_step_50943 hj').2 τ j _ hj (aux_sym_7197 x)
          (by simpa [det_adjugate] using d)).trans (by gcongr))
    · exact q τ φ e S ce hj (((hP p K ι τ j h_step_50943 hj).1 φ S y).trans (by gcongr; linarith [aux_sym_6339 j]))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h_step_50943, k⟩ := key 4 (by norm_num) le_rfl h
    obtain ⟨a, b⟩ := hT F W p h_step_50943 cm
    have : GaloisImagesInternal.aux_sym_6058 W p := by_contra fun z =>
      let ⟨K, _, _, ι, τ, φ, u, v, _⟩ := b (.inl z); (k K ι τ φ u v).2 rfl
    exact ⟨this, a this⟩
  · obtain ⟨h_step_50943, k⟩ := key 2 le_rfl (by norm_num) h
    have := fun z => let ⟨K, _, _, ι, τ, φ, u, v, w⟩ := (hT F W p h_step_50943 cm).2 z
      show GaloisImagesInternal.weierstrassDef W p ∧ ¬GaloisImagesInternal.aux_sym_66 W p from w (k K ι τ φ u v).1
    tauto

end AuxNs3512.J
