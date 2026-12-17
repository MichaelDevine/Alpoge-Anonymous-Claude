import Proofs.Padic.PadicMatrixSubgroupEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix AuxStruct54
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs34 aux_sym_3395 aux_sym_10647)
variable {D : AuxStruct54} {p n : ℕ}
theorem eq_zero_of_prime_lem_19 (hp : p.Prime) (h3 : 3 < p) {Φ : aux_sym_5046 n ℚ} {z : aux_sym_3583 n ℚ} {a : aux_sym_5046 n (aux_sym_1633 p)}
    (h : ∀ M, AuxNs34 p M → ∃ v, normDef_41 M (aux_sym_4055 p v) a ∧ (Φ * v) *ᵥ z = 0) : (aux_sym_4055 p Φ * a) *ᵥ aux_sym_10311 p z = 0 := by
  let Z : aux_sym_5046 n ℚ := .of fun i _ => z i
  obtain ⟨d, A, d0, -, e⟩ := aux_lem_29426 (p := p) ∅ one_pos (α := Φ) nofun
  obtain ⟨d', A', h_step_42966, -, e'⟩ := aux_lem_29426 (p := p) ∅ one_pos (α := Z) nofun
  rw [Nat.cast_one, one_smul] at e e'
  have : ((d * d' : ℕ) : aux_sym_1633 p) • (aux_sym_4055 p Φ * a * aux_sym_4055 p Z) = 0 := eq_of_prime_lem_114 hp h3 fun M l => aux_sym_2605.2 fun q => by
    obtain ⟨v, c, k⟩ := h M l
    have := ((aux_lem_9509 ⟨A, e.symm⟩).mul (aux_sym_2605.1 c q).symm one_pos.le (norm_nonneg _)).mul (aux_lem_9509 ⟨A', e'.symm⟩) (by positivity) one_pos.le
    rwa [one_mul, mul_one, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, mul_sub, sub_mul, ← aux_eq_lem_7517, ← aux_eq_lem_7517,
      show Φ * v * Z = 0 from Matrix.ext fun i j => congrFun k i, aux_eq_lem_4272 0, map_zero, smul_sub, smul_zero] at this
  exact funext fun i => funext fun q => norm_le_zero_iff.1 ((aux_sym_8780 (r := 0) (mul_pos d0 h_step_42966)).1 (aux_lem_16691 this fun _ _ => by simp) i i)
theorem aux_eq_lem_3507 {t θ N y} (h : aux_sym_4578 D t θ N) (e : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0) : AuxNs6498.aux_sym_79 θ y = y := by
  have f := fun a => (pow_one θ ▸ (h.2.2 1 one_pos).2 a).2
  by_cases z : aux_sym_7755 t = 0
  · exact aux_lem_19745 (aux_lem_29828 y) fun a _ => f a (by rw [z, L.aux_eq_zero_lem_1359, zero_mulVec])
  have k : ∀ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 t)}, ∃ c : ℚ, AuxNs6498.aux_sym_79 α y = c • y ∧ α *ᵥ aux_sym_7755 t = c • aux_sym_7755 t := fun α m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      rw [L.aux_eq_lem_10312, neg_eq_zero, aux_sym_122.aux_eq_lem_11692] at e
      exact ⟨0, m ▸ e.trans (zero_smul _ _).symm, m ▸ (L.aux_sym_6513 _).trans (zero_smul _ _).symm⟩
    | algebraMap r => exact ⟨r, funext fun i => by simp [AuxNs6498.aux_sym_79, algebraMap_eq_diagonal, diagonal_map, mulVec_diagonal, Rat.smul_def],
        by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨c + d, by rw [add_smul, ← a, ← b, AuxNs6498.aux_sym_79, Matrix.map_add _ Rat.cast_add, add_mulVec]; rfl, by rw [add_mulVec, add_smul, a', b']⟩
    | mul x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨d * c, by rw [aux_lem_12298, b, mul_smul, ← a]; exact mulVec_smul _ _ _, by rw [← mulVec_mulVec, b', mulVec_smul, a', mul_smul]⟩
  obtain ⟨c, a, b⟩ := k θ h.2.1
  rw [a, smul_left_injective ℚ z (b.symm.trans ((f _ (L.aux_sym_6513 _)).trans (one_smul _ _).symm)), one_smul]
theorem aux_lem_5876 (aux_sym_4293 : primeDef_117 fun e c => aux_sym_10149 e c) (grp : auxDef_14198) (red : auxDef_12687) (aux_sym_9570 : auxDef_4023) (aux_sym_4751 : auxDef_10135) (aux_sym_5612 : AuxNs1939) : auxDef_4563 := fun D C g₀ aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g₀ aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g₀ aux_sym_10991
  obtain ⟨aux_sym_10146, aux_sym_2337, aux_sym_9570⟩ := aux_sym_9570 D C g₀ aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_4293⟩ := aux_sym_4293 D C g₀ aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + 3, by omega, fun p hp e eg hc P b γ u t θ N W w 𝔱 V x bs mk aux_sym_6587 cN aux_sym_5344 aux_sym_6810 lw ⟨wK, ⟨x₀, aux_sym_4537⟩, tg⟩ hx tV hw => ?_⟩
  have h3 : 3 < p := by omega
  have ga := (grp p e eg (by omega)).2.1
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  replace aux_sym_9570 := (aux_sym_9570 p e eg (by omega)).2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (aux_sym_9570 _ wK.1).1.1
  have h_step_35934 := (aux_sym_9570 _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_step_35934.1
  obtain ⟨θ, rfl⟩ := aux_sym_10647.aux_sym_303 (aux_lem_25016 aux_sym_5344.1)
  simp only [aux_sym_9778, ← coe_units_inv, inv_inv] at wK tg
  have aux_sym_1254 : aux_sym_574 1 w := (aux_lem_16321 wK).aux_decl_130
  have aux_sym_7481 : aux_sym_10576 D.L w.1 := aux_sym_10576.aux_decl_130 (aux_sym_9570 _ wK.1).1.2 w.inv_mul
  have h_step_16219 : Commute γ (aux_sym_7971 p θ) := Units.ext (aux_eq_lem_14660 aux_sym_5344.2.1 h_step_35934 (eq_of_prime_lem_4 hp.out h3 aux_sym_6587 (aux_sym_4751 D C _ _ _ mk t aux_sym_6810)))
  have aux_sym_4323 : Commute w (aux_sym_7971 p θ) := Units.ext (aux_eq_lem_14660 aux_sym_5344.2.1 ⟨w.isUnit, aux_sym_7481⟩ (by
    have := eq_zero_of_prime_lem_19 hp.out h3 (Φ := 1) (z := aux_sym_7755 t) (a := w.1 - 1) fun M l => ⟨aux_sym_3395 (W M).1 - 1, aux_sym_2605.2 fun q => by
      rw [aux_eq_lem_6723, aux_eq_lem_7028, sub_sub_sub_cancel_right]; exact aux_sym_2605.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (aux_sym_122.aux_eq_lem_11509 _ _).symm.trans (congrArg aux_sym_7755 (hw M l).1)⟩
    rwa [aux_eq_lem_7028, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_step_33603 := K.aux_mem_lem_2260 (p := p) aux_sym_5344.1
  have fx : ∀ η, aux_sym_4529 e γ (aux_sym_7971 p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ aux_sym_10311 p z = aux_sym_10311 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  refine ⟨hx, fun z m => by_contra fun k => ?_, hw, fun N₁ g lv hg gt dg aux_sym_10248 => (aux_sym_1032 (θ := aux_sym_7971 p θ) (aux_sym_4293 p e eg (by omega)) aux_sym_7481 aux_sym_1254 bs ⟨h_step_33603, ?_, h_step_16219⟩
    (aux_lem_11155 (aux_lem_25016 aux_sym_5344.1)) aux_sym_6587 (fun M l => lw M l.1 l.2.2) _ (fun s a b η c => ?_) lv hg (aux_eq_lem_14660 aux_sym_5344.2.1
      ⟨(aux_sym_10647.aux_sym_303 dg).map (aux_sym_7115 p).mapMatrix, aux_lem_29620 (aux_sym_7115 p) hg.1⟩ (by rw [aux_eq_lem_14197, gt])) dg aux_sym_10248).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos aux_sym_5344.1.1 hp.out.pos) (by omega)))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (aux_sym_4055 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine eq_zero_of_prime_lem_19 hp.out h3 fun M l => ⟨aux_sym_3395 (W M)⁻¹.1, aux_sym_2605.2 fun q => K.aux_lem_10189 (aux_sym_2605.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (aux_sym_7971 p (aux_sym_255 (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (aux_lem_23385 _) (aux_sym_5111.1 aux_sym_1254 q).2, ?_⟩
      have i : ∀ v, aux_sym_3395 (W M)⁻¹.1 *ᵥ aux_sym_3395 (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← aux_eq_lem_7136, Units.inv_mul, K.aux_sym_1308, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((aux_sym_3395 (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show aux_sym_3395 (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, aux_eq_lem_14197, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (aux_injective_lem_263 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * aux_sym_4055 p θ, P.E * AuxNs6498.aux_decl_38 θ⁻¹.1⟩ (.inr ⟨N, cN, θ, aux_sym_5344.1, (aux_eq_lem_3507 aux_sym_5344 aux_sym_6810).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← aux_eq_lem_12289, θ.inv_mul, aux_eq_lem_8533, Matrix.mul_one]⟩)).aux_sym_288 _
  obtain ⟨t₀, m, k⟩ := aux_sym_5612 D 𝔱 x₀ s aux_sym_4537 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (aux_eq_lem_14660 k ⟨Units.isUnit _, ((aux_sym_7481.aux_decl_130 w.mul_inv).mul (aux_sym_9570 _ (c.elim (· ▸ h_step_33603) (ga ·.1))).1.2).mul aux_sym_7481⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (aux_sym_7971 p θ ^ aux_sym_10146) ⟨(aux_sym_9570 _ h_step_33603).2, h_step_16219.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(aux_sym_4323.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, aux_sym_4323.inv_mul_cancel]
  exact (aux_eq_lem_14197 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (aux_sym_5344.2.2 1 one_pos).2 _).2 (((aux_sym_5344.2.2 _ aux_sym_2337).2 _).1 (aux_injective_lem_263 ((aux_eq_lem_14197 _ _).symm.trans this)))))

end aux_sym_6671.aux_sym_4504.aux_sym_8015
