import Proofs.Polynomial.PolyMatrixDet69
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixFinsetCard15
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixLocalRingRingHom
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : aux_sym_5046 n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
theorem sum_eq_zero_lem_14 (σ : Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (D : ℕ) => 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, bM, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, (∀ i j, (M i j).natAbs ≤ n * (n * n)) ∧ ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', aux_sym_4729.AuxNs5718.sum_le_lem_24 σ, fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  have := aux_sym_4729.AuxNs5718.of_matrix_lem_159 bM
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (eq_zero_of_sum_lem_18 σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
variable (φ : aux_sym_10328 O v)
include φ
variable (γ : aux_sym_2617 H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → aux_sym_995 O v g j (a j))
include γ h c
omit φ γ h c
theorem aux_lem_5016 : aux_sym_4504.ringHomSubringSubfieldDef := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.aux_le_lem_2507
  obtain ⟨D, aux_sym_1531, hD⟩ := sum_eq_zero_lem_14 σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e aux_sym_4847 hp F E aux_sym_10975 Λ ϱ B tor aux_sym_2926 => ?_⟩
  subst aux_sym_4847
  obtain ⟨-, -, -, -, aux_sym_4648⟩ := aux_sym_10975.base
  have pr := E.aux_sym_7164.2.2.2.2.1
  have u := aux_sym_1175 E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : aux_sym_2617 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have h_step_31654 := aux_sym_10862 E γ
  have h_step_37695 := h_step_31654.map F.subtype
  have δ := h_step_37695.d.toAuxStruct77
  have φ := aux_sym_1959 E.aux_sym_7164.2.1
  have aux_sym_4826 : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.AuxNs199 τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ aux_sym_3053 e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := aux_sym_10.aux_lem_10361 a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact aux_sym_3053.mul (aux_sym_3053.tor b) (aux_sym_3053.mul (h_step_37695.d.aux_mem_lem_177 (tor.2.2 τ i)) (aux_sym_3053.tor (mem_of_subring_lem_20 (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using aux_ne_zero_lem_562 (aux_eq_lem_10691 δ tor.1).2.1
  obtain ⟨t, t1, t2, aux_sym_9222⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, aux_sym_10577 fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [aux_sym_2003, mul_diagonal, hk, aux_eq_lem_6988]; exact mul_inv_cancel₀ (hr _)
    rw [aux_sym_2003, mul_diagonal]
    exact mul_mem (al i j) (aux_sym_4035 (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_10691 δ (mul_mem tor.1 (aux_sym_10.aux_lem_7219 t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.AuxNs199 τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.AuxNs199 τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have aux_sym_6568 := fun τ : Γ => aux_sym_4826 t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => aux_exists_lem_56 δ (aux_sym_6568 τ).1 (aux_sym_6568 τ).2.choose_spec.1
  have aux_sym_638 := fun i j => aux_sym_10975.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => aux_eq_lem_6187 (aux_eq_lem_10691 δ (aux_sym_6568 _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, aux_decl_336 (aux_eq_lem_13814 a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (aux_sym_9222 i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := aux_sym_5469.1 (h_step_37695.d.tor (A := ⊤) (aux_lem_5962 δ (aux_sym_6568 τ).1) (aux_eq_lem_10691 δ (aux_sym_6568 τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (aux_decl_336 g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := aux_sym_6188 f (r (k i)) (k i)
        rwa [map_apply, aux_sym_2003, mul_diagonal, t2, map_one, one_mul, hk, aux_eq_lem_6988, eq_comm] at this)
      exact aux_sym_6188 (f.trans (by rw [aux_eq_lem_4341, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at aux_sym_638
  obtain ⟨g, hg⟩ : ∃ g : aux_sym_5046 _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (aux_sym_638 i j).1⟩, rfl⟩
  have aux_sym_6713 := aux_lem_18527 h_step_31654 F.subtype (hg ▸ mul_mem tor.1 (aux_sym_10.aux_lem_7219 t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have aux_sym_6534 : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => aux_lem_27019 φ (j := j) (D := D) (aux_eq_lem_10691 h_step_31654.d.toAuxStruct77 aux_sym_6713).2.1 fun i z => by
    obtain ⟨x, f⟩ := (aux_sym_638 i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, aux_sym_6534, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(aux_sym_4648 _).2 this.le, (aux_sym_4648 _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → aux_sym_995 E.O E.v (g * e.H.aux_sym_9569 x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [AuxNs4060.aux_sym_9569, mul_diagonal, Units.val_one, mul_one]⟩
  have aux_sym_10718 := mul_mem aux_sym_6713 (aux_sym_10.aux_lem_7219 (subring_mem_lem_12 x E.v))
  have aux_sym_8421 := mul_mem t1 (mem_of_subring_lem_20 F.subtype (fun _ _ => trivial) (subring_mem_lem_12 (H := e.H) x E.v))
  have aux_sym_1654 : (g * e.H.aux_sym_9569 x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.aux_sym_9569 x E.v = g at aux_sym_6691 aux_sym_10718 aux_sym_1654
  refine ⟨_, aux_sym_8421, g, aux_sym_10718, aux_sym_1654, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := aux_sym_10975.ext τ m
    obtain ⟨aux_sym_4651, aux_sym_421, -⟩ := aux_eq_lem_10691 h_step_31654.d.toAuxStruct77 aux_sym_10718
    have := (aux_sym_3053.N δ (aux_sym_4826 _ aux_sym_8421 τ' i)).2
    rw [← aux_sym_1654, inv_eq_right_inv (aux_eq_lem_13814 F.subtype aux_sym_421), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem aux_sym_4651 (mem_of_ring_hom_subring_lem (τ : F →+* F) h_step_31654.d.two (fun _ _ => trivial) aux_sym_10718),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [mem_of_ring_hom_sum_lem φ (aux_sym_5207 E γ) aux_sym_10718 aux_sym_6691 aux_sym_8407 (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (aux_decl_79 E) this,
      mem_of_ring_hom_sum_lem φ (aux_sym_5207 E γ) aux_sym_10718 aux_sym_6691 aux_sym_8407 (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (aux_mem_lem_612 E) (aux_sym_10534 E) this]
  obtain ⟨y, -, f⟩ := aux_sym_5469.1 aux_sym_8421
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * aux_sym_78 y (e.H.wt j) := fun i j => (aux_sym_6188 (aux_sym_1654.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (aux_sym_4648 _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, aux_eq_lem_6508, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (aux_sym_2926 i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.aux_sym_7164.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have aux_sym_3129 : ∀ w, 0 < e.v.ν (aux_sym_78 y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨aux_sym_6360, hl⟩ : ∃ aux_sym_6360 : (Fin e.l → ℤ) →+ ℝ, ∀ w, aux_sym_6360 w = Real.log (e.v.ν (aux_sym_78 y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (aux_sym_78 y w).1)) fun a b => by
    beta_reduce
    rw [aux_eq_lem_11489, Units.val_mul, map_mul, Real.log_mul (aux_sym_3129 a).ne' (aux_sym_3129 b).ne'], fun _ => rfl⟩
  have aux_sym_5270 := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.aux_sym_7164.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + aux_sym_6360 (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (aux_sym_6691 j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (aux_sym_78 y (e.H.wt j)).1 by
      rw [← aux_sym_6534 (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((aux_sym_4648 _).1 m)).trans (mul_le_mul_of_nonneg_right (aux_sym_2926 i j) (aux_sym_3129 _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (aux_sym_3129 _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := aux_sym_9522 (β := B * ε) aux_sym_5270 (by positivity) aux_sym_6360 aux_sym_8407 (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [aux_sym_3389 i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := aux_sym_2786 σ i
      have a1 := lo i' (aux_ne_zero_lem_1050 q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast aux_le_lem_7105 φ (aux_sym_5207 E γ) aux_sym_10718 aux_sym_6691 z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 aux_sym_5270.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((aux_sym_6691 j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.aux_sym_7164.2.2.2.1, mul_comm] at this
end aux_sym_6671.aux_sym_5566.AuxNs3190
