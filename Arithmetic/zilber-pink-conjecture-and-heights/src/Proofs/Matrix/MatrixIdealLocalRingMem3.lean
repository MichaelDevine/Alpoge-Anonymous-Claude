import Proofs.Matrix.MatrixDetTraceEqZero8
import Proofs.Matrix.MatrixLinearMapRingHomDefs2
import Proofs.Padic.PadicMatrixIdealEq
import Proofs.Matrix.MatrixDetSubmodule58
import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxStruct24 l}

theorem mem_of_ring_hom_submonoid_lem {F : Type} [Field F] [Finite F] (aux_sym_8265 : detTraceSubgroupDef_2 F) {u : Fˣ} (hu : 16 < orderOf u) (γ : aux_sym_8465 H F) (δ : AuxNs1249 H F) {k : Type} [Field k] (χ : F →+* k)
    {S : Submonoid (aux_sym_5046 n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (hi : H.wt i ≠ 0) {π : aux_sym_5046 n k} (pc : ∀ y, Commute π (ad H.L k y))
    (pi : π *ᵥ Pi.single i 1 = Pi.single i 1) {aux_sym_10349 : Set (Fin n)} (aux_sym_9003 : ∀ b ∈ aux_sym_10349, π *ᵥ Pi.single b 1 = 0)
    (aux_sym_6212 : ∀ b, H.wt b ≠ 0 → b ∉ aux_sym_10349 → π *ᵥ Pi.single b 1 = Pi.single b 1) {g} (hg : g ∈ S)
    (cm : ∀ ν u, H.wt i ⬝ᵥ ν = 0 → (∀ b ∈ aux_sym_10349, H.wt b ⬝ᵥ ν = 0) → g * H.aux_sym_9569 ν u = H.aux_sym_9569 ν u * g)
    {v : aux_sym_3583 n k} {z : k} (v0 : v ≠ 0) (aux_sym_2167 : π *ᵥ v = v) (aux_sym_6589 : χ.mapMatrix g *ᵥ v = z • v) (hz : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  classical
  have γ' := γ.map χ
  have pa : ∀ y, ad H.L k (π *ᵥ y) = π * ad H.L k y := fun y => Matrix.ext_of_mulVec_single fun b => by
    rw [aux_eq_lem_10312, mulVec_mulVec, ← (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 y, mulVec_neg]
  have z0 : ∀ {a a' m ν}, AuxNs1361 H a a' m ν → π *ᵥ Pi.single a 1 = Pi.single a 1 → ∀ b ∈ aux_sym_10349, H.wt b ⬝ᵥ ν = 0 := fun {a a' m ν} c e b f => by
    obtain ⟨q, hq, aux_sym_1952⟩ := γ'.aux_sym_106 (γ'.aux_sym_3150 c)
    have e1 := pa (Pi.single a 1)
    have e2 := c.aux_sym_2134 γ'.toAuxStruct77 hq (aux_mem_lem_183 b)
    rw [e] at e1
    rw [e1, mulVec_mulVec, mul_assoc, ((pc _).mul_right (pc _)).eq, (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec _ _ π, aux_sym_9003 b f, mulVec_zero, mulVec_zero,
      mulVec_zero, zero_add] at e2
    exact by_contra fun t => ((aux_sym_10.small γ'.toAuxStruct77 t (by have := c.aux_sym_2926 b; omega) (by have := c.aux_sym_2926 b; omega)).mul aux_sym_1952).ne_zero (by simpa using congrFun e2 b)
  obtain ⟨j, m, ν, c⟩ := γ.aux_sym_8325.aux_lem_22895 hi
  have pj := aux_sym_6212 j c.aux_lem_193 fun f => by have := z0 c pi j f; have := c.aux_sym_4350; omega
  let A := AddSubgroup.zmultiples (H.wt i)
  have hA : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ A ↔ a = i ∨ a = j) := fun a f => ⟨fun ⟨s, e⟩ => by
    have := c.aux_sym_2926 a
    rw [← e, smul_dotProduct, c.two, smul_eq_mul] at this
    obtain rfl | rfl | rfl : s = 1 ∨ s = -1 ∨ s = 0 := by omega
    exacts [.inl (H.one _ _ (by simp [← e]) f), .inr (H.one _ _ (by simp [← e, c.aux_sym_191]) f), (f (by simp [← e])).elim],
    by rintro (rfl | rfl); exacts [AddSubgroup.mem_zmultiples _, c.aux_sym_191 ▸ neg_mem (AddSubgroup.mem_zmultiples _)]⟩
  let B := U H (⊤ : Subring F) (H.wt '' aux_sym_10349)
  have bi : ∀ {P : aux_sym_5046 n F → Prop}, P 1 → (∀ b ∈ aux_sym_10349, ∀ s, P (x H b s)) → (∀ a b, P a → P b → P (a * b)) → ∀ y ∈ B, P y :=
    fun a b d y => aux_sym_10.aux_lem_13099 a (fun e f ⟨q, r, s⟩ t _ => b e (H.one _ _ s.symm f ▸ r) t) d
  have aux_sym_10648 : ∀ a ∈ G H A ⊤, ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y' := fun a => aux_sym_10.aux_lem_28196 (P := fun a => ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y')
    (fun u _ y f => (aux_sym_10.aux_eq_lem_13333 (aux_sym_10.aux_sym_10577 u⁻¹) f).imp fun y' e => ⟨e.1, by
      rw [← one_mul y, ← aux_sym_10.aux_eq_lem_13438 (H := H) u, mul_assoc _ _ y, e.2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (aux_sym_10.aux_eq_lem_13438 u), mul_one]⟩)
    (fun a f e s _ y t => ⟨y, t, bi (P := fun y => Commute y (x H a s)) (Commute.one_left _) (fun b q r => by
      have e1 := pa (Pi.single a 1)
      have e2 := pa (Pi.single b 1)
      rw [show π *ᵥ Pi.single a 1 = Pi.single a 1 from ((hA a f).1 e).elim (fun t => t ▸ pi) fun t => t ▸ pj] at e1
      rw [aux_sym_9003 b q, aux_eq_zero_lem_1359] at e2
      have : Commute (ad H.L k (Pi.single b 1)) (ad H.L k (Pi.single a 1)) := by
        rw [Commute, SemiconjBy, e1, ← mul_assoc, ← (pc _).eq, ← e2, (pc _).eq, mul_assoc, ← e2, mul_zero, zero_mul]
      have := ((Commute.one_right _).add_right (this.smul_right (χ s))).add_right ((this.pow_right 2).smul_right (Ring.inverse 2 * χ s ^ 2))
      refine map_injective χ.injective (show χ.mapMatrix _ = χ.mapMatrix _ from ?_)
      rw [map_mul, map_mul, aux_sym_1708 _ γ.two, aux_sym_1708 _ γ.two]
      exact ((Commute.one_left _).add_left (this.smul_left _)).add_left ((this.pow_left 2).smul_left _)) (fun _ _ => Commute.mul_left) y t⟩)
    fun a b p q y f => let ⟨s, s1, s2⟩ := p y f; let ⟨t, t1, t2⟩ := q s s1; ⟨t, t1, by rw [← mul_assoc, s2, mul_assoc, t2, mul_assoc]⟩
  have aux_sym_2765 : ∀ {a b s t}, b ∈ G H A ⊤ → s ∈ B → t ∈ B → ∃ r ∈ B, a * s * (b * t) = a * b * r := fun {a b s t} aux_sym_8407 s1 t1 =>
    let ⟨r, r1, r2⟩ := aux_sym_10648 _ aux_sym_8407 s s1; ⟨_, mul_mem r1 t1, by rw [mul_assoc, ← mul_assoc s, r2]; simp only [mul_assoc]⟩
  have aux_sym_5862 := (Subring.topEquiv (R := F)).symm
  have := aux_sym_5862.isLocalRing
  obtain ⟨Λ', l1, aux_sym_1247⟩ : ∃ Λ', g ∈ G H Λ' ⊤ ∧ ∀ b ∈ Finset.univ, H.wt b ≠ 0 → H.wt b ∈ Λ' → b ∈ aux_sym_10349 ∨ b = i ∨ b = j := by
    generalize (Finset.univ : Finset (Fin n)) = s
    refine Finset.induction_on s ⟨Λ, h1 hg, by simp⟩ fun b s _ ⟨Λ', l1, aux_sym_1247⟩ => ?_
    by_cases f : H.wt b ≠ 0 → b ∈ aux_sym_10349
    · exact ⟨Λ', l1, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun a _ => .inl (f a), aux_sym_1247⟩⟩
    obtain ⟨f1, f2⟩ := Classical.not_imp.1 f
    obtain ⟨_, _, η, d⟩ := γ.aux_sym_8325.aux_lem_22895 f1
    have dt : ∀ a, H.wt a ⬝ᵥ ((2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) = 2 * H.wt a ⬝ᵥ η - H.wt i ⬝ᵥ η * H.wt a ⬝ᵥ ν := fun a => by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨d1, d2⟩ := d.aux_sym_2926 i
    refine ⟨_, AuxNs3190.aux_sym_3547 (ν := (2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) (γ.map aux_sym_5862.toRingHom) (δ.map aux_sym_5862.toRingHom) l1 fun q r t => by_contra fun o => t ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ t => .inr ?_, fun a q r t => aux_sym_1247 a q r t.1⟩⟩
    · have := congrFun₂ (cm _ u (by rw [dt, c.two]; ring) fun a t => by rw [dt, z0 c pi a t, z0 d (aux_sym_6212 b f1 f2) a t]; simp) q r
      rw [AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul, mul_comm] at this
      refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (orderOf_dvd_sub_iff_zpow_eq_zpow.2 (Units.ext (mul_right_cancel₀ o this)).symm) ?_)
      have := c.aux_sym_2926 q; have := c.aux_sym_2926 r; have := d.aux_sym_2926 q; have := d.aux_sym_2926 r
      rw [dt, dt]
      generalize H.wt i ⬝ᵥ η = e at *
      interval_cases e <;> omega
    · have t1 := (dt b).symm.trans (aux_sym_10.aux_iff_lem_1787.1 t).2
      have := c.aux_sym_2926 b
      rw [d.two] at t1
      obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ : H.wt b ⬝ᵥ ν = 2 ∧ H.wt i ⬝ᵥ η = 2 ∨ H.wt b ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ η = -2 := by
        generalize H.wt i ⬝ᵥ η = e at *
        interval_cases e <;> omega
      exacts [.inl (γ.aux_sym_8325.aux_sym_187 c d e1 e2), .inr (γ.aux_sym_8325.aux_sym_187 c.symm d (by simp [e1]) (by simp [c.aux_sym_191, e2]))]
  obtain ⟨g, a1, y, aux_sym_2778, rfl⟩ := aux_sym_10.aux_lem_28196 (P := fun g => ∃ a ∈ G H A ⊤, ∃ y ∈ B, g = a * y)
    (fun t _ => ⟨_, aux_lem_7219 (aux_sym_10.aux_sym_10577 t), 1, one_mem _, (mul_one _).symm⟩)
    (fun b q r s _ => (aux_sym_1247 b (Finset.mem_univ b) q r).elim (fun f => ⟨1, one_mem _, _, aux_mem_lem_1901 q (Set.mem_image_of_mem _ f) trivial, (one_mul _).symm⟩)
      fun f => ⟨_, aux_mem_lem_2281 q ((hA b q).2 f) trivial, 1, one_mem _, (mul_one _).symm⟩)
    (by rintro _ _ ⟨a, a1, s, s1, rfl⟩ ⟨b, aux_sym_8407, t, t1, rfl⟩; exact ⟨_, mul_mem a1 aux_sym_8407, aux_sym_2765 aux_sym_8407 s1 t1⟩) l1
  obtain ⟨w, hw⟩ := γ.two
  rw [map_mul, ← mulVec_mulVec, bi (P := fun y => χ.mapMatrix y *ᵥ v = v) (by rw [map_one, one_mulVec]) (fun b q s => by
    have : ad H.L k (Pi.single b 1) *ᵥ v = 0 := by rw [← aux_sym_2167, mulVec_mulVec, ← (pc _).eq, ← pa, aux_sym_9003 b q, aux_eq_zero_lem_1359, zero_mulVec]
    rw [aux_sym_1708 _ γ.two]
    simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero, one_mulVec])
    (fun a b p q => by rw [map_mul, ← mulVec_mulVec, q, p]) y aux_sym_2778] at aux_sym_6589
  obtain ⟨-, r, r1, s1⟩ := aux_sym_10299 γ δ c hA aux_sym_8265 (S := ⟨⟨{a | a ∈ G H A ⊤ ∧ ∃ y ∈ B, a * y ∈ S}, fun {a b} ⟨a1, s, s1, s2⟩ ⟨aux_sym_8407, t, t1, t2⟩ =>
      let ⟨r, r1, r2⟩ := aux_sym_2765 (a := a) aux_sym_8407 s1 t1; ⟨mul_mem a1 aux_sym_8407, r, r1, r2 ▸ mul_mem s2 t2⟩⟩, one_mem _, 1, one_mem _, mul_mem (one_mem S) (one_mem S)⟩)
    (fun _ a => a.1) (fun t a => ⟨aux_lem_7219 a, 1, one_mem _, mul_mem (h2 a) (one_mem S)⟩) χ ⟨a1, y, aux_sym_2778, hg⟩ v0 aux_sym_6589 hz (a / 3)
  obtain ⟨r', -, aux_sym_1252, -⟩ := γ.aux_lem_11867 r1
  have e := aux_sym_10.aux_eq_lem_16063 (aux_sym_10.aux_eq_lem_8999 γ.toAuxStruct77 hi (a / 3)) aux_sym_1252
  have := mul_mem (mul_mem (mul_mem (h2 (aux_sym_10.subring_mem_lem_12 ν w)) s1) (h2 (aux_sym_10.subring_mem_lem_12 (-ν) w))) (mem_of_submonoid_lem s1 e (mul_eq_one_comm.1 e))
  rwa [← mul_assoc (H.aux_sym_9569 ν w), aux_eq_lem_6558, mul_assoc _ _ r,
    (bi (P := Commute (H.aux_sym_9569 ν w)) (Commute.one_right _) (fun b q s => by
      rw [Commute, SemiconjBy, aux_eq_lem_6558, z0 c pi b q, _root_.zpow_zero, Units.val_one, one_mul]) (fun _ _ => Commute.mul_right) r r1).eq,
    mul_assoc (x H i _), mul_assoc r, aux_sym_10.aux_eq_lem_1721, mul_one, mul_assoc, ← mul_assoc r, aux_sym_1252, one_mul, γ.aux_sym_9418 hi, c.two, zpow_ofNat, Units.val_pow_eq_pow_val, hw,
    show (2 : F) ^ 2 * (a / 3) + -(a / 3) = a by have := γ.three.ne_zero; field_simp; ring] at this

structure AuxNs5501 (p : ℕ) {W : Type} [CommRing W] [IsLocalRing W] (σ : W →+* W) : Prop where
  hp : p.Prime
  reg : IsRegular (p : W)
  max : maximalIdeal W = .span {(p : W)}
  fr : aux_sym_4504.Lift p σ
theorem aux_lem_14893 (aux_sym_7314 : aux_sym_4504.auxDef_6781) {p} (e : aux_sym_4504.Loc p) : AuxNs5501 p e.ringHomDef_149 :=
  let ⟨⟨_, _, a⟩, b, _, c, _⟩ := aux_sym_7314.2 p e
  ⟨e.v.hp.1, b.1, a.trans (congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (by simp)))), c⟩
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
instance h_step_339 : IsLocalHom (σ.eqLocus (.id W)).subtype := ⟨fun a h => let ⟨b, e⟩ := h.exists_right_inv
  IsUnit.of_mul_eq_one ⟨b, h.mul_left_cancel ((congrArg (· * σ b) a.2.symm).trans (by rw [← map_mul]; exact (congrArg σ e).trans ((map_one σ).trans e.symm)))⟩
    (Subtype.ext e)⟩
instance : IsLocalRing (σ.eqLocus (.id W)) := (σ.eqLocus (.id W)).subtype.domain_isLocalRing
theorem AuxNs5501.aux_sym_81 (w : AuxNs5501 p σ) {a : W} : residue W a = 0 ↔ (p : W) ∣ a := by rw [residue_eq_zero_iff, w.max, Ideal.mem_span_singleton]
theorem AuxNs5501.aux_sym_111 (w : AuxNs5501 p σ) {c : ℕ} (h : c < p) : IsUnit (c.factorial : σ.eqLocus (.id W)) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField W) (w.hp.coprime_factorial_of_lt h)
  refine isUnit_of_map_unit ((residue W).comp (Subring.subtype _)) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue W) p, w.aux_sym_81.2 dvd_rfl, mul_zero, zero_add, ← map_natCast ((residue W).comp (σ.eqLocus (.id W)).subtype)] at e
theorem AuxNs5501.aux_sym_148 (w : AuxNs5501 p σ) (j : ℕ) {a : σ.eqLocus (.id W)} (h : (p : W) ^ j ∣ a.1) : (p : σ.eqLocus (.id W)) ^ j ∣ a :=
  let ⟨b, e⟩ := h; ⟨⟨b, (w.reg.pow j).left (by simpa [e] using (a.2 : σ a = a))⟩, Subtype.ext (by simpa using e)⟩
theorem AuxNs5501.aux_decl_54 [Fact p.Prime] (w : AuxNs5501 p σ) : ∃ (ψ : σ.eqLocus (.id W) →+* ZMod p) (χ : ZMod p →+* ResidueField W),
    χ.comp ψ = (residue W).comp (Subring.subtype _) := by
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue W) p).symm.trans (w.aux_sym_81.2 dvd_rfl))
  let χ := ZMod.castHom (dvd_refl p) (ResidueField W)
  let e := RingEquiv.ofBijective χ.rangeRestrict ⟨fun _ _ h => χ.injective (congrArg Subtype.val h), χ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (((residue W).comp (Subring.subtype _)).codRestrict _ fun a => (bot_le : ⊥ ≤ χ.fieldRange)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (by
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub]
      have := w.fr a
      rw [show σ a = a from a.2] at this
      exact w.aux_sym_81.2 (Ideal.mem_span_singleton.1 this)))), χ,
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem aux_eq_lem_6762 (γ : aux_sym_8465 H (σ.eqLocus (.id W))) (δ : AuxNs1249 H (σ.eqLocus (.id W))) {g : aux_sym_5046 n W} (hg : g ∈ G H Λ ⊤) (e : g.map σ = g) :
    ∃ g₀ ∈ G H Λ ⊤, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := by
  have γ' := γ.map (Subring.subtype _)
  obtain ⟨g, rfl⟩ : ∃ g₀, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := ⟨of fun a b => ⟨g a b, congrFun₂ e a b⟩, rfl⟩
  obtain ⟨g', e'⟩ := ((isUnit_iff_isUnit_det g).2 (isUnit_of_map_unit (Subring.subtype _) _ (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (γ'.aux_lem_22736 hg).1))).exists_right_inv
  have s := aux_mem_lem_2590 _ (Subring.subtype_injective _) (γ'.aux_le_lem_5300 hg).2
  exact ⟨g, γ.lift δ (residue _) residue_surjective (aux_sym_10.aux_lem_22869 (γ'.aux_le_lem_5300 hg).1) e' s (aux_mem_lem_1933 e' s)
    (AuxNs3190.aux_lem_18527 ⟨γ.map (residue _), δ.map (residue _)⟩ (ResidueField.map (Subring.subtype _)) (aux_sym_6413 (residue W) γ'.two hg)), rfl⟩
theorem aux_mem_lem_2187 (γ : aux_sym_8465 H (σ.eqLocus (.id W))) {μ g} (hg : g ∈ G H (aux_sym_1389 ⊤ μ) ⊤) : (σ.eqLocus (.id W)).subtype.mapMatrix g ∈ aux_sym_6390.aux_sym_7044 H μ σ :=
  ⟨aux_sym_6413 _ γ.two hg, Matrix.ext fun a b => (g a b).2⟩
theorem eq_of_submonoid_lem [IsDomain W] (w : AuxNs5501 p σ) (hp : 17 < p) (γ : aux_sym_8465 H (σ.eqLocus (.id W))) (δ : AuxNs1249 H (σ.eqLocus (.id W))) {μ k} {S : Submonoid (aux_sym_5046 n W)}
    (h1 : ↑S ⊆ aux_sym_6390.aux_sym_7044 H μ σ) (h2 : ∀ g ∈ aux_sym_6390.aux_sym_7044 H μ σ, aux_sym_6390.aux_sym_7783 p k g 1 ∨ g ∈ T H ⊤ → g ∈ S) (h3 : ∀ i, H.wt i ≠ 0 → H.wt i ⬝ᵥ μ = 0 → ∃ h ∈ S, ∃ π,
      aux_sym_6390.aux_sym_6941 H π i ∧ (∀ ν (u : Wˣ), aux_sym_6390.aux_sym_10459 H π i ν → σ u = u → aux_sym_6390.aux_sym_7783 p 1 (h * H.aux_sym_9569 ν u) (H.aux_sym_9569 ν u * h)) ∧ ∃ (x : W) (v : _),
        IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : W) ∣ (h *ᵥ v - x • v) j) : ↑S = aux_sym_6390.aux_sym_7044 H μ σ := by
  have := Fact.mk w.hp
  obtain ⟨ψ, χ, q⟩ := w.aux_decl_54
  let ι := (σ.eqLocus (.id W)).subtype
  have aux_sym_9412 : Function.Injective (ι.mapMatrix (m := Fin n)) := map_injective (Subring.subtype_injective _)
  have aux_sym_5270 : ∀ a, ψ a = 0 ↔ (p : W) ∣ ι a := fun a => by rw [← w.aux_sym_81, ← map_eq_zero χ]; exact Eq.congr_left (RingHom.congr_fun q a)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have sj := ZMod.ringHom_surjective ψ
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ sj
  have s1 : S.comap ι.mapMatrix ≤ G H (aux_sym_1389 ⊤ μ) ⊤ := fun g a => let ⟨_, b, d⟩ := aux_eq_lem_6762 γ δ (h1 a).1 (h1 a).2; aux_sym_9412 d ▸ b
  have s2 : T H ⊤ ≤ S.comap ι.mapMatrix := fun g a => h2 _ (aux_mem_lem_2187 γ (aux_lem_7219 a)) (.inr (aux_mem_lem_1440 ι a))
  have aux_sym_7098 := (aux_sym_2474 ψ sj).trans (Submonoid.monotone_map s2)
  have aux_sym_9858 : G H (aux_sym_1389 ⊤ μ) ⊤ ≤ (S.comap ι.mapMatrix).map ψ.mapMatrix := sup_le aux_sym_7098 (aux_sym_2393 fun i hi b a _ => by
    obtain ⟨h, a1, π, ⟨p1, p2, aux_sym_838⟩, a2, z, v, aux_sym_7014, ⟨t, aux_sym_619⟩, aux_sym_2634, aux_sym_6603⟩ := h3 i hi b.2
    obtain ⟨h, -, rfl⟩ := aux_eq_lem_6762 γ δ (h1 a1).1 (h1 a1).2
    have sg : ∀ b, (residue W).mapMatrix π *ᵥ Pi.single b 1 = residue W ∘ (π *ᵥ Pi.single b 1) := fun b => by ext; simp
    have h_step_24422 : ∀ b : Fin n, residue W ∘ Pi.single b 1 = Pi.single b 1 := fun b => by ext; simp [Pi.single_apply, apply_ite (residue W)]
    refine mem_of_ring_hom_submonoid_lem (AuxNs2521.aux_lem_1280 p (by omega)) (by rw [hu, Nat.card_eq_fintype_card, ZMod.card_units]; omega) (γ.map ψ) (δ.map ψ) χ (by rintro _ ⟨g, a, rfl⟩; exact aux_sym_6413 ψ γ.two (s1 a)) aux_sym_7098 hi (π := (residue W).mapMatrix π)
      (fun y => ?_) (by rw [sg, aux_sym_838, h_step_24422]) (aux_sym_10349 := {b | π *ᵥ Pi.single b 1 = 0}) (fun b f => by rw [sg, f]; ext; simp) (fun b f t => ?_) ⟨h, a1, rfl⟩
      (fun ν u f t => ?_) (v := residue W ∘ v) (z := residue W z) (fun f => (aux_sym_619.map (residue W)).ne_zero (congrFun f t)) (by rw [aux_eq_lem_724, aux_sym_2634])
      (funext fun b => ?_) (fun ⟨y, f⟩ => (aux_sym_7014.map (residue W)).ne_zero (by
        rw [map_sub, map_pow, pow_mul, ← f, ← map_pow, ZMod.pow_card_sub_one_eq_one y.ne_zero, map_one, map_one, sub_self])) a
    · obtain ⟨y, rfl⟩ := (residue_surjective (R := W)).comp_left y
      exact aux_eq_lem_10227 (H := H) (residue W) y ▸ (p2 y).map (residue W).mapMatrix
    · obtain ⟨y, d, hd, -, -, d2⟩ := (γ.map ι).aux_decl_305
      have c1 := aux_sym_10.aux_sym_139 (g := π) (i := b) (j := b) fun r o => (d2 r b fun u => o (H.one _ _ u.symm f).symm).mul_right_eq_zero.1 (by
        have := congrFun₂ (p2 y).eq r b
        rw [hd, mul_diagonal, diagonal_mul] at this
        linear_combination -this)
      have c2 := congrFun (congrArg (π *ᵥ ·) c1) b
      simp only [mulVec_mulVec, p1, mulVec_smul] at c2
      rw [sg, c1, mul_left_cancel₀ (a := π b b) (fun o => t (show _ = _ by rw [c1, o, zero_smul])) (show π b b * π b b = π b b * 1 by simpa using c2.symm),
        one_smul, h_step_24422]
    · obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom ψ sj this u
      have := a2 ν (Units.map (ι : σ.eqLocus (.id W) →* W) u) ⟨f, t⟩ u.1.2
      rw [← aux_sym_10593, ← map_mul, ← map_mul] at this
      refine (aux_sym_10593 ψ ν u ▸ sub_eq_zero.1 ?_ : ψ.mapMatrix h * H.aux_sym_9569 ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) = H.aux_sym_9569 ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) * ψ.mapMatrix h)
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Matrix.ext fun r o => (aux_sym_5270 _).2 (pow_one (p : W) ▸ Ideal.mem_span_singleton.1 (this r o))
    · rw [aux_decl_370, q, ← aux_decl_370 ι, aux_eq_lem_724]
      exact (sub_eq_zero.1 ((map_sub (residue W) _ _).symm.trans (w.aux_sym_81.2 (aux_sym_6603 b)))).trans (map_mul (residue W) z (v b)))
  have aux_sym_4813 : ∀ j, ∀ g ∈ G H (aux_sym_1389 ⊤ μ) ⊤, ∃ s ∈ S.comap ι.mapMatrix, idealDef_9 (.span {(p : σ.eqLocus (.id W)) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => exact fun g a => let ⟨s, b, d⟩ := aux_sym_9858 (aux_sym_6413 ψ γ.two a); ⟨s, b, fun r o => Ideal.mem_span_singleton.2 (w.aux_sym_148 1 ((pow_one (p : W)).symm ▸
        (aux_sym_5270 _).1 ((map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun₂ d r o).symm))))⟩
    | succ j ih => exact fun g => δ.aux_sym_4794 (fun ν g => γ.aux_lem_17084 δ) w.hp (by omega) (fun u => (u.map ψ).ne_zero (by simp)) s1 s2 j ih
  refine h1.antisymm fun g a0 => ?_
  obtain ⟨g, a, rfl⟩ := aux_eq_lem_6762 γ δ a0.1 a0.2
  obtain ⟨s, b, d⟩ := aux_sym_4813 k g a
  obtain ⟨s', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := γ.aux_lem_3476 (s1 b)
  rw [← mul_one g, ← aux_sym_5404, ← mul_assoc, map_mul]
  refine mul_mem (h2 _ (aux_mem_lem_2187 γ (mul_mem a aux_sym_8407)) (.inl fun r o => Ideal.mem_span_singleton.2 ?_)) b
  rw [← map_one ι.mapMatrix, ← map_sub]
  have := map_dvd ι ((pow_dvd_pow _ k.le_succ).trans (Ideal.mem_span_singleton.1
    (aux_iff_lem_1830.2 (by rw [map_mul, aux_iff_lem_1830.1 d, ← map_mul, aux_sym_6691]) r o : (g * s' - 1) r o ∈ _)))
  rwa [map_pow, map_natCast] at this
theorem aux_sym_2397 (aux_sym_7314 : aux_sym_4504.auxDef_6781) : aux_sym_6390.submonoidDef_3 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.aux_sym_9587
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((aux_lem_14893 aux_sym_7314 e).aux_sym_111 (by omega))
  exact eq_of_submonoid_lem (aux_lem_14893 aux_sym_7314 e) (by omega) γ δ

end aux_sym_6671.aux_sym_5566
