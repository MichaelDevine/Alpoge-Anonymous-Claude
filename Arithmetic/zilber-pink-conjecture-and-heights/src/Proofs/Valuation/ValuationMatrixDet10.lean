import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.MvPolynomial.MvpolyPolyMatrix244
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent3
import Proofs.Derivation.DerivationMvpolyPoly64
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Finset AuxStruct54 aux_sym_6671.L Complex
open AuxNs6498 (Frame AuxStruct121 Over aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_4504 (aux_sym_6649 AuxNs3051 aux_sym_6522 aux_sym_7528 aux_sym_1456 AuxNs462 AuxNs6441 auxDef_3608 derivationRingHomSumDef)

variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}
section
variable {s : AuxNs6498.AuxNs38} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
def aux_sym_260 (s : AuxNs6498.AuxNs38) (E : Matrix (Fin s.N) (Fin D.n) ℂ) (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 s.N ℂ := ad s.L ℂ (E *ᵥ (I • aux_sym_135 y))
theorem aux_sym_1099 {u v : aux_sym_3583 s.N ℂ} (h : ∀ a b, (s.w a : ℕ) + s.w b = 2 → u a = 0 ∨ v b = 0) : u ⬝ᵥ aux_sym_9261 s.L ℂ *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases c : (s.w a : ℕ) + s.w b = 2
  · rcases h a b c with z | z <;> simp [z]
  have : (s.L.c a * s.L.c b).trace = 0 := sum_eq_zero fun i _ => mul_apply.trans (sum_eq_zero fun j _ => by_contra fun z => by
    have := s.aux_sym_8744 a j i (left_ne_zero_of_mul z)
    have := s.aux_sym_8744 b i j (right_ne_zero_of_mul z)
    omega)
  simp [aux_sym_9261, this]
variable (F : Frame s y E)
include F
theorem aux_sym_625 (v : aux_sym_3583 s.N ℂ) : ∃ z, E *ᵥ z = v :=
  (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (F.1.trans (by simp))).ge trivial
theorem aux_decl_336 {A B : aux_sym_5046 s.N ℂ} (h : A * E = B * E) : A = B := ext_of_mulVec_single fun i => by
  obtain ⟨z, e⟩ := aux_sym_625 F (Pi.single i 1)
  rw [← e, mulVec_mulVec, h, mulVec_mulVec]
theorem aux_lem_613 (z : aux_sym_3583 D.n ℂ) : aux_sym_260 s E y *ᵥ E *ᵥ z = E *ᵥ ad D.L ℂ (I • aux_sym_135 y) *ᵥ z := by rw [mulVec_mulVec, aux_sym_260, ← F.2.1, mulVec_mulVec]
theorem row {a : Fin s.N} (h : s.w a = 0) (z : aux_sym_3583 D.n ℂ) : (E *ᵥ D.pm y *ᵥ z) a = (E *ᵥ z) a :=
  (dotProduct_mulVec (E a) _ z).trans (congrArg (· ⬝ᵥ z) ((F.2.2.2.2 a).2 h))
variable (hy : y ∈ D.X)
include hy
theorem low {a : Fin s.N} (h : s.w a = 0) (v : aux_sym_3583 s.N ℂ) : (aux_sym_260 s E y *ᵥ v) a = v a := by
  obtain ⟨z, rfl⟩ := aux_sym_625 F v
  have : D.pm y * ad D.L ℂ (I • aux_sym_135 y) = D.pm y := by
    rw [aux_sym_8511, pm, aux_sym_905, smul_mul_assoc, sub_mul, smul_mul_smul_comm, I_mul_I, mul_smul_comm, ← pow_succ, complex_eq_lem_155 (aux_sym_122.aux_sym_4841 hy),
      ← pow_two, smul_neg, sub_neg_eq_add, neg_one_smul, neg_add_eq_sub]
  rw [aux_lem_613 F, ← row F h, mulVec_mulVec z, this, row F h]
theorem eq_zero_of_complex_lem_76 {Z : aux_sym_3583 s.N ℂ} (f : aux_sym_6440 s.w (ad s.L ℂ Z)) {a : Fin s.N} (h : s.w a = 0) : Z a = 0 := by
  rw [← low F hy h Z, aux_sym_260, aux_eq_lem_10312, Pi.neg_apply, neg_eq_zero]
  refine sum_eq_zero (s := univ) fun c _ => mul_eq_zero.2 ((eq_or_ne (s.w c) 0).symm.imp (fun x => f a c (h ▸ x.bot_lt)) fun x => ?_)
  rw [← row F x, pm, aux_sym_905, pow_two]
  simp [mulVec_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, aux_sym_6513]
theorem aux_sym_5325 (k : (aux_sym_9261 s.L ℚ).det ≠ 0) : AuxNs3239 s.w (aux_sym_260 s E y) := fun i j l => by
  have nd : ∀ u : aux_sym_3583 s.N ℂ, (∀ v, u ⬝ᵥ aux_sym_9261 s.L ℂ *ᵥ v = 0) → u = 0 := fun u h => eq_zero_of_vecMul_eq_zero (M := aux_sym_9261 s.L ℂ)
    (fun z => k (Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_det _).trans ((congrArg det (Matrix.ext fun _ _ =>
      Rat.cast_intCast _)).trans (z.trans Rat.cast_zero.symm)))))
    (funext fun a => (dotProduct_single_one _ a).symm.trans ((dotProduct_mulVec _ _ _).symm.trans (h (Pi.single a 1))))
  have sk := aux_eq_lem_8861 (L := s.L) (E *ᵥ (I • aux_sym_135 y))
  change ∀ u v, (aux_sym_260 s E y *ᵥ u) ⬝ᵥ _ = -(u ⬝ᵥ aux_sym_9261 s.L ℂ *ᵥ aux_sym_260 s E y *ᵥ v) at sk
  have mid : ∀ v a, s.w a ≠ 2 → (aux_sym_260 s E y *ᵥ aux_sym_260 s E y *ᵥ v - aux_sym_260 s E y *ᵥ v) a = 0 := fun v a h => by
    obtain ⟨z, rfl⟩ := aux_sym_625 F v
    have : ad D.L ℂ (I • aux_sym_135 y) * ad D.L ℂ (I • aux_sym_135 y) - ad D.L ℂ (I • aux_sym_135 y) = (2 : ℂ) • D.aux_sym_68 y := by
      rw [aux_sym_8511, aux_sym_68, aux_sym_905, smul_mul_smul_comm, I_mul_I, smul_neg, smul_inv_smul₀ two_ne_zero, pow_two, neg_one_smul, neg_add_rev,
        sub_eq_add_neg]
    rw [aux_lem_613 F, aux_lem_613 F, ← mulVec_sub, mulVec_mulVec z, ← sub_mulVec, this, smul_mulVec, mulVec_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ ((dotProduct_mulVec (E a) _ z).trans (by rw [(F.2.2.2.2 a).1 h, zero_dotProduct]))
  have e : ∀ a, (s.w a : ℕ) ≠ s.w j → (Pi.single j 1 : aux_sym_3583 s.N ℂ) a = 0 := fun a x => Pi.single_eq_of_ne (fun z => x (by rw [z])) 1
  rw [show aux_sym_260 s E y i j = (aux_sym_260 s E y *ᵥ Pi.single j 1) i by simp]
  by_cases c : s.w i = 0
  · rw [low F hy c, c]; simp [Pi.single_apply]
  by_cases c' : s.w j = 2
  · rw [eq_neg_of_add_eq_zero_left (nd (aux_sym_260 s E y *ᵥ Pi.single j 1 + Pi.single j 1) fun v => by
      rw [add_dotProduct, sk, neg_add_eq_sub, ← dotProduct_sub, ← mulVec_sub]
      exact aux_sym_1099 fun a b x => (eq_or_ne (s.w b) 0).symm.imp (fun z => e a (by omega)) fun z => sub_eq_zero.2 (low F hy z v).symm),
      Pi.neg_apply, Pi.single_apply]
    split_ifs with x
    · rw [x, c']; norm_num
    · exact neg_zero
  have u := mid (Pi.single j 1) i (by omega)
  rw [eq_neg_of_add_eq_zero_left (nd (aux_sym_260 s E y *ᵥ aux_sym_260 s E y *ᵥ Pi.single j 1 + aux_sym_260 s E y *ᵥ Pi.single j 1) fun v => by
    rw [add_dotProduct, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← dotProduct_sub, ← mulVec_sub]
    exact aux_sym_1099 fun a b x => (eq_or_ne (s.w b) 2).imp (fun z => e a (by omega)) (mid v b)), Pi.sub_apply, Pi.neg_apply] at u
  rw [show (s.w i : ℕ) = 1 by omega, Nat.cast_one, sub_self, ite_self]
  linear_combination -u / 2
end

variable {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p) {R : Type} [CommRing R]
abbrev aux_sym_5994 : Ideal e.W := Ideal.span {(p : e.W)}
structure aux_sym_10496 : Prop where
  aux_sym_9957 : aux_sym_4504.auxDef_8135
  aux_sym_7314 : aux_sym_4504.auxDef_6781
  c2 : F.aux_sym_2246
  ok : ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, AuxNs6498.Lift a φ) ∧ ∀ φ, AuxNs6498.Lift a φ → ∀ x G, AuxNs3051 e a e.ringHomDef_149 x G → aux_sym_7528 p e.H (e.aux_sym_78 a φ) e.ringHomDef_149 x G
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, AuxNs6498.Lift a φ → ∀ x, ∃ G, aux_sym_7528 p e.H (e.aux_sym_78 a φ) e.ringHomDef_149 x G
  wn : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, AuxNs6498.Lift a φ → ∀ x G, aux_sym_7528 p e.H (e.aux_sym_78 a φ) e.ringHomDef_149 x G → aux_sym_1456 p e.H e.μ ⊤ G
  ty : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, AuxNs6498.Lift a φ → ∀ x x' Y, aux_sym_6522 e.H (e.aux_sym_78 a φ) (aux_sym_5994 e) x x' Y →
    aux_sym_5566.idealDef_9 (aux_sym_5994 e) Y 1 ∧ (AuxNs6441 e.H e.μ Y → x' = x)
  nat : ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M', ∀ φ φ' η Γ, AuxNs6498.Lift a φ → AuxNs6498.Lift b φ' → AuxNs6498.Flat a b η Γ → ∀ x x' Y Y',
    aux_sym_6522 e.H (e.aux_sym_78 a φ) (aux_sym_5994 e) x x' Y → aux_sym_6522 e.H (e.aux_sym_78 b φ') (aux_sym_5994 e) (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
theorem aux_sym_265 (aux_sym_9957 : aux_sym_4504.auxDef_8135) (aux_sym_7314 : aux_sym_4504.auxDef_6781) (c2 : F.aux_sym_2246) (ok : aux_sym_4504.ringHomDef_31) (ty : aux_sym_4504.aux_sym_1345) (nat : aux_sym_4504.auxDef_9725) (fb : aux_sym_4504.aux_sym_10213) (aux_sym_7426 : aux_sym_4504.AuxNs2885) :
    aux_sym_4504.primeDef_117 fun e _ => aux_sym_10496 e := fun D C g S => by
  obtain ⟨c₀, -, h0⟩ := ok D C g S
  obtain ⟨c₁, -, h1⟩ := ty _ _ _ g.hH.1
  obtain ⟨c₂, -, h2⟩ := nat _ _ _ g.hH.1
  obtain ⟨c₃, -, h3⟩ := fb _ _ _ g.hH.1
  obtain ⟨c₄, -, h4⟩ := aux_sym_7426 _ _ _ g.hH.1
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄ + 4, by omega, fun p _ e x l => ?_⟩
  replace h0 := h0 p e x (by omega)
  subst x
  obtain ⟨-, pad, -, aux_sym_4565, -⟩ := aux_sym_7314.2 p e.toLoc
  have mu : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; omega)
  have hp := e.v.hp.1
  have pd : aux_sym_4504.aux_sym_6279 p (aux_sym_5994 e) p := ⟨pad.1, pad.1, pad.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
    ideal_of_prime_lem_6 hp (by omega) pad.2⟩
  refine ⟨aux_sym_9957, aux_sym_7314, c2, fun M a m => ⟨(h0 M a m).1, fun φ f x G ⟨ψ, k, u⟩ => ((h0 M a m).2 ψ k).2 φ f _ _ x G pad aux_sym_4565 u⟩,
    fun M a m φ f x => (h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad aux_sym_4565).1.exists,
    fun M a m φ f x G u => ((h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad aux_sym_4565).2 G u).1,
    fun M a m φ f x x' Y t => ?_, fun M M' a m b m' φ φ' η Γ f f' fl x x' Y Y' t t' =>
      h2 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ _ ⊤ η Γ ((h0 M' b m').2 φ' f').1 (fun i => ?_) _ _ x x' Y Y' pd t.1 t t'⟩
  · have T := fun x x' => h1 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x x' pd
    have aux_sym_5355 : AuxNs462 (aux_sym_5994 e) x x := fun r => sub_self (x r) ▸ zero_mem _
    obtain ⟨⟨Y₁, u, w⟩, z⟩ := T x x aux_sym_5355
    obtain rfl : Y₁ = 1 := (z _ u).1.1.1.mul_left_cancel ((w _ ((z _ u).2.2.2 x _ aux_sym_5355 u)).trans (mul_one _).symm)
    have ex : aux_sym_4504.ex e.H ((p : e.W) • (0 : aux_sym_3583 e.s.N e.W)) = 1 := by simp [aux_sym_4504.ex, aux_eq_zero_lem_1359]
    exact ⟨((T x x' t.1).2 Y t).2.1, fun fl => ((h4 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x pd).1 0
      fun i z => (z rfl).elim).unique ⟨t.1, Y, t, ((congrArg (Y * ·) ex).trans (mul_one Y)).symm ▸ fl⟩
        ⟨aux_sym_5355, 1, u, ((one_mul _).trans ex).symm ▸ fun i j l => one_apply_ne fun z => l.ne (by rw [z])⟩⟩
  · have := fl i
    rw [← e.hH.2.1] at this
    simpa only [derivationRingHomSumDef, aux_sym_6649.aux_sym_78, RingHom.id_apply, a.dt, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true] using this

theorem aux_iff_lem_355 {G : aux_sym_5046 e.s.N R} : AuxNs6441 e.H e.μ G ↔ aux_sym_6440 e.s.w G := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i; have := e.hH.2.2 j; omega)
theorem aux_iff_lem_1959 {z : e.w.V} : IsUnit z ↔ 1 ≤ e.v.ν z := ⟨fun h => by
  obtain ⟨b, x⟩ := h.exists_right_inv
  have := congrArg (fun t : e.w.V => e.v.ν t) x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.aux_sym_3482 _).1 b.2)), fun h => .of_mul_eq_one
    ⟨z.1⁻¹, (e.aux_sym_3482 _).2 (map_inv₀ e.v.ν z.1 ▸ inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))⟩
theorem aux_lem_219 {z : ℂ} : e.w.V.valuation z < 1 ↔ e.v.ν z < 1 := by
  rcases eq_or_ne z 0 with rfl | x
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos x), ← inv_le_one₀ ((Valuation.pos_iff _).2 x), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.aux_sym_3482]
theorem ring_hom_eq_of_det_lem (aux_sym_9957 : aux_sym_4504.auxDef_8135) (aux_sym_7314 : aux_sym_4504.auxDef_6781) {M : ℕ} (a : AuxStruct121 e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R)
    (aux_sym_5952 : IsUnit (x (of fun i j => a.d i (f j)).det)) (hf : ∀ j, x (f j) ∈ e.ι.range) : ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x := by
  obtain ⟨⟨-, h, aux_sym_4537⟩, pad, -, -, -, -, aux_sym_4713, -⟩ := aux_sym_7314.2 p e.toLoc
  have inj : Function.Injective e.ι := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) h))
  have mm : ∀ z : e.w.V, z ∈ IsLocalRing.maximalIdeal _ ↔ e.v.ν z < 1 := fun z => (aux_iff_lem_1959 e).not.trans not_le
  have un : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a h => by
    replace h : 1 ≤ e.v.ν a.1 := (aux_iff_lem_1959 e).1 h
    exact .of_mul_eq_one ⟨a.1⁻¹, (e.aux_sym_3482 _).2 ((map_inv₀ e.v.ν a.1.1).trans_le (inv_le_one_of_one_le₀ h))⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => by rw [z] at h; norm_num at h))
  obtain ⟨f₀, aux_sym_4369, -⟩ := a.aux_sym_4369
  obtain ⟨s, aux_sym_8806⟩ := subring_finset_mem_of_mvpoly_lem aux_sym_4369
  obtain ⟨_, ⟨S, rfl⟩, l, H⟩ := ideal_local_ring_le_of_det_lem (aux_sym_9957 p _ _ a.t ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369) a.dt e.ι pad.2 (fun z => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (aux_sym_4713 z).imp fun b k => (Ideal.Quotient.eq.2 ((mm _).2 k)).symm)
    ((Ideal.ext fun b => Ideal.Quotient.eq_zero_iff_mem.trans (not_congr ⟨un b, fun u => u.map e.ι⟩)).trans
      (aux_sym_4537.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ)))) un aux_sym_8806 aux_sym_5952 hf
  obtain ⟨ρ, h_step_16186, aux_sym_9724, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ z ∈ S, e.v.ν z.1 ≤ ρ := by
    obtain ⟨z, m, k⟩ := (S.image (fun z => e.v.ν z.1) ∪ {0}).exists_max_image id (by simp)
    refine ⟨z, ?_, k 0 (by simp), fun y h => k _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    rcases mem_union.1 m with m | m
    · obtain ⟨y, h, rfl⟩ := mem_image.1 m
      exact (mm y).1 (l (Ideal.subset_span h))
    · exact mem_singleton.1 m ▸ one_pos
  have ad : ∀ (r : ℝ) (y z : e.w.V), e.v.ν y.1 ≤ r → e.v.ν z.1 ≤ r → e.v.ν (y + z).1 ≤ r := fun r y z a b =>
    (e.v.aux_sym_2268 _ _).trans (max_le a b)
  have P : ∀ n, ∀ z ∈ Ideal.span (S : Set e.w.V) ^ n, e.v.ν z.1 ≤ ρ ^ n := fun n => by
    induction n with
    | zero => exact fun z _ => (e.aux_sym_3482 _).1 z.2
    | succ n ih =>
      refine fun z m => Submodule.mul_induction_on (C := fun z => e.v.ν z.1 ≤ ρ ^ (n + 1)) (pow_succ (Ideal.span (S : Set e.w.V)) n ▸ m)
        (fun y a z b => ?_) (ad _)
      refine (map_mul e.v.ν y.1 z.1).trans_le (pow_succ ρ n ▸ mul_le_mul (ih y a) ?_ (e.v.ν.nonneg _) (pow_nonneg aux_sym_9724 n))
      exact Submodule.span_induction (p := fun z _ => e.v.ν z.1 ≤ ρ) hρ (e.v.ν.map_zero.trans_le aux_sym_9724) (fun y z _ _ => ad _ y z)
        (fun c z _ k => ((map_mul e.v.ν c.1 z.1).trans_le (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.aux_sym_3482 _).1 c.2))).trans k) b
  have K : ∀ r, (x r).1 ∈ e.K := fun r => (e.hK.2 _).2 fun ε k => by
    obtain ⟨n, u⟩ := exists_pow_lt_of_lt_one k h_step_16186
    obtain ⟨b, w⟩ := H n r
    obtain ⟨c, m, z⟩ := (e.hK.2 _).1 b.1.2 ε k
    exact ⟨c, m, sub_add_sub_cancel (x r).1 b.1.1 c ▸ Top.AuxNs6648.aux_lt_lem_84 e.v.aux_sym_2268 ((P n _ w).trans_lt u) z⟩
  exact ⟨((e.w.V.subtype.comp x).codRestrict e.K K).codRestrict e.W fun r => (x r).2, rfl⟩
theorem aux_sym_6741 (aux_sym_9957 : aux_sym_4504.auxDef_8135) (aux_sym_7314 : aux_sym_4504.auxDef_6781) : matrixDetRingHomDef_18 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => ring_hom_eq_of_det_lem e aux_sym_9957 aux_sym_7314 a⟩

end aux_sym_6671.AuxNs5964
