import Proofs.NumberField.NumberFieldMvpolyMatrixEq41
import Proofs.MvPolynomial.MvpolyPolyMatrixEq81

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_9049
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_10933 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K Filter
open aux_sym_6671.aux_sym_4504.A hiding aux_sym_6537
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
theorem aux_sym_7169.le {z : ℂ} (u : aux_sym_7169 x z) (l : x ≤ y) : aux_sym_7169 y z := let ⟨d, a, b, c⟩ := u
  ⟨d, a, ⟨b.1, fun σ => (b.2 σ).trans (Real.exp_le_exp.2 l)⟩, c.1, fun σ => (c.2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem aux_sym_544 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : x ^ b ≤ T ^ (a * b) := pow_mul T a b ▸ pow_le_pow_left₀ x0 u b
include h
theorem aux_lem_30084 (u : x ≤ T ^ a) (l : a ≤ b) : x ≤ T ^ b := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem aux_sym_287 (u : x ≤ T ^ a) (v : y ≤ T ^ a) : x + y ≤ T ^ (a + 1) := by
  have : 0 ≤ T ^ a := by positivity
  rw [pow_succ]
  nlinarith
theorem aux_le_lem_5784 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : c * x ≤ T ^ (c + a) := pow_add T c a ▸ mul_le_mul
  ((show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le h c)) u x0 (by positivity)
end
theorem aux_lem_9216 {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {R : Type} [CommRing R] {Λ} {A A' : Subring R} (h : A ≤ A') : aux_sym_5566.G H Λ A ≤ aux_sym_5566.G H Λ A' :=
  sup_le (aux_sym_5566.aux_sym_10381 fun ν _ a b => aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 ν (h a) (h b))) (aux_sym_5566.aux_sym_2393 fun _ a b _ c => aux_sym_5566.aux_mem_lem_2281 a b (h c))
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p}

theorem aux_eq_lem_1523 (E : aux_sym_2532 e) (aux_sym_4629 : ∀ P P' Q' : aux_sym_3628 e, aux_sym_8668 e.v.σ P P' → (aux_sym_8668 e.v.σ P Q' → aux_sym_4504.Eq P' Q') ∧
      ∀ g, aux_sym_8668 e.v.σ (P.aux_sym_53 g) (P'.aux_sym_53 (g.map e.σ))) (fr : ∀ (P : aux_sym_3628 e) h b, aux_sym_7954 P h b → ∀ g ∈ aux_sym_5566.G e.H ⊤ ⊤,
      aux_sym_7954 (P.aux_sym_53 g) (g * h) (g * b * (g.map e.σ)⁻¹)) {g} (m : g ∈ e.𝒢) {x y F} (o : g.aux_sym_7508 x y F) (k : H.AuxStruct297)
    (hk : ∀ z ∈ k, e.v.σ z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (z - q) < ε) (hx : ∀ r, x r ∈ e.w.V.toSubring ⊓ k.toSubring) {q}
    (aux_sym_1323 : q ∈ aux_sym_5566.G e.H ⊤ (e.w.V.toSubring ⊓ k.toSubring)) (aux_sym_1492 : AuxNs6441 e.H e.μ q) : AuxNs2521.aux_sym_8606 C e.v y ∧
      ∀ (P : aux_sym_3628 e) b γ, P.y = y → AuxStruct50 P b γ → ∃ b', AuxStruct50 (⟨y, 1, q * F⟩ : aux_sym_3628 e) b' γ := by
  obtain ⟨X, -, f, -⟩ := g.fr x y F o
  let aux_sym_1878 : g.R →+* e.w.V := x.codRestrict _ fun r => (hx r).1
  constructor
  · have le : ∀ j, e.v.ν (C.θ 3 y j) ≤ e.v.ν (C.θ 3 y g.i) := fun j => by
      rw [← f j, map_mul]; exact mul_le_of_le_one_left (e.v.ν.nonneg _) (aux_decl_395 (aux_sym_1878 _))
    obtain ⟨n0, i, n1⟩ := Q.aux_lem_9971 (C := C) e.v X
    have aux_sym_6544 := (n1.trans_le (le i)).antisymm (Q.aux_le_lem_2832 e.v y g.i)
    obtain ⟨T, t1, t2⟩ := g.aux_sym_4076
    refine ⟨X, ⟨T, t1, (map_prod _ _ _).trans (Finset.prod_eq_pow_card fun j m => ?_)⟩, fun i j => (hk _ ?_).2⟩
    · rw [← f j, map_mul, aux_sym_6544, show e.v.ν (x (g.f j)) = 1 from (aux_decl_395 (aux_sym_1878 _)).antisymm ((map_one e.v.ν).ge.trans
        (aux_iff_lem_35.1 (((t2 j m).map aux_sym_1878).dvd (a := 1)))), one_mul]
    · rw [← f i, ← f j, mul_div_mul_right _ _ (e.v.ν.pos_iff.1 (aux_sym_6544 ▸ n0))]
      exact div_mem (hx _).2 (hx _).2
  rintro ⟨y, a, aux_sym_2723⟩ b γ rfl ⟨rfl, ⟨h, -, -, -, mk⟩, h_step_15659, h_step_37974, c1, -⟩
  obtain ⟨c, G, z, aux_sym_4542⟩ := E.aux_sym_4542 mk
  obtain ⟨a, aux_sym_9440, j, x', xj, -, den, on⟩ := e.fld_1150.aux_sym_7911 g m aux_sym_1878 y F o
  have o' := (on x' y F).2 (xj ▸ o)
  obtain ⟨κ, rfl⟩ : ∃ κ : aux_sym_5046 e.s.N ℂ, aux_sym_2723 = κ * F := by
    obtain ⟨y₀, a₀, F₀, ⟨d, cd, α, u, rfl, t2, aux_sym_9222⟩, aux_sym_5270, h_step_41578⟩ := aux_mem_lem_1410 aux_sym_4542.2.1
    obtain ⟨δ, g, rfl⟩ := aux_lem_24660 u cd three_pos (aux_sym_10146 E.aux_lem_226) (mul_one (aux_sym_4055 p α) ▸ (show a₀ = _ from t2) ▸ aux_sym_5270)
    obtain ⟨κ, -, w⟩ := e.fld_1150.aux_sym_9570 3 3 a aux_sym_9440 c aux_sym_4542.2.1.1 _ _ _ _ _ _ o' (aux_lem_19496 g (aux_eq_lem_2869 δ y ▸ h_step_41578))
    exact ⟨aux_sym_3549 e h * κ, by rw [Matrix.mul_assoc, ← w]; exact aux_sym_9222.symm.trans (Matrix.mul_assoc _ _ _)⟩
  have aux_sym_7430 : ∀ κ, ∀ b ∈ aux_sym_8795 D p 3, aux_sym_6738 (⟨y, b, κ * F⟩ : aux_sym_3628 e) a x' κ := fun _ _ k => aux_sym_4421 aux_sym_9440 aux_lem_10780 k o'
  have fx : ∀ r, (x' r : ℂ) = e.v.σ (x' r) := fun r => (sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (aux_decl_233 (e := e.toLoc))) fun n => by
      induction n generalizing r with
      | zero => exact aux_decl_395 (e := e.toLoc) (⟨_, (e.aux_sym_3482 _).2 ((e.v.fr _).1.trans_le (aux_decl_395 (x' r)))⟩ - x' r)
      | succ n ih =>
        obtain ⟨r₀, w, hw⟩ := den r
        have : (x' r : ℂ) = p * x' w + x r₀ := by
          rw [eq_add_of_sub_eq hw, map_add, map_mul, map_natCast, show x' (j r₀) = _ from DFunLike.congr_fun xj r₀]; rfl
        rw [this, map_add, map_mul, map_natCast, (hk _ (hx _).2).1, add_sub_add_right_eq_sub, ← mul_sub, map_mul, e.v.hp.2, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih w) (by positivity)))).symm
  have aux_sym_5336 := aux_lem_15787 aux_mem_lem_2615 h_step_37974
  have h_step_49344 : κ = κ.map e.v.σ := by
    obtain ⟨-, -, -, -, -, -, -, y', u, u', F', mk, li, w⟩ := id c1
    obtain ⟨F'', w'⟩ := aux_exists_lem_265 (P := (⟨y, 1 * γ, κ.map e.v.σ * F⟩ : aux_sym_3628 e)) (aux_lem_21268 w :)
    exact (E.aux_sym_4737 (aux_sym_4737 (aux_sym_7430 κ _ aux_sym_5336) ((aux_sym_4629 _ _ _ c1).1 ⟨a, x', x', κ, aux_sym_7430 κ 1 aux_mem_lem_2615, aux_sym_7430 _ _ aux_sym_5336, fx, y', u, u', F'', mk, li, w'⟩))
      (aux_sym_7430 _ _ aux_sym_5336) aux_sym_2934.aux_sym_169).2
  obtain ⟨w, i, G', rfl, -, h_step_24176⟩ := E.aux_eq_lem_11867 aux_sym_4542 aux_mem_lem_2575 (by rw [aux_sym_6640]; exact aux_sym_7430 κ 1 aux_mem_lem_2615)
  rw [aux_sym_6640] at h_step_24176
  generalize h * aux_sym_4323 e i = h' at h_step_24176
  obtain rfl := (E.aux_sym_4737 (aux_sym_7430 κ 1 aux_mem_lem_2615) h_step_24176.2.1 aux_sym_2934.aux_sym_169).2
  have hσ : aux_decl_436 e h' = h' := aux_lem_11776 ((Matrix.ext fun i j => e.hK.1 _).trans h_step_49344.symm)
  obtain ⟨_, aux_sym_3824, aux_sym_1959⟩ := E.G
  obtain ⟨t, ht⟩ := (aux_sym_3824.two (map_natCast e.ι _ ▸ aux_sym_1959.map e.ι)).exists_right_inv
  replace ht : 2 * t.1 = 1 := congrArg Subtype.val ht
  have h2 : IsUnit (2 : ↥(e.w.V.toSubring ⊓ k.toSubring)) := .of_mul_eq_one ⟨t, t.2,
    eq_inv_of_mul_eq_one_right ht ▸ (inv_mem (ofNat_mem k 2) : 2⁻¹ ∈ k)⟩ (Subtype.ext ht)
  obtain ⟨q, q0, rfl⟩ := (aux_sym_5566.aux_eq_lem_7060 _ h2 ⊤).ge aux_sym_1323
  obtain ⟨q', aux_sym_4257, aux_sym_9620⟩ : ∃ q' ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring e.W), (Subring.subtype _).mapMatrix q = aux_sym_3549 e (aux_sym_4323 e q') :=
    ⟨_, aux_sym_5566.aux_sym_6413 (((e.w.V.toSubring ⊓ k.toSubring).subtype.codRestrict e.K fun z => (e.hK.2 _).2 fun ε p => ((hk _ z.2.2).2 ε p).elim fun r u =>
      ⟨r, SubfieldClass.ratCast_mem _ r, u⟩).codRestrict e.W fun z => z.2.1) h2 q0, rfl⟩
  have h_step_39209 : aux_decl_436 e (aux_sym_4323 e q') = aux_sym_4323 e q' := aux_lem_11776 (Matrix.ext fun i j => (e.hK.1 _).trans (by
    have := (hk _ (q i j).2.2).1
    rwa [show (q i j).1 = _ from congrFun₂ aux_sym_9620 i j] at this))
  rw [aux_sym_9620] at aux_sym_1492 ⊢
  obtain ⟨a1, a2, a3⟩ := E.aux_decl_416 (.id _) aux_sym_4257
  have d := fun {g} (m : g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring e.K)) => det_lem_27 (E.aux_decl_416 e.W.subtype m).1
  have g1 := mul_mem (a3 e.W.subtype) (E.aux_decl_416 e.W.subtype h_step_24176.1).2.1
  have aux_sym_7058 : aux_decl_436 e (aux_sym_4323 e q' * h'⁻¹) = aux_sym_4323 e q' * h'⁻¹ := by
    rw [map_mul, h_step_39209, show aux_decl_436 e h'⁻¹ = (aux_decl_436 e h')⁻¹ from aux_lem_25977 (d h_step_24176.1) _, hσ]
  have mk' := fr _ _ _ h_step_24176.mk _ g1
  have c2 := (aux_sym_4629 _ _ (aux_sym_3628.mk y 1 F) c1).2 (aux_sym_4323 e q' * h'⁻¹)
  rw [show (aux_sym_4323 e q' * h'⁻¹).map e.σ = _ from aux_sym_7058] at mk' c2
  rw [nonsing_inv_mul_cancel_right _ _ (d h_step_24176.1)] at mk'
  have aux_sym_9551 : aux_sym_3549 e (aux_sym_4323 e q') * F = aux_sym_3549 e (aux_sym_4323 e q' * h'⁻¹) * (aux_sym_3549 e h' * F) := by
    rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul_cancel_right _ _ (d h_step_24176.1)]
  have f1 : AuxNs6441 e.H e.μ q' := fun i j l => Subtype.ext (Subtype.ext (aux_sym_1492 i j l))
  rw [aux_sym_9551]
  refine ⟨_, rfl, ⟨_, E.aux_sym_10449.2 ⟨q', aux_sym_4257, rfl⟩, a1.1.1.map (aux_sym_4323 e), aux_decl_667 f1 _, mk'⟩, show aux_decl_436 e _ = _ by
    rw [map_mul, map_mul, show aux_decl_436 e _⁻¹ = (aux_decl_436 e _)⁻¹ from aux_lem_25977 (d g1) _, aux_sym_7058, show aux_decl_436 e b = b from h_step_15659], h_step_37974, c2, ?_⟩
  obtain ⟨_, _, _, m''⟩ := E.aux_sym_4542 mk'
  obtain ⟨l, l1, aux_sym_1247⟩ := E.aux_sym_3054 m''
  have h_step_15693 := (E.K ⊤).aux_sym_1573 _ _ E.aux_decl_88.2 (Ideal.mem_span_singleton_self _)
  have s1 := h_step_15693.aux_eq_lem_3176 (p := p) (aux_lem_100 f1 (det_lem_27 a1))
  have s2 : aux_sym_4323 e (aux_sym_76 p e.H e.μ q'⁻¹) * e.H.aux_sym_9569 e.μ e.ϖ = e.H.aux_sym_9569 e.μ e.ϖ * aux_sym_4323 e q'⁻¹ := aux_eq_lem_12856 aux_sym_5716 (by
    have := congrArg (aux_sym_4323 e) s1
    rw [map_mul, map_mul, show aux_sym_4323 e (aux_sym_2935 p e.H e.μ e.W) = _ from eq_of_ring_hom_lem_222 _] at this
    obtain ⟨d1, d2⟩ := aux_eq_lem_15608 (aux_sym_6537 e.toAuxStruct242) e.hϖ
    rw [← smul_one_mul, ← d1, mul_assoc, ← mul_assoc (aux_sym_2935 _ _ _ _), ← this, mul_assoc, d2, ← mul_assoc, mul_smul_one])
  have aux_sym_9569 : e.H.aux_sym_9569 e.μ e.ϖ ∈ aux_sym_5566.G e.H ⊤ ⊤ := aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 _ trivial trivial)
  have aux_sym_7098 := E.aux_decl_209 (h_step_15693.aux_lem_28637 E.aux_decl_88.1 (aux_lem_28887 a1) s1) ((E.aux_decl_416 e.W.subtype (by
    rw [← mul_nonsing_inv_cancel_right _ (aux_sym_4323 e _) (d aux_sym_9569), s2]
    exact mul_mem (mul_mem aux_sym_9569 ((E.aux_decl_416 (.id _) a2).2.2 _)) (E.aux_decl_416 e.W.subtype aux_sym_9569).2.1)).2.2 _)
  refine ⟨_, E.aux_sym_10449.2 ⟨_, mul_mem aux_sym_4257 (mul_mem l1 aux_sym_7098), rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_assoc (aux_sym_4323 e q') (_ * _), mul_assoc (aux_sym_4323 e l), s2, ← mul_assoc (aux_sym_4323 e l), ← aux_sym_1247, h_step_39209, mul_assoc _ (aux_sym_4323 e q'),
    ← map_mul, mul_nonsing_inv _ (det_lem_27 a1), map_one, mul_one, mul_nonsing_inv_cancel_left _ _ (d (a3 _))]

theorem aux_sym_8468 (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (aux_sym_1524 : aux_sym_5566.auxDef_11238) : auxDef_319 := by
  intro S fib _ aux_sym_7314 _ fb red aux_sym_847 aux_sym_2177 aux_sym_2442 aux_sym_5073 aux_sym_7940 hgt aux_sym_4255 aux_sym_6495 D aux_sym_10991 aux_sym_947 g ζ z
  obtain ⟨c1, -, h1⟩ := aux_sym_6527 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D _ g aux_sym_10991
  obtain ⟨aux_sym_4544, -, h5⟩ := aux_sym_847 D _ g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_10106⟩ := aux_sym_2177 D _ g aux_sym_10991
  obtain ⟨c2, h2⟩ := hgt D g aux_sym_10991 (aux_sym_2442 D aux_sym_10991 aux_sym_947)
  obtain ⟨aux_sym_10146, m, h3⟩ := aux_sym_4255 g.toAuxStruct242
  have aux_sym_8265 := g.aux_sym_7617.2.2.2
  have := aux_sym_8265.fin.2.1
  choose n c r aux_sym_10007 h0 using fun a : AuxNs6498.DerivationMatrixDetStruct (S.C D) g.s g.K₁ g.N₀ => gen fib a z
  choose aux_sym_10046 h4 using aux_sym_6495
  obtain ⟨c₀, hc⟩ := (aux_sym_8265.fin.1.image fun a => ((c a + c2 + 2) * (aux_sym_10146 + 1) + 1) * aux_sym_10046 (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + aux_sym_4544 + aux_sym_6327).factorial + 0) + 1 + aux_sym_10146 * c a).bddAbove
  refine ⟨c₀, fun y k η U t B i ho ge de aux_sym_3823 => ?_⟩
  obtain ⟨a, aux_sym_9440, x, F, o⟩ := aux_sym_8265.gen y i.1
  replace hc := hc ⟨a, aux_sym_9440, rfl⟩
  obtain ⟨k', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, aux_sym_1247⟩ := h2 a aux_sym_9440 x y F k η U t B o i ho ge de aux_sym_3823
  obtain ⟨q, aux_sym_1323, aux_sym_1492, Λ, -, q0, aux_sym_4257⟩ := aux_sym_5073 D g.toAuxStruct242 F y (aux_sym_1498.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, aux_sym_9587⟩ := g.hH.1.aux_sym_9587
  have γ := (aux_sym_9587 _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have aux_sym_5940 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, aux_sym_9222⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have aux_sym_8421 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast aux_sym_5404 : _ ≤ (c a : ℝ) * _).trans (aux_le_lem_5784 t1 (d0 _) t2)
  obtain ⟨k₂, b, h_step_17152, h_step_50428, h_step_38829, h_step_254, q', aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q aux_sym_1323 aux_sym_6691 (aux_lem_30084 t1 aux_sym_8421 (by omega))
    (fun l i j => aux_sym_7169.le (l1 l i j) (aux_lem_30084 t1 le_rfl (by omega))) (fun σ u z v => (aux_sym_1247 _).1 (aux_sym_7940 D g aux_sym_10991 a aux_sym_9440 x y F U t σ o ge
      (aux_sym_10007 a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (aux_sym_9087 (some i)).1) z ((aux_sym_1247 z).2 v))) aux_sym_1492 fun z => by
      rw [← aux_sym_1247, ← aux_sym_4257]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.aux_lem_22736 aux_sym_1323).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (aux_sym_10146 + (c a + 1)) := (by exact_mod_cast h_step_38829 : _ ≤ (aux_sym_10146 : ℝ) * _).trans (aux_le_lem_5784 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ aux_sym_7169 (T ^ ((c a + c2 + 2) * (aux_sym_10146 + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_step_17152 (aux_sym_9087 i).1, aux_sym_7169.le (aux_sym_9087 i).2 (aux_lem_30084 t1 (aux_le_lem_5784 t1 (by linarith) aux_sym_9222) (by nlinarith))⟩, fun i => ⟨(h_step_254 i).1, aux_sym_7169.le (h_step_254 i).2
      (aux_lem_30084 t1 (aux_sym_544 (by positivity) (aux_sym_287 t1 (aux_lem_30084 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ aux_sym_10146.le_succ))⟩⟩
  obtain ⟨r₀, aux_sym_1319, aux_sym_6612, r1, r2, aux_sym_1252⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) h_step_50428 (aux_lem_30084 t1 aux_sym_8421 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have aux_sym_1305 := (c1 + aux_sym_4544 + aux_sym_6327).factorial_pos
  refine ⟨r₀ * _, _, aux_sym_1319, mul_pos aux_sym_6612 aux_sym_1305, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (aux_sym_8407.trans h_step_17152)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans h_step_38829).trans ((Nat.mul_le_mul_left _ aux_sym_5404).trans
      (mul_assoc aux_sym_10146 _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact aux_lem_30084 t1 (aux_sym_287 t1 (aux_lem_30084 t1 (r1.trans (aux_sym_544 (by positivity) (aux_sym_287 t1 (aux_lem_30084 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (aux_lem_30084 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (aux_le_lem_5784 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl aux_sym_10535 fx
  have l : c1 + aux_sym_4544 + aux_sym_6327 < p := not_le.1 fun u => aux_sym_10535 ((aux_decl_168.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := aux_sym_1252 p e.v fun u => aux_sym_10535 (u.mul_right _)
  have aux_sym_4629 := aux_sym_10106 p e rfl (by omega) 1
  simp only [pow_one] at aux_sym_4629
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have aux_sym_9404 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.aux_sym_3482 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (aux_eq_lem_1523 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((aux_sym_4629 P).2 P' u).1 P Q' v).1 aux_lem_10780, ((aux_sym_4629 P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) aux_sym_9440 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (aux_sym_10007 a (A.comap x) fun i => aux_sym_9404 (.inl (some i))) (aux_lem_9216 (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => aux_sym_9404 (.inr i))) aux_sym_9620)
    aux_sym_4065).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.aux_lem_22736 (aux_sym_2467 aux_sym_9620)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((aux_sym_1247 w).trans (aux_sym_3922 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.aux_lem_22736 (aux_sym_2467 aux_sym_9620)).1).eq_iff

end aux_sym_6671.aux_sym_5162.aux_sym_9049
