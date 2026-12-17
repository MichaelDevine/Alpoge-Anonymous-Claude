import Proofs.Matrix.MatrixDetSubmoduleEq28
import Proofs.General.AuxModule159
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixEq11
import Proofs.Matrix.MatrixSubmoduleComplex15
import Proofs.Matrix.MatrixDetLinIndep8
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.Std
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10278
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_11009 aux_sym_10481 auxDef_10267 auxDef_194 aux_sym_8415 aux_sym_2678 aux_sym_5458)
open aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_4497)
open L (aux_sym_7426)
open L (aux_eq_lem_15563 aux_eq_lem_4667 aux_eq_lem_6556 aux_lem_8125 aux_eq_lem_10532)
open W (auxDef_2239)
open aux_sym_10665.P (aux_lem_10244 aux_sym_9938 aux_sym_8370 aux_eq_lem_1843)
variable {D₀ D D' : AuxStruct54} {γ : aux_sym_5527 D.n} {x y : aux_sym_3583 D.n ℝ} {l t α : aux_sym_5046 D.n ℚ} {B Z : ℕ}
theorem aux_le_lem_10212 (cn : auxDef_10560) (tr : aux_sym_10769) (gp : auxDef_144) (st : auxDef_10267) (aux_sym_4243 : auxDef_8510) (aux_sym_10091 : AuxNs5313) (aux_sym_6806 : aux_sym_8323) (sp : aux_sym_4729.AuxNs915.aux_sym_9833) {η : ℝ} (aux_sym_5940 : 0 < η) :
    auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 17)) (Sₜ := aux_sym_4729.aux_sym_10314.aux_sym_9554 η) fun c D _ y t => ∃ c₁ ≤ c, aux_sym_6959 c₁ η D y fun i => aux_sym_1372 (t i) := fun D₀ y₀ t₀ C n => .up (.aux_sym_1392 (j := 2) ((aux_sym_8571 cn tr gp st aux_sym_4243 aux_sym_10091.aux_sym_6542 aux_sym_5940 D₀ y₀ t₀ C n).imp fun _ ⟨τ, h⟩ => ⟨τ, h⟩) fun R b s =>
  ⟨_, le_rfl, (), trivial, fun D ι X t a l u v => ⟨_, le_rfl, aux_sym_4729.aux_sym_10314.AuxNs1065.aux_sym_8571 aux_sym_6806 sp aux_sym_10091.aux_sym_6542 aux_sym_5940 C b s D ι X t a l u v⟩⟩)
theorem aux_lem_11342 (aux_sym_6806 : aux_sym_8323) (nm : AuxNs3008) : auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 9)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D => ∀ Z x y, AuxNs5263 D Z y → aux_sym_995 D 1 x y → AuxNs5263 D (2 ^ c * Z) x := fun n =>
  (nm n).aux_lem_508 fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (aux_le_lem_9115 k.1 _)))
      Z.cast_nonneg
    rw [← ((aux_sym_6806 D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show aux_decl_452 D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem aux_lem_16170 (cn : auxDef_10560) (tr : aux_sym_10769) (aux_sym_6806 : aux_sym_8323) (gp : auxDef_144) (nm : AuxNs3008) (aux_sym_4243 : auxDef_8510) (aux_sym_9570 : auxDef_4023) (aux_sym_9191 : AuxNs5179) (aux_sym_3546 : AuxNs1788) (st : auxDef_10267)
    (aux_sym_10091 : AuxNs5313) (sp : aux_sym_4729.AuxNs915.aux_sym_9833) : AuxNs3835 := fun η aux_sym_5940 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, aux_sym_5355⟩ := aux_le_lem_10212 cn tr gp st aux_sym_4243 aux_sym_10091 aux_sym_6806 sp aux_sym_5940 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, aux_sym_10091⟩ := aux_sym_10091 D₀ y₀ t₀ C n
  obtain ⟨w, _, -, aux_sym_9191⟩ := aux_sym_9191 D₀ y₀ t₀ C n
  obtain ⟨e, aux_sym_3546⟩ := aux_sym_3546 n
  obtain ⟨a, -, aux_sym_5344⟩ := aux_lem_11342 aux_sym_6806 nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l aux_sym_8407 aux_sym_6691 Γ Y B v k Z f aux_sym_5653 p T q => ?_⟩
  obtain ⟨c₁, c1, aux_sym_5355⟩ := aux_sym_5355 D ι X t s l aux_sym_8407 aux_sym_6691
  obtain ⟨-, ⟨hy, -⟩, -, aux_sym_10091⟩ := aux_sym_10091 D ι X t s l aux_sym_8407 aux_sym_6691
  replace aux_sym_9191 := aux_sym_9191 D ι X t s l aux_sym_8407 aux_sym_6691
  replace aux_sym_3546 := aux_sym_3546 D X l s aux_sym_8407.2.2.2.2.1
  replace aux_sym_5344 := aux_sym_5344 D l
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_4329 (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have aux_sym_7726 := (Nat.pow_le_pow_left aux_sym_2364 e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have aux_sym_5270 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize aux_sym_816 ι y₀ = y at *
  have aux_sym_6360 := fun γ (m : γ ∈ Γ) => aux_mem_lem_674 aux_sym_9570 s (v.1 m)
  obtain ⟨-, g1, g2, -, aux_sym_8244⟩ := gp D
  have aux_sym_4565 : ∀ i l, aux_sym_10258 D B (t i) l → ∃ α ∈ aux_sym_11009 D, aux_sym_1372 l * α = α * aux_sym_1372 (t i) ∧ α *ᵥ y ∈ aux_sym_4831 D (aux_sym_1372 l) := fun i l ⟨α, m, e⟩ =>
    have e' : aux_sym_1372 l * aux_sym_1372 α = aux_sym_1372 α * aux_sym_1372 (t i) := (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 e).trans (aux_eq_lem_15563 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show aux_sym_1372 (t i) *ᵥ y = y from (aux_sym_10091 i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × aux_sym_5046 D.n ℚ // aux_sym_10258 D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, aux_sym_3395 γ.1 * q.1.2 * aux_sym_3395 γ.1⁻¹), aux_lem_31219 gp (v.1 γ.2) (aux_sym_6360 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show aux_sym_3395 1 * _ * aux_sym_3395 1⁻¹ = _ by
        rw [inv_one, show aux_sym_3395 1 = 1 from L.aux_eq_lem_9070, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show aux_sym_7426 ℚ (γ.1 * δ.1) * _ * aux_sym_7426 ℚ (γ.1 * δ.1)⁻¹ =
        aux_sym_7426 ℚ γ.1 * (aux_sym_7426 ℚ δ.1 * _ * aux_sym_7426 ℚ δ.1⁻¹) * aux_sym_7426 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.aux_eq_lem_4990, mul_assoc])) }
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_5355 k aux_sym_5270.2.1 Γ {x | AuxNs5263 D (2 ^ a * Z) x} {q : Fin 2 × aux_sym_5046 D.n ℚ // aux_sym_10258 D B (t q.1) q.2} (·.1.1)
    (fun q => aux_sym_1372 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := aux_sym_4565 _ _ q.2
      obtain ⟨z, -, aux_sym_7014, aux_sym_619⟩ := (aux_sym_8244 _ a3.1).2.2.1 x m.1
      have r := (aux_sym_10091 _).2.2.2.2 B _ q.2
      have r := (aux_eq_lem_12178 r.1 r.2.1).1
      have cm : Commute (aux_sym_1372 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [aux_sym_619 _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← aux_sym_7014], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, aux_sym_1323, a3⟩, aux_sym_6438⟩ := aux_sym_9191 _ h h1 (aux_lem_29221 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, aux_sym_1323.trans p1, a3⟩, e⟩, rfl, _, a2, (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 e).trans
        (aux_eq_lem_15563 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (aux_le_lem_9115 h2.1 _)).trans (aux_sym_6438 v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q aux_sym_1323 x m d => by
      have r := fun i => (aux_sym_10091 _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_3546 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (aux_lem_29221 (aux_sym_5344 _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨aux_sym_9368.1, aux_sym_9616 i⟩, ?_, aux_sym_9368.1, aux_sym_9368.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 aux_sym_5270.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(aux_sym_1323 0).1, (aux_sym_1323 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (aux_sym_1323 i).1.subst (motive := fun z => aux_sym_10258 D B (t z) _) (q i).2) ⟨⟨aux_lem_29221 x1.1 aux_sym_7726, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans aux_sym_7726, z.2⟩⟩, aux_sym_9616, h, h1, fun i => (aux_sym_1323 i).2⟩,
    fun γ m => ⟨aux_sym_6360 γ m, fun _ => aux_lem_24416 (v.1 m), fun x n e => congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 aux_lem_8125 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change aux_sym_4062 (aux_sym_3395 γ.1 * q.1.2 * aux_sym_3395 γ.1⁻¹) * _ = _
      rw [aux_eq_lem_15563, aux_eq_lem_15563, aux_eq_lem_4940, aux_eq_lem_4940, mul_assoc, (aux_eq_lem_10532 γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := aux_sym_4565 _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, aux_lem_16783 cn u1 aux_sym_8753, fun x m => (aux_sym_8753 x m).1.trans (Nat.cast_le.2 aux_sym_5270.2.2), fun i l m x n z => aux_sym_10939 ⟨(i, l), m⟩ x n fun _ => aux_sym_5344 _ _ _ z⟩
end aux_sym_6671.aux_sym_6529.Std
