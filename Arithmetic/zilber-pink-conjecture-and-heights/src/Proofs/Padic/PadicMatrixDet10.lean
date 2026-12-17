import Proofs.Padic.PadicMatrixDet
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixFinsetCard16
import Proofs.Matrix.MatrixDetSubgroupMem2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly104
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix AuxStruct54 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (aux_sym_10576)
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892)
variable {D : AuxStruct54} {p d M N : ℕ} {α : aux_sym_5046 D.n ℚ} {a b k τ τ' : aux_sym_5046 D.n (aux_sym_1633 p)} {q q' : auxDef_9580 p} {r : ℝ}
def auxDef_1204 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} _ _ => coprimeDef_7 D p
theorem aux_lt_lem_695 (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) {C : D.AuxNs171} (g : AuxStruct292 D C) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 C).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 g))) (aux_sym_4729.Y.aux_sym_326 4) aux_sym_4729.Y.aux_sym_10453 fun N => 0 < N ∧ ∀ (p : ℕ) (q : auxDef_9580 p),
    (∀ a, AuxNs120 D.L a → a ^ N ∈ aux_sym_2157 D q) ∧ ∃ cl : aux_sym_5046 D.n (aux_sym_1633 p) → Fin N, ∀ a b, AuxNs120 D.L a → AuxNs120 D.L b → cl a = cl b → a * b⁻¹ ∈ aux_sym_2157 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.aux_sym_8571
  rw [← hP] at e
  obtain ⟨N, aux_sym_3759, h1, cl, h2⟩ := aux_sym_3546 _ _ _ σ
  refine ⟨N, aux_sym_3759, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := aux_sym_4076 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : aux_sym_5046 D.n (aux_sym_1633 p) →+* aux_sym_5046 D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(aux_sym_4629 P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, AuxNs120 D.L a → AuxNs120 g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (aux_lem_29620 χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ aux_sym_5566.G g.H₀ ⊤ ⊤ → a ∈ aux_sym_2157 D q := fun a h => let ⟨_, m, k⟩ := eq_of_matrix_lem_217 P.mul_inv e (subring_le_lem_2 aux_sym_3150 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k
variable [Fact p.Prime]
theorem subring_complex_eq_lem (aux_sym_3546 : subringComplexDef_12) {C : D.AuxNs171} (e : aux_sym_6649 D C p) (h : aux_decl_38 α ∈ U D.L ℂ) {c : AuxNs6498.AuxStruct121 e.w C e.s M} {x y E} (on : c.aux_sym_7508 x y E) :
    ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E * aux_decl_38 α = g * E := by
  have g2 : U e.s.L ℂ ≤ aux_sym_5566.G e.H ⊤ ⊤ := e.hH.2.1 ▸ complex_le_lem_47 aux_sym_3546 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := aux_sym_4787 (L.det_ne_zero_lem_7 D.mem) (e.hH.2.1 ▸ e.hH.1.aux_sym_9261) f1 f2
  exact (eq_of_matrix_lem_217 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
variable (h3 : 3 < p)
include h3
omit h3 in
theorem aux_lem_26451 : auxDef_8612 := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, aux_mem_lem_1566 h3 (aux_mem_lem_2415 g), fun M m _ => aux_lem_27584 aux_decl_168 (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := aux_exists_lem_232 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_mem_lem_667 h3 e m
    refine ⟨a * b, aux_lem_15787 a1 aux_sym_8407, fun M m c => aux_sym_2605.2 fun q => aux_sym_2031.trans ?_ ((aux_sym_2605.1 (a2 M m c) q).aux_sym_828
      (aux_sym_2605.1 (aux_sym_6691 M m c) q) (norm_nonneg _) (aux_lem_23385 _) (aux_lem_12701 aux_sym_8407))⟩
    have := (aux_sym_2605.1 (aux_lem_27584 aux_decl_168 (L.aux_lem_7282 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, aux_eq_lem_7136, aux_eq_lem_7517] at this⟩
variable (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef)
include aux_sym_9735 aux_sym_3150
theorem mem_of_norm_lem_14 (h : a ∈ aux_sym_2902 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : aux_sym_2031 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ aux_sym_2157 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine mem_of_det_prime_lem aux_sym_9735 aux_sym_3150 (L.det_ne_zero_lem_7 D.mem) (aux_lem_16091 (ψ q) (aux_lem_20668 h3 h)) (pow_nonneg (aux_sym_3122 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (aux_sym_3122 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (aux_sym_10535 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem aux_mem_lem_2015 (h : k ∈ aux_sym_8795 D p 3) : k ∈ aux_sym_2157 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  mem_of_norm_lem_14 h3 aux_sym_9735 aux_sym_3150 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact aux_sym_2605.1 h.2.1 _)
theorem aux_mem_lem_521 (h : k ∈ aux_sym_995 D p) : k ∈ aux_sym_2157 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (aux_sym_1175 aux_decl_168 q 2)
  have := mul_mem (aux_iff_lem_91.2 (aux_iff_lem_91.1 (aux_mem_lem_2015 h3 aux_sym_9735 aux_sym_3150 (aux_mem_lem_1566 h3 (aux_mem_lem_2415 g))))) (mem_of_norm_lem_14 h3 aux_sym_9735 aux_sym_3150 (q := q) (j := 2)
    (aux_mem_lem_2510 (aux_mem_lem_2260 (aux_lem_33225 (aux_lem_11085 g))) (aux_mem_lem_1902 h)) (by have := q.1.2.two_le; omega) (by
      rw [← aux_eq_lem_12667 (aux_lem_11085 g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, aux_lem_692, ← one_mul ‖_‖]
      exact (aux_lem_24390 _).mul (aux_sym_2605.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, aux_eq_lem_12394 (aux_lem_11085 g), one_mul] at this
theorem aux_mem_lem_1034 (h : k ∈ aux_sym_8795 D p 3) : k ∈ aux_sym_2157 D q := by
  have := aux_mem_lem_2015 h3 aux_sym_9735 aux_sym_3150 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (aux_iff_lem_91.2 (aux_iff_lem_91.1 (aux_mem_lem_1097 (aux_mem_lem_521 h3 aux_sym_9735 aux_sym_3150 h2) this))) (aux_mem_lem_521 h3 aux_sym_9735 aux_sym_3150 h2)
theorem aux_iff_lem_1254 (aux_sym_3546 : subringComplexDef_12) (aux_sym_6833 : E.AuxStruct65 D) {C : D.AuxNs171} (e : aux_sym_6649 D C p) (q : auxDef_9580 p) : a ∈ e.aux_sym_6952 ↔ a ∈ aux_sym_2902 D p ∧ a ∈ aux_sym_2157 D q := by
  have hk : (aux_sym_9261 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.aux_sym_9261
  have g1 : aux_sym_5566.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ subring_le_lem_2 aux_sym_3150 e.hH.1
  constructor
  · rintro ⟨d, α, k, aux_sym_5336, a1, rfl, h⟩
    refine ⟨aux_mem_lem_2510 (aux_mem_lem_2260 a1) aux_sym_5336.1, mul_mem (aux_iff_lem_91.2 ?_) (aux_mem_lem_1034 h3 aux_sym_9735 aux_sym_3150 aux_sym_5336)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874.2
    obtain ⟨c, m, x, E, on⟩ := e.fld_1150.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, aux_sym_2616, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, aux_sym_7098⟩ := aux_sym_4787 (L.det_ne_zero_lem_7 D.mem) hk f1 f2
    have aux_sym_9858 : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [aux_sym_7098, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := eq_of_matrix_lem_800 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (aux_sym_7098 x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← eq_of_matrix_lem_935 (aux_sym_9858 x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, aux_sym_9858 x⟩) (g1 m')
    have c1 : S * E ∈ aux_decl_138 D.L ℂ := aux_sym_3892.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact aux_mem_lem_706 aux_sym_6833 (h_step_565 := 1 - S * E) (fun x => (aux_sym_2616 _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, aux_eq_lem_3102 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, aux_sym_5336⟩, h⟩
    exact ⟨d, α, k, aux_mem_lem_1566 h3 aux_sym_5336, a1, rfl, fun _ _ _ _ _ => subring_complex_eq_lem aux_sym_3546 e (aux_iff_lem_91.1 (aux_mem_lem_1097 (aux_mem_lem_521 h3 aux_sym_9735 aux_sym_3150 aux_sym_5336) h))⟩
omit h3
theorem subring_complex_eq_lem_2 (aux_sym_3546 : subringComplexDef_12) : AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 7)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ d α, aux_sym_10430 D D d α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.aux_sym_7508 x y E →
    ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E * aux_decl_38 α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => subring_complex_eq_lem aux_sym_3546 e (aux_iff_lem_91.1 (aux_mem_lem_2015 h3 aux_sym_9735 aux_sym_3150 m))⟩
theorem aux_lem_26822 (aux_sym_3546 : subringComplexDef_12) (aux_sym_8571 : auxDef_13442) : auxDef_2518 := fun D _ g s => by
  obtain ⟨N, aux_sym_3759, h⟩ := aux_lt_lem_695 aux_sym_3150 aux_sym_3546 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => aux_iff_lem_1254 (a := a) h3 aux_sym_9735 aux_sym_3150 aux_sym_3546 (aux_sym_8571 D _ s g.aux_sym_7269).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨aux_lem_20668 h3 m, (k (aux_lem_9409 p).some _).2 ⟨aux_mem_lem_2534 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (aux_lem_20668 h3 m)) 3⟩⟩⟩
theorem aux_lem_9565 (aux_sym_3546 : subringComplexDef_12) (aux_sym_8571 : auxDef_13442) (aux_sym_1539 : E.auxDef_6171) (aux_sym_9389 : auxDef_1204) : coprimeDef_27 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := aux_sym_3150 _ D.L (L.det_ne_zero_lem_7 D.mem)
  obtain ⟨c', -, aux_sym_9389⟩ := aux_sym_9389 D C g s
  have aux_sym_6833 := (aux_sym_8571 D _ s g.aux_sym_7269).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => aux_iff_lem_1254 (a := a) h3 aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_6833 e q
  obtain ⟨q⟩ := aux_lem_9409 p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => aux_mem_lem_667 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨aux_mem_lem_1902 aux_lem_10156, fun a m => ⟨(aux_lem_20668 h3 m).1, (aux_eq_lem_11680 h3 m).2, fun _ => aux_mem_lem_2510 m⟩⟩
    · simp only [gi q]
      exact ⟨⟨aux_mem_lem_1902 aux_lem_10156, one_mem _⟩, fun a m => ⟨(aux_lem_20668 h3 m.1).1, ⟨(aux_eq_lem_11680 h3 m.1).2, aux_mem_lem_1097 m.2 (by
        rw [aux_eq_lem_16587 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨aux_mem_lem_2510 m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨aux_mem_lem_2615, fun a m => ⟨(aux_lem_20668 h3 m.1).1, aux_lem_17792 h3 m, fun _ => aux_lem_15787 m⟩⟩
  · have u := (aux_lem_20668 h3 m).1
    obtain ⟨d, α, k, a1, rfl, aux_sym_5336⟩ := m
    refine ⟨d, a1.1, u, (aux_iff_lem_142 a1.1).2 fun q => ?_, (aux_iff_lem_142 a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (norm_lem_6 a1).mul (aux_lem_29077 aux_sym_5336) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, aux_eq_lem_13502 a1]
      simpa only [one_mul] using (aux_iff_lem_890.1 (aux_mem_lem_1566 h3 aux_sym_5336).2.2 q).mul (norm_lem_6 (aux_lem_33225 a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := aux_sym_1319 h3 (aux_sym_9389 p e eg (by omega)) m
    exact ⟨d, _, a1, aux_lem_33225 a2, by rwa [inv_eq_left_inv (aux_eq_lem_12394 a2)]⟩
  · obtain ⟨u, u1, aux_sym_8753⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := aux_mem_lem_954 h3 aux_sym_1539 aux_sym_6833 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, mem_of_ring_hom_lem_28 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [aux_sym_8753 x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩
end aux_sym_6671.aux_sym_4504.B
