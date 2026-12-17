import Proofs.Matrix.MatrixDetIdealLe7
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
import Proofs.Matrix.MatrixDetIdealLe6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_3159
open Matrix aux_sym_6424 MvPowerSeries
theorem aux_lem_10666 (hP : ringHomDef_143) (hO : ringHomDef_12) (hH : coeffFinsuppDef_2) : auxDef_7667 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨aux_sym_10146, -, h3⟩ := hH s
  obtain ⟨aux_sym_10046, c0, h4⟩ := aux_lem_2426 s.hH.1
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := aux_sym_9586 e.toAuxStruct242
  have W := r.aux_sym_9569.1.1
  obtain ⟨O, aux_sym_4565, aux_sym_4537, sat⟩ := r.aux_sym_3807
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.aux_sym_9569.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨of_ring_hom_lem_53 a.wn.1 _, of_ring_hom_lem_53 a.wn.2 _⟩, of_ring_hom_lem_14 a.up _, aux_decl_902 a.aux_sym_1126 _ r.aux_sym_9569.2.1⟩
  have un : ∀ G : aux_sym_5046 _ (aux_sym_4890 1 e.W), ¬ (p : aux_sym_4890 1 e.W) ∣ aux_decl_814 e.H e.μ G → IsUnit (aux_decl_814 e.H e.μ (G.map r.ι)) := fun G u =>
    of_ideal_lem_16 aux_sym_4537 ((Ideal.span_singleton_le_iff_mem _).2 (aux_sym_211 O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O aux_sym_4565
    (fun a h => Ideal.mem_span_singleton.1 (aux_sym_4537.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [aux_eq_lem_14773 r.aux_sym_9569.2.1] at F up
  obtain ⟨⟨k, aux_sym_1323⟩, aux_sym_1492⟩ := aux_sym_308 r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, aux_sym_7858⟩ := val r.ι sat O.1 (fun t => aux_sym_4537.ne_top (Ideal.span_singleton_eq_top.2 t)) aux_sym_1323
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (aux_lem_11033.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (aux_sym_7858 _ (aux_sym_1492 i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := det_lem_63 (AuxNs51 e.H e.μ e.W) (eq_of_ring_hom_lem_187 e.H e.μ (C : e.W →+* aux_sym_4890 1 e.W)) (matrix_lem_12 (of_ring_hom_lem_186 (eq_of_ring_hom_lem_39 r.aux_sym_9569.1.2.2.1 r.aux_sym_9569.1.2.2.2) hp.two_le (aux_decl_495 r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => aux_iff_lem_1498.2 (d1 i j)) (fun i j => aux_iff_lem_1498.2 (d2 i j)) N))
  refine (aux_sym_4155 W.1 (Eq.mp (congrArg (aux_sym_235 _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self
end aux_sym_6671.aux_sym_4504.aux_sym_3159
