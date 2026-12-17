import Proofs.Matrix.MatrixDetIdeal13
import Proofs.Polynomial.PolyMatrixDet98

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_3159
open Matrix aux_sym_6424 MvPowerSeries

theorem aux_sym_9586 (s : AuxStruct242) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
theorem aux_eq_lem_14773 {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) {n : ℕ}
    (G Γ : aux_sym_5046 n A) (N : ℕ) : aux_sym_7757 ψ (G.map τ) (Γ.map τ) N = (aux_sym_7757 φ G Γ N).map τ := by
  have : aux_decl_495 ψ (G.map τ) N = (aux_decl_495 φ G N).map τ := by
    induction N with
    | zero => exact (Matrix.map_one _ (map_zero τ) (map_one τ)).symm
    | succ N ih => rw [aux_decl_495, aux_decl_495, ih, Matrix.map_mul, aux_decl_370 e]
  rw [aux_sym_7757, aux_sym_7757, this, Matrix.map_mul, aux_decl_370 (eq_of_ring_hom_lem_338 e N)]
theorem eq_of_ring_hom_lem_187 {n l : ℕ} (H : aux_sym_7836.AuxNs4060 n l) (μ) {A B : Type} [CommRing A] [CommRing B] (τ : A →+* B) : (AuxNs51 H μ A).map τ = AuxNs51 H μ B :=
  (diagonal_map (map_zero τ)).trans (by simp [AuxNs51, apply_ite τ])
theorem aux_sym_308 {n l p N : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ Λ} {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) (E : AuxStruct77 H μ S) (r : IsRegular (p : O))
    {M : aux_sym_5046 n S} {Z : aux_sym_3583 n O} (z : AuxNs1402 H μ Λ Z) (F : AuxNs6441 H μ (ex H Z * M.map ι)) (u : aux_sym_10408 p H Λ N (M.map ι)) :
    (∃ k, ι (aux_decl_406 H μ M.adjugate).det ∣ p ^ k) ∧ ∀ i, ι (aux_decl_406 H μ M.adjugate).det * Z i ∈ ι.range := by
  have E' := E.map ι
  have z' : AuxNs1402 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
  have kf : M.adjugate.map ι * ex H (-Z) * (ex H Z * M.map ι) = ι M.det • 1 := by
    rw [mul_assoc, ← mul_assoc (ex H (-Z)), E'.aux_eq_lem_14751 z, one_mul, ← Matrix.map_mul, adjugate_mul, aux_eq_lem_15678, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have k : AuxNs6441 H μ (M.adjugate.map ι * ex H (-Z)) := of_det_lem_7 F (by rw [det_mul]; exact (det_lem_27 (E'.aux_lem_4144 z)).isRegular.mul (aux_sym_5810 r u))
    fun i j h => by rw [kf, Matrix.smul_apply, one_apply_ne fun q => h.ne (by rw [q]), smul_zero]
  obtain ⟨a, b⟩ := aux_decl_801 ι (h := E.h) (eq_of_ring_hom_lem_187 H μ ι) AuxStruct26 (E'.aux_eq_lem_1108 z') (by rw [E.aux_sym_5682 ι E']; exact E'.aux_eq_lem_10024 z') (aux_eq_lem_5308 z)
    (by rw [E.aux_sym_5682 ι E']; exact E'.aux_eq_zero_lem_1660) (E'.aux_iff_lem_1314.1 k).1 kf
  obtain ⟨M', e⟩ := u.2.1
  rw [ι.map_det M] at a
  exact ⟨⟨_, a.trans (det_lem_2 e)⟩, b⟩

theorem aux_lem_32610 (hP : ringHomDef_157) (hO : ringHomDef_155) (hH : coeffFinsuppDef) : auxDef_10915 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨aux_sym_10146, -, h3⟩ := hH s
  obtain ⟨aux_sym_10046, c0, h4⟩ := aux_decl_173 s.hH.1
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
