import Proofs.Matrix.MatrixSubmoduleLinIndepEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix aux_sym_2281.B Module
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR AuxNs1940)
variable {n n' : ℕ}
theorem finrank_iff_of_linear_map_lem (f : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 n' ℚ) (U : aux_sym_5898 n) : Set.InjOn f U ↔ finrank ℚ U ≤ finrank ℚ (U.map f) := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at this
  rw [Set.injOn_iff_injective]
  change Function.Injective (f.domRestrict U) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega
theorem eq_of_matrix_lem_167 (α : Matrix (Fin n') (Fin n) ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_8218 (α *ᵥ x) = aux_sym_4062 α *ᵥ aux_sym_8218 x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)
theorem eq_of_matrix_lem_219 {A : Matrix (Fin n') (Fin n) ℤ} {α : Matrix (Fin n') (Fin n) ℚ} {d : ℚ} (e : A.map (Int.cast : ℤ → ℚ) = d • α)
    (a : aux_sym_3583 n ℤ) : aux_sym_7755 (A *ᵥ a) = d • α *ᵥ aux_sym_7755 a :=
  (funext ((Int.castRingHom ℚ).map_mulVec A a)).trans ((congrArg (· *ᵥ aux_sym_7755 a) e).trans (smul_mulVec _ _ _))
theorem aux_eq_lem_9865 {V : Type} [AddCommGroup V] [Module ℝ V] {U : aux_sym_5898 n} {f f' : aux_sym_3583 n ℝ →ₗ[ℝ] V} (h : ∀ x ∈ U, f (aux_sym_8218 x) = f' (aux_sym_8218 x))
    {z} (m : z ∈ aux_sym_4713 U) : f z = f' z := LinearMap.eqOn_span' (Set.forall_mem_image.2 h) m

theorem aux_sym_2534 : auxDef_6476 := by
  rintro m0 k aux_sym_3262 aux_sym_8744 sp aux_sym_10448 aux_sym_6886 S D g U ρ σ y y' u τ τ' v ⟨r1, r2, aux_sym_1252, aux_sym_8663, r, aux_sym_1726, aux_sym_9842⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  obtain ⟨T, t, ex⟩ := aux_sym_10448 g E _ π s
  obtain ⟨w, aux_sym_4542, a⟩ := ex σ τ τ' v m' c
  obtain ⟨l, hl⟩ := (aux_sym_74 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, aux_sym_74 ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.aux_eq_lem_4432 (aux_sym_8663 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ aux_sym_4713 U, aux_sym_74 ℝ b (aux_sym_4062 α *ᵥ z) = r z := fun z => aux_eq_lem_9865 (f := aux_sym_74 ℝ b ∘ₗ (aux_sym_4062 α).mulVecLin) fun x p => by
    rw [aux_sym_1726, ← e x p, aux_sym_8403, eq_of_matrix_lem_167]; rfl
  obtain ⟨U', β, ⟨aux_sym_1323, -, aux_sym_1492⟩, aux_sym_4257, aux_sym_9620, aux_sym_4065, -⟩ := aux_sym_8744 D E (auxDef_13783 (S.C D)) T σ U α y y' u _ _ w (aux_sym_6886 g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.aux_sym_9417 (by rw [h.aux_sym_1028, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (aux_sym_8663 x p).2 x' p']),
      h.aux_sym_9417 (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : aux_sym_8218 x ∈ aux_sym_4713 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← aux_sym_9842 _ o, h.aux_sym_1028, eq_of_matrix_lem_167, e' _ o, h.aux_sym_822 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m aux_sym_4542
  obtain ⟨u', wf, -⟩ := (m0 D (auxDef_13783 (S.C D)) σ y y' u m).1
  obtain ⟨w', wf', -⟩ := (m0 E T σ _ _ w aux_sym_4542).1
  have i : Set.InjOn β.mulVecLin U' := (finrank_iff_of_linear_map_lem _ _).2 (aux_sym_9620.trans_le (((finrank_iff_of_linear_map_lem α.mulVecLin U).1 fun x p x' p' z =>
    aux_sym_1252 p p' ((e x p).symm.trans ((congrArg _ z).trans (e x' p')))).trans
      (k E w w' wf' _ _ (((aux_sym_3262 D E u u' w w' α wf wf').2 U U' β aux_sym_4065 aux_sym_4257).1 ((k D u u' wf U U' aux_sym_4257).2.2.2.2 aux_sym_9620.le).1).1).1))
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := aux_sym_4065
  refine ⟨U', aux_sym_74 ℚ b ∘ₗ β.mulVecLin, ⟨aux_sym_1323, m'.tgt, fun x p x' p' z => i p p' (h.aux_sym_9417 z), fun x p => ⟨h.aux_sym_2041 _, fun x' p' =>
    (congrArg (aux_sym_74 ℚ b) ((aux_sym_1492 x p).1 x' p')).trans (h.aux_sym_1028 _ _)⟩, aux_sym_74 ℝ b ∘ₗ (aux_sym_4062 β).mulVecLin,
    fun x => (congrArg (aux_sym_74 ℝ b) (eq_of_matrix_lem_167 β x).symm).trans (aux_sym_8403 _).symm, fun x p => ?_⟩, aux_sym_4257, d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · change _ * aux_sym_74 ℝ b (aux_sym_4062 β *ᵥ x) - aux_sym_74 ℝ b (aux_sym_4062 β *ᵥ x) * _ = (2 : ℝ) • aux_sym_74 ℝ b (aux_sym_4062 β *ᵥ _)
    rw [h.aux_sym_822 τ' m'.tgt, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h.aux_sym_1028]
    exact congrArg (fun y => (2 : ℝ) • aux_sym_74 ℝ b y) (aux_eq_lem_9865 (f := (ad E.L ℝ (π τ')).mulVecLin ∘ₗ (aux_sym_4062 β).mulVecLin)
      (f' := (aux_sym_4062 β).mulVecLin ∘ₗ (ad D.L ℝ y').mulVecLin)
      (fun x p => (congrArg (ad E.L ℝ (π τ') *ᵥ ·) (eq_of_matrix_lem_167 β x).symm).trans (aux_sym_1492 x p).2) p)
  · refine aux_sym_9078.aux_sym_918.aux_sym_10467 (a N o (A₀ *ᵥ x) A _ (by rw [hA, eq_of_matrix_lem_219 eA, map_smul, e _ p]) (aux_eq_lem_10359 _))
      (aux_sym_9078.aux_sym_918.aux_sym_10034 ?_ (aux_sym_9078.aux_sym_918.aux_sym_7878 _ _))
    obtain rfl : B = aux_sym_74 ℤ b (B₀ *ᵥ x') := aux_sym_5009 (by rw [hB, aux_eq_lem_10359, eq_of_matrix_lem_219 eB, map_smul]; rfl)
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.aux_sym_6375 N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, aux_eq_lem_14167, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end aux_sym_6671.aux_sym_2902.AuxNs2056
