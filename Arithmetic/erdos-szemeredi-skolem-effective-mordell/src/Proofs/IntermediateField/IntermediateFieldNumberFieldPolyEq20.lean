module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq10
public import Proofs.NumberField.NumberFieldMatrixFinrankEq23

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem aux_sym_6423.eq_of_ring_hom_lem_318 {s : AuxNs1294} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : aux_sym_6423 s) (A : ℕ) (aux_sym_8689 : auxDef_13761 s.σ.g → R) (aux_sym_4614 : R) (i : auxDef_12251 s.σ.g) :
    φ (t.aux_sym_226 A aux_sym_8689 aux_sym_4614 i) = t.aux_sym_226 A (fun j => φ (aux_sym_8689 j)) (φ aux_sym_4614) i := by
  rcases i with i | (_ | _) <;> simp only [aux_sym_6423.aux_sym_226] <;> (try split_ifs) <;> simp

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type} {V : AuxNs1083 hT s d Ω} {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (aux_sym_6423 s)}

private theorem AuxNs1083.aux_lem_25001 (V : AuxNs1083 hT s d Ω) (x : ∀ o, (V.X o).F)
    (hx : ∀ o, ht (x o) ≤ c * V.J o) : ∃ y : V.AuxNs109, ∀ o, V.aux_sym_42 o y = x o := by
  refine ⟨⟨x, AuxNs2579.aux_iff_lem_47.mpr ⟨max c 0, fun o => (hx o).trans ?_⟩⟩, fun o => rfl⟩
  have h1 := V.toAuxStruct320.aux_sym_95 o
  calc c * V.J o ≤ max c 0 * V.J o := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max c 0 * max 1 (V.J o) := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _)

private theorem AuxNs1083.aux_lem_182 (V : AuxNs1083 hT s d Ω) (x : V.AuxNs109) :
    ∃ y : V.AuxNs109, ∀ o, V.aux_sym_42 o y = (V.aux_sym_42 o x)⁻¹ :=
  ⟨⟨_, AuxNs2579.aux_lem_242 x.2⟩, fun _ => rfl⟩

theorem AuxNs5542.aux_exists_lem_36 (hs : s.AuxNs670) (h : ∀ o, AuxNs5542 V pivot A c δ o)
    (hΛ : ∀ o, (h o).aux_sym_4169 = Λ) :
    ∃ D : AuxNs1784 s Λ V.AuxNs109, ∀ o, (D.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5487 (aux_sym_6423.aux_sym_16 Λ A pivot) ∧
      (h o).AuxNs566 (D.ringHomDef_94 (V.aux_sym_42 o)) := by
  classical
  obtain ⟨U, h_step_14318⟩ := V.aux_lem_25001 (c := c) (fun o => ((h o).U : (V.X o).F)) fun o =>
    (aux_sym_2843 _).trans (h o).aux_sym_4943
  obtain ⟨q, hqv⟩ := V.aux_lem_25001 (c := c) (fun o => ((h o).q : (V.X o).F)) fun o =>
    (aux_sym_2843 _).trans (h o).aux_sym_1894
  obtain ⟨aux_sym_7085, hUinv⟩ := V.aux_lem_182 U
  obtain ⟨aux_sym_4614, h_step_44071⟩ := V.aux_lem_182 q
  choose t htv using fun i => V.aux_lem_25001 (c := c) (fun o => (h o).t i) fun o => (h o).fld_2064 i
  choose aux_sym_8689 h_step_7440 using fun i => V.aux_lem_182 (t i)
  simp only [h_step_14318, hqv, htv] at hUinv h_step_44071 h_step_7440
  have h_step_27764 : U * aux_sym_7085 = 1 := Subtype.ext <| funext fun o => by
    change V.aux_sym_42 o (U * aux_sym_7085) = V.aux_sym_42 o 1
    rw [map_mul, map_one, h_step_14318, hUinv, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).fld_698.ne')]
  have h_step_55426 : q * aux_sym_4614 = 1 := Subtype.ext <| funext fun o => by
    change V.aux_sym_42 o (q * aux_sym_4614) = V.aux_sym_42 o 1
    rw [map_mul, map_one, hqv, h_step_44071, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).q_pos.ne')]
  obtain ⟨b, h_step_5851, h_step_53336, hbq, h_step_45281, hb⟩ := V.aux_eq_lem_6636 hs h_step_27764 h_step_55426
  let sc : Λ → auxDef_12251 s.σ.g → V.AuxNs109 := fun f => f.1.aux_sym_226 A aux_sym_8689 aux_sym_4614
  have aux_sym_9897 : ∀ o (f : Λ) i, V.aux_sym_42 o (sc f i) = (h o).aux_sym_226 f.1 i := fun o f i => by
    simp only [sc, aux_sym_6423.eq_of_ring_hom_lem_318, h_step_7440, h_step_44071]
  obtain ⟨cl, aux_sym_446, h_step_35614, hcan⟩ := V.aux_eq_lem_7793 hb sc
  let B : Λ → Matrix (Fin (auxDef_6044 s.σ.g 4)) (Fin (auxDef_6044 s.σ.g 4)) V.AuxNs109 := fun f =>
    Matrix.of fun l a => ((cl.table f (f.1.line l)).τ (f.1.aux_sym_9169 l a)).coeff (f.1.index l)
  have hB : ∀ o (f : Λ), (B f).map (V.aux_sym_42 o) = (V.C o).matrixCoeffProdDef (V.f o) f.1 ((h o).aux_sym_226 f.1) := by
    intro o f
    ext l a
    have := (hcan o f (f.1.line l)).trace (f.1.aux_sym_9169 l a)
    simp only [aux_sym_10522.ringHomDef_94, AuxNs1363.ringHomDef_94, aux_sym_9897] at this
    simp only [B, Matrix.map_apply, Matrix.of_apply, AuxNs3311.matrixCoeffProdDef, ← this, Polynomial.coeff_map]
  have hinv : ∀ o (f : Λ), ∃ N : Matrix (Fin (auxDef_6044 s.σ.g 4)) (Fin (auxDef_6044 s.σ.g 4)) (V.X o).F, N * (V.C o).matrixCoeffProdDef (V.f o) f.1 ((h o).aux_sym_226 f.1) = 1 := by
    intro o f
    have hf : f.1 ∈ (h o).aux_sym_4169 := (hΛ o).symm ▸ f.2
    rcases hf with ⟨l, hl⟩ | ⟨v, aux_sym_6589⟩
    · obtain ⟨N, hN, -⟩ := ((h o).fld_1287 l).inverse
      exact ⟨N, by rw [← hl]; exact hN⟩
    · obtain ⟨N, hN, -⟩ := ((h o).fld_1580 v).inverse
      exact ⟨N, by rw [← aux_sym_6589]; exact hN⟩
  have hleft : ∀ f : Λ, ∃ N : Matrix _ _ V.AuxNs109, N * B f = 1 := fun f =>
    AuxNs2579.matrix_eq_lem_83 (B f) fun o => by
      rw [Matrix.linearIndependent_cols_iff_isUnit]
      change IsUnit ((B f).map (V.aux_sym_42 o))
      rw [hB o f]
      obtain ⟨N, hN⟩ := hinv o f
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hN)
  choose N' hN' using hleft
  let θ : Λ → Fin (auxDef_6044 s.σ.g 4) → V.AuxNs109 := fun f a =>
    if f.1.infinite then t ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ * aux_sym_4614 ^ 8 else 1
  let M : Λ → Fin (auxDef_6044 s.σ.g 4) → V.AuxNs109 := fun f j =>
    U * q ^ (8 * f.1.aux_sym_203) * sc f (s.auxDef_2542 pivot) * N' f pivot j
  have h_step_35907 : ∀ (f : Λ) a, ∑ l, M f l * B f l a =
      if a = pivot then U * q ^ (8 * f.1.aux_sym_203) * sc f (s.auxDef_2542 a) else 0 := by
    intro f a
    have := congr_fun (congr_fun (hN' f) pivot) a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [M, mul_assoc, ← Finset.mul_sum, this]
    by_cases ha : a = pivot
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  have h_step_45983 : ∀ o (f : Λ), V.aux_sym_42 o (cl.scale f (.inr true)) = 1 := fun o f => by
    rw [aux_sym_446, aux_sym_9897]
    simp [aux_sym_6423.aux_sym_226]
  refine ⟨⟨b, cl, θ, M⟩, fun o => ⟨⟨(hb o).aux_sym_4513, h_step_35614 o _, fun f => h_step_45983 o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩⟩⟩
  · change V.aux_sym_42 o (θ f a) * V.aux_sym_42 o (cl.scale f (s.auxDef_2542 a)) = V.aux_sym_42 o b.aux_sym_4614 ^ (8 * f.1.aux_sym_203)
    rw [aux_sym_446, aux_sym_9897, h_step_45281, h_step_44071]
    simp only [θ, aux_sym_6423.aux_sym_226, aux_sym_6423.aux_sym_203, AuxNs175.aux_decl_324]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, h_step_44071, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).aux_sym_8935 _), mul_one]
    · simp
  · change V.aux_sym_42 o (cl.scale f (.inl i)) = V.aux_sym_42 o b.aux_sym_4614 ^ (A * f.1.aux_sym_203)
    rw [aux_sym_446, aux_sym_9897, h_step_45281, h_step_44071]
    simp only [aux_sym_6423.aux_sym_226, aux_sym_6423.aux_sym_203]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.aux_sym_42 o) (h_step_35907 f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.aux_sym_42 o), map_zero] at this
    change ∑ l, V.aux_sym_42 o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.aux_sym_9169 l a)).map (V.aux_sym_42 o)).coeff
        (f.1.index l) = if a = pivot then V.aux_sym_42 o b.U * V.aux_sym_42 o b.q ^ (8 * f.1.aux_sym_203) *
          V.aux_sym_42 o (cl.scale f (s.auxDef_2542 a)) else 0
    rw [h_step_5851, hbq, aux_sym_446]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.aux_sym_42 o b.aux_sym_7085 = _
    rw [h_step_53336, hUinv]
  · change V.aux_sym_42 o b.aux_sym_4614 = _
    rw [h_step_45281, h_step_44071]
  · have := hcan o f η
    simp only [aux_sym_9897] at this
    exact this
  · change V.aux_sym_42 o (θ f a) = _
    simp only [θ]
    split_ifs
    · rw [map_mul, map_pow, htv, h_step_44071]
    · exact map_one _
  · have aux_sym_5060 : (N' f).map (V.aux_sym_42 o) * (V.C o).matrixCoeffProdDef (V.f o) f.1 ((h o).aux_sym_226 f.1) = 1 := by
      rw [← hB o f, ← Matrix.map_mul, hN' f, Matrix.map_one _ (map_zero _) (map_one _)]
    have h_step_48616 := Matrix.left_inv_eq_left_inv hN aux_sym_5060
    change V.aux_sym_42 o (M f j) = _
    rw [h_step_48616]
    simp only [M, map_mul, map_pow, h_step_14318, hqv, aux_sym_9897, Matrix.map_apply]

end aux_sym_5167.aux_sym_3096
