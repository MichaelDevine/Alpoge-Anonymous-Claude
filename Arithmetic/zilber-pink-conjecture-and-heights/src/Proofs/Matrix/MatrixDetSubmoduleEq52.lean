import Proofs.Matrix.MatrixDetLinearMap29
import Proofs.General.AuxDefs62
import Proofs.Scheme.SchemeMvpolyMatrixMem

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31.Eq
open Matrix Complex aux_sym_6671
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_5458 aux_sym_345 aux_sym_2941)
open aux_sym_2832 (aux_sym_10858 aux_sym_241 aux_sym_13 toC aux_decl_215 aux_sym_8656 AuxNs4330 aux_sym_7858 aux_sym_7739)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r : ℕ} {𝔲 : aux_sym_2832.Sub r} {D : aux_sym_2482 n} {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} {T : aux_sym_3628 (g + r)} {μ μ' : aux_sym_3583 n ℂ}

theorem aux_eq_lem_5313 (K : Type) [Field K] [CharZero K] (x : aux_sym_3583 n ℚ) : aux_sym_332 ρ K (fun i => (x i : K)) = (ρ x).map Rat.cast := by
  rw [show ρ x = ∑ i, x i • ρ (Pi.single i 1) from (congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul])]
  ext i j
  simp [aux_sym_332, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem aux_sym_1751 (A B : AuxNs196 (g + r) ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complex_eq_lem_93 {p} {γ : aux_sym_5046 n ℤ} (h : aux_sym_7833 ρ ℚ p (γ.map Int.cast)) (μ : aux_sym_3583 n ℂ) :
    aux_sym_332 ρ ℂ (γ.map Int.cast *ᵥ μ) * toC p = toC p * aux_sym_332 ρ ℂ μ := by
  have q : ∀ x, aux_sym_332 ρ ℚ x = ρ x := fun x => aux_eq_lem_5313 ℚ x
  have k : ∀ x : aux_sym_3583 n ℚ, aux_sym_332 ρ ℂ (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) * toC p = toC p * aux_sym_332 ρ ℂ fun i => (x i : ℂ) := fun x => by
    rw [show (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) = fun i => (((γ.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℚ) : ℂ) from
      funext fun i => by simp [mulVec, dotProduct], aux_eq_lem_5313, aux_eq_lem_5313]
    have := congrArg toC (h.2.2 x)
    rwa [q, q, aux_sym_1751, aux_sym_1751] at this
  rw [pi_eq_sum_univ' μ]
  simp only [mulVec_sum, map_sum, Matrix.sum_mul, Matrix.mul_sum, mulVec_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show (Pi.single i 1 : aux_sym_3583 n ℂ) = fun j => (((Pi.single i 1 : aux_sym_3583 n ℚ) j : ℚ) : ℂ) from funext fun j => by
    simp only [Pi.single_apply]; split_ifs <;> simp]
  exact k _
theorem aux_lem_5686 {U : Set (aux_sym_3583 n ℚ)} {𝔥 : aux_sym_9078.Lie (g + r)} (h : (𝔥 : Set (AuxNs196 (g + r) ℚ)) = ρ '' U) :
    aux_sym_13 𝔥 = (aux_sym_2832.submoduleDef_84 ℂ U).map (aux_sym_332 ρ ℂ) := by
  rw [aux_sym_2832.submoduleDef_84, Submodule.map_span, aux_sym_2832.aux_sym_13, h, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => (aux_eq_lem_5313 ℂ x).symm)
theorem aux_sym_4725 : (2 * I : ℂ) ≠ 0 := by simp
variable (a : AuxStruct182)
include a
theorem aux_lem_23611 {β : aux_sym_5458 (g + r)} (i : aux_sym_2832.AuxNs3229 β) {γ : aux_sym_5046 n ℤ} (h : aux_sym_7833 ρ ℚ (aux_sym_345 β.1) (γ.map Int.cast)) (u : aux_sym_6738 ρ T μ) :
    aux_sym_6738 ρ (aux_sym_9078.aux_sym_47 β.1 T) (γ.map Int.cast *ᵥ μ) := by
  have d : IsUnit (toC (aux_sym_345 β.1)).det := isUnit_det_of_right_inverse (B := toC (aux_sym_345 β⁻¹.1)) (by
    rw [← aux_sym_1751, ← aux_sym_2832.aux_sym_2869, mul_inv_cancel]; simp [toC, aux_sym_345])
  refine ⟨aux_sym_2832.aux_sym_9938 a.G a.l i u.1, ?_⟩
  rw [(a.G.f.fld_1768 (g + r)).1, ((a.l.aux_sym_8447 g r T u.1).2.2.2 _ ((a.l.fld_164 g r).2.2.1 β i).1).2.1, u.2, Matrix.mul_smul, Matrix.smul_mul,
    ← complex_eq_lem_93 h, mul_nonsing_inv_cancel_right _ _ d]
theorem aux_eq_lem_2382 (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm) (hT : T ∈ aux_sym_10858 g r) (sp : aux_sym_2941 (aux_sym_2832.aux_sym_267 (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 T)))) {Y} (y : Y ∈ aux_sym_13 (aux_decl_215 g 𝔲)) :
    Y * aux_sym_2832.aux_sym_8744 T - aux_sym_2832.aux_sym_8744 T * Y = (2 * I) • Y ∧ ∃ T' ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_8744 T' = aux_sym_2832.aux_sym_8744 T + Y := by
  obtain ⟨a1, -, a3, -⟩ := a.l.aux_sym_1008 g r
  have z : ∀ t (S S' : AuxNs4330 r ℂ), aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S + t • aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S' = aux_sym_241 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, aux_sym_8407, rfl⟩ : ∃ S : AuxNs4330 r ℂ, S.IsSymm ∧ Y = aux_sym_241 0 0 0 S := by
    induction y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (aux_sym_4960 S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
        simp [toC, aux_sym_241, aux_sym_7739]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (a.l.fld_558 g r).2.1 (aux_sym_2832.aux_sym_358 T) hT.2 (aux_sym_2832.aux_sym_4028 T) _ (((a.l.fld_558 g r).1 T hT).2.1.add (aux_sym_8407.smul (-I / 2)))
  have k := fun c a v S' => (a1 ℂ c 0 1 a 0 v 0 S' S).1
  simp only [one_smul, mul_zero, smul_zero, add_zero] at k
  refine ⟨?_, _, c1, ?_⟩
  · have := z (2 * I) 0 S
    rw [z0, zero_add, zero_add] at this
    rw [(a.l.aux_sym_8447 g r T hT).2.2.1, (a1 ℂ 0 I 0 0 _ 0 _ S _).2.2.2.2 (by simp [aux_sym_2941]) sp, this]
    simp only [aux_sym_2832.aux_sym_6869, Matrix.zero_mul, Matrix.mul_zero, mul_zero, sub_self, smul_zero, zero_smul, add_zero, sub_zero, zero_add, transpose_zero]
  · rw [(a.l.aux_sym_8447 g r _ c1).2.2.1, c2, aux_sym_10146, aux_sym_10046, (a.l.aux_sym_8447 g r T hT).2.2.1, k, smul_add, smul_smul,
      show 2 * I * (-I / 2) = 1 by linear_combination (-1 : ℂ) * I_sq, one_smul, add_sub_right_comm]

theorem aux_sym_2835 (aux_sym_10091 : aux_sym_8415) (pt : auxDef_2992) : auxDef_8563 := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ M _ _ Γ _ im => by
  obtain ⟨inj, aux_sym_5923, aux_sym_1028, -⟩ := aux_sym_10091 n g r 𝔲 D ρ P ℂ
  have aux_sym_3838 : ∀ 𝔥 : aux_sym_9078.Lie (g + r), (∀ A ∈ 𝔥, aux_sym_2832.auxDef_2505 A) → ∀ U : aux_sym_5898 n, (∀ x, x ∈ U ↔ ρ x ∈ 𝔥) → (𝔥 : Set (AuxNs196 (g + r) ℚ)) = ρ '' U :=
    fun 𝔥 p U e => Set.ext fun A => ⟨fun m => let ⟨x, u⟩ := (P.aux_sym_4391 A).1 (p A m); ⟨x, (e x).2 (u ▸ m), u⟩, fun ⟨x, u, v⟩ => v ▸ (e x).1 u⟩
  have u0 := aux_sym_3838 _ (((a.l.fld_1691 g r).2.2 _ h₀.1).2.2.2.2.2 𝔲 P.u.1).2.1.2.1 _ P.u.2
  have aux_sym_10152 := fun T μ (h : aux_sym_6738 ρ T μ) Y => aux_eq_lem_2382 (Y := Y) a P.u.1 h.1 (by
    obtain ⟨c, b, v, S, u, -, e⟩ := (aux_sym_5923 _).1 ⟨_, (map_smul _ _ _).trans h.2.symm⟩
    rw [(a.l.aux_sym_8447 g r T h.1).2.2.1] at e
    rwa [((((a.l.aux_sym_1008 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1).1 e).2.1])
  have st : ∀ T μ, aux_sym_6738 ρ T μ → ∀ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ)), ∀ γ : aux_sym_5046 n ℂ, (γ * (1 + ad D.L ℂ s)) *ᵥ μ = γ *ᵥ (μ + s) :=
    fun T μ h s m γ => by
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, show ad D.L ℂ s *ᵥ μ = s from inj (smul_right_injective _ aux_sym_4725 (by
        show (2 * I) • _ = (2 * I) • _
        rw [aux_sym_1028, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.2]
        exact (aux_sym_10152 T μ h _ ((aux_lem_5686 u0).ge ⟨s, m, rfl⟩)).1))]
  have e1 : ∀ T μ μ', aux_sym_6738 ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T), aux_sym_6738 ρ T' μ') := fun T μ μ' h => by
    constructor
    · rintro ⟨γ, m, s, m', rfl⟩
      obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := im.1 γ m
      have y := Submodule.smul_mem _ (2 * I) ((aux_lem_5686 u0).ge ⟨s, m', rfl⟩)
      obtain ⟨T₁, t1, t2⟩ := (aux_sym_10152 T μ h _ y).2
      rw [st T μ h s m']
      exact ⟨_, ⟨β, aux_sym_8407, T₁, ⟨t1, by rwa [t2, add_sub_cancel_left]⟩, rfl⟩,
        aux_lem_23611 a (aux_sym_2832.aux_sym_9218 a.l aux_sym_8407) aux_sym_6691 ⟨t1, by rw [t2, h.2, map_add, smul_add]⟩⟩
    · rintro ⟨_, ⟨β, m, T₁, w, rfl⟩, h'⟩
      obtain ⟨γ, aux_sym_8407, aux_sym_6691⟩ := im.2 β m
      obtain ⟨s, m', e⟩ := (aux_lem_5686 u0).le (Submodule.smul_mem _ (2 * I)⁻¹ w.2)
      refine ⟨γ, aux_sym_8407, s, m', ?_⟩
      rw [st T μ h s m']
      exact inj (smul_right_injective _ aux_sym_4725 (h'.2.symm.trans (aux_lem_23611 a (aux_sym_2832.aux_sym_9218 a.l m) aux_sym_6691
        ⟨w.1, by rw [map_add, smul_add, ← h.2, e, smul_inv_smul₀ aux_sym_4725, add_sub_cancel]⟩).2))
  have aux_sym_3558 : ∀ (𝔥 : aux_sym_9078.Lie (g + r)) (U : aux_sym_5898 n), (𝔥 : Set (AuxNs196 (g + r) ℚ)) = ρ '' U → (∀ μ ∈ aux_sym_108 D μ₀ U, ∃ T, aux_sym_6738 ρ T μ ∧ aux_sym_2832.aux_sym_7570 𝔥 T) ∧
      ∀ T, aux_sym_2832.aux_sym_7570 𝔥 T → ∃ μ ∈ aux_sym_108 D μ₀ U, aux_sym_6738 ρ T μ := fun 𝔥 U e => ⟨fun μ m =>
    (((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).1 m.1).imp fun T h => ⟨h, h.1, fun A u => (P.aux_sym_4391 A).2 ((e.le u).imp fun _ v => v.2),
      h.2 ▸ Submodule.smul_mem _ _ ((aux_lem_5686 e).ge ⟨μ, m.2, rfl⟩)⟩, fun T h => by
    obtain ⟨μ, m, v⟩ := (aux_lem_5686 e).le (Submodule.smul_mem _ (2 * I)⁻¹ h.2.2)
    have : aux_sym_6738 ρ T μ := ⟨h.1, by rw [v, smul_inv_smul₀ aux_sym_4725]⟩
    exact ⟨μ, ⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, this⟩, m⟩, this⟩⟩
  have e2 : ∀ (𝔥 : aux_sym_9078.Lie (g + r)) (U : aux_sym_5898 n), (𝔥 : Set (AuxNs196 (g + r) ℚ)) = ρ '' U → ∀ T, aux_sym_2832.aux_sym_7570 𝔥 T → aux_decl_215 g 𝔲 ≤ 𝔥 →
      aux_sym_2832.aux_decl_443 (Eqv D Γ) (aux_sym_108 D μ₀ U) = {μ | ∃ T' ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔥 T), aux_sym_6738 ρ T' μ} := fun 𝔥 U e T h u =>
    Set.ext fun μ' => ⟨fun ⟨μ, m, v⟩ => let ⟨T₁, t1, t2⟩ := (aux_sym_3558 𝔥 U e).1 μ m
      ((e1 T₁ μ μ' t1).1 v).imp fun _ w => ⟨aux_sym_2832.aux_subset_lem_64 _ ((aux_sym_2832.aux_subset_lem_45 u _).trans (h.aux_eq_lem_15017 t2).le) w.1, w.2⟩,
      fun ⟨T', ⟨β, m, T₁, w, v⟩, h'⟩ => let ⟨μ, t1, t2⟩ := (aux_sym_3558 𝔥 U e).2 T₁ (h.aux_lem_26489.1 w)
        ⟨μ, t1, (e1 T₁ μ μ' t2).2 ⟨T', ⟨β, m, T₁, aux_sym_2832.aux_mem_lem_1481 _ w.1, v⟩, h'⟩⟩⟩
  refine ⟨e1, fun S' => ⟨?_, ?_⟩⟩
  · rintro ⟨U, s, u, ⟨μ, m⟩, rfl⟩
    obtain ⟨𝔥, e⟩ : ∃ 𝔥 : aux_sym_9078.Lie (g + r), (𝔥 : Set (AuxNs196 (g + r) ℚ)) = ρ '' U := ⟨⟨U.map ρ, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, s x hx y hy, P.aux_sym_1028 x y⟩⟩, rfl⟩
    obtain ⟨T, -, h⟩ := (aux_sym_3558 𝔥 U e).1 μ m
    have le : aux_decl_215 g 𝔲 ≤ 𝔥 := fun A v => e.ge (Set.image_mono u (u0.le v))
    exact ⟨𝔥, T, h, le, e2 𝔥 U e T h le⟩
  · rintro ⟨𝔥, T, h, u, rfl⟩
    have e := aux_sym_3838 𝔥 h.2.1 (𝔥.toSubmodule.comap ρ) fun _ => Iff.rfl
    exact ⟨_, fun x m y m' => show ρ _ ∈ 𝔥 from P.aux_sym_1028 x y ▸ 𝔥.lie_mem m m', fun x m => u ((P.u.2 x).1 m),
      ((aux_sym_3558 𝔥 _ e).2 T h).imp fun _ v => v.1, (e2 𝔥 _ e T h u).symm⟩

end AuxNs1671.AuxNs31.Eq
