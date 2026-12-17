import Proofs.NumberField.NumberFieldMatrixDet59
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinearMapExists4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_43652 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191 := h_step_38883
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_573 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_48340 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_20117 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191 := h_step_38883
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix NumberField aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529 aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_6671.aux_sym_6529.aux_sym_5268 Submodule
open aux_sym_2962.AuxNs4467 (aux_mem_lem_1004)
open E.AuxNs2752 (aux_eq_lem_2242 aux_sym_3892)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 aux_sym_11009)
open NormedSpace (exp)
open scoped N.aux_sym_10325
variable {D' D E : AuxStruct54} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* aux_sym_5046 D'.n ℚ} {ρ : K →+* aux_sym_5046 D.n ℚ}
  {ω : K →+* aux_sym_5046 E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : aux_sym_5046 D'.n ℚ} {g : aux_sym_5046 E.n ℚ}
theorem aux_lem_7970 (w : AuxNs2779) (z : AuxNs600) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 12) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun c => ∀ (D' E : AuxStruct54) ι X W y, AuxNs149 n W D' → AuxNs149 n W E → aux_sym_8415 D' E ι 1 X → aux_sym_6671.W.aux_sym_5458 D' W y →
    aux_sym_6671.W.aux_sym_5458 E (W ^ c) (aux_sym_816 ι y) := by
  obtain ⟨c, p⟩ := aux_eq_zero_lem_1970 w z n
  obtain ⟨d, q⟩ := aux_eq_zero_lem_1862 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := p D' W y (aux_sym_3395 1) o' s (aux_lem_10051 (M := 3) (one_mem _)).1 (aux_lem_9774 (aux_lem_11501 _) (one_le_two.trans o.2.2.2))
    (by simp [aux_sym_816, aux_sym_3395])
  obtain ⟨A, rfl⟩ := aux_lem_10846 b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((aux_sym_4062 (aux_sym_7081 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (aux_sym_4062 (aux_sym_7081 A)).mulVecLin).ge (mem_map_of_mem aux_sym_7098))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (aux_eq_lem_7753 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← aux_eq_lem_9594] at t ⊢
    refine (le_mul_of_one_le_left (aux_le_lem_9115 m _) (Nat.one_le_cast.2 (aux_sym_10535 o'.2.1))).trans ((aux_eq_lem_12066 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (aux_lem_2302 o.aux_sym_105 (aux_le_lem_5953 o.1 o.aux_sym_105) t (aux_le_lem_9115 s.1.1 _)).trans (aux_sym_5684 o.aux_sym_105 (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (aux_eq_lem_15140 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (s : auxDef_194 D') (r' : Set.range ρ' = auxDef_2239 D')
include s r'
variable (q : Set.range ω = auxDef_2239 E) (b : aux_sym_8415 D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
omit s r' q b h
theorem aux_lem_23778 (w : AuxNs2779) (z : AuxNs600) (aux_sym_1254 : complexDef_533) : aux_sym_10278.AuxNs3305 := fun n => by
  classical
  obtain ⟨c, sp⟩ := aux_lem_7970 w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, aux_sym_8415 D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (aux_sym_10535 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_4696 s
  obtain ⟨K', _, _, -, ρ', r', aux_sym_4183, -⟩ := aux_sym_4696 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, aux_sym_10535 s'⟩⟩
  have aux_sym_1850 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 using fun j : K' →+* K => E.AuxNs2752.aux_decl_21 s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, aux_sym_1850, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, aux_sym_1850 _, and_self]
  replace aux_sym_6595 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, aux_sym_1850 _] using aux_sym_6595 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := aux_lem_28350 K' K
  have aux_sym_8270 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have aux_sym_8753 : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (aux_sym_9261 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (aux_sym_4183.trans (l'.trans l)))), Int.natAbs_pos.2 aux_sym_3657,
    (aux_sym_8270 b₀.2.2.2.2.1).trans ((u1 _ _).trans (aux_sym_8753 X)), Nat.div_pos l' (aux_sym_10535 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := aux_eq_lem_10066 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := aux_sym_36 s' r' (aux_sym_755 j) (e2 j) (aux_sym_6595 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, aux_sym_5846 (fun x => (aux_sym_8197 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := aux_sym_3308 d x
    obtain ⟨A, f⟩ := aux_sym_9236 _ ((aux_sym_9261 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (aux_eq_lem_724 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have aux_sym_2778 : ∀ B, |(aux_sym_9261 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((aux_sym_7858 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (aux_sym_5555.trans ((Nat.pow_le_pow_left (aux_sym_8270 b₀.2.2.2.2.1) _).trans (up (aux_sym_5336.trans l)))) (aux_sym_8270 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (aux_sym_2778 0).trans (Nat.cast_le.2 (aux_sym_8753 X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (aux_sym_1254 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (aux_sym_5190 s' r' (aux_sym_755 j) (e2 j) (aux_sym_6595 j) (aux_sym_8197 j) a.pos.2.1 a.pos.2.2.1) (a.aux_sym_4243 i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, aux_sym_8244⟩, aux_sym_10718⟩, aux_sym_1654⟩ := aux_decl_55 s' r' (aux_sym_755 j) (e2 j) (aux_sym_6595 j) (aux_sym_8197 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, aux_lem_9774 aux_sym_8244 (le_trans (by omega) (aux_sym_8753 _))⟩, aux_sym_10718⟩, ?_, aux_lem_29261 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, aux_sym_2778 B, by omega⟩ (e2 j) (aux_lem_29261 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change aux_sym_4062 l₁ *ᵥ aux_sym_4062 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← aux_eq_lem_15563, aux_sym_1654, aux_eq_lem_15563, ← mulVec_mulVec]
  exact congrArg _ e
end aux_sym_6671.aux_sym_4354
