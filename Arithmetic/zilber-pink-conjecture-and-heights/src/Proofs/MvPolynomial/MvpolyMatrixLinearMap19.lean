import Proofs.IntermediateField.IntermediateFieldMvpolyPoly161
import Proofs.MvPolynomial.MvpolyPolyMatrixEq98

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_5183.S
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT.M
open W (aux_sym_816 aux_sym_1372 auxDef_2239 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985)
open LT.A (aux_sym_5908 aux_sym_360)
open Top.U (aux_sym_10744 aux_sym_3042)
open aux_sym_4729.aux_sym_5021 (aux_sym_10637 aux_sym_556 auxDef_10206 aux_sym_8800 auxDef_1194 aux_sym_4613 aux_sym_8675 aux_sym_3013 up aux_sym_6691 aux_lem_14744 aux_sym_2284 aux_sym_7484 aux_lem_2683 aux_lem_21782 aux_lem_2588 prod_mem_of_finset_lem_21 sum_mem_of_finset_lem_21 aux_lem_2140 sum_mem_of_matrix_finset_lem aux_sym_8405 aux_iff_lem_965 aux_lem_32202)
open aux_sym_4729.aux_sym_5021.AuxNs4604
open aux_sym_4729.AuxNs924 (aux_sym_8505 aux_sym_738 aux_lem_17504 aux_lem_4805 aux_sym_2248)
theorem aux_lem_13162 {𝔉 𝔊 : ℕ → ℕ} (hg : aux_sym_10637 𝔉 𝔊) (ln : aux_sym_556 𝔉) : aux_sym_4729.aux_sym_5021.auxDef_6783 𝔊 :=
    fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M N₀ H H' φ φ' J' aux_sym_2506 h_step_6904 h_step_21934 U U' e b₀ ci cm sβ R' R u r => by
  obtain ⟨u, h_step_15726, h_step_35557, aux_sym_6713⟩ := u
  have l := aux_sym_4613 hg.1 N₀
  have := aux_nonempty_lem_105 R
  obtain ⟨K, γ, α, δ, k⟩ := aux_decl_203 M
  obtain ⟨e', (r' : aux_sym_10910 β _ e')⟩ := k.f.matrix_complex_eq_lem_10 (of_finset_lem_17 U')
  have q := of_finset_lem_180 r'
  obtain ⟨e1, e2, -⟩ := k.eq_of_finset_lem_395 r'
  obtain ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩ := u.sub
  obtain ⟨Ψ, aux_sym_6886, hΨ⟩ := mvpoly_aeval_exists_of_matrix_lem hg.1 (aux_sym_8675 hg.1 b₀) (ci.trans l) k.f (cm.trans l) (sβ.mono l) (aux_sym_9676 hg.1 b₀ ln k.f cm sβ)
    ((aux_sym_5441 k.f).trans (cm.trans l)) fun p q => ⟨(h_step_35557 p q).1.trans l, fun w => ((h_step_35557 p q).2 w).trans (Int.ofNat_le.2 l)⟩
  have aux_sym_3644 := aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (hg.aux_sym_333 N₀ 2) (of_complex_lem_15 hg.1 b₀ ln ci k.f cm sβ (X := aux_decl_188 U') (aux_lem_24120 b₀ fun p => by
    split_ifs; exacts [aux_lem_14744 b₀, aux_sym_738 (aux_sym_6691 b₀)]) r')
  extract_lets Γ at aux_sym_6713
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : aux_sym_5908) Y, Γ (aux_decl_170 σ Y) = aux_decl_170 σ (Γ Y) := fun σ Y => by simp only [Γ, ← aux_eq_lem_2437, mvpoly_aeval_eq_of_matrix_lem_2]
  clear_value Γ
  refine ⟨e', aux_lem_16628 ((aux_eq_lem_11993 _ _).trans (k.f.ext (q.mul (of_finset_lem_180 r)) q fun _ => ?_)), fun b y => ?_, aux_lem_30963 (fun w₀ => ⟨⟨e1, e2, aux_mem_lem_1899 k R q fun t => by
    rwa [eq_of_finset_lem_373], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => aux_eq_lem_13392 k R q u.iso, w₀.2.imp fun _ => And.right⟩)
    ⟨aux_sym_3644, Ψ, fun i j => aux_sym_2248 (aux_sym_6886 i j) (hg.aux_sym_333 N₀ 8), fun g G hG s1 s2 aux_sym_7098 aux_sym_9858 aux_sym_4813 => ?_⟩⟩
  · rw [aux_decl_188, aux_decl_188, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := aux_lem_9587 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, aux_eq_lem_11897, eq_of_finset_lem_373] using congrArg (aux_decl_170 σ) (aux_sym_10939 _ (y σ))
  · simpa only [map_mul, aux_sym_68, aux_eq_lem_11897, eq_of_finset_lem_373, map_zero, RingEquiv.symm_symm] using congrArg (aux_decl_170 σ)
      (k.f.inj ((aux_lem_975 k x).mul q) .aux_sym_256 y σ.symm)
  obtain ⟨X, v⟩ := aux_exists_lem_531 k q s2 aux_sym_7098
  have h_step_29469 := hΨ g X v
  rw [← hG] at h_step_29469
  have y := fun t => aux_sym_6713.2 (aux_decl_170 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, eq_of_finset_lem_373] using congrArg (aux_decl_170 (K.s t).symm)
      (k.f.inj (v.mul (Q.aux_sym_62.aux_sym_60 q)) (Q.aux_sym_62.aux_sym_60 q) s2 (K.s t))) (aux_eq_lem_11773 k R q v aux_sym_7098 t) (det_eq_of_complex_lem_11 k v aux_sym_9858 t) (k.f.spec v aux_sym_4813 _)
  simp only [o] at y
  have s := eq_of_complex_lem_849 k R v h_step_29469 s1 o fun t => (y t).2.2.2
  have R₁ : aux_sym_3135 D J E h ν 𝔪 (ρ ∘ₗ (aux_sym_9701 (1 : aux_sym_5046 D.n ℚ)).mulVecLin) := by
    rw [show aux_sym_9701 (1 : aux_sym_5046 D.n ℚ) = 1 from Top.U.aux_eq_lem_9661, mulVecLin_one, LinearMap.comp_id]; exact M.aux_sym_8374.1
  refine ⟨fun d => k.f.ext h_step_29469 .aux_sym_62 fun σ => by rw [k.f.inj v .aux_sym_62 d σ, aux_sym_6713.1], k.f.ext' (h_step_29469.mul q) (v.mul q) fun t => by
    simpa only [map_mul, aux_eq_lem_11897, eq_of_finset_lem_373] using congrArg (aux_decl_170 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    aux_sym_9307 k R h_step_29469 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := aux_lem_9587 k R b
    exact k.f.ext' (v'.mul h_step_29469) (h_step_29469.mul v') fun t => by
      simpa only [map_mul, aux_eq_lem_11897] using congrArg (aux_decl_170 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show aux_sym_9701 (1 : aux_sym_5046 D.n ℚ) = 1 from Top.U.aux_eq_lem_9661, one_mulVec] using aux_sym_9307 k R₁ h_step_29469 s (fun t => (y t).2.2.1 _
      fun Y b => M.aux_sym_8374.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.aux_sym_8374.1.ran _))) x
end aux_sym_6671.aux_sym_5183.S
