import Proofs.Matrix.MatrixTraceSubmoduleEq20
import Proofs.Matrix.MatrixTraceSubmodule24
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq8

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_5183.S
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT.M
open W (aux_sym_816 aux_sym_1372 auxDef_2239 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985)
open LT.A (aux_sym_5908 aux_sym_360)
open Top.U (aux_sym_10744 aux_sym_3042)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : aux_sym_6424} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ}
  {z : aux_sym_5046 m ℝ} {n : aux_sym_5908 → ℤ} {K : AuxStruct41 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : aux_sym_5908 → aux_sym_9930 ι} {c : aux_sym_5046 m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem aux_lem_13155 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.AuxNs2409 D.L J E A ⊤) {ϖ s col} (aux_sym_5952 : J ∈ D.X) (cm : Lie.aux_sym_3590 E) (aux_sym_4002 : P.aux_sym_142)
    (w : aux_sym_10804 A ϖ s col) : ∃ ρ, aux_sym_3135 D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (aux_decl_370 A ϖ s col Finset.univ) ρ ∧
      (∀ σ, ∃ q : ℚ, aux_sym_68 ρ σ (aux_sym_135 J) = diagonal fun p : s => I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ))) ∧ ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ σ,
        (aux_sym_68 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i) * aux_sym_68 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i)).trace =
          @ite _ (aux_sym_360 E σ.symm (.refl ℂ)) (Classical.dec _) N 0 := by
  have pt : J ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ aux_sym_5952
  have : LieAlgebra.IsKilling ℂ (G D.L) := LT.aux_lem_29580 D.L ℂ pt
  have d := det_ne_zero_lem_42 P.aux_sym_1814.1
  have r' := aux_lem_9844 w.two w.neg w.aux_sym_8801 w.aux_sym_2926
  have top := aux_sym_4373.top P pt cm
  obtain ⟨sf, aux_sym_1168⟩ : _ ∧ AuxNs297 (L := G D.L) A P.e P.f := aux_sym_4373.aux_sym_1168 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ', h_step_26156, val', z'⟩ := aux_sym_1168.matrix_linear_map_eq_zero_of_det_lem d w.two ne r' aux_eq_lem_1928 top
  have aux_sym_4502 : ∀ i, aux_sym_3073 A ϖ s col (Pi.single i 1) = aux_sym_9407 s i := fun i => Matrix.ext w.aux_eq_lem_2063
  have sk := aux_sym_3752 (linearMapComplexDef_34 D.L) aux_sym_5353 aux_eq_lem_9080 (fun i => (P.mem i).2.2) top h_step_26156 val' z' sf
  have aux_sym_6806 := fun x => aux_decl_255 (x := x) top h_step_26156 val' aux_sym_1168 r' d w.two ne fun i => aux_sym_4502 i ▸ w.aux_ne_zero_lem_262 i
  have dq := fun σ : aux_sym_5908 => aux_decl_431 (L := G D.L) (x := σ.symm ∘ aux_sym_135 J) h_step_26156 val' z' aux_sym_1168 d (complex_eq_lem_700 w.two w.aux_sym_8801 w.aux_sym_2926) (γ := σ.symm I) (μ := P.μ σ)
    fun i => ⟨(complex_eq_lem_194 (P.aux_sym_4448 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (complex_eq_lem_194 (aux_sym_4373.aux_sym_106 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  have aux_sym_8275 : ∀ σ : aux_sym_5908, aux_sym_360 E σ (.refl ℂ) ∨ ∀ i, ρ' (σ ∘ P.e i) = 0 ∧ ρ' (σ ∘ P.f i) = 0 := fun σ => (aux_sym_4002 σ).imp_right fun u i =>
    ⟨z' _ (u i), (smul_eq_zero.1 ((ρ'.map_smul _ _).symm.trans ((congrArg ρ' (aux_sym_4373.aux_sym_3644 P cm σ i).symm).trans (z' _ (aux_mem_lem_2088 (linearMapComplexDef_34 D.L) aux_sym_5353
      aux_eq_lem_9080 (fun i => (P.mem i).2.2) sf (u i)))))).resolve_left ((aux_sym_4373.aux_sym_1168 P cm σ).1 i).1⟩
  have l := w.aux_sym_218 (I := Finset.univ)
  have ran := all top ((aux_decl_370 A ϖ s col Finset.univ).comap ρ') fun x u => Submodule.mem_comap.2 (by rw [z' x u]; exact zero_mem _)
  obtain ⟨ρ, rfl⟩ : ∃ ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 s, ρ = ρ' := ⟨_, rfl⟩
  have lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := h_step_26156
  have val : ∀ i, ρ (P.e i) = aux_sym_9407 s i ∧ ρ (P.f i) = (aux_sym_9407 s i)ᵀ := val'
  replace aux_sym_8275 : ∀ σ : aux_sym_5908, _ ∨ ∀ i, ρ (σ ∘ P.e i) = 0 ∧ ρ (σ ∘ P.f i) = 0 := aux_sym_8275
  replace dq : ∀ σ : aux_sym_5908, ∃ q : ℚ, ρ (σ.symm ∘ aux_sym_135 J) = diagonal fun p : s => σ.symm I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ)) := dq
  have m0 : ∀ i, ρ (P.e i) ∈ aux_decl_370 A ϖ s col Finset.univ ∧ ρ (P.f i) ∈ aux_decl_370 A ϖ s col Finset.univ := fun i => by
    rw [(val i).1, (val i).2, ← aux_sym_4502]; exact l.1.2 i (Finset.mem_univ i)
  have m1 : ∀ y x, ρ y ∈ aux_decl_370 A ϖ s col Finset.univ → ρ x ∈ aux_decl_370 A ϖ s col Finset.univ →
      ρ (ad D.L ℂ y *ᵥ x) ∈ aux_decl_370 A ϖ s col Finset.univ := fun y x u v => by rw [lie]; exact l.1.1 _ u _ v
  have aux_sym_6829 : ∀ i p q, aux_sym_9407 s i p q ∈ E := fun i p q => by rw [aux_sym_9407, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let V : Submodule ℂ (aux_sym_3583 D.n ℂ) := ⨅ (σ : aux_sym_5908) (_ : ¬ aux_sym_360 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (LT.A.S σ)
  have hV : ∀ x, x ∈ V ↔ ∀ σ, aux_sym_360 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0 := fun x => by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]; rfl
  refine ⟨ρ, ⟨⟨aux_sym_5952, cm, w.aux_sym_10448 w.con, fun p => ⟨prod_mem fun i _ => zpow_mem (inv_mem (neg_mem (aux_sym_4373.aux_sym_9789 P cm i))) _, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 (sf i).1))⟩⟩, lie, mem_of_matrix_linear_map_lem ρ lie (fun i =>
    ⟨(P.mem i).2.1, by rw [(val i).1]; exact aux_sym_6829 i, by rw [(val i).2]; exact fun p q => aux_sym_6829 i q p⟩) z' top, sk, fun x b => aux_eq_zero_lem_300 pt (ext_of_mulVec_single
    fun l => (aux_sym_4373.gen P (LinearMap.ker (ad D.L ℂ x).mulVecLin) (fun x u y v => ?_) (fun σ i => ?_) _).trans (zero_mulVec _).symm),
    ran m0 fun i x u => ⟨(m1 _ x (m0 i).1 u :), (m1 _ x (m0 i).2 u :)⟩, fun X u => (mem_lowerBounds.1 l.2 (V.map ρ) ⟨?_, fun i _ => ⟨⟨_, (hV _).2 fun σ => (aux_sym_8275 σ).imp_right fun y =>
    (y i).1, (val i).1.trans (aux_sym_4502 i).symm⟩, _, (hV _).2 fun σ => (aux_sym_8275 σ).imp_right fun y => (y i).2, (val i).2.trans
    (congrArg _ (aux_sym_4502 i).symm)⟩⟩ u).imp fun x y =>
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, fun σ => (dq σ).imp fun q e => by simp [aux_sym_68, e, eq_of_complex_lem_802], fun i => ?_⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [Lie.aux_sym_1028, aux_sym_211, u, v, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad D.L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : aux_sym_3583 D.n ℂ) := congrArg (fun w : aux_sym_3583 D.n ℂ => σ ∘ w) (aux_sym_6806 _ (b σ.symm) i).1
    rwa [complex_eq_lem_65, aux_eq_lem_7625, aux_decl_149] at this
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, (hV _).2 fun σ => ((hV y).1 v σ).imp_right fun u => by rw [complex_eq_lem_65, lie, u]; simp, lie x y⟩
  · obtain ⟨q, e⟩ := dq σ
    ext p p'
    simp only [lie, e, aux_sym_92, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  obtain ⟨p, p1, p2⟩ := w.aux_sym_8751 i
  refine ⟨∑ p : s, (wt A ϖ p i).natAbs ^ 2, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨p, p1⟩, Finset.mem_univ _, by simp [p2]⟩,
    fun σ => ?_⟩
  have H : ρ (ad D.L ℂ (P.e i) *ᵥ P.f i) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by
    rw [lie, (val i).1, (val i).2]; exact complex_eq_lem_700 w.two w.aux_sym_8801 w.aux_sym_2926 i
  have h_step_38355 : LT.A.AuxStruct101 E (LT.A.B D.L (P.e i) (P.f i)) := .aux_sym_1028 (fun k => ((P.mem i).2.1 k).1) fun k => ((P.mem i).2.1 k).2
  rw [aux_sym_68, ← map_mul, trace_eq_lem_85]
  split_ifs with u
  · rw [← map_natCast σ, ← Int.cast_natCast]
    rcases u.symm.aux_sym_105 cm with y | y
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = ad D.L ℂ (P.e i) *ᵥ P.f i from h_step_38355.congr y, H]; simp [pow_two]
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = -(ad D.L ℂ (P.e i) *ᵥ P.f i) from
        (h_step_38355.conj y).trans ((LT.A.aux_sym_9805 P).aux_sym_76 i), map_neg, neg_mul_neg, H]
      simp [pow_two]
  · rw [complex_eq_lem_65, lie, ((aux_sym_8275 _).resolve_left u i).1]; simp
theorem aux_sym_1950 (lv : aux_sym_3085) : complexFinsetProdDef := fun D J E r A P ϖ s col n aux_sym_5952 cm aux_sym_4002 w hn => by
  classical
  have pt : J ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ aux_sym_5952
  have := cm.1
  have cr : ∀ (σ : aux_sym_5908) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((aux_sym_4373.aux_sym_1168 P cm σ).1 i).2.1]
  obtain ⟨ρ, R, dq, aux_sym_2003⟩ := aux_lem_13155 P aux_sym_5952 cm aux_sym_4002 w
  choose q dq using dq
  obtain ⟨K⟩ := aux_nonempty_lem_69 E
  obtain ⟨m, β, γ, f⟩ := aux_lem_7529 K s
  have st := fun a => LT.A.aux_lem_4229 cm (a := a)
  obtain ⟨α, a1, a2, a3⟩ := aux_sym_168 K cm.2.1 st
  obtain ⟨F, _, hF⟩ := intermediate_field_complex_iff_lem E
  obtain ⟨K'⟩ := aux_nonempty_lem_69 F
  have re : ∀ σ : aux_sym_5908, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, aux_sym_9368⟩ := K'.aux_sym_6061 (fun t => re _) (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) fun t => mul_ne_zero
    (neg_ne_zero.2 fun u => cm.2.1.elim fun b y => y.2 (conj_eq_iff_im.1 ((K'.s t).injective ((cm.2.2 _ b y.1).2.trans
      (a3 (aux_sym_2528 _) _ (conj_eq_iff_im.2 u) b y.1))))) (zpow_ne_zero _ (by norm_num))
  have h_step_15380 := (hF x).1 x1
  have hE := fun p => (R.mem.2.2.2 p).1
  obtain ⟨ψ, hψ⟩ := K.matrix_complex_eq_lem_35 (matrix_complex_aux_2 (matrix_complex_aux_2 (M := βᴴ) (fun p q => st _ (f.aux_sym_9404 q p)) (N := diagonal ((α * x) • fun p : s =>
    ∏ i, (-P.c i)⁻¹ ^ p.1 i)) fun p q => by
      rw [diagonal_apply]; split_ifs; exacts [mul_mem (mul_mem a1 h_step_15380.1) (hE p), zero_mem _]) f.aux_sym_9404)
  obtain ⟨a, ha⟩ := f.matrix_complex_eq_lem_10 (X := α • 1) fun p q => mul_mem a1 (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
  choose ϱ h_step_2350 using fun k => f.matrix_complex_eq_lem_10 (R.aux_sym_6188 k)
  have aux_sym_4062 := aux_lem_16120 h_step_2350
  have d0 : ∀ σ, I * (2 * n σ + 1 - 2 * q σ : ℝ) = I * (2 * n σ + 1) - 2 * aux_sym_68 ρ σ (aux_sym_135 J) ⟨0, w.z.1⟩ ⟨0, w.z.1⟩ := fun σ => by
    rw [dq]; simp; ring
  obtain ⟨z, aux_sym_6386⟩ := f.matrix_exists_lem_2 (X := fun σ => (I * (2 * n σ + 1 - 2 * q σ : ℝ)) • 1) (fun σ τ e => by
    rw [d0, d0, (hn τ σ).1 e, f.aux_sym_7739 (aux_sym_4062 _) σ, f.aux_sym_7739 (aux_sym_4062 _) τ, eq_of_matrix_ring_hom_lem_33 f.aux_sym_9404 e, eq_of_matrix_ring_hom_lem_33 f.aux_sym_9945 e]) fun σ => by
    rw [d0, d0, (hn σ (aux_sym_2528 σ)).2 fun _ _ => rfl, f.aux_lem_29 (show Q β (fun σ => aux_sym_68 ρ σ (aux_sym_135 J)) (aux_sym_267 (∑ k, J k • aux_sym_1372 (ϱ k))) by
      rw [sum_lem_71]; exact aux_sym_4062 _) σ, eq_of_complex_lem_403]
    simp only [map_apply, star_sub, star_mul', star_add, star_star, star_ofNat, star_intCast, star_one,
      show star I = -I from conj_I]
    congr 1; push_cast; ring
  have h_step_17050 : ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) ∈ E := fun i => Set.mem_of_eq_of_mem (cr (.refl ℂ) i) (inv_mem (neg_mem (aux_sym_4373.aux_sym_9789 P cm i)))
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨h_step_17050 i, aux_sym_4373.aux_sym_178 P pt cm (.refl ℂ) i⟩, ρ, m, β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
  refine ⟨⟨R, (lv r A ϖ s col E 1 0 w (by simp [one_mem]) (by simp)).2.1⟩, ⟨K, γ, α, α * x, f.aux_sym_9404, f.aux_sym_9945, f.aux_sym_8675, f.gb, hψ, ha, a1,
    mul_mem a1 h_step_15380.1, a2, by rw [star_mul', a2, h_step_15380.2, neg_mul], a3, fun σ p => ?_⟩, h_step_2350, fun σ => ⟨⟨_, (aux_sym_6386 σ).trans (by
      rw [Matrix.smul_mul, Matrix.one_mul])⟩, ?_⟩, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ p.1 i := Finset.prod_pos fun i _ => zpow_pos (aux_sym_4373.aux_sym_178 P pt cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ p.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ p.1 i : ℝ) := by
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, ofReal_prod, ofReal_zpow, cr]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, LT.M.sum_prod_eq_of_finset_lem, mul_comm (P.μ σ _)] at u
    obtain ⟨t, e⟩ := K'.aux_sym_5928 σ
    have y : 0 < -(σ α).im * (-1) ^ n σ * (σ x).re := by
      rw [e x x1]
      rcases aux_sym_360.aux_sym_105 (σ := K'.s t) (ρ := σ) cm fun b u v => (e b ((hF b).2 ⟨u, v⟩)).symm with y | y
      · rw [y α a1, (hn _ _).1 y]; exact aux_sym_9368 t
      · rw [y α a1, (hn _ _).2 y, zpow_sub_one₀ (by norm_num), _root_.zpow_neg, ← _root_.inv_zpow]
        simpa using aux_sym_9368 t
    rw [map_mul, map_mul, v, zpow_add₀ (by norm_num), ← mul_assoc I, re_mul_ofReal]
    refine (mul_pos y u).trans_eq ?_
    simp only [dotProduct, mul_re, mul_im, I_re, I_im, re σ x x1]
    ring
  · refine Q.congr (c := aux_sym_267 (aux_sym_4731 ϱ z J)) (X' := fun σ => I • aux_sym_92 fun p : s => 2 * n σ + 1 - 2 * (p.1 ⬝ᵥ P.μ σ))
      (by rw [aux_sym_4731, two_smul, map_add, map_add, sum_lem_71]; exact ((aux_sym_4062 _).add (aux_sym_4062 _)).add aux_sym_6386)
      (fun σ => ?_) σ
    rw [dq, aux_sym_92, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
    congr; funext p; simp; ring
  obtain ⟨N, aux_sym_3759, hN⟩ := aux_sym_2003 ⟨0, P.aux_sym_1814.2⟩
  have t := (aux_sym_4373.aux_sym_1168 P cm (.refl ℂ)).2.aux_decl_94 w.two (fun i => (P.mem i).1) ⟨0, P.aux_sym_1814.2⟩
  obtain ⟨N', e⟩ := LT.A.complex_eq_lem_472 (L := D.L) (e := P.e ⟨0, P.aux_sym_1814.2⟩) (f := P.f ⟨0, P.aux_sym_1814.2⟩) rfl
    (t.lie_h_e_smul ℂ) ((t.lie_lie_smul_f ℂ).trans (neg_smul _ _).symm) t.e_ne_zero
  obtain ⟨t₀, u₀⟩ := K.aux_sym_5928 (.refl ℂ)
  obtain ⟨T, hT⟩ : ∃ T : aux_sym_5046 D.n ℚ, ∀ x y, (aux_sym_4416 ϱ x * aux_sym_4416 ϱ y).trace = x ⬝ᵥ aux_sym_9701 T *ᵥ y := ⟨of fun i j => (ϱ i * ϱ j).trace, fun x y => by
    simp only [aux_sym_4416, Finset.sum_mul_sum, trace_sum, dotProduct, mulVec, Finset.mul_sum _ _ (x _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, trace_smul, ← aux_eq_lem_11993, smul_eq_mul,
      show (aux_sym_9701 (ϱ i * ϱ j)).trace = aux_sym_9701 (of fun i j => (ϱ i * ϱ j).trace) i j from (Rat.cast_sum _ _).symm]
    ring⟩
  let M : ℕ := ∑ t, if aux_sym_360 E (K.s t).symm (.refl ℂ) then N else 0
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, by
    rwa [if_pos (show aux_sym_360 E (K.s t₀).symm (.refl ℂ) from fun b u _ => (K.s t₀).symm_apply_eq.2 (u₀ b u))]⟩
  have b : ∀ x y, toBilin' (aux_sym_9701 (T - (M / (N' + 4 : ℕ) : ℚ) • aux_sym_9261 D.L ℚ)) x y =
      (aux_sym_4416 ϱ x * aux_sym_4416 ϱ y).trace - (M / (N' + 4 : ℕ) : ℚ) * (x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ y) := fun x y => by
    rw [toBilin'_apply', hT, aux_eq_lem_8378, sub_mulVec, dotProduct_sub, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
    congr; ext; simp [aux_sym_9701, aux_sym_9261]
  have li := fun x y => f.ext (aux_sym_4062 _) (((aux_sym_4062 x).mul (aux_sym_4062 y)).aux_sym_60 ((aux_sym_4062 y).mul (aux_sym_4062 x))) fun σ => complex_eq_lem_227 R σ x y
  refine ⟨M / (N' + 4 : ℕ), by positivity, fun x => sub_eq_zero.1 ((b x x).symm.trans (LinearMap.congr_fun (LT.A.aux_lem_538 (L := D.L)
    (fun x u v => ?_) P (fun x y => by rw [b, b, trace_mul_comm, aux_eq_lem_3627]) (fun σ x u => LinearMap.ext fun y => ?_)
    (o := ⟨0, P.aux_sym_1814.2⟩) ?_ x) x))⟩
  · rw [b, b, LT.A.complex_eq_lem_416, LT.A.complex_eq_lem_416, li, li, aux_eq_lem_8861, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc]
    ring
  · have := congrArg σ (LinearMap.congr_fun u (σ.symm ∘ y))
    rw [toBilin'_apply', ← eq_of_matrix_lem_363] at this
    rw [toBilin'_apply']
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, LinearMap.zero_apply,
      map_zero] using! this
  · rw [b, e, LT.A.complex_eq_lem_416, f.trace ((aux_sym_4062 _).mul (aux_sym_4062 _)), Finset.sum_congr rfl fun t _ => hN (K.s t), Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    simp [M]
end aux_sym_6671.aux_sym_5183.S
