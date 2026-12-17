module

public import Proofs.MvPolynomial.MvpolyMatrixDet86

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open Matrix

theorem aux_lem_20303 : auxDef_9771 := by
  intro aux_sym_5952 hT hL hI p _ g n n' r ι B S R K B' S' R' K' J L σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    𝒟 h_step_43268 φ μ μ' u v f W F δ h_step_16134 ϖ δ' h_step_43885 β γ hr hc hδ hF aux_sym_5513 h_step_615
  set w := φ.aux_sym_9295 (𝒟.base W) ^ p with hw
  let Φ : h_step_43268.aux_sym_4531 →ₗ[R'] L → R' := LinearMap.pi fun l => μ'.form l
  have hΦ : ∀ ω, μ'.aux_sym_77 (RingHom.id R') ω = Φ ω := fun _ => rfl
  have aux_sym_1515 : ∀ ω, μ.aux_sym_77 φ.aux_sym_9295 ω = v • Φ (φ.push ω) := by
    intro ω; ext l; simp [aux_sym_2482.aux_sym_5061.aux_sym_77, hc.2, Φ]
  have hdiff : ∀ j, μ.aux_sym_77 φ.aux_sym_9295 (𝒟.linearMapDef_2 (μ.func j)) =
      (v * u) • μ'.aux_sym_77 (RingHom.id R') (h_step_43268.linearMapDef_2 (μ'.func j)) := by
    intro j
    have hz : (⟨φ.onFun (μ.func j), φ.aux_mem_lem_1763 (μ.func j).2⟩ : h_step_43268.aux_decl_58 n) =
        u • μ'.func j := Subtype.ext (hc.1 j)
    rw [aux_sym_1515, φ.aux_eq_lem_6142, hz, map_smul, map_smul, hΦ, smul_smul]
  have h_step_31253 : ∀ b, w * δ' b = φ.aux_sym_9295 (F.ringHomSumDef_5 p 𝒟.base δ b) +
      ∑ i, δ' (f i) * φ.aux_sym_9295 (F.ringHomDef_48 p 𝒟.base i b) := fun b => by
    simpa using (aux_sym_5952 p B R σ f W F 𝒟.base δ hδ).2.2.2.2 R' φ.aux_sym_9295 1 δ' aux_sym_5513 b
  have hT' := hT p g n n' ι B S R K B' S' R' K' (Option σ) 𝒟 h_step_43268 φ
    (fun i => i.elim (𝒟.base W ^ p) fun _ => 0)
    (fun i => i.elim (F.ringHomSumDef_5 p 𝒟.base δ) (F.ringHomDef_48 p 𝒟.base))
    (fun i => i.elim h_step_16134 ϖ) 1 δ' h_step_43885 (fun i => i.elim 1 fun s => δ' (f s)) w
    (fun i => by cases i; exacts [hF.1, hF.2 _]) h_step_615 (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_step_31253 b])
  set U : Fin g → L → R' := fun a => Φ (φ.push (h_step_16134 a)) + ∑ s, δ' (f s) • Φ (φ.push (ϖ s a))
  set N : Matrix (Fin g) (Fin g) R' := Matrix.of fun c a => w * φ.matrix c a ^ p
  have hmem : ∀ a, U a - (fun a => ∑ c, N c a • μ'.aux_sym_77 (RingHom.id R') (h_step_43885 c)) a ∈
      Submodule.span R' (Set.range fun z => μ'.aux_sym_77 (RingHom.id R') (h_step_43268.linearMapDef_2 z)) := by
    intro a
    obtain ⟨z, hz⟩ := hT' a
    have h1 : ∑ c, N c a • Φ (h_step_43885 c) = U a + Φ (h_step_43268.linearMapDef_2 z) := by
      simpa [N, U, Fintype.sum_option, map_sum, map_smul, mul_smul, Finset.smul_sum]
        using congrArg Φ hz
    simp only [hΦ, h1, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  have hcol : MvPolynomial.eval₂ φ.aux_sym_9295 (fun i => δ' (f i)) (μ.polynomial β γ h_step_16134 ϖ) =
      v ^ g * (v * u) ^ r * μ'.auxDef_11137 (RingHom.id R') β γ U := by
    have hM : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim
        (fun a => μ.aux_sym_77 φ.aux_sym_9295 (h_step_16134 a) + ∑ s, δ' (f s) • μ.aux_sym_77 φ.aux_sym_9295 (ϖ s a))
        (fun b => μ.aux_sym_77 φ.aux_sym_9295 (𝒟.linearMapDef_2 (μ.func (β b)))) j (γ i)) =
        Matrix.of fun i j => Sum.elim (fun _ => v) (fun _ => v * u) j *
          Matrix.of (fun i j : Fin g ⊕ Fin r => Sum.elim U
            (fun b => μ'.aux_sym_77 (RingHom.id R') (h_step_43268.linearMapDef_2 (μ'.func (β b)))) j (γ i))
            i j := by
      ext i (a | b)
      · simp [U, aux_sym_1515, Finset.mul_sum, mul_add, mul_left_comm]
      · simp [hdiff]
    rw [aux_sym_2482.aux_sym_5061.mvpoly_eval_of_ring_hom_lem, aux_sym_2482.aux_sym_5061.auxDef_11137, hM, det_mul_row,
      Fintype.prod_sum_type]
    simp [aux_sym_2482.aux_sym_5061.auxDef_11137]
  have aux_sym_6395 : N.det = w ^ g * φ.matrix.det ^ p := by
    have : N = w • (frobenius R' p).mapMatrix φ.matrix := by ext c a; simp [N, frobenius_def]
    rw [this, det_smul, Fintype.card_fin, ← RingHom.map_det, frobenius_def]
  rw [hcol, hI g n n' r ι B' S' R' K' J L R' h_step_43268 μ' (RingHom.id R') β γ U _ hr hmem, hL, aux_sym_6395, hw,
    ← pow_mul]
  ring

end aux_sym_5167.aux_sym_6953.AuxNs60
