import Proofs.IntermediateField.IntermediateFieldValuationDerivationDefs3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem aux_sym_10984 (o : AuxStruct3) (h1 : auxDef_11072) (h2 : auxDef_2810) (h4 : auxDef_6461) (h5 : auxDef_8886) (aux_sym_10106 : algHomDef_35)
    (h_step_21241 : AuxNs1243) (h_step_256 : AuxNs1787) (h_step_11541 : AuxNs393) : auxDef_2936 := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P ω N G k y hP hN hG hk hy
  obtain ⟨m, w, io, hm, hA⟩ := o.adapted L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have h_step_42058 := o.fld_1500 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := o.frames L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA
  obtain ⟨c, hc⟩ := o.fld_65 L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA f lam hF
  obtain ⟨la, hl⟩ := h1 L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA ω N k hk
  obtain ⟨g1, g2⟩ := h2 L Ω F t hB hg E.X b S M hP.model P hP N G k hN hG hk.aux_sym_2786 fun β => (hk.one β).2
  obtain ⟨d, d', hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA f lam _ _ k ω la (t - algebraMap L Ω c) hF g1
    ⟨g1.aux_sym_1281, fun β => (hk.one β).1, g2⟩ hl
  have a : ∀ {p}, valuationLinearMapAlgHomDef_2 p → p L Ω F t ρ r (E.aux_sym_78 m) ξ b.1 S M P ω (N * N) N d d' :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA f lam _ N _ k ω la c d d' hF g1 hc hN hk hl hd
  obtain ⟨μ, 𝒱, hμ⟩ := a h_step_256
  exact ⟨_, _, h_step_11541 L Ω F t hB hg ρ r E η ξ hE m hm _ N b d d' y
    ⟨⟨(a h5).1, (a h5).2, (a aux_sym_10106).1, (a aux_sym_10106).2⟩, _, μ, 𝒱, a h_step_21241 y hy, hμ⟩⟩

theorem aux_decl_351 (o : AuxStruct3) (it : linearMapDef_73) (h3 : auxDef_122) (h4 : auxDef_12271) (h_step_256 : AuxNs5070) (h_step_42554 : AuxNs289) (hR : AuxNs141)
    (h_step_11541 : AuxNs404) (h12 : matrixFinsetDef_14) (h13 : AuxNs3990) : derivationLinearMapAlgHomDef := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := o.aux_sym_4392 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨K, _, _, _, _, hK, hn, A, A', hA, hA'⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K), AuxNs311 Ω (algebraMap F K E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
      ∃ A A', DerivationAlgHomStruct L t (algebraMap F K E.X.x) A A' ∧
        ∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f) :=
    ⟨AlgebraicClosure F, _, _, _, inferInstance, o.closure L Ω F t hB hg ρ r E η ξ hE⟩
  have := hK.closed
  obtain ⟨B, hI⟩ := it L Ω K t _ hB hK
  have aux_sym_6281 := o.k.aux_sym_5298 hB
  have hχ : (0 : ℝ) < 2 * aux_sym_2928 Ω F - 2 := by
    have : (2 : ℝ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * aux_sym_2928 Ω F - 2 with h_step_21211
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, N, hN, hy, h_step_42075, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, d', hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n N hN hy hex
  obtain ⟨b₀⟩ := o.k.aux_lem_18890 hB
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := o.fld_1508 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have aux_sym_5417 := o.fld_1622 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.fld_1326
    exact ⟨c, fun v aux_sym_6589 => hc v ((hball b v).1 aux_sym_6589)⟩
  obtain ⟨-, hls, hl⟩ := o.aux_sym_7170 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', h_step_22923, hst, aux_sym_8921⟩ :=
    o.flags L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ aux_sym_5417 (by positivity)
  have s1 : AuxNs46 ((N ^ 2 / 3 : ℝ) • y) := aux_sym_6281.map₂ (fun u _ => (N ^ 2 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : AuxNs46 ((-χ * N ^ 2 / 3) • aux_sym_7170 ν E.Ξ) :=
    aux_sym_6281.map₂ (fun u _ => (-χ * N ^ 2 / 3) * u) _ _ (by simp) hls hls
  have hz := aux_sym_6281.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm := aux_sym_6281.fld_1035.add _ _ s1 s2
  rw [aux_sym_6281.fld_1035.smul _ _ hy, aux_sym_6281.fld_1035.smul _ _ hls] at hm
  obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := h_step_256 L Ω F t hB hg ρ r E η ξ hE (_ + _) n d hz hadm fun b => by
    obtain ⟨z, μ, 𝒱, ⟨m, m', p1, p2, aux_sym_838, aux_sym_2364⟩, aux_sym_7726⟩ := (hG b).2
    refine ⟨_, μ, 𝒱, ?_, aux_sym_7726⟩
    have := hl b m m' (fun v aux_sym_6589 => p1 v ((hball b v).1 aux_sym_6589)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) aux_sym_838
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_left (show z ≤ (y b - χ * aux_sym_7170 ν E.Ξ b) / 3 by linarith) (sq_nonneg (N : ℝ))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_step_20461, P, G, G', Ψ, hS⟩ := h_step_42554 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n N d d' hN hA' (fun b => (hG b).1)
    _ π κ' ν' hν' (fun b v aux_sym_6589 => (hle b v).trans ((hball b v).2 aux_sym_6589)) hκ' h_step_22923
  have hU := o.vert L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d (_ + _) 0 hadm hz h_step_20461 m1 aux_sym_1112 aux_sym_9946
  obtain ⟨r1, r2, aux_sym_1252, -⟩ := hR K
  have aux_sym_6804 : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one aux_sym_6804]
    exact_mod_cast hN
  have q0 : ∀ q : ℚ, 0 ≤ q → AuxNs1695 (q • aux_sym_347 K t) := fun q hq => aux_sym_1252 q _ hq (r1 _ _)
  have aux_sym_1323 : AuxNs1695 (aux_sym_9065 t K E + (E.k / 3 : ℚ) • aux_sym_347 K t) := by
    convert aux_sym_1252 (1 / 3) _ (by norm_num) (r1 _ (algebraMap F K ∘ fun q : E.l => q.1)) using 1
    rw [aux_sym_9065]
    module
  have aux_sym_1492 : AuxNs1695 (aux_sym_10316 K d - (1 / N : ℚ) • aux_decl_230 t K E d + (aux_sym_9065 t K E + (E.k / 3 : ℚ) • aux_sym_347 K t)) := by
    convert r2 _ _ (aux_sym_1252 _ _ hN1 (r2 (aux_sym_10316 K d) _ (r1 _ _) aux_sym_1323)) (aux_sym_1252 (1 / N) _ (by positivity)
      (r2 _ _ (r1 _ (algebraMap F K ∘ fun i : d => i.1.g.2)) (q0 (E.k / 3) (by positivity)))) using 1
    rw [aux_decl_230]
    module
  obtain ⟨H, H', D', e, hS', hsub⟩ := h_step_11541 L Ω _ t _ hB hK A A' hA _ κ' ν' P G G' Ψ N _ _ _ _ hS aux_sym_1323 aux_sym_1492
  have aux_sym_1319 := (h12 L Ω _ t _ hB hK B hI).1
  have aux_sym_3331 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P H _ _ _ hS' B
    ((1 / 3 * aux_sym_181 y + -χ / 3 * aux_sym_181 (aux_sym_7170 ν E.Ξ)) / finrank Ω⟮E.X.x⟯ F) H' _ hI
    ⟨?_, hU.fld_1249, hU.aux_sym_5926, hU.fL, hU.aux_sym_2217, by simp [hU.aux_sym_5389], ?_, by simp [hU.aux_sym_5183], ?_⟩
    (aux_sym_1319 _ (r2 _ _ aux_sym_1492 (q0 e (by positivity)))) hsub hst
  · obtain ⟨-, -, e2⟩ := o.fld_112 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
    have aux_sym_7858 := o.fld_886 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
    have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
    have aux_sym_755 := mul_le_mul_of_nonneg_left e1 hn'.le
    rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at aux_sym_755
    have aux_sym_6595 := mul_le_mul_of_nonneg_right aux_sym_8921 hχ.le
    rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at aux_sym_6595
    linarith
  · convert aux_sym_1319 _ (r2 _ _ (r2 (aux_sym_10316 K d) _ (r1 _ _) aux_sym_1323) (q0 e (by positivity))) using 1
    module
  · have := hU.aux_sym_4686
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    simp [this, hU.aux_sym_5183, hU.aux_sym_5389]
  · have := hU.aux_sym_9571
    rw [hm] at this
    have e : B ((1 / N : ℚ) • aux_decl_230 t K E d) ((1 / N : ℚ) • aux_decl_230 t K E d) = B (aux_decl_230 t K E d) (aux_decl_230 t K E d) / N ^ 2 := by
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]
      push_cast
      ring
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring

theorem aux_lem_324 (aux_sym_5790 : auxDef_10057) (aux_sym_9781 : auxDef_3899) (aux_sym_6380 : auxDef_8024) (aux_sym_1822 : auxDef_9815)
    (aux_sym_3277 : AuxNs3760) (aux_sym_2655 : auxDef_13738) (aux_sym_8587 : auxDef_14000) (aux_sym_1174 : auxDef_6601)
    (aux_sym_2196 : auxDef_13227) (aux_sym_3162 : auxDef_2919) (aux_sym_6689 : auxDef_6482) (aux_sym_4835 : auxDef_10129)
    (aux_sym_2355 : auxDef_3031) (aux_sym_9708 : auxDef_2817) (aux_sym_5964 : auxDef_3791) (aux_sym_1336 : auxDef_9548) (aux_sym_8487 : auxDef_13717)
    (aux_sym_2983 : AuxNs4951) (aux_sym_10860 : auxDef_3858) (aux_sym_3222 : auxDef_12627) (aux_sym_9109 : auxDef_9046) (aux_sym_6344 : auxDef_6894)
    (aux_sym_8867 : AuxNs4075) (aux_sym_3126 : auxDef_2368) (aux_sym_9306 : auxDef_8211) (aux_sym_10187 : AuxNs6505) :
    AuxStruct3 → linearMapDef_73 → submoduleFinsetDef_5 → finsetSumDef_145 → derivationLinearMapAlgHomDef := fun o it aux_sym_3644 aux_sym_3 =>
  aux_decl_351 o it (aux_sym_2983 o (aux_sym_5790 o) (aux_sym_10984 o (aux_sym_9781 o) (aux_sym_6380 o) (aux_sym_2655 o (aux_sym_1822 o) (aux_sym_3277 o))
    (aux_sym_1174 o) (aux_sym_2196 o (aux_sym_8587 o)) (aux_sym_3162 o) (aux_sym_6689 o) (aux_sym_4835 o)) (aux_sym_2355 o))
    (aux_sym_10860 o (aux_sym_2355 o) (aux_sym_9708 o) (aux_sym_5964 o) (aux_sym_1336 o) (aux_sym_8487 o)) (aux_sym_3222 o) (aux_sym_9109 o) aux_sym_6344
    (aux_sym_3126 o aux_sym_6344 aux_sym_8867) (aux_sym_9306 o) (aux_sym_10187 o aux_sym_3644 aux_sym_3 (aux_sym_9306 o))

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
