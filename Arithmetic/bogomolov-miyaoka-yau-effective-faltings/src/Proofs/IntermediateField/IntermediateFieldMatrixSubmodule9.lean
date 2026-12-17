import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_3222 : auxDef_12627 := by
  intro k hA hC hP hY hH L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y z n d hz hG hp
  have aux_sym_6281 := k.aux_sym_5298 hb
  have := hb.aux_lem_595
  obtain ⟨b₀⟩ := k.aux_lem_18890 hb
  have hd := (hG b₀).1.adm
  obtain ⟨⟨aux_sym_7933, -⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, -⟩, ⟨aux_sym_6713, -⟩, hR⟩ := hh n d hd
  obtain ⟨⟨N₀, hN₀⟩, h_step_18726⟩ := hz
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  choose lv hlv using hj.cont
  obtain ⟨N', h0, h1, h2, -⟩ := aux_lem_8729 aux_sym_6281 (d.biUnion fun i => Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
    (d.biUnion fun i => insert i.c (Finset.univ.image i.e))
  have fix : ∀ γ : Ω ≃ₐ[N'.1] Ω, ∀ i ∈ d, AuxNs5020.aux_sym_192 (j (aux_decl_171 h0 γ)) i = i := fun γ i hi => by
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j (aux_decl_171 h0 γ)).σ f = f := fun f hf => by
      rw [hlv f _ 1 fun a ha => γ.commutes ⟨a, h1 f (Finset.mem_biUnion.2 ⟨i, hi, hf⟩) ha⟩, hj.one]
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j (aux_decl_171 h0 γ)).τ a = a := fun a ha => by
      rw [hj.base]
      exact γ.commutes ⟨a, h2 a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)⟩
    obtain ⟨⟨w, σ⟩, s, e, c, φ⟩ := i
    simp only [AuxNs5020.aux_sym_192, AuxNs5020.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  obtain ⟨s, hs⟩ := aux_sym_6281.finite N' _ (aux_sym_6281.both _ _ h_step_18726 (hP L Ω F t hb hg ρ r E η ξ hE n d hd))
  choose z' μ 𝒱 hpr hc using fun b => (hG b).2
  have main : ∀ (ι : Type) [Fintype ι] (u : ι → F) (m : ℤ) (ζ : aux_sym_3292 L t → ℝ), u ≠ 0 → (∀ i, u i ∈ E.X.R m 0) →
      (∀ (γ : Ω ≃ₐ[N'.1] Ω) i, (j (aux_decl_171 h0 γ)).σ (u i) = u i) → (∀ b, z b = 0 → ζ b = 0) →
      (∀ b b', aux_sym_3292.aux_sym_7859 N' b b' → ζ b = ζ b') → (∀ b, ∀ q ∈ E.X.R m 0, q ≠ 0 →
        (∀ V ∈ 𝒱 b, V.valuation q = Finset.univ.sup fun i => V.valuation (u i)) → sum_aux_3 E.X (μ b) m q ≤ ζ b) →
      AuxNs6603 L Ω u (AuxNs1384 L t E d m ζ) := by
    intro ι _ u m ζ u0 hu hfix h_step_3633 h_step_36665 hw
    obtain ⟨Z, aux_sym_5944, hl⟩ := (hY L Ω F ι u).2 u0 (s.biUnion 𝒱) fun V hV => by
      obtain ⟨b, -, hV⟩ := Finset.mem_biUnion.1 hV
      exact aux_lem_7139 ((hc b).aux_sym_8590 V hV)
    refine ⟨Z, aux_sym_5944, fun l hl' b => ?_⟩
    obtain ⟨q0, hq⟩ := hl l hl'
    rcases hs b with ⟨e, -, -, -, h, -⟩ | ⟨b', hb', e⟩
    · exact ⟨0, h.depth, by simp [sum_aux_3, h_step_3633 b e]⟩
    obtain ⟨γ, hm⟩ := aux_sym_6281.conj N' b b' e
    have hf := hj.fixed (aux_decl_171 h0 γ)
    obtain ⟨μ', aux_sym_2726, p1, p2⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ hf b b' n d _ _ _
      (fun a => by rw [hj.base, eq_of_alg_hom_lem_133, hm a]) (hc b')
    rw [Finset.image_congr (g := id) (fix γ), Finset.image_id] at p1
    have aux_sym_7858 : (j (aux_decl_171 h0 γ)).σ (∑ i, aux_sym_2745 Ω (l i) * u i) = ∑ i, aux_sym_2745 Ω (l i) * u i := by
      simp only [map_sum, map_mul, hfix, aux_sym_2745, AuxNs1877.comm, hf.const]
    refine ⟨μ', p1.depth, ?_⟩
    rw [← aux_sym_7858, p2 _ _ q0, h_step_36665 b b' e]
    refine hw b' _ (Submodule.sum_mem _ fun i _ => ?_) q0 fun V hV => hq V (Finset.mem_biUnion.2 ⟨b', hb', hV⟩)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hu i)
  refine ⟨main _ _ _ z aux_sym_6713 (fun i => (hR i.1 i.2).2) (fun γ i => congrArg (·.g.2) (fix γ i.1 i.2)) (fun _ => id)
    (fun b b' e => hN₀ b b' fun a ha => e a (h0 (hN ha))) fun b q hq q0 h => ?_,
    main _ _ _ 0 s0 (fun i => (hR i.1 i.2).1) (fun γ i => congrArg (·.s) (fix γ i.1 i.2)) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_,
    main _ _ _ 0 aux_sym_7933 (fun i => ((hE.can b₀).1 i.1 i.2).1) (fun γ i => (hj.fixed _).l i.1 i.2) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_⟩
  · exact ((hc b).top q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.g.2)).trans
      (hp b _ (hpr b))
  · exact (hc b).twist q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.s)
  · exact (hc b).can q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach E.l V.valuation)

end aux_sym_5167.AuxNs6225.AuxNs18
