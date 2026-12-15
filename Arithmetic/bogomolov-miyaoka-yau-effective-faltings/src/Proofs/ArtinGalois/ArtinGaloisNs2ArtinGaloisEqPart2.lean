import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_2818 : IsCoreArithmeticEqPred2730 := by
  intro k hA hC hP hY hH L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y z n d hz hG hp
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  have := hb.core_arithmetic_eq_lem_294
  obtain ⟨b₀⟩ := k.artin_galois_eq_lem_5900 hb
  have hd := (hG b₀).1.adm
  obtain ⟨⟨convexMeasureDef_642, -⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, -⟩, ⟨matrixLinearDef_936, -⟩, hR⟩ := hh n d hd
  obtain ⟨⟨N₀, hN₀⟩, h_step_hyp_21172⟩ := hz
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  choose lv hlv using hj.cont
  obtain ⟨N', h0, h1, h2, -⟩ := schemes_curves_exists_of_scheme_lem_6 mvpolyPolySumDef_62 (d.biUnion fun i => Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
    (d.biUnion fun i => insert i.c (Finset.univ.image i.e))
  have fix : ∀ γ : Ω ≃ₐ[N'.1] Ω, ∀ i ∈ d, MatrixLinearBaseNs.matrix_linear_eq_lem_120 (j (sum_le_lem_4 h0 γ)) i = i := fun γ i hi => by
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j (sum_le_lem_4 h0 γ)).σ f = f := fun f hf => by
      rw [hlv f _ 1 fun a ha => γ.commutes ⟨a, h1 f (Finset.mem_biUnion.2 ⟨i, hi, hf⟩) ha⟩, hj.one]
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j (sum_le_lem_4 h0 γ)).τ a = a := fun a ha => by
      rw [hj.base]
      exact γ.commutes ⟨a, h2 a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)⟩
    obtain ⟨⟨w, σ⟩, s, e, c, φ⟩ := i
    simp only [MatrixLinearBaseNs.matrix_linear_eq_lem_120, MatrixLinearBaseNs.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  obtain ⟨s, hs⟩ := mvpolyPolySumDef_62.finite N' _ (mvpolyPolySumDef_62.both _ _ h_step_hyp_21172 (hP L Ω F t hb hg ρ r E η ξ hE n d hd))
  choose z' μ 𝒱 hpr hc using fun b => (hG b).2
  have main : ∀ (ι : Type) [Fintype ι] (u : ι → F) (m : ℤ) (ζ : ArtinGaloisDefsNs6 L t → ℝ), u ≠ 0 → (∀ i, u i ∈ E.X.R m 0) →
      (∀ (γ : Ω ≃ₐ[N'.1] Ω) i, (j (sum_le_lem_4 h0 γ)).σ (u i) = u i) → (∀ b, z b = 0 → ζ b = 0) →
      (∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N' b b' → ζ b = ζ b') → (∀ b, ∀ q ∈ E.X.R m 0, q ≠ 0 →
        (∀ V ∈ 𝒱 b, V.valuation q = Finset.univ.sup fun i => V.valuation (u i)) → matrixLinearDef_392 E.X (μ b) m q ≤ ζ b) →
      ConvexMeasureNs2124 L Ω u (FewOptimal L t E d m ζ) := by
    intro ι _ u m ζ u0 hu hfix h_step_hyp_4124 h_step_hyp_41554 hw
    obtain ⟨Z, IsConvexMeasureExistsPred82, hl⟩ := (hY L Ω F ι u).2 u0 (s.biUnion 𝒱) fun V hV => by
      obtain ⟨b, -, hV⟩ := Finset.mem_biUnion.1 hV
      exact artin_galois_eq_lem_2210 ((hc b).conjecture_proved_entry V hV)
    refine ⟨Z, IsConvexMeasureExistsPred82, fun l hl' b => ?_⟩
    obtain ⟨q0, hq⟩ := hl l hl'
    rcases hs b with ⟨e, -, -, -, h, -⟩ | ⟨b', hb', e⟩
    · exact ⟨0, h.depth, by simp [matrixLinearDef_392, h_step_hyp_4124 b e]⟩
    obtain ⟨γ, hm⟩ := mvpolyPolySumDef_62.conj N' b b' e
    have hf := hj.fixed (sum_le_lem_4 h0 γ)
    obtain ⟨μ', prop_fld_496, p1, p2⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ hf b b' n d _ _ _
      (fun a => by rw [hj.base, galois_exists_lem_2, hm a]) (hc b')
    rw [Finset.image_congr (g := id) (fix γ), Finset.image_id] at p1
    have matrix_linear_eq_lem_9940 : (j (sum_le_lem_4 h0 γ)).σ (∑ i, IsAbelianHeightsLePred24 Ω (l i) * u i) = ∑ i, IsAbelianHeightsLePred24 Ω (l i) * u i := by
      simp only [map_sum, map_mul, hfix, IsAbelianHeightsLePred24, CoreArithmeticValuesNs2.comm, hf.const]
    refine ⟨μ', p1.depth, ?_⟩
    rw [← matrix_linear_eq_lem_9940, p2 _ _ q0, h_step_hyp_41554 b b' e]
    refine hw b' _ (Submodule.sum_mem _ fun i _ => ?_) q0 fun V hV => hq V (Finset.mem_biUnion.2 ⟨b', hb', hV⟩)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hu i)
  refine ⟨main _ _ _ z matrixLinearDef_936 (fun i => (hR i.1 i.2).2) (fun γ i => congrArg (·.g.2) (fix γ i.1 i.2)) (fun _ => id)
    (fun b b' e => hN₀ b b' fun a ha => e a (h0 (hN ha))) fun b q hq q0 h => ?_,
    main _ _ _ 0 s0 (fun i => (hR i.1 i.2).1) (fun γ i => congrArg (·.s) (fix γ i.1 i.2)) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_,
    main _ _ _ 0 convexMeasureDef_642 (fun i => ((hE.can b₀).1 i.1 i.2).1) (fun γ i => (hj.fixed _).l i.1 i.2) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_⟩
  · exact ((hc b).top q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.g.2)).trans
      (hp b _ (hpr b))
  · exact (hc b).twist q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.s)
  · exact (hc b).can q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach E.l V.valuation)

end Arithmetic2.Parshin.ArtinGaloisNs2
