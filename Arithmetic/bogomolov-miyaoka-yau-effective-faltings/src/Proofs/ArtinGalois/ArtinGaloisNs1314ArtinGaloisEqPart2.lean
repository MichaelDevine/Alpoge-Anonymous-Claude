import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_2818 : IsCoreArithmeticEqPred2730 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE z n d hz hd hG
  obtain ⟨k, hA, hC, hP, hY, hH⟩ : ArtinGaloisNs206 ∧ ArtinGaloisNs2536 ∧ CoreArithmeticNs3938 ∧ ArtinGaloisNs1288 ∧ ArtinGaloisNs490 ∧ MatrixLinearNs666 :=
    ⟨o.k, o.core_arithmetic_eq_lem_24108, o.val_fld_6214, o.val_fld_1836, o.ideal_det_eq_lem_2, o.matrix_eq_of_mvpoly_poly_lem_14⟩
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  have := hb.core_arithmetic_eq_lem_294
  obtain ⟨b₀⟩ := k.artin_galois_eq_lem_5900 hb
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
  choose z' μ 𝒱 hpr hc using hG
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
      (hpr b)
  · exact (hc b).twist q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.s)
  · exact (hc b).can q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach E.l V.valuation)

theorem artin_galois_eq_lem_2616 : CoreArithmeticNs2886 := by
  intro o hL hO hF L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  obtain ⟨k, hT, hA, hP⟩ : ArtinGaloisNs206 ∧ ConvexMeasureNs ∧ ArtinGaloisNs2536 ∧ MatrixLinearNs2872 := ⟨o.k, o.twist, o.core_arithmetic_eq_lem_24108, o.coreArithmeticDef_1004⟩
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  obtain ⟨a, ha0, ha⟩ := mvpolyPolySumDef_62.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => if matrixLinearDef_900 (b.1 a) = 0 then (0 : ℝ) else 1 :=
    mvpolyPolySumDef_62.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (mvpolyPolySumDef_62.product a ha0).1 hφ
  set χ : ArtinGaloisDefsNs6 L t → ℝ := fun b => if matrixLinearDef_900 (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ integrable_integral_eq_of_tendsto_lem χ := mvpolyPolySumDef_62.val_fld_2324.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (integrable_integral_eq_of_tendsto_lem χ + 1) := by positivity
  have hs : ConvexMeasureNs18 ((ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) • χ) := mvpolyPolySumDef_62.map₂ (fun u _ => (ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) * u) _ _ (by simp) hi hi
  have hy : ConvexMeasureNs18 (φ + (ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) • χ) := mvpolyPolySumDef_62.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (integrable_integral_eq_of_tendsto_lem χ + 1)) • χ with h_step_hyp_37684
  have good : ∀ b : ArtinGaloisDefsNs6 L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d d', CoreArithmeticNs3170 L t E (n * n) n b.1 d d' (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ 0 n G 1 _ hM (by omega) hG
      ⟨fun _ => rfl, fun _ => ⟨le_rfl, show 1 ≤ n by omega⟩, by simp⟩
      (by simpa [h_step_hyp_37684, hχ, h0, h, matrix_linear_eq_zero_lem_146, sumDef_256, ArtinGaloisNs2.sumDef_256, IsAbsExistsPred42, IsAbsExistsPred282] using hc)
  have all : ∀ b : ArtinGaloisDefsNs6 L t, ∃ n₀ > 0, ∀ n > 0, n₀ ∣ n → ∃ d d', CoreArithmeticNs3170 L t E (n * n) n b.1 d d' (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, by norm_num, fun n h0 hn => good b h n (Nat.le_of_dvd h0 hn)⟩
    obtain ⟨S, M, P, ω, hM, hω, hc⟩ := hc b _ he
    obtain ⟨n₁, h₁, hn₁⟩ := hL L Ω F t hb hg E.X b S M hM.model P hM ω hω
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨(n₀ + 1) * n₁, by positivity, fun n h0 hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n ((Nat.le_succ _).trans (Nat.le_of_dvd h0 ((dvd_mul_right _ _).trans hn)))
    obtain ⟨k', hk'⟩ := hn₁ n h0 ((dvd_mul_left _ _).trans hn)
    have h' : matrixLinearDef_900 (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((log_iff_lem_6 one_ne_zero h0).1 (by rw [matrix_linear_eq_zero_lem_146, e]))
        ((log_iff_lem_6 h0 one_ne_zero).1 (by rw [matrix_linear_eq_zero_lem_146, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P ω n G k' _ hM h0 hG hk' (by simpa [h_step_hyp_37684, hχ, h', sumDef_256] using hc)
  choose n₀ h₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := mvpolyPolySumDef_62.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  have hp : 0 < 3 * ∏ b ∈ s, n₀ b := mul_pos (by norm_num) (Finset.prod_pos fun b _ => h₀ b)
  refine ⟨y, (3 * ∏ b ∈ s, n₀ b) * (3 * ∏ b ∈ s, n₀ b), _, hp, hy, ?_, fun b => ?_⟩
  · rw [h_step_hyp_37684, mvpolyPolySumDef_62.val_fld_2324.add _ _ hφ hs, mvpolyPolySumDef_62.val_fld_2324.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (Nat.le_of_dvd hp (dvd_mul_right _ _))
  obtain ⟨γ, hm⟩ := mvpolyPolySumDef_62.conj N b b' h
  obtain ⟨d, d', h1⟩ := hn₀ b' _ hp ((Finset.dvd_prod_of_mem _ hb').mul_left 3)
  have hm' : b.ConvexMeasureNs1152 (j γ).τ b' := fun a => by rw [hj.base, hm a]
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, _, e ▸ hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ _ d d' _ hm' h1⟩

theorem artin_galois_eq_lem_10414 : IsMatrixLinearEqPred478 := by
  intro o hF hM hS hP hB L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y n N val_fld_4070 hy hex
  have mvpolyPolySumDef_62 := o.k.artin_galois_eq_lem_4804 hb
  obtain ⟨⟨N₀, hN₀⟩, hy0⟩ := hy
  obtain ⟨T, j, hN, ha⟩ := o.core_arithmetic_eq_lem_24108 L Ω F t hb hg ρ r E η ξ hE N₀
  have l1 : ∀ (f : MatrixLinearBaseNs Ω F ρ → MatrixLinearBaseNs Ω F ρ) (d : Finset (MatrixLinearBaseNs Ω F ρ ⊕ MatrixLinearBaseNs Ω F ρ)),
      (d.image (Sum.map f f)).toLeft = d.toLeft.image f ∧ (d.image (Sum.map f f)).toRight = d.toRight.image f :=
    fun f d => ⟨by ext; simp, by ext; simp⟩
  have matrix_linear_le_lem_368 : ∀ i : MatrixLinearBaseNs Ω F ρ, ∃ N' : CoreArithmeticNs172 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → i.matrix_linear_eq_lem_120 (j γ) = i.matrix_linear_eq_lem_120 (j γ') := by
    intro i
    choose lv hlv using ha.cont
    obtain ⟨N', -, h1, h2, -⟩ := schemes_curves_exists_of_scheme_lem_6 mvpolyPolySumDef_62 (Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv T
      (insert i.c (Finset.univ.image i.e))
    refine ⟨N', fun γ γ' h => ?_⟩
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j γ).σ f = (j γ').σ f :=
      fun f hf => hlv f γ γ' fun a ha' => h a (h1 f hf ha')
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j γ).τ a = (j γ').τ a :=
      fun a ha' => by rw [ha.base, ha.base, h a (h2 a ha')]
    simp only [MatrixLinearBaseNs.matrix_linear_eq_lem_120, MatrixLinearBaseNs.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  refine (o.glue L Ω t hb (MatrixLinearBaseNs Ω F ρ ⊕ MatrixLinearBaseNs Ω F ρ) T (fun c => Sum.map (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c) (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c))
    (fun γ => Sum.map (MatrixLinearBaseNs.matrix_linear_eq_lem_120 (j γ)) (MatrixLinearBaseNs.matrix_linear_eq_lem_120 (j γ))) (fun b d => CoreArithmeticNs3170 L t E n N b.1 d.toLeft d.toRight (y b))
    (fun b d => Sum.elim (CombinatoricsGraphNs12 b.1 d.toLeft) (IsArtinGaloisMemPred46 b.1 d.toRight)) (fun i => ?_) (fun γ b b' d hm h => ?_)
    (fun b => ?_) (fun b d h => ?_) (fun b d d' h hs hd => ?_) (fun b d c hc h => ?_)
    fun b₀ b₁ d d' h h' => ?_).elim fun d hd => ⟨_, _, hd⟩
  · rcases i with i | i <;> exact (matrix_linear_le_lem_368 i).imp fun _ h γ γ' e => by simp [h γ γ' e]
  · have e : y b = y b' := hN₀ b b' fun a ha' => by
      rw [hm a]
      exact congrArg b.1 (γ.commutes ⟨a, hN ha'⟩).symm
    have := hF L Ω F t hb hg ρ r E η ξ hE _ (ha.fixed γ) b b' n N _ _ _ (fun a => by rw [ha.base, hm a]) h
    rw [← (l1 _ d).1, ← (l1 _ d).2, ← e] at this
    convert this
  · obtain ⟨d, d', h⟩ := hex b
    exact ⟨d.disjSum d', by simpa using h⟩
  · refine matrix_linear_eq_lem_9138 (mvpolyPolySumDef_62.both _ _ hy0 (mvpolyPolySumDef_62.both _ _ (hP L Ω F t hb hg ρ r E η ξ hE b n N _ _ val_fld_4070 h.1)
      (o.val_fld_1836 L Ω F t hb hg ρ r E η ξ hE n _ h.1.adm))) fun b' ⟨h0, h1, _, h2, _, h3, _⟩ => ?_
    exact ⟨h1.1, 0, 0, ∅, h0 ▸ h2, by rwa [mul_zero]⟩
  · refine hM L Ω F t hb hg ρ r E η ξ hE b n N _ _ _ _ _ h (Finset.toLeft_subset_toLeft hs)
      (Finset.toRight_subset_toRight hs) (fun i hi => by simpa using hd (.inl i) (by simpa using hi)) fun i hi => ?_
    rcases hd (.inr i) (by simpa using hi) with h1 | h1
    · exact fun V _ => Submodule.subset_span (Finset.mem_image_of_mem MatrixLinearBaseNs.g (by simpa using h1))
    · exact h1
  · have := hS L Ω F t hb hg ρ r E η ξ hE b n N _ _ _ c hc h
    rw [← (l1 _ d).1, ← (l1 _ d).2] at this
    convert this
  · obtain ⟨b₂, -, h2⟩ := artin_galois_exists_lem_386 o.k hb (hP L Ω F t hb hg ρ r E η ξ hE b₀ n N _ _ val_fld_4070 h.1)
    obtain ⟨A, hA⟩ := o.bounded L Ω F t hb hg ρ r E η ξ hE b₂ n _ _ h2 h'.1.adm
    obtain ⟨A', hA'⟩ := hB L Ω F t hb hg ρ r E η ξ hE b₀ b₁ n N _ _ _ _ h.1 h'.1
    refine ⟨A ∪ A', fun b c c' hc h1 h2 i hi => ?_⟩
    rcases i with i | i
    · have := hA b c c' hc h1 (fun a ha => h2 a (by simp [ha])) i (by simpa using hi)
      rw [← (l1 _ d).1] at this
      simp only [Sum.map_inl, Sum.elim_inl]
      convert this
    · have := hA' b c c' hc h1 (fun a ha => h2 a (by simp [ha])) i (by simpa using hi)
      rw [← (l1 _ d).2] at this
      simp only [Sum.map_inr, Sum.elim_inr]
      convert this

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
