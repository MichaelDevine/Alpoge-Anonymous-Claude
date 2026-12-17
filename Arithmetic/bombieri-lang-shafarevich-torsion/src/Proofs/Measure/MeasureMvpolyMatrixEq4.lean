import Proofs.Measure.MeasurableMeasureIntegral13
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
theorem aux_eq_lem_16198 : AuxStruct109 → ∀ N n d : ℕ, ∃ u u' : ℕ,
    auxDef_5036 fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → aux_sym_995.aux_sym_307 J u u' D.ϑ := by
  intro o N n d
  obtain ⟨B, e, aux_sym_9577, hB⟩ := o.AuxNs2377 n N d
  refine ⟨e, 2, ?_⟩
  rintro σ J J' _ _ D hD rfl rfl rfl
  obtain ⟨C, C0, hC⟩ := o.AuxNs4602 σ.n σ.r D.m D.𝒢
  refine ⟨C * B, fun p U G G' P hc G₁ g f₁ aux_sym_4870 hg y hy j v R ρ aux_sym_6736 aux_sym_9724 hR hρ => ?_⟩
  have aux_sym_7579 : 0 ≤ R := zero_le_one.trans aux_sym_6736
  rcases aux_sym_9724.eq_or_lt with rfl | aux_sym_9724
  · rcases j with _ | j
    · rw [Subsingleton.elim v ![]]
      simp
    · rw [zero_pow (by omega), mul_zero]
      positivity
  have h := fun t ht => hD (G' t) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, AuxNs244 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨X₀, ε₀, -⟩ := o.aux_sym_9015 _ _ _ _ 0 0 J U G₁ f₁ y hy
  have ex : ∀ t, ∃ (X : AuxNs6851 σ.n) (ε : X.M → aux_sym_5046 σ.N), t ∈ U → AuxNs244 σ.d (G₁ t) X ε := fun t => by
    by_cases ht : t ∈ U
    · exact (o.aux_sym_9015 _ _ _ _ 0 0 J U G₁ f₁ t ht).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨X₀, ε₀, fun h => (ht h).elim⟩
  choose X ε₁ h_step_30257 using ex
  choose μ hμ using fun i => (o.aux_sym_9640.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj y hy (v i)).1
  choose ν hν using fun i => (o.aux_sym_9640.2 _ _ _ _ 0 0 J U G₁ X ε₁ f₁ h_step_30257 y hy (v i)).1
  obtain ⟨b, -, ι, fr, -, aux_sym_4395⟩ := (h y hy).2.1 _ rfl
  obtain ⟨ψ, mp, aux_sym_7136⟩ := o.AuxNs760 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) (pj y hy) (G₁ y) (X y) (ε₁ y) (g y) _ (h_step_30257 y hy)
    (hg y hy).1 (hg y hy).2 ((h y hy).2.2 (G y) (P y) (hc.patch y hy)).1
  obtain ⟨O, aux_sym_10865, -, Φ, μ', mt, aux_sym_10413, -⟩ := o.aux_sym_7910 σ J J' D hD p U G G' P hc y hy
  have key := hC _ (X y) (D.K (G' y)) ψ _ _ b j μ ν (B * R ^ e / ρ ^ 2) aux_sym_7136 fr fun i => ⟨o.AuxNs6908 σ J J' p U G G' P hc G₁ g f₁ aux_sym_4870 hg
    y hy _ _ (X y) (ε₁ y) ψ (v i) (μ i) (ν i) (pj y hy) (h_step_30257 y hy) mp aux_sym_7136.1 (hμ i) (hν i), by
      rw [← (o.aux_sym_1772 _ _ D.𝒢 _ (D.K (G' y)) _ b fr _ (μ i) ((o.aux_sym_9435 _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨y, aux_sym_10865⟩).2.1 (v i))
        ((o.aux_sym_9640.1 _ _ _ J' _ _ _ _ (pj y hy)).2.2 _ (hμ i)).1).2.1 (aux_sym_10413 y aux_sym_10865 (v i) _ (hμ i))]
      exact o.fld_523 _ _ D.𝒢 _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt y aux_sym_10865 _ _ b fr (v i),
    hB J (G₁ y) _ (X y) (ε₁ y) (ν i) R ρ (h_step_30257 y hy) (hν i) aux_sym_6736 aux_sym_9724 (fun m α => ⟨(hR m α).1, (hR m α).2 i⟩) hρ⟩
  have aux_sym_8639 : ∀ β : Fin (D.K (G' y)).aux_sym_332 → ℂ, aux_sym_1914 β = ‖ι (ev β)‖ ^ 2 := fun β => by
    rw [LinearIsometry.norm_map]
    exact (EuclideanSpace.norm_sq_eq (ev β)).symm
  have e0 : aux_sym_333 D.ϑ G' P y ![] = ι (ev ((D.K (G' y)).aux_sym_205 b [] (D.Ω (G' y) (P y)))) :=
    (aux_sym_4395 (P y) 0 _ (fun i => i.elim0) fun i => i.elim0).trans (by rw [List.ofFn_zero])
  have e1 : aux_sym_333 D.ϑ G' P y v = _ := aux_sym_4395 (P y) j _ μ hμ
  rw [aux_sym_8639, aux_sym_8639, ← e0, ← e1, ← mul_pow] at key
  have aux_sym_5555 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  rw [← le_div_iff₀ (by positivity)]
  refine aux_sym_5555.trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_mul, mul_assoc C, div_mul_eq_mul_div]

end aux_sym_7646.aux_sym_8701
