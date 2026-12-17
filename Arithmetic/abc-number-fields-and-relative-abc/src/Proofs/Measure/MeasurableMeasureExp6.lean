import Proofs.Measure.MeasureZmodExp4
import Proofs.Measure.MeasurableMeasureFinset2

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs594

theorem of_finset_lem_269 {ρ : Type} {Z : ρ → auxDef_263} {I : Finset aux_sym_247}
    (h : ∀ α, DependsOn (Z α) (I : Set aux_sym_247)) :
    DependsOn (fun ω α => Z α ω) (I : Set aux_sym_247) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem prod_eq_of_measurable_finset_lem {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : aux_sym_1797 → Γ} {g : aux_sym_1797 → Δ}
    {I I' : Finset aux_sym_247}
    (hf : DependsOn f (I : Set aux_sym_247)) (hg : DependsOn g (I' : Set aux_sym_247)) (hd : Disjoint I I') :
    aux_sym_7730.map (fun ω => (f ω, g ω)) = (aux_sym_7730.map f).prod (aux_sym_7730.map g) :=
  (of_measurable_lem_26 (aux_sym_4249.aux_sym_1256.of_finset_lem_76 hf hg hd)).map_prod_eq_prod_map_map
    (measurable_lem_45 ⟨I, hf⟩).aemeasurable (measurable_lem_45 ⟨I', hg⟩).aemeasurable

theorem measure_exp_le_lem_3 {σ τ : Type} [Fintype σ] [Fintype τ] (aux_sym_2361 : aux_sym_1797 → σ → ℤ)
    (aux_sym_9424 aux_sym_7438 : aux_sym_1797 → τ → ℤ) (w N : τ → ℝ)
    (h_step_53872 : Loc aux_sym_2361) (aux_sym_4378 : Loc aux_sym_9424) (h_step_12565 : Loc aux_sym_7438) (hN : ∀ β, 0 ≤ N β)
    (hind : aux_sym_7730.map (fun ω => (aux_sym_7438 ω, (aux_sym_2361 ω, aux_sym_9424 ω))) =
      (Measure.pi fun β => aux_decl_805 (w β)).prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω))) :
    aux_sym_5955 (aux_sym_7730.map fun ω => (aux_sym_7438 ω + aux_sym_9424 ω, (aux_sym_2361 ω, aux_sym_9424 ω)))
             ((Measure.pi fun β => aux_decl_805 (w β)).prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + aux_sym_7730.real {ω | ∃ β, N β < |(aux_sym_9424 ω β : ℝ)|} := by
  have aux_sym_966 : Loc fun ω => (aux_sym_2361 ω, aux_sym_9424 ω) := h_step_53872.aux_sym_352 aux_sym_4378
  have h_step_9675 : Loc fun ω => (aux_sym_7438 ω, (aux_sym_2361 ω, aux_sym_9424 ω)) := h_step_12565.aux_sym_352 aux_sym_966
  have hm : (aux_sym_7730.map fun ω => (aux_sym_7438 ω + aux_sym_9424 ω, (aux_sym_2361 ω, aux_sym_9424 ω))) =
      ((Measure.pi fun β => aux_decl_805 (w β)).prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (measurable_lem_45 h_step_9675)]
    rfl
  have h_step_21078 : (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      aux_sym_7730.real {ω | ∃ β, N β < |(aux_sym_9424 ω β : ℝ)|} := by
    rw [map_measureReal_apply (measurable_lem_45 aux_sym_966) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← h_step_21078]
  refine prod_le_of_measure_lem_5 (Measure.pi fun β => aux_decl_805 (w β)) (Measure.pi fun β => aux_decl_805 (w β))
    (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v aux_sym_6589 => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => aux_sym_6589 ⟨β, h⟩
  have e : (Measure.pi fun β => aux_decl_805 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (aux_decl_805 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (measure_sum_le_lem_4 _ _).trans (Finset.sum_le_sum fun β _ => (exp_le_lem_349 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem measure_exp_le_of_prod_lem {σ τ : Type} [Fintype σ] [Fintype τ] (aux_sym_2361 : aux_sym_1797 → σ → ℤ)
    (aux_sym_9424 aux_sym_7438 : aux_sym_1797 → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (h_step_53872 : Loc aux_sym_2361) (aux_sym_4378 : Loc aux_sym_9424) (h_step_12565 : Loc aux_sym_7438) (hN : ∀ β, 0 ≤ N β)
    (hind : aux_sym_7730.map (fun ω => (aux_sym_7438 ω, (aux_sym_2361 ω, aux_sym_9424 ω))) =
      (Measure.pi fun β => aux_decl_805 (w β)).prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)))
    (hc : aux_sym_5955 (aux_sym_7730.map aux_sym_2361) (Measure.pi fun α => aux_decl_805 (z α)) ≤ π)
    (h_step_21078 : aux_sym_7730.real {ω | ∃ β, N β < |(aux_sym_9424 ω β : ℝ)|} ≤ π') :
    aux_sym_5955 (aux_sym_7730.map fun ω i => Sum.elim (aux_sym_2361 ω) (aux_sym_7438 ω + aux_sym_9424 ω) i)
             (Measure.pi fun i => aux_decl_805 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have aux_sym_966 : Loc fun ω => (aux_sym_2361 ω, aux_sym_9424 ω) := h_step_53872.aux_sym_352 aux_sym_4378
  have aux_sym_7881 : Loc fun ω => (aux_sym_7438 ω + aux_sym_9424 ω, (aux_sym_2361 ω, aux_sym_9424 ω)) :=
      (h_step_12565.aux_sym_352 aux_sym_966).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => aux_decl_805 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := measure_exp_le_lem_3 aux_sym_2361 aux_sym_9424 aux_sym_7438 w N h_step_53872 aux_sym_4378 h_step_12565 hN hind
  have h2 := aux_le_lem_1140 (aux_sym_7730.map fun ω => (aux_sym_7438 ω + aux_sym_9424 ω, (aux_sym_2361 ω, aux_sym_9424 ω)))
      (P.prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω))) g
  have e1 : (aux_sym_7730.map fun ω => (aux_sym_7438 ω + aux_sym_9424 ω, (aux_sym_2361 ω, aux_sym_9424 ω))).map g =
      aux_sym_7730.map fun ω i => Sum.elim (aux_sym_2361 ω) (aux_sym_7438 ω + aux_sym_9424 ω) i := by
    rw [Measure.map_map Measurable.of_discrete (measurable_lem_45 aux_sym_7881)]
    rfl
  have e2 : (P.prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω))).map g = ((aux_sym_7730.map aux_sym_2361).prod P).map h := by
    calc (P.prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω))).map g
        = ((P.prod (aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((aux_sym_7730.map aux_sym_2361).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (measurable_lem_45 aux_sym_966)]
          rfl
  have aux_sym_7858 : Measure.pi (fun i => aux_decl_805 (Sum.elim z w i)) =
      ((Measure.pi fun α => aux_decl_805 (z α)).prod P).map h := by
    rw [hh, hP, AuxNs4295.measure_prod_eq_lem_3]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := aux_le_lem_1140 ((aux_sym_7730.map aux_sym_2361).prod P) ((Measure.pi fun α => aux_decl_805 (z α)).prod P) h
  have h4 := prod_le_of_measure_lem (aux_sym_7730.map aux_sym_2361) (Measure.pi fun α => aux_decl_805 (z α)) P P
  rw [eq_zero_of_measure_lem_2, add_zero] at h4
  rw [e1, e2] at h2
  rw [aux_sym_7858]
  have h5 := aux_le_lem_5041 (aux_sym_7730.map fun ω i => Sum.elim (aux_sym_2361 ω) (aux_sym_7438 ω + aux_sym_9424 ω) i)
      (((aux_sym_7730.map aux_sym_2361).prod P).map h)
    (((Measure.pi fun α => aux_decl_805 (z α)).prod P).map h)
  linarith

theorem aux_sym_1328 : expFinsetSumDef_3 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY aux_sym_5944 hc hN h_step_21078
  have aux_sym_5989 := of_finset_lem_269 aux_sym_5944
  have aux_sym_5730 := of_finset_lem_269 hY
  have aux_sym_3480 := of_finset_lem_269 hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set aux_sym_247) := by
    intro x y hxy
    exact Prod.ext (aux_sym_5989 hxy) (aux_sym_5730 hxy)
  have hind := prod_eq_of_measurable_finset_lem aux_sym_3480 dA hd.symm
  have hVl : (aux_sym_7730.map fun ω β => V β ω) = Measure.pi fun β => aux_decl_805 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (aux_sym_1256.Loc.aux_sym_352 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : aux_decl_3 (Sum.elim Z fun β ω => V β ω + Y β ω) =
        aux_sym_7730.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold aux_decl_3
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact measure_exp_le_of_prod_lem (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, aux_sym_5989⟩ ⟨I, aux_sym_5730⟩
      ⟨I', aux_sym_3480⟩ hN hind hc.2 h_step_21078

end aux_sym_5167.E.aux_sym_384
