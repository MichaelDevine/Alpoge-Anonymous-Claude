import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Derivation.DerivationMvpolyComplexEq
import Proofs.MvPolynomial.MvpolyComplexDeriv
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology aux_sym_4033
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs5277
variable {N k : ℕ}

theorem aux_decl_257 {d : ℕ} {G : E k → aux_sym_7951 N} {t v : E k} (hG : ∀ᶠ s in 𝓝 t, (G s).IsHomogeneous d)
    (hc : ∀ α, DifferentiableAt ℂ (fun s => (G s).coeff α) t) {γ : ℂ → E N} {ν : E N} (g : HasDerivAt γ ν 0)
    (z : ∀ᶠ s in 𝓝 (0 : ℂ), eval (γ s) (G (t + s • v)) = 0) : ∑ i, eval (γ 0) (pderiv i (G t)) * ν i +
      eval (γ 0) (∑ α ∈ Finset.finsuppAntidiag Finset.univ d, monomial α (fderiv ℂ (fun s => (G s).coeff α) t v)) = 0 := by
  have l := aux_sym_215 t v
  have e : t = t + (0 : ℂ) • v := by simp
  have a : ∀ α, HasDerivAt (fun s : ℂ => (G (t + s • v)).coeff α - (G t).coeff α)
      (fderiv ℂ (fun s => (G s).coeff α) t v) 0 := fun α => ((hc α).hasFDerivAt.comp_hasDerivAt_of_eq 0 l e).sub_const _
  have F := (aux_sym_9640.aux_sym_1508 g (G t)).fun_add (HasDerivAt.fun_sum (u := Finset.finsuppAntidiag Finset.univ d)
    fun α _ => (a α).fun_mul (aux_sym_9640.aux_sym_1508 g (monomial α 1)))
  have t1 : Tendsto (fun s : ℂ => t + s • v) (𝓝 0) (𝓝 t) := by simpa using l.continuousAt.tendsto
  have := F.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [t1.eventually hG, z] with s p q
    rw [aux_sym_9640.exp p] at q
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [q, ← aux_sym_9640.exp hG.self_of_nhds, zero_sub, add_neg_cancel]))
  simpa only [← e, sub_self, zero_mul, add_zero, map_sum, eval_monomial, one_mul] using this

end AuxNs5277

theorem aux_lem_1088 : complexDef_130 → complexDef_582 → auxDef_7308 := by
  intro ge cl n N k d a b J _ U G F y hy x hx v ν
  have aux_sym_6869 : ∀ (γ : ℂ → E N) ν, HasDerivAt γ ν 0 → γ 0 = x → (∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ aux_decl_194 (G (y + t • v))) →
      ∀ j, aux_sym_3888 (G y) x ν j + eval x (aux_sym_2737 d G y v j) = 0 := fun γ ν g e z j => by
    have h := AuxNs5277.aux_decl_257 (G := fun s => G s j) (d := d) (t := y) (v := v)
      (Eventually.mono (F.isOpen.mem_nhds hy) fun s m => F.form s m j)
      (fun α => (F.holo j α y hy).differentiableAt) g (z.mono fun s m => m.2 j)
    rw [e] at h
    exact h
  refine ⟨fun h => ?_, fun ⟨γ, g, e, z⟩ => aux_sym_6869 γ ν g e z⟩
  obtain ⟨Ω, D, O, l, L, P, g, h_step_54887, hO, sub, hl⟩ := ge n N k d a b J U G F y hy x hx
  exact AuxNs5277.aux_decl_354 g hx h_step_54887 hl hO
    (fun t m z c s s0 => (((cl N J (G t) z).2.2.2.2 d (F.form t (sub m)) c).2 s s0).1) aux_sym_6869 h

end aux_sym_7646.aux_sym_8701
