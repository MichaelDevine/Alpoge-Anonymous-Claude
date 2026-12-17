import Proofs.Derivation.DerivationPolyLaurent
import Proofs.MvPolynomial.MvpolyPolyLaurentIff
import Proofs.Measure.MeasureMvpolyComplex12

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs5222
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type} [TopologicalSpace Y]

structure AuxNs1397 (φ : A) (U : aux_sym_2191 Y 1) (x : Y → A →ₐ[ℂ] ℂ) : Prop where
  aux_sym_645 : U.auxDef_10289
  proj : ∀ z ∈ U.Ω, x z φ = U.p z 0
  injOn : InjOn x U.Ω
  cofinite : (x '' U.Ω)ᶜ.Finite
  exists_ne_zero : ∀ y : A, y ≠ 0 → ∃ z ∈ U.Ω, x z y ≠ 0
  aux_sym_11016 : ∀ y : A, U.AuxNs3221 fun z => x z y
  aux_sym_8168 : ∀ h, U.AuxNs3221 h → (∃ z ∈ U.Ω, h z ≠ 0) → {z ∈ U.Ω | h z = 0}.Finite

private theorem of_complex_lem_927 {n : ℕ} {U : aux_sym_2191 Y n}
    (H : ∀ h : Y → ℂ, U.aux_sym_8435 h → (∀ z, h z = 0 ∨ h z = 1) → (∀ z ∈ U.Ω, h z = 0) ∨ ∀ z ∈ U.Ω, h z = 1) :
    IsPreconnected U.Ω := by
  classical
  intro U₁ U₂ hU₁ hU₂ hsub ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
  by_contra aux_sym_8036
  have aux_sym_5811 : U.aux_sym_8435 fun z => if z ∈ U₁ then 1 else 0 := by
    intro O σ hσ ξ hξ
    have hcont : ContinuousAt σ ξ := hσ.2.1.continuousAt (hσ.1.mem_nhds hξ)
    have key : ∀ᶠ η in 𝓝 ξ, (σ η ∈ U₁ ↔ σ ξ ∈ U₁) := by
      rcases hsub (hσ.2.2 ξ hξ).1 with h | h
      · filter_upwards [hcont.preimage_mem_nhds (hU₁.mem_nhds h)] with η hη using iff_of_true hη h
      · filter_upwards [hcont.preimage_mem_nhds (hU₂.mem_nhds h), hσ.1.mem_nhds hξ] with η hη hO
        exact iff_of_false (fun h' => aux_sym_8036 ⟨σ η, (hσ.2.2 η hO).1, h', hη⟩) fun h' => aux_sym_8036 ⟨σ ξ, (hσ.2.2 ξ hξ).1, h', h⟩
    refine ((differentiableAt_const (if σ ξ ∈ U₁ then (1 : ℂ) else 0)).congr_of_eventuallyEq
      (key.mono fun η hη => ?_)).differentiableWithinAt
    simp only [Function.comp, hη]
  rcases H _ aux_sym_5811 (fun z => by split_ifs <;> simp) with h | h
  · simpa [h₁] using h z₁ hz₁
  · have n : z₂ ∉ U₁ := fun h' => aux_sym_8036 ⟨z₂, hz₂, h', h₂⟩
    simpa [n] using h z₂ hz₂

private theorem mvpoly_complex_le_lem_17 {U : aux_sym_2191 Y 1} {h : Y → ℂ} (hh : U.AuxNs3221 h) : ∃ a : ℕ, ∀ β : ℂ, ∃ M : ℝ,
    ∀ z ∈ U.Ω, U.p z 0 ∈ ball β 1 → ‖MvPolynomial.eval (U.p z) U.Δ ^ a * h z‖ ≤ M := by
  obtain ⟨a, C, hC, H⟩ := (AuxNs362.mvpoly_eventually_le_lem_2 hh).exists
  refine ⟨a, fun β => ⟨C * (1 + (‖β‖ + 1) ^ 2) ^ (a * (U.Δ.totalDegree + 1)), fun z hz hβ => ?_⟩⟩
  have hn : ‖U.p z 0‖ ≤ ‖β‖ + 1 := (norm_lt_of_mem_ball hβ).le
  have hq : aux_sym_1914 (U.p z) ≤ (‖β‖ + 1) ^ 2 := by
    rw [aux_sym_1914, Fin.sum_univ_one]
    gcongr
  have h0 := AuxNs362.aux_sym_6697 (U.p z)
  rw [norm_mul, norm_pow]
  refine (H z hz).trans ?_
  gcongr

theorem alg_hom_complex_lt_lem_3 (E : AuxStruct306) {γ : ℕ} (hA : AuxNs923 A γ) (hc : IsIntegrallyClosed A) :
    ∃ (k : ℕ) (φ : A) (b : Fin k → A) (U : aux_sym_2191 (ℂ × ℂ) 1) (x : ℂ × ℂ → A →ₐ[ℂ] ℂ),
      φ.1.order < 0 ∧ AuxNs146 φ b ∧ AuxNs1397 φ U x := by
  obtain ⟨k, hk, hγ⟩ : ∃ k, 0 < k ∧ 2 * γ ≤ k := ⟨2 * γ + 1, by omega, by omega⟩
  obtain ⟨hj, -⟩ := E.aux_sym_4016.2 A γ hA
  obtain ⟨φ, hφA, hφ⟩ := hj k hγ
  obtain ⟨f, hfA, hf⟩ := hj (k + 1) (by omega)
  lift φ to A using hφA
  lift f to A using hfA
  obtain ⟨⟨b, hb⟩, ⟨c, hc0, -⟩, hfin, hF⟩ := E.fld_1465 A γ k φ f hA hk hφ hf
  let u : AuxNs1909 k 0 := (c, fun i => i.elim0)
  obtain ⟨Δ, x, aux_sym_2720, -, hx, hinj, aux_sym_3024⟩ := E.aux_sym_10183 A γ k 0 φ f u hA hk hφ hf hc0 hc
  have H := aux_lem_20459 E.fld_1465 hA hk hφ hf (u := u) hc0 hb hx
  have hsep := (hF 0 u hc0).1
  have aux_sym_8036 : ∀ y : A, y ≠ 0 → ∃ z ∈ u.aux_sym_5632 univ, x z y ≠ 0 := fun y hy => by
    by_contra! h
    exact hy (hinj y h)
  have hxi : InjOn x (u.aux_sym_5632 univ) := fun z hz z' hz' e =>
    Prod.ext (by rw [← (hx z hz).1, ← (hx z' hz').1, e]) (by rw [← (hx z hz).2, ← (hx z' hz').2, e])
  refine ⟨k, φ, b, aux_decl_649 u Δ, x, by rw [hφ.aux_lem_301]; omega, hb, ⟨aux_sym_2720, ?_, ?_⟩, fun z hz => (hx z hz).1, hxi, ?_, aux_sym_8036,
    fun y => ((aux_sym_3024 _).1 ⟨y, fun _ _ => rfl⟩).1, fun h hh ⟨z₀, hz₀, h₀⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := aux_sym_8036 1 one_ne_zero
    exact ⟨z, hz⟩
  · refine of_complex_lem_927 fun h aux_sym_5811 aux_sym_3145 => ?_
    have hle : ∀ z, ‖h z‖ ≤ 1 := fun z => by rcases aux_sym_3145 z with e | e <;> simp [e]
    obtain ⟨e, he⟩ := (aux_sym_3024 h).2 ⟨⟨aux_sym_5811, 0, 1, fun z _ => by simpa using hle z⟩,
      fun β => ⟨1, one_pos, 1, fun z _ => hle z⟩⟩
    have hee : e * (e - 1) = 0 := hinj _ fun z hz => by
      rw [map_mul, map_sub, map_one, ← he z hz]
      rcases aux_sym_3145 z with e | e <;> simp [e]
    refine (mul_eq_zero.1 hee).imp (fun h0 z hz => ?_) fun h1 z hz => ?_
    · rw [he z hz, h0, map_zero]
    · rw [he z hz, sub_eq_zero.1 h1, map_one]
  · refine ((eventually_cofinite.1 hsep).biUnion fun T _ => hfin T).subset fun w hw => ?_
    exact mem_biUnion (x := w φ) (fun hs => hw ⟨_, H.eq_of_alg_hom_complex_lem_9 hs⟩) rfl
  · obtain ⟨a, ha⟩ := mvpoly_complex_le_lem_17 hh
    obtain ⟨y, hy⟩ := (aux_sym_3024 fun z => MvPolynomial.eval ((aux_decl_649 u Δ).p z) Δ ^ a * h z).2
      ⟨AuxNs362.aux_lem_8303 (AuxNs362.aux_lem_28605 (AuxNs362.mvpoly_eval_of_complex_lem_5 Δ) a) hh, fun β =>
        (ha β).elim fun M hM => ⟨1, one_pos, M, fun z hz => hM z ⟨mem_univ _, hz.2⟩ hz.1⟩⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (pow_ne_zero a (aux_sym_2720.2.1 z₀ hz₀)) h₀ ((hy z₀ hz₀).trans (map_zero _))
    refine Finite.of_finite_image (f := x) ((aux_sym_8168 hb hfin y hy0).subset ?_) (hxi.mono fun z hz => hz.1)
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
    exact (hy z hz).symm.trans (by rw [h0, mul_zero])

end aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs5222
