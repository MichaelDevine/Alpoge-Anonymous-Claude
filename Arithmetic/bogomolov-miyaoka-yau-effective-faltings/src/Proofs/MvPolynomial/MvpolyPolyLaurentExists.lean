import Proofs.MvPolynomial.MvpolyPolyLaurentDefs
import Proofs.MvPolynomial.MvpolyPolyLaurentIff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : AuxNs1909 k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


theorem mvpoly_alg_hom_exists_lem (hL : AuxNs263) (hF : polyLaurentSubalgebraDef_2) (hG : auxDef_42) {γ : ℕ} (hB : AuxNs923 B γ) (hk : 0 < k)
    (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) (he : aux_decl_124 u.1 φ f = 0) (hN : IsIntegrallyClosed B)
    (hb : AuxNs146 φ b) : ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), AuxNs1480 φ f b u Δ x := by
  obtain ⟨Δ, x, hs, aux_sym_8921, hx, -, hreg⟩ := hG B γ k d φ f u hB hk hφ hf he hN
  have H := aux_lem_20459 hF hB hk hφ hf he hb hx
  refine ⟨Δ, x, H, hs, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, hreg⟩
  · have hn := (hL.aux_sym_8886 1 _ _ hs).2.1 ξ h
    rw [eq_of_mvpoly_complex_lem_44, aux_sym_8921] at hn
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hn.trans_gt hk).ne'
    exact hz.1 ▸ hz.2.1
  · obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero ((H.aux_eq_lem_9644 h).trans_gt hk).ne'
    obtain ⟨z, hz, -⟩ := (H.of_complex_lem_559 h).surjOn hw
    have hz' : z ∈ (aux_decl_649 u Δ).aux_sym_124 ξ := eq_of_mvpoly_complex_lem_44 u Δ ξ ▸ hz
    exact hz'.2 ▸ hs.2.1 z hz'.1

theorem AuxNs1480.aux_sym_377 (H : AuxNs1480 φ f b u Δ x) (hL : AuxNs263) : (aux_decl_649 u Δ).aux_sym_377 = k := by
  obtain ⟨T, hT⟩ := H.cofinite.exists
  rw [← (hL.aux_sym_8886 1 _ _ H.aux_sym_10485).2.1 (fun _ => T) ((H.aux_sym_2671 _).2 hT), eq_of_mvpoly_complex_lem_44, (H.of_complex_lem_559 hT).ncard_eq,
    H.aux_eq_lem_9644 hT]

private theorem AuxNs1480.mvpoly_finset_eq_zero_of_complex_lem (H : AuxNs1480 φ f b u Δ x) (hE : mvpolyComplexEventuallyDef_5) {l : ℕ}
    {β' : Fin l → Option ℂ} {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (aux_decl_649 u Δ).mvpolyComplexContinuousDef β' e σ r) (β : ℂ) :
    u.complexEventuallyNhdsDef_29 β (if MvPolynomial.eval (fun _ => β) Δ = 0 then Finset.card {i | β' i = some β} else k) := by
  refine hE k d u _ (aux_decl_649 u Δ) Prod.snd l β' e σ r H.pos H.aux_sym_10485 h continuousOn_snd
    (H.cofinite.mono fun T hT => ?_) β
  rw [eq_of_mvpoly_complex_lem_44]
  exact ((H.bijOn T hT).comp (H.of_complex_lem_559 hT)).congr fun z hz => (H.point z ⟨mem_univ _, hz.2⟩).2

private theorem eq_of_mvpoly_complex_lem_51 {X ι : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {β' : ι → Option ℂ} {e : ι → ℕ}
    {σ : ι → ℂ → X} {r : ℝ} (h : C.mvpolyComplexContinuousDef β' e σ r) {β : ℂ} (hβ : MvPolynomial.eval (fun _ => β) C.Δ = 0) {i : ι}
    {s : ℂ} (hs : s ∈ complexNormDef_42 (e i) r) (hz : C.p (σ i s) 0 ∈ ball β r) : β' i = some β := by
  obtain ⟨-, hb, -, hp⟩ := h.2.2.1 i
  rw [(hp s hs).2, mem_ball_iff_norm] at hz
  obtain ⟨h₁, h₂⟩ := h.2.1 β hβ
  cases hi : β' i with
  | none =>
    rw [hi] at hz
    have h₃ : r⁻¹ < ‖(s ^ e i)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact inv_strictAnti₀ (pow_pos (norm_pos_iff.2 hs.1) _) hs.2
    simp only [complexOptionDef_17, Option.elim] at hz
    linarith [norm_le_norm_add_norm_sub' (s ^ e i)⁻¹ β]
  | some c =>
    rw [hi] at hz
    by_contra aux_sym_8036
    have h₃ := h₂ c (hb c hi) fun h => aux_sym_8036 (congrArg some h)
    have h₄ := norm_sub_le (c + s ^ e i - β) (s ^ e i)
    rw [add_sub_right_comm, add_sub_cancel_right, ← add_sub_right_comm, norm_pow] at h₄
    simp only [complexOptionDef_17, Option.elim] at hz
    linarith [hs.2]

theorem AuxNs1480.of_complex_lem_66 (H : AuxNs1480 φ f b u Δ x) (hL : AuxNs263) (hE : mvpolyComplexEventuallyDef_5) {β : ℂ}
    (hβ : (u.F β).Separable) : u.complexEventuallyNhdsDef_29 β k := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.aux_sym_1207 _ _ H.aux_sym_10485
  simpa only [ite_eq_right ((H.aux_sym_2671 fun _ => β).2 hβ)] using H.mvpoly_finset_eq_zero_of_complex_lem hE h β

private theorem AuxNs1480.eq_of_mvpoly_complex_lem (H : AuxNs1480 φ f b u Δ x) (hL : AuxNs263) {l : ℕ} {β' : Fin l → Option ℂ}
    {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (aux_decl_649 u Δ).mvpolyComplexContinuousDef β' e σ r) {β : ℂ}
    (h0 : MvPolynomial.eval (fun _ => β) Δ = 0) :
    AuxNs2252 u Δ β (fun i : {i // β' i = some β} => e i) (fun i => σ i) r where
  pos := h.1
  index_pos i := (h.2.2.1 i).1
  sum := by
    rw [← H.aux_sym_377 hL, ← (hL.fld_1389 _ _ l β' e σ r H.aux_sym_10485 h).2.2.2.2.2.1 (some β) fun c hc => Option.some.inj hc ▸ h0]
    exact (Finset.sum_subtype _ (by simp) e).symm
  mem i s hs := by
    have := (h.2.2.1 i).2.2.2 s hs
    rwa [i.2] at this
  unique z hz := by
    obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, hu⟩ := h.2.2.2 z ⟨mem_univ _, hz.2⟩ (Or.inr ⟨β, h0, mem_ball_iff_norm.1 hz.1⟩)
    refine ⟨(⟨i, eq_of_mvpoly_complex_lem_51 h h0 hs hz.1⟩, s), ⟨hs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu (p.1.1, p.2) hp)
    exact Prod.ext (Subtype.ext h₁) h₂
  aux_sym_5811 F hF i := (hL.fld_1389 _ _ l β' e σ r H.aux_sym_10485 h).1 F i hF

theorem AuxNs1480.complex_card_exists_lem (H : AuxNs1480 φ f b u Δ x) (hL : AuxNs263) (hE : mvpolyComplexEventuallyDef_5) {β : ℂ}
    (hβ : ¬ (u.F β).Separable) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (σ : ι → ℂ → ℂ × ℂ) (r : ℝ),
      AuxNs2252 u Δ β e σ r ∧ u.complexEventuallyNhdsDef_29 β (Fintype.card ι) := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.aux_sym_1207 _ _ H.aux_sym_10485
  have h0 : MvPolynomial.eval (fun _ => β) Δ = 0 := by_contra fun h0 => hβ ((H.aux_sym_2671 fun _ => β).1 h0)
  refine ⟨_, _, _, _, r, H.eq_of_mvpoly_complex_lem hL h h0, ?_⟩
  have := H.mvpoly_finset_eq_zero_of_complex_lem hE h β
  rwa [ite_eq_left h0, ← Fintype.card_subtype] at this

end aux_sym_5167.aux_sym_7962.AuxNs5282
