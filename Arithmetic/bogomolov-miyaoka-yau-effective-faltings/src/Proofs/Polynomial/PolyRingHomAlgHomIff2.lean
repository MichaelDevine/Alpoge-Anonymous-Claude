import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq30

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Module Polynomial Height
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586

namespace AuxNs3218

theorem mono {K L : Type} [Field K] [Field L] [Algebra K L] {g m N : ℕ} {x : aux_sym_360 K L} {y : Fin m → aux_sym_360 K L} {τ : L}
    {T : Finset (AuxNs444 K L)} {h h' : ℝ} (H : numberFieldPlaceFinrankDef_64 g x y τ T N h) (le : h ≤ h') : numberFieldPlaceFinrankDef_64 g x y τ T N h' := by
  obtain ⟨s, hs⟩ := H
  refine ⟨s, fun E _ _ σ hσ => ?_⟩
  obtain ⟨μ, μ', h₁, h₂, h₃⟩ := hs E σ hσ
  exact ⟨μ, μ', h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))⟩

theorem aux_iff_lem_1714 {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (ψ : E →ₐ[F] K) {f : F[X]}
    {n : ℕ} {α : Fin n → E} (h : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (a : K) :
    aeval a f = 0 ↔ ∃ i, a = ψ (α i) := by
  have e : aeval a f = eval₂ (ψ : E →+* K) a (f.map (algebraMap F E)) := by
    rw [eval₂_map, ψ.comp_algebraMap, aeval_def]
  rw [e, h, eval₂_finsetProd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end AuxNs3218
open AuxNs3218

theorem aux_lem_5131 (h : AuxStruct165) : AuxNs4949.aux_sym_340 := by
  intro g m hyp Φ₀ ν ν' s r k aux_sym_7363 pos aux_sym_1070
  let Φ : AuxStruct308 := ⟨Φ₀, ν, ν', s, r, k, aux_sym_7363, pos, aux_sym_1070⟩
  obtain ⟨N, hN⟩ := h.fld_508 Φ g m hyp
  obtain ⟨c₁, hc₁⟩ := h.fld_528 N N.pos
  obtain ⟨c₂, hc₂⟩ := h.fld_2408 N N.pos
  refine ⟨2 * Real.log N + max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨L, _, _, _, ι, x, y, d, S, E, _, _, σ, a, b, aux_sym_3431, top, low, size, aux_sym_5026, aux_sym_8370, e⟩ := h.fld_1850 Φ m F K P w hw
  obtain ⟨T, good, hT⟩ := hN K L d S x y (aux_sym_3431.aux_sym_2928.trans hg) top aux_sym_3431.aux_sym_6434 low
  have aux_sym_1606 : ∀ τ, x.aux_sym_61 τ = 1 → ∀ c ≤ max c₁ c₂,
      numberFieldPlaceFinrankDef_64 g x y τ T N (w + (2 * Real.log N + max c₁ c₂) - c) := fun τ hτ c hc => by
    obtain ⟨l, aux_sym_7933, hl⟩ := h.fld_93 K L Φ d S x τ _ _ hτ (size τ hτ) aux_sym_5026 aux_sym_8370
    let : Algebra E K := σ.toAlgebra
    have : Algebra.IsAlgebraic E K := .tower_top (K := ℚ) E
    refine mono (h.fld_1555 K L E g m _ _ Φ.k N x y τ T a b l pos (aux_sym_5586.AuxNs3218.aux_sym_82 aux_sym_5026.1) (aux_sym_5586.AuxNs3218.aux_sym_82 aux_sym_8370.1) aux_sym_7933
      fun β hβ => ?_) (by rw [← e]; linarith)
    obtain ⟨Δ, hΔ, wi, aux_sym_1480⟩ := hT β hβ
    exact ⟨Δ, hΔ, wi, hl _ _ (good Δ hΔ).1.ord aux_sym_1480⟩
  refine ⟨fun E' _ _ _ u f n α hu hf => ?_, fun j I aux_sym_6713 hj hI => ?_⟩
  · obtain ⟨z, mem, ord, inj, root⟩ := h.fld_1285 K L F P ι m x y u f aux_sym_3431 hu
    obtain rfl : g = 0 := hg.symm.trans z
    have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let ψ : E' →ₐ[F] K := IsAlgClosed.lift
    let : Algebra E' K := ψ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic E' K := .tower_top (K := ℚ) E'
    have o : x.aux_sym_61 (ι u)⁻¹ = 1 := by rw [← zpow_neg_one, x.aux_eq_lem_11419, ord]; rfl
    have two : ∃ i i', α i ≠ α i' := by
      obtain ⟨i, hi⟩ := (aux_iff_lem_1714 ψ hf _).1 ((root _).2 ⟨⟨0, by omega⟩, rfl⟩)
      obtain ⟨i', hi'⟩ := (aux_iff_lem_1714 ψ hf _).1 ((root _).2 ⟨⟨1, by omega⟩, rfl⟩)
      exact ⟨i, i', fun c => zero_ne_one (congrArg Fin.val (inj (hi.trans (c ▸ hi'.symm))))⟩
    have := hc₁ K L E' m n x y (ι u) T _ α mem ord aux_sym_3431.aux_sym_6434 two
      (fun i => (root _).1 ((aux_iff_lem_1714 ψ hf _).2 ⟨i, rfl⟩))
      (fun Δ hΔ => (good Δ hΔ).1) (aux_sym_1606 _ o c₁ (le_max_left _ _))
    rwa [sub_add_cancel] at this
  · obtain ⟨ψ, τ, ring, deg, aux_sym_7754⟩ := h.fld_1545 K L F P ι m x y j I aux_sym_3431 hj hI
    subst hg
    have := hc₂ K L F _ I ψ _ m x y τ T _ aux_sym_6713 deg ring aux_sym_3431.aux_sym_6434 aux_sym_7754 good (aux_sym_1606 τ ring.param c₂ (le_max_right _ _))
    rwa [sub_add_cancel] at this

end aux_sym_5167.AuxNs99.AuxNs4949
