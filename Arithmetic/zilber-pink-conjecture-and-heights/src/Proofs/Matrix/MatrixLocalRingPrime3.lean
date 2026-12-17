import Proofs.Matrix.MatrixLocalRingPrime
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixDetLocalRing
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3591
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K aux_sym_4504.X AuxNs4163 IsLocalRing
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open aux_sym_5566 (G T)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime]
theorem aux_lem_11903 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {Q : ∀ {n l : ℕ}, aux_sym_7836.AuxNs4060 n l → ℕ → aux_sym_5566.AuxStruct24 l → Prop} (h : aux_sym_5566.AuxNs3516 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) Q) : aux_sym_5566.AuxNs3516 (h_step_10426 := (Nat.mul 30 (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131))) (Sₜ := h_step_29970) fun H c _ => Q H c ⊥ :=
  fun n l H σ => (h n l H σ).aux_lem_508 fun _ h => ⟨h.1, fun _ => h.2 ⊥⟩
theorem aux_lem_9741 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) (aut : aux_sym_5566.localRingSubringFinsetDef) (lang : aux_sym_5566.localRingRingHomSubringDef) (aux_sym_4369 : auxDef_11633) (aux_sym_2150 : auxDef_9333) (aux_sym_7435 : subringComplexDef) : auxDef_7714 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( ((aux_lem_8802 k aut).aux_decl_400
    ((aux_lt_lem_309 (aux_lem_11903 lang)).aux_decl_400 (AuxNs3010.aux_decl_400 aux_sym_4369 (AuxNs3010.aux_decl_400 aux_sym_2150 aux_sym_7435)))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lang⟩, ⟨F, f⟩, aux_sym_2150, aux_sym_7435⟩ => by
  obtain ⟨-, θ, l, s, sl⟩ := aux_sym_2150 F f
  have c1 := Nat.coprime_one_left p
  obtain ⟨a₀, m₀, h_step_30717, E₀, h_step_41578⟩ := e.fld_1150.cover 1 _ c1 (aux_lem_9602 e)
  obtain ⟨g, hg, e₀⟩ := f.aux_sym_9570 _ a₀ m₀ _ _ _ h_step_41578
  have e₁ : g⁻¹ * E₀ = aux_sym_4323 e F := by rw [e₀, ← Matrix.mul_assoc, nonsing_inv_mul _ (aux_sym_1904 (κ.aux_lem_162.aux_lem_22736 hg).1), Matrix.one_mul]
  obtain ⟨x₀, ε, t, ht, rfl, h_step_45904, h_step_12782, e₂, hs⟩ := aux_sym_7435 1 c1 a₀ m₀ θ _ E₀ l h_step_30717 _ (aux_lem_26682 κ.aux_lem_162 hg) h_step_41578 (e₁ ▸ s)
  obtain ⟨P₀, hP⟩ := κ.exists_of_ring_hom_lem_8 m₀ κ.aux_sym_5994 κ.aux_sym_3329 x₀
  obtain ⟨u, aux_sym_1524, aux_sym_1945, du⟩ := hs P₀ hP
  have δ := (κ.aux_sym_5889 (.id _)).2
  have aux_sym_2267 : u ∈ T e.H ⊤ := tor δ aux_sym_1524.1 fun i j h => by_contra fun z => (s.2.2.2.2.1 _ _ z).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [sl, mul_comm] using congrFun₂ du i j)))
  obtain ⟨⟨_, -⟩, -, -, -, -, _, -⟩ := κ.aux_sym_7314.2 p e.toLoc
  have : IsAdicComplete (maximalIdeal e.W) e.W := κ.ideal_eq_lem_64 ▸ κ.aux_sym_5994.2
  obtain ⟨h, hh, e₃⟩ := lang e.W e.ringHomDef_149 p 1 (aux_decl_168 (p := p)).two_le (aux_sym_7252 κ.aux_sym_7314 l₁ (.id _) fun _ => trivial) (κ.ideal_eq_lem_64 ▸ κ.aux_sym_3329) (aux_lem_28096 (Λ := ⊤)).1
    (fun i j z => by rw [aux_lem_27819 (H := e.H) i j z]) _ (aux_lem_26682 κ.aux_sym_10449 (aux_sym_5566.aux_lem_7219 aux_sym_2267))
  have aux_sym_9766 := aux_lem_5729 κ.aux_sym_10449 hh
  obtain ⟨h, rfl⟩ := aux_sym_5566.aux_eq_lem_6182 (tor δ aux_sym_9766.1 fun i j z => sub_eq_zero.1 (aux_sym_9766.2 i j z))
  have c₀ : AuxNs4985 e.ringHomDef_149 P₀ (aux_sym_2935 p e.H e.μ _) (diagonal h * ε) := aux_lem_2262 aux_sym_1945 (by
    obtain ⟨u, rfl⟩ := aux_sym_5566.aux_eq_lem_6182 aux_sym_2267
    rw [AuxNs4985, ← one_mul (Matrix.map _ _), ← e₃, mul_one, aux_sym_2935, commute_diagonal _ u, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_1524),
      commute_diagonal])
  have h_step_29319 := aux_lem_27455 aux_sym_9766.1 h_step_45904.1
  have f₀ := aux_sym_3805 (aux_lem_29681 h) h_step_12782
  refine ⟨aux_sym_4323 e (diagonal h * ε) * E₀, ⟨F, _, mul_mem (tor (κ.aux_sym_5889 (aux_sym_7980 e)).2 (aux_lem_16091 aux_sym_9766.1 (aux_sym_7980 e)) (by
    rw [diagonal_map (map_zero _)]; exact aux_lem_27819)) ht, f, by rw [aux_sym_561, e₂, ← e₁]; simp only [Matrix.mul_assoc]; rfl⟩,
    fun M aux_sym_3979 a ha β ξ E ⟨d, cd, hβ⟩ o => ?_⟩
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, aux_sym_2424, rfl, o₂⟩ := aux_sym_6318 ha (mul_assoc 3 M _).symm aux_sym_3979 cd hβ (aux_sym_778 h_step_41578) o
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, u₁⟩, v₁, o₁⟩ := e.fld_1150.up _ _ aux_sym_2187 (aux_sym_3979.mul_left (cd.pow_left 2)) a₀ m₀ _ _ _ h_step_41578
  obtain ⟨c, m, η, η', q, q', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.fld_1150.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ aux_sym_2424
  have r₁ := mul_one (1 : aux_sym_5046 D.n ℚ) ▸ κ.comp aux_sym_2187 aux_sym_2187 m₁ w₁ o₁
  have r₂ := mul_one β ▸ κ.comp aux_sym_2187 aux_sym_2187 m₂ w₂ o₂
  generalize Units.map _ g₁ * q = g₁ at r₁
  generalize Units.map _ g₂ * q' = g₂ at r₂
  obtain ⟨z, rfl⟩ := κ.aux_eq_lem_8575 m m₀ r₁ v₁
  obtain rfl : z.comp (η.comp η₁) = x₀ := eq_of_ring_hom_lem_255 v₁
  have i := inv_eq_right_inv g₂.mul_inv
  generalize diagonal h * ε = ε₀ at c₀ h_step_29319 f₀ ⊢
  refine ⟨z.comp (η'.comp η₂), ε₀ * g₁.1.map z * g₂⁻¹.1.map z, rfl, aux_lem_27455 (aux_lem_27455 h_step_29319 (of_ring_hom_lem_48 (aux_lem_6248 r₁) z).1)
    (of_ring_hom_lem_48 (i ▸ aux_lem_28887 (aux_lem_6248 r₂)) z).1, aux_sym_3805 (aux_sym_3805 f₀ (aux_decl_667 (aux_lem_21437 r₁) z))
    (aux_decl_667 (i ▸ aux_lem_100 (aux_lem_21437 r₂) (aux_sym_1904 g₂.isUnit)) z), ?_, fun P hP' => ?_⟩
  · obtain ⟨E₃, s, t⟩ := aux_eq_lem_2389 κ.aux_lem_226 aux_sym_2187 r₂ w
    rw [aux_eq_lem_15347 κ.aux_lem_226 aux_sym_2187 s o, Matrix.mul_assoc, t, aux_eq_lem_15347 κ.aux_lem_226 aux_sym_2187 (aux_lem_15920 κ.aux_lem_226 aux_sym_2187 r₁ w) h_step_41578]
    change _ * (aux_sym_4323 e (g₂.1.map z) * _) = _ * (aux_sym_4323 e (g₁.1.map z) * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← aux_sym_561, ← aux_sym_561, mul_assoc, eq_of_ring_hom_lem_79, mul_one]
  obtain ⟨Q, hQ⟩ := κ.exists_of_ring_hom_lem_8 m κ.aux_sym_5994 κ.aux_sym_3329 z
  exact aux_lem_2262 (aux_lem_28022 (eq_of_ring_hom_lem_160 z) (κ.aux_lem_32046 m κ.aux_sym_5994 κ.aux_sym_3329 ha cd hβ r₂ hQ hP')) (aux_lem_2262 (κ.aux_lem_32046 m κ.aux_sym_5994 κ.aux_sym_3329 m₀ c1 aux_lem_5485 r₁ hQ hP) c₀))
end aux_sym_6671.aux_sym_6390.AuxNs3591
